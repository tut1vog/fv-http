(** Executable endpoint schedule. The client uses the paced sender and
    atomic guarded receiver. The server uses the actual timestamp renderer.
    Network constraints mention only byte prefixes and delivery of FIN. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import RefLife RefClient RefJoint RefOutbound RefTransport RefEndpoint
  RefTimed HFPipe HFEndpointRead HFConn.
Import ListNotations.

Definition online k ev :=
  match ev with Poll => fst (guarded_poll k) | _ => paced_client k ev end.

Lemma online_expands k ev : exists es, online k ev = fold_left paced_client es k.
Proof.
  destruct ev; try (exists [RefClient.Start u]; reflexivity); try (exists [RefClient.Sent n]; reflexivity);
    try (exists [RefClient.Input y]; reflexivity); try (exists [RefClient.Ended e]; reflexivity);
    try (exists [Abort]; reflexivity).
  unfold online,guarded_poll. destruct (nth_error _ _) as [[i r]|]; [|exists [Poll]; reflexivity].
  destruct (unsafe_reuse r); [exists [Poll;Abort]|exists [Poll]]; reflexivity.
Qed.
Lemma online_schedule k es : exists xs, fold_left online es k = fold_left paced_client xs k.
Proof.
  revert k. induction es as [|ev es IH]; intros k; [exists []; reflexivity|].
  destruct (online_expands k ev) as [xs E]. destruct (IH (online k ev)) as [ys Y].
  exists (xs ++ ys). rewrite fold_left_app, <- E. exact Y.
Qed.
Theorem online_sound es :
  HFPipe.PRun ua (fun _ => None) false false cfresh (fold_left online es cfresh) /\
  SinglePoll ua (fold_left online es cfresh) (online (fold_left online es cfresh) Poll).
Proof.
  split; [|apply poll_checked]. destruct (online_schedule cfresh es) as [ys ->]. apply paced_run.
Qed.

Inductive Execution : list client_event -> bytes -> ending -> bytes -> phase -> Prop :=
| Init : Execution [] [] EOpen [] (Await [] None)
| Client es a e o b ev : Execution es a e o b ->
    receives (fold_left online es cfresh) ev o b -> Execution (es ++ [ev]) a e o b
| Read es a o x p d y : Execution es a EOpen o (Await x p) ->
    run_server d EOpen x p = Pull ->
    (exists rest, c_out (fold_left online es cfresh) = (a ++ y) ++ rest) ->
    Execution es (a ++ y) EOpen o (Await (x ++ y) p)
| EndRead es a o x p d e : Execution es a EOpen o (Await x p) ->
    run_server d EOpen x p = Pull ->
    (e = EFin -> let k := fold_left online es cfresh in c_mode k = MClosed /\ a = c_out k) ->
    Execution es a e o (Await x p)
| Respond es a e o x p d w n : Execution es a e o (Await x p) ->
    run_server d e x p = Push w n -> Execution es a e o (Writing w n)
| Write es a e o v u n : Execution es a e o (Writing (v ++ u) n) ->
    Execution es a e (o ++ v) (Writing u n)
| Ready es a e o z p : Execution es a e o (Writing [] (Again z p)) ->
    Execution es a e o (Await z p)
| Pass es a e o z : Execution es a e o (Writing [] (Handoff z)) -> Execution es a e o (PassedOn z)
| StopNow es a e o b : Execution es a e o b -> Execution es a e o Gone.

Theorem execution_refines es a e o b : Execution es a e o b ->
  Duplex (fold_left online es cfresh) a e o b.
Proof.
  induction 1.
  - constructor.
  - rewrite fold_left_app. cbn [fold_left].
    destruct ev; try (apply (paced_duplex _ _ _ _ _ _ IHExecution); assumption).
    apply guarded_duplex. assumption.
  - apply BytesIn; [assumption|apply (pull_independent (timestamp d)); assumption|assumption].
  - apply EndIn; [assumption|apply (pull_independent (timestamp d)); assumption|assumption].
  - eapply timed_execution; eassumption.
  - now apply BytesOut.
  - now apply Resume.
  - now apply Switch.
  - eapply Close; eassumption.
Qed.

Theorem reference_sound es a e o b : Execution es a e o b ->
  let k := fold_left online es cfresh in
  HFPipe.PRun ua (fun _ => None) false false cfresh k /\
  agrees k a e o b /\
  exists s, JRun ua origin jfresh (k,s) /\ s_all s = a /\ s_end s = e /\ s_out s = o.
Proof.
  intros E k. pose proof (execution_refines _ _ _ _ _ E) as D.
  exact (conj (proj1 (online_sound es)) (conj (coupled _ _ _ _ _ D) (joint_sound _ _ _ _ _ D))).
Qed.
