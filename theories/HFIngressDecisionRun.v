(** Header-time actions and the connection cursor. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Response SpRun Mono
  HFContext HFOctets HFWaits HFServerRead HFSeq HFPersist HFH1Detail
  HFProxy HFRequestFields HFIngress HFIngressRun HFIngressDecision HFIngressDecisionLegacy.
Import ListNotations.

Definition bare q :=
  mkRequest (req_method q) (req_target q) (req_version q) (req_fields q) [] [].
Definition indicates fs :=
  match request_kind fs with
  | KChunks => true
  | KCount => existsb (fun d => negb (decimal_value d =? 0))
      (cl_elems (field_values s_content_length fs))
  | _ => false end.
Definition header x q data :=
  Head lenient_req x (req_method q,req_target q,req_version q) (req_fields q) data /\
  fst (req_version q) = 1 /\
  target_ok lenient_req (req_method q) (req_target q) = true /\
  host_ok (snd (req_version q)) (req_fields q) = true /\
  conn_noctl (req_fields q) = true /\
  exists f, Framing lenient_req (snd (req_version q)) (req_fields q) f.

(** [q] is the candidate request as in Sequence.Bodying. The server's
    grounds for a final response see only its head. Forwarding is
    checked against the eventual message as in HeadAct. A tunnel
    handoff is not a refusal or an early ordinary final response. *)
Definition final_by (by_head : request -> resp -> Prop) q r :=
  by_head (bare q) r /\ 200 <= status r < 600 /\
  (req_method q = s_CONNECT -> 300 <= status r).
Definition early_action lv who old (arrived : bool) by_head x q a :=
  exists data, header x q data /\ (arrived = true -> data <> [] /\
    indicates (req_fields q) = true) /\
    HeadAct lv who old arrived (indicates (req_fields q)) (final_by by_head q) q a.

Lemma head_input x q r c :
  FramedRequest lenient_req x q r c -> exists data, header x q data.
Proof.
  intros H. destruct H as [x m t a n fs u b tr r f c H V T O C B F].
  exists u. unfold header. cbn. repeat split; auto. exists f. eapply Body_framing; eauto.
Qed.
Theorem early_sequence px lim lv who old got by_head x q a :
  early_action lv who old got by_head x q a ->
  Sequence px lim lv x [] (Bodying q) x.
Proof.
  intros (data&[H [V [T [O [C _]]]]]&_&_). apply Q_head. exists data. auto.
Qed.
Theorem early_continue lv who old got by_head x q :
  early_action lv who old got by_head x q Continue ->
  1 <= snd (req_version q) /\ (forall px, who = Some px -> old = true).
Proof. intros (data&_&_&A). inversion A; subst. auto. Qed.
Theorem owes_action lv who old by_head x q a :
  early_action lv who old false by_head x q a ->
  Owed q (indicates (req_fields q)) -> a <> ReadOn.
Proof. intros (data&_&_&A). eapply head_not_waiting; exact A. Qed.
Theorem final_guard lv who old got by_head x q r :
  early_action lv who old got by_head x q (Final r) ->
  final_by by_head q r.
Proof. intros (data&_&_&A). inversion A; subst. auto. Qed.
Theorem early_matches x q data y q' rest c :
  header x q data -> FramedRequest lenient_req (x++y) q' rest c ->
  req_method q = req_method q' /\ req_target q = req_target q' /\
  req_version q = req_version q' /\ fs_sim (req_fields q) (req_fields q').
Proof.
  intros [H _] R. destruct (head_input _ _ _ _ R) as [z [G _]].
  destruct (head_cut _ _ _ _ _ H) as (u & -> & _ & F).
  rewrite <-app_assoc in G. destruct (head_one _ _ _ _ _ _ _ _ (F _) G) as [E [S _]].
  injection E. auto.
Qed.
Theorem forced_stop px x q r c :
  FramedRequest lenient_req x q r c ->
  Suspect (snd (req_version q)) (req_fields q) -> ~ MayGoOn px q c.
Proof.
  intros R S [E _]. destruct R as [x m t a n fs u b tr r f c H V T O C B F].
  destruct (F E) as [Z _]. cbn in S.
  pose proof (suspect_forced _ _ _ _ S (Body_framing _ _ _ _ _ _ _ _ B)). congruence.
Qed.


Inductive event :=
| BytesIn (part : bytes)
| Pending
| Inform (q : request) (a : act)
| AbortRead (answer : option nat)
| Quiet
| Process (q : request) (how : handling)
| Drain (q : request) (st : nat).

Section Cursor.
Variable decode : list field -> bytes -> bytes -> Prop.
Variable stays : request -> handling -> Prop.
Variable px : bool.
Variable refuse : request -> Prop.
Variable established : request -> handling -> Prop.
Variable lim : limits.
Variable lv : level.
Variable by_head : request -> resp -> Prop.

(** Events describe changes of the read cursor. They are not a
    response count, nor authorization to answer twice. *)
Inductive move : state -> event -> state -> Prop :=
| Arrival x h b part :
    move (State x h b Open) (BytesIn part) (State (x++part) h (b++part) Open)
| Need x h b :
    decision lim lv EOpen b SWait ->
    move (State x h b Open) Pending (State x h b Open)
| Preview x h b (who : option proxy) old got q a :
    px = (match who with Some _ => true | None => false end) ->
    early_action lv who old got by_head b q a ->
    (forall r, a <> Final r) ->
    move (State x h b Open) (Inform q a) (State x h b Open)
| FinishEarly x h b (who : option proxy) old got q r :
    px = (match who with Some _ => true | None => false end) ->
    early_action lv who old got by_head b q (Final r) ->
    move (State x h b Open) (Inform q (Final r)) (State x h b Ended)
| GiveUp x h b e answer :
    ReqBegun lv b -> decision lim lv e b (SRefuse answer) ->
    move (State x h b Open) (AbortRead answer) (State x h b Ended)
| IdleEnd x h b e :
    decision lim lv e b SEnd ->
    move (State x h b Open) Quiet (State x h b Ended)
| Handle x h b e q r c how m :
    decision lim lv e b (SRead q r c) ->
    eligible decode refuse q how -> next stays px established q how c m ->
    (how = Declined -> m <> Tunnel) ->
    move (State x h b Open) (Process q how) (State x (h++[(q,how)]) r m)
| Resume x h b q r c st :
    (exists u y, b = u ++ y /\ ReqBegun lv u /\ refusal lim lv u st) ->
    decision lim lv EOpen b (SRead q r c) ->
    refuse q -> next stays px established q Declined c Open ->
    move (State x h b Open) (Drain q st) (State x (h++[(q,Declined)]) r Open).
Theorem refines s ev t : move s ev t ->
  s = t \/ step decode stays px refuse established s t.
Proof.
  intros M. destruct M; try (left; reflexivity); right;
    try apply Feed; try apply Stop.
  - inversion H; subst. eapply Commit with (p:=lenient_req); eauto.
  - inversion H0; subst. eapply Commit with (p:=lenient_req); eauto.
Qed.
Theorem preserves s ev t :
  reachable decode stays px refuse established s -> move s ev t ->
  reachable decode stays px refuse established t.
Proof.
  intros R M. destruct (refines _ _ _ M) as [<-|S]; [assumption|eapply Advance; eauto].
Qed.
Theorem abort_ends s answer t : move s (AbortRead answer) t ->
  phase t = Ended /\ buffer t = buffer s /\ log t = log s.
Proof. intro M. inversion M; subst. auto. Qed.
Theorem drain_complete s q st t : move s (Drain q st) t ->
  refused_at lim lv (buffer s) st /\ discarded px (buffer s) (buffer t) /\
  stays q Declined /\ phase t = Open.
Proof.
  intros M. inversion M; subst. cbn [buffer phase].
  match goal with
  | D : decision _ _ _ _ (SRead _ _ _), N : next _ _ _ _ _ _ Open |- _ =>
    inversion D; subst; destruct N as [G P]; split; [|split;
      [eapply discard_read; eauto|auto]] end.
  match goal with W : exists u y, _ |- _ =>
    destruct W as (u&y&E&B&F); exists u,y,EOpen; split; auto; split; auto; now apply Reject end.
Qed.
End Cursor.
