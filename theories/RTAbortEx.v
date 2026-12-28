(** * RT-III-A: lawful aborts, as executions

    Each run is computed by [RTAbort.acts]; its verdict is of
    [RTAbortObs.observed_cut].  In every one the gateway is a right one
    ([CorrectAbort]).

    | what happens | verdict |
    | the origin closes after the exchange ([closed_after]) | safe |
    | ... and a second request, read only then, is answered 503 ([closed_between]) | safe |
    | the client gives up a request half sent ([cancel_half]) | gap: a message cut short |
    | a request read and not sent on ([cancel_unsent]) | gap: a request given up |
    | a request sent on; the response is read and dropped ([cancel_sent]) | safe, [Abandoned] |
    | a response settled on and not written ([cancel_settled]) | safe, [Abandoned] |
    | an answer half read ([cancel_reading]) | gap: a message cut short |
    | an answer written and not read at all ([cancel_late]) | safe |
    | the origin closes with its response cut off; 502 ([closed_early]) | safe |
    | ... and the gateway resets the stream ([closed_reset]) | safe |
    | with the request sent and not taken; 502 ([closed_untaken]) | gap: a request lost |
    | with the request sent in part; 502 ([closed_half]) | safe |

    The last run is of a wrong gateway: an abort hides no wrong pairing
    ([misrouted]).

    So an abort as such is no gap: where both ends can say what became of
    each whole message, the verdict is safe.  The three causes of a gap are
    the three of [RTAbortObs], which hold of every run. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Response HFUri HFSeq HFServerConn HFClientConn HFH2AuditSession RefH2Watch RefH2Run XOne XOneView XOneH1B XOneH1Ex XOneH2 XOneDec XTwo XTwoHF RTSys RTObs RTEx RTGen RTConv RTProxy RTRight RTRightEx RTAbort RTAbortObs.
From FvHttp Require HFH2State RefH2 RefH2Duo.
Import ListNotations String.StringSyntax.
Local Abbreviation length := List.length.

(** ** Schedules
    [Do a]: one act.  [Flow]: the HTTP/1.1 connection moves until nothing
    more can. *)
Inductive plan := Do (a : act) | Flow.
Definition upstream (x : cut) : list act :=
  let k := g_up (y_g (x_core x)) in let s := y_o (x_core x) in
  map AStep [GUpWrite (length (c_left k)); GUpRead (length (s_out s) - length (c_all k)); GPoll; OServe; OWrite (length (s_left s)); ORead (length (c_out k) - length (s_all s))].
Fixpoint first_act (jobs : list job) (l : list act) (x : cut) : RTAbort.outcome :=
  match l with [] => None | a :: l => match acts jobs a x with Some r => Some r | None => first_act jobs l x end end.
Definition state := (list event * list note * cut)%type.
Fixpoint flow (jobs : list job) (n : nat) (s : state) : state :=
  match n with 0 => s | S n => let '(t, u, x) := s in match first_act jobs (upstream x) x with Some (x', es, ns) => flow jobs n (t ++ es, u ++ ns, x') | None => s end end.
Fixpoint follow (jobs : list job) (ps : list plan) (s : state) : option state :=
  match ps with
  | [] => Some s
  | Flow :: ps => follow jobs ps (flow jobs 40 s)
  | Do a :: ps => let '(t, u, x) := s in match acts jobs a x with Some (x', es, ns) => follow jobs ps (t ++ es, u ++ ns, x') | None => None end end.
Definition ran_as (jobs : list job) (ps : list plan) : option state := match begin jobs with Some x => follow jobs ps ([], [], x) | None => None end.
Definition is_run (jobs : list job) (s : state) := let '(t, u, x) := s in Run jobs t u x.
Lemma first_act_ok jobs l x r : first_act jobs l x = Some r -> exists a, acts jobs a x = Some r.
Proof. induction l as [|a l IH]; cbn [first_act]; [discriminate|]. destruct (acts jobs a x) eqn:E; [|exact IH]. intros [= <-]. eauto. Qed.
Lemma flow_run jobs n : forall s, is_run jobs s -> is_run jobs (flow jobs n s).
Proof.
  induction n as [|n IH]; intros [[t u] x] R; [exact R|]. cbn [flow]. destruct (first_act _ _ _) as [[[x' es] ns]|] eqn:F; [|exact R]. apply first_act_ok in F as (a & F). apply IH. exact (R_act _ _ _ _ _ _ _ _ R F).
Qed.
Lemma follow_run jobs ps : forall s s', is_run jobs s -> follow jobs ps s = Some s' -> is_run jobs s'.
Proof.
  induction ps as [|[a|] ps IH]; intros s s' R E; cbn [follow] in E; [now injection E as <-| |exact (IH _ _ (flow_run _ 40 _ R) E)].
  destruct s as [[t u] x]. destruct (acts jobs a x) as [[[x' es] ns]|] eqn:A; [|discriminate]. exact (IH (_, _, _) _ (R_act _ _ _ _ _ _ _ _ R A) E).
Qed.
Theorem ran_as_run jobs ps t u x : ran_as jobs ps = Some (t, u, x) -> Run jobs t u x.
Proof. unfold ran_as. destruct (begin jobs) as [x0|] eqn:B; [|discriminate]. intros E. exact (follow_run jobs ps ([], [], x0) (t, u, x) (R_start _ _ B) E). Qed.

(** ** The runs *)
Definition whole_of := 65536.
Definition ask i := [Do (AAsk i whole_of); Do AHearG].
Definition cancel i := [Do (ACancel i); Do AHearG].
Definition forward i := [Do (AStep (GFwd i))].
Definition answers i := [Do (AAnswer i whole_of); Do (AAnswer i whole_of)].
Definition hears := [Do AHearC; Do AHearC].
(** The whole exchange, the connection closed after it. *)
Definition closed_after := ask 1 ++ forward 1 ++ [Flow; Do (AStep (GRelay 1 0))] ++ answers 1 ++ hears ++ [Do AClose; Do ASeeEnd].
(** ... and a second request that comes only then. *)
Definition closed_between := closed_after ++ ask 3 ++ [Do (AFail 3 503)] ++ answers 3 ++ hears.
(** The client resets the stream... with its request half sent, *)
Definition cancel_half := [Do (AAsk 1 whole_of); Do (AAsk 1 2); Do AHearG; Do AHearG] ++ cancel 1.
(** after the gateway has read the request and before it sends it on, *)
Definition cancel_unsent := ask 1 ++ cancel 1.
(** after it was sent on: the response comes and is dropped, *)
Definition cancel_sent := ask 1 ++ forward 1 ++ cancel 1 ++ [Flow; Do (ADrop 1 0)].
(** after the response was settled on and before any of it is written, *)
Definition cancel_settled := ask 1 ++ forward 1 ++ [Flow; Do (AStep (GRelay 1 0))] ++ cancel 1.
(** with the answer half read, *)
Definition cancel_reading := ask 1 ++ forward 1 ++ [Flow; Do (AStep (GRelay 1 0))] ++ answers 1 ++ [Do AHearC; Do (ACancel 1); Do AHearC; Do AHearG].
(** with the whole answer under way. *)
Definition cancel_late := ask 1 ++ forward 1 ++ [Flow; Do (AStep (GRelay 1 0))] ++ answers 1 ++ [Do (ACancel 1)] ++ hears ++ [Do AHearG].
(** The origin closes the connection: with the request taken and its
    response cut off after [n] octets, *)
Definition take_and_close n := ask 1 ++ forward 1 ++ [Do (AStep (GUpWrite 44)); Do (AStep (ORead 44)); Do (AStep OServe)] ++ match n with 0 => [] | _ => [Do (AStep (OWrite n)); Do (AStep (GUpRead n))] end ++ [Do AClose; Do ASeeEnd].
Definition closed_early := take_and_close 10 ++ [Do (AFail 1 502)] ++ answers 1 ++ hears.
(** the same, and the gateway resets the stream, *)
Definition closed_reset := take_and_close 0 ++ [Do (AReset 1); Do AHearC].
(** with the request sent whole and not taken, *)
Definition closed_untaken := ask 1 ++ forward 1 ++ [Do (AStep (GUpWrite 44)); Do AClose; Do ASeeEnd; Do (AFail 1 502)] ++ answers 1 ++ hears.
(** with the request sent in part. *)
Definition closed_half := ask 1 ++ forward 1 ++ [Do (AStep (GUpWrite 20)); Do AClose; Do ASeeEnd; Do (AFail 1 502)] ++ answers 1 ++ hears.
Definition sight (r : option state) := match r with Some (t, u, x) => observed_cut t u x | None => none_two end.

(** ** The gateway is right in each *)
Definition refused_late (a : answer) : bool := existsb (fun st => if answer_eq a (own_of (B "GET") st) then true else false) [502; 503].
Lemma refused_late_ok a : refused_late a = true -> refusal a.
Proof.
  unfold refused_late. rewrite existsb_exists. intros (st & I & H). destruct (answer_eq _ _) as [->|]; [|discriminate]. exists (B "GET"), st. split; [|reflexivity]. destruct I as [<-|[<-|[]]]; lia.
Qed.
Definition correct_cut (t : list event) (u : list note) (x : cut) : bool :=
  correct t (x_core x) && forallb (fun p => refused_late (snd p)) (x_fail x) &&
  forallb (fun e => match e with
    | NFail i => forallb (fun p => negb (fst p =? i) || (length (c_got (g_up (y_g (x_core x)))) <=? snd p)) (fwd_pairs t)
    | NDrop i n => paired_in t i n && given_up (gw_seen (x_core x)) i end) u.
Lemma correct_cut_ok t u x : correct_cut t u x = true -> CorrectAbort t u x.
Proof.
  unfold correct_cut. rewrite !andb_true_iff, !forallb_forall. intros [[H1 H2] H3]. constructor.
  - exact (correct_ok _ _ H1).
  - intros i a E. unfold failed in E. destruct (find _ _) as [[j a']|] eqn:Fd; [|discriminate]. injection E as <-. apply find_some in Fd as [I _]. exact (refused_late_ok _ (H2 _ I)).
  - intros i n I Fw. specialize (H3 _ I). cbn in H3. rewrite forallb_forall in H3. specialize (H3 _ Fw). cbn [fst snd] in H3. rewrite Nat.eqb_refl in H3. now apply Nat.leb_le in H3.
  - intros i n I. specialize (H3 _ I). cbn in H3. apply andb_true_iff in H3 as [A G]. split; [exact (paired_in_ok _ _ _ A)|exact G].
Qed.
(** The run exists, its gateway is right, and the run has the property. *)
Definition shown (jobs : list job) (ps : list plan) (P : list event -> list note -> cut -> Prop) : Prop :=
  exists t u x, ran_as jobs ps = Some (t, u, x) /\ Run jobs t u x /\ CorrectAbort t u x /\ P t u x.
Definition test (jobs : list job) (ps : list plan) (f : list event -> list note -> cut -> bool) : bool := match ran_as jobs ps with Some (t, u, x) => correct_cut t u x && f t u x | None => false end.
Lemma shown_of jobs ps f (P : list event -> list note -> cut -> Prop) : test jobs ps f = true -> (forall t u x, Run jobs t u x -> CorrectAbort t u x -> f t u x = true -> P t u x) -> shown jobs ps P.
Proof.
  unfold test. intros H K. destruct (ran_as jobs ps) as [[[t u] x]|] eqn:E; [|discriminate H]. apply andb_true_iff in H as [H1 H2]. apply correct_cut_ok in H1. pose proof (ran_as_run _ _ _ _ _ E) as R. exists t, u, x. auto.
Qed.
Definition safe_one (t : list event) (u : list note) (x : cut) := TSafe J21 (observed_cut t u x).
(** That there is no conflict is [abort_consistent]'s; what is left to
    see of a run is that nothing is missing. *)
Lemma shown_safe jobs ps o : test jobs ps (fun _ _ _ => true) = true -> sight (ran_as jobs ps) = o -> TComplete J21 o -> shown jobs ps safe_one.
Proof.
  unfold test. intros H E S. destruct (ran_as jobs ps) as [[[t u] x]|] eqn:R; [|discriminate H]. rewrite andb_true_r in H. apply correct_cut_ok in H. pose proof (ran_as_run _ _ _ _ _ R) as Rn. cbn [sight] in E. subst o.
  exists t, u, x. split; [exact R|]. split; [exact Rn|]. split; [exact H|]. destruct (abort_consistent _ _ _ _ Rn H) as [W N]. exact (conj W (conj N S)).
Qed.

(** ** Safe: nothing is missing *)
Ltac given := let X := fresh in let Fx := fresh in let S := fresh in
  intros ? X Fx ? S; vm_compute in X; inl2; clean; cbr; clean; first [left; relayed_wit | right; right; split; [cbn; tauto|exists 1, 0; split; [reflexivity|split; [cbn; tauto|left; vm_compute; reflexivity]]]].
Ltac answered_ := let K := fresh in intros ? K; vm_compute in K; inl2; clean;
  first [left; eexists; cbn; tauto | right; eexists; split; [vm_compute; left; reflexivity|split; [reflexivity|split; [cbn; tauto|reflexivity]]]
    | right; eexists; split; [vm_compute; right; left; reflexivity|split; [reflexivity|split; [cbn; tauto|reflexivity]]]].
Lemma hcomplete_of o : Complete hfull hfinal (xone o) -> MethFull o -> bp (hq o) = None -> bp (hr o) = None -> HComplete o.
Proof. intros [E F] M P Q. exact (conj E (conj M (hfinished_of _ F P Q))). Qed.
Ltac nothing_missing := split; [apply (completeb_ok vfull1 final1 fullb1 fullb1_ok); vm_compute; reflexivity|
  split; [apply hcomplete_of; [apply (completeb_ok hfull hfinal hfullb hfullb_ok); vm_compute; reflexivity|meth|reflexivity|reflexivity]|
  split; [reflexivity|split; [reflexivity|split; [sourced|split; [answered_|split; [no_open|given]]]]]]].
Definition o_after := Eval vm_compute in sight (ran_as one closed_after).
Definition o_between := Eval vm_compute in sight (ran_as twice closed_between).
Definition o_sent := Eval vm_compute in sight (ran_as one cancel_sent).
Definition o_settled := Eval vm_compute in sight (ran_as one cancel_settled).
Definition o_late := Eval vm_compute in sight (ran_as one cancel_late).
Definition o_early := Eval vm_compute in sight (ran_as one closed_early).
Definition o_reset := Eval vm_compute in sight (ran_as one closed_reset).
Definition o_half := Eval vm_compute in sight (ran_as one closed_half).
Theorem closed_after_safe : shown one closed_after safe_one.
Proof. apply (shown_safe _ _ o_after); [vm_compute; reflexivity|vm_compute; reflexivity|nothing_missing]. Qed.
Theorem closed_between_safe : shown twice closed_between safe_one.
Proof. apply (shown_safe _ _ o_between); [vm_compute; reflexivity|vm_compute; reflexivity|nothing_missing]. Qed.
Theorem cancel_sent_safe : shown one cancel_sent safe_one.
Proof. apply (shown_safe _ _ o_sent); [vm_compute; reflexivity|vm_compute; reflexivity|nothing_missing]. Qed.
Theorem cancel_settled_safe : shown one cancel_settled safe_one.
Proof. apply (shown_safe _ _ o_settled); [vm_compute; reflexivity|vm_compute; reflexivity|nothing_missing]. Qed.
Theorem cancel_late_safe : shown one cancel_late safe_one.
Proof. apply (shown_safe _ _ o_late); [vm_compute; reflexivity|vm_compute; reflexivity|nothing_missing]. Qed.
Theorem closed_early_safe : shown one closed_early safe_one.
Proof. apply (shown_safe _ _ o_early); [vm_compute; reflexivity|vm_compute; reflexivity|nothing_missing]. Qed.
Theorem closed_reset_safe : shown one closed_reset safe_one.
Proof. apply (shown_safe _ _ o_reset); [vm_compute; reflexivity|vm_compute; reflexivity|nothing_missing]. Qed.
Theorem closed_half_safe : shown one closed_half safe_one.
Proof. apply (shown_safe _ _ o_half); [vm_compute; reflexivity|vm_compute; reflexivity|nothing_missing]. Qed.

(** ** Gaps, each by its general cause *)
Definition gap_one (t : list event) (u : list note) (x : cut) := TGap J21 (observed_cut t u x).
Theorem cancel_half_gap : shown post cancel_half (fun t u x => in_progress (cl_seen (x_core x)) HFH2State.Local /\ in_progress (gw_seen (x_core x)) HFH2State.Local /\ gap_one t u x).
Proof.
  apply (shown_of _ _ (fun _ _ x => begun_only (cl_seen (x_core x)) HFH2State.Local && begun_only (gw_seen (x_core x)) HFH2State.Local)); [vm_compute; reflexivity|].
  intros t u x R C H. apply andb_true_iff in H as [H1 H2]. apply begun_only_ok in H1, H2. split; [exact H1|]. split; [exact H2|]. exact (cut_message_gap _ _ _ _ _ R C (or_introl H1)).
Qed.
(** The gateway has written its whole answer; only the client's reading was cut short. *)
Theorem cancel_reading_gap : shown one cancel_reading (fun t u x => done_on (gw_seen (x_core x)) HFH2State.Remote 1 = true /\ in_progress (cl_seen (x_core x)) HFH2State.Remote /\ gap_one t u x).
Proof.
  apply (shown_of _ _ (fun _ _ x => done_on (gw_seen (x_core x)) HFH2State.Remote 1 && begun_only (cl_seen (x_core x)) HFH2State.Remote)); [vm_compute; reflexivity|].
  intros t u x R C H. apply andb_true_iff in H as [H1 H2]. apply begun_only_ok in H2. split; [exact H1|]. split; [exact H2|]. exact (cut_message_gap _ _ _ _ _ R C (or_introl H2)).
Qed.
Theorem cancel_unsent_gap : shown one cancel_unsent (fun t u x => given_up (gw_seen (x_core x)) 1 = true /\ gap_one t u x).
Proof.
  apply (shown_of _ _ (fun t _ x => given_up (gw_seen (x_core x)) 1 && done_on (gw_seen (x_core x)) HFH2State.Local 1 && negb (done_on (gw_seen (x_core x)) HFH2State.Remote 1) && none_left (fwd_pairs t))); [vm_compute; reflexivity|].
  intros t u x R C H. rewrite !andb_true_iff in H. destruct H as [[[H1 H2] H3] H4]. apply negb_true_iff in H3. apply none_left_ok in H4. split; [exact H1|]. refine (unserved_gap _ _ _ _ 1 R C H2 _ H3). rewrite H4. intros n [].
Qed.
Theorem closed_untaken_gap : shown one closed_untaken (fun t u x => done_on (cl_seen (x_core x)) HFH2State.Remote 1 = true /\ gap_one t u x).
Proof.
  apply (shown_of _ _ (fun _ _ x => done_on (cl_seen (x_core x)) HFH2State.Remote 1 && (length (s_log (y_o (x_core x))) =? 0) && (length (c_sent (g_up (y_g (x_core x)))) =? 1) && none_left (c_left (g_up (y_g (x_core x)))))); [vm_compute; reflexivity|].
  intros t u x R C H. rewrite !andb_true_iff in H. destruct H as [[[H1 H2] H3] H4]. apply Nat.eqb_eq in H2, H3. apply none_left_ok in H4. split; [exact H1|]. refine (untaken_gap _ _ _ _ 0 R C _ H4). rewrite H2, H3. lia.
Qed.

(** ** No status that the gateway can know closes the third gap
    Two runs: the origin took the request and closed, or closed without
    taking it.  The gateway is in the same state in both, so whatever it
    says of its request it says in both.  If it says [Aborted], the first
    run is a conflict: the origin read to its end a request that its writer
    did not end.  If it says anything else, the second is not complete.
    What is missing is on the origin's side: that the request was never
    taken. *)
Definition says (s : st) (o : hobs) : hobs := HObs (hq o) (hr o) (hcomp o) [(0, s)] (hcr o) (hsq o) (hsr o) (hpc o) (hps o) (hclose o).
Definition untaken := ask 1 ++ forward 1 ++ [Do (AStep (GUpWrite 44)); Do AClose; Do ASeeEnd].
Definition gate_of (r : option state) := match r with Some (_, _, x) => Some (y_g (x_core x), x_end x) | None => None end.
Definition b_taken := Eval vm_compute in tb (sight (ran_as one (take_and_close 0))).
Definition b_untaken := Eval vm_compute in tb (sight (ran_as one untaken)).
Lemma no_status s : ~ (HComplete (says s b_untaken) /\ ~ HConflict (says s b_taken)).
Proof.
  intros [(_ & _ & (_ & _ & K & _)) N]. assert (E : s = Aborted).
  { destruct (K 0 ltac:(vm_compute; left; reflexivity)) as [([] & _)|(_ & [Z|Z])].
    - cbn in Z. now injection Z.
    - destruct Z as (pre & z & prew & y & _ & _ & _ & Ew & _). cbn in Ew. destruct prew; discriminate Ew. }
  subst s. apply N. split.
  - left. right. right. right. right. left. exists 0, Aborted. split; [reflexivity|]. split; [reflexivity|discriminate].
  - intros k (pre & z & _ & _ & Er & _). cbn in Er. destruct pre; discriminate Er.
Qed.
Theorem gateway_cannot_say : exists t u x t' u' x', Run one t u x /\ Run one t' u' x' /\ CorrectAbort t u x /\ CorrectAbort t' u' x' /\ y_g (x_core x) = y_g (x_core x') /\ x_end x = x_end x' /\
  forall s, ~ (HComplete (says s (hopB_cut t' x')) /\ ~ HConflict (says s (hopB_cut t x))).
Proof.
  assert (T1 : test one (take_and_close 0) (fun _ _ _ => true) = true) by (vm_compute; reflexivity). assert (T2 : test one untaken (fun _ _ _ => true) = true) by (vm_compute; reflexivity).
  assert (G : gate_of (ran_as one (take_and_close 0)) = gate_of (ran_as one untaken)) by (vm_compute; reflexivity).
  assert (E1 : tb (sight (ran_as one (take_and_close 0))) = b_taken) by (vm_compute; reflexivity). assert (E2 : tb (sight (ran_as one untaken)) = b_untaken) by (vm_compute; reflexivity).
  unfold test in *. destruct (ran_as one (take_and_close 0)) as [[[t u] x]|] eqn:R; [|discriminate T1]. destruct (ran_as one untaken) as [[[t' u'] x']|] eqn:R'; [|discriminate T2]. rewrite andb_true_r in T1, T2.
  exists t, u, x, t', u', x'. split; [exact (ran_as_run _ _ _ _ _ R)|]. split; [exact (ran_as_run _ _ _ _ _ R')|]. split; [exact (correct_cut_ok _ _ _ T1)|]. split; [exact (correct_cut_ok _ _ _ T2)|].
  injection G as G1 G2. split; [exact G1|]. split; [exact G2|]. cbn [sight observed_cut tb] in E1, E2. rewrite E1, E2. exact no_status.
Qed.

(** ** An abort hides no wrong pairing
    The client gives up its first stream; the gateway then answers the
    second with the response to the first. *)
Definition misrouted := ask 1 ++ ask 3 ++ forward 1 ++ [Do (AStep (GUpWrite 44))] ++ forward 3 ++ cancel 1 ++ [Flow; Do (AStep (GRelay 3 0))] ++ answers 3 ++ hears.
Definition o_misrouted := Eval vm_compute in sight (ran_as twice misrouted).
Lemma misrouted_shape : Assoc J21 o_misrouted /\ TViol J21 o_misrouted.
Proof.
  assert (A : Assoc J21 o_misrouted).
  { split; [reflexivity|]. eexists; exists (0, 0); eexists; exists 3, 0.
    split; [vm_compute; left; reflexivity|split; [reflexivity|split; [vm_compute; left; reflexivity|split; [vm_compute; left; reflexivity|split; [reflexivity|split; [reflexivity|]]]]]]. cbn. intros H. inl2; clean. }
  split; [exact A|]. split; [|right; right; right; left; exact A].
  assert (Bb : JSafe h1p (tb o_misrouted)) by hop_two. split; [apply wfb_ok; vm_compute; reflexivity|]. split; [exact (proj1 Bb)|]. split; apply inodup_ok; vm_compute; reflexivity.
Qed.
Theorem misrouted_viol : exists t u x, Run twice t u x /\ given_up (gw_seen (x_core x)) 1 = true /\ Assoc J21 (observed_cut t u x) /\ TViol J21 (observed_cut t u x).
Proof.
  assert (E : sight (ran_as twice misrouted) = o_misrouted) by (vm_compute; reflexivity).
  assert (G : match ran_as twice misrouted with Some (_, _, x) => given_up (gw_seen (x_core x)) 1 | None => false end = true) by (vm_compute; reflexivity).
  destruct (ran_as twice misrouted) as [[[t u] x]|] eqn:R; [|discriminate G]. exists t, u, x. split; [exact (ran_as_run _ _ _ _ _ R)|]. split; [exact G|]. cbn [sight] in E. rewrite E. exact misrouted_shape.
Qed.
