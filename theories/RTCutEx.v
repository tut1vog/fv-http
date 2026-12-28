(** * RT-III-B: the gaps of RT-III-A one by one, as executions

    - A gap of the state observed need not last ([asking_recovers],
      [unsent_recovers], [untaken_recovers]): one run for each of the
      three causes, a gap when observed and safe later.  In the second
      the stream is reset already: the gateway may still send the request
      on and drop the response.
    - A premise on the state observed is no premise on the moment
      ([dropped_early]), and leaves one response with two dispositions
      ([dropped_twice], [dropped_and_replaced]).  None of the three is a
      run of [RTSettled]'s desk; the twelve aborts of [RTAbortEx] all are
      ([twelve_at_the_desk]).
    - The four gaps ([half_forgotten], [part_as_whole], [reading_over],
      [left_for_good], [untaken_if_aborted]): what is on record, and what
      happens when it is written into the fields there are. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Response HFUri HFSeq HFServerConn HFClientConn HFH2AuditSession RefH2Watch RefH2Run XOne XOneView XOneH1B XOneH1Ex XOneH2 XOneDec XTwo XTwoHF RTSys RTObs RTEx RTGen RTConv RTProxy RTHops RTRight RTRightEx RTAbort RTAbortObs RTAbortEx RTStages RTSettled RTCut.
From FvHttp Require HFH2State HFH2Message RefH2 RefH2Duo.
Import ListNotations String.StringSyntax.
Local Abbreviation length := List.length.

(** ** Gaps that pass *)
Lemma follow_app jobs a : forall b s, follow jobs (a ++ b) s = match follow jobs a s with Some s' => follow jobs b s' | None => None end.
Proof. induction a as [|[c|] a IH]; intros b s; cbn [Datatypes.app follow]; [reflexivity| |apply IH]. destruct s as [[t u] x]. destruct (acts jobs c x) as [[[x' es] ns]|]; [apply IH|reflexivity]. Qed.
Definition onward_ jobs (s s' : state) := let '(t, u, x) := s in let '(t', u', x') := s' in Onward jobs t u x t' u' x'.
Lemma onward_trans jobs t u x t1 u1 x1 t2 u2 x2 : Onward jobs t u x t1 u1 x1 -> Onward jobs t1 u1 x1 t2 u2 x2 -> Onward jobs t u x t2 u2 x2.
Proof. intros A. induction 1 as [|t3 u3 x3 a x4 es ns _ IH Ac]; [exact A|exact (On_act _ _ _ _ _ _ _ _ _ _ _ IH Ac)]. Qed.
Lemma flow_onward jobs n : forall s, onward_ jobs s (flow jobs n s).
Proof.
  induction n as [|n IH]; intros [[t u] x]; [constructor|]. cbn [flow]. destruct (first_act _ _ _) as [[[x' es] ns]|] eqn:F; [|constructor]. apply first_act_ok in F as (a & F). specialize (IH (t ++ es, u ++ ns, x')).
  unfold onward_ in *. destruct (flow jobs n _) as [[t2 u2] x2]. exact (onward_trans _ _ _ _ _ _ _ _ _ _ (On_act _ _ _ _ _ _ _ _ _ _ _ (On_here _ _ _ _) F) IH).
Qed.
Lemma follow_onward jobs ps : forall s s', follow jobs ps s = Some s' -> onward_ jobs s s'.
Proof.
  induction ps as [|[a|] ps IH]; intros s s' E; cbn [follow] in E.
  - injection E as <-. destruct s as [[t u] x]. constructor.
  - destruct s as [[t u] x]. destruct (acts jobs a x) as [[[x' es] ns]|] eqn:A; [|discriminate]. specialize (IH _ _ E). unfold onward_ in *. destruct s' as [[t2 u2] x2]. exact (onward_trans _ _ _ _ _ _ _ _ _ _ (On_act _ _ _ _ _ _ _ _ _ _ _ (On_here _ _ _ _) A) IH).
  - pose proof (flow_onward jobs 40 s) as F. specialize (IH _ _ E). unfold onward_ in *. destruct s as [[t u] x], (flow jobs 40 _) as [[t1 u1] x1], s' as [[t2 u2] x2]. exact (onward_trans _ _ _ _ _ _ _ _ _ _ F IH).
Qed.
(** The run [ps] ends in a gap, and [ps ++ qs] is safe. *)
Definition recovers (jobs : list job) (ps qs : list plan) (P : cut -> Prop) : Prop :=
  exists t u x t' u' x', ran_as jobs ps = Some (t, u, x) /\ Run jobs t u x /\ CorrectAbort t u x /\ P x /\ TGap J21 (observed_cut t u x) /\
    Onward jobs t u x t' u' x' /\ CorrectAbort t' u' x' /\ TSafe J21 (observed_cut t' u' x').
Lemma recovers_of jobs ps qs P : shown jobs ps (fun t u x => P x /\ gap_one t u x) -> shown jobs (ps ++ qs) safe_one -> recovers jobs ps qs P.
Proof.
  intros (t & u & x & E & R & C & Px & G) (t' & u' & x' & E' & _ & C' & S). exists t, u, x, t', u', x'. repeat (split; [assumption|]). split; [|split; assumption].
  unfold ran_as in *. destruct (begin jobs) as [x0|]; [|discriminate]. rewrite follow_app, E in E'. exact (follow_onward _ _ _ _ E').
Qed.
Definition served i n := forward i ++ [Flow; Do (AStep (GRelay i n))] ++ answers i ++ hears.
(** The request is half written: [cancel_half] without the reset. *)
Definition asking := [Do (AAsk 1 whole_of); Do (AAsk 1 2); Do AHearG; Do AHearG].
Definition asked_on := [Do (AAsk 1 whole_of); Do AHearG] ++ served 1 0.
Definition o_asked := Eval vm_compute in sight (ran_as post (asking ++ asked_on)).
Theorem asking_recovers : recovers post asking asked_on (fun x => in_progress (gw_seen (x_core x)) HFH2State.Local).
Proof.
  apply recovers_of.
  - apply (shown_of _ _ (fun _ _ x => begun_only (gw_seen (x_core x)) HFH2State.Local)); [vm_compute; reflexivity|]. intros t u x R C H. apply begun_only_ok in H. split; [exact H|exact (cut_message_gap _ _ _ _ _ R C (or_intror H))].
  - apply (shown_safe _ _ o_asked); [vm_compute; reflexivity|vm_compute; reflexivity|nothing_missing].
Qed.
(** The request is read and its stream reset; the gateway sends it on all
    the same. *)
Definition sent_late := forward 1 ++ [Flow; Do (ADrop 1 0)].
Definition o_late_sent := Eval vm_compute in sight (ran_as one (cancel_unsent ++ sent_late)).
Theorem unsent_recovers : recovers one cancel_unsent sent_late (fun x => given_up (gw_seen (x_core x)) 1 = true).
Proof. apply recovers_of; [exact cancel_unsent_gap|]. apply (shown_safe _ _ o_late_sent); [vm_compute; reflexivity|vm_compute; reflexivity|nothing_missing]. Qed.
(** The request is written upstream and not yet taken. *)
Definition waiting := ask 1 ++ forward 1 ++ [Do (AStep (GUpWrite 44))].
Definition served_on := [Flow; Do (AStep (GRelay 1 0))] ++ answers 1 ++ hears.
Definition o_waiting := Eval vm_compute in sight (ran_as one (waiting ++ served_on)).
Theorem untaken_recovers : recovers one waiting served_on (fun x => x_shut x = false).
Proof.
  apply recovers_of.
  - apply (shown_of _ _ (fun _ _ x => negb (x_shut x) && (length (s_log (y_o (x_core x))) =? 0) && (length (c_sent (g_up (y_g (x_core x)))) =? 1) && none_left (c_left (g_up (y_g (x_core x)))))); [vm_compute; reflexivity|].
    intros t u x R C H. rewrite !andb_true_iff in H. destruct H as [[[H1 H2] H3] H4]. apply negb_true_iff in H1. apply Nat.eqb_eq in H2, H3. apply none_left_ok in H4. split; [exact H1|]. refine (untaken_gap _ _ _ _ 0 R C _ H4). rewrite H2, H3. lia.
  - apply (shown_safe _ _ o_waiting); [vm_compute; reflexivity|vm_compute; reflexivity|nothing_missing].
Qed.

(** ** When, and how often, a response is dropped *)
(** Dropped first, reset afterwards.  At the end every condition of
    [CorrectAbort] holds; at the moment of the drop [ca_drops] does not. *)
Definition too_early := ask 1 ++ forward 1 ++ [Flow; Do (ADrop 1 0)].
Theorem dropped_early : exists t u x t' u' x', Run one t u x /\ In (NDrop 1 0) u /\ given_up (gw_seen (x_core x)) 1 = false /\ ~ CorrectAbort t u x /\ Onward one t u x t' u' x' /\ CorrectAbort t' u' x'.
Proof.
  assert (H1 : match ran_as one too_early with Some (t, u, x) => negb (given_up (gw_seen (x_core x)) 1) && existsb (fun e => match e with NDrop 1 0 => true | _ => false end) u | None => false end = true) by (vm_compute; reflexivity).
  assert (H2 : test one (too_early ++ cancel 1) (fun _ _ _ => true) = true) by (vm_compute; reflexivity).
  destruct (ran_as one too_early) as [[[t u] x]|] eqn:E; [|discriminate H1]. apply andb_true_iff in H1 as [G D]. apply negb_true_iff in G. apply existsb_exists in D as (e & I & D). destruct e as [|[|[|]] [|]]; try discriminate D.
  unfold test in H2. destruct (ran_as one (too_early ++ cancel 1)) as [[[t' u'] x']|] eqn:E'; [|discriminate H2]. rewrite andb_true_r in H2.
  exists t, u, x, t', u', x'. split; [exact (ran_as_run _ _ _ _ _ E)|]. split; [exact I|]. split; [exact G|]. split; [intros C; pose proof (proj2 (ca_drops _ _ _ C _ _ I)); congruence|].
  split; [|exact (correct_cut_ok _ _ _ H2)]. unfold ran_as in *. destruct (begin one) as [x0|]; [|discriminate]. rewrite follow_app, E in E'. exact (follow_onward _ _ _ _ E').
Qed.
(** [CorrectAbort] allows both of these. *)
Theorem dropped_twice : shown one (cancel_sent ++ [Do (ADrop 1 0)]) (fun t u x => dropped u = [0; 0]).
Proof.
  apply (shown_of _ _ (fun _ u _ => if list_eq_dec Nat.eq_dec (dropped u) [0; 0] then true else false)); [vm_compute; reflexivity|]. intros t u x _ _ H. destruct (list_eq_dec _ _ _); [assumption|discriminate].
Qed.
Definition chunky := [get (B "/chunk")].
Definition both_fates := ask 1 ++ forward 1 ++ cancel 1 ++ [Flow; Do (ADrop 1 0); Do (AStep (GReplace 1 0 502))].
Definition fate_eq (a b : iid * disp) : {a = b} + {a <> b}.
Proof. repeat decide equality. Defined.
Theorem dropped_and_replaced : shown chunky both_fates (fun t u x => In ((0, 0), Replaced) (fates_cut t u x) /\ In ((0, 0), Abandoned) (fates_cut t u x)).
Proof.
  apply (shown_of _ _ (fun t u x => (if in_dec fate_eq ((0, 0), Replaced) (fates_cut t u x) then true else false) && (if in_dec fate_eq ((0, 0), Abandoned) (fates_cut t u x) then true else false))); [vm_compute; reflexivity|].
  intros t u x _ _ H. destruct (in_dec _ _ _); [|discriminate]. destruct (in_dec _ _ _); [|discriminate]. auto.
Qed.
(** *** Schedules at the desk *)
Definition desk_act jobs (a : act) (s : desk) := deed jobs (Act a) s.
Fixpoint first_deed (jobs : list job) (l : list act) (s : desk) : option desk := match l with [] => None | a :: l => match desk_act jobs a s with Some r => Some r | None => first_deed jobs l s end end.
Fixpoint desk_flow jobs n s := match n with 0 => s | S n => match first_deed jobs (upstream (k_x s)) s with Some s' => desk_flow jobs n s' | None => s end end.
Fixpoint desk_follow jobs (ps : list plan) (s : desk) : option desk :=
  match ps with [] => Some s | Flow :: ps => desk_follow jobs ps (desk_flow jobs 40 s) | Do a :: ps => match desk_act jobs a s with Some s' => desk_follow jobs ps s' | None => None end end.
Definition at_desk jobs ps := match open_desk jobs with Some s => desk_follow jobs ps s | None => None end.
Lemma first_deed_ok jobs l s s' : first_deed jobs l s = Some s' -> Deeds jobs s s'.
Proof. induction l as [|a l IH]; cbn [first_deed]; [discriminate|]. destruct (desk_act jobs a s) eqn:E; [|exact IH]. intros [= <-]. exact (De_more _ _ _ _ _ (De_here _ _) E). Qed.
Lemma desk_flow_ok jobs n : forall s, Deeds jobs s (desk_flow jobs n s).
Proof. induction n as [|n IH]; intros s; [constructor|]. cbn [desk_flow]. destruct (first_deed _ _ _) as [s'|] eqn:E; [|constructor]. exact (deeds_trans _ _ _ _ (first_deed_ok _ _ _ _ E) (IH s')). Qed.
Lemma desk_follow_ok jobs ps : forall s s', desk_follow jobs ps s = Some s' -> Deeds jobs s s'.
Proof.
  induction ps as [|[a|] ps IH]; intros s s' E; cbn [desk_follow] in E; [injection E as <-; constructor| |exact (deeds_trans _ _ _ _ (desk_flow_ok _ 40 s) (IH _ _ E))].
  destruct (desk_act jobs a s) as [z|] eqn:D; [|discriminate]. exact (deeds_trans _ _ _ _ (De_more _ _ _ _ _ (De_here _ _) D) (IH _ _ E)).
Qed.
Theorem at_desk_at jobs ps s : at_desk jobs ps = Some s -> At jobs s.
Proof. unfold at_desk. destruct (open_desk jobs) as [z|] eqn:O; [|discriminate]. intros E. exists z. split; [exact O|exact (desk_follow_ok _ _ _ _ E)]. Qed.
Definition desk_state (r : option desk) : option state := match r with Some s => Some (k_t s, k_u s, k_x s) | None => None end.
Definition twelve := [(one, closed_after); (twice, closed_between); (post, cancel_half); (one, cancel_unsent); (one, cancel_sent); (one, cancel_settled); (one, cancel_reading); (one, cancel_late); (one, closed_early); (one, closed_reset); (one, closed_untaken); (one, closed_half)].
(** The conditions of the desk leave out none of the lawful aborts. *)
Theorem twelve_at_the_desk : Forall (fun p => ran_as (fst p) (snd p) <> None /\ desk_state (at_desk (fst p) (snd p)) = ran_as (fst p) (snd p)) twelve.
Proof. unfold twelve. repeat (apply Forall_cons; [split; [vm_compute; discriminate|vm_compute; reflexivity]|]). apply Forall_nil. Qed.
Lemma right_desk s : correct_cut (k_t s) (k_u s) (k_x s) = true -> RightDesk s.
Proof. intros H. apply correct_cut_ok in H as [H1 H2 H3 _]. constructor; assumption. Qed.

(** ** The four gaps *)
Definition over_sight (r : option state) := match r with Some (t, u, x) => observed_over t u x | None => none_two end.
Definition cuts_of (r : option state) := match r with Some (_, _, x) => cuts x | None => [] end.
Definition safe_over (t : list event) (u : list note) (x : cut) := TSafe J21 (observed_over t u x).
Lemma shown_over jobs ps o : test jobs ps (fun _ _ _ => true) = true -> over_sight (ran_as jobs ps) = o -> TComplete J21 o -> shown jobs ps safe_over.
Proof.
  unfold test. intros H E S. destruct (ran_as jobs ps) as [[[t u] x]|] eqn:R; [|discriminate H]. rewrite andb_true_r in H. apply correct_cut_ok in H. pose proof (ran_as_run _ _ _ _ _ R) as Rn. cbn [over_sight] in E. subst o.
  exists t, u, x. split; [exact R|]. split; [exact Rn|]. split; [exact H|]. destruct (over_consistent _ _ _ _ Rn H) as [W N]. exact (conj W (conj N S)).
Qed.
(** *** 1. [cancel_half]: a request cut short
    Left out, with the direction counted as recorded: safe, and the same
    observation as of a connection on which nothing was ever sent.  What
    happened is in [cuts] only. *)
Definition o_nothing := Eval vm_compute in over_sight (ran_as post []).
Theorem half_forgotten : over_sight (ran_as post cancel_half) = over_sight (ran_as post []) /\ TSafe J21 (over_sight (ran_as post cancel_half)) /\
  length (cuts_of (ran_as post cancel_half)) = 2 /\ cuts_of (ran_as post []) = [].
Proof.
  assert (E : over_sight (ran_as post cancel_half) = o_nothing) by (vm_compute; reflexivity). assert (E0 : over_sight (ran_as post []) = o_nothing) by (vm_compute; reflexivity).
  split; [now rewrite E, E0|]. split; [|split; vm_compute; reflexivity].
  destruct (shown_over post cancel_half o_nothing) as (t & u & x & R & _ & _ & S); [vm_compute; reflexivity|exact E|nothing_missing|]. rewrite R. exact S.
Qed.
(** Written down as a message of what there is of it: the record does not
    show that its end is missing. *)
Theorem view_forgets_end f g h d : h2req [HFH2Frames.Head false h; HFH2Frames.Chunk f d] = h2req [HFH2Frames.Head false h; HFH2Frames.Chunk g d].
Proof. reflexivity. Qed.
Definition as_whole (x : cut) (i : nat) : @obs view1 :=
  let both := [(i, Aborted)] in
  match h2req (written x Asking i), h2req (read x Asking i) with
  | Some a, Some b => Obs (Dir [Wr (i, 0) (Some i) a] [Rd 0 (Some i) (Some (i, 0)) b] true true) (Dir [] [] true true) both both both both FromHF FromHF
  | _, _ => Obs (Dir [] [] true true) (Dir [] [] true true) [] [] [] [] FromHF FromHF end.
(** And a lawful run becomes a violation: the gateway resets the stream
    with the head read and some content under way, so the two ends have
    different parts of one message. *)
Definition refuse_half := [Do (AAsk 1 whole_of); Do (AAsk 1 2); Do AHearG; Do (AReset 1); Do AHearG; Do AHearC].
Definition o_part := Eval vm_compute in match ran_as post refuse_half with Some (_, _, x) => as_whole x 1 | None => ta none_two end.
Theorem part_as_whole : shown post refuse_half (fun t u x => Viol vok1 final1 (as_whole x 1) /\ gap_one t u x).
Proof.
  assert (V : Viol vok1 final1 o_part).
  { split; [apply wfb_ok; vm_compute; reflexivity|]. left. right. left. eexists. eexists. split; [vm_compute; left; reflexivity|]. split; [vm_compute; left; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    cbn [wv rv]. intros (_ & _ & _ & _ & C & _). specialize (C _ _ eq_refl eq_refl). discriminate C. }
  assert (E : match ran_as post refuse_half with Some (_, _, x) => as_whole x 1 | None => ta none_two end = o_part) by (vm_compute; reflexivity).
  assert (T : test post refuse_half (fun _ _ x => begun_only (cl_seen (x_core x)) HFH2State.Local) = true) by (vm_compute; reflexivity).
  destruct (shown_of post refuse_half _ (fun t u x => gap_one t u x) T) as (t & u & x & R & Rn & C & G); [intros t u x R C H; apply begun_only_ok in H; exact (cut_message_gap _ _ _ _ _ R C (or_introl H))|].
  exists t, u, x. split; [exact R|]. split; [exact Rn|]. split; [exact C|]. split; [|exact G]. rewrite R in E. rewrite E. exact V.
Qed.
(** *** 2. [cancel_reading]: a response cut short at the reader
    Its exchange has a request, so HCC-X has a place for the abort, and
    the response written has a record.  Only our flag made this a gap. *)
Definition o_reading := Eval vm_compute in over_sight (ran_as one cancel_reading).
Theorem reading_over : shown one cancel_reading (fun t u x => safe_over t u x /\ lookup (cr (ta (observed_over t u x))) 1 = Some Aborted /\ map q_way (cuts x) = [Answering] /\ map q_reads (cuts x) = [true]).
Proof.
  destruct (shown_over one cancel_reading o_reading) as (t & u & x & R & Rn & C & S); [vm_compute; reflexivity|vm_compute; reflexivity|nothing_missing|].
  exists t, u, x. split; [exact R|]. split; [exact Rn|]. split; [exact C|]. split; [exact S|].
  assert (E : match ran_as one cancel_reading with Some (t, u, x) => lookup (cr (ta (observed_over t u x))) 1 = Some Aborted /\ map q_way (cuts x) = [Answering] /\ map q_reads (cuts x) = [true] | None => False end) by (vm_compute; repeat split).
  rewrite R in E. exact E.
Qed.
(** *** 3. [cancel_unsent]: a request given up
    With the act on record the gap is for good. *)
Definition left_one := match at_desk one cancel_unsent with Some s => deed one (Leave 1) s | None => None end.
Theorem left_for_good : exists s, left_one = Some s /\ At one s /\ In 1 (k_left s) /\ RightDesk s /\ forall s', Deeds one s s' -> RightDesk s' -> TGap J21 (observed_cut (k_t s') (k_u s') (k_x s')).
Proof.
  assert (H : match left_one with Some s => correct_cut (k_t s) (k_u s) (k_x s) && held 1 (k_left s) | None => false end = true) by (vm_compute; reflexivity).
  destruct left_one as [s|] eqn:E; [|discriminate H]. apply andb_true_iff in H as [H1 H2]. apply held_in in H2. exists s.
  assert (A : At one s).
  { unfold left_one in E. destruct (at_desk one cancel_unsent) as [z|] eqn:Z; [|discriminate]. destruct (at_desk_at _ _ _ Z) as (z0 & O & D). exists z0. split; [exact O|exact (De_more _ _ _ _ _ D E)]. }
  split; [reflexivity|]. split; [exact A|]. split; [exact H2|]. split; [exact (right_desk _ H1)|]. intros s' D C. exact (left_gap _ _ _ _ A H2 D C).
Qed.
(** *** 4. [closed_untaken]: a request sent whole and never taken
    The gateway wrote all of it, and the origin has closed without taking
    it: both are facts of the state.  With the gateway's record changed to
    say that it did not finish, the hop is safe; as it stands, it is not
    complete ([untaken_needs_abort]). *)
Definition o_if := Eval vm_compute in says Aborted b_untaken.
Theorem untaken_if_aborted : shown one untaken (fun t u x => c_left (g_up (y_g (x_core x))) = [] /\ x_shut x = true /\ s_log (y_o (x_core x)) = [] /\ lookup (hcq (hopB_cut t x)) 0 = Some Ended /\ ~ HComplete (hopB_cut t x) /\ HSafe (says Aborted (hopB_cut t x))).
Proof.
  assert (T : test one untaken (fun _ _ _ => true) = true) by (vm_compute; reflexivity).
  assert (E : match ran_as one untaken with Some (t, u, x) => c_left (g_up (y_g (x_core x))) = [] /\ x_shut x = true /\ s_log (y_o (x_core x)) = [] /\ hopB_cut t x = b_untaken | None => False end) by (vm_compute; repeat split).
  unfold test in T. destruct (ran_as one untaken) as [[[t u] x]|] eqn:R; [|discriminate T]. rewrite andb_true_r in T. destruct E as (E1 & E2 & E3 & E4).
  exists t, u, x. split; [exact R|]. split; [exact (ran_as_run _ _ _ _ _ R)|]. split; [exact (correct_cut_ok _ _ _ T)|]. rewrite E4. repeat (split; [assumption|]).
  split; [vm_compute; reflexivity|]. split.
  - intros K. assert (Q : lookup (hcq b_untaken) 0 = Some Aborted).
    { apply untaken_needs_abort; [vm_compute; now left|vm_compute; now intros []| |exact K]. intros k (pre & z & _ & _ & Er & _). cbn in Er. destruct pre; discriminate Er. }
    vm_compute in Q. discriminate Q.
  - pose proof (ran_as_run _ _ _ _ _ R) as Rn. pose proof (correct_cut_ok _ _ _ T) as C. pose proof (run_reach _ _ _ _ Rn) as X. destruct (cut_b_wf _ t x X) as (_ & Bq & Br). pose proof (cut_b_consistent _ t x X (run_asked _ _ _ _ Rn)) as Nc. rewrite E4 in Bq, Br, Nc.
    split; [split; [apply wfb_ok; vm_compute; reflexivity|split; [exact Bq|exact Br]]|]. split.
    + intros [K _]. apply Nc. split; [|intros k (pre & z & _ & _ & Er & _); cbn in Er; destruct pre; discriminate Er]. destruct K as [K|K]; [left|right; exact K].
      revert K. apply statuses_conflict; [reflexivity|reflexivity| |exact (fun Z => Z)]. intros (k & s & L & _). discriminate L.
    + clear. change (says Aborted b_untaken) with o_if. apply hcomplete_of; [apply (completeb_ok hfull hfinal hfullb hfullb_ok); vm_compute; reflexivity|meth|reflexivity|reflexivity].
Qed.
