(** * SD-TR-II: the v0.2 candidate on main, its completeness, and what its gaps mean (TR12, TR17, TR18)

    [v02_same]: [TRHcc]'s copies are [UV02]'s two hops, so what [TRHcc]
    proves holds of them.

    [v02_exactly] (TR17): for a right gateway v0.2 says Safe if and only if
    the execution is [Settled] and has none of [RTOver]'s four reasons.  So
    [Settled] is strictly weaker than its completeness, and the difference
    is those four and nothing else.

    A gap of v0.2 (TR18) is one of four things ([gap_kinds]):
    - a misdelivery that has begun and is not written to the end;
    - an exchange is still open: waiting may help;
    - right and settled, but another execution looks the same to HCC-X and
      is not: the observation lacks the evidence;
    - right and settled, and so is every execution that looks the same: the
      evidence is there and the judge does not use it.
    [short_of_evidence]: runs of the third kind.
    [Told]: what is enough in an observation, for any jobs and any gateway
    of the domain ([told_safe]).  It asks less than completeness: a client
    need not have read an answer whole on a stream that it reset, and a
    request that the closed connection lost need not be explained.
    [evidence_there]: runs of the fourth kind by it. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec Response HFH2Frames HFH2State HFH2AuditSession HFSeq HFServerConn HFClientConn XOne XOneView XOneH1B XTwo XTwoHF
  RefH2Watch RefH2Run RTSys RTObs RTGen RTHops RTRight RTAbort RTAbortObs RTAbortEx RTSettled RTCutEx RTOver RTOverEx TRObs TRMach TRRun TRSettle TRSource TREx TRHcc.
From FvHttp Require RTEx RTRightEx UV02.
Import ListNotations.
Local Abbreviation post := RTRightEx.post.
Local Abbreviation one := RTRightEx.one.
Local Abbreviation seen s := (observed_cut (k_t s) (k_u s) (k_x s)).
Local Abbreviation QSafe := (UV02.QTSafe J21).
Local Abbreviation QViol := (UV02.QTViol J21).
Local Abbreviation QGap := (UV02.QTGap J21).

Theorem v02_same o : (V2Safe o <-> QSafe o) /\ (V2Viol o <-> QViol o) /\ (V2Gap o <-> QGap o).
Proof. exact (conj (iff_refl _) (conj (iff_refl _) (iff_refl _))). Qed.
Theorem q_safe_sound jobs o : Some_ (FDom jobs) hcc_view o -> QSafe o -> Safe (FDom jobs) ok st hcc_view o.
Proof. exact (v2_safe_sound jobs o). Qed.

Lemma right_finals jobs s : At jobs s -> RightDesk s -> Finals (k_x s).
Proof. intros At_ C i fs b E. exact (answer_final _ _ _ _ (desk_run _ _ At_) (desk_correct _ _ At_ C) _ _ _ E). Qed.
Theorem v02_exactly jobs p s : Walk jobs p s -> RightDesk s -> (QSafe (seen s) <-> Settled s /\ ~ Reason jobs s).
Proof.
  intros W C. pose proof (walk_at _ _ _ W) as A. pose proof (right_finals _ _ A C) as Fi. rewrite <- (proj1 (v02_same _)), (proj1 (v2_same _ _ _ W Fi)). split.
  - intros T. split; [exact (v01_safe_settled _ _ _ W Fi T)|exact (proj2 (proj1 (safe_exactly _ _ A C) T))].
  - intros [St N]. apply (safe_exactly _ _ A C). split; [|exact N]. now apply settled_iff in St.
Qed.
Corollary v02_settled_gap jobs p s : Walk jobs p s -> RightDesk s -> Settled s -> (QGap (seen s) <-> Reason jobs s).
Proof.
  intros W C St. pose proof (walk_at _ _ _ W) as A. pose proof (right_finals _ _ A C) as Fi. rewrite <- (proj2 (proj2 (v02_same _))), (proj2 (proj2 (v2_same _ _ _ W Fi))). apply settled_iff in St as [O _]. rewrite (gap_exactly _ _ A C). split.
  - intros [N|R]; [contradiction|exact R].
  - now right.
Qed.

(** ** What a gap means *)
Theorem gap_kinds jobs e : FDom jobs e -> QGap (hcc_view e) -> {Safe (FDom jobs) ok st hcc_view (hcc_view e)} + {~ Safe (FDom jobs) ok st hcc_view (hcc_view e)} -> {st e} + {~ st e} ->
  (~ ok e /\ forall i n, mispaired (k_t (snd e)) i n -> done_on (gw_seen (x_core (k_x (snd e)))) HFH2State.Remote i = false) \/
  (ok e /\ ~ st e) \/
  (ok e /\ st e /\ Gap (FDom jobs) ok st hcc_view (hcc_view e)) \/
  (ok e /\ st e /\ Safe (FDom jobs) ok st hcc_view (hcc_view e)).
Proof.
  intros D G Sd Td. destruct (ok_dec (fst e)) as [K|K].
  - destruct Td as [T|T]; [|right; left; auto]. right. right. destruct Sd as [S|S]; [right; auto|left]. split; [exact K|]. split; [exact T|]. split; [exists e; exact (actual _ _ e D)|]. split; [exact S|]. intros V. exact (viol_actual _ _ _ _ D V K).
  - left. split; [exact K|]. intros i n M. destruct (done_on _ _ i) eqn:Dn; [|reflexivity]. exfalso. destruct D as [[W _] Fi]. destruct e as [p s]. cbn [fst snd] in *.
    pose proof (proj1 (proj2 (proj2 (v2_same _ _ _ W Fi))) G) as G0. destruct G0 as (_ & N & _). apply N. do 3 right. left. apply (assoc_exactly _ _ _ W). eauto.
Qed.
(** Two executions with one view, one of them settled. *)
Definition same_open jobs ps ls ps' ls' : Prop := exists e f, end_of jobs ps ls = Some (snd e) /\ end_of jobs ps' ls' = Some (snd f) /\ FDom jobs e /\ FDom jobs f /\ hcc_view e = hcc_view f /\ ok e /\ st e /\ ok f /\ ~ st f.
Lemma open_gap jobs ps ls ps' ls' : same_open jobs ps ls ps' ls' -> exists e, end_of jobs ps ls = Some (snd e) /\ FDom jobs e /\ ok e /\ st e /\ Gap (FDom jobs) ok st hcc_view (hcc_view e).
Proof.
  intros (e & f & E & _ & D & D' & Q & K & S & _ & N). exists e. do 4 (split; [assumption|]). split; [exists e; exact (actual _ _ e D)|]. split; [|intros V; exact (viol_actual _ _ _ _ D V K)].
  intros [_ A]. exact (N (proj2 (A f (conj D' (eq_sym Q))))).
Qed.
Lemma same_open_by jobs ps ls ps' ls' : labels jobs ps ls = Some (true, true) -> labels jobs ps' ls' = Some (true, false) -> all_final jobs ps ls = true -> all_final jobs ps' ls' = true -> view_at jobs ps ls = view_at jobs ps' ls' -> same_open jobs ps ls ps' ls'.
Proof.
  intros A B F F' V. destruct (labels_ok _ _ _ _ _ A) as (s & E & p & D & K & S). destruct (labels_ok _ _ _ _ _ B) as (s' & E' & p' & D' & K' & S'). exists (p, s), (p', s'). unfold all_final in F, F'. rewrite E in F. rewrite E' in F'.
  split; [exact E|]. split; [exact E'|]. split; [exact (conj D (final_answers_ok _ F))|]. split; [exact (conj D' (final_answers_ok _ F'))|]. split; [exact (some_same _ _ (eq_trans (eq_sym (view_at_end _ _ _ _ E)) (eq_trans V (view_at_end _ _ _ _ E'))))|].
  split; [now apply K|]. split; [now apply S|]. split; [now apply K'|]. intros Z. apply S' in Z. discriminate Z.
Qed.
(** The first: a request cut off, before and after the gateway hears of the
    reset.  The second: a request read and its stream reset, before and
    after the gateway gives the request up. *)
Theorem short_of_evidence : same_open post cancel_half [] (firstn 5 cancel_half) [] /\ same_open one cancel_unsent [1] cancel_unsent [].
Proof.
  split; [apply same_open_by|apply same_open_by]; first [exact (proj1 old_gaps)|exact (proj1 (proj2 (proj2 old_gaps)))|exact unsent_pending|vm_compute; reflexivity].
Qed.

(** ** Evidence enough *)
Record Told (o : two (@obs view1) hobs) : Prop := {
  (** Both ends recorded every request, the gateway every answer, and none
      of these is under way. *)
  td_asked : wc (rqs (ta o)) = true;
  td_read : rc (rqs (ta o)) = true;
  td_said : wc (rsp (ta o)) = true;
  td_wrong : ~ Assoc J21 o;
  (** The gateway has every request. *)
  td_arrived : incl (wkeys (rqs (ta o))) (rkeys (rqs (ta o)));
  (** The answer is over at each end, by its end or a reset. *)
  td_client : forall i, In i (rkeys (rqs (ta o))) -> exists z, lookup (cr (ta o)) i = Some z /\ closed z = true;
  td_gate : forall i, In i (rkeys (rqs (ta o))) -> exists z, lookup (sr (ta o)) i = Some z /\ closed z = true;
  td_served : forall i, In i (rkeys (rqs (ta o))) -> (exists n, In (i, n) (fq o)) \/ exists v, In v (w (rsp (ta o))) /\ wk v = Some i;
  td_upstream : hclose (tb o) = true \/ length (bw (hq (tb o))) <= length (br (hr (tb o)));
  td_disposed : forall v, In v (r (rsp (ob J21 o))) -> finalB J21 (rv v) = true -> Disposed J21 o v }.
Theorem told_right jobs e : FDom jobs e -> Told (hcc_view e) -> ok e /\ st e.
Proof.
  destruct e as [p s]. intros [[W _] Fi] T. cbn [snd] in Fi. unfold hcc_view, ok, st in *. cbn [fst snd] in *. destruct T as [T1 T2 T3 T4 T5 T6 T7 T8 T9 T10].
  pose proof (walk_at _ _ _ W) as A. pose proof (walk_reach _ _ _ W) as X. pose proof (ends_any _ _ _ W Fi) as En.
  change (told (cl_seen (x_core (k_x s))) HFH2State.Local = true) in T1. change (told (gw_seen (x_core (k_x s))) HFH2State.Local = true) in T2. change (told (gw_seen (x_core (k_x s))) HFH2State.Remote = true) in T3.
  assert (Kr : forall i, done_on (gw_seen (x_core (k_x s))) HFH2State.Local i = true -> In i (rkeys (rqs (ta (seen s))))) by (intros i D; exact (proj2 (a_rkeys _ _ _ En i) D)).
  assert (Ar : forall i e, In (i, e) (half HFH2State.Local (cl_seen (x_core (k_x s)))) -> done_on (gw_seen (x_core (k_x s))) HFH2State.Local i = true).
  { intros i e I. apply (a_rkeys _ _ _ En i). apply T5. apply (a_wkeys _ _ _ En i). exact (told_whole _ _ _ _ T1 I). }
  split.
  - apply (ok_wrong _ _ _ W). intros (i & n & M & S). apply T4. apply (assoc_exactly _ _ _ W). exists i, n. split; [exact M|]. destruct (said_there _ _ S) as (e & I). exact (told_whole _ _ _ _ T3 I).
  - constructor.
    + intros i e I. pose proof (Ar i e I) as D. exact (proj2 (answer_shut _ _ _ (kept_c _ _ _ En) i (told_whole _ _ _ _ T1 I)) (T6 i (Kr i D))).
    + intros i e I. exact (has_frame _ _ _ (Ar i e I)).
    + intros i e I. pose proof (told_whole _ _ _ _ T2 I) as D. exact (proj2 (answer_shut _ _ _ (kept_g _ _ _ En) i D) (T7 i (Kr i D))).
    + destruct T9 as [Z|Z]; [now left|right]. apply Nat.le_antisymm; [exact (Nat.le_trans _ _ _ (proj2 (proj2 (log_le _ _ _ X))) (Nat.le_trans _ _ _ (Nat.eq_le_incl _ _ (proj1 (proj2 (log_le _ _ _ X)))) (proj1 (log_le _ _ _ X))))|].
      exact (Nat.le_trans _ _ _ (Nat.eq_le_incl _ _ (eq_sym (on_length _ _ _ (RTHops.sent_on _ _ _ X)))) (Nat.le_trans _ _ _ Z (Nat.eq_le_incl _ _ (on_length _ _ _ (got_on _ _ _ X))))).
    + intros i D. destruct (T8 i (Kr i D)) as [Q|(v & I & Kv)]; [now left|right; left]. apply (a_wr _ _ _ En) in I as (i' & fs & b & S & _ & ->). injection Kv as ->. congruence.
    + exact (disposed_used _ _ _ W T10).
Qed.
Theorem told_safe jobs o : Some_ (FDom jobs) hcc_view o -> Told o -> Safe (FDom jobs) ok st hcc_view o.
Proof. intros S T. split; [exact S|]. intros e [D E]. apply (told_right jobs e D). now rewrite E. Qed.

(** The same, computed; responses of the simplest disposition only, those
    that an answer was made from. *)
Definition over_in (l : list (nat * XOne.st)) (i : nat) : bool := match lookup l i with Some z => closed z | None => false end.
Definition madeb (o : two (@obs view1) hobs) (b : option iid) : bool :=
  match b with None => true | Some b => existsb (fun y => existsb (fun q => iid_eqb (fst q) (wi y) && match snd q with Relayed c => iid_eqb c b | Local => false end) (fr o)) (w (rsp (ta o))) end.
Definition toldb (o : two (@obs view1) hobs) : bool :=
  wc (rqs (ta o)) && rc (rqs (ta o)) && wc (rsp (ta o)) &&
  forallb (fun i => existsb (Nat.eqb i) (rkeys (rqs (ta o)))) (wkeys (rqs (ta o))) &&
  forallb (fun i => over_in (cr (ta o)) i && over_in (sr (ta o)) i && existsb (fun q => fst q =? i) (fq o)) (rkeys (rqs (ta o))) &&
  (hclose (tb o) || (length (bw (hq (tb o))) <=? length (br (hr (tb o))))) &&
  forallb (fun v => madeb o (rs v)) (r (rsp (ob J21 o))).
Lemma over_in_ok l i : over_in l i = true -> exists z, lookup l i = Some z /\ closed z = true.
Proof. unfold over_in. destruct (lookup l i) as [z|]; [eauto|discriminate]. Qed.
Lemma iid_same a b : iid_eqb a b = true -> a = b.
Proof. unfold iid_eqb. destruct a, b. cbn [fst snd]. rewrite andb_true_iff, !Nat.eqb_eq. intros [-> ->]. reflexivity. Qed.
Lemma toldb_ok o : toldb o = true -> ~ Assoc J21 o -> Told o.
Proof.
  unfold toldb. rewrite !andb_true_iff, !forallb_forall. intros [[[[[[H1 H2] H3] H4] H5] H6] H7] N.
  assert (K : forall i, In i (rkeys (rqs (ta o))) -> over_in (cr (ta o)) i = true /\ over_in (sr (ta o)) i = true /\ exists n, In (i, n) (fq o)).
  { intros i I. apply H5 in I. apply andb_true_iff in I as [I Q]. apply andb_true_iff in I as [I1 I2]. split; [exact I1|]. split; [exact I2|]. apply existsb_exists in Q as ([j n] & Q & E). apply Nat.eqb_eq in E. cbn in E. subst j. eauto. }
  constructor; try assumption.
  - intros i I. apply H4 in I. apply existsb_exists in I as (j & I & E). apply Nat.eqb_eq in E. now subst j.
  - intros i I. exact (over_in_ok _ _ (proj1 (K i I))).
  - intros i I. exact (over_in_ok _ _ (proj1 (proj2 (K i I)))).
  - intros i I. left. exact (proj2 (proj2 (K i I))).
  - apply orb_true_iff in H6 as [Z|Z]; [now left|right; now apply Nat.leb_le].
  - intros v I _ b E. left. apply H7 in I. rewrite E in I. cbn [madeb] in I. apply existsb_exists in I as (y & Iy & I). apply existsb_exists in I as ([a c] & Iq & I). cbn [fst snd] in I. apply andb_true_iff in I as [I1 I2]. apply iid_same in I1 as ->. destruct c as [c|]; [|discriminate I2]. apply iid_same in I2 as ->. exists y. split; [exact Iy|exact Iq].
Qed.
Definition told_run jobs ps : bool := match view_at jobs ps [] with Some o => toldb o | None => false end.
Lemma told_runs : told_run one cancel_reading = true /\ told_run one closed_untaken = true.
Proof. split; vm_compute; reflexivity. Qed.
(** v0.2 finds a gap, and what it observed is enough. *)
Definition There jobs ps : Prop := exists e, end_of jobs ps [] = Some (snd e) /\ FDom jobs e /\ QGap (hcc_view e) /\ Told (hcc_view e) /\ Safe (FDom jobs) ok st hcc_view (hcc_view e).
Lemma there_by jobs ps b : labels jobs ps [] = Some (true, b) -> told_run jobs ps = true -> GapsClosed jobs ps [] -> There jobs ps.
Proof.
  intros L T (p & s & E & D & _ & G & _). exists (p, s). cbn [snd]. split; [exact E|]. split; [exact D|]. split; [exact G|].
  assert (To : Told (hcc_view (p, s))).
  { unfold told_run in T. rewrite (view_at_end _ _ _ _ E) in T. apply (toldb_ok _ T). intros Z. destruct D as [[W _] _]. cbn [snd fst] in W.
    destruct (labels_ok _ _ _ _ _ L) as (s' & E' & p' & D' & K & _). rewrite E in E'. injection E' as <-. destruct D' as [W' _]. cbn [fst snd] in W'.
    apply (assoc_exactly _ _ _ W') in Z as (i & n & M & Dn). exact (wrong_not_ok _ _ _ W' i n M (done_said _ _ Dn) (proj2 K eq_refl)). }
  split; [exact To|]. exact (told_safe jobs _ (ex_intro _ (p, s) (actual _ _ _ D)) To).
Qed.
Theorem evidence_there : There one cancel_reading /\ There one closed_untaken.
Proof. exact (conj (there_by _ _ _ (proj1 (proj2 old_gaps)) (proj1 told_runs) (proj1 (proj2 gaps_closed))) (there_by _ _ _ (proj2 (proj2 (proj2 old_gaps))) (proj2 told_runs) (proj2 (proj2 (proj2 gaps_closed))))). Qed.
