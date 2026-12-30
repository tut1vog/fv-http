(** * SD-2.1-C (file TRLinks): HTTP/1.1, HTTP/2 and HTTP/3, each as one
      side of [TRLink], and the nine pairs

    - [lawful1], [lawful2], [lawful3]: the executions of [TRMade1],
      [TRMade2] and [TRMade3] satisfy what [TRLink.Lawful] asks.  Of
      HTTP/1.1 and HTTP/2 nothing else is asked; of HTTP/3 [Good3], as in
      SD 2.0;
    - [nine_exact] (SD21-27, SD21-28): for the nine pairs of versions, the
      five clauses hold exactly where there is no desync;
    - [nine_source] (SD21-26), [nine_stays] (SD21-29);
    - [nine_all]: whatever the connections do, each by itself and in any
      order, is an execution here. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free HFXH3Units HFXH3End HXMade3 QARead QABound TRHop TRCommon TROrigin TRGate TRDesync TRPledge TRBreach TRFreeTwo TRFreeRun TRUnits TRUnits2 TRUnits3 TRShape TRConn3 TRDesyncThree TRExact3 TRBreach3 TRDesyncPair TRSpots TRRelay TRSides TRPrefix TRLink TRTalk.
From FvHttp Require HFH3Control TRMade TRStand HFXH3Free QAKeep TRMade1 TRMade2 TRMade3.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.
Local Abbreviation len := List.length.

(** ** HTTP/1.1 *)
Section One.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Import TRMade1.
(** SD 2.0 has of a server also what it is bound to take for a whole
    request before it has taken it ([TRPledge.Bound_in]); [TRSides.side1]
    has not.  Here it is kept. *)
Definition pledged_facts (c : list xev) := From_ no_for no_none c (Bound_in r cc sc c).
Definition pledged_deeds (c : list xev) := deeds_bound no_for no_none c (Bound_in r cc sc c).
Definition pledge1 (t : list rev1) : side bool unit := Side _ _ (pledged_facts (conn t)) (pledged_deeds (conn t)) (fun _ => Takes t) (Made_for t) (Made_none t) none3 none2.
Definition engine1 : engine := Engine rev1 bool unit (fun t => exists b, RRun r cc sc t b) (fun _ => True) pledge1 (fun t _ p => p < len (ins ToClient (conn t))) xev conn (fun c => exists b, QARead.Run r cc sc c b).
Lemma rrun_front1 t e b : RRun r cc sc (t ++ [e]) b -> exists b', RRun r cc sc t b'.
Proof. intros R. inversion R as [E|t0 b0 src R0 _ E|t0 b0 v ks b' R0 _ _ _ E|t0 b0 e0 b' R0 _ _ E|t0 b0 p n R0 _ _ E]; [destruct t; discriminate E|..]; apply app_inj_tail in E as [-> _]; eauto. Qed.
Lemma nth_more {A} (l l' : list A) k x : nth_error l k = Some x -> nth_error (l ++ l') k = Some x.
Proof. intros N. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence. Qed.
Lemma wire1_more c c' f : pledged_facts c f -> pledged_facts (c ++ c') f.
Proof. intros [H|(a & n & B & E)]; [left|right; exists a, n; split; [now apply bound_more|exact E]]. inversion H as [f0 B W|g q I F|g I F]; subst; [constructor; [exact B|now apply wire_more]|destruct F|destruct F]. Qed.
Lemma asked1 c q j : pledged_deeds c (Asked q j) <-> exists y, nth_error (begun c) j = Some y /\ q = (true, qi_at y).
Proof. split; [intros H; apply deeds_only in H; [|discriminate]; inversion H as [d B W| |]; subst; inversion W; subst; eauto|intros (y & N & ->); left; constructor; [reflexivity|now constructor]]. Qed.
Lemma begun_app c c' : begun (c ++ c') = begun c ++ begun c'. Proof. apply flat_map_app. Qed.
Lemma grows1 t t' : Grows (pledge1 t) (pledge1 (t ++ t')).
Proof.
  constructor; cbn [pledge1 s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros f. rewrite conn_app. apply wire1_more.
  - intros q j H. apply asked1 in H as (y & N & ->). apply asked1. exists y. split; [|reflexivity]. rewrite conn_app, begun_app. now apply nth_more.
  - intros _ p n T. apply in_or_app. now left.
  - intros x p q (k & j & y & O & M & N & ->). exists k, j, y. unfold Octet, Right in *. rewrite labels_app, makes_app, conn_app, begun_app. repeat split; auto using nth_more.
  - intros x p (k & O & M). exists k. unfold Octet in *. rewrite labels_app, makes_app. auto using nth_more.
  - intros _ p n [].
  - intros _ p [].
Qed.
Lemma made1 t b x p : RRun r cc sc t b -> (Is_made (pledge1 t) x p <-> p < len (labels t)).
Proof.
  intros R. split.
  - intros [(q & k & j & y & O & _)|(k & O & _)]; apply nth_error_Some; unfold Octet in O; congruence.
  - intros L. destruct (nth_error (labels t) p) as [k|] eqn:N; [|apply nth_error_None in N; lia]. destruct x. destruct (octet_cause _ _ _ _ _ R _ _ N) as [(j & q & F & _)|F]; [left; eauto|now right].
Qed.
Lemma came1 t b p : RRun r cc sc t b -> p < len (ins ToClient (conn t)) -> p < len (labels t).
Proof.
  intros R L. rewrite (labels_len _ _ _ _ _ R). apply rrun_x in R. pose proof (QAKeep.state_ins _ _ _ ToClient _ _ R) as Ei. pose proof (QAKeep.state_outs _ _ _ ToClient _ _ R) as Eo. destruct (proj2 (QAKeep.both_begin _ _ _ _ _ R)) as (z & B). cbn in Ei, Eo. unfold wrote_. rewrite <- Ei in L. rewrite <- Eo, B, length_app. lia.
Qed.
Lemma pledge_over c : (exists b, QARead.Run r cc sc c b) -> forall a n, Bound_in r cc sc c a n -> 0 < n /\ exists i y, nth_error (begun c) i = Some y /\ qi_at y <= a < qi_at y + len (qi_text y).
Proof. intros (b & R) a n. exact (bound_over _ _ _ So _ _ _ _ R). Qed.
Lemma wire1_breach c : (exists b, QARead.Run r cc sc c b) -> (Breach (pledged_facts c) <-> Desync (pledged_deeds c)).
Proof. intros (b & R). apply breach_exact; [exact (run_shape _ _ _ _ _ So R)|apply pledge_over; eauto]. Qed.
Lemma wire1_stays c c' : (exists b, QARead.Run r cc sc c b) -> (exists b, QARead.Run r cc sc (c ++ c') b) -> Desync (pledged_deeds c) -> Desync (pledged_deeds (c ++ c')).
Proof. intros R R' D. apply (wire1_breach _ R'). apply (wire1_breach _ R) in D. exact (breach_more _ _ (wire1_more c c') D). Qed.
Theorem fair1p t b : RRun r cc sc t b -> Fair (pledge1 t).
Proof.
  intros R. pose proof (fair1 _ _ _ _ _ So R) as F. pose proof (rrun_x _ _ _ _ _ R) as Rx. assert (Ad : forall q j, pledged_deeds (conn t) (Asked q j) <-> s_deeds (side1 t) (Asked q j)) by (intros q j; split; [intros H; apply deeds_only in H; [exact H|discriminate]|now left]).
  assert (Fc : forall d, s_facts (side1 t) (Says d) -> pledged_facts (conn t) (Says d)) by (intros d H; now left).
  constructor; cbn [pledge1 s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros f [H|(a & n & _ & ->)]; [exact (f_in _ F _ H)|exact I].
  - intros d [H|(a & n & _ & ->)]; [exact (f_plain _ F _ H)|exact I].
  - apply bound_exact; [exact (run_shape _ _ _ _ _ So Rx)|apply pledge_over; eauto].
  - intros x p q H. destruct (f_req _ F _ _ _ H) as (j & A & U & (d & D & Q) & W). exists j. split; [now apply Ad|]. split; [intros n X; apply U; now apply Ad|]. split; [exists d; split; [now apply Fc|exact Q]|]. intros d' n [X|(a & k & _ & [= ->])] E Z; [exact (W _ _ X E Z)|discriminate Z].
  - exact (f_one _ F).
  - intros N x p n n' T T'. destruct (f_once _ F N x _ _ _ T T') as [E|[D|(y & a & m & T0 & H)]]; [now left|right; left; refine (desync_more _ _ _ D); intros d X; now left|right; right]. exists y, a, m. split; [exact T0|].
    destruct H as [Z|(q & j & X & A & Ne)]; [now left|right]. exists q, j. split; [exact X|]. split; [now apply Ad|exact Ne].
  - intros N. exact (f_cause _ F N).
  - exact (f_for _ F).
  - exact (f_not _ F).
  - intros q q' j A A'. apply Ad in A, A'. exact (f_place _ F _ _ _ A A').
  - intros q i j A A'. apply Ad in A, A'. exact (f_owner _ F _ _ _ A A').
  - intros q j c A [H|(a & n & _ & [= ->])] E S; [apply Ad in A; exact (f_last _ F _ _ _ A H E S)|reflexivity].
Qed.
Theorem lawful1 : Lawful engine1.
Proof.
  constructor; cbn [g_ev g_L g_X g_run g_good g_side g_came g_base g_conn g_base_run engine1].
  - exists jfresh. constructor.
  - intros j (q & H). apply asked1 in H as (y & N & _). destruct j; discriminate N.
  - intros x p [(q & k & j & y & O & _)|(k & O & _)]; unfold Octet in O; destruct p; discriminate O.
  - intros t t'. induction t' as [|e t' IH] using rev_ind; [now rewrite app_nil_r|]. rewrite app_assoc. intros (b & R). apply IH. exact (rrun_front1 _ _ _ R).
  - auto.
  - intros t (b & R) _. exact (fair1p _ _ R).
  - intros t t' _. apply grows1.
  - intros t j _. unfold Is_asked. destruct (nth_error (begun (conn t)) j) as [y|] eqn:N; [left; eexists; apply asked1; eauto|right]. intros (q & H). apply asked1 in H as (y & N' & _). congruence.
  - intros t x p (b & R). rewrite (made1 _ _ _ _ R). destruct (Nat.lt_ge_cases p (len (labels t))); [now left|right; lia].
  - intros t x p (b & R) _ _ C. apply (made1 _ _ _ _ R). exact (came1 _ _ _ R C).
  - intros t t' _ p _ L. rewrite conn_app. unfold ins in *. rewrite flat_map_app, length_app. lia.
  - intros t t' (b' & R') _ D. change (Desync (pledged_deeds (conn (t ++ t')))). rewrite conn_app. apply wire1_stays; [|rewrite <- conn_app; exists b'; exact (rrun_x _ _ _ _ _ R')|exact D].
    revert b' R'. clear D. induction t' as [|e t' IH] using rev_ind; intros b' R; [rewrite app_nil_r in R; exists b'; exact (rrun_x _ _ _ _ _ R)|]. rewrite app_assoc in R. destruct (rrun_front1 _ _ _ R) as (b1 & R1). exact (IH _ R1).
  - intros t (b & R). exists b. exact (rrun_x _ _ _ _ _ R).
  - reflexivity.
  - intros t e (b & R) (b' & Rb). inversion Rb as [E|c0 b0 e0 b1 R0 S E]; [destruct (conn t); discriminate E|]. apply app_inj_tail in E as [-> ->]. subst b1. rewrite (TRStand.run_det _ _ _ _ _ _ R0 (rrun_x _ _ _ _ _ R)) in S.
    destruct (writes e) eqn:W; [|exists [ROf e]; split; [exists b'; exact (RR_of _ _ _ _ _ _ _ R S W)|rewrite conn_app; reflexivity]].
    assert (V : exists v, e = XsWrite v) by (destruct e; try discriminate W; eexists; reflexivity). destruct V as (v & ->).
    all: exists [RMake None; RWrite v (repeat (len (makes t)) (len v))]; split; [|now rewrite conn_app].
    all: exists b'; change [RMake None; RWrite v (repeat (len (makes t)) (len v))] with ([RMake None] ++ [RWrite v (repeat (len (makes t)) (len v))]); rewrite app_assoc; apply (RR_write _ _ _ _ b); [constructor; [exact R|discriminate]|exact S|apply repeat_length|].
    all: apply Forall_forall; intros k I; apply repeat_spec in I as ->; rewrite makes_app, length_app; cbn; lia.
Qed.
End One.

(** ** HTTP/2 *)
Section Two.
Import TRMade2.
Definition engine2 : engine := Engine rev2 line2f unit (fun t => exists s, RRun t s) (fun _ => True) side2 (fun t _ p => exists j, Held (took2 (conn t) false) false j p) iev conn (fun c => exists s, IRun c s).
Lemma rrun_front2 t e s : RRun (t ++ [e]) s -> exists s', RRun t s'.
Proof. intros R. inversion R as [E|t0 s0 src R0 _ E|t0 s0 k e0 s' R0 _ _ _ E|t0 s0 e0 s' R0 _ _ E|t0 s0 p n R0 _ _ _ E]; [destruct t; discriminate E|..]; apply app_inj_tail in E as [-> _]; eauto. Qed.
Lemma wire2_more c c' f : wire_facts c f -> wire_facts (c ++ c') f.
Proof.
  intros H. assert (Q : exists d, f = Says d) by (inversion H; subst; eauto; match goal with X : no_made _ _ |- _ => destruct X | X : no_unmade _ |- _ => destruct X end). destruct Q as (d & ->).
  assert (F : Free (c ++ c') (Says d)) by (apply free_more; inversion H; subst; econstructor; eauto). inversion F; subst; econstructor; eauto.
Qed.
Lemma asked2_is c q j : wire_deeds c (Asked q j) <-> exists m, In m (asked2 c j) /\ q = ((j, true), m_a m).
Proof. split; [intros H; inversion H; subst; rewrite sent_is in *; eauto|intros (m & I & ->); apply (G_asked _ _ _ _ j m); now rewrite sent_is]. Qed.
Lemma grows2 t t' : Grows (side2 t) (side2 (t ++ t')).
Proof.
  constructor; cbn [side2 s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros f. rewrite conn_app. apply wire2_more.
  - intros q j H. apply asked2_is in H as (m & I & ->). rewrite conn_app. destruct (asked_stays _ _ (conn t') _ I) as (m' & I' & G). apply asked2_is. exists m'. split; [exact I'|]. now rewrite (proj1 G).
  - intros _ p n T. apply in_or_app. now left.
  - intros x p q (j & k & t0 & m & (i & O) & M & B & I & ->). destruct (asked_stays _ _ (conn t') _ I) as (m' & I' & G). exists j, k, t0, m'. split; [exists i; now apply spoken_stays|]. split; [now apply made_stays|]. split; [exact B|]. rewrite conn_app. split; [exact I'|]. now rewrite (proj1 G).
  - intros x p (k & src & t0 & (i & O) & M & Z). exists k, src, t0. split; [exists i; now apply spoken_stays|]. split; [now apply made_stays|exact Z].
  - intros l p n. rewrite conn_app. apply took2_stays.
  - intros l p. rewrite conn_app. apply unsent2_stays.
Qed.
Lemma made2 t s x p : RRun t s -> (Is_made (side2 t) x p <-> exists k, Octet t p k).
Proof.
  intros R. split; [intros [(q & j & k & t0 & m & O & _)|(k & src & t0 & O & _)]; now exists k|]. intros (k & O). destruct x. destruct (octet_cause _ _ R _ _ O) as [(j & q & F & _)|F]; [left; eauto|now right].
Qed.
Lemma istep_det s e s1 s2 : IStep s e s1 -> IStep s e s2 -> s1 = s2.
Proof. intros A B. inversion A; subst; inversion B; subst; reflexivity. Qed.
Lemma irun_det t s1 s2 : IRun t s1 -> IRun t s2 -> s1 = s2.
Proof.
  intros A. revert s2. induction A as [|t s e s' R IH S]; intros s2 B; [inversion B as [E|t0 s0 e0 s1 R0 S0 E]; [reflexivity|destruct t0; discriminate E]|]. apply irun_last in B as (s0 & R0 & S0). rewrite <- (IH _ R0) in S0. exact (istep_det _ _ _ _ S S0).
Qed.
Lemma wire2_stays c c' : Desync (wire_deeds c) -> Desync (wire_deeds (c ++ c')).
Proof.
  assert (Q : forall c, Breach (wire_facts c) <-> Desync (wire_deeds c)) by (intros d; apply two_exact; intros up; apply frames_rows; lia).
  intros D. apply Q. apply Q in D. exact (breach_more _ _ (wire2_more c c') D).
Qed.
Theorem lawful2 : Lawful engine2.
Proof.
  constructor; cbn [g_ev g_L g_X g_run g_good g_side g_came g_base g_conn g_base_run engine2].
  - exists ist0. constructor.
  - intros j (q & H). apply asked2_is in H as (m & [] & _).
  - intros x p [(q & j & k & t0 & m & (i & a & ? & ? & ? & ? & E & _) & _)|(k & src & t0 & (i & a & ? & ? & ? & ? & E & _) & _)]; destruct a; discriminate E.
  - intros t t'. induction t' as [|e t' IH] using rev_ind; [now rewrite app_nil_r|]. rewrite app_assoc. intros (b & R). apply IH. exact (rrun_front2 _ _ _ R).
  - auto.
  - intros t (s & R) _. exact (fair2 _ _ R).
  - intros t t' _. apply grows2.
  - intros t j _. destruct (begun_dec j (conn t)) as [(m & I)|N]; [left; eexists; apply asked2_is; eauto|right]. intros (q & H). apply asked2_is in H as (m & I & _). apply N. now exists m.
  - intros t x p (s & R). rewrite (made2 _ _ _ _ R). exact (octet_dec t p).
  - intros t x p (s & R) _ Nu (j & H). apply (made2 _ _ _ _ R). destruct (octet_dec t p) as [O|N]; [exact O|]. destruct Nu. assert (Tk : Took2 (conn t) (j, false) p j) by (split; [reflexivity|exact H]). exists (j, false), p, j. split; [exact Tk|]. split; [exact (took_written2 _ _ _ _ _ (rrun_i _ _ R) Tk)|].
    intros i Q. destruct (held_spoken _ _ _ _ R Q) as (k & O). apply N. now exists k, i.
  - intros t t' _ p _ (j & H). exists j. rewrite conn_app. exact (proj2 (took2_stays (conn t) (conn t') (j, false) p j (conj eq_refl H))).
  - intros t t' _ _. change (Desync (wire_deeds (conn t)) -> Desync (wire_deeds (conn (t ++ t')))). rewrite conn_app. apply wire2_stays.
  - intros t (s & R). exists s. exact (rrun_i _ _ R).
  - reflexivity.
  - intros t e (s & R) (s' & Rb). apply irun_last in Rb as (s0 & R0 & S). rewrite (irun_det _ _ _ R0 (rrun_i _ _ R)) in S. destruct (carries2 e) eqn:C; [|exists [ROf e]; split; [exists s'; exact (RR_of _ _ _ _ R S C)|rewrite conn_app; reflexivity]].
    exists [RMake None; RSay (len (makes t)) e]. split; [|now rewrite conn_app]. exists s'. change [RMake None; RSay (len (makes t)) e] with ([RMake None] ++ [RSay (len (makes t)) e]). rewrite app_assoc. apply (RR_say _ s); [constructor; [exact R|]|exact S|exact C|rewrite makes_app, length_app; cbn; lia].
    destruct S; try discriminate C. destruct who; [discriminate C|assumption].
Qed.
End Two.

(** ** HTTP/3 *)
(** What two ends do, without the source: as in [TRBreach3], where the two
    ways of a desync that are of the message and its fate are not told
    apart from the others. *)
Section Ends3.
Variables (t : list cev) (s : HFXH3Free.ist).
Hypothesis R : CRun t s.
Local Abbreviation Facts := (Conn3 t).
Local Abbreviation Deeds := (deeds3 t).
Local Abbreviation put_ up i := (msgs up false 0 (full3 t up i)).
Local Abbreviation Reads_ := (Reads_ t).
Local Abbreviation Writes_ := (Writes_ t).
Definition Two_ends : Prop := D_message Deeds \/ D_state Deeds.
Lemma put_or up i k f z l h a z' v l' : is_req i -> nth_error (put_ up i) k = Some (f, z, l, h) -> Deeds (Got (i, up) a z' v) -> Deeds (Then_ true ((i, up), a) (fate3 l')) -> Nat.max f a < Nat.min z z' ->
  (a = f /\ l' = l /\ (h = true -> z' <= z) /\ (v = true -> z <= z')) \/ Two_ends.
Proof.
  intros Rq N G Th M. pose proof (nth_error_In _ _ N) as I. pose proof (T_put _ _ _ _ _ _ _ Rq I) as P.
  destruct (Nat.lt_trichotomy a f) as [Q|[Q|Q]]; [right; left; refine (DM_across _ _ _ _ _ _ _ _ P G _ _); lia| |right; left; refine (DM_inside _ _ _ _ _ _ _ _ P G _); lia]. subst a.
  destruct (Bool.bool_dec l' l) as [->|Q].
  2: { right. right. exists ((i, up), f), (fate3 l), (fate3 l'). split; [exact (T_then_w _ _ _ _ _ _ _ Rq I)|]. split; [exact Th|]. destruct l, l'; try congruence; discriminate. }
  destruct h, v.
  - destruct (Nat.lt_trichotomy z z') as [Q|[Q|Q]]; [right; left; refine (DM_long _ _ _ _ _ _ P G _); lia|left; repeat split; auto; lia|right; left; exact (DM_short _ _ _ _ _ _ P G Q)].
  - destruct (Nat.le_gt_cases z' z) as [Q|Q]; [left; repeat split; auto; discriminate|right; left; refine (DM_long _ _ _ _ _ _ P G _); lia].
  - destruct (Nat.le_gt_cases z z') as [Q|Q]; [left; repeat split; auto; discriminate|right; left; exact (DM_short _ _ _ _ _ _ P G Q)].
  - left. repeat split; auto; discriminate.
Qed.
Lemma wr_or up i c d : Writes_ up i c -> Reads_ up i d -> Nat.max (c_from c) (c_from d) < Nat.min (c_to c) (c_to d) -> (c_from c = c_from d /\ c_last c = c_last d /\ Within c d /\ Within d c) \/ Two_ends.
Proof.
  intros (Rq & _ & _ & k & z & h & N & Le & Wh & Br) (_ & _ & _ & Nb & G) M. destruct (G ltac:(unfold Some_unit; lia)) as [G1 G2]. destruct (put_or _ _ _ _ _ _ _ _ _ _ _ Rq N G1 G2 ltac:(lia)) as [(E1 & E2 & A1 & A2)|D]; [|now right]. rewrite E1 in G1.
  assert (W1 : Within c d \/ Two_ends).
  { unfold Within. destruct (ext_dec (c_ext c) TRCommon.Whole) as [Q|Q]; [|left; intros X; now destruct Q]. destruct (Wh Q) as [Ez If]. destruct (c_last c) eqn:La.
    - pose proof (T_fin _ _ _ _ _ _ _ Rq (If eq_refl) (nth_error_In _ _ (ended3' _ _ _ _ _ _ N))) as P. destruct (Nat.le_gt_cases (c_to d) z) as [X|X]; [left; intros _; split; [lia|exact Nb]|right; left; refine (DM_long _ _ _ _ _ _ P G1 _); lia].
    - pose proof (flags3 _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N) as Fh. subst h. left. intros _. specialize (A1 eq_refl). split; [lia|exact Nb]. }
  assert (W2 : Within d c \/ Two_ends).
  { unfold Within. destruct (ext_dec (c_ext d) TRCommon.Whole) as [Q|Q]; [|left; intros X; now destruct Q]. rewrite Q in *. specialize (A2 eq_refl). destruct (ext_dec (c_ext c) Broken) as [B|B]; [right|left; intros _; split; [lia|exact B]]. destruct (Br B) as (La & Rs & Nf). rewrite La in N. pose proof (flags3 _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N) as Fh. cbn in Fh. subst h. left. refine (DM_cut _ _ _ _ _ (T_cut _ _ _ _ _ Rq Rs Nf (nth_error_In _ _ N)) G1 _). lia. }
  destruct W1 as [W1|D]; [|now right]. destruct W2 as [W2|D]; [|now right]. left. repeat split; auto; try apply W1; try apply W2; auto.
Qed.

Definition Line_breach (t : list cev) : Prop := exists c d, TRMade3.Wire t (Says c) /\ TRMade3.Wire t (Says d) /\ Meet c d /\ Differ c d.
Theorem line_out : One_way t -> Done_then t -> Full_frames t -> Line_breach t -> Two_ends.
Proof.
  intros Ow Dt Ff (c & d & A & B & M & D). pose proof (self_way _ _ R Ow Dt) as Se. cbn in A, B.
  destruct (says_by _ _ R _ A) as (up & i & Kc), (says_by _ _ R _ B) as (up' & i' & Kd). assert (E : up' = up /\ i' = i). { destruct M as [El _]. destruct Kc as [(_ & Lc & _)|(_ & Lc & _)], Kd as [(_ & Ld & _)|(_ & Ld & _)]; rewrite Lc, Ld in El; now injection El as -> ->. } destruct E as [-> ->].
  destruct Kc as [Kc|Kc], Kd as [Kd|Kd].
  - exfalso. apply (differ_not _ _ D). split; [intros x y X Y; rewrite (who_line _ _ R _ _ A X), (who_line _ _ R _ _ B Y); now rewrite (proj1 M)|]. destruct M as [_ M]. destruct Kc as (_ & _ & _ & k & z & h & N & Le & Wh & Br), Kd as (_ & _ & _ & k' & z' & h' & N' & Le' & Wh' & Br'). destruct (one_msg _ _ _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N' ltac:(lia)) as (E1 & <- & E3).
    split; [exact E1|]. split; [exact E3|]. split; intros Q; [destruct (Wh Q) as [E If]|destruct (Wh' Q) as [E If]]; (split; [lia|]); intros Bk; [destruct (Br' Bk) as (La & _ & Nf)|destruct (Br Bk) as (La & _ & Nf)]; apply Nf, If; congruence.
  - destruct (wr_or _ _ _ _ Kc Kd (proj2 M)) as [(E1 & E2 & E3 & E4)|Q]; [exfalso|exact Q]. apply (differ_not _ _ D). split; [intros x y X Y; rewrite (who_line _ _ R _ _ A X), (who_line _ _ R _ _ B Y); now rewrite (proj1 M)|auto].
  - destruct (wr_or _ _ _ _ Kd Kc ltac:(destruct M; lia)) as [(E1 & E2 & E3 & E4)|Q]; [exfalso|exact Q]. apply (differ_not _ _ D). split; [intros x y X Y; rewrite (who_line _ _ R _ _ A X), (who_line _ _ R _ _ B Y); now rewrite (proj1 M)|auto].
  - exfalso. destruct (read_is _ _ R Ow Dt _ _ _ A Kc) as (Nb & (k & z & h & N & Le & Wh) & _), (read_is _ _ R Ow Dt _ _ _ B Kd) as (Nb' & (k' & z' & h' & N' & Le' & Wh') & _).
    apply (differ_not _ _ D). split; [intros x y X Y; rewrite (who_line _ _ R _ _ A X), (who_line _ _ R _ _ B Y); now rewrite (proj1 M)|]. destruct (one_msg _ _ _ _ _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N N' ltac:(destruct M; lia)) as (E1 & <- & E3). split; [exact E1|]. split; [exact E3|]. split; intros Q; [pose proof (Wh Q)|pose proof (Wh' Q)]; (split; [lia|assumption]).
Qed.
Theorem line_in : Full_frames t -> Two_ends -> Line_breach t.
Proof.
  intros Ff [D|D].
  - destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; destruct (put_claim _ _ R _ _ _ _ P) as (w & x & la & P1 & P2 & P3); destruct (got_claim _ _ _ _ _ G) as (L & w' & la' & G1).
    + eexists _, _; split; [exact P1|]; split; [exact G1|]; split; [split; [reflexivity|cbn [c_from c_to]; lia]|apply Df_from; cbn; lia].
    + eexists _, _; split; [exact P1|]; split; [exact G1|]; split; [split; [reflexivity|cbn [c_from c_to]; lia]|apply Df_from; cbn; lia].
    + eexists _, _; split; [exact P1|]; split; [exact G1|]; split; [split; [reflexivity|cbn [c_from c_to]; lia]|apply Df_past_; [reflexivity|cbn [c_from c_to]; lia]].
    + eexists _, _; split; [exact P1|]; split; [exact G1|]; split; [split; [reflexivity|cbn [c_from c_to]; lia]|apply Df_past; [exact (P2 eq_refl)|cbn [c_from c_to]; lia]].
    + eexists _, _; split; [exact P1|]; split; [exact G1|]; split; [split; [reflexivity|cbn [c_from c_to]; lia]|apply Df_broken_; [reflexivity|exact (P3 eq_refl)]].
  - destruct D as ([l a] & x & y & A & B & N). apply (then_wrote _ Ff) in A as (w & z & e & la & -> & Lz & A). apply then_claim in B as (w' & z' & e' & la' & -> & Lz' & B).
    eexists _, _. split; [exact A|]. split; [exact B|]. split; [split; [reflexivity|cbn [c_from c_to]; lia]|apply Df_last; cbn; congruence].
Qed.
End Ends3.
Section Three.
Import HFXH3Free TRConn3 TRDesyncThree TRExact3 TRBreach3 TRUnits3 TRMade3.
Local Abbreviation In_heard c i p := (is_req i /\ In_message (heard HFH3Control.AtClient i (xs c)) p).
Definition engine3 : engine := Engine wev line3 nat (fun t => exists s, WRun t s) (fun t => Good3 (conn t)) side3 (fun t i p => In_heard (conn t) i p) cev conn (fun c => exists s, CRun c s).
Lemma conn_app3 a b : conn (a ++ b) = conn a ++ conn b. Proof. unfold conn. now rewrite inner_app, under_app. Qed.
Lemma wrun_front3 t e s : WRun (t ++ [e]) s -> exists s', WRun t s'.
Proof. intros R. inversion R; subst; [destruct t; discriminate|..]; match goal with E : _ ++ [_] = _ ++ [_] |- _ => apply app_inj_tail in E as [-> _]; eauto end. Qed.
Lemma octet_more m m' i p k : Octet m i p k -> Octet (m ++ m') i p k.
Proof. intros (a & txt & u & fs & b & -> & L). exists a, txt, u, fs, (b ++ m'). split; [now rewrite <- app_assoc|exact L]. Qed.
Lemma made_more m m' k src m0 : Made m k src m0 -> Made (m ++ m') k src m0.
Proof. intros (a & -> & L). exists (a ++ m'). split; [now rewrite <- app_assoc|exact L]. Qed.
Lemma asked3 t q j : deeds3w t (Asked q j) <-> q = ((j, true), 0) /\ is_req j /\ full3 t true j <> [].
Proof.
  split.
  - intros [_ H]. inversion H as [| | | |i f z l h Rq I| | | | | |]; subst. destruct (full3 t true j) as [|[[a z0] x] r]; [destruct I|]. destruct I as [I|[]]. injection I as <- _ _ _. repeat split; auto. discriminate.
  - intros (-> & Rq & N). split; [exact I|]. destruct (full3 t true j) as [|[[a z0] x] r] eqn:E; [now destruct N|]. refine (T_asked _ _ _ _ _ _ Rq _). rewrite E. now left.
Qed.
Lemma full_some t t' j : full3 t true j <> [] -> full3 (t ++ t') true j <> [].
Proof. intros N E. pose proof (full_more t t' true j) as B. rewrite E in B. inversion B as [l Q|]; subst; now apply N. Qed.
Lemma wire3_more c c' f : Wire c f -> Wire (c ++ c') f.
Proof. destruct f; cbn; try tauto. apply conn3_more. Qed.
Lemma grows3 t t' : Grows (side3 t) (side3 (t ++ t')).
Proof.
  constructor; cbn [side3 s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros f. rewrite conn_app3. apply wire3_more.
  - intros q j H. apply asked3 in H as (E & Rq & N). apply asked3. rewrite conn_app3. auto using full_some.
  - intros i p n T. apply in_or_app. now left.
  - intros i p q (j & (k & m0 & O & M & B) & ->). exists j. split; [|reflexivity]. exists k, m0. rewrite inner_app. auto using octet_more, made_more.
  - intros i p (k & src & m0 & O & M & Z). exists k, src, m0. rewrite inner_app. auto using octet_more, made_more.
  - intros l p n. rewrite conn_app3. apply took_stays.
  - intros l p. rewrite conn_app3. apply unsent_stays.
Qed.
Lemma octet3_dec m i p : (exists k, Octet m i p k) \/ ~ exists k, Octet m i p k.
Proof.
  induction m as [|e m IH] using rev_ind; [right; intros (k & [|? ?] & ? & ? & ? & ? & E & _); discriminate E|]. destruct IH as [(k & O)|N]; [left; exists k; now apply octet_more|].
  assert (Old : forall k, Octet (m ++ [e]) i p k -> (exists k, Octet m i p k) \/ exists txt u fs, e = MPut k (CX (HFXH3Free.XSay HFH3Control.AtServer i txt u fs)) /\ at_octet i (under m) <= p < at_octet i (under m) + len txt).
  { intros k (a & txt & u & fs & b & E & L). destruct b as [|x b] using rev_ind; [apply app_inj_tail in E as [-> ->]; right; eauto 6|]. clear IHb. rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> _]. left. exists k, a, txt, u, fs, b. auto. }
  destruct e as [src|k e|e]; try (right; intros (k' & O); destruct (Old _ O) as [X|(? & ? & ? & X & _)]; [exact (N X)|discriminate X]).
  destruct e as [[w j txt u fs| | | | | | | |]|w j|w j]; try (right; intros (k' & O); destruct (Old _ O) as [X|(? & ? & ? & X & _)]; [exact (N X)|discriminate X]).
  destruct w; [right; intros (k' & O); destruct (Old _ O) as [X|(? & ? & ? & X & _)]; [exact (N X)|discriminate X]|].
  destruct (Nat.eq_dec j i) as [->|Ne]; [|right; intros (k' & O); destruct (Old _ O) as [X|(? & ? & ? & X & _)]; [exact (N X)|injection X; intros; now subst]].
  destruct (Nat.le_gt_cases (at_octet i (under m)) p) as [L|L]; [|right; intros (k' & O); destruct (Old _ O) as [X|(? & ? & ? & _ & X)]; [exact (N X)|lia]].
  destruct (Nat.lt_ge_cases p (at_octet i (under m) + len txt)) as [L'|L'].
  - left. exists k, m, txt, u, fs, []. auto.
  - right. intros (k' & O). destruct (Old _ O) as [X|(? & ? & ? & X & Y)]; [exact (N X)|]. injection X; intros; subst. lia.
Qed.
Lemma made3 t s x p : WRun t s -> (Is_made (side3 t) x p <-> exists k, Octet (inner t) x p k).
Proof.
  intros W. split; [intros [(q & j & (k & m0 & O & _) & _)|(k & src & m0 & O & _)]; now exists k|]. intros (k & O). destruct (octet_cause _ _ W _ _ _ O) as [(j & F & _)|F]; [left; exists ((j, true), 0), j; auto|now right].
Qed.
Lemma crun_det c s1 s2 : CRun c s1 -> CRun c s2 -> s1 = s2.
Proof. intros A B. exact (HFXH3Free.xrun_det _ _ _ (crun_x _ _ A) (crun_x _ _ B)). Qed.
Lemma wire3_all c : Desync (deeds3w c) <-> D_message (deeds3 c) \/ D_state (deeds3 c).
Proof. assert (E : conn (map (fun e => WOf (MConn e)) c) = c) by (induction c as [|e c IH]; [reflexivity|]; cbn; f_equal; exact IH). rewrite <- E. apply wire3. Qed.
Lemma wire3_stays c c' s s' : CRun c s -> CRun (c ++ c') s' -> Good3 (c ++ c') -> Desync (deeds3w c) -> Desync (deeds3w (c ++ c')).
Proof.
  intros R R' G D. apply wire3_all. apply wire3_all in D. destruct G as (Ow & Dt & Ff). destruct (good3_less _ _ (conj Ow (conj Dt Ff))) as (_ & _ & Ff0).
  apply (line_out _ _ R' Ow Dt Ff). destruct (line_in _ _ R Ff0 D) as (x & y & A & B & H). exists x, y. split; [exact (wire3_more _ _ _ A)|]. split; [exact (wire3_more _ _ _ B)|exact H].
Qed.
Theorem lawful3 : Lawful engine3.
Proof.
  constructor; cbn [g_ev g_L g_X g_run g_good g_side g_came g_base g_conn g_base_run engine3].
  - exists HFXH3Free.ist0. constructor.
  - intros j (q & H). apply asked3 in H as (_ & _ & N). now apply N.
  - intros x p [(q & j & (k & m0 & (a & ? & ? & ? & ? & E & _) & _) & _)|(k & src & m0 & (a & ? & ? & ? & ? & E & _) & _)]; destruct a; discriminate E.
  - intros t t'. induction t' as [|e t' IH] using rev_ind; [now rewrite app_nil_r|]. rewrite app_assoc. intros (b & R). apply IH. exact (wrun_front3 _ _ _ R).
  - intros t t'. rewrite conn_app3. apply good3_less.
  - intros t (s & R) (Ow & Dt & Ff). exact (fair3 _ _ R Ff Ow Dt).
  - intros t t' _. apply grows3.
  - intros t j _. unfold Is_asked. destruct (Nat.eq_dec (j mod 4) 0) as [Rq|Rq]; [|right; intros (q & H); apply asked3 in H as (_ & X & _); exact (Rq X)].
    destruct (full3 (conn t) true j) as [|x l] eqn:E; [right; intros (q & H); apply asked3 in H as (_ & _ & X); congruence|left; exists ((j, true), 0); apply asked3; repeat split; auto; congruence].
  - intros t x p (s & R). rewrite (made3 _ _ _ _ R). apply octet3_dec.
  - intros t x p (s & R) _ Nu [Rq Hd]. apply (made3 _ _ _ _ R). apply (octet_there _ _ _ _ (wrun_m _ _ R) Rq). apply in_message_dec. destruct (in_message 0 _ p) eqn:Q; [reflexivity|]. destruct Nu.
    assert (Tk : Took3 (conn t) (x, false) p x) by (split; [exact Rq|]; split; [reflexivity|exact Hd]). exists (x, false), p, x. split; [exact Tk|]. split; [exact (took_written _ _ _ _ _ (wrun_c _ _ R) Tk)|]. rewrite in_message_dec. unfold conn. cbn [snd fst wr]. rewrite Q. discriminate.
  - intros t t' x p _ [Rq H]. split; [exact Rq|]. rewrite conn_app3. exact (proj2 (proj2 (took_stays (conn t) (conn t') (x, false) p x (conj Rq (conj eq_refl H))))).
  - intros t t' (s' & R') G D. assert (X : exists s, WRun t s). { clear G D. revert s' R'. induction t' as [|e t' IH] using rev_ind; intros s' R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. destruct (wrun_front3 _ _ _ R) as (b1 & R1). eauto. }
    destruct X as (s & R). apply wrun_c in R, R'. change (Desync (deeds3w (conn (t ++ t')))). change (Good3 (conn (t ++ t'))) in G. rewrite conn_app3 in *. exact (wire3_stays _ _ _ _ R R' G D).
  - intros t (s & R). exists s. exact (wrun_c _ _ R).
  - reflexivity.
  - intros t e (s & R) (s' & Rb). inversion Rb as [E|c0 s0 e0 s1 R0 S E]; [destruct (conn t); discriminate E|]. apply app_inj_tail in E as [-> ->]. subst s1. rewrite (crun_det _ _ _ R0 (wrun_c _ _ R)) in S. pose proof (wrun_m _ _ R) as M. destruct (carries e) eqn:C.
    + assert (Lv : HFXH3Free.x_live s HFH3Control.AtServer = true) by (destruct S as [x s2 S| |]; try discriminate C; destruct S; try discriminate C; destruct who; [discriminate C|assumption]).
      assert (R1 : WRun (t ++ [WOf (MMake None)]) s) by (apply (W_of _ s); [exact R|]; apply MR_make; [exact M|exact Lv|discriminate]).
      exists [WOf (MMake None); WOf (MPut (len (makes (inner t))) e)]. split; [exists s'|now rewrite conn_app3]. change [WOf (MMake None); WOf (MPut (len (makes (inner t))) e)] with ([WOf (MMake None)] ++ [WOf (MPut (len (makes (inner t))) e)]). rewrite app_assoc.
      apply (W_of _ s); [exact R1|]. apply (MR_put _ s); [exact (wrun_m _ _ R1)|exact S|exact C|]. rewrite inner_app, makes_app, length_app. cbn. lia.
    + exists [WOf (MConn e)]. split; [exists s'|now rewrite conn_app3]. apply (W_of _ s); [exact R|]. exact (MR_conn _ _ _ _ M S C).
Qed.
End Three.

(** ** The nine pairs *)
Section Nine.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Definition engine_of (v : version) : engine := match v with Http1 => engine1 r cc sc | Http2 => engine2 | Http3 => engine3 end.
Theorem lawful_of v : Lawful (engine_of v). Proof. destruct v; [exact (lawful1 _ _ _ So)|exact lawful2|exact lawful3]. Qed.
End Nine.
Section Pairs.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Hypothesis Sd : Solid rd.
Hypothesis Su : Solid ru.
Variables vd vu : version.
Local Abbreviation A := (engine_of rd cd sd vd).
Local Abbreviation B := (engine_of ru cu su vu).
Local Abbreviation La := (lawful_of rd cd sd Sd vd).
Local Abbreviation Lb := (lawful_of ru cu su Su vu).
Theorem nine_exact t : JRun A B t -> Goods A B t -> (Core (Link_facts A B t) <-> ~ Link_desync A B t).
Proof. exact (link_exact _ _ La Lb t). Qed.
Theorem nine_source t x p n : JRun A B t -> Goods A B t -> On_record A B t -> ~ Link_desync A B t -> s_takes (g_side A (dn A B t)) x p n -> exists l, Rec_of A B t x p (Some l) /\
  forall c y p', In (c, (y, p')) l -> exists q' j, s_for (g_side B (ups A B c t)) y p' q' /\ s_deeds (g_side B (ups A B c t)) (Asked q' j) /\ snt_ A B t c j (ClientRequest n).
Proof. exact (fun R G => link_source _ _ La Lb t R G x p n). Qed.
Theorem nine_stays t t' : JRun A B (t ++ t') -> Goods A B (t ++ t') -> Link_desync A B t -> Link_desync A B (t ++ t').
Proof. exact (desync_stays _ _ La Lb t t'). Qed.
Theorem nine_all m : (forall m1 m2, m = m1 ++ m2 -> g_base_run A (bdn A B m1) /\ forall c, g_base_run B (bups A B c m1)) -> exists t, JRun A B t /\ g_conn A (dn A B t) = bdn A B m /\ forall c, g_conn B (ups A B c t) = bups A B c m.
Proof. exact (link_all _ _ La Lb m). Qed.
(** HTTP/3 alone asks for more. *)
Theorem nine_free t : vd <> Http3 -> vu <> Http3 -> Goods A B t.
Proof. intros X Y. split; [|intros c]; [destruct vd|destruct vu]; try exact I; congruence. Qed.
End Pairs.
