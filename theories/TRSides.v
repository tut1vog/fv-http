(** * SD-2.1-B2 (file TRSides): the connections of the three versions as
      sides of an intermediary

    [TRRelay] asks of a connection that it is [Fair].  Here that is shown
    of the executions of [TRMade1], [TRMade2] and [TRMade3], so that what
    is said there holds with any version on either side.

    - [fair1], [fair2]: HTTP/1.1, with any reading that is [Solid], and
      HTTP/2: of every execution;
    - [fair3]: HTTP/3, with what [TRMade3.plus_exact] asks;
    - [desync1], [desync2], [desync3]: the desync of the side is that of
      the connection by itself. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFServerConn HFClientConn HFConn HFXRun HFXInst HFXH2Free HFXH3Units HXMade3 QARead QABound TRCommon TRGate TRDesync TRUnits TRUnits2 TRUnits3 TRFreeTwo TRHop TRShape TRConn3 TRDesyncThree TRExact3 TRBreach3 TRSpots TRRelay.
From FvHttp Require TRMade1 TRMade2 TRMade3.
Import ListNotations.
Set Default Goal Selector "!".

(** ** HTTP/1.1 *)
Definition side1 (t : list TRMade1.rev1) : side bool unit :=
  Side _ _ (TRMade1.wire_facts (TRMade1.conn t)) (TRMade1.wire_deeds (TRMade1.conn t)) (fun _ => TRMade1.Takes t) (TRMade1.Made_for t) (TRMade1.Made_none t) TRMade1.none3 TRMade1.none2.
Theorem fair1 r cc sc t b : Solid r -> TRMade1.RRun r cc sc t b -> Fair (side1 t).
Proof.
  intros So R. assert (Pl : forall q j, TRMade1.wire_deeds (TRMade1.conn t) (Asked q j) <-> exists y, nth_error (begun (TRMade1.conn t)) j = Some y /\ q = (true, qi_at y)) by (intros q j; apply TRMade1.asked_in).
  constructor; cbn [side1 s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - apply TRMade1.wire_in.
  - apply TRMade1.wire_plain.
  - exact (TRMade1.wire_core _ _ _ So _ _ R).
  - exact (TRMade1.request_there _ _ _ So _ _ R).
  - intros ? ? ? ? [].
  - intros _ x p n n' T T'. destruct (Nat.eq_dec n n') as [E|N]; [now left|right; right]. apply (TRMade1.astray_is _ _ _ So _ _ R). exact (TRMade1.double_out _ _ _ So _ _ R _ _ _ T T' N).
  - intros _ x p n T. destruct (TRMade1.octet_there _ _ _ So _ _ R _ _ T) as (k & O). destruct x. destruct (TRMade1.octet_cause _ _ _ _ _ R _ _ O) as [(j & q & F & _)|F]; eauto.
  - intros x p q q' (k & j & y & O & M & N & ->) (k' & j' & y' & O' & M' & N' & ->). unfold TRMade1.Octet, TRMade1.Right in *. assert (k' = k) as -> by congruence. assert (j' = j) as -> by congruence. congruence.
  - intros x p q (k & j & y & O & M & _) (k' & O' & M'). unfold TRMade1.Octet, TRMade1.Right in *. congruence.
  - intros q q' j (y & N & ->)%Pl (y' & N' & ->)%Pl. congruence.
  - intros q i j (y & N & ->)%Pl (y' & N' & E)%Pl. injection E as E. exact (TRMade1.one_place _ _ _ So _ _ R _ _ _ _ N N' E).
  - intros q j c (y & N & ->)%Pl H E S. inversion H as [f B W| |]; subst. inversion W; subst; cbn in *; try discriminate E; reflexivity.
Qed.
Theorem desync1 t : Desync_on (side1 t) <-> TRMade1.Desync_plus t.
Proof. reflexivity. Qed.

(** ** HTTP/2 *)
Definition side2 (t : list TRMade2.rev2) : side line2f unit :=
  Side _ _ (TRMade2.wire_facts (TRMade2.conn t)) (TRMade2.wire_deeds (TRMade2.conn t)) (fun _ => TRMade2.Takes t) (TRMade2.Made_for t) (TRMade2.Made_none t) (Took2 (TRMade2.conn t)) (Unsent2 (TRMade2.conn t)).
Lemma up_single r m : In m (mess_of true r) -> m_last m = true /\ forall m', In m' (mess_of true r) -> m = m'.
Proof.
  destruct r as [|[[a z] [im f|]] r]; cbn; try contradiction. destruct (if f then (z, Over, []) else close r z) as [[y e] fr]. intros [<-|[]]. split; [reflexivity|]. now intros m' [<-|[]].
Qed.
Theorem fair2 t s : TRMade2.RRun t s -> Fair (side2 t).
Proof.
  intros R. assert (Aq : forall q j, TRMade2.wire_deeds (TRMade2.conn t) (Asked q j) -> exists m, In m (TRMade2.asked2 (TRMade2.conn t) j) /\ q = ((j, true), m_a m)) by (intros q j H; inversion H; subst; rewrite TRMade2.sent_is in *; eauto).
  constructor; cbn [side2 s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros f. apply TRMade2.wire_in.
  - intros d. apply TRMade2.wire_plain.
  - exact (TRMade2.wire_core t).
  - exact (TRMade2.request_there t).
  - exact (took2_one _).
  - intros Nu x p n n' T T'. destruct (Nat.eq_dec n n') as [E|N]; [now left|right; right]. destruct (TRMade2.taken_put _ _ _ _ R Nu T) as (k & O). apply (proj2 (TRMade2.off_is _ _ R (TRMade2.Takes t))). exact (TRMade2.two_off _ _ R _ _ _ _ _ O T T' N).
  - intros Nu x p n T. destruct (TRMade2.taken_put _ _ _ _ R Nu T) as (k & O). destruct x. destruct (TRMade2.octet_cause _ _ R _ _ O) as [(j & q & F & _)|F]; eauto.
  - intros x p q q' (j & k & t0 & m & O & M & _ & I & ->) (j' & k' & t0' & m' & O' & M' & _ & I' & ->). rewrite <- (TRMade2.octet_one _ _ _ _ O O') in M'. destruct (TRMade2.made_one _ _ _ _ _ _ M M') as [E _]. injection E as <-. now rewrite (proj2 (up_single _ _ I) _ I').
  - intros x p q (j & k & t0 & m & O & M & B & _ & _) (k' & src & t0' & O' & M' & Z). rewrite <- (TRMade2.octet_one _ _ _ _ O O') in M'. destruct (TRMade2.made_one _ _ _ _ _ _ M M') as [E <-]. exact (Z _ (eq_sym E) B).
  - intros q q' j H H'. apply Aq in H as (m & I & ->), H' as (m' & I' & ->). now rewrite (proj2 (up_single _ _ I) _ I').
  - intros q i j H H'. apply Aq in H as (m & I & ->), H' as (m' & I' & E). now injection E.
  - intros q j c H Hc E S. apply Aq in H as (m & _ & ->). inversion Hc as [up i n0 m0 J|up i' i n0 m0 m1 J J' T| |]; subst; cbn in E; injection E as -> -> _; exact (proj1 (up_single _ _ J)).
Qed.
Theorem desync2 t : Desync_on (side2 t) <-> TRMade2.Desync_plus t.
Proof. reflexivity. Qed.

(** ** HTTP/3 *)
Definition deeds3w (c : list cev) (d : deed line3) : Prop := TRMade3.of_wire d /\ deeds3 c d.
Definition side3 (t : list TRMade3.wev) : side line3 nat :=
  Side _ _ (TRMade3.Wire (TRMade3.conn t)) (deeds3w (TRMade3.conn t)) (TRMade3.Takes t) (fun i p q => exists j, TRMade3.Made_for TRMade3.Begun t i p j /\ q = ((j, true), 0)) (TRMade3.Made_none t) (Took3 (TRMade3.conn t)) (Unsent3 (TRMade3.conn t)).
Section Three.
Variables (t : list TRMade3.wev) (s : HFXH3Free.ist).
Hypothesis W : TRMade3.WRun t s.
Local Abbreviation c := (TRMade3.conn t).
Hypothesis Ff : Full_frames c.
Local Abbreviation Rc := (TRMade3.wrun_c _ _ W).
Lemma asked_at q j : deeds3 c (Asked q j) -> q = ((j, true), 0) /\ is_req j /\ exists d, TRMade3.Wire c (Says d) /\ c_at d = q /\ Some_unit d /\ c_who d = Some j.
Proof.
  intros H. inversion H as [| | | |i f z l h Rq I| | | | | |]; subst. pose proof (N_said c true j c [] _ Rq (eq_sym (app_nil_r _)) I) as Q. pose proof (proj1 (asks_whole _ _ _ Q eq_refl)) as Z. cbn in Z. subst f.
  split; [reflexivity|]. split; [exact Rq|]. eexists. split; [exact Q|]. split; [reflexivity|]. split; [|reflexivity]. unfold Some_unit. cbn. exact (put_some _ Ff _ _ _ _ _ _ I).
Qed.
Lemma for_asked i p j : TRMade3.Made_for TRMade3.Begun t i p j -> deeds3w c (Asked ((j, true), 0) j).
Proof.
  intros (k & m0 & O & M & E). pose proof (TRMade3.named_run _ _ (TRMade3.wrun_m _ _ W) _ _ _ M) as Rq. split; [exact I|]. apply (TRMade3.asked_begun _ _ Rq). destruct M as (m3 & Em & _). unfold TRMade3.conn. rewrite Em, under_app. exact (TRMade3.begun_stays _ _ _ E).
Qed.
Lemma stray3 : Stray_on (side3 t) <-> TRMade3.Astray t.
Proof.
  split.
  - intros (i & p & n & T & [(k & src & m0 & O & M & Z)|(q & j & (j' & (k & m0 & O & M & E) & ->) & [_ A] & N)]); exists i, p, n, k; (split; [exact T|]; split; [exact O|]); intros (m1 & M' & B); destruct (TRMade3.made_one _ _ _ _ _ _ M M') as [Q <-].
    + exact (Z _ Q B).
    + injection Q as ->. apply asked_at in A as (Q & _). injection Q as ->. now apply N.
  - intros (i & p & n & k & T & O & N). exists i, p, n. split; [exact T|]. destruct (TRMade3.octet_cause _ _ W _ _ _ O) as [(j & F & Rj)|F]; [right|now left].
    exists ((j, true), 0), j. split; [now exists j|]. split; [exact (for_asked _ _ _ F)|now intros ->].
Qed.
Lemma plain3 d : deeds3w c d -> plain d.
Proof. intros [H _]; destruct d; try exact I; destruct H. Qed.
Lemma wire3 : Desync (deeds3w c) <-> D_message (deeds3 c) \/ D_state (deeds3 c).
Proof.
  assert (Ms : D_message (deeds3w c) <-> D_message (deeds3 c)).
  { split; intros D; destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M];
      try (destruct P as [_ P]; destruct G as [_ G]); [exact (DM_inside _ _ _ _ _ _ _ _ P G M)|exact (DM_across _ _ _ _ _ _ _ _ P G M1 M2)|exact (DM_short _ _ _ _ _ _ P G M)|exact (DM_long _ _ _ _ _ _ P G M)|exact (DM_cut _ _ _ _ _ P G M)
        |exact (DM_inside _ _ _ _ _ _ _ _ (conj I P) (conj I G) M)|exact (DM_across _ _ _ _ _ _ _ _ (conj I P) (conj I G) M1 M2)|exact (DM_short _ _ _ _ _ _ (conj I P) (conj I G) M)|exact (DM_long _ _ _ _ _ _ (conj I P) (conj I G) M)|exact (DM_cut _ _ _ _ _ (conj I P) (conj I G) M)]. }
  assert (St : D_state (deeds3w c) <-> D_state (deeds3 c)).
  { split; intros (m & x & y & A & B & N); exists m, x, y; [split; [apply A|split; [apply B|exact N]]|split; [exact (conj I A)|split; [exact (conj I B)|exact N]]]. }
  rewrite (wire_only _ plain3), Ms, St. reflexivity.
Qed.
Theorem fair3 : One_way c -> Done_then c -> Fair (side3 t).
Proof.
  intros Ow Dt.
  constructor; cbn [side3 s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros [d|m q|m r|m|m|m b] H; try exact I; destruct H.
  - exact plain3.
  - rewrite wire3. split; [intros C; destruct (TRMade3.wire_out _ _ Rc Ff C); tauto|intros N; apply (TRMade3.wire_in _ _ Rc Ow Dt); tauto].
  - intros i p q (j & F & ->). exists j. pose proof (for_asked _ _ _ F) as A. split; [exact A|]. split; [intros n [_ H]; apply asked_at in H as (E & _); now injection E|]. destruct A as [_ A]. split; [exact (proj2 (proj2 (asked_at _ _ A)))|].
    intros d n H E Wh. pose proof (who_line _ _ Rc _ _ H Wh) as El. unfold c_at in E. injection E as E1 _. now rewrite El, E1.
  - exact (took3_one _).
  - intros Nu i p n n' T T'. destruct (Nat.eq_dec n n') as [E|N]; [now left|right; right]. destruct (TRMade3.taken_put _ _ W _ _ _ Nu T) as (k & O). apply stray3. exact (TRMade3.double_out _ _ W _ _ _ _ _ O T T' N).
  - intros Nu i p n T. destruct (TRMade3.taken_put _ _ W _ _ _ Nu T) as (k & O). destruct (TRMade3.octet_cause _ _ W _ _ _ O) as [(j & F & _)|F]; [left; exists ((j, true), 0), j; auto|now right].
  - intros i p q q' (j & (k & m0 & O & M & _) & ->) (j' & (k' & m0' & O' & M' & _) & ->). rewrite <- (TRMade3.octet_one _ _ _ _ _ O O') in M'. destruct (TRMade3.made_one _ _ _ _ _ _ M M') as [E _]. now injection E as ->.
  - intros i p q (j & (k & m0 & O & M & B) & _) (k' & src & m0' & O' & M' & Z). rewrite <- (TRMade3.octet_one _ _ _ _ _ O O') in M'. destruct (TRMade3.made_one _ _ _ _ _ _ M M') as [E <-]. exact (Z _ (eq_sym E) B).
  - intros q q' j [_ H] [_ H']. apply asked_at in H as [-> _], H' as [-> _]. reflexivity.
  - intros q i j [_ H] [_ H']. apply asked_at in H as [-> _], H' as [E _]. now injection E.
  - intros q j d [_ H] Hc E _. apply asked_at in H as [-> _]. unfold c_at in E. injection E as El _. exact (proj2 (asks_whole _ _ _ Hc El)).
Qed.
Theorem desync3 : One_way c -> Done_then c -> (Desync_on (side3 t) <-> TRMade3.Desync_plus t).
Proof.
  intros Ow Dt. rewrite (side_desync _ (fair3 Ow Dt)). unfold Acts_of. rewrite (acts_desync _ _ _ _ plain3), (TRMade3.desync_is _ _ W). change (Strays (s_deeds (side3 t)) (s_takes (side3 t)) (s_for (side3 t)) (s_none (side3 t))) with (Stray_on (side3 t)). rewrite stray3.
  change (s_deeds (side3 t)) with (deeds3w c). rewrite wire3. unfold Loose_on. cbn. tauto.
Qed.
End Three.
