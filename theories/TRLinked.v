(** * SD-2.0-VI: when nothing is missing (SD2-F19, SD2-F22)

    [TRFound.fair_is] has a condition, [TRFound.Placed], and this file is
    about what that leaves out.

    - That no two held requests stand at one place follows from how
      requests are read ([TROnePlace.held_one]).
    - That what is given is given to a request that has been come upon is
      not needed at all, once [TRActual.BackTo] is asked only of such:
      [Due], [InStep].
    - That what it is made of answers one does not follow.  An origin may
      write of its own accord on a connection where nothing was asked, and
      that is then handed on as the answer to a request
      ([TRLinkedEx.idle_passed]).  The common core alone does not see it: no
      two facts disagree, for one is missing.  Its own condition for going
      from end to end, [TRCommon.Known], is what fails.

    So nothing is wrong when the core holds and nothing is missing:
    [instep_is], with no [Placed].  [linked_or_stray]: whatever is handed on
    has its origin among the facts, or the fact that it has none; the facts
    are never silent about it. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRPairs TRWhole TRCommon TRHop TRNumber TRStand TROnePlace TRAcross TROrigin TRActual TRFound TRCause.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section Linked.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Local Abbreviation PairR := (Pair rd ru cd sd cu su G).
Hypothesis Sd : Solid rd.
Hypothesis Su : Solid ru.
Hypothesis Pd : Stops rd.
Local Abbreviation Actual := (Actual cd sd).
Local Abbreviation hand_of := (hand_of cd sd).
Local Abbreviation Caused := (Caused cd sd).
Local Abbreviation hop_ev t h := (TRAcross.hop_ev cd sd t h).
Local Abbreviation Fair_hops := (Fair_hops cd sd).
Local Abbreviation FinalTo := (FinalTo cd sd).
Local Abbreviation Began := (Began cd sd).
Local Abbreviation Due := (Due cd sd).
Local Abbreviation InStep := (InStep cd sd).

(** What is handed on answers nothing: then no two facts are at odds, and
    [Known] fails wherever it was given to a request. *)
Theorem core_unrooted t s : PairR t s -> Fair_hops t -> FinalTo t -> (forall x src h, Began t x src -> hand_of t src = Some h -> ~ Asked_ (up_ev (h_conn h) t) (h_at h)) -> Core (Actual t).
Proof.
  intros R Fh Fl Un. assert (Hp : forall h, Core (Wire (hop_ev t h))).
  { intros h. destruct (hop_run _ _ _ _ _ _ _ Sd Su _ _ h R) as (r & c & d & b & So & Rh). exact (proj2 (hop_is _ _ _ So _ _ Rh) (Fh h)). }
  pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd. apply hops_core; [exact Hp| |].
  - intros m q r q' A Re A'. exfalso. apply join_answers in A as (h0 & m0 & q0 & A & -> & ->). apply join_answers in A' as (h1 & m1 & q1 & A' & -> & ->). apply join_relays in Re. destruct (really_relays _ _ _ _ _ _ _ _ _ _ _ R Re) as [(x & src & h & B & E & Em & Er)|(y & k & i & v & t1 & t2 & a & I & S & Et & K & At & Em & Er)].
    2:{ apply wire_answers in A as (? & ? & ? & ? & ? & _ & _ & -> & _). discriminate Em. }
    apply wire_answers in A' as (g & l' & w' & b & nb & Ig & Lg & -> & ->). unfold up_at, spot_on in Er. cbn [fst snd] in Er. injection Er as -> Er. cbn [TRAcross.hop_ev] in Lg. apply (Un _ _ _ B E). exists b, nb. congruence.
  - intros m r c d Re Jc Jd Ec Ed Sc Sdd La. apply join_relays in Re. apply join_says in Jc as (h0 & c0 & Pc & ->). apply join_says in Jd as (h1 & d0 & Pd0 & ->). rewrite at_on in Ec, Ed. cbn [on_hop c_last] in *.
    destruct (really_relays _ _ _ _ _ _ _ _ _ _ _ R Re) as [(x & src & h & B & E & -> & ->)|(y & k & i & v & t1 & t2 & a & _ & _ & _ & _ & _ & -> & ->)].
    + unfold down_at, up_at, spot_on in *. unfold c_at in Ec, Ed. cbn [fst snd] in Ec, Ed. injection Ec as -> Ec1 Ec2. injection Ed as -> Ed1 Ed2. destruct (began_put _ _ _ _ _ B) as [_ Gx]. destruct (given_mark _ _ _ _ _ _ _ _ _ _ _ R Gx) as (l & w & Mx).
      assert (l = true) as ->.
      { rewrite <- (claim_last _ _ _ Sd _ _ _ _ _ _ Rd (Hp None) Mx Pc Ec1 Ec2 Sc). exact La. }
      destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru). cbn [TRAcross.hop_ev] in Pd0. destruct (claim_give _ _ _ Su _ _ _ Ru (Hp (Some (h_conn h))) Pd0 Ed1 Sdd) as (g & sg & Ig & Eg). rewrite Ed2 in Eg. exact (Fl _ _ _ _ _ _ _ B E Mx Ig Eg).
    + unfold down_at, spot_on, c_at in Ed. cbn [fst snd] in Ed. injection Ed as -> Ed1 Ed2. inversion Pd0; subst; cbn in *; try discriminate; reflexivity.
Qed.
Theorem instep_core t s : PairR t s -> InStep t -> Core (Actual t).
Proof.
  intros R (Fh & Fd & Fl). assert (Hp : forall h, Core (Wire (hop_ev t h))).
  { intros h. destruct (hop_run _ _ _ _ _ _ _ Sd Su _ _ h R) as (r & c & d & b & So & Rh). exact (proj2 (hop_is _ _ _ So _ _ Rh) (Fh h)). }
  pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd.
  apply hops_core; [exact Hp| |].
  - intros m q r q' A Re A'. apply join_answers in A as (h0 & m0 & q0 & A & -> & ->). apply join_answers in A' as (h1 & m1 & q1 & A' & -> & ->). apply join_relays in Re. destruct (really_relays _ _ _ _ _ _ _ _ _ _ _ R Re) as [(x & src & h & B & E & Em & Er)|(y & k & i & v & t1 & t2 & a & I & S & Et & K & At & Em & Er)].
    2:{ exfalso. apply wire_answers in A as (? & ? & ? & ? & ? & _ & _ & -> & _). discriminate Em. }
    apply wire_answers in A as (x' & l & w & a & na & Ix & Lx & -> & ->). apply wire_answers in A' as (g & l' & w' & b & nb & Ig & Lg & -> & ->). unfold down_at, up_at, spot_on in *. cbn [fst snd] in *. injection Em as -> Em. injection Er as -> Er. symmetry in Em, Er. cbn [TRAcross.hop_ev] in *.
    destruct (began_put _ _ _ _ _ B) as [_ Gx]. destruct (given_mark _ _ _ _ _ _ _ _ _ _ _ R Gx) as (lx & wx & Mx). assert (X : (x, lx, wx) = (x', l, w)) by (apply (give_same _ _ _ Sd _ _ _ _ Rd Mx Ix); exact Em). injection X as <- _ _. clear Mx Em.
    destruct (Fd _ _ _ B E (ex_intro _ a (ex_intro _ na Lx))) as (j0 & z & (a1 & n1 & L1 & Al) & Nz & Wz). unfold on_conn in Nz. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru). destruct (Fh (Some (h_conn h))) as (Bo & _). cbn [TRAcross.hop_ev] in Bo.
    assert (Nq : nth_error (begun (up_ev (h_conn h) t)) j0 = Some (sd_inst z)) by (rewrite <- (begun_recorded _ _ _ _ _ _ _ _ _ (h_conn h) R), nth_error_map, Nz; reflexivity).
    assert (Eb : b = qi_at (sd_inst z)).
    { rewrite Er, Lg in L1. injection L1 as <- <-. specialize (Al b ltac:(lia)). destruct (back_from _ _ _ _ Lg) as (u1 & u2 & f & Eu & Iu).
      destruct (up_claims _ _ _ Su _ _ _ Ru Bo (W_got _ _ _ _ _ _ Eu Iu) eq_refl) as (j & y' & Ny & Fy & Ly & _). cbn [c_from c_to] in Fy, Ly. pose proof (of_req_one _ _ _ _ _ _ _ _ Ru Ny _ Al) as Ej. unfold over_ in Ly. rewrite Ej in Nq by lia. rewrite Nq in Ny. injection Ny as <-. exact Fy. }
    assert (One : forall z', In z' (sends (F := F) t) -> sd_conn z' = h_conn h -> qi_at (sd_inst z') = b -> z' = z).
    { intros z' Iz Ec Eq. destruct (sent_begun _ _ _ _ _ _ _ _ _ _ R Iz) as (j & Nj & Bj). rewrite Ec in *. assert (j = j0) as ->; [|congruence]. destruct (proj2 (begun_place _ _ _ _ _ Ru) _ _ Bj) as (_ & _ & P1). apply (of_one _ _ _ _ _ b _ _ Ru); [exists (sd_inst z'); split; [exact Bj|lia]|exists (sd_inst z); split; [exact Nq|]]. destruct (proj2 (begun_place _ _ _ _ _ Ru) _ _ Nq) as (_ & _ & P2). lia. }
    split.
    + intros O. apply join_own in O. destruct (really_own _ _ _ _ O) as (z' & Iz & Sz & Ez). unfold up_at in Ez. injection Ez as Ec Eq. symmetry in Ec, Eq. rewrite (One _ Iz Ec Eq) in Sz. rewrite Sz in Wz. discriminate Wz.
    + intros q0 Rq. apply join_relays in Rq. destruct (really_relays _ _ _ _ _ _ _ _ _ _ _ R Rq) as [(? & ? & ? & _ & _ & Ez & _)|(z' & k & i & v & t1 & t2 & a' & Iz & Sz & Et & K & At & Ez & ->)]; [discriminate Ez|]. unfold up_at in Ez. injection Ez as Ec Eq. symmetry in Ec, Eq. rewrite (One _ Iz Ec Eq) in Sz. unfold down_at. do 2 f_equal.
      assert (Nh : nth_error (holds (F := F) t) k = Some (i, v)) by (rewrite Et, K; unfold holds; rewrite flat_map_app; cbn [flat_map app]; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity). rewrite Sz in Wz. cbn [origin_of] in Wz. rewrite Nh in Wz. cbn in Wz. injection Wz as ->.
      pose proof (stand_label rd cd sd Sd Pd _ _ _ _ _ Rd (gives_in _ _ _ _ Ix) Lx) as Q. rewrite Et in R. destruct (joint_at _ _ _ _ _ _ _ _ _ _ _ R) as (s1 & s2 & R1 & Hs). assert (Sh : shown (p_dn s1) (ri_group x) v) by (inversion Hs as [| | | |? ? ? _ Hp']; subst; inversion Hp'; subst; assumption).
      pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R1) as Rd1. pose proof (proj2 (shown_stand rd cd sd Sd _ _ _ _ Rd1 Sh) _ At) as Q1. assert (Ed : down_ev (F := F) t = down_ev (F := F) t1 ++ down_ev (F := F) (PHold (F := F) (ri_group x) v :: t2)) by (rewrite Et; apply flat_map_app).
      rewrite Ed in Rd, Q. pose proof (stand_stays rd cd sd Sd Pd _ _ _ _ _ _ Rd1 Rd Q1 (fun b1 Rb => run_det rd cd sd _ _ _ Rb Rd1)) as Q2. exact (stand_one _ _ _ _ _ Q2 Q).
  - intros m r c d Re Jc Jd Ec Ed Sc Sdd La. apply join_relays in Re. apply join_says in Jc as (h0 & c0 & Pc & ->). apply join_says in Jd as (h1 & d0 & Pd0 & ->). rewrite at_on in Ec, Ed. cbn [on_hop c_last] in *.
    destruct (really_relays _ _ _ _ _ _ _ _ _ _ _ R Re) as [(x & src & h & B & E & -> & ->)|(y & k & i & v & t1 & t2 & a & _ & _ & _ & _ & _ & -> & ->)].
    + unfold down_at, up_at, spot_on in *. unfold c_at in Ec, Ed. cbn [fst snd] in Ec, Ed. injection Ec as -> Ec1 Ec2. injection Ed as -> Ed1 Ed2. destruct (began_put _ _ _ _ _ B) as [_ Gx]. destruct (given_mark _ _ _ _ _ _ _ _ _ _ _ R Gx) as (l & w & Mx).
      assert (l = true) as ->.
      { rewrite <- (claim_last _ _ _ Sd _ _ _ _ _ _ Rd (Hp None) Mx Pc Ec1 Ec2 Sc). exact La. }
      destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru). cbn [TRAcross.hop_ev] in Pd0. destruct (claim_give _ _ _ Su _ _ _ Ru (Hp (Some (h_conn h))) Pd0 Ed1 Sdd) as (g & sg & Ig & Eg). rewrite Ed2 in Eg. exact (Fl _ _ _ _ _ _ _ B E Mx Ig Eg).
    + unfold down_at, spot_on, c_at in Ed. cbn [fst snd] in Ed. injection Ed as -> Ed1 Ed2. inversion Pd0; subst; cbn in *; try discriminate; reflexivity.
Qed.
(** Where a response is made of another, there is the request that one
    answers, and what that request was made of, or that it was made of none;
    or there is the fact that it answers none. *)
Theorem linked_or_stray t s m r : PairR t s -> (forall c, Straight_ (up_ev c t) /\ Ends_ (up_ev c t) /\ BoundaryB (up_ev c t)) -> Actual t (Relays m r) -> (exists q, Actual t (Answers m q)) ->
  (exists q', Actual t (Answers r q') /\ (Actual t (Own q') \/ exists q0, Actual t (Relays q' q0))) \/ Actual t (Stray r).
Proof.
  intros R Fu Re (q & A). apply join_relays in Re. destruct (really_relays _ _ _ _ _ _ _ _ _ _ _ R Re) as [(x & src & h & B & H & -> & ->)|(y & k & i & v & t1 & t2 & a & _ & _ & _ & _ & _ & -> & _)].
  2:{ exfalso. apply join_answers in A as (h0 & m0 & q0 & A & Em & _). apply wire_answers in A as (? & ? & ? & ? & ? & _ & _ & -> & _). discriminate Em. }
  destruct (Fu (h_conn h)) as (St & En & Bo). destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru). destruct (hand_start _ _ _ _ _ _ _ Su _ _ _ _ R St En H) as (g & lg & sg & Ig & Eg & _).
  assert (Lt : ri_at g < len (bk_back (book_of (up_ev (h_conn h) t)))) by (pose proof (gen_low _ _ _ Su _ _ _ Ru (gives_in _ _ _ _ Ig)); pose proof (gen_some _ _ _ _ _ _ Ru (gives_in _ _ _ _ Ig)); unfold stop in *; lia).
  unfold up_at. rewrite <- Eg. destruct (nth_error (bk_back (book_of (up_ev (h_conn h) t))) (ri_at g)) as [[[b nb]|]|] eqn:Lb; [left| |apply nth_error_None in Lb; lia].
  2:{ right. exact (J_stray _ _ (Some (h_conn h)) _ (W_none _ _ _ _ Ig Lb)). }
  exists (spot_on (Some (h_conn h)) (true, b)). split; [exact (J_answers _ _ (Some (h_conn h)) _ _ (W_for _ _ _ _ _ _ Ig Lb))|].
  destruct (back_from _ _ _ _ Lb) as (u1 & u2 & f & Eu & Iu). destruct (up_claims _ _ _ Su _ _ _ Ru Bo (W_got _ _ _ _ _ _ Eu Iu) eq_refl) as (j & y & Ny & Fy & _). cbn [c_from] in Fy.
  destruct (nth_error (on_conn cd sd t (h_conn h)) j) as [z|] eqn:Nz. 2:{ pose proof (begun_recorded _ _ _ _ _ _ _ _ _ (h_conn h) R) as Br. unfold on_conn in Nz. rewrite <- Br, nth_error_map, Nz in Ny. discriminate Ny. }
  assert (y = sd_inst z) as -> by (unfold on_conn in Nz; rewrite <- (begun_recorded _ _ _ _ _ _ _ _ _ (h_conn h) R), nth_error_map, Nz in Ny; cbn in Ny; congruence).
  pose proof (nth_error_In _ _ Nz) as Iz. apply filter_In in Iz as [Iz Ez]. apply Nat.eqb_eq in Ez.
  assert (Pz : up_at (sd_conn z) true (qi_at (sd_inst z)) = spot_on (Some (h_conn h)) (true, b)) by (unfold up_at, spot_on; cbn; now rewrite Ez, Fy).
  destruct (origin_known _ _ _ _ _ _ _ _ _ _ R Iz) as (o & Oz). destruct (sd_src z) as [k|] eqn:Sz; [right|left; rewrite <- Pz; apply J_own, A_made; now constructor].
  cbn [origin_of] in *. destruct (nth_error (holds (F := F) t) k) as [[i v]|] eqn:Nh; [|discriminate Oz].
  destruct (held_before _ _ _ _ _ _ _ _ _ _ _ _ R Nh) as (t1 & t2 & s1 & Et & K & R1 & Sh). pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R1) as Rd1. destruct (shown_stand rd cd sd Sd _ _ _ _ Rd1 Sh) as [(a' & At) _].
  exists (down_at true a'). rewrite <- Pz. apply J_relays, A_made. exact (M_req cd sd t z k i v t1 t2 a' Iz Sz Et K At).
Qed.
(** An answer to a request is not made of one that answers none. *)
Definition Rooted (P : @fact (option nat * nat) (option nat * bool) -> Prop) : Prop := forall m q r, P (Answers m q) -> P (Relays m r) -> ~ P (Stray r).
Theorem rooted_known t s : PairR t s -> (forall c, Straight_ (up_ev c t)) -> Core (Actual t) -> (Known (Actual t) <-> Rooted (Actual t)).
Proof.
  intros R St C. assert (Fh : Fair_hops t) by (intros h; destruct (hop_run _ _ _ _ _ _ _ Sd Su _ _ h R) as (r & c & d & b & So & Rh); exact (core_hop _ _ _ So _ _ Rh (actual_hop _ _ _ _ _ _ _ _ _ h R C))). split.
  - intros K m q r A Re Sr. destruct (K _ _ Re (ex_intro _ q A)) as (q' & A' & _). apply join_answers in A' as (h & m0 & q0 & A' & -> & _). apply join_stray in Sr as (h1 & m1 & Sr & E). apply spot_same in E as [<- <-].
    apply wire_answers in A' as (g & l & w & a & n & _ & L & E1 & _). apply wire_stray in Sr as (g' & l' & w' & _ & L' & E2). assert (E : ri_at g = ri_at g') by congruence. rewrite E, L' in L. discriminate L.
  - intros Ro m r Re A. destruct (linked_or_stray _ _ _ _ R (fun c => conj (St c) (conj (proj1 (proj2 (proj2 (Fh (Some c))))) (proj1 (Fh (Some c))))) Re A) as [H|Sr]; [exact H|]. destruct A as (q & A). destruct (Ro _ _ _ A Re Sr).
Qed.

(** ** So that is all *)
Hypothesis Mv : Moves rd.
Theorem core_instep t s : PairR t s -> (forall c, Straight_ (up_ev c t)) -> Core (Actual t) -> Known (Actual t) -> InStep t.
Proof.
  intros R St C Kn. assert (Fh : Fair_hops t) by (intros h; destruct (hop_run _ _ _ _ _ _ _ Sd Su _ _ h R) as (r & c & d & b & So & Rh); exact (core_hop _ _ _ So _ _ Rh (actual_hop _ _ _ _ _ _ _ _ _ h R C))).
  pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd. split; [exact Fh|]. split.
  - intros x src h B H (a & na & La). destruct (began_put _ _ _ _ _ B) as [_ Gx]. destruct (given_mark _ _ _ _ _ _ _ _ _ _ _ R Gx) as (l & w & Mx).
    destruct (Fh (Some (h_conn h))) as (Bo & _ & En & _). cbn [TRAcross.hop_ev] in Bo, En. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru). destruct (hand_start _ _ _ _ _ _ _ Su _ _ _ _ R (St _) En H) as (g & lg & sg & Ig & Eg & Wg).
    destruct (Kn _ _ (J_relays _ _ _ _ (A_rsp cd sd t x src h B H)) (ex_intro _ _ (J_answers _ _ None _ _ (W_for _ _ _ _ _ _ Mx La)))) as (q0' & Aq & _). apply join_answers in Aq as (h9 & m9 & q9 & Aq & Em9 & _). apply wire_answers in Aq as (g9 & l9 & w9 & b & nb & _ & Lb & -> & _). unfold up_at, spot_on in Em9. cbn [fst snd] in Em9. injection Em9 as <- Em9. rewrite <- Em9 in Lb. cbn [TRAcross.hop_ev] in Lb. clear g9 l9 w9 q9 q0' Em9.
    destruct (back_from _ _ _ _ Lb) as (u1 & u2 & f & Eu & Iu). destruct (up_claims _ _ _ Su _ _ _ Ru Bo (W_got _ _ _ _ _ _ Eu Iu) eq_refl) as (j & y & Ny & Fy & Ly & _). cbn [c_from c_to] in Fy, Ly. unfold over_ in Ly.
    destruct (nth_error (on_conn cd sd t (h_conn h)) j) as [z|] eqn:Nz. 2:{ pose proof (begun_recorded _ _ _ _ _ _ _ _ _ (h_conn h) R) as Br. unfold on_conn in Nz. rewrite <- Br, nth_error_map, Nz in Ny. discriminate Ny. }
    assert (y = sd_inst z) as -> by (unfold on_conn in Nz; rewrite <- (begun_recorded _ _ _ _ _ _ _ _ _ (h_conn h) R), nth_error_map, Nz in Ny; cbn in Ny; congruence).
    exists j, z. split; [exists b, nb; split; [exact Lb|]; intros q Lq; exists (sd_inst z); split; [exact Ny|lia]|]. split; [exact Nz|].
    pose proof (nth_error_In _ _ Nz) as Iz. apply filter_In in Iz as [Iz Ez]. apply Nat.eqb_eq in Ez.
    destruct (k_cross _ C _ _ _ _ (J_answers _ _ None _ _ (W_for _ _ _ _ _ _ Mx La)) (J_relays _ _ _ _ (A_rsp cd sd t x src h B H)) ltac:(unfold up_at; rewrite <- Eg; refine (J_answers _ _ (Some (h_conn h)) (false, ri_at g) (true, b) (W_for _ _ _ _ _ _ Ig _)); rewrite Eg; exact Lb)) as [No Ro].
    assert (Pz : up_at (sd_conn z) true (qi_at (sd_inst z)) = spot_on (Some (h_conn h)) (true, b)) by (unfold up_at, spot_on; cbn; now rewrite Ez, Fy).
    destruct (origin_known _ _ _ _ _ _ _ _ _ _ R Iz) as (o & Oz). destruct (sd_src z) as [k|] eqn:Sz; [|destruct No; rewrite <- Pz; apply J_own, A_made; now constructor].
    cbn [origin_of] in *. destruct (nth_error (holds (F := F) t) k) as [[i v]|] eqn:Nh; [|discriminate Oz]. cbn [option_map fst]. do 2 f_equal. 
    pose proof (stand_label rd cd sd Sd Pd _ _ _ _ _ Rd (gives_in _ _ _ _ Mx) La) as Qx. destruct (held_before _ _ _ _ _ _ _ _ _ _ _ _ R Nh) as (t1 & t2 & s1 & Et & K & R1 & Sh). pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R1) as Rd1. destruct (shown_stand rd cd sd Sd _ _ _ _ Rd1 Sh) as [(a' & At) Q1]. specialize (Q1 _ At).
    assert (Ea : down_at true a' = spot_on None (true, a)) by (apply Ro; rewrite <- Pz; apply J_relays, A_made; exact (M_req cd sd t z k i v t1 t2 a' Iz Sz Et K At)).
    unfold down_at, spot_on in Ea. cbn in Ea. injection Ea as <-.
    assert (Ed : down_ev (F := F) t = down_ev (F := F) t1 ++ down_ev (F := F) (PHold (F := F) i v :: t2)) by (rewrite Et; apply flat_map_app). rewrite Ed in Rd, Qx. pose proof (stand_stays rd cd sd Sd Pd _ _ _ _ _ _ Rd1 Rd Q1 (fun b1 Rb => run_det rd cd sd _ _ _ Rb Rd1)) as Qi. symmetry. exact (held_one rd cd sd Sd Mv Pd _ _ _ _ _ _ _ _ Rd1 Sh Rd Qi Qx).
  - intros x src h w g l s0 B H Mx Ig Eg. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru). pose proof (gen_some _ _ _ _ _ _ Rd (gives_in _ _ _ _ Mx)) as Lx. pose proof (gen_some _ _ _ _ _ _ Ru (gives_in _ _ _ _ Ig)) as Lg.
    destruct (Fh (Some (h_conn h))) as (_ & _ & En & _). cbn [TRAcross.hop_ev] in En. destruct (hand_start _ _ _ _ _ _ _ Su _ _ _ _ R (St _) En H) as (_ & _ & _ & _ & _ & Wg). assert (Wx : ri_at x < wrote_ (down_ev (F := F) t)) by exact (began_wrote _ _ _ _ _ B).
    refine (k_kind _ C _ _ _ _ (J_relays _ _ _ _ (A_rsp cd sd t x src h B H)) (J_says _ _ None _ (sent_claim _ _ _ _ Mx Wx)) (J_says _ _ (Some (h_conn h)) _ (sent_claim _ _ _ _ Ig ltac:(cbn [TRAcross.hop_ev]; congruence))) eq_refl _ _ _ eq_refl); [unfold c_at, up_at; cbn; now rewrite Eg|unfold Some_unit; cbn; lia|unfold Some_unit; cbn; lia].
Qed.
Theorem instep_known t s : PairR t s -> (forall c, Straight_ (up_ev c t)) -> InStep t -> Known (Actual t).
Proof.
  intros R St I. pose proof (instep_core _ _ R I) as C. apply (rooted_known _ _ R St C). destruct I as (Fh & Du & _). intros m q r A Re Sr. apply join_relays in Re.
  destruct (really_relays _ _ _ _ _ _ _ _ _ _ _ R Re) as [(x & src & h & B & H & -> & ->)|(y & k & i & v & t1 & t2 & a & _ & _ & _ & _ & _ & -> & _)].
  2:{ exfalso. apply join_answers in A as (h0 & m0 & q0 & A & Em & _). apply wire_answers in A as (? & ? & ? & ? & ? & _ & _ & -> & _). discriminate Em. }
  apply join_answers in A as (h0 & m0 & q0 & A & Em & _). apply wire_answers in A as (g & l & w & a & n & _ & L & -> & _). unfold down_at, spot_on in Em. cbn [fst snd] in Em. injection Em as <- Em. cbn [TRAcross.hop_ev] in L.
  destruct (Du _ _ _ B H ltac:(exists a, n; congruence)) as (j & z & (b & nb & Lb & _) & _). apply join_stray in Sr as (h1 & m1 & Sr & E). apply wire_stray in Sr as (g' & l' & w' & _ & L' & ->). unfold up_at, spot_on in E. cbn [fst snd] in E. injection E as <- E. cbn [TRAcross.hop_ev] in L'. congruence.
Qed.
Theorem instep_is t s : PairR t s -> (forall c, Straight_ (up_ev c t)) -> (InStep t <-> Core (Actual t) /\ Known (Actual t)).
Proof. intros R St. split; [intros I; split; [exact (instep_core _ _ R I)|exact (instep_known _ _ R St I)]|intros [C K]; exact (core_instep _ _ R St C K)]. Qed.
(** Wrongly answered: the facts are at odds, or one of them is missing. *)
Theorem wrong_known t s : PairR t s -> (forall h, Straight_ (hop_ev t h)) -> Wrongly_filed cd sd t -> ~ (Core (Actual t) /\ Known (Actual t)).
Proof. intros R St W C. exact (instep_not_wrong _ _ _ _ _ _ _ Sd Pd _ _ R (proj2 (instep_is _ _ R (fun c => St (Some c))) C) (St None) W). Qed.
End Linked.
