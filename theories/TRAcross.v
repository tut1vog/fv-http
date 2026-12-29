(** * SD-2.0-VI: a whole intermediary of HTTP/1.1, and the common core

    Every connection by itself ([TRHop], [TRNumber]), and what the
    intermediary makes of what: a response of one it had read, a request
    of one it had taken in hand.

    - [Facts]: what is known of an execution, in the terms of [TRCommon];
      [facts_more]: it only grows.
    - [safe_core]: what [TRPairs.SafeW] asks of who gets what, with the
      ends of the responses agreeing ([Agreed]), gives the core.
    - [core_wires]: and the core gives back, for each connection, what
      [SafeW] asks of it.
    - [core_stays]: what is wrong stays wrong. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRPairs TRCommon TRHop TRNumber TRStand.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** The last response of an exchange is not an interim one. *)
Lemma marks_end sw gs g s : In (g, true, s) (marks sw gs) -> exists l, gs = l ++ [g].
Proof. induction gs as [|h [|k gs] IH]; [intros []|intros [[= <- _]|[]]; exists []; reflexivity|]. change (marks sw (h :: k :: gs)) with ((h, false, false) :: marks sw (k :: gs)). intros [[=]|I]. destruct (IH I) as (l & ->). exists (h :: l). reflexivity. Qed.
Lemma last_final r cc sc t b g s : QARead.Run r cc sc t b -> In (g, true, s) (gives_ t) -> interim (rsp_status (ri_rsp g)) = false.
Proof.
  intros R I. unfold gives_ in I. apply in_flat_map in I as (e & I & J). apply in_split in I as (t1 & t2 & ->). destruct (run_at _ _ _ _ _ _ _ R) as ([k v] & b1 & R0 & (O & _)). unfold Asks, SAsks in O.
  assert (An : forall gs sw a w c, In (g, true, s) (marks sw gs) -> HFServerConn.Replied a (map fst (s_pre v) ++ news gs) w c -> interim (rsp_status (ri_rsp g)) = false).
  { intros gs sw a w c M Rp. apply marks_end in M as (l & ->). apply replied_last in Rp as (l' & r0 & E & F & _). unfold news in E. rewrite map_app, app_assoc in E. apply app_inj_tail in E as [_ E]. cbn in E. now rewrite E. }
  destruct e; try contradiction J; cbn [server_ev asks SOccurs fst snd] in O.
  - destruct O as ((_ & _ & a & k0 & _ & Rp & _) & _). exact (An _ _ _ _ _ J Rp).
  - destruct O as ((_ & _ & a & _ & _ & Rp & _) & _). exact (An _ _ _ _ _ J Rp).
  - destruct J as [[= -> E _]|[]]. now apply negb_true_iff.
Qed.

Lemma read_file t y : In y (reads_in t) -> exists w, In (rd_owner y, rd_from y, rd_to y, rd_final y, w) (files_ t).
Proof. unfold reads_in, files_. intros I. apply in_flat_map in I as (e & I & J). destruct e; try contradiction J. destruct J as [<-|[]]. eexists. apply in_flat_map. eexists. split; [exact I|now left]. Qed.

Section Across.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Variable own : nat.
Local Abbreviation PairR := (Pair rd ru cd sd cu su G).
Local Abbreviation read_of := (read_of cd sd).
Hypothesis Sd : Solid rd.
Hypothesis Su : Solid ru.
Hypothesis Pd : Stops rd.

(** [None] is the client's connection, [Some c] one of the others. *)
Definition hop_ev (t : list (pev F)) (h : option nat) : list xev := match h with None => down_ev (F := F) t | Some c => up_ev c t end.
Local Abbreviation place := (@spot (option nat * bool)).
Definition down_at (d : bool) (p : nat) : place := ((None, d), p).
Definition up_at (c : nat) (d : bool) (p : nat) : place := ((Some c, d), p).
Inductive Made (t : list (pev F)) : @fact (option nat * nat) (option nat * bool) -> Prop :=
| M_rsp x src h n r y : Began cd sd t x src -> read_of t src = Some (h, n, r) -> nth_error (reads_in (up_ev (h_conn h) t)) n = Some y -> Made t (Relays (down_at false (ri_at x)) (up_at (h_conn h) false (rd_from y)))
| M_req y k i v t1 t2 a : In y (sends (F := F) t) -> sd_src y = Some k -> t = t1 ++ PHold (F := F) i v :: t2 -> k = len (holds (F := F) t1) -> Stands_at (book_of (down_ev (F := F) t1)) i a -> Made t (Relays (up_at (sd_conn y) true (qi_at (sd_inst y))) (down_at true a))
| M_own y : In y (sends (F := F) t) -> sd_src y = None -> Made t (Own (up_at (sd_conn y) true (qi_at (sd_inst y)))).
Definition Facts (t : list (pev F)) : @fact (option nat * nat) (option nat * bool) -> Prop := Joined (fun h => Wire (hop_ev t h)) (Made t).

Lemma made_relays t m r : Made t (Relays m r) ->
  (exists x src h n r0 y, Began cd sd t x src /\ read_of t src = Some (h, n, r0) /\ nth_error (reads_in (up_ev (h_conn h) t)) n = Some y /\ m = down_at false (ri_at x) /\ r = up_at (h_conn h) false (rd_from y)) \/
  exists y k i v t1 t2 a, In y (sends (F := F) t) /\ sd_src y = Some k /\ t = t1 ++ PHold (F := F) i v :: t2 /\ k = len (holds (F := F) t1) /\ Stands_at (book_of (down_ev (F := F) t1)) i a /\ m = up_at (sd_conn y) true (qi_at (sd_inst y)) /\ r = down_at true a.
Proof. intros M. inversion M; subst; [left; eauto 12|right; do 7 eexists; eauto 9]. Qed.
Lemma made_own t m : Made t (Own m) -> exists y, In y (sends (F := F) t) /\ sd_src y = None /\ m = up_at (sd_conn y) true (qi_at (sd_inst y)).
Proof. intros M. inversion M; subst. eauto. Qed.
Lemma hop_more t t' h : hop_ev (t ++ t') h = hop_ev t h ++ hop_ev t' h.
Proof. destruct h; apply flat_map_app. Qed.
Lemma sends_more t t' y : In y (sends (F := F) t) -> In y (sends (F := F) (t ++ t')).
Proof. intros I. unfold sends. rewrite flat_map_app. apply in_or_app. now left. Qed.
Theorem facts_more t t' f : Facts t f -> Facts (t ++ t') f.
Proof.
  intros J. destruct J as [h c Q|h m q Q|h m Q|h m b Q|m r M|m M]; try (constructor; rewrite hop_more; apply wire_more; exact Q).
  - constructor. inversion M as [x src h n r0 y B Rd N|y k i v t1 t2 a I S E K A|]; subst.
    + apply (M_rsp _ x src h n r0 y); [|now apply read_kept|].
      * destruct B as (t1 & w & t2 & -> & H). exists t1, w, (t2 ++ t'). split; [now rewrite <- app_assoc|exact H].
      * unfold reads_in, up_ev in *. rewrite !flat_map_app. now apply nth_more.
    + apply (M_req _ y (len (holds (F := F) t1)) i v t1 (t2 ++ t') a); auto; [now apply sends_more|now rewrite <- app_assoc].
  - constructor. inversion M; subst. constructor; [now apply sends_more|assumption].
Qed.
Corollary core_stays t t' : ~ Core (Facts t) -> ~ Core (Facts (t ++ t')).
Proof. apply conflict_stays. intros f. apply facts_more. Qed.

Lemma hop_run t s h : PairR t s -> exists r c d b, Solid r /\ QARead.Run r c d (hop_ev t h) b.
Proof. intros R. destruct h as [c|]; [destruct (qa_pair_each _ _ _ _ _ _ _ _ _ c R) as (b & Rb); exists ru, cu, su, b; auto|exists rd, cd, sd, (p_dn s); split; [exact Sd|exact (qa_pair_down _ _ _ _ _ _ _ _ _ R)]]. Qed.
(** ** What the core has over [SafeW] *)
(** On every connection the two ends agree where each response ends, and
    the client threw nothing away. *)
Definition Agreed (t : list (pev F)) : Prop := forall h, Ends_ (hop_ev t h) /\ Straight_ (hop_ev t h).
(** The name for the intermediary's own requests is no exchange's, and a
    status code is one. *)
Definition Fresh (t : list (pev F)) : Prop := forall x src, In (x, src) (gives (F := F) t) -> ri_group x <> own /\ 100 <= rsp_status (ri_rsp x).
Lemma given_mark t s x src : PairR t s -> In (x, src) (gives (F := F) t) -> exists l w, In (x, l, w) (gives_ (down_ev (F := F) t)).
Proof.
  intros R I. pose proof (given_recorded _ _ _ _ _ _ _ _ _ R) as E. apply (in_map fst) in I. rewrite E in I. change (In x (gens (down_ev (F := F) t))) in I. rewrite <- gives_gens in I. apply in_map_iff in I as ([[g l] w] & <- & I). exists l, w. exact I.
Qed.
Lemma sent_begun t s y : PairR t s -> In y (sends (F := F) t) -> exists i, nth_error (filter (fun y' => sd_conn y' =? sd_conn y) (sends (F := F) t)) i = Some y /\ nth_error (begun (up_ev (sd_conn y) t)) i = Some (sd_inst y).
Proof.
  intros R I. assert (J : In y (filter (fun y' => sd_conn y' =? sd_conn y) (sends (F := F) t))) by (apply filter_In; split; [exact I|apply Nat.eqb_refl]). apply In_nth_error in J as (i & N). exists i. split; [exact N|]. rewrite <- (begun_recorded _ _ _ _ _ _ _ _ _ (sd_conn y) R), nth_error_map, N. reflexivity.
Qed.
Lemma began_put t x src : Began cd sd t x src -> Put_out cd sd t x src /\ In (x, src) (gives (F := F) t).
Proof. intros (t1 & y & t2 & E & I & _ & L). split; [exists t1, y, t2; auto|]. rewrite E. unfold gives. rewrite flat_map_app. apply in_or_app. now left. Qed.
Theorem safe_core t s : PairR t s -> DownE cd sd t -> (forall c, BoundaryB (up_ev c t) /\ HopB (up_ev c t) /\ Level (up_ev c t)) -> GivenBack cd sd own t -> FinalToo cd sd t -> Agreed t -> Fresh t -> Core (Facts t).
Proof.
  intros R Dn Up Gb Ft Ag Fr. assert (Hp : forall h, Core (Wire (hop_ev t h))).
  { intros h. destruct (Ag h) as [En St]. destruct (hop_run _ _ h R) as (r & c & d & b & So & Rh). apply (hop_safe _ _ _ So _ _ Rh St). split; [|exact En]. destruct h as [c0|]; [exact (Up c0)|exact Dn]. }
  pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd.
  assert (Sp : forall x src h n r y, Began cd sd t x src -> read_of t src = Some (h, n, r) -> nth_error (reads_in (up_ev (h_conn h) t)) n = Some y ->
    rd_owner y = h_for h /\ In (h_for h, rd_from y, rd_to y) (took_in (up_ev (h_conn h) t)) /\ rd_from y < rd_to y /\ exists z, nth_error (filter (fun y => sd_conn y =? h_conn h) (sends (F := F) t)) (h_for h) = Some z /\ for_whom cd sd own t (sd_src z) = ri_group x).
  { intros x src h n r y B E N. destruct (read_there _ _ _ _ _ _ _ _ _ _ _ _ _ R E) as (k & e & fin & _ & _ & _ & Nr & _). rewrite N in Nr. injection Nr as ->. cbn [rd_owner rd_from rd_to]. split; [reflexivity|]. apply nth_error_In in N. unfold reads_in in N. apply in_flat_map in N as (a & Ia & J). destruct a; try contradiction J. destruct J as [[= -> -> -> -> ->]|[]].
    split; [unfold took_in; apply in_flat_map; eexists; split; [exact Ia|now left]|]. split; [|exact (Gb _ _ _ _ _ (proj1 (began_put _ _ _ B)) E)].
    destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (b & Rb). apply in_split in Ia as (l1 & l2 & El). rewrite El in Rb. destruct (run_at _ _ _ _ _ _ _ Rb) as (b0 & b1 & _ & (_ & _ & Fa)). cbn [xfacts] in Fa. lia. }
  apply hops_core; [exact Hp| |].
  - (* who gets it *)
    intros m q r q' A Re A'. apply join_answers in A as (h0 & m0 & q0 & A & -> & ->). apply join_answers in A' as (h1 & m1 & q1 & A' & -> & ->). apply join_relays in Re. destruct (made_relays _ _ _ Re) as [(x & src & h & n & r0 & y & B & E & N & Em & Er)|(y & k & i & v & t1 & t2 & a & I & S & Et & K & At & Em & Er)].
    2:{ exfalso. apply wire_answers in A as (? & ? & ? & ? & ? & _ & _ & -> & _). discriminate Em. }
    apply wire_answers in A as (x' & l & w & a & na & Ix & Lx & -> & ->). apply wire_answers in A' as (g & l' & w' & b & nb & Ig & Lg & -> & ->). unfold down_at, up_at, spot_on in *. cbn [fst snd] in *. injection Em as -> Em. injection Er as -> Er. symmetry in Em, Er. cbn [hop_ev] in *.
    destruct (began_put _ _ _ B) as [_ Gx]. destruct (given_mark _ _ _ _ R Gx) as (lx & wx & Mx). assert (X : (x, lx, wx) = (x', l, w)) by (apply (give_same _ _ _ Sd _ _ _ _ Rd Mx Ix); exact Em). injection X as <- _ _. clear Mx Em.
    destruct (Sp _ _ _ _ _ _ B E N) as (_ & Tk & Lt & z & Nz & Wz). destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru). destruct (Up (h_conn h)) as (Bo & Ho & _).
    assert (Nq : nth_error (begun (up_ev (h_conn h) t)) (h_for h) = Some (sd_inst z)) by (rewrite <- (begun_recorded _ _ _ _ _ _ _ _ _ (h_conn h) R), nth_error_map, Nz; reflexivity).
    assert (Eb : b = qi_at (sd_inst z)).
    { destruct (Ho _ _ _ (rd_from y) Tk ltac:(lia)) as (a1 & n1 & L1 & Al). rewrite Er, Lg in L1. injection L1 as <- <-. specialize (Al b ltac:(lia)). destruct (back_from _ _ _ _ Lg) as (u1 & u2 & f & Eu & Iu).
      destruct (up_claims _ _ _ Su _ _ _ Ru Bo (W_got _ _ _ _ _ _ Eu Iu) eq_refl) as (j & y' & Ny & Fy & Ly & _). cbn [c_from c_to] in Fy, Ly. pose proof (of_req_one _ _ _ _ _ _ _ _ Ru Ny _ Al) as Ej. unfold over_ in Ly. rewrite Ej in Nq by lia. rewrite Nq in Ny. injection Ny as <-. exact Fy. }
    assert (One : forall z', In z' (sends (F := F) t) -> sd_conn z' = h_conn h -> qi_at (sd_inst z') = b -> z' = z).
    { intros z' Iz Ec Eq. destruct (sent_begun _ _ _ R Iz) as (j & Nj & Bj). rewrite Ec in *. assert (j = h_for h) as ->; [|congruence]. destruct (proj2 (begun_place _ _ _ _ _ Ru) _ _ Bj) as (_ & _ & P1). apply (of_one _ _ _ _ _ b _ _ Ru); [exists (sd_inst z'); split; [exact Bj|lia]|exists (sd_inst z); split; [exact Nq|]]. destruct (proj2 (begun_place _ _ _ _ _ Ru) _ _ Nq) as (_ & _ & P2). lia. }
    split.
    + intros O. apply join_own in O. destruct (made_own _ _ O) as (z' & Iz & Sz & Ez). unfold up_at in Ez. injection Ez as Ec Eq. symmetry in Ec, Eq. rewrite (One _ Iz Ec Eq) in Sz. rewrite Sz in Wz. cbn in Wz. exact (proj1 (Fr _ _ Gx) (eq_sym Wz)).
    + intros q0 Rq. apply join_relays in Rq. destruct (made_relays _ _ _ Rq) as [(? & ? & ? & ? & ? & ? & _ & _ & _ & Ez & _)|(z' & k & i & v & t1 & t2 & a' & Iz & Sz & Et & K & At & Ez & ->)]; [discriminate Ez|]. unfold up_at in Ez. injection Ez as Ec Eq. symmetry in Ec, Eq. rewrite (One _ Iz Ec Eq) in Sz. unfold down_at. do 2 f_equal.
      assert (Nh : nth_error (holds (F := F) t) k = Some (i, v)) by (rewrite Et, K; unfold holds; rewrite flat_map_app; cbn [flat_map app]; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity). rewrite Sz in Wz. cbn [for_whom] in Wz. rewrite Nh in Wz. subst i.
      pose proof (stand_label rd cd sd Sd Pd _ _ _ _ _ Rd (gives_in _ _ _ _ Ix) Lx) as Q. rewrite Et in R. destruct (joint_at _ _ _ _ _ _ _ _ _ _ _ R) as (s1 & s2 & R1 & Hs). assert (Sh : shown (p_dn s1) (ri_group x) v) by (inversion Hs as [| | | |? ? ? _ Hp']; subst; inversion Hp'; subst; assumption).
      pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R1) as Rd1. pose proof (proj2 (shown_stand rd cd sd Sd _ _ _ _ Rd1 Sh) _ At) as Q1. assert (Ed : down_ev (F := F) t = down_ev (F := F) t1 ++ down_ev (F := F) (PHold (F := F) (ri_group x) v :: t2)) by (rewrite Et; apply flat_map_app).
      rewrite Ed in Rd, Q. pose proof (stand_stays rd cd sd Sd Pd _ _ _ _ _ _ Rd1 Rd Q1 (fun b1 Rb => run_det rd cd sd _ _ _ Rb Rd1)) as Q2. exact (stand_one _ _ _ _ _ Q2 Q).
  - (* a last one is made of a last one *)
    intros m r c d Re Jc Jd Ec Ed Sc Sdd La. apply join_relays in Re. apply join_says in Jc as (h0 & c0 & Pc & ->). apply join_says in Jd as (h1 & d0 & Pd0 & ->). rewrite at_on in Ec, Ed. cbn [on_hop c_last] in *.
    destruct (made_relays _ _ _ Re) as [(x & src & h & n & r0 & y & B & E & N & -> & ->)|(y & k & i & v & t1 & t2 & a & _ & _ & _ & _ & _ & -> & ->)].
    + unfold down_at, up_at, spot_on in *. unfold c_at in Ec, Ed. cbn [fst snd] in Ec, Ed. injection Ec as -> Ec1 Ec2. injection Ed as -> Ed1 Ed2. destruct (began_put _ _ _ B) as [_ Gx]. destruct (given_mark _ _ _ _ R Gx) as (l & w & Mx).
      assert (l = true) as ->.
      { destruct (k_line _ (Hp None) _ _ Pc (W_give _ _ _ _ Mx)) as (_ & _ & L & _); [|cbn in L; congruence]. split; [exact Ec1|]. pose proof (gen_some _ _ _ _ _ _ Rd (gives_in _ _ _ _ Mx)). unfold Some_unit in Sc. cbn [on_hop c_from c_to] in *. lia. }
      pose proof (last_final _ _ _ _ _ _ _ Rd Mx) as Fi. assert (Ls : last_ (ri_rsp x) = true).
      { pose proof (proj2 (Fr _ _ Gx)) as P. unfold interim in Fi. unfold last_. destruct (Nat.leb_spec 200 (rsp_status (ri_rsp x))) as [Q|Q]; [reflexivity|]. rewrite (proj2 (Nat.leb_le _ _) P), (proj2 (Nat.ltb_lt _ _) Q) in Fi. cbn in *. now apply negb_false_iff. }
      destruct (Ft _ _ _ _ _ B E Ls) as (y' & N' & Fy). rewrite N in N'. injection N' as <-. destruct (Sp _ _ _ _ _ _ B E N) as (_ & _ & Lt & _). destruct (read_file _ _ (nth_error_In _ _ N)) as (w' & Iw).
      destruct (k_line _ (Hp (Some (h_conn h))) _ _ Pd0 (W_file _ _ _ _ _ _ Iw)) as (_ & _ & L & _); [|cbn in L; congruence]. split; [exact Ed1|]. unfold Some_unit in Sdd. cbn [on_hop c_from c_to] in *. lia.
    + unfold down_at, spot_on, c_at in Ed. cbn [fst snd] in Ed. injection Ed as -> Ed1 Ed2. inversion Pd0; subst; cbn in *; try discriminate; reflexivity.
Qed.
Theorem core_wires t s : PairR t s -> Core (Facts t) -> forall h, BoundaryB (hop_ev t h) /\ HopB (hop_ev t h) /\ Ends_ (hop_ev t h) /\ Out_ (hop_ev t h).
Proof.
  intros R C h. destruct (hop_run _ _ h R) as (r & c & d & b & So & Rh). apply (core_hop _ _ _ So _ _ Rh). refine (proj1 (core_hops _ _ _ C) h). intros h' m r' W. inversion W.
Qed.
End Across.
