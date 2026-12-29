(** * SD-2.0-VI: what happened, and what is known of it

    [TRAcross.Facts] has a response made of another only when that other
    had been read to its end, as [TRPairs.read_of] does.  That is how the
    HTTP/1.1 instance comes to know a source; it is no part of what being
    out of step means.  Here is what happened, whether or not it was read:
    a response taken in hand while it is still arriving begins at a place
    too.

    - [Actual]: all of it, [ActualDesync]: it contradicts itself.
    - [facts_actual], [seen_actual]: what [Facts] has did happen, so what
      is out of step there is out of step in fact.
    - [Fair]: each connection is in order, and each response is made of
      the answer to a request that was sent for the one it is given to, by
      [TROrigin.Caused].  It need not have been read to its end.
      [fair_core]: then nothing contradicts anything.
    - [read_fair], [secure_actual]: what [TRWhole.Secure] asks is one way
      to have that, for responses read to their ends, and with a number
      [own] that no exchange has. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRPairs TRWhole TRCommon TRHop TRNumber TRStand TRAcross TROrigin.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section Actual.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Local Abbreviation PairR := (Pair rd ru cd sd cu su G).
Local Abbreviation read_of := (read_of cd sd).
Local Abbreviation Made := (Made cd sd).
Local Abbreviation hop_ev := (hop_ev cd sd).
Local Abbreviation Facts := (Facts cd sd).
Local Abbreviation Began := (Began cd sd).
Hypothesis Sd : Solid rd.
Hypothesis Su : Solid ru.
Hypothesis Pd : Stops rd.

Local Abbreviation hand_of := (hand_of cd sd).
Local Abbreviation Caused := (Caused cd sd).
Inductive Really (t : list (pev F)) : @fact (option nat * nat) (option nat * bool) -> Prop :=
| A_made f : Made t f -> Really t f
| A_rsp x src h : Began t x src -> hand_of t src = Some h -> Really t (Relays (down_at false (ri_at x)) (up_at (h_conn h) false (h_at h))).
Definition Actual (t : list (pev F)) : @fact (option nat * nat) (option nat * bool) -> Prop := Joined (fun h => Wire (hop_ev t h)) (Really t).
Definition ActualDesync (t : list (pev F)) : Prop := ~ Core (Actual t).

Theorem facts_actual t f : Facts t f -> Actual t f.
Proof. intros J. destruct J; constructor; auto; now apply A_made. Qed.
(** What is found out of step, is. *)
Theorem seen_actual t : ~ Core (Facts t) -> ActualDesync t.
Proof. apply conflict_stays. exact (facts_actual t). Qed.

Lemma read_hand t s src h n r : PairR t s -> read_of t src = Some (h, n, r) -> hand_of t src = Some h /\ exists e fin, nth_error (reads_in (up_ev (h_conn h) t)) n = Some (mkReading (h_for h) r (h_at h) e fin).
Proof. intros R E. destruct (read_there _ _ _ _ _ _ _ _ _ _ _ _ _ R E) as (k & e & fin & -> & N & _ & Nr & _). split; [exact N|eauto]. Qed.
Lemma really_relays t s m r : PairR t s -> Really t (Relays m r) ->
  (exists x src h, Began t x src /\ hand_of t src = Some h /\ m = down_at false (ri_at x) /\ r = up_at (h_conn h) false (h_at h)) \/
  exists y k i v t1 t2 a, In y (sends (F := F) t) /\ sd_src y = Some k /\ t = t1 ++ PHold (F := F) i v :: t2 /\ k = len (holds (F := F) t1) /\ Stands_at (book_of (down_ev (F := F) t1)) i a /\ m = up_at (sd_conn y) true (qi_at (sd_inst y)) /\ r = down_at true a.
Proof.
  intros R M. inversion M as [f M'|x src h B H]; subst; [|left; eauto 8]. destruct (made_relays _ _ _ _ _ M') as [(x & src & h & n & r0 & y & B & E & N & -> & ->)|Q]; [left|right; exact Q].
  destruct (read_hand _ _ _ _ _ _ R E) as (H & e & fin & N'). rewrite N in N'. injection N' as ->. exists x, src, h. auto.
Qed.
Lemma really_own t m : Really t (Own m) -> exists y, In y (sends (F := F) t) /\ sd_src y = None /\ m = up_at (sd_conn y) true (qi_at (sd_inst y)).
Proof. intros M. inversion M as [f M'|]; subst. exact (made_own _ _ _ _ M'). Qed.

(** ** Nothing out of step *)
(** On each connection: the requests, whose response each one is, where
    the responses end, and who leaves HTTP. *)
Definition Fair_hops (t : list (pev F)) : Prop := forall h, BoundaryB (hop_ev t h) /\ HopB (hop_ev t h) /\ Ends_ (hop_ev t h) /\ Out_ (hop_ev t h).
(** What is given for a request is made of the answer to one sent for it,
    whether or not that has been read to its end. *)
Definition BackTo (t : list (pev F)) : Prop := forall x src h, Began t x src -> hand_of t src = Some h -> Caused t h (ClientRequest (ri_group x)).
(** A final one is made of a final one. *)
Definition FinalTo (t : list (pev F)) : Prop := forall x src h w g l s, Began t x src -> hand_of t src = Some h -> In (x, true, w) (gives_ (down_ev (F := F) t)) -> In (g, l, s) (gives_ (up_ev (h_conn h) t)) -> ri_at g = h_at h -> l = true.
Definition Fair (t : list (pev F)) : Prop := Fair_hops t /\ BackTo t /\ FinalTo t.
(** The same, asked only of what is given to a request that has been come
    upon.  What stands at [p] was given to a request that had been come upon. *)
Definition Asked_ (t : list xev) (p : nat) : Prop := exists a n, nth_error (bk_back (book_of t)) p = Some (Some (a, n)).
Definition Due (t : list (pev F)) : Prop := forall x src h, Began t x src -> hand_of t src = Some h -> Asked_ (down_ev (F := F) t) (ri_at x) -> Caused t h (ClientRequest (ri_group x)).
Definition InStep (t : list (pev F)) : Prop := Fair_hops t /\ Due t /\ FinalTo t.
Theorem fair_instep t : Fair t -> InStep t.
Proof. intros (A & B & C). split; [exact A|]. split; [intros x src h Be H _; exact (B _ _ _ Be H)|exact C]. Qed.
Theorem fair_core t s : PairR t s -> Fair t -> Core (Actual t).
Proof.
  intros R (Fh & Fd & Fl). assert (Hp : forall h, Core (Wire (hop_ev t h))).
  { intros h. destruct (hop_run _ _ _ _ _ _ _ Sd Su _ _ h R) as (r & c & d & b & So & Rh). exact (proj2 (hop_is _ _ _ So _ _ Rh) (Fh h)). }
  pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd.
  apply hops_core; [exact Hp| |].
  - intros m q r q' A Re A'. apply join_answers in A as (h0 & m0 & q0 & A & -> & ->). apply join_answers in A' as (h1 & m1 & q1 & A' & -> & ->). apply join_relays in Re. destruct (really_relays _ _ _ _ R Re) as [(x & src & h & B & E & Em & Er)|(y & k & i & v & t1 & t2 & a & I & S & Et & K & At & Em & Er)].
    2:{ exfalso. apply wire_answers in A as (? & ? & ? & ? & ? & _ & _ & -> & _). discriminate Em. }
    apply wire_answers in A as (x' & l & w & a & na & Ix & Lx & -> & ->). apply wire_answers in A' as (g & l' & w' & b & nb & Ig & Lg & -> & ->). unfold down_at, up_at, spot_on in *. cbn [fst snd] in *. injection Em as -> Em. injection Er as -> Er. symmetry in Em, Er. cbn [TRAcross.hop_ev] in *.
    destruct (began_put _ _ _ _ _ B) as [_ Gx]. destruct (given_mark _ _ _ _ _ _ _ _ _ _ _ R Gx) as (lx & wx & Mx). assert (X : (x, lx, wx) = (x', l, w)) by (apply (give_same _ _ _ Sd _ _ _ _ Rd Mx Ix); exact Em). injection X as <- _ _. clear Mx Em.
    destruct (Fd _ _ _ B E) as (j0 & z & (a1 & n1 & L1 & Al) & Nz & Wz). unfold on_conn in Nz. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru). destruct (Fh (Some (h_conn h))) as (Bo & _). cbn [TRAcross.hop_ev] in Bo.
    assert (Nq : nth_error (begun (up_ev (h_conn h) t)) j0 = Some (sd_inst z)) by (rewrite <- (begun_recorded _ _ _ _ _ _ _ _ _ (h_conn h) R), nth_error_map, Nz; reflexivity).
    assert (Eb : b = qi_at (sd_inst z)).
    { rewrite Er, Lg in L1. injection L1 as <- <-. specialize (Al b ltac:(lia)). destruct (back_from _ _ _ _ Lg) as (u1 & u2 & f & Eu & Iu).
      destruct (up_claims _ _ _ Su _ _ _ Ru Bo (W_got _ _ _ _ _ _ Eu Iu) eq_refl) as (j & y' & Ny & Fy & Ly & _). cbn [c_from c_to] in Fy, Ly. pose proof (of_req_one _ _ _ _ _ _ _ _ Ru Ny _ Al) as Ej. unfold over_ in Ly. rewrite Ej in Nq by lia. rewrite Nq in Ny. injection Ny as <-. exact Fy. }
    assert (One : forall z', In z' (sends (F := F) t) -> sd_conn z' = h_conn h -> qi_at (sd_inst z') = b -> z' = z).
    { intros z' Iz Ec Eq. destruct (sent_begun _ _ _ _ _ _ _ _ _ _ R Iz) as (j & Nj & Bj). rewrite Ec in *. assert (j = j0) as ->; [|congruence]. destruct (proj2 (begun_place _ _ _ _ _ Ru) _ _ Bj) as (_ & _ & P1). apply (of_one _ _ _ _ _ b _ _ Ru); [exists (sd_inst z'); split; [exact Bj|lia]|exists (sd_inst z); split; [exact Nq|]]. destruct (proj2 (begun_place _ _ _ _ _ Ru) _ _ Nq) as (_ & _ & P2). lia. }
    split.
    + intros O. apply join_own in O. destruct (really_own _ _ O) as (z' & Iz & Sz & Ez). unfold up_at in Ez. injection Ez as Ec Eq. symmetry in Ec, Eq. rewrite (One _ Iz Ec Eq) in Sz. rewrite Sz in Wz. discriminate Wz.
    + intros q0 Rq. apply join_relays in Rq. destruct (really_relays _ _ _ _ R Rq) as [(? & ? & ? & _ & _ & Ez & _)|(z' & k & i & v & t1 & t2 & a' & Iz & Sz & Et & K & At & Ez & ->)]; [discriminate Ez|]. unfold up_at in Ez. injection Ez as Ec Eq. symmetry in Ec, Eq. rewrite (One _ Iz Ec Eq) in Sz. unfold down_at. do 2 f_equal.
      assert (Nh : nth_error (holds (F := F) t) k = Some (i, v)) by (rewrite Et, K; unfold holds; rewrite flat_map_app; cbn [flat_map app]; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity). rewrite Sz in Wz. cbn [origin_of] in Wz. rewrite Nh in Wz. cbn in Wz. injection Wz as ->.
      pose proof (stand_label rd cd sd Sd Pd _ _ _ _ _ Rd (gives_in _ _ _ _ Ix) Lx) as Q. rewrite Et in R. destruct (joint_at _ _ _ _ _ _ _ _ _ _ _ R) as (s1 & s2 & R1 & Hs). assert (Sh : shown (p_dn s1) (ri_group x) v) by (inversion Hs as [| | | |? ? ? _ Hp']; subst; inversion Hp'; subst; assumption).
      pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R1) as Rd1. pose proof (proj2 (shown_stand rd cd sd Sd _ _ _ _ Rd1 Sh) _ At) as Q1. assert (Ed : down_ev (F := F) t = down_ev (F := F) t1 ++ down_ev (F := F) (PHold (F := F) (ri_group x) v :: t2)) by (rewrite Et; apply flat_map_app).
      rewrite Ed in Rd, Q. pose proof (stand_stays rd cd sd Sd Pd _ _ _ _ _ _ Rd1 Rd Q1 (fun b1 Rb => run_det rd cd sd _ _ _ Rb Rd1)) as Q2. exact (stand_one _ _ _ _ _ Q2 Q).
  - intros m r c d Re Jc Jd Ec Ed Sc Sdd La. apply join_relays in Re. apply join_says in Jc as (h0 & c0 & Pc & ->). apply join_says in Jd as (h1 & d0 & Pd0 & ->). rewrite at_on in Ec, Ed. cbn [on_hop c_last] in *.
    destruct (really_relays _ _ _ _ R Re) as [(x & src & h & B & E & -> & ->)|(y & k & i & v & t1 & t2 & a & _ & _ & _ & _ & _ & -> & ->)].
    + unfold down_at, up_at, spot_on in *. unfold c_at in Ec, Ed. cbn [fst snd] in Ec, Ed. injection Ec as -> Ec1 Ec2. injection Ed as -> Ed1 Ed2. destruct (began_put _ _ _ _ _ B) as [_ Gx]. destruct (given_mark _ _ _ _ _ _ _ _ _ _ _ R Gx) as (l & w & Mx).
      assert (l = true) as ->.
      { rewrite <- (claim_last _ _ _ Sd _ _ _ _ _ _ Rd (Hp None) Mx Pc Ec1 Ec2 Sc). exact La. }
      destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru). cbn [TRAcross.hop_ev] in Pd0. destruct (claim_give _ _ _ Su _ _ _ Ru (Hp (Some (h_conn h))) Pd0 Ed1 Sdd) as (g & sg & Ig & Eg). rewrite Ed2 in Eg. exact (Fl _ _ _ _ _ _ _ B E Mx Ig Eg).
    + unfold down_at, spot_on, c_at in Ed. cbn [fst snd] in Ed. injection Ed as -> Ed1 Ed2. inversion Pd0; subst; cbn in *; try discriminate; reflexivity.
Qed.

(** What [SafeW] asks is that, for what was read to its end. *)
Theorem read_fair t s own : PairR t s -> DownE cd sd t -> (forall c, BoundaryB (up_ev c t) /\ HopB (up_ev c t) /\ Level (up_ev c t)) -> GivenBack cd sd own t -> FinalToo cd sd t -> Agreed cd sd t -> Fresh cd sd own t -> Read_whole cd sd t -> Fair t.
Proof.
  intros R Dn Up Gb Ft Ag Fr W.
  assert (Fh : Fair_hops t).
  { intros h. destruct (Ag h) as [En St]. destruct (hop_run _ _ _ _ _ _ _ Sd Su _ _ h R) as (r & c & d & b & So & Rh). apply (hop_is _ _ _ So _ _ Rh). apply (hop_safe _ _ _ So _ _ Rh St). split; [|exact En]. destruct h as [c0|]; [exact (Up c0)|exact Dn]. }
  assert (Rd_ : forall x src h, Began t x src -> hand_of t src = Some h -> exists n r e fin w, read_of t src = Some (h, n, r) /\ nth_error (reads_in (up_ev (h_conn h) t)) n = Some (mkReading (h_for h) r (h_at h) e fin) /\ In (h_for h, h_at h, e, fin, w) (files_ (up_ev (h_conn h) t)) /\ h_at h < e).
  { intros x src h B H. destruct (began_put _ _ _ _ _ B) as [_ Gx]. assert (E : exists n r, read_of t src = Some (h, n, r)).
    { unfold Read_whole, read_wholeb in W. rewrite forallb_forall in W. specialize (W _ Gx). cbn [snd] in W. destruct src as [|k|k]; try discriminate H. cbn [whole_src TROrigin.hand_of TRPairs.read_of] in *. rewrite H in *. unfold whole_view in W. destruct (h_view h) as [n r|]; [eauto|discriminate W]. }
    destruct E as (n & r & E). destruct (read_hand _ _ _ _ _ _ R E) as (_ & e & fin & N). destruct (read_file _ _ (nth_error_In _ _ N)) as (w & J). cbn [rd_owner rd_from rd_to rd_final] in J.
    destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru). destruct (Ag (Some (h_conn h))) as [_ St]. cbn [TRAcross.hop_ev] in St. exists n, r, e, fin, w. split; [exact E|]. split; [exact N|]. split; [exact J|]. exact (file_some _ _ _ _ _ _ _ _ _ _ Ru St J). }
  split; [exact Fh|]. split.
  - intros x src h B H. destruct (Rd_ _ _ _ B H) as (n & r & e & fin & w & E & _ & J & Lt). destruct (began_put _ _ _ _ _ B) as [Po Gx]. destruct (numbers_old _ _ _ _ _ _ (proj1 (Fr _ _ Gx)) (Gb _ _ _ _ _ Po E)) as (z & Nz & Oz). exists (h_for h), z. split; [|split; [exact Nz|exact Oz]].
    apply (proj1 (proj2 (Up (h_conn h))) _ _ _ _ (file_took _ _ _ _ _ _ J)). lia.
  - intros x src h w0 g l s0 B H Mx Ig Eg. destruct (Rd_ _ _ _ B H) as (n & r & e & fin & w & E & N & J & Lt). destruct (began_put _ _ _ _ _ B) as [_ Gx]. pose proof (last_final _ _ _ _ _ _ _ (qa_pair_down _ _ _ _ _ _ _ _ _ R) Mx) as Fi.
    assert (Ls : last_ (ri_rsp x) = true).
    { pose proof (proj2 (Fr _ _ Gx)) as P. unfold interim in Fi. unfold last_. destruct (Nat.leb_spec 200 (rsp_status (ri_rsp x))) as [Q|Q]; [reflexivity|]. rewrite (proj2 (Nat.leb_le _ _) P), (proj2 (Nat.ltb_lt _ _) Q) in Fi. cbn in *. now apply negb_false_iff. }
    destruct (Ft _ _ _ _ _ B E Ls) as (y & N' & Fy). rewrite N in N'. injection N' as <-. cbn in Fy. subst fin. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru).
    pose proof (gen_some _ _ _ _ _ _ Ru (gives_in _ _ _ _ Ig)). exact (proj1 (proj2 (proj1 (Ag (Some (h_conn h))) _ _ _ _ _ _ _ _ Ig J ltac:(lia)))).
Qed.
(** The interface of the HTTP/1.1 instance: nothing out of step in fact,
    if its number [own] is no exchange's ([Fresh]). *)
Theorem secure_actual ref own t s : PairR t s -> Secure cd sd own ref t -> Agreed cd sd t -> Fresh cd sd own t -> ~ ActualDesync t.
Proof.
  intros R ((H & Dn) & W & _) Ag Fr N. apply N. destruct (proj1 (whole_safe _ _ _ _ _ _ _ own ref _ _ R) H) as (Up & Gb & Ft & _). exact (fair_core _ _ R (read_fair _ _ _ R Dn Up Gb Ft Ag Fr W)).
Qed.
End Actual.
