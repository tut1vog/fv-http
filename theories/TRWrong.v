(** * SD-2.0-VI, VII: a response filed under a request it does not answer
      is out of step, with no condition on what had been read

    [TRCause.wrong_actual] has the premise [TRFound.Placed].  It is not
    needed: that the response in hand answers a request is in what
    [Wrongly_filed] says, and that the one it was given to had been come
    upon follows from its having been filed ([wrong_out]).  What is left is
    that the client, and the intermediary, threw nothing away.
    [TRGate.gate_wrong] is the same with any version on the client's side. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRPairs TRWhole TRCommon TRHop TRNumber TRStand TROnePlace TRAcross TROrigin TRActual TRFound TRCause.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section Wrong.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Local Abbreviation PairR := (Pair rd ru cd sd cu su G).
Hypothesis Sd : Solid rd.
Hypothesis Su : Solid ru.
Hypothesis Pd : Stops rd.
Hypothesis Mv : Moves rd.
Local Abbreviation Actual := (Actual cd sd).

Theorem wrong_out t s : PairR t s -> (forall h, Straight_ (TRAcross.hop_ev cd sd t h)) -> Wrongly_filed cd sd t -> ActualDesync cd sd t.
Proof.
  intros R St (i & a & z & p & x & src & h & o & I & Lp & (Gx & Lx) & H & Ca & N) C.
  assert (Fh : Fair_hops cd sd t) by (intros h0; destruct (hop_run _ _ _ _ _ _ _ Sd Su _ _ h0 R) as (r & c & d & b0 & So & Rh); exact (core_hop _ _ _ So _ _ Rh (actual_hop _ _ _ _ _ _ _ _ _ h0 R C))).
  pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd. destruct (Fh None) as (_ & Ho & En & _). cbn [TRAcross.hop_ev] in Ho, En. pose proof (St None) as St0. cbn [TRAcross.hop_ev] in St0.
  assert (La : exists a0 na, nth_error (bk_back (book_of (down_ev (F := F) t))) a = Some (Some (a0, na))) by (destruct (Ho _ _ _ a I ltac:(lia)) as (a0 & na & L & _); eauto). destruct La as (q0 & nq & La).
  assert (Ig : In x (gens (down_ev (F := F) t))) by exact (give_gen _ _ _ _ _ _ _ _ _ _ _ R Gx). rewrite <- gives_gens in Ig. apply in_map_iff in Ig as ([[x' l] w] & Ex & Mx). cbn in Ex. subst x'.
  destruct (took_file _ _ _ _ I) as (f & s' & J). destruct (En _ _ _ _ _ _ _ _ Mx J ltac:(unfold stop; unfold ends in Lx; lia)) as (Ea & -> & _).
  assert (Eg : ri_group x = i) by (rewrite <- Ea in J; exact (same_number _ _ _ Sd _ _ Rd St0 En _ _ _ _ _ _ _ Mx J)).
  assert (B : Began cd sd t x src) by (pose proof (took_wrote _ _ _ _ _ _ _ _ _ _ _ _ R I); apply (reached_began rd ru cd sd cu su G _ _ _ _ R Gx); lia). rewrite <- Ea in La.
  destruct (Fh (Some (h_conn h))) as (Bo & _ & Eu & _). cbn [TRAcross.hop_ev] in Bo, Eu. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (bu & Ru). destruct (hand_start _ _ _ _ _ _ _ Su _ _ _ _ R (St (Some (h_conn h))) Eu H) as (g & lg & sg & Iu & Egu & _).
  destruct Ca as (j & y & (b & nb & Lb & Al) & Nz & Oz). destruct (back_from _ _ _ _ Lb) as (u1 & u2 & f0 & Eq & Iq). destruct (up_claims _ _ _ Su _ _ _ Ru Bo (W_got _ _ _ _ _ _ Eq Iq) eq_refl) as (j' & y' & Ny & Fy & Ly & _). cbn [c_from c_to] in Fy, Ly. unfold over_ in Ly.
  assert (j' = j) as -> by (symmetry; exact (of_req_one _ _ _ _ _ _ _ _ Ru Ny _ (Al b ltac:(lia)) ltac:(lia))).
  assert (y' = sd_inst y) as -> by (unfold on_conn in Nz; rewrite <- (begun_recorded _ _ _ _ _ _ _ _ _ (h_conn h) R), nth_error_map, Nz in Ny; cbn in Ny; congruence).
  pose proof (nth_error_In _ _ Nz) as Iz. apply filter_In in Iz as [Iz Ez]. apply Nat.eqb_eq in Ez.
  destruct (core_cross _ C _ _ _ _ (J_answers _ _ None _ _ (W_for _ _ _ _ _ _ Mx La)) (J_relays _ _ _ _ (A_rsp cd sd t x src h B H)) ltac:(unfold up_at; rewrite <- Egu; refine (J_answers _ _ (Some (h_conn h)) (false, ri_at g) (true, b) (W_for _ _ _ _ _ _ Iu _)); rewrite Egu; exact Lb)) as [No Ro].
  assert (Pz : up_at (sd_conn y) true (qi_at (sd_inst y)) = spot_on (Some (h_conn h)) (true, b)) by (unfold up_at, spot_on; cbn; now rewrite Ez, Fy).
  destruct (sd_src y) as [k|] eqn:Sz; [|destruct No; rewrite <- Pz; apply J_own, A_made; now constructor].
  cbn [origin_of] in Oz. destruct (nth_error (holds (F := F) t) k) as [[i' v]|] eqn:Nh; [|discriminate Oz]. injection Oz as <-. apply N. rewrite <- Eg. f_equal.
  pose proof (stand_label rd cd sd Sd Pd _ _ _ _ _ Rd (gives_in _ _ _ _ Mx) La) as Qx. destruct (held_before _ _ _ _ _ _ _ _ _ _ _ _ R Nh) as (t1 & t2 & s1 & Et & K & R1 & Sh). pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R1) as Rd1. destruct (shown_stand rd cd sd Sd _ _ _ _ Rd1 Sh) as [(a' & At) Q1]. specialize (Q1 _ At).
  assert (Eb : down_at true a' = spot_on None (true, q0)) by (apply Ro; rewrite <- Pz; apply J_relays, A_made; exact (M_req cd sd t y k i' v t1 t2 a' Iz Sz Et K At)).
  unfold down_at, spot_on in Eb. cbn in Eb. injection Eb as <-.
  assert (Ed : down_ev (F := F) t = down_ev (F := F) t1 ++ down_ev (F := F) (PHold (F := F) i' v :: t2)) by (rewrite Et; apply flat_map_app). rewrite Ed in Rd, Qx. pose proof (stand_stays rd cd sd Sd Pd _ _ _ _ _ _ Rd1 Rd Q1 (fun b1 Rb => run_det rd cd sd _ _ _ Rb Rd1)) as Qi. symmetry. exact (held_one rd cd sd Sd Mv Pd _ _ _ _ _ _ _ _ Rd1 Sh Rd Qi Qx).
Qed.
End Wrong.
