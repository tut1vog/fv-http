(** * SD-2.0-VI: wrongly answered, and rightly, by cause
      (SD2-F14, SD2-F15, SD2-F17)

    The conditions of [TRActual.Fair] are held against a notion that does
    not use them, nor the common core, nor [TRPairs.SafeW]:

    - [Wrongly_filed]: an octet that the client has read as the response
      to its request [i] is of a response made of one that answers a
      request sent for another, or for none.
    - [fair_not_wrong], [wrong_actual]: under [Fair] there is none; where
      there is one, what happened contradicts itself.
    - [fair_right]: what [TRFace.face_right] says of numbers, by cause and
      without asking that anything was read to its end: the octets that
      the client files under its request [i] are, from the first on, those
      of one response, all of them, or, where the response ends with the
      connection, all that were written; that was given to the request which
      stands among the octets of the client's [i]-th; and it is declared
      the intermediary's own, or made of the answer to a request that was
      sent for that one. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRPairs TRWhole TRCommon TRHop TRNumber TRStand TRAcross TROrigin TRActual TRFound.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section Cause.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Local Abbreviation PairR := (Pair rd ru cd sd cu su G).
Hypothesis Sd : Solid rd.
Hypothesis Su : Solid ru.
Hypothesis Pd : Stops rd.

(** Octet [p] of the way down is of the response [x], made of [src]. *)
Definition Of_response (t : list (pev F)) (p : nat) (x : HFXRun.rinst) (src : HFXProxy.source) : Prop := In (x, src) (gives (F := F) t) /\ ri_at x <= p < ends x.
Definition Wrongly_filed (t : list (pev F)) : Prop := exists i a z p x src h o, In (i, a, z) (took_in (down_ev (F := F) t)) /\ a <= p < z /\ Of_response t p x src /\ hand_of cd sd t src = Some h /\ Caused cd sd t h o /\ o <> ClientRequest i.

Lemma took_wrote t s i a z : PairR t s -> In (i, a, z) (took_in (down_ev (F := F) t)) -> z <= wrote cd sd t.
Proof.
  intros R I. pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd. pose proof (proj2 (both_begin _ _ _ _ _ Rd)) as (x & Be). pose proof (state_outs _ _ _ ToClient _ _ Rd) as So. apply took_file in I as (f & s0 & J). destruct (proj1 (proj2 (filed _ _ _ _ _ Rd)) _ _ _ _ _ J) as (L & _).
  apply (f_equal (@List.length _)) in Be. rewrite length_app in Be. cbn [s_side] in So. unfold wrote. rewrite <- So. unfold kpos in L. lia.
Qed.
Lemma give_gen t s x src : PairR t s -> In (x, src) (gives (F := F) t) -> In x (gens (down_ev (F := F) t)).
Proof. intros R I. pose proof (given_recorded _ _ _ _ _ _ _ _ _ R) as E. change (gens (down_ev (F := F) t)) with (flat_map (f_puts F) (down_ev (F := F) t)). rewrite <- E. apply in_map_iff. exists (x, src). auto. Qed.
Theorem instep_right t s : PairR t s -> InStep cd sd t -> Straight_ (down_ev (F := F) t) -> forall i a z, In (i, a, z) (took_in (down_ev (F := F) t)) -> a < z ->
  exists x src b y, In (x, src) (gives (F := F) t) /\ ri_at x = a /\ (z = Nat.min (ends x) (wrote cd sd t) /\ (Framed x -> z = ends x)) /\ ri_group x = i /\
    (forall p, a <= p < z -> nth_error (outs ToClient (down_ev (F := F) t)) p = nth_error (ri_text x) (p - a)) /\
    nth_error (begun (down_ev (F := F) t)) i = Some y /\ qi_at y = b /\ Stand (down_ev (F := F) t) (p_dn s) i b /\
    (hand_of cd sd t src = None \/ exists h, hand_of cd sd t src = Some h /\ Caused cd sd t h (ClientRequest i)).
Proof.
  intros R (Fh & Bt & _) St i a z I L. pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd. destruct (Fh None) as (Bo & Ho & En & _). cbn [TRAcross.hop_ev] in Bo, Ho, En.
  destruct (Ho _ _ _ a I ltac:(lia)) as (b & nb & Lb & Al). destruct (gen_at _ _ _ Sd _ _ a Rd ltac:(apply nth_error_Some; congruence)) as (x & l & w & Mx & Lx). destruct (took_file _ _ _ _ I) as (f & s' & J). destruct (En _ _ _ _ _ _ _ _ Mx J ltac:(lia)) as (Ea & -> & Fr & Lo). pose proof (end_in _ _ _ Sd _ _ _ _ _ _ _ _ _ _ Rd En Mx J ltac:(lia)) as Hi. pose proof (took_wrote _ _ _ _ _ R I) as Lw0. change (wrote_ (down_ev (F := F) t)) with (wrote cd sd t) in Lo.
  pose proof (gives_in _ _ _ _ Mx) as Ig. assert (Gx : exists src, In (x, src) (gives (F := F) t)).
  { assert (Ig' : In x (flat_map (f_puts F) (down_ev (F := F) t))) by exact Ig. rewrite <- (given_recorded _ _ _ _ _ _ _ _ _ R) in Ig'. apply in_map_iff in Ig' as ([x' src] & <- & K). exists src. exact K. }
  destruct Gx as (src & Gx). assert (Eg : ri_group x = i) by (rewrite <- Ea in J; exact (same_number _ _ _ Sd _ _ Rd St En _ _ _ _ _ _ _ Mx J)).
  destruct (back_from _ _ _ _ Lb) as (u1 & u2 & f0 & Eu & Iu). destruct (up_claims _ _ _ Sd _ _ _ Rd Bo (W_got _ _ _ _ _ _ Eu Iu) eq_refl) as (j & y & Ny & Fy & Ly & _). cbn [c_from c_to] in Fy, Ly. unfold over_ in Ly.
  assert (i = j) as -> by (apply (of_one _ _ _ _ _ b _ _ Rd (Al b ltac:(lia))); exists y; split; [exact Ny|lia]).
  exists x, src, b, y. split; [exact Gx|]. split; [exact Ea|]. split; [split; [unfold ends; unfold stop in Hi, Lo; lia|intros Q; symmetry; exact (Fr Q)]|]. split; [exact Eg|]. split.
  { intros p Lp. pose proof (took_wrote _ _ _ _ _ R I) as Lw. destruct (on_way rd ru cd sd cu su G 0 (fun _ _ => None) _ _ R) as [_ Ow]. destruct (Ow p ltac:(lia)) as (x1 & src1 & (G1 & _ & L1 & O1) & _). rewrite O1.
    assert (Ix : In x1 (gens (down_ev (F := F) t))) by (exact (give_gen _ _ _ _ R G1)). rewrite (gen_same _ _ _ Sd _ _ _ _ p Rd Ix Ig L1 ltac:(lia)). now rewrite Ea. }
  split; [exact Ny|]. split; [now symmetry|]. split; [rewrite <- Eg; apply (stand_label rd cd sd Sd Pd _ _ _ _ nb Rd Ig); rewrite Ea; exact Lb|].
  destruct (hand_of cd sd t src) as [h|] eqn:H; [right|now left]. exists h. split; [reflexivity|]. rewrite <- Eg. apply (Bt x src h); [|exact H|exists b, nb; rewrite Ea; exact Lb]. pose proof (took_wrote _ _ _ _ _ R I). unfold stop in Hi. apply (reached_began rd ru cd sd cu su G _ _ _ _ R Gx); [lia|unfold ends; lia].
Qed.
Theorem instep_not_wrong t s : PairR t s -> InStep cd sd t -> Straight_ (down_ev (F := F) t) -> ~ Wrongly_filed t.
Proof.
  intros R Fr St (i & a & z & p & x & src & h & o & I & Lp & (Gx & Lx) & H & C & N). destruct (instep_right _ _ R Fr St _ _ _ I ltac:(lia)) as (x1 & src1 & b & y & G1 & E1 & E2 & Eg & _). pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd.
  assert (Ix : forall x src, In (x, src) (gives (F := F) t) -> In x (gens (down_ev (F := F) t))) by (intros x0 s0 K; exact (give_gen _ _ _ _ R K)).
  assert (x1 = x) as -> by (apply (gen_same _ _ _ Sd _ _ _ _ p Rd (Ix _ _ G1) (Ix _ _ Gx)); [|exact Lx]; destruct E2 as [E2 _]; unfold ends in E2; unfold stop; lia).
  destruct Fr as (Fh & Bt & _). apply N. rewrite <- Eg. apply (caused_one rd ru cd sd cu su G _ _ _ _ _ R C). destruct (Fh None) as (_ & Ho & _). destruct (Ho _ _ _ a I ltac:(lia)) as (b1 & nb & Lb & _). apply (Bt x src h); [|exact H|exists b1, nb; rewrite E1; exact Lb]. pose proof (took_wrote _ _ _ _ _ R I). apply (reached_began rd ru cd sd cu su G _ _ _ _ R Gx); lia.
Qed.
Theorem fair_right t s : PairR t s -> Fair cd sd t -> Straight_ (down_ev (F := F) t) -> forall i a z, In (i, a, z) (took_in (down_ev (F := F) t)) -> a < z ->
  exists x src b y, In (x, src) (gives (F := F) t) /\ ri_at x = a /\ (z = Nat.min (ends x) (wrote cd sd t) /\ (Framed x -> z = ends x)) /\ ri_group x = i /\
    (forall p, a <= p < z -> nth_error (outs ToClient (down_ev (F := F) t)) p = nth_error (ri_text x) (p - a)) /\
    nth_error (begun (down_ev (F := F) t)) i = Some y /\ qi_at y = b /\ Stand (down_ev (F := F) t) (p_dn s) i b /\
    (hand_of cd sd t src = None \/ exists h, hand_of cd sd t src = Some h /\ Caused cd sd t h (ClientRequest i)).
Proof. intros R Fr. exact (instep_right _ _ R (fair_instep _ _ _ Fr)). Qed.
Theorem fair_not_wrong t s : PairR t s -> Fair cd sd t -> Straight_ (down_ev (F := F) t) -> ~ Wrongly_filed t.
Proof. intros R Fr. exact (instep_not_wrong _ _ R (fair_instep _ _ _ Fr)). Qed.
(** An answer to the wrong request is out of step, in fact. *)
Theorem wrong_actual t s : PairR t s -> (forall h, Straight_ (hop_ev cd sd t h)) -> Placed cd sd t s -> Wrongly_filed t -> ActualDesync cd sd t.
Proof. intros R St Pl W C. exact (fair_not_wrong _ _ R (core_fair _ _ _ _ _ _ _ Sd Su Pd _ _ R (fun c => St (Some c)) Pl C) (St None) W). Qed.
End Cause.
