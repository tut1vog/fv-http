(** * HSD-III-B part 2, B20: S₂ under H₁ is safe, at MUST and at SHOULD

    The main proposition of HSD-III-B part 2:

      ∀e, Base_L(e) ∧ S₂(e) ∧ H₁-sem(e) ∧ H₁-wire(e) ⇒ ¬Desync₂.₀(e)

    for L = MUST and L = SHOULD, with the lax client and with the strict
    one.  [HSDH1.AdmitH1] is that domain; [HSDInterp.D] is the frozen
    SD 2.0 desync [TRPledge.Desync1].

    The proof goes through the four facts of [TRHop.hop_is]:
    - [BoundaryB] on every run of HF ([HSDBound.run_boundary]);
    - [Ends_] and [Straight_] from S₂ and H₁ ([HSDStraight.h1_s2_ends]);
    - [HopB] from S₂ with those two ([HSDHop.s2_hop]);
    - [Out_] from the framing H₁ gives with those two
      ([HSDOut.s2_out], [HSDH1Frame.h1_framings]).
    So the common core holds ([s2_h1_core]), and with it there is no
    desync among the frozen deeds, the pledges included
    ([HSDPledge.core_desync1]).

    Neither level is used: [s2_h1_core] needs a run of HF, S₂ and H₁ and
    nothing else.  The client's choice is not used either.  So every S₂
    cell of the full RFC domain is YES ([s2_h1_safe], [s2_h1_cells]).
    The cells with S₀ or S₁ and the lax client stay NO
    ([HSDH1.h1_lax_counter]); with S₀ or S₁ and the strict client they
    are not settled here.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn HFXRun HFXInst QARead QABound TRBook TRCommon TRHop TRNumber TRPledge HSDInterp HSDZero HSDBound HSDPledge HSDH1 HSDEndsH HSDH1Frame HSDStraight HSDHop HSDOut.
Import ListNotations.
Set Default Goal Selector "!".

Theorem s2_h1_core c d t b : XRun c d t b -> ServerIdled t -> H1 t -> Core (Wire t).
Proof.
  intros X Si H. destruct (h1_s2_ends _ _ _ _ X H Si) as (St & En). destruct b as [k s].
  pose proof (h1_framings _ _ _ _ _ X H) as F.
  apply (proj2 (hop_is _ _ _ (solid_std d) _ _ (proj2 (run_std c d _ _) X))).
  split; [exact (run_boundary _ _ _ _ X)|]. split; [exact (s2_hop _ _ _ _ X Si St En)|]. split; [exact En|].
  exact (s2_out c d _ _ X F St En).
Qed.

(** The main proposition. *)
Theorem s2_h1_safe L cx c d t : AdmitH1 L ZNone cx c d t -> ~ D c d t.
Proof.
  intros (A & H). pose proof (h1_base _ _ _ _ _ _ (conj A H)) as Bs.
  assert (X : XRun c d t (replay t)) by (destruct L; [exact (proj1 (proj2 Bs))|exact (proj1 (proj2 (proj1 Bs)))]).
  destruct A as (_ & Z & _). pose proof (proj2 (zero_idled_iff _ _ _ _ X) Z) as Si.
  exact (core_desync1 c d _ _ X (s2_h1_core _ _ _ _ X Si H)).
Qed.

(** Every S₂ cell, and each one has runs. *)
Corollary s2_h1_cells : forall L cx, (forall c d t, AdmitH1 L ZNone cx c d t -> ~ D c d t) /\ exists c d t, AdmitH1 L ZNone cx c d t.
Proof. intros L cx. split; [exact (s2_h1_safe L cx)|exact (proj1 h1_domain L ZNone cx)]. Qed.

(** The level and the client are not used. *)
Corollary s2_h1_run c d t b : XRun c d t b -> ZRule ZNone t -> H1 t -> ~ D c d t.
Proof. intros X Z H. pose proof (proj2 (zero_idled_iff _ _ _ _ X) Z) as Si. exact (core_desync1 c d _ _ X (s2_h1_core _ _ _ _ X Si H)). Qed.
