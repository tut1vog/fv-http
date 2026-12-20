(** * IP50 (file IPInstance5): instances, strict separations and the summary of IP-III-B

    Intent Preservation (IP), phase III-B.  Abstract; depends only on IP
    files and Stdlib.  No axiom is used.  The running examples are those
    of IP-II and IP-III-A: [IPRect.sshape] on [bool * bool] with the
    coordinate observers [OA], [OB], and the XOR family [IPFDep.xfam].

    - IP41: [sat_member_changes] (saturating under a single member, not
      under the joint observer, changes the relative closure condition);
      [sat_unsaturated] (a constraint that is not saturated under the
      joint observer, with the same condition as its saturation).
    - Strict separations of the authorised guarantees:
      [asound_not_complete], [acomplete_not_sound] (so [AExact] is
      strictly stronger than each half).
    - What authorised exactness does not give ([aexact_not_bijective],
      [taexact_duplicates], [taexact_merges]): one input intent may have
      two authorised output intents; an authorised-exact relation may
      relate one input message to two output messages, and two input
      messages to one output message.  Correction (IP-IV-A): these are
      statements about a relation (two possible outputs), not about one
      execution that actually produced two outputs or consumed two
      inputs; the execution-level versions are
      [IPSeqAuth.seq_duplicates], [IPSeqAuth.seq_merges] and
      [IPInstance6.dup_realised].  So [AExact] says nothing about
      one-to-one correspondence, message count or origin: those are
      boundary properties (IP-IV, SD's [Boundary],
      [IPBridge.csi_not_relational]).
    - Protection ([IPAuth]): [fixes_sound_not_exact] (soundness under a
      [P]-fixing authorisation gives only the inclusion on [P]);
      [isub_not_asound] (the converse of IP46 fails: protection holds,
      the change is not authorised); [apres_not_asoundp] (separate
      witnesses do not give a single witness for an ambiguous input).
    - Per-field against joint ([IPAuthJoint]): [xor_auth] (on the XOR
      family the full message lifts soundness and not per-field
      authorisation); [dup_auth] (two policies on the same field);
      [IPAuthJoint.field_corr_loss] is the Diag -> Anti loss.
    - Composition ([IPAuthComp]): [step_not_closed], the non-transitive
      policy "+1" is not closed under composition, its square is.
    - Degenerate data: [degenerate_auth] (empty interpretation, empty and
      total authorisation, [P = []], [W = []]).
    - [ip5_nonvacuous]: each new notion holds on a meaningful instance
      and fails on another. *)
From Stdlib Require Import List Setoid Bool Arith.
From FvHttp Require Import IPIntent IPPreserve IPCompose IPRefine IPJoint IPRect IPLift IPFamily IPFLift IPFDep.
From FvHttp Require Import IPAsym IPRelRect IPInstance4 IPSat IPAuth IPAuthJoint IPAuthComp.
Import ListNotations.

(** ** IP41 *)
Theorem sat_member_changes :
  FRelRectV Vdiag [OA; OB] sshape Diag /\ ~ FRelRectV (SatV OA Vdiag) [OA; OB] sshape Diag /\
  (FRelRectV Vdiag [OA; OB] sshape Diag <-> FRelRectV (SatV (obs_meets [OA; OB]) Vdiag) [OA; OB] sshape Diag).
Proof.
  destruct v_case as (V & _ & N & _). split; [exact V|]. split; [|apply relrect_sat_iff].
  intros R. apply N. intros c D. apply R; [|exact D]. exists (fst c, fst c). split; reflexivity.
Qed.

Theorem sat_unsaturated :
  SatV (obs_meets [OA]) Vdiag (true, false) /\ ~ Vdiag (true, false) /\
  forall {M} (S : Sem M (bool * bool)) x, FRelRectV Vdiag [OA] S x <-> FRelRectV (SatV (obs_meets [OA]) Vdiag) [OA] S x.
Proof.
  split; [exists (true, true); split; [reflexivity|split; [reflexivity|exact Logic.I]]|].
  split; [discriminate|]. intros M S x. apply relrect_sat_iff.
Qed.

(** ** Authorised guarantees: separations *)
Theorem asound_not_complete :
  ASound eq sshape sshape Full Pt /\ ~ AComplete eq sshape sshape Full Pt.
Proof.
  split; [intros j Sj; exists j; split; [exact Logic.I|reflexivity]|].
  intros C. destruct (C (true, true) Logic.I) as (j & Sj & E). subst j. discriminate Sj.
Qed.

Theorem acomplete_not_sound :
  AComplete eq sshape sshape Pt Full /\ ~ ASound eq sshape sshape Pt Full.
Proof.
  split; [intros i Si; exists i; split; [exact Logic.I|reflexivity]|].
  intros C. destruct (C (true, true) Logic.I) as (i & Si & E). subst i. discriminate Si.
Qed.

(** ** What authorised exactness does not give *)
Definition from_false : Auth bool := fun i _ => i = false.

Theorem aexact_not_bijective :
  AExact from_false (sone false) (fun (_ : unit) (_ : bool) => True) tt tt /\
  (forall i i', sone false tt i -> sone false tt i' -> i = i') /\ true <> false.
Proof.
  split; [split|split; [intros i i' -> ->; reflexivity|discriminate]].
  - intros j _. exists false. split; reflexivity.
  - intros i Si. exists true. split; [exact Logic.I|exact Si].
Qed.

(** One input message related to two output messages (a relation, not one execution: see IPSeqAuth.seq_duplicates). *)
Theorem taexact_duplicates :
  TAExact from_false (sone false) sid (fun (_ : unit) (_ : bool) => True) /\ true <> false.
Proof.
  split; [|discriminate]. intros x y _. unfold sid, sone, fsem. split.
  - intros j _. exists false. split; reflexivity.
  - intros i Si. exists y. split; [reflexivity|exact Si].
Qed.

(** Two input messages related to one output message (a relation, not one execution: see IPSeqAuth.seq_merges). *)
Definition to_true : Auth bool := fun _ j => j = true.

Theorem taexact_merges :
  TAExact to_true sid (sone true) (fun (_ : bool) (_ : unit) => True) /\ true <> false.
Proof.
  split; [|discriminate]. intros x y _. unfold sid, sone, fsem. split.
  - intros j Sj. exists x. split; [reflexivity|exact Sj].
  - intros i _. exists true. split; reflexivity.
Qed.

(** ** Protection *)
Theorem fixes_sound_not_exact :
  AFixes (obs_meets [obs_eq (bool * bool)]) eq /\ ASound eq sshape sshape Full Pt /\
  ISub sshape sshape (obs_meets [obs_eq (bool * bool)]) Pt Full /\
  ~ IEq sshape sshape (obs_meets [obs_eq (bool * bool)]) Full Pt.
Proof.
  assert (F : AFixes (obs_meets [obs_eq (bool * bool)]) eq) by (intros i j E; apply meets_single, E).
  split; [exact F|]. split; [exact (proj1 asound_not_complete)|]. split.
  - exact (isub_of_asound _ _ _ _ _ _ F (proj1 asound_not_complete)).
  - intros E. apply (proj2 asound_not_complete).
    apply (acomplete_mono (oeq (obs_meets [obs_eq (bool * bool)]))); [intros i j H; apply (meets_single (obs_eq _)), H|].
    apply acomplete_oeq. exact (proj1 (proj1 (ieq_isub _ _ _ _ _) E)).
Qed.

Theorem isub_not_asound :
  IEq sshape sshape (obs_meets [OA]) Pt Pt /\ ~ ASound (fun _ _ => False) sshape sshape Pt Pt.
Proof. split; [apply ieq_refl|]. intros H. destruct (H (false, false) eq_refl) as (_ & _ & []). Qed.

(** The input means (0,0) or (1,1); the output (0,0) is authorised from (1,1) and agrees on [OB] with (0,0). *)
Definition from_first : Auth (bool * bool) := fun i _ => fst i = true.

Theorem apres_not_asoundp :
  ISub sshape sshape (obs_meets [OB]) Pt Diag /\ ASound from_first sshape sshape Diag Pt /\
  ~ ASoundP [OB] from_first sshape sshape Diag Pt.
Proof.
  split; [intros i (k & Sk & E); exists k; split; [cbn in Sk |- *; subst k; reflexivity|exact E]|]. split.
  - intros j _. exists (true, true). split; reflexivity.
  - intros H. destruct (H (false, false) eq_refl) as ([a b] & D & A & E & _). unfold from_first in A. cbn in D, A, E. congruence.
Qed.

(** ** Per-field against joint *)
Theorem xor_auth : FSoundLifts xfam sshape Full /\ ~ FAuthLifts xfam sshape Full.
Proof.
  destruct xor_full as (_ & L & N & _). split; [exact L|]. intros A. exact (N (fauth_frect _ _ _ A)).
Qed.

Definition fst_false : Auth (bool * bool) := fun i _ => fst i = false.
Definition fst_true : Auth (bool * bool) := fun i _ => fst i = true.

Theorem dup_auth :
  FSoundLifts [OA; OA] sshape Full /\ FieldResp [OA; OA] [fst_false; fst_true] /\
  PerField [fst_false; fst_true] sshape sshape Full Pt /\ ~ ASound (AProd [fst_false; fst_true]) sshape sshape Full Pt /\
  ~ FAuthLifts [OA; OA] sshape Full.
Proof.
  destruct dup_asym as (D & N & _).
  assert (R : FieldResp [OA; OA] [fst_false; fst_true]).
  { repeat constructor; intros i i' j j' E _ H; cbn in *; congruence. }
  split; [apply fsound_relrect_iff, (proj1 (D _ sshape Full))|]. split; [exact R|]. split.
  - repeat constructor; intros j _; [exists (false, false)|exists (true, true)]; split; reflexivity || exact Logic.I.
  - split; [|intros A; exact (N (fauth_frect _ _ _ A))].
    intros H. destruct (H (false, false) eq_refl) as (i & _ & P).
    inversion P as [|? ? E1 P1]; subst. inversion P1 as [|? ? E2 _]; subst. unfold fst_false, fst_true in *. congruence.
Qed.

Theorem full_auth : FAuthLifts [OA; OB] sshape Full.
Proof. apply frect_fauth; [discriminate|apply frect_pair, full_rect]. Qed.

(** ** Composition *)
Definition step : Auth nat := fun i j => j = S i.

Theorem step_not_closed :
  ASound step (sone 0) (sone 1) tt tt /\ ASound step (sone 1) (sone 2) tt tt /\
  ~ ASound step (sone 0) (sone 2) tt tt /\ ASound (rcomp step step) (sone 0) (sone 2) tt tt /\ ~ ATrans step.
Proof.
  split; [apply asound_one; reflexivity|]. split; [apply asound_one; reflexivity|]. split.
  - rewrite asound_one. discriminate.
  - split; [apply asound_one; exists 1; split; reflexivity|]. intros T. specialize (T 0 1 2 eq_refl eq_refl). discriminate T.
Qed.

(** ** Degenerate data *)
Theorem degenerate_auth {M1 M2 I} (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) x y (P W : list (Observer I)) :
  (~ Interpretable S2 y -> ASound A S1 S2 x y) /\
  (~ Interpretable S1 x -> AComplete A S1 S2 x y) /\
  (ASound (fun _ _ => False) S1 S2 x y <-> ~ Interpretable S2 y) /\
  (AExact (fun _ _ => True) S1 S2 x y <-> IEq S1 S2 (obs_total I) x y) /\
  (APres [] A S1 S2 x y <-> (Interpretable S1 x <-> Interpretable S2 y) /\ ASound A S1 S2 x y) /\
  (forall i j, oeq (obs_meets (P ++ [])) i j <-> oeq (obs_meets P) i j) /\
  (forall i j, oeq (obs_meets ([] ++ W)) i j <-> oeq (obs_meets W) i j).
Proof.
  split; [apply asound_uninterp|]. split; [apply acomplete_uninterp|]. split; [apply asound_empty|].
  split; [apply aexact_total|]. split; [apply apres_nil|]. split; [intros i j; rewrite app_nil_r; reflexivity|].
  intros i j. reflexivity.
Qed.

(** ** Non-vacuity *)
Theorem ip5_nonvacuous :
  (ASound eq sshape sshape Full Pt /\ ~ ASound eq sshape sshape Pt Full) /\
  (AComplete eq sshape sshape Pt Full /\ ~ AComplete eq sshape sshape Full Pt) /\
  (AExact eq sshape sshape Diag Diag /\ ~ AExact eq sshape sshape Full Pt) /\
  (APres [OA] (oeq OA) sshape sshape Diag Diag /\ ~ APres [OA] (oeq OA) sshape sshape Full Pt) /\
  (ASoundP [OB] eq sshape sshape Diag Pt /\ ~ ASoundP [OB] from_first sshape sshape Diag Pt) /\
  (AFixes OA (oeq OA) /\ ~ AFixes OA (fun _ _ => True)) /\
  (AResp OA (oeq OA) /\ ~ AResp OA eq) /\
  (ATrans (@eq nat) /\ ~ ATrans step) /\
  (FAuthLifts [OA; OB] sshape Full /\ ~ FAuthLifts [OA; OB] sshape Diag) /\
  (Interpretable sshape Full /\ Interpretable sshape Pt /\ Interpretable sshape Diag).
Proof.
  split; [split; [exact (proj1 asound_not_complete)|exact (proj2 acomplete_not_sound)]|].
  split; [split; [exact (proj1 acomplete_not_sound)|exact (proj2 asound_not_complete)]|].
  split; [split; [split; intros k Sk; exists k; auto|intros [_ C]; exact (proj2 asound_not_complete C)]|].
  split.
  { split; [split; [apply ieq_refl|intros k Sk; exists k; split; [exact Sk|apply o_refl]]|].
    - intros [E _]. destruct (proj1 (E (true, true)) (seen_intro sshape _ Full _ Logic.I)) as (k & Sk & E1 & _).
      cbn in Sk, E1. subst k. discriminate E1. }
  split; [split; [intros j Sj; exists j; split; [cbn in Sj |- *; subst j; reflexivity|split; [reflexivity|split; reflexivity]]|exact (proj2 (proj2 apres_not_asoundp))]|].
  split; [split; [apply oeq_fixes|intros F; specialize (F (false, false) (true, false) Logic.I); discriminate F]|].
  split; [split; [apply oeq_resp|intros R; specialize (R (false, false) (false, true) (false, false) (false, false) eq_refl eq_refl eq_refl); discriminate R]|].
  split; [split; [intros i j k -> ->; reflexivity|exact (proj2 (proj2 (proj2 (proj2 step_not_closed))))]|].
  split; [split; [exact full_auth|exact (proj2 (proj2 (proj2 field_corr_loss)))]|].
  split; [exists (false, false); exact Logic.I|]. split; [exists (false, false); reflexivity|exists (false, false); reflexivity].
Qed.
