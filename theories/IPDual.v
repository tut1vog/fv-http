(** * IP37-IP38 (file IPDual): completeness lifting, source side and target side; exact vs sound and complete

    Intent Preservation (IP), phase III-A.  Abstract; depends only on IP
    files and Stdlib.  No axiom is used.

    IP37, the dual of IP36.  [IPAsym] noted that the four asymmetric
    lifting properties are two properties of the fixed message: "below
    member-wise => below jointly" (source-side soundness
    [FSoundLifts], target-side completeness [FCompleteInto]) and "above
    member-wise => above jointly" (source-side completeness
    [FCompleteLifts], target-side soundness [FSoundFrom]).
    - Target side: [fcomplete_into_iff]: an output [y] receives
      completeness from every input iff [y] is relatively rectangular
      ([IPRelRect.FRelRect]), with no hypothesis; [fcomplete_into_frect]:
      for a non-empty jointly independent family, iff [y] is [FRect].
      This is the family form of [IPRect.rect_out_complete]
      ([rect_out_complete_via_family]).
    - Source side: [FCompleteLifts x] is not about correlation inside
      [x] but about the observers at the intents of [x].  [FPinned]: at
      each intent [k] of [x] some member [O] pins the joint class
      ([O]-equivalent to [k] implies jointly equivalent to [k]);
      [FNoEscape]: at no intent [k] of [x] does every member have an
      "escape" (an intent [O]-equivalent to [k] and jointly apart from
      it).  [pinned_complete] (no hypothesis), [pinned_noescape],
      [fcomplete_lifts_iff]: with decidable member equivalences,
      [FCompleteLifts <-> FNoEscape]; the necessity witness is the
      output whose intents are all those jointly apart from [k].
      [fcomplete_degenerate]: if the family is jointly independent with
      decidable equivalences and two distinct positions are non-trivial,
      no interpretable message lifts completeness
      ([fcomplete_degenerate_iff]: it holds exactly for the
      uninterpretable ones).  It holds for every message when one
      member is finer than all the others ([fcomplete_finest]: a single
      member, a duplicated member), for uninterpretable messages
      ([fcomplete_uninterp]); [fcomplete_nil]: the empty family lifts
      completeness exactly on uninterpretable messages.  Target-side
      soundness is the same property ([fsound_from_iff]).
    So completeness is lifted on the target side, by the same
    structural condition as soundness on the source side: in both cases
    the condition is on the message that stands on the larger side of
    the inclusion.

    IP38, exact vs sound and complete; quantifier order.  [FLifts x] is
    "for all y, (component-wise y below x and x below y) => (jointly
    both)"; [FSoundLifts x /\ FCompleteLifts x] is "(for all y,
    component-wise below => jointly below) and (for all y, component-wise
    above => jointly above)".  The second implies the first
    ([IPAsym.fsound_complete_flifts]) and is strictly stronger
    (IPInstance4: [Line] on three independent bits lifts exactly and not
    completeness).  Splitting [FLifts] at fixed hypotheses
    ([flifts_split]) gives a sound half [FSoundEq] and a complete half
    [FCompleteEq], each quantified over targets with equal component
    observations.  The two halves are not symmetric:
    - [fsound_eq_iff]: [FSoundEq <-> FSoundLifts] -- restricting the
      targets to those with equal components loses nothing for
      soundness (any sound output joined with [x] has [x]'s
      components); so [FLifts <-> FSoundLifts /\ FCompleteEq]
      ([flifts_sound_completeeq]) and [IPRelRect.flifts_sound];
    - [FCompleteEq] is strictly weaker than [FCompleteLifts]
      ([fcomplete_completeeq]; IPInstance4).
    [exact_sound_chain] collects the picture for a non-empty, jointly
    independent family with decidable equivalences: [FLifts <-> FThin],
    [FThin -> FRect], [FSoundLifts <-> FRect <-> FRelRect]. *)
From Stdlib Require Import List Setoid Arith.
From FvHttp Require Import IPIntent IPPreserve IPRefine IPJoint IPRect IPLift IPFamily IPFLift IPAsym IPRelRect.
Import ListNotations.

Section Dual.
  Context {I : Type}.

  (** ** IP37: target side *)
  Theorem fcomplete_into_iff Os {M} (S : Sem M I) y : FCompleteInto Os S y <-> FRelRect Os S y.
  Proof. rewrite fcomplete_into_sound. apply fsound_relrect_iff. Qed.

  Theorem fcomplete_into_frect Os {M} (S : Sem M I) y :
    Os <> [] -> FIndep Os -> (FCompleteInto Os S y <-> FRect S Os y).
  Proof. intros NE FI. rewrite fcomplete_into_sound. apply fsound_lifts_iff; assumption. Qed.

  Theorem rect_out_complete_via_family (O1 O2 : Observer I) {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    JRect O1 O2 S2 y -> CompEq O1 O2 S1 S2 x y -> ISub S1 S2 (obs_meet O1 O2) x y.
  Proof.
    intros R [A B]. apply (isub_finer (obs_meets [O1; O2]) _ (fun i j E => proj1 (meets_pair O1 O2 i j) E)).
    apply (proj2 (fcomplete_into_sound [O1; O2] S2 y) (frect_sound [O1; O2] S2 y ltac:(discriminate) (proj2 (frect_pair S2 O1 O2 y) R))).
    intros O [<-|[<-|[]]]; [exact (proj1 (proj1 (ieq_isub _ _ _ _ _) A))|exact (proj1 (proj1 (ieq_isub _ _ _ _ _) B))].
  Qed.

  (** ** IP37: source side *)
  Definition FPinned (Os : list (Observer I)) {M} (S : Sem M I) (x : M) : Prop :=
    forall k, S x k -> exists O, In O Os /\ forall j, oeq O j k -> oeq (obs_meets Os) j k.

  Definition FNoEscape (Os : list (Observer I)) {M} (S : Sem M I) (x : M) : Prop :=
    forall k, S x k -> ~ (forall O, In O Os -> exists j, oeq O j k /\ ~ oeq (obs_meets Os) j k).

  Theorem pinned_complete Os {M} (S : Sem M I) x : FPinned Os S x -> FCompleteLifts Os S x.
  Proof.
    intros P M2 S2 y H. apply isub_lift. intros k Sk.
    destruct (P k Sk) as (O & K & Pk).
    destruct (proj1 (isub_lift _ _ _ _ _) (H O K) k Sk) as (j & Sj & E).
    exists j. split; [exact Sj|apply o_sym, Pk, o_sym, E].
  Qed.

  Theorem pinned_noescape Os {M} (S : Sem M I) x : FPinned Os S x -> FNoEscape Os S x.
  Proof. intros P k Sk Esc. destruct (P k Sk) as (O & K & Pk). destruct (Esc O K) as (j & Ej & Nj). exact (Nj (Pk j Ej)). Qed.

  Lemma scan_escape Os {M2} (S2 : Sem M2 I) y k (D : forall i j, oeq (obs_meets Os) i j \/ ~ oeq (obs_meets Os) i j) :
    forall l, (forall O, In O l -> exists j, S2 y j /\ oeq O k j) ->
    (exists j, S2 y j /\ oeq (obs_meets Os) k j) \/ (forall O, In O l -> exists j, oeq O j k /\ ~ oeq (obs_meets Os) j k).
  Proof.
    induction l as [|O l IH]; intros H; [right; intros O []|].
    destruct (H O (or_introl eq_refl)) as (j & Sj & E).
    destruct (D k j) as [F|F]; [left; exists j; split; assumption|].
    destruct (IH (fun O' K => H O' (or_intror K))) as [L|R]; [left; exact L|right].
    intros O' [<-|K]; [exists j; split; [apply o_sym, E|intros G; apply F, o_sym, G]|exact (R O' K)].
  Qed.

  Theorem noescape_complete Os {M} (S : Sem M I) x : ODec Os -> FNoEscape Os S x -> FCompleteLifts Os S x.
  Proof.
    intros D NE M2 S2 y H. apply isub_lift. intros k Sk.
    destruct (scan_escape Os S2 y k (meets_dec Os D) Os (fun O K => proj1 (isub_lift _ _ _ _ _) (H O K) k Sk)) as [L|R];
      [exact L|].
    exfalso. exact (NE k Sk R).
  Qed.

  Theorem complete_noescape Os {M} (S : Sem M I) x : ODec Os -> FCompleteLifts Os S x -> FNoEscape Os S x.
  Proof.
    intros D L k Sk Esc.
    pose proof (meets_dec Os D) as DM.
    assert (C : forall O, In O Os -> ISub S (fun (_ : unit) j => ~ oeq (obs_meets Os) j k) O x tt).
    { intros O K. apply isub_lift. intros k' Sk'. destruct (DM k' k) as [E|N].
      - destruct (Esc O K) as (j & Ej & Nj). exists j. split; [exact Nj|].
        exact (o_trans O _ _ _ (proj1 (meets_oeq Os k' k) E O K) (o_sym O _ _ Ej)).
      - exists k'. split; [exact N|apply o_refl]. }
    destruct (proj1 (isub_lift _ _ _ _ _) (L unit _ tt C) k Sk) as (j & Nj & E).
    apply Nj, o_sym, E.
  Qed.

  Theorem fcomplete_lifts_iff Os {M} (S : Sem M I) x : ODec Os -> (FCompleteLifts Os S x <-> FNoEscape Os S x).
  Proof. intros D. split; [apply complete_noescape, D|apply noescape_complete, D]. Qed.

  Theorem fsound_from_iff Os {M} (S : Sem M I) y : ODec Os -> (FSoundFrom Os S y <-> FNoEscape Os S y).
  Proof. intros D. rewrite fsound_from_complete. apply fcomplete_lifts_iff, D. Qed.

  Theorem fcomplete_uninterp Os {M} (S : Sem M I) x : ~ Interpretable S x -> FCompleteLifts Os S x.
  Proof. intros N M2 S2 y _. apply uninterp_isub, N. Qed.

  Theorem fcomplete_nil {M} (S : Sem M I) x : FCompleteLifts [] S x <-> ~ Interpretable S x.
  Proof.
    split; [|apply fcomplete_uninterp]. intros L (k & Sk).
    destruct (L unit (fun _ _ => False) tt (fun O K => match K with end) k (seen_intro _ _ _ _ Sk)) as (j & [] & _).
  Qed.

  Theorem fcomplete_finest O Os {M} (S : Sem M I) x :
    In O Os -> (forall O', In O' Os -> Finer O O') -> FCompleteLifts Os S x.
  Proof.
    intros K F. apply pinned_complete. intros k _. exists O. split; [exact K|].
    intros j E. apply meets_oeq. intros O' K'. exact (F O' K' j k E).
  Qed.

  Theorem fcomplete_single (O : Observer I) {M} (S : Sem M I) x : FCompleteLifts [O] S x.
  Proof. apply (fcomplete_finest O); [left; reflexivity|intros O' [<-|[]]; apply finer_refl]. Qed.

  Lemma escape_at Os q Oq (k e : I) : FIndep Os -> nth_error Os q = Some Oq -> ~ oeq Oq e k ->
    forall m O, m <> q -> nth_error Os m = Some O -> exists j, oeq O j k /\ ~ oeq (obs_meets Os) j k.
  Proof.
    intros FI Hq N m O Nm Hm.
    destruct (FI (fun n => if Nat.eqb n q then e else k)) as (c & C).
    exists c. split.
    - pose proof (C m O Hm) as E. cbn beta in E. rewrite (proj2 (Nat.eqb_neq m q) Nm) in E. exact E.
    - intros E. apply N. pose proof (C q Oq Hq) as E'. cbn beta in E'. rewrite Nat.eqb_refl in E'.
      exact (o_trans Oq _ _ _ (o_sym Oq _ _ E') (proj1 (meets_oeq Os c k) E Oq (nth_error_In _ _ Hq))).
  Qed.

  Lemma apart_from (O : Observer I) (D : forall i j, oeq O i j \/ ~ oeq O i j) a b k :
    ~ oeq O a b -> exists e, ~ oeq O e k.
  Proof.
    intros N. destruct (D a k) as [E|E]; [exists b; intros F; apply N, (o_trans O _ _ _ E), o_sym, F|exists a; exact E].
  Qed.

  Theorem fcomplete_degenerate Os p q Op Oq {M} (S : Sem M I) x :
    FIndep Os -> ODec Os -> p <> q -> nth_error Os p = Some Op -> nth_error Os q = Some Oq ->
    (exists a b, ~ oeq Op a b) -> (exists a b, ~ oeq Oq a b) ->
    Interpretable S x -> ~ FCompleteLifts Os S x.
  Proof.
    intros FI D Npq Hp Hq (a & b & Na) (a' & b' & Na') (k & Sk) L.
    apply (complete_noescape Os S x D L k Sk). intros O K.
    apply In_nth_error in K as (m & Hm).
    destruct (Nat.eq_dec m q) as [->|Nm].
    - destruct (apart_from Op (D Op (nth_error_In _ _ Hp)) a b k Na) as (e & Ne).
      exact (escape_at Os p Op k e FI Hp Ne q O (not_eq_sym Npq) Hm).
    - destruct (apart_from Oq (D Oq (nth_error_In _ _ Hq)) a' b' k Na') as (e & Ne).
      exact (escape_at Os q Oq k e FI Hq Ne m O Nm Hm).
  Qed.

  Theorem fcomplete_degenerate_iff Os p q Op Oq {M} (S : Sem M I) x :
    FIndep Os -> ODec Os -> p <> q -> nth_error Os p = Some Op -> nth_error Os q = Some Oq ->
    (exists a b, ~ oeq Op a b) -> (exists a b, ~ oeq Oq a b) ->
    (FCompleteLifts Os S x <-> ~ Interpretable S x).
  Proof.
    intros FI D Npq Hp Hq Ap Aq. split; [|apply fcomplete_uninterp].
    intros L Ix. exact (fcomplete_degenerate Os p q Op Oq S x FI D Npq Hp Hq Ap Aq Ix L).
  Qed.

  (** ** IP38 *)
  Definition FSoundEq (Os : list (Observer I)) {M} (S : Sem M I) (x : M) : Prop :=
    forall (M2 : Type) (S2 : Sem M2 I) (y : M2),
      (forall O, In O Os -> IEq S S2 O x y) -> ISub S2 S (obs_meets Os) y x.

  Definition FCompleteEq (Os : list (Observer I)) {M} (S : Sem M I) (x : M) : Prop :=
    forall (M2 : Type) (S2 : Sem M2 I) (y : M2),
      (forall O, In O Os -> IEq S S2 O x y) -> ISub S S2 (obs_meets Os) x y.

  Theorem flifts_split Os {M} (S : Sem M I) x : FLifts Os S x <-> FSoundEq Os S x /\ FCompleteEq Os S x.
  Proof.
    split.
    - intros L. split; intros M2 S2 y E; destruct (proj1 (ieq_isub _ _ _ _ _) (L M2 S2 y E)) as [A B]; assumption.
    - intros [A B] M2 S2 y E. apply isub_antisym; [apply B, E|apply A, E].
  Qed.

  Theorem fsound_eq_iff Os {M} (S : Sem M I) x : FSoundEq Os S x <-> FSoundLifts Os S x.
  Proof.
    split.
    - intros L M2 S2 y H i (k & Sk & Ek).
      assert (E : forall O, In O Os -> IEq S (fun y' j => S2 y' j \/ S x j) O x y).
      { intros O K. apply isub_antisym.
        - intros j (k' & Sk' & E). exists k'. split; [right; exact Sk'|exact E].
        - intros j (k' & [Sk'|Sk'] & E).
          + exact (H O K j (ex_intro _ k' (conj Sk' E))).
          + exists k'. split; assumption. }
      exact (L M2 _ y E i (ex_intro _ k (conj (or_introl Sk) Ek))).
    - intros L M2 S2 y E. apply L. intros O K. exact (proj2 (proj1 (ieq_isub _ _ _ _ _) (E O K))).
  Qed.

  Theorem flifts_sound_completeeq Os {M} (S : Sem M I) x : FLifts Os S x <-> FSoundLifts Os S x /\ FCompleteEq Os S x.
  Proof. rewrite flifts_split, fsound_eq_iff. reflexivity. Qed.

  Theorem fcomplete_completeeq Os {M} (S : Sem M I) x : FCompleteLifts Os S x -> FCompleteEq Os S x.
  Proof. intros L M2 S2 y E. apply L. intros O K. exact (proj1 (proj1 (ieq_isub _ _ _ _ _) (E O K))). Qed.

  Theorem exact_sound_chain Os {M} (S : Sem M I) x : Os <> [] -> FIndep Os -> ODec Os ->
    (FLifts Os S x <-> FThin Os S x) /\ (FThin Os S x -> FRect S Os x) /\
    (FSoundLifts Os S x <-> FRect S Os x) /\ (FRect S Os x <-> FRelRect Os S x) /\
    (FLifts Os S x -> FSoundLifts Os S x).
  Proof.
    intros NE FI D. split; [apply flifts_iff; assumption|]. split; [apply fthin_frect|].
    split; [apply fsound_lifts_iff; assumption|]. split; [symmetry; apply relrect_frect_iff; assumption|apply flifts_sound].
  Qed.
End Dual.
