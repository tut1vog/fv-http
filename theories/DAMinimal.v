(** * DA19 (file DAMinimal): which parts of the carrier safety needs

    The SD carrier gives every send an id, a start point (anchor) and a
    footprint, and every receive a start point, a footprint and a
    position.  For [NoBV] (DALogic):
    - the start points are needed: [feet_only_insufficient], two hops
      with the same footprints and different safety;
    - the footprints are needed: [anchors_only_insufficient] (a straddle);
    - receive identity is needed, as multiplicity:
      [recv_set_insufficient], the same set of receives once and twice;
    - send ids are not needed: [ids_irrelevant], any relabelling;
    - send identity is not needed at all: [send_set_irrelevant], only the
      set of sends counts (order and duplicates do not);
    - receive order is not needed: [recv_perm_irrelevant] (through
      [excl_nodup]: exclusivity is "no start point received twice").
    So on the general carrier no field among start point, footprint and
    receive multiplicity can be deleted, and sends may be taken as a set
    of (start point, footprint) pairs, receives as a multiset.  This is
    field-deletion necessity on the general carrier only: on HTTP/1.1
    hops start points are recoverable from footprints and other
    selections suffice (DA28-DA29, DAH1Min).  The phase-1 resource view
    splits along the same line: [excl_anchor_only] (exclusivity reads only
    receive start points), [unitlinear_foot_only] (unit linearity reads
    only receive footprints). *)
From Stdlib Require Import List Arith Lia Permutation.
From FvHttp Require Import SDGeneric SDTrans DADefs DALogic.
From Stdlib Require Import List.
Import ListNotations.

Definition FeetEq {U} (H H' : hop U) : Prop :=
  Forall2 (fun s s' => forall u, w_foot _ s u <-> w_foot _ s' u) (hw H) (hw H') /\
  Forall2 (fun r r' => forall u, r_foot _ r u <-> r_foot _ r' u) (hr H) (hr H').
Definition AnchorsEq {U} (H H' : hop U) : Prop :=
  Forall2 (fun s s' => w_anchor _ s = w_anchor _ s') (hw H) (hw H') /\
  Forall2 (fun r r' => r_anchor _ r = r_anchor _ r') (hr H) (hr H').

Definition W2 : list (wmsg nat) := [WM 0 0 (iv 0 2); WM 1 2 (iv 2 4)].

Theorem feet_only_insufficient : exists H H' : hop nat, FeetEq H H' /\ NoBV H /\ ~ NoBV H'.
Proof.
  exists (SDTrans.Hop W2 [RM 0 (iv 0 2)]), (SDTrans.Hop W2 [RM 1 (iv 0 2)]). split; [|split].
  - split; cbn; repeat apply Forall2_cons; try apply Forall2_nil; intros u; reflexivity.
  - split.
    + intros m [<-|[]]. exists (WM 0 0 (iv 0 2)). split; [left; reflexivity|]. split; [reflexivity|]. auto.
    + intros j k a b Ej Ek _. destruct j as [|[|j]], k as [|[|k]]; cbn in Ej, Ek; try discriminate; try reflexivity;
        destruct j; discriminate.
  - intros (SI & _). destruct (SI _ (or_introl eq_refl)) as (w & [<-|[<-|[]]] & A & _); discriminate A.
Qed.

Theorem anchors_only_insufficient : exists H H' : hop nat, AnchorsEq H H' /\ NoBV H /\ ~ NoBV H'.
Proof.
  exists (SDTrans.Hop W2 [RM 0 (iv 0 2)]), (SDTrans.Hop W2 [RM 0 (iv 0 3)]). split; [|split].
  - split; cbn; repeat apply Forall2_cons; try apply Forall2_nil; reflexivity.
  - split.
    + intros m [<-|[]]. exists (WM 0 0 (iv 0 2)). split; [left; reflexivity|]. split; [reflexivity|]. auto.
    + intros j k a b Ej Ek _. destruct j as [|[|j]], k as [|[|k]]; cbn in Ej, Ek; try discriminate; try reflexivity;
        destruct j; discriminate.
  - intros (SI & _). destruct (SI _ (or_introl eq_refl)) as (w & [<-|[<-|[]]] & A & F); cbn in A, F; [|discriminate A].
    assert (X : iv 0 2 2) by (apply F; unfold iv; lia). unfold iv in X. lia.
Qed.

Theorem recv_set_insufficient : exists W (R R' : list (rmsg nat)),
  (forall r, In r R <-> In r R') /\ NoBV (SDTrans.Hop W R) /\ ~ NoBV (SDTrans.Hop W R').
Proof.
  exists W2, [RM 0 (iv 0 2)], [RM 0 (iv 0 2); RM 0 (iv 0 2)]. split; [|split].
  - intros r. cbn. tauto.
  - split.
    + intros m [<-|[]]. exists (WM 0 0 (iv 0 2)). split; [left; reflexivity|]. split; [reflexivity|]. auto.
    + intros j k a b Ej Ek _. destruct j as [|[|j]], k as [|[|k]]; cbn in Ej, Ek; try discriminate; try reflexivity;
        destruct j; discriminate.
  - intros (_ & X). specialize (X 0 1 _ _ eq_refl eq_refl eq_refl). discriminate X.
Qed.

Definition relabel {U} (f : nat -> nat) (s : wmsg U) : wmsg U := WM (f (w_id _ s)) (w_anchor _ s) (w_foot _ s).

Theorem ids_irrelevant {U} (f : nat -> nat) (W : list (wmsg U)) R :
  NoBV (SDTrans.Hop W R) <-> NoBV (SDTrans.Hop (map (relabel f) W) R).
Proof.
  unfold NoBV, HopSI. cbn. split; intros (SI & X); split; try exact X; intros m I; destruct (SI m I) as (w & Iw & O).
  - exists (relabel f w). split; [apply in_map, Iw|exact O].
  - apply in_map_iff in Iw as (s & <- & Is). exists s. split; [exact Is|exact O].
Qed.

Theorem send_set_irrelevant {U} (W W' : list (wmsg U)) R : (forall s, In s W <-> In s W') ->
  NoBV (SDTrans.Hop W R) -> NoBV (SDTrans.Hop W' R).
Proof.
  intros E (SI & X). split; [|exact X]. intros m I. destruct (SI m I) as (w & Iw & O).
  exists w. split; [apply E, Iw|exact O].
Qed.

Theorem excl_nodup {U} (M : list (rmsg U)) : Exclusive M <-> NoDup (map (r_anchor _) M).
Proof.
  rewrite NoDup_nth_error, length_map. split.
  - intros X i j L E. rewrite !nth_error_map in E.
    destruct (nth_error M i) as [a|] eqn:Ei; [|apply nth_error_None in Ei; lia].
    destruct (nth_error M j) as [b|] eqn:Ej; cbn in E; [|discriminate]. injection E as A.
    exact (X i j a b Ei Ej A).
  - intros N j k a b Ej Ek A. apply N.
    + apply nth_error_Some. rewrite Ej. discriminate.
    + rewrite !nth_error_map, Ej, Ek. cbn. rewrite A. reflexivity.
Qed.

Theorem recv_perm_irrelevant {U} (W : list (wmsg U)) R R' : Permutation R R' ->
  NoBV (SDTrans.Hop W R) -> NoBV (SDTrans.Hop W R').
Proof.
  intros P (SI & X). split.
  - exact (si_perm _ W R R' P SI).
  - cbn in X |- *. apply excl_nodup in X. apply excl_nodup.
    exact (Permutation_NoDup (Permutation_map _ P) X).
Qed.

Theorem excl_anchor_only {U} (R R' : list (rmsg U)) :
  Forall2 (fun r r' => r_anchor _ r = r_anchor _ r') R R' -> Exclusive R -> Exclusive R'.
Proof.
  intros F X. apply excl_nodup in X. apply excl_nodup.
  replace (map (r_anchor _) R') with (map (r_anchor _) R); [exact X|].
  clear X. induction F as [|x y l l' E F IH]; cbn; [reflexivity|f_equal; auto].
Qed.

Theorem unitlinear_foot_only {U} (W W' : list (wmsg U)) R R' :
  Forall2 (fun r r' => forall u, r_foot _ r u <-> r_foot _ r' u) R R' ->
  UnitLinear (SDTrans.Hop W R) -> UnitLinear (SDTrans.Hop W' R').
Proof.
  intros F L j k a' b' u Ej Ek Fa Fb. cbn in Ej, Ek.
  assert (G : forall j b', nth_error R' j = Some b' -> exists b, nth_error R j = Some b /\ forall u, r_foot _ b u <-> r_foot _ b' u).
  { clear - F. induction F as [|x y l l' p F IH]; intros j b' E; [destruct j; discriminate|].
    destruct j as [|j]; cbn in E |- *; [injection E as <-; eauto|exact (IH j b' E)]. }
  destruct (G j a' Ej) as (a & Ea & Ha), (G k b' Ek) as (b & Eb & Hb).
  exact (L j k a b u Ea Eb (proj2 (Ha u) Fa) (proj2 (Hb u) Fb)).
Qed.
