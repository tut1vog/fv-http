(** * IP88 (file IPMultiset): position matching against multiset inclusion

    Intent Preservation (IP), phase IV-D.  Abstract; depends only on IP
    files and Stdlib.  No axiom is used.

    Multiset inclusion of contents is stated by counting occurrences,
    with an explicit decidable equality [dec] on contents (the only
    place where decidability is used; it is a hypothesis of the
    definition, not an axiom): [MSub dec Y X] says every content occurs
    in [Y] at most as often as in [X].

    - [linear_msub]: [LinearSound eq X Y R] gives [MSub dec Y X], for
      every attribution [R] (the matching maps the positions of each
      content [c] in [Y] injectively into the positions of [c] in [X],
      [posof], [posof_count]).
    - [msub_perm], [perm_linear], [msub_iff]: conversely, [MSub dec Y X]
      gives [Y ++ Z ~ X] for some [Z] (a permutation), hence an injective
      position matching with equal contents for the unconstrained
      attribution: [MSub dec Y X <-> exists R, LinearSound eq X Y R]
      ([msub_iff_true]: for [R] the full relation).  Multiset inclusion
      is linear soundness with the attribution forgotten.
    - [perm_exact]: [Permutation X Y] is exactly [LinearExact eq X Y]
      for the full relation (no decidability needed).
    - Content multiplicity is not message identity.
      [msub_not_identity]: [[false; true]] to [[true; false]]: the
      multisets are equal and an exact matching exists (the exchange),
      but the actual attribution is the identity (a bijection, order
      preserving) and it is not linearly sound, not even sound
      (IPSeqAuth.sep_not_shared); [msub_not_attributional]: so no
      statement about contents alone, multiset inclusion in particular,
      is equivalent to [LinearSound eq X Y R] for all [R].
      [content_two_identities]: [[true; true]] to [[true]]: forwarding
      the first message and forwarding the second are two different
      identity-level behaviours, both linearly sound, with the same
      contents.
    - Set semantics loses multiplicity: [idsound_not_msub]: ordinary
      [IdASound] holds for a duplication ([[true]] to [[true; true]])
      and multiset inclusion fails; linear soundness restores it
      ([linear_msub]). *)
From Stdlib Require Import List Arith Lia Bool Permutation.
From FvHttp Require Import IPSeq IPSeqAuth IPSeqCount IPOrigin3 IPSeqIntent IPLinear.
Import ListNotations.

Definition MSub {M} (dec : forall x y : M, {x = y} + {x <> y}) (Y X : list M) : Prop :=
  forall c, count_occ dec Y c <= count_occ dec X c.

Definition posof {M} (dec : forall x y : M, {x = y} + {x <> y}) (c : M) (X : list M) : list nat :=
  filter (fun i => match nth_error X i with Some x => if dec x c then true else false | None => false end) (seq 0 (length X)).

Lemma in_posof {M} dec (c : M) X i : In i (posof dec c X) <-> nth_error X i = Some c.
Proof.
  unfold posof. rewrite filter_In, in_seq. split.
  - intros (_ & H). destruct (nth_error X i) as [x|]; [|discriminate]. destruct (dec x c) as [->|]; [reflexivity|discriminate].
  - intros E. split; [split; [lia|cbn; exact (nth_lt X i c E)]|]. rewrite E. destruct (dec c c); [reflexivity|contradiction].
Qed.

Lemma filter_map_S (p : nat -> bool) l : filter p (map S l) = map S (filter (fun i => p (S i)) l).
Proof. induction l as [|a l IH]; [reflexivity|]. cbn. destruct (p (S a)); cbn; rewrite IH; reflexivity. Qed.

Lemma posof_count {M} dec (c : M) X : length (posof dec c X) = count_occ dec X c.
Proof.
  induction X as [|x X IH]; [reflexivity|]. unfold posof in *. cbn [length].
  change (seq 0 (S (length X))) with (0 :: seq 1 (length X)). rewrite <- seq_shift. cbn [filter nth_error].
  rewrite filter_map_S. cbn [nth_error count_occ].
  destruct (dec x c); cbn [length]; rewrite length_map, IH; reflexivity.
Qed.

Theorem linear_msub {M} dec (X Y : list M) R : LinearSound eq X Y R -> MSub dec Y X.
Proof.
  intros (f & I & H) c. rewrite <- !posof_count.
  assert (N : NoDup (map f (posof dec c Y))).
  { apply NoDup_map_NoDup_ForallPairs; [|apply NoDup_filter, seq_NoDup].
    intros a b Ia Ib E. apply in_posof in Ia, Ib. exact (I a b (nth_lt Y a c Ia) (nth_lt Y b c Ib) E). }
  rewrite <- (length_map f). apply NoDup_incl_length; [exact N|].
  intros i Ii. apply in_map_iff in Ii as (j & <- & Ij). apply in_posof in Ij.
  destruct (H j c Ij) as (x & Ex & _ & <-). apply in_posof, Ex.
Qed.

Theorem msub_perm {M} dec (Y X : list M) : MSub dec Y X -> exists Z, Permutation (Y ++ Z) X.
Proof.
  revert X. induction Y as [|y Y IH]; intros X H; [exists X; reflexivity|].
  assert (Iy : In y X).
  { apply (count_occ_In dec). specialize (H y). cbn in H. destruct (dec y y); [lia|contradiction]. }
  apply in_split in Iy as (X1 & X2 & ->).
  destruct (IH (X1 ++ X2)) as (Z & P).
  { intros c. specialize (H c). rewrite count_occ_app in *. cbn in H. destruct (dec y c); lia. }
  exists Z. cbn. exact (Permutation_trans (perm_skip y P) (Permutation_middle X1 X2 y)).
Qed.

Theorem perm_linear {M} (X Y Z : list M) : Permutation (Y ++ Z) X -> LinearSound eq X Y (fun _ _ => True).
Proof.
  intros P. apply Permutation_sym, Permutation_nth_error in P as (_ & f & Inj & E).
  exists f. split; [intros j j' _ _ Ef; exact (Inj j j' Ef)|].
  intros j y Ey. exists y. split; [|split; [exact Logic.I|reflexivity]].
  rewrite <- E. rewrite nth_error_app1 by exact (nth_lt Y j y Ey). exact Ey.
Qed.

Theorem msub_iff_true {M} dec (X Y : list M) : MSub dec Y X <-> LinearSound eq X Y (fun _ _ => True).
Proof.
  split; [intros H; destruct (msub_perm dec Y X H) as (Z & P); exact (perm_linear X Y Z P)|apply linear_msub].
Qed.

Theorem msub_iff {M} dec (X Y : list M) : MSub dec Y X <-> exists R, LinearSound eq X Y R.
Proof.
  split; [intros H; exists (fun _ _ => True); exact (proj1 (msub_iff_true dec X Y) H)|intros (R & H); exact (linear_msub dec X Y R H)].
Qed.

Theorem perm_exact {M} (X Y : list M) : Permutation X Y <-> LinearExact eq X Y (fun _ _ => True).
Proof.
  split.
  - intros P. pose proof (Permutation_length P) as L. apply Permutation_nth_error in P as (_ & f & I & E).
    apply linear_exact_iff. split; [|symmetry; exact L].
    exists f. split; [intros j j' _ _ Ef; exact (I j j' Ef)|].
    intros j y Ey. exists y. rewrite <- E. split; [exact Ey|split; [exact Logic.I|reflexivity]].
  - intros H. apply linear_exact_iff in H as ((f & I & H) & L).
    apply Permutation_nth_error. split; [symmetry; exact L|].
    exists (fun n => if n <? length Y then f n else n).
    assert (B : forall j, j < length Y -> f j < length Y).
    { intros j Lj. destruct (lt_nth Y j Lj) as (y & Ey). destruct (H j y Ey) as (x & Ex & _). rewrite L. exact (nth_lt X _ x Ex). }
    split.
    + intros a b E. destruct (Nat.ltb_spec a (length Y)), (Nat.ltb_spec b (length Y)).
      * exact (I a b ltac:(assumption) ltac:(assumption) E).
      * pose proof (B a ltac:(assumption)). lia.
      * pose proof (B b ltac:(assumption)). lia.
      * exact E.
    + intros n. destruct (Nat.ltb_spec n (length Y)) as [Ln|Ln].
      * destruct (lt_nth Y n Ln) as (y & Ey). destruct (H n y Ey) as (x & Ex & _ & ->). rewrite Ey, Ex. reflexivity.
      * rewrite (proj2 (nth_error_None Y n) Ln). symmetry. apply nth_error_None. lia.
Qed.

(** ** Content multiplicity is not message identity *)
Theorem msub_not_identity :
  MSub bool_dec [true; false] [false; true] /\ MSub bool_dec [false; true] [true; false] /\
  LinearExact eq [false; true] [true; false] r_swap /\
  Bij 2 2 (rdiag 2) /\ OrderPres (rdiag 2) /\
  ~ LinearSound eq [false; true] [true; false] (rdiag 2) /\ ~ IdASound eq [false; true] [true; false] (rdiag 2).
Proof.
  destruct sep_not_shared as (_ & _ & _ & _ & _ & O & _ & NS & _).
  assert (NI : ~ IdASound eq [false; true] [true; false] (rdiag 2)).
  { intros H. apply NS. apply idsound_srcauth in H. intros j y Ey. destruct (H j y Ey) as (i & x & Ri & Ex & E).
    exists i, x. split; [exact Ri|]. split; [exact Ex|apply asound_sid, E]. }
  split; [intros c; destruct c; cbn; lia|]. split; [intros c; destruct c; cbn; lia|].
  split.
  - apply (exact_unique_iff eq [false; true] [true; false] r_swap (proj1 (proj2 (proj2 bij_swap))) (proj1 bij_swap)).
    split; [exact bij_swap|]. intros i j x y H Ex Ey. unfold r_swap in H.
    destruct H as [(-> & ->)|(-> & ->)]; cbn in Ex, Ey; congruence.
  - split; [exact (bij_rdiag 2)|]. split; [exact O|]. split; [|exact NI].
    intros L. exact (NI (linear_idsound _ _ _ _ L)).
Qed.

Theorem msub_not_attributional :
  ~ (forall R, MSub bool_dec [true; false] [false; true] <-> LinearSound eq [false; true] [true; false] R).
Proof.
  intros H. destruct msub_not_identity as (M & _ & _ & _ & _ & N & _). exact (N (proj1 (H (rdiag 2)) M)).
Qed.

Definition r_second : Attr := fun i j => i = 1 /\ j = 0.

Theorem content_two_identities :
  LinearSound eq [true; true] [true] r_one /\ LinearSound eq [true; true] [true] r_second /\
  ~ (forall i j, r_one i j <-> r_second i j) /\ MSub bool_dec [true] [true; true].
Proof.
  split; [|split; [|split; [intros H; destruct (proj1 (H 0 0) ltac:(unfold r_one; lia)) as [E _]; discriminate E|intros c; destruct c; cbn; lia]]].
  - exists (fun _ => 0). split; [intros j j' L L' _; cbn in *; lia|]. intros j y Ey.
    destruct j as [|j]; [|destruct j; discriminate]. cbn in Ey. injection Ey as <-. exists true.
    split; [reflexivity|]. split; [unfold r_one; lia|reflexivity].
  - exists (fun _ => 1). split; [intros j j' L L' _; cbn in *; lia|]. intros j y Ey.
    destruct j as [|j]; [|destruct j; discriminate]. cbn in Ey. injection Ey as <-. exists true.
    split; [reflexivity|]. split; [unfold r_second; lia|reflexivity].
Qed.

Theorem idsound_not_msub :
  IdASound eq [true] [true; true] r_fork /\ ~ MSub bool_dec [true; true] [true].
Proof.
  split; [exact (proj1 idsound_not_excl)|]. intros H. specialize (H true). cbn in H. lia.
Qed.
