(** * SD-TR: when separate checks add up to one (TR39)

    An outcome gives a value to every field ([I -> V]).  A reference
    relation [R] says which outcomes are right as a whole.  Checks are
    made on groups of fields, each against the part of some right outcome:
    [Join G R y], for every group in [G] there is a right outcome that
    agrees with [y] on the group, and it can be another one for every
    group.

    - [join_more], [join_finer]: whatever is right passes; smaller groups
      let more pass.
    - [join_least]: [Join G R] is the strictest that checks on the groups
      of [G] can be if they are to let all that is right pass.  So where
      [Join G R] is more than [R], no choice of such checks is enough.
    - [lossless_on]: on the outcomes [D] that can come about, the checks
      are enough if and only if none in [D] passes and is wrong.
      [lossless_reach]: what is never reached need not be excluded.
    - [lossless_local]: they are enough if and only if [R] is a conjunction
      of conditions on the groups.
    - [one_each]: checks on single fields are enough if and only if [R]
      says something of each field separately.
    - [key_lossless]: they are enough if every group holds the fields of a
      key and the key settles the right outcome.  [common_witness]: for
      separate conditions on a witness, that each settles the witness.
      These are the two ways to have one common ground for all.
    - [pairs_not_enough]: three fields, every two of them checked together,
      and a wrong outcome passes. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

Section Join.
Context {I V : Type}.
Definition outcome := I -> V.
Definition group := I -> Prop.
Implicit Types (R D : outcome -> Prop) (G : group -> Prop) (g : group) (y r : outcome).
Definition same_on g y r : Prop := forall i, g i -> y i = r i.
Definition Join G R y : Prop := forall g, G g -> exists r, R r /\ same_on g y r.
(** Nothing but the values counts. *)
Definition Plain R : Prop := forall y r, (forall i, y i = r i) -> R r -> R y.
Definition Lossless G R : Prop := forall y, Join G R y <-> R y.

Theorem join_more G R y : R y -> Join G R y.
Proof. intros H g _. exists y. split; [exact H|]. intros i _. reflexivity. Qed.
Theorem join_finer G G' R : (forall g, G g -> exists g', G' g' /\ forall i, g i -> g' i) -> forall y, Join G' R y -> Join G R y.
Proof. intros F y H g Gg. destruct (F _ Gg) as (g' & Gg' & S). destruct (H _ Gg') as (r & Rr & E). exists r. split; [exact Rr|]. intros i Ii. exact (E i (S i Ii)). Qed.
Theorem join_twice G R y : Join G (Join G R) y <-> Join G R y.
Proof.
  split; [|apply join_more]. intros H g Gg. destruct (H _ Gg) as (r & J & E). destruct (J _ Gg) as (r' & Rr & E'). exists r'. split; [exact Rr|]. intros i Ii. now rewrite (E i Ii), (E' i Ii).
Qed.
(** A check on group [g] looks at nothing else. *)
Definition LocalOn g (P : outcome -> Prop) : Prop := forall y r, same_on g y r -> P r -> P y.
Theorem join_least G R (P : group -> outcome -> Prop) : (forall g, G g -> LocalOn g (P g)) -> (forall y, R y -> forall g, G g -> P g y) -> forall y, Join G R y -> forall g, G g -> P g y.
Proof. intros L A y H g Gg. destruct (H _ Gg) as (r & Rr & E). exact (L _ Gg _ _ E (A _ Rr _ Gg)). Qed.
(** And it is one of them. *)
Theorem join_local G R : exists P : group -> outcome -> Prop, (forall g, G g -> LocalOn g (P g)) /\ forall y, Join G R y <-> forall g, G g -> P g y.
Proof.
  exists (fun g y => exists r, R r /\ same_on g y r). split; [|intros y; reflexivity]. intros g _ y r E (r' & Rr & E'). exists r'. split; [exact Rr|]. intros i Ii. now rewrite (E i Ii), (E' i Ii).
Qed.
(** So the checks are enough exactly for what checks on the groups can say. *)
Theorem lossless_local G R : Lossless G R <-> exists P : group -> outcome -> Prop, (forall g, G g -> LocalOn g (P g)) /\ forall y, R y <-> forall g, G g -> P g y.
Proof.
  split.
  - intros H. destruct (join_local G R) as (P & L & E). exists P. split; [exact L|]. intros y. rewrite <- (H y). apply E.
  - intros (P & L & E) y. split; [|apply join_more]. intros J. apply E. apply (join_least G R P L); [intros z Rz; now apply E|exact J].
Qed.
Theorem no_local G R y : Join G R y -> ~ R y -> ~ exists P : group -> outcome -> Prop, (forall g, G g -> LocalOn g (P g)) /\ forall z, R z <-> forall g, G g -> P g z.
Proof. intros J N (P & L & E). apply N, E. apply (join_least G R P L); [intros z Rz; now apply E|exact J]. Qed.

Theorem lossless_on G R D : (forall y, D y -> (Join G R y <-> R y)) <-> (forall y, D y /\ Join G R y <-> D y /\ R y).
Proof. split; [intros H y; split; intros [A B]; (split; [exact A|]); apply (H y A); exact B|intros H y A; split; intros B; [exact (proj2 (proj1 (H y) (conj A B)))|exact (proj2 (proj2 (H y) (conj A B)))]]. Qed.
Theorem lossless_reach G R D : Lossless G R -> forall y, D y -> (Join G R y <-> R y).
Proof. intros H y _. exact (H y). Qed.

(** ** Single fields *)
Definition Each (g : group) : Prop := exists i, forall k, g k <-> k = i.
Theorem one_each R : Lossless Each R <-> exists P : I -> V -> Prop, forall y, R y <-> forall i, P i (y i).
Proof.
  split.
  - intros H. exists (fun i v => exists r, R r /\ r i = v). intros y. rewrite <- (H y). split.
    + intros J i. destruct (J (fun k => k = i)) as (r & Rr & E); [exists i; reflexivity|]. exists r. split; [exact Rr|]. symmetry. now apply E.
    + intros A g (i & Gi). destruct (A i) as (r & Rr & E). exists r. split; [exact Rr|]. intros k K. apply Gi in K. now subst k.
  - intros (P & H) y. split; [|apply join_more]. intros J. apply H. intros i. destruct (J (fun k => k = i)) as (r & Rr & E); [exists i; reflexivity|]. rewrite (E i eq_refl). now apply H.
Qed.

(** ** A common key *)
Theorem key_lossless G R (K : group) : Plain R -> (exists g, G g) -> (forall g, G g -> forall i, K i -> g i) -> (forall i, exists g, G g /\ g i) ->
  (forall r r', R r -> R r' -> same_on K r r' -> forall i, r i = r' i) -> Lossless G R.
Proof.
  intros Pl (g0 & G0) Ky Cv U y. split; [|apply join_more]. intros J. destruct (J _ G0) as (r & Rr & E). apply (Pl _ r); [|exact Rr]. intros i. destruct (Cv i) as (g & Gg & Ii). destruct (J _ Gg) as (r' & Rr' & E'). rewrite (E' i Ii).
  apply (U _ _ Rr' Rr). intros k Kk. rewrite <- (E' k (Ky _ Gg _ Kk)). exact (E k (Ky _ G0 _ Kk)).
Qed.
(** The same for the outcomes that come about: only they must be settled. *)
Theorem key_reach G R D (K : group) : Plain R -> (exists g, G g) -> (forall g, G g -> forall i, K i -> g i) -> (forall i, exists g, G g /\ g i) ->
  (forall y r r', D y -> R r -> R r' -> same_on K y r -> same_on K y r' -> forall i, r i = r' i) -> forall y, D y -> (Join G R y <-> R y).
Proof.
  intros Pl (g0 & G0) Ky Cv U y Dy. split; [|apply join_more]. intros J. destruct (J _ G0) as (r & Rr & E). apply (Pl _ r); [|exact Rr]. intros i. destruct (Cv i) as (g & Gg & Ii). destruct (J _ Gg) as (r' & Rr' & E'). rewrite (E' i Ii).
  apply (U y _ _ Dy Rr' Rr); intros k Kk; [exact (E' k (Ky _ Gg _ Kk))|exact (E k (Ky _ G0 _ Kk))].
Qed.
End Join.

(** ** One witness for all conditions *)
Theorem common_witness {C W} (P : C -> W -> Prop) (c0 : C) : (forall c, exists w, P c w) -> (forall c c' w w', P c w -> P c' w' -> w = w') -> exists w, forall c, P c w.
Proof. intros E U. destruct (E c0) as (w & H). exists w. intros c. destruct (E c) as (w' & H'). now rewrite (U _ _ _ _ H H'). Qed.
Theorem separate_witnesses : exists P : bool -> bool -> Prop, (forall c, exists w, P c w) /\ ~ exists w, forall c, P c w.
Proof. exists (fun c w : bool => w = c). split; [eauto|]. intros (w & H). pose proof (H true). pose proof (H false). congruence. Qed.

(** ** Two choices of a representation; three bits *)
(** Field [true] is the coding, field [false] the length. *)
Definition of_one (y : bool -> nat) : Prop := (y true = 0 /\ y false = 5) \/ (y true = 1 /\ y false = 3).
Theorem mixed_passes : let y := fun i : bool => if i then 0 else 3 in Join Each of_one y /\ ~ of_one y.
Proof.
  cbn zeta. split; [|intros [[_ E]|[E _]]; discriminate E]. intros g ([|] & Gi).
  - exists (fun i : bool => if i then 0 else 5). split; [left; auto|]. intros k H. apply Gi in H. now subst k.
  - exists (fun i : bool => if i then 1 else 3). split; [right; auto|]. intros k H. apply Gi in H. now subst k.
Qed.
Inductive three := F1 | F2 | F3.
Definition even (y : three -> bool) : Prop := xorb (y F1) (xorb (y F2) (y F3)) = false.
(** All but one of the fields. *)
Definition But (g : three -> Prop) : Prop := exists i, forall k, g k <-> k <> i.
Theorem pairs_not_enough : let y := fun _ : three => true in Join But even y /\ ~ even y.
Proof.
  cbn zeta. split; [|discriminate]. intros g (i & Gi). exists (fun k => match i, k with F1, F1 | F2, F2 | F3, F3 => false | _, _ => true end). split; [destruct i; reflexivity|].
  intros k H. apply Gi in H. destruct i, k; try reflexivity; now destruct H.
Qed.
Theorem pairs_no_check : ~ exists P, (forall g, But g -> LocalOn g (P g)) /\ forall z, even z <-> forall g, But g -> P g z.
Proof. destruct pairs_not_enough as [J N]. exact (no_local _ _ _ J N). Qed.
