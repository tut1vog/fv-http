(** RFC 7541 §§2–4 and 6. Real table indices, no compressed-size
    approximation. The newest dynamic field occupies index 62. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HpackTables.
Import ListNotations.
Local Open Scope N_scope.

Definition cost (f : field) := 32 + N.of_nat (length (fst f)) + N.of_nat (length (snd f)).
Fixpoint used (rows : list field) :=
  match rows with [] => 0 | f :: tail => cost f + used tail end.
Fixpoint fit n (rows : list field) :=
  match rows with
  | [] => []
  | f :: tail => if cost f <=? n then f :: fit (n - cost f) tail else []
  end.

Theorem within_capacity rows : forall n, used (fit n rows) <= n.
Proof.
  induction rows as [|h xs IH]; intros n; cbn; [lia|].
  destruct (cost h <=? n) eqn:E; cbn; [|lia].
  apply N.leb_le in E. specialize (IH (n - cost h)). lia.
Qed.

Theorem no_unneeded_eviction rows : forall n, used rows <= n -> fit n rows = rows.
Proof.
  induction rows as [|h xs IH]; intros n L; [reflexivity|].
  cbn [fit]. cbn [used] in L. rewrite (proj2 (N.leb_le (cost h) n) ltac:(lia)).
  f_equal. apply IH. lia.
Qed.

Theorem oldest_first rows : forall n,
  exists tail, rows = fit n rows ++ tail /\
    forall f rest, tail = f :: rest -> n < used (fit n rows) + cost f.
Proof.
  induction rows as [|h xs IH]; intros n.
  - exists []. split; [reflexivity|discriminate].
  - cbn [fit]. destruct (cost h <=? n) eqn:E.
    + apply N.leb_le in E. destruct (IH (n - cost h)) as (t & A & M).
      exists t. split; [cbn [app]; congruence|].
      intros f r F. specialize (M f r F). cbn [used]. lia.
    + apply N.leb_gt in E. exists (h::xs). split; [reflexivity|].
      intros f r F. injection F as <- _. cbn [used]. lia.
Qed.

Record table := Table { capacity : N; entries : list field }.
Definition empty := Table 4096 [].
Definition resize n t := Table n (fit n (entries t)).
Definition insert f t := Table (capacity t) (fit (capacity t) (f :: entries t)).
Definition fits t := used (entries t) <= capacity t.

Theorem insert_fits t f : fits (insert f t).
Proof. apply within_capacity. Qed.
Theorem resize_fits n t : fits (resize n t).
Proof. apply within_capacity. Qed.
Theorem oversize_clears t f :
  capacity t < cost f -> entries (insert f t) = [].
Proof. intros L. cbn [insert entries fit]. rewrite (proj2 (N.leb_gt _ _) L). reflexivity. Qed.
Theorem duplicates_valid t f :
  cost f + cost f <= capacity t -> exists tail,
    entries (insert f (insert f t)) = f :: f :: tail.
Proof.
  intros L. cbn [insert entries fit capacity].
  assert (A : (cost f <=? capacity t) = true) by (apply N.leb_le; lia).
  rewrite A. cbn [fit]. rewrite (proj2 (N.leb_le (cost f) (capacity t - cost f)) ltac:(lia)). eexists. reflexivity.
Qed.

Definition lookup t i :=
  let all := static_table ++ entries t in
  if (0 <? i) && (i <=? N.of_nat (length all))
  then nth_error all (N.to_nat (N.pred i)) else None.

Lemma static_count : length static_table = 61%nat.
Proof. reflexivity. Qed.
Theorem zero_missing t : lookup t 0 = None.
Proof. reflexivity. Qed.
Theorem outside t i :
  61 + N.of_nat (length (entries t)) < i -> lookup t i = None.
Proof.
  intros L. unfold lookup. rewrite length_app,static_count,Nat2N.inj_add.
  change (N.of_nat 61) with 61.
  destruct (_ <=? _) eqn:E; [apply N.leb_le in E|rewrite andb_false_r; reflexivity].
  exfalso. exact (N.lt_irrefl _ (N.lt_le_trans _ _ _ L E)).
Qed.
Theorem latest t f :
  cost f <= capacity t -> lookup (insert f t) 62 = Some f.
Proof.
  intros L. unfold lookup. cbn [insert entries fit]. rewrite (proj2 (N.leb_le _ _) L).
  rewrite length_app,static_count,Nat2N.inj_add; cbn [length]; rewrite Nat2N.inj_succ.
  destruct (_ <=? _) eqn:E; [reflexivity|]. apply N.leb_gt in E.
  rewrite Nat2N.inj_succ in E. change (N.succ (N.of_nat 60)) with 61 in E. lia.
Qed.

(** An encoding schedule includes only actual changes since the last
    block. Both the low-water mark and final selected capacity matter.
    A sequence with the minimum last needs no duplicate on the wire. *)
Definition signals updates :=
  match updates with
  | [] => []
  | n::tail =>
      let smallest := fold_left N.min tail n in
      let final := last tail n in
      if smallest =? final then [final] else [smallest;final]
  end.

Definition scheduled maximum updates on_wire :=
  Forall (fun n => n <= maximum) on_wire /\
  (on_wire = signals updates \/
    exists a b tail, updates = a::b::tail /\
      on_wire = [fold_left N.min (b::tail) a; last (b::tail) a]).

Theorem at_most_two m us out : scheduled m us out -> (length out <= 2)%nat.
Proof.
  intros [_ [->|[a [b [t [_ ->]]]]]]; [|cbn; lia].
  destruct us as [|a t]; [cbn; lia|]. cbn [signals].
  destruct (N.eqb _ _); cbn; lia.
Qed.
Theorem minimum_signalled m a t out : scheduled m (a::t) out ->
  In (fold_left N.min t a) out.
Proof.
  intros [_ [->|[x [y [r [E ->]]]]]].
  - cbn [signals]. destruct (N.eqb _ _) eqn:N; [apply N.eqb_eq in N; rewrite N|]; left; reflexivity.
  - injection E as <- <-. left. reflexivity.
Qed.
Theorem final_signalled m a t out : scheduled m (a::t) out -> last out 0 = last t a.
Proof.
  intros [_ [->|[x [y [r [E ->]]]]]].
  - cbn [signals]. destruct (N.eqb _ _); reflexivity.
  - injection E as <- <-. reflexivity.
Qed.
