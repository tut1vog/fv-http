(** RFC 9204 §§2–3 and 4.3. The resident entries are in increasing
    absolute-index order. Eviction removes a prefix, not the absolute
    index space. Static table entries have their own zero-based space. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec QpackStatic.
Import ListNotations.

Inductive fault := DecompressionFailed | EncoderStreamError | DecoderStreamError.
Definition static_error (instruction : bool) i :=
  match rfc_sget i with
  | Some _ => None
  | None => Some (if instruction then EncoderStreamError else DecompressionFailed)
  end.

Theorem static_bound i : rfc_sget i = None <-> 99 <= i.
Proof. unfold rfc_sget. rewrite nth_error_None, qpack_static_length. reflexivity. Qed.
Theorem static_failure i :
  99 <= i -> static_error true i = Some EncoderStreamError /\
            static_error false i = Some DecompressionFailed.
Proof. intros H. apply static_bound in H. unfold static_error. rewrite H. auto. Qed.

Definition cost (f : field) := 32 + length (fst f) + length (snd f).
Fixpoint used (rows : list field) :=
  match rows with [] => 0 | f :: rest => cost f + used rest end.
Record table := Table {
  maximum : nat; capacity : nat; dropped : nat; entries : list field
}.
Definition start max := Table max 0 0 [].
Definition inserted t := dropped t + length (entries t).
Definition fits t := capacity t <= maximum t /\ used (entries t) <= capacity t.
Definition lookup t i :=
  if i <? dropped t then None else nth_error (entries t) (i - dropped t).

Theorem absent t i :
  lookup t i = None <-> i < dropped t \/ inserted t <= i.
Proof.
  unfold lookup, inserted. destruct (i <? dropped t) eqn:E.
  - apply Nat.ltb_lt in E. intuition.
  - apply Nat.ltb_ge in E. rewrite nth_error_None. lia.
Qed.
Theorem resident t i f :
  lookup t i = Some f -> dropped t <= i < inserted t.
Proof.
  intros E. assert (~ (i < dropped t \/ inserted t <= i)).
  { rewrite <- absent. congruence. }
  lia.
Qed.

(** Evict exactly enough oldest entries. *)
Fixpoint discard_count limit (rows : list field) :=
  match rows with
  | [] => 0
  | _ :: rest =>
    if used rows <=? limit then 0 else S (discard_count limit rest)
  end.

Theorem minimal_discard limit rows :
  let n := discard_count limit rows in
  n <= length rows /\ used (skipn n rows) <= limit /\
  forall k, k < n -> limit < used (skipn k rows).
Proof.
  induction rows as [|f rest IH]; cbn [discard_count length] in *.
  - cbn [used skipn]. intuition lia.
  - destruct (used (f::rest) <=? limit) eqn:E.
    + apply Nat.leb_le in E. cbn [skipn]. intuition lia.
    + apply Nat.leb_gt in E. destruct IH as [N [U M]].
      split; [lia|]. split; [exact U|]. intros [|k] K; [exact E|].
      apply M. lia.
Qed.

Definition shrink t cap available :=
  let n := discard_count available (entries t) in
  Table (maximum t) cap (dropped t + n) (skipn n (entries t)).
Definition resize t cap := shrink t cap cap.
Definition append t f :=
  let old := shrink t (capacity t) (capacity t - cost f) in
  Table (maximum t) (capacity t) (dropped old) (entries old ++ [f]).

Theorem shrink_count t cap available :
  inserted (shrink t cap available) = inserted t.
Proof.
  unfold shrink, inserted. cbn [entries dropped]. rewrite length_skipn.
  pose proof (proj1 (minimal_discard available (entries t))). lia.
Qed.

Theorem shrink_stable t cap available i :
  dropped (shrink t cap available) <= i ->
  lookup (shrink t cap available) i = lookup t i.
Proof.
  unfold lookup, shrink. cbn [dropped entries]. intros D.
  rewrite (proj2 (Nat.ltb_ge _ _) D).
  rewrite (proj2 (Nat.ltb_ge i (dropped t)) ltac:(lia)).
  rewrite nth_error_skipn. f_equal. lia.
Qed.

Theorem append_count t f : inserted (append t f) = S (inserted t).
Proof.
  unfold append. pose proof (shrink_count t (capacity t) (capacity t - cost f)) as E.
  unfold inserted in *. cbn [dropped entries]. rewrite length_app. cbn [length]. lia.
Qed.

Theorem new_index t f : lookup (append t f) (inserted t) = Some f.
Proof.
  unfold append, lookup. cbn [dropped entries].
  pose proof (shrink_count t (capacity t) (capacity t - cost f)) as E.
  rewrite <- E. set (r := shrink _ _ _) in *. unfold inserted.
  rewrite (proj2 (Nat.ltb_ge (dropped r + length (entries r)) (dropped r)) ltac:(lia)).
  replace (dropped r + length (entries r) - dropped r) with (length (entries r)) by lia.
  rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

Theorem retained t f i :
  dropped (append t f) <= i -> i < inserted t ->
  lookup (append t f) i = lookup t i.
Proof.
  intros D L. unfold append in *. cbn [dropped] in D.
  rewrite <- (shrink_stable t (capacity t) (capacity t - cost f) i D).
  unfold lookup. cbn [dropped entries].
  pose proof (shrink_count t (capacity t) (capacity t - cost f)) as E.
  rewrite <- E in L. unfold inserted in L. rewrite nth_error_app1 by lia. reflexivity.
Qed.

Theorem used_append rows f : used (rows ++ [f]) = used rows + cost f.
Proof. induction rows; cbn [app used]; lia. Qed.

Theorem resize_fits t cap :
  cap <= maximum t -> fits (resize t cap).
Proof.
  intros H. split; [exact H|].
  exact (proj1 (proj2 (minimal_discard cap (entries t)))).
Qed.
Theorem append_fits t f :
  fits t -> cost f <= capacity t -> fits (append t f).
Proof.
  intros [C _] L. split; [exact C|].
  unfold append, shrink. cbn [capacity entries]. rewrite used_append.
  pose proof (proj1 (proj2 (minimal_discard (capacity t - cost f) (entries t)))). lia.
Qed.

(** Instructions look up the old table before the eviction they cause.
    An encoder-stream relative index uses the current insertion count. *)
Definition relative base i :=
  if i <? base then Some (base - S i) else None.
Definition encoder_ref t i :=
  match relative (inserted t) i with
  | Some a => lookup t a
  | None => None
  end.

Inductive instruction :=
| SetCapacity (n : nat)
| Insert (f : field)
| WithName (static : bool) (i : nat) (v : bytes)
| Duplicate (i : nat).

Definition resolve t cmd :=
  match cmd with
  | SetCapacity _ => None
  | Insert f => Some f
  | WithName s i v =>
    option_map (fun f => (fst f,v)) (if s then rfc_sget i else encoder_ref t i)
  | Duplicate i => encoder_ref t i
  end.
Definition apply_instruction t cmd :=
  match cmd with
  | SetCapacity n =>
    if n <=? maximum t then Some (resize t n) else None
  | _ =>
    match resolve t cmd with
    | Some f => if cost f <=? capacity t then Some (append t f) else None
    | None => None
    end
  end.
Definition instruction_error t cmd :=
  match apply_instruction t cmd with None => Some EncoderStreamError | _ => None end.

Theorem increase_over_limit t cap :
  maximum t < cap -> instruction_error t (SetCapacity cap) = Some EncoderStreamError.
Proof.
  intros H. apply Nat.leb_gt in H.
  unfold instruction_error. cbn [apply_instruction]. rewrite H. reflexivity.
Qed.

Theorem insert_too_large t f :
  capacity t < cost f -> instruction_error t (Insert f) = Some EncoderStreamError.
Proof.
  intros H. apply Nat.leb_gt in H.
  unfold instruction_error. cbn [apply_instruction resolve]. rewrite H. reflexivity.
Qed.

Theorem evicted_ref t i a :
  relative (inserted t) i = Some a -> a < dropped t ->
  instruction_error t (Duplicate i) = Some EncoderStreamError /\
  forall v, instruction_error t (WithName false i v) = Some EncoderStreamError.
Proof.
  intros E L. assert (X : lookup t a = None) by (apply absent; auto).
  unfold instruction_error. cbn [apply_instruction resolve encoder_ref].
  unfold encoder_ref. rewrite E,X. split; reflexivity.
Qed.

Theorem duplicate_permitted t i f :
  encoder_ref t i = Some f -> cost f <= capacity t ->
  apply_instruction t (Duplicate i) = Some (append t f).
Proof.
  intros E L. apply Nat.leb_le in L. cbn [apply_instruction resolve].
  rewrite E,L. reflexivity.
Qed.

Theorem instruction_fits t cmd t' :
  fits t -> apply_instruction t cmd = Some t' -> fits t'.
Proof.
  intros F. destruct cmd; cbn [apply_instruction].
  - destruct (n <=? maximum t) eqn:E; [|discriminate].
    intros H. injection H as <-. apply resize_fits. apply Nat.leb_le. exact E.
  - cbn [resolve]. destruct (cost f <=? capacity t) eqn:E; [|discriminate].
    intros H. injection H as <-. apply append_fits; [exact F|apply Nat.leb_le; exact E].
  - destruct (resolve t (WithName static i v)) as [f|]; [|discriminate].
    destruct (cost f <=? capacity t) eqn:E; [|discriminate].
    intros H. injection H as <-. apply append_fits; [exact F|apply Nat.leb_le; exact E].
  - destruct (resolve t (Duplicate i)) as [f|]; [|discriminate].
    destruct (cost f <=? capacity t) eqn:E; [|discriminate].
    intros H. injection H as <-. apply append_fits; [exact F|apply Nat.leb_le; exact E].
Qed.

Definition early_capacity old (fresh : option nat) :=
  if old =? 0 then None
  else match fresh with
       | Some n => if old =? n then None else Some DecoderStreamError
       | None => Some DecoderStreamError
       end.
Theorem early_nonzero old fresh :
  old <> 0 -> (early_capacity old fresh = None <-> fresh = Some old).
Proof.
  intros H. apply Nat.eqb_neq in H. unfold early_capacity. rewrite H.
  destruct fresh as [n|]; [|intuition discriminate].
  destruct (old =? n) eqn:E; [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E]; intuition congruence.
Qed.
