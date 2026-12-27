(** RFC 9111 §§1.2.2, 4.2.3, 5.1. Binary arithmetic keeps the wire
    examples executable without allocating a unary 2^31. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser Conditional Range Cache.
Import ListNotations.
Local Open Scope N_scope.

(** The 2^31 overflow marker need not fit in the machine's word.
    A cache may instead use its greatest convenient positive integer. *)
Inductive fallback := Historical | Greatest.
Inductive precision := Exact | Finite (maximum : positive) (overflow : fallback).
Definition marker : N := 2147483648.
Definition substitute top how :=
  match how with Historical => marker | Greatest => Npos top end.
Definition cap (p : precision) (x : N) :=
  match p with
  | Exact => x
  | Finite top how =>
      if Npos top <? x then substitute top how else x
  end.
Definition add p a b := cap p (a + b).
Definition elapsed p later earlier := cap p (later - earlier).

Theorem overflow_value top how x :
  Npos top < x -> cap (Finite top how) x = substitute top how.
Proof. intros H. unfold cap. apply N.ltb_lt in H. rewrite H. reflexivity. Qed.

Theorem no_wrap top how x :
  Npos top < x -> 0 < cap (Finite top how) x.
Proof.
  intros H. rewrite overflow_value by exact H. destruct how; reflexivity.
Qed.

Theorem in_word top how x :
  x <= Npos top -> cap (Finite top how) x = x.
Proof. intros H. unfold cap. apply N.ltb_ge in H. rewrite H. reflexivity. Qed.

Theorem overflow_sum top how a b :
  Npos top < a + b ->
  add (Finite top how) a b = marker \/ add (Finite top how) a b = Npos top.
Proof.
  intros H. unfold add. rewrite overflow_value by exact H.
  destruct how; [left|right]; reflexivity.
Qed.

Definition accumulate (n : N) (b : byte) := n * 10 + N.of_nat (bnat b - 48).
Definition binary_decimal (ds : bytes) := fold_left accumulate ds 0.
Definition parse p (u : bytes) :=
  match read_digits u with
  | (b :: bs, []) => Some (cap p (binary_decimal (b :: bs)))
  | _ => None
  end.

Lemma accumulator_exact ds n :
  fold_left accumulate ds (N.of_nat n) =
  N.of_nat (fold_left (fun acc b => (acc * 10 + (bnat b - 48))%nat) ds n).
Proof.
  revert n. induction ds as [|b ds IH]; intros n; [reflexivity|].
  cbn [fold_left]. rewrite <- IH. unfold accumulate at 1.
  rewrite Nat2N.inj_add, Nat2N.inj_mul. reflexivity.
Qed.

Lemma binary_exact ds : binary_decimal ds = N.of_nat (decimal_value ds).
Proof. exact (accumulator_exact ds 0%nat). Qed.

Theorem parse_exact p u :
  parse p u =
  match read_pos u with
  | Some (n, []) => Some (cap p (N.of_nat n))
  | _ => None
  end.
Proof.
  unfold parse, read_pos. destruct (read_digits u) as [[|b ds] [|t ts]];
    try reflexivity. rewrite binary_exact. reflexivity.
Qed.

(** List-based Age is a compatibility case. The ordinary reading uses
    the first nonempty list member and ignores an invalid selected value.
    Exceptions to these SHOULDs require their own substantiated reasons. *)
Definition read_member p v :=
  match parse p v with Some n => n | None => 0 end.
Definition ordinary p fs :=
  match list_elems (field_values s_age fs) with
  | [] => 0
  | v :: _ => read_member p v
  end.

Definition interpretation p fs (list_exception invalid_exception : Prop) n :=
  match list_elems (field_values s_age fs) with
  | [] => n = 0
  | v :: more =>
      n = read_member p v \/
      (more <> [] /\ list_exception) \/
      (parse p v = None /\ invalid_exception)
  end.

Theorem recommended p fs :
  interpretation p fs False False (ordinary p fs).
Proof.
  unfold interpretation, ordinary. destruct (list_elems _); auto.
Qed.

Theorem first_only p fs v more n :
  list_elems (field_values s_age fs) = v :: more ->
  interpretation p fs False False n -> n = read_member p v.
Proof. unfold interpretation. intros E. rewrite E. tauto. Qed.

Theorem ignore_bad p fs v more n :
  list_elems (field_values s_age fs) = v :: more -> parse p v = None ->
  interpretation p fs False False n -> n = 0.
Proof.
  intros L E H. rewrite (first_only _ _ _ _ _ L H).
  unfold read_member. rewrite E. reflexivity.
Qed.

Theorem absent_age p fs list_reason bad_reason n :
  field_values s_age fs = [] -> interpretation p fs list_reason bad_reason n -> n = 0.
Proof. unfold interpretation. intros H. rewrite H. exact (fun x => x). Qed.

Record times := Times {
  started : N;
  arrived : N;
  date : N;
  now : N
}.

Definition ordered t := started t <= arrived t /\ arrived t <= now t.
Inductive estimator := Corrected | Conservative.

Definition apparent p t := elapsed p (arrived t) (date t).
Definition delay p t := elapsed p (arrived t) (started t).
Definition corrected p t value := add p value (delay p t).
Definition initial p model t value :=
  match model with
  | Corrected => corrected p t value
  | Conservative => N.max (apparent p t) (corrected p t value)
  end.
Definition residence p t := elapsed p (now t) (arrived t).
Definition current p model t value := add p (initial p model t value) (residence p t).

Theorem request_based t value :
  ordered t -> current Exact Corrected t value = value + (now t - started t).
Proof. unfold ordered, current, initial, corrected, delay, residence, elapsed, add, cap. lia. Qed.

Theorem negative_apparent p t :
  arrived t <= date t -> apparent p t = 0.
Proof.
  intros H. unfold apparent, elapsed. rewrite (proj2 (N.sub_0_le _ _) H).
  destruct p; reflexivity.
Qed.

Theorem both_include_delay model t v :
  v + (arrived t - started t) <= initial Exact model t v.
Proof.
  destruct model; cbn [initial corrected delay elapsed add cap];
    [apply N.le_refl|apply N.le_max_r].
Qed.

Theorem old_paths t value :
  current Exact Corrected t value <= current Exact Conservative t value.
Proof.
  unfold current, initial, add, cap.
  apply N.add_le_mono_r. apply N.le_max_r.
Qed.

Theorem residence_overflow model top how t value :
  let p := Finite top how in
  Npos top < initial p model t value + residence p t ->
  current p model t value = substitute top how.
Proof. intros p H. exact (overflow_value _ _ _ H). Qed.

(** The pre-existing cache computation is the conservative choice when
    incoming Age has been converted by Cache.age_value. *)
Definition stored_times c instant st :=
  Times (N.of_nat (s_req_time st)) (N.of_nat (s_resp_time st))
    (N.of_nat (date_value c st)) (N.of_nat instant).

Theorem legacy_current c instant st :
  current Exact Conservative (stored_times c instant st) (N.of_nat (age_value (s_resp st))) =
  N.of_nat (current_age c instant st).
Proof.
  unfold current_age, corrected_initial_age.
  rewrite !Nat2N.inj_add, Nat2N.inj_max, Nat2N.inj_add, !Nat2N.inj_sub. reflexivity.
Qed.

(** Replace every prior instance when serving without validation.
    [wire] is a decimal rendering specification. *)
Definition wire n := dec (N.to_nat n).
Definition emit n fs := filter (not_named s_age) fs ++ [(s_Age,wire n)].

Theorem one_age n fs : field_values s_age (emit n fs) = [wire n].
Proof. unfold emit. rewrite Cache.field_values_app, field_values_drop_same. reflexivity. Qed.

Theorem emitted_digits n : matches content_length (wire n).
Proof. apply dec_ok. Qed.

Theorem round_trip p n : parse p (wire n) = Some (cap p n).
Proof.
  unfold wire. rewrite parse_exact, read_pos_end, N2Nat.id. reflexivity.
Qed.

Theorem legacy_emit c instant st :
  emit (N.of_nat (current_age c instant st)) (drop_named (nc_drop c st) (s_resp st)) =
  serve_fields c instant st.
Proof. unfold emit, wire. rewrite Nat2N.id. reflexivity. Qed.

(** Provenance conveyed by an Age field. Absence does not imply contact
    with the origin, e.g., a downstream cache can see a legacy response. *)
Definition provenance fs (generated_or_validated_here : Prop) :=
  field_values s_age fs <> [] -> ~ generated_or_validated_here.

Theorem presence_excludes_origin fs v vs origin :
  provenance fs origin -> field_values s_age fs = v :: vs -> ~ origin.
Proof. intros P E. apply P. rewrite E. discriminate. Qed.

Theorem absence_ambiguous fs :
  field_values s_age fs = [] -> provenance fs True /\ provenance fs False.
Proof. intros E. unfold provenance. rewrite E. tauto. Qed.

Theorem cap_stable p x : cap p (cap p x) = cap p x.
Proof.
  destruct p as [|top how]; [reflexivity|].
  destruct (N.ltb_spec (Npos top) x) as [O|F].
  - rewrite (overflow_value top how x O). destruct how.
    + unfold cap, substitute. destruct (Npos top <? marker); reflexivity.
    + apply in_word. apply N.le_refl.
  - rewrite (in_word top how x F). apply in_word. exact F.
Qed.

Theorem selected_bounded p v :
  cap p (read_member p v) = read_member p v.
Proof.
  unfold read_member, parse.
  destruct (read_digits v) as [[|b tail] [|x xs]]; try apply cap_stable;
    destruct p; reflexivity.
Qed.
