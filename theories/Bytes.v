(** * Octet strings and small helpers shared by every layer.

    The spec works on [list byte] (RFC 9110 §2.1: HTTP messages are octet
    sequences).  Byte literals use the standard [Byte] constructor names,
    e.g. [x0d] is CR, [x0a] is LF. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require Export Strings.Byte.
Import ListNotations.

Definition bytes := list byte.

Definition CR : byte := x0d.
Definition LF : byte := x0a.
Definition SP : byte := x20.
Definition HTAB : byte := x09.
Definition COLON : byte := x3a.
Definition COMMA : byte := x2c.

Definition bnat (b : byte) : nat := Byte.to_nat b.

Lemma bnat_inj a b : bnat a = bnat b -> a = b.
Proof.
  unfold bnat. intros H. pose proof (Byte.of_to_nat a) as Ha. pose proof (Byte.of_to_nat b) as Hb.
  rewrite H in Ha. congruence.
Qed.

Definition byte_eqb (a b : byte) : bool := Byte.eqb a b.

Lemma byte_eqb_eq a b : byte_eqb a b = true <-> a = b.
Proof. unfold byte_eqb. split; [apply Byte.byte_dec_bl | apply Byte.byte_dec_lb]. Qed.

Fixpoint bytes_eqb (u v : bytes) : bool :=
  match u, v with
  | [], [] => true
  | a :: u', b :: v' => byte_eqb a b && bytes_eqb u' v'
  | _, _ => false
  end.

Lemma bytes_eqb_eq u v : bytes_eqb u v = true <-> u = v.
Proof.
  revert v; induction u as [|a u IH]; intros [|b v]; simpl; try (split; congruence).
  rewrite andb_true_iff, byte_eqb_eq, IH. split; [intros [-> ->]; reflexivity | intros H; inversion H; auto].
Qed.

(** SP or HTAB: the whitespace of OWS/RWS (RFC 9110 §5.6.3). *)
Definition is_sp_htab (b : byte) : bool := byte_eqb b SP || byte_eqb b HTAB.

(** ASCII lowercase, used for case-insensitive names (RFC 9110 §5.1, §7.3.1). *)
Definition lower_byte (b : byte) : byte :=
  let n := bnat b in
  if (65 <=? n) && (n <=? 90) then
    match Byte.of_nat (n + 32) with Some b' => b' | None => b end
  else b.

Definition lower (u : bytes) : bytes := map lower_byte u.

(** First LF splits a line off (RFC 9112 §2.2). *)
Fixpoint split_lf (x : bytes) : option (bytes * bytes) :=
  match x with
  | [] => None
  | b :: x' =>
      if byte_eqb b LF then Some ([], x')
      else match split_lf x' with
           | Some (r, z) => Some (b :: r, z)
           | None => None
           end
  end.

Lemma split_lf_spec x r z : split_lf x = Some (r, z) -> x = r ++ LF :: z /\ ~ In LF r.
Proof.
  revert r z; induction x as [|b x IH]; intros r z H; simpl in H; [discriminate|].
  destruct (byte_eqb b LF) eqn:E.
  - inversion H; subst. apply byte_eqb_eq in E; subst. split; auto.
  - destruct (split_lf x) as [[r' z']|] eqn:E2; [|discriminate].
    inversion H; subst. destruct (IH _ _ eq_refl) as [-> Hn]. split; [reflexivity|].
    simpl. intros [Hb|Hb]; [subst; rewrite (proj2 (byte_eqb_eq LF LF) eq_refl) in E; discriminate|auto].
Qed.

Lemma split_lf_app x y r z : split_lf x = Some (r, z) -> split_lf (x ++ y) = Some (r, z ++ y).
Proof.
  revert r z; induction x as [|b x IH]; intros r z H; simpl in *; [discriminate|].
  destruct (byte_eqb b LF); [inversion H; subst; reflexivity|].
  destruct (split_lf x) as [[r' z']|]; [|discriminate]. inversion H; subst.
  rewrite (IH _ _ eq_refl). reflexivity.
Qed.

Lemma split_lf_none_app x y r z :
  split_lf x = None -> split_lf (x ++ y) = Some (r, z) -> exists r2, r = x ++ r2 /\ split_lf y = Some (r2, z).
Proof.
  revert r z; induction x as [|b x IH]; intros r z H H2; simpl in *.
  - exists r. auto.
  - destruct (byte_eqb b LF); [discriminate|].
    assert (Hx : split_lf x = None) by (destruct (split_lf x) as [[]|]; [discriminate|reflexivity]).
    remember (split_lf (x ++ y)) as q eqn:E in H2.
    destruct q as [[r' z']|]; [|discriminate]. inversion H2; subst.
    destruct (IH _ _ Hx (eq_sym E)) as [r2 [-> Hy]]. exists r2. auto.
Qed.

Lemma split_lf_length x r z : split_lf x = Some (r, z) -> length z < length x.
Proof.
  intros H. apply split_lf_spec in H as [-> _]. rewrite length_app. simpl. lia.
Qed.

(** [r ++ [CR]] → [Some r]. *)
Definition strip_cr (raw : bytes) : option bytes :=
  match rev raw with
  | c :: r => if byte_eqb c CR then Some (rev r) else None
  | [] => None
  end.

(** Trimming OWS on both ends (RFC 9110 §5.5: field values exclude leading/trailing whitespace). *)
Fixpoint ltrim (u : bytes) : bytes :=
  match u with
  | b :: u' => if is_sp_htab b then ltrim u' else u
  | [] => []
  end.

Definition rtrim (u : bytes) : bytes := rev (ltrim (rev u)).

Definition trim (u : bytes) : bytes := rtrim (ltrim u).

(** Split on a separator byte. *)
Fixpoint split_on (sep : byte) (u : bytes) : list bytes :=
  match u with
  | [] => [[]]
  | b :: u' =>
      if byte_eqb b sep then [] :: split_on sep u'
      else match split_on sep u' with
           | w :: ws => (b :: w) :: ws
           | [] => [[b]]
           end
  end.

(** Split on commas that are outside quoted strings (RFC 9110 §5.6.1 lists,
    §5.6.4 quoted-string and quoted-pair).  [q]: inside a quoted string;
    [e]: the previous byte was a backslash inside one. *)
Definition cons_hd (b : byte) (l : list bytes) : list bytes :=
  match l with w :: ws => (b :: w) :: ws | [] => [[b]] end.

Fixpoint split_list_aux (q e : bool) (u : bytes) : list bytes :=
  match u with
  | [] => [[]]
  | b :: u' =>
      if q then
        if e then cons_hd b (split_list_aux true false u')
        else if byte_eqb b x5c then cons_hd b (split_list_aux true true u')
        else if byte_eqb b x22 then cons_hd b (split_list_aux false false u')
        else cons_hd b (split_list_aux true false u')
      else if byte_eqb b COMMA then [] :: split_list_aux false false u'
      else if byte_eqb b x22 then cons_hd b (split_list_aux true false u')
      else cons_hd b (split_list_aux false false u')
  end.

Definition split_list (u : bytes) : list bytes := split_list_aux false false u.

(** Split at the first occurrence of [sep]. *)
(** [sub_byte from to_]: replace each [from] by [to_] (used with [map]). *)
Definition sub_byte (from to_ : byte) (b : byte) : byte := if byte_eqb b from then to_ else b.

Fixpoint split_first (sep : byte) (u : bytes) : option (bytes * bytes) :=
  match u with
  | [] => None
  | b :: u' =>
      if byte_eqb b sep then Some ([], u')
      else match split_first sep u' with
           | Some (l, r) => Some (b :: l, r)
           | None => None
           end
  end.

Lemma split_first_spec sep u l r : split_first sep u = Some (l, r) -> u = l ++ sep :: r.
Proof.
  revert l r; induction u as [|b u IH]; intros l r H; simpl in H; [discriminate|].
  destruct (byte_eqb b sep) eqn:E.
  - inversion H; subst. apply byte_eqb_eq in E; subst. reflexivity.
  - destruct (split_first sep u) as [[l' r']|]; [|discriminate]. inversion H; subst.
    rewrite (IH _ _ eq_refl). reflexivity.
Qed.

Lemma split_first_app sep l r : ~ In sep l -> split_first sep (l ++ sep :: r) = Some (l, r).
Proof.
  induction l as [|b l IH]; intros Hn; simpl.
  - rewrite (proj2 (byte_eqb_eq sep sep) eq_refl). reflexivity.
  - destruct (byte_eqb b sep) eqn:E.
    + apply byte_eqb_eq in E; subst. exfalso. apply Hn. left; auto.
    + rewrite IH; auto. intros H; apply Hn; right; auto.
Qed.

(** Longest prefix whose bytes satisfy [p]. *)
Fixpoint span (p : byte -> bool) (u : bytes) : bytes * bytes :=
  match u with
  | b :: u' => if p b then let (l, r) := span p u' in (b :: l, r) else ([], u)
  | [] => ([], [])
  end.

Lemma span_app (p : byte -> bool) l r :
  Forall (fun b => p b = true) l ->
  (match r with [] => True | b :: _ => p b = false end) ->
  span p (l ++ r) = (l, r).
Proof.
  intros Hl Hr. induction Hl as [|b l Hb Hl IH]; simpl.
  - destruct r as [|b r]; simpl; [reflexivity|]. rewrite Hr. reflexivity.
  - rewrite Hb, IH. reflexivity.
Qed.

Lemma span_spec p u l r : span p u = (l, r) -> u = l ++ r.
Proof.
  revert l r; induction u as [|b u IH]; intros l r H; simpl in H.
  - inversion H; reflexivity.
  - destruct (p b); [|inversion H; reflexivity].
    destruct (span p u) as [l' r'] eqn:E. inversion H; subst. rewrite (IH _ _ eq_refl). reflexivity.
Qed.

Definition decimal_value (u : bytes) : nat :=
  fold_left (fun acc b => acc * 10 + (bnat b - 48)) u 0.

Definition hex_digit_value (b : byte) : nat :=
  let n := bnat b in
  if n <=? 57 then n - 48 else if n <=? 70 then n - 55 else n - 87.

Definition hex_value (u : bytes) : nat :=
  fold_left (fun acc b => acc * 16 + hex_digit_value b) u 0.

Lemma hex_value_zeros u : Forall (fun b => b = x30) u -> hex_value u = 0.
Proof.
  unfold hex_value. intros H. induction H as [|b u Hb H IH]; [reflexivity|].
  simpl. subst. exact IH.
Qed.
