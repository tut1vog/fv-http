(** * IV93: octets and HAProxy's byte classes, by themselves

    The base of HAProxy's implementation semantics.  Nothing here, and
    nothing in this directory, loads the fv-http specification: the
    classes are those of the table [http_char_classes] (src/http.c) and of
    [hex2i] (include/haproxy/intops.h) of HAProxy 3.5.0, and
    [Verif/Classes.v] checks them against the C table on all 256 octets.
    That they are the classes of the hand-written models of [theories/] is
    a statement about the candidate: [bridge/IVHapCand.v]. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require Export Strings.Byte.
Import ListNotations.

Definition octs := list byte.
Definition oct_nat (b : byte) : nat := Byte.to_nat b.
Definition oct_eqb (a b : byte) : bool := Byte.eqb a b.

Lemma oct_nat_inj a b : oct_nat a = oct_nat b -> a = b.
Proof.
  unfold oct_nat. intros H. pose proof (Byte.of_to_nat a) as Ha. pose proof (Byte.of_to_nat b) as Hb.
  rewrite H in Ha. congruence.
Qed.

Lemma oct_eqb_eq a b : oct_eqb a b = true <-> a = b.
Proof. unfold oct_eqb. split; [apply Byte.byte_dec_bl | apply Byte.byte_dec_lb]. Qed.

Lemma oct_eqb_refl a : oct_eqb a a = true.
Proof. apply oct_eqb_eq. reflexivity. Qed.

Definition oCR : byte := x0d.
Definition oLF : byte := x0a.
Definition oCOMMA : byte := x2c.

Definition oct_in (lo hi : nat) (b : byte) : bool := (lo <=? oct_nat b) && (oct_nat b <=? hi).

(** [HTTP_IS_TOKEN], [HTTP_IS_SPHT], [HTTP_IS_LWS], [HTTP_IS_CTL] *)
Definition hc_tok (b : byte) : bool :=
  oct_in 33 33 b || oct_in 35 39 b || oct_in 42 43 b || oct_in 45 46 b || oct_in 48 57 b
  || oct_in 65 90 b || oct_in 94 122 b || oct_in 124 124 b || oct_in 126 126 b.
Definition hc_spht (b : byte) : bool := oct_eqb b x20 || oct_eqb b x09.
Definition hc_lws (b : byte) : bool := hc_spht b || oct_eqb b oCR || oct_eqb b oLF.
Definition hc_ctl (b : byte) : bool := (oct_nat b <? 32) || (oct_nat b =? 127).

(** [*n - '0' <= 9], unsigned *)
Definition hc_dig (b : byte) : bool := oct_in 48 57 b.
Definition hc_dval (b : byte) : N := N.of_nat (oct_nat b) - 48.

(** [hex2i]: [None] for its negative return *)
Definition hc_hexv (b : byte) : option N :=
  let n := oct_nat b in
  if oct_in 48 57 b then Some (N.of_nat (n - 48))
  else if oct_in 65 70 b then Some (N.of_nat (n - 55))
  else if oct_in 97 102 b then Some (N.of_nat (n - 87))
  else None.

Lemma hc_hexv_lt b d : hc_hexv b = Some d -> (d < 16)%N.
Proof. destruct b; vm_compute; intros H; first [discriminate H | injection H as <-; reflexivity]. Qed.

Lemma hc_dval_le b : hc_dig b = true -> (hc_dval b <= 9)%N.
Proof. destruct b; vm_compute; intros H; first [discriminate H | intros K; discriminate K]. Qed.

Lemma hc_tok_spht b : hc_tok b = true -> hc_spht b = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma hc_spht_tok b : hc_spht b = true -> hc_tok b = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma hc_dig_lws b : hc_dig b = true -> hc_lws b = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

(** The part of a buffer at [off], [len] octets long ([struct ist]). *)
Definition oslice (off len : nat) (x : octs) : octs := firstn len (skipn off x).

Lemma oslice_mid (p w r : octs) : oslice (length p) (length w) (p ++ w ++ r) = w.
Proof. unfold oslice. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O. apply app_nil_r. Qed.
