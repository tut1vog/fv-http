(** * Read-only globals: the character class table *)

From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Steps Run Ist.
Import ListNotations.
Local Open Scope Z_scope.

Definition init_bytes (d : init_data) : list Z :=
  match d with Init_int8 n => [Int.unsigned n] | Init_space k => repeat 0 (Z.to_nat k) | _ => [] end.
Definition cct : list Z := flat_map init_bytes (gvar_init v_http_char_classes).
Definition cc_mv : list memval := map (fun z => Byte (Byte.repr z)) cct.

(** The class of a byte, as [http_char_classes[(uint8_t)c]]. *)
Definition ccv (x : byte) : Z := nth (Z.to_nat (Byte.unsigned x)) cct 0.

Lemma ccv_range x : 0 <= ccv x <= 255.
Proof.
  pose proof (Byte.unsigned_range x) as R. change Byte.modulus with 256 in R.
  assert (H := zall_ok (fun u => (0 <=? nth (Z.to_nat u) cct 0) && (nth (Z.to_nat u) cct 0 <=? 255)) 256
                 ltac:(vm_compute; reflexivity) (Byte.unsigned x) R).
  cbv beta in H. unfold ccv. apply andb_true_iff in H. destruct H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

Lemma cc_nth x : nth_error cc_mv (Z.to_nat (Byte.unsigned x)) = Some (Byte (Byte.repr (ccv x))).
Proof.
  pose proof (Byte.unsigned_range x) as R. change Byte.modulus with 256 in R.
  assert (H := zall_ok (fun u => match nth_error cc_mv (Z.to_nat u) with
                               | Some (Byte y) => Byte.eq y (Byte.repr (nth (Z.to_nat u) cct 0))
                               | _ => false end) 256 ltac:(vm_compute; reflexivity) (Byte.unsigned x) R).
  cbv beta in H. unfold ccv.
  destruct (nth_error cc_mv (Z.to_nat (Byte.unsigned x))) as [[| y |]|]; try discriminate H.
  apply Byte.same_if_eq in H. rewrite H. reflexivity.
Qed.

Notation b_cc := 94%positive.
Lemma fs_cc : Genv.find_symbol ge _http_char_classes = Some b_cc.
Proof. vm_compute. reflexivity. Qed.

Lemma length_cc_mv : length cc_mv = 256%nat.
Proof. reflexivity. Qed.

Ltac zfacts ::=
  repeat match goal with
  | |- context [lcb ?x] =>
      lazymatch goal with
      | _ : 0 <= lcb x <= 255 |- _ => fail
      | _ => pose proof (lcb_range x)
      end
  | |- context [ccv ?x] =>
      lazymatch goal with
      | _ : 0 <= ccv x <= 255 |- _ => fail
      | _ => pose proof (ccv_range x)
      end
  end.

Ltac solve_nth ::=
  first [ apply nth_error_map_Byte; zrng | reflexivity | apply lc_nth | apply cc_nth ].
