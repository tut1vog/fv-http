(** * Grammar facts decided by computation. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec.
Import ListNotations.

Definition not_sp_htab (b : byte) : bool := negb (is_sp_htab b).
Definition not_colon (b : byte) : bool := negb (byte_eqb b COLON).
Definition not_hexdig (b : byte) : bool := negb (is_hexdig b).
Definition is_zero (b : byte) : bool := byte_eqb b x30.

Lemma token_not_lws : alpha_ok not_lws token = true. Proof. vm_compute. reflexivity. Qed.
Lemma target_not_lws : alpha_ok not_lws request_target = true. Proof. vm_compute. reflexivity. Qed.
Lemma version_not_lws : alpha_ok not_lws HTTP_version = true. Proof. vm_compute. reflexivity. Qed.
Lemma token_not_sp_htab : alpha_ok not_sp_htab token = true. Proof. vm_compute. reflexivity. Qed.
Lemma token_not_colon : alpha_ok not_colon token = true. Proof. vm_compute. reflexivity. Qed.
Lemma zeros_hexdig : alpha_ok is_hexdig zeros = true. Proof. vm_compute. reflexivity. Qed.
Lemma zeros_zero : alpha_ok is_zero zeros = true. Proof. vm_compute. reflexivity. Qed.
Lemma chunk_ext_first : first_ok not_hexdig chunk_ext = true. Proof. vm_compute. reflexivity. Qed.
Lemma lenient_ws_cc : charclass lenient_ws = true. Proof. reflexivity. Qed.
Lemma hexdig_cc : charclass HEXDIG = true. Proof. reflexivity. Qed.
Lemma token_nn : nullable token = false. Proof. reflexivity. Qed.
Lemma target_nn : nullable request_target = false. Proof. reflexivity. Qed.
Lemma version_nn : nullable HTTP_version = false. Proof. reflexivity. Qed.
Lemma zeros_nn : nullable zeros = false. Proof. reflexivity. Qed.
Lemma chunk_size_nn : nullable chunk_size = false. Proof. reflexivity. Qed.

Lemma not_nullable_nonempty r w : nullable r = false -> matches r w -> w <> [].
Proof. intros Hn Hm ->. apply nullable_complete in Hm. congruence. Qed.

Lemma alpha_first P r b w : alpha_ok P r = true -> matches r (b :: w) -> P b = true.
Proof. intros Ha Hm. pose proof (alpha_ok_sound _ _ _ Ha Hm) as H. inversion H; auto. Qed.

(** Field values in the strict grammar carry no CTL octet, so they pass
    [conn_noctl] (validation V11). *)
Lemma noctl_flr : alpha_ok no_ctl field_line_rest = true. Proof. vm_compute. reflexivity. Qed.

Lemma conn_noctl_of (fs : list field) :
  Forall (fun f => matches field_line_rest (snd f)) fs -> conn_noctl fs = true.
Proof.
  intros H. unfold conn_noctl, field_values. apply forallb_forall. intros v Hv.
  apply in_map_iff in Hv as (f & <- & Hf). apply filter_In in Hf as [Hf _].
  apply forallb_forall. intros b Hb. rewrite Forall_forall in H.
  pose proof (alpha_ok_sound _ _ _ noctl_flr (H f Hf)) as A. rewrite Forall_forall in A. exact (A b Hb).
Qed.
