(** * ngx_http_process_request_line: helpers for the alloc block and the loop *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_lemmas Verif_process_line_parts Verif_process_line_parts2.

Transparent denote_tc_test_eq.
Lemma tc_test_ptrs S i j : 0 <= i <= x_cap S -> 0 <= j <= x_cap S -> 0 < x_cap S -> isptr (x_st S) ->
  cts_at S * TT |-- denote_tc_test_eq (offset_val i (x_st S)) (offset_val j (x_st S)).
Proof.
  intros Hi Hj Hc Hb. pose proof (cts_weak S i Hi Hc) as Wi. pose proof (cts_weak S j Hj Hc) as Wj.
  apply (sepcon_weak_valid_pointer1 _ TT) in Wi. apply (sepcon_weak_valid_pointer1 _ TT) in Wj.
  destruct (x_st S) eqn:E; try contradiction. simpl. unfold test_eq_ptrs.
  simpl in Wi, Wj. unfold sameblock. simpl. destruct (peq b b); [|contradiction]. simpl. apply andp_right; auto.
Qed.
Opaque denote_tc_test_eq.

(** The offset of [offset_val k b] from [b], in a block of [n >= k] bytes. *)
Lemma off_of_offset b k n : isptr b -> 0 <= k <= n -> Ptrofs.unsigned (match b with Vptr _ o => o | _ => Ptrofs.zero end) + n < Ptrofs.modulus ->
  off_of b (offset_val k b) = k.
Proof.
  intros Hb Hk Hm. destruct b; try contradiction. simpl in *. unfold Ptrofs.add.
  rewrite (Ptrofs.unsigned_repr k) by rep_lia. rewrite Ptrofs.unsigned_repr by rep_lia. lia.
Qed.

Lemma AL_rv S rv S' : AL S rv S' -> rv = NGX_OK \/ rv = NGX_ERROR \/ rv = NGX_DECLINED.
Proof.
  intros (A0 & A1). destruct (eq_dec (p_state (x_P S)) (vl 0)) as [E | E].
  - destruct (A0 E) as [-> _]. auto.
  - destruct (A1 E) as [[-> _] | [[-> _] | [-> _]]]; auto.
Qed.
