(** * ngx_http_alloc_large_header_buffer: the contract's cases when
    [hc->free] is empty and no buffer is taken: post-limit, and the two
    allocation failures of post-memory. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer Verif_alloc_large_defs
  Verif_alloc_large_lib.

Section Cases.
Variable w : W.
Local Notation r := (w_r w).
Local Notation rl := (w_rl w).     Local Notation st := (w_st w).
Local Notation c := (w_c w).       Local Notation hplen := (w_hplen w).
Local Notation hcp := (w_hcp w).   Local Notation hb := (w_hb w).
Local Notation ho := (w_ho w).     Local Notation hs := (w_hs w).
Local Notation hend := (w_hend w). Local Notation P := (w_P w).
Local Notation O := (w_O w).       Local Notation hbytes := (w_hbytes w).
Local Notation f := (w_f w).       Local Notation ov := (w_ov w).
Local Notation busy := (w_busy w).
Local Notation nbusy := (w_nbusy w). Local Notation fr := (w_fr w).

(** The memory of the function as at entry, with [hc->free] empty. *)
Definition orig_sep : mpred :=
  (data_at Tsh treq (req_at c hplen hcp hb st (orig ov)) r *
   data_at Tsh tbuf (bufat ho hs hend) hb *
   data_at Tsh thc (busy, (vl nbusy, nullval)) hcp)%logic.

Local Notation FINAL ret la :=
  (final r rl st P O c hplen hcp hb ho hs hend hbytes f ov busy nbusy fr ret la).

(** post-limit. *)
Lemma final_limit :
  head_ok w -> fr_cl fr = nullval -> c_num c <= nbusy -> orig_sep |-- FINAL (-5) [].
Proof.
  intros [Enc Eb] Ef Hge. unfold crlf_ok in Enc.
  unfold final, orig_sep, free_at. cbv zeta. rewrite Enc, Eb, Ef.
  destruct (eq_dec nullval nullval); [|congruence]. simpl negb. cbv iota.
  rewrite (proj2 (Z.leb_le _ _) Hge). entailer!.
Qed.

(** post-memory: ngx_create_temp_buf returned NULL. *)
Lemma final_no_buf :
  head_ok w -> fr_cl fr = nullval -> nbusy < c_num c -> orig_sep |-- FINAL (-1) [false].
Proof.
  intros [Enc Eb] Ef Hlt. unfold crlf_ok in Enc.
  unfold final, orig_sep, free_at. cbv zeta. rewrite Enc, Eb, Ef.
  destruct (eq_dec nullval nullval); [|congruence]. simpl negb. cbv iota.
  rewrite (proj2 (Z.leb_gt _ _) Hlt). entailer!.
Qed.

(** post-memory: ngx_alloc_chain_link returned NULL; the new buffer stays
    allocated. *)
Lemma final_no_link (b s : val) :
  head_ok w -> fr_cl fr = nullval -> nbusy < c_num c ->
  (orig_sep *
   data_at Tsh tbuf (buf_v s s s (offset_val (c_size c) s)) b *
   data_at Tsh (tarray tuchar (c_size c)) (Zrepeat Vundef (c_size c)) s)%logic
  |-- FINAL (-1) [true; false].
Proof.
  intros [Enc Eb] Ef Hlt. unfold crlf_ok in Enc.
  unfold final, orig_sep, free_at. cbv zeta. rewrite Enc, Eb, Ef.
  destruct (eq_dec nullval nullval); [|congruence]. simpl negb. cbv iota.
  rewrite (proj2 (Z.leb_gt _ _) Hlt). Exists b s. entailer!.
Qed.

End Cases.
