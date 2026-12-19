(** * VST proof of ngx_http_alloc_large_header_buffer (nginx-1.31.10), part 3:
    the function meets its contract.

    The body is the sequence of the blocks proved in
      Verif_alloc_large_crlf.v      post-crlf
      Verif_alloc_large_old.v       old
      Verif_alloc_large_head.v      cscf, post-too-long, hc
      Verif_alloc_large_take.v      the buffer from hc->free, or a new one:
      Verif_alloc_large_new.v         post-limit, ngx_create_temp_buf fails
      Verif_alloc_large_new_link.v    ngx_alloc_chain_link fails
      Verif_alloc_large_link.v      post-busy, post-state-zero
      Verif_alloc_large_fit.v       post-memory (the buffer is too small)
      Verif_alloc_large_copy.v      post-copy
      Verif_alloc_large_reloc.v     post-relocate (the block is in
                                    Verif_alloc_large_relocs.v, each
                                    relocation in
                                    Verif_alloc_large_reloc_{a,b,c}.v)
      Verif_alloc_large_fin.v       the final return
    each a [semax] lemma in continuation style (Verif_alloc_large_lib.v):
    the rest of the function is a hypothesis of the block. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer Verif_alloc_large_defs
  Verif_alloc_large_lib Verif_alloc_large_crlf Verif_alloc_large_old Verif_alloc_large_head
  Verif_alloc_large_take Verif_alloc_large_link Verif_alloc_large_fit Verif_alloc_large_copy
  Verif_alloc_large_reloc Verif_alloc_large_fin.

Lemma body_alloc_large :
  semax_body Vprog Gprog f_ngx_http_alloc_large_header_buffer alloc_large_spec.
Proof.
  start_function.
  set (w := Wk shb shc gv r rl st c (Znth 16 ov) hcp hb ho hs hend P O hbytes f ov busy nbusy fr
               g l).
  assert (Hw : pre_ok w)
    by (unfold pre_ok; subst w; w_simpl; repeat (first [assumption | apply conj])).
  subst POSTCONDITION MORE_COMMANDS. unfold abbreviate.
  apply (blk_crlf w (tail 1 body) Hw). intros Hcr.
  apply (blk_old w (tail 2 body) Hw Hcr).
  apply (blk_head w (tail 5 body) Hw Hcr). intros Hh.
  apply (blk_take w (tail 6 body) Hw Hh). intros tk la Htk.
  apply (blk_link w tk la (tail 10 body) Hw Hh Htk). intros Nst.
  apply (blk_fit w tk la (tail 11 body) Hw Hh Htk Nst). intros HL.
  apply (blk_copy w tk la (tail 15 body) Hw Htk Nst HL).
  apply (blk_reloc w tk la _ _ (tail 16 body) Hw Hh Htk Nst HL).
  apply (blk_fin w tk la Hw Hh Htk Nst HL).
Qed.
