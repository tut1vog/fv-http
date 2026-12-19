(** * ngx_http_alloc_large_header_buffer, block 9: [r->header_in = b;
    return NGX_OK;] after the copy (post-copy, post-relocate). *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer Verif_alloc_large_defs
  Verif_alloc_large_lib.

Lemma blk_fin {Espec : OracleKind} (w : W) (tk : fre) (la : list bool) :
  pre_ok w -> head_ok w -> taken w tk la -> w_st w <> 0 -> w_P w - w_O w <= fr_len tk ->
  semax Delta_f
    (S4 w tk la (copied_o w tk) (copied_bytes w tk)
        (reloc_code (w_rl w) (w_O w) (fr_s tk) (w_hs w) (w_f w) (w_ov w)))
    (tail 16 body) (RETA w).
Proof.
  intros Hw Hh Htk Nst HL.
  assert (HO' : 0 <= w_O w <= w_P w) by (unfold pre_ok in Hw; tauto).
  pose proof (final_copy w tk la HO' Hh Htk Nst HL) as FC.
  pose proof (live_fields w tk la Hw Hh Htk Nst HL) as LF.
  open_w w. open_pre Hw. open_block.
  destruct tk as [cl b nx bo bs BL bbytes].
  cbn [fr_cl fr_b fr_next fr_o fr_s fr_len fr_bytes] in *.
  destruct Htk as (Pbs & HBL & Hbb & Hcase).
  assert_PROP (isptr hs) as Phs by entailer!.
  destruct (LF Phs) as (_ & Eold & Hnest & _).
  rewrite req_split. unfold vl in *. Intros.
  set (HB := data_at Tsh tbuf _ hb). set (TB := data_at Tsh tbuf _ b).
  forward.
  sep_apply (req_join c hplen hcp b st (reloc_code rl O bs hs f ov) r). subst HB TB.
  rewrite (req_at_ext c hplen hcp b st _ _
             (reloc_code_fields rl O bs hs f ov Pbs Eold Hnest)).
  sep_apply FC.
  forward. Exists 0%Z la. unfold cfg_at. entailer!.
Qed.
