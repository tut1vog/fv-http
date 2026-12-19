(** * ngx_http_alloc_large_header_buffer, block 6: post-memory (the buffer
    taken is too small).

    [if (r->header_in->pos - old > b->end - b->start) return NGX_ERROR;] *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer Verif_alloc_large_defs
  Verif_alloc_large_lib.

Lemma blk_fit {Espec : OracleKind} (w : W) (tk : fre) (la : list bool) (MORE : statement) :
  pre_ok w -> head_ok w -> taken w tk la -> w_st w <> 0 ->
  (w_P w - w_O w <= fr_len tk -> semax Delta_f (S3 w tk la) MORE (RETA w)) ->
  semax Delta_f (S3 w tk la) (cut 1 (tail 10 body) MORE) (RETA w).
Proof.
  intros Hw Hh Htk Nst HK.
  pose proof (final_small w tk la Hh Htk Nst) as FS.
  open_w w. open_pre Hw. destruct Hh as [Enc Eb]. open_block.
  destruct tk as [cl b nx bo bs BL bbytes].
  cbn [fr_cl fr_b fr_next fr_o fr_s fr_len fr_bytes] in *.
  destruct Htk as (Pbs & HBL & Hbb & Hcase).
  rewrite req_split, !buf_split. unfold vl in *. rewrite Hpos. Intros.
  set (RP := req_ptrs r _). set (HR := buf_rest ho hb). set (TR := buf_rest bo b).
  assert_PROP (isptr hs) as Phs by entailer!.
  forward; forward; forward; forward.
  forward_if.
  { entailer!. split; [apply sameblock_off | apply sameblock_off0]; auto. }
  { (* post-memory: the buffer taken is too small *)
    match goal with H : typed_true _ _ |- _ =>
      rewrite sub_pp_off, sub_pp_off0 in H by auto; simpl in H end.
    typed_bool.
    match goal with E : Int64.lt _ _ = true |- _ =>
      apply lt64 in E; [rename E into HLB | rep_lia | rep_lia] end.
    subst RP HR TR.
    sep_apply (buf_join ho (offset_val P hs) (o_last ho) hs hend hb).
    sep_apply (buf_join bo (o_pos bo) (o_last bo) bs (offset_val BL bs) b).
    sep_apply (req_join c hplen hcp hb st (orig ov) r).
    rewrite <- Hpos, !setpl_same.
    sep_apply (FS HLB).
    forward. Exists (-1) la. unfold cfg_at. entailer!. }
  match goal with H : typed_false _ _ |- _ =>
    rewrite sub_pp_off, sub_pp_off0 in H by auto; simpl in H end.
  typed_bool.
  match goal with E : Int64.lt _ _ = false |- _ =>
    apply nlt64 in E; [rename E into HLB | rep_lia | rep_lia] end.
  subst RP HR TR.
  sep_apply (buf_join ho (offset_val P hs) (o_last ho) hs hend hb).
  sep_apply (buf_join bo (o_pos bo) (o_last bo) bs (offset_val BL bs) b).
  sep_apply (req_join c hplen hcp hb st (orig ov) r).
  rewrite <- Hpos, !setpl_same.
  eapply semax_pre; [| apply HK; auto].
  entailer!.
Qed.
