(** * ngx_http_alloc_large_header_buffer, block 7: post-copy.

    [new = b->start;
     ngx_memcpy(new, old, r->header_in->pos - old);
     b->pos = new + (r->header_in->pos - old);
     b->last = new + (r->header_in->pos - old);] *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer Verif_alloc_large_defs
  Verif_alloc_large_lib.

Ltac fwd2 := forward; try solve [entailer!; try apply prop_right; first [sb | split; sb]].

Lemma blk_copy {Espec : OracleKind} (w : W) (tk : fre) (la : list bool) (MORE : statement) :
  pre_ok w -> taken w tk la -> w_st w <> 0 -> w_P w - w_O w <= fr_len tk ->
  semax Delta_f (S4 w tk la (copied_o w tk) (copied_bytes w tk) (orig (w_ov w)))
    MORE (RETA w) ->
  semax Delta_f (S3 w tk la) (cut 4 (tail 11 body) MORE) (RETA w).
Proof.
  intros Hw Htk Nst HLB HK.
  open_w w. open_pre Hw. open_block.
  destruct tk as [cl b nx bo bs BL bbytes].
  cbn [fr_cl fr_b fr_next fr_o fr_s fr_len fr_bytes] in *.
  destruct Htk as (Pbs & HBL & Hbb & Hcase).
  rewrite req_split, !buf_split. unfold vl in *. rewrite Hpos. Intros.
  set (RP := req_ptrs r _). set (HR := buf_rest ho hb). set (TR := buf_rest bo b).
  assert_PROP (isptr hs /\ field_compatible (tarray tuchar P) [] hs) as PP by entailer!.
  destruct PP as [Phs Fhs].
  forward; forward; forward.
  rewrite (hdr_split shb P O hbytes hs) by auto. Intros.
  forward_call (Tsh, bs, BL, bbytes, shb, offset_val O hs, sublist O P hbytes, P - O).
  all: try solve [entailer!; try apply prop_right; first [sb | split; sb]].
  all: try solve [entailer!; rewrite ?sub_pp_off by auto; auto].
  all: try solve [repeat split; auto; try lia; rewrite Zlength_sublist; lia].
  sep_apply (hdr_join shb P O hbytes hs HO Hlen Fhs).
  fwd2; fwd2; fwd2.
  fwd2; fwd2; fwd2.
  rewrite ?reloc_val by auto.
  subst RP HR TR.
  sep_apply (buf_join ho (offset_val P hs) (o_last ho) hs hend hb).
  sep_apply (buf_join bo (offset_val (P - O) bs) (offset_val (P - O) bs) bs (offset_val BL bs) b).
  sep_apply (req_join c hplen hcp hb st (orig ov) r).
  rewrite <- Hpos, setpl_same.
  eapply semax_pre; [| apply HK].
  entailer!.
Qed.
