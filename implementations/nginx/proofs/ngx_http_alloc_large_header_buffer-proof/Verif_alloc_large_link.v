(** * ngx_http_alloc_large_header_buffer, block 5: the link goes on
    [hc->busy] (post-busy); post-state-zero.

    [cl->next = hc->busy; hc->busy = cl; hc->nbusy++;
     if (r->state == 0) { r->header_in = b; return NGX_OK; }] *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer Verif_alloc_large_defs
  Verif_alloc_large_lib.

Lemma blk_link {Espec : OracleKind} (w : W) (tk : fre) (la : list bool) (MORE : statement) :
  pre_ok w -> head_ok w -> taken w tk la ->
  (w_st w <> 0 -> semax Delta_f (S3 w tk la) MORE (RETA w)) ->
  semax Delta_f (S2 w tk la) (cut 4 (tail 6 body) MORE) (RETA w).
Proof.
  intros Hw Hh Htk HK.
  pose proof (final_zero w tk la Hh Htk) as FZ.
  open_w w. open_pre Hw. destruct Hh as [Enc Eb]. open_block.
  destruct tk as [cl b nx bo bs BL bbytes].
  cbn [fr_cl fr_b fr_next fr_o fr_s fr_len fr_bytes] in *.
  destruct Htk as (Pbs & HBL & Hbb & Hcase).
  rewrite req_split. unfold vl in *. Intros.
  set (HB := data_at Tsh tbuf _ hb). set (TB := data_at Tsh tbuf _ b).
  forward; forward; forward; forward; forward.
  all: try solve [entailer!; rep_lia].
  rewrite add64_repr. change (Int.signed (Int.repr 1)) with 1.
  forward.
  forward_if.
  { (* post-state-zero *)
    repr0.
    forward.
    sep_apply (req_join c hplen hcp b 0 (orig ov) r). subst HB TB.
    sep_apply (FZ eq_refl).
    forward. Exists 0%Z la. unfold cfg_at. entailer!. }
  assert (Nst : st <> 0).
  { intro E; subst st. match goal with H : Int64.repr 0 <> _ |- _ => apply H; reflexivity end. }
  sep_apply (req_join c hplen hcp hb st (orig ov) r). subst HB TB.
  replace (orig ov (old_ix rl)) with (offset_val O hs)
    by (rewrite orig_old, (Hold Nst); reflexivity).
  eapply semax_pre; [| apply HK; auto].
  entailer!.
Qed.
