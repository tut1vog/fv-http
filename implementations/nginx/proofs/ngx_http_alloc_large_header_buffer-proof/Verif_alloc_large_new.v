(** * ngx_http_alloc_large_header_buffer, block 4b: a new buffer
    (post-limit; ngx_create_temp_buf fails).

    [else if (hc->nbusy < cscf->large_client_header_buffers.num) {
         b = ngx_create_temp_buf(r->connection->pool, cscf->large_client_header_buffers.size);
         if (b == NULL) return NGX_ERROR;
         <the link, Verif_alloc_large_new_link.v>
     } else return NGX_DECLINED;] *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer Verif_alloc_large_defs
  Verif_alloc_large_lib Verif_alloc_large_new_cases.

Lemma blk_new {Espec : OracleKind} (w : W) (MORE : statement) :
  pre_ok w -> head_ok w -> fr_cl (w_fr w) = nullval ->
  (forall b bs, w_nbusy w < c_num (w_c w) ->
     semax Delta_f (S1b w b bs) (Ssequence s_new_link MORE) (RETA w)) ->
  semax Delta_f (S1 w) (Ssequence s_new MORE) (RETA w).
Proof.
  intros Hw Hh Ef HK.
  pose proof (final_limit w Hh Ef) as FLM.
  pose proof (final_no_buf w Hh Ef) as FNB.
  unfold orig_sep in FLM, FNB.
  open_w w. open_pre Hw. unfold s_new_link in HK. open_block.
  destruct fr as [fcl fb fnx fo fs fL fbytes].
  cbn [fr_cl fr_b fr_next fr_o fr_s fr_len fr_bytes] in *. subst fcl.
  rewrite req_split. unfold cfg_at, free_at, vl in *.
  cbn [fr_cl fr_b fr_next fr_o fr_s fr_len fr_bytes] in *.
  rewrite if_true by auto. Intros.
  set (HB := data_at Tsh tbuf _ hb).
  destruct Hcfg as (Hidx & Hcs & Hnum & Hsize & Hpool).
  forward; forward.
  forward_if.
  { assert (Hlt : nbusy < c_num c).
    { match goal with H : Int64.lt _ _ = true |- _ => apply lt64 in H; rep_lia end. }
    forward; forward; forward.
    forward_call (c_pool c, c_size c, g, l).
    Intros vret. destruct vret as [b bs]. simpl fst; simpl snd.
    forward.
    destruct (eq_dec b nullval) as [Eb0|Nb0].
    - forward_if; [|contradiction].
      sep_apply (req_join c hplen hcp hb st (orig ov) r). subst HB.
      sep_apply (FNB Hlt).
      forward. Exists (-1) [false]. unfold cfg_at. entailer!.
    - Intros. forward_if. { contradiction. }
      sep_apply (req_join c hplen hcp hb st (orig ov) r). subst HB.
      eapply semax_pre; [| apply (HK b bs Hlt)].
      entailer!. }
  { assert (Hge : c_num c <= nbusy).
    { match goal with H : Int64.lt _ _ = false |- _ => apply nlt64 in H; rep_lia end. }
    sep_apply (req_join c hplen hcp hb st (orig ov) r). subst HB.
    sep_apply (FLM Hge).
    forward. Exists (-5) (@nil bool). rewrite app_nil_r. unfold cfg_at. entailer!. }
Qed.
