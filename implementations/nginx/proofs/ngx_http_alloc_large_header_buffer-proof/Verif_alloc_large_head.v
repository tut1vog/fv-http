(** * ngx_http_alloc_large_header_buffer, block 3: [cscf],
    post-too-long and [hc].

    [cscf = ngx_http_get_module_srv_conf(r, ngx_http_core_module);
     if (r->state != 0 && (size_t) (r->header_in->pos - old) >= cscf->large_client_header_buffers.size)
         return NGX_DECLINED;
     hc = r->http_connection;] *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer Verif_alloc_large_defs
  Verif_alloc_large_lib.

Lemma blk_head {Espec : OracleKind} (w : W) (MORE : statement) :
  pre_ok w -> crlf_ok w ->
  (head_ok w -> semax Delta_f (S1 w) MORE (RETA w)) ->
  semax Delta_f (S0o w) (cut 3 (tail 2 body) MORE) (RETA w).
Proof.
  intros Hw Enc HK. open_w w. open_pre Hw. open_block.
  rewrite req_split, buf_split. unfold vl in *. rewrite Hpos. Intros.
  assert_PROP (isptr hs) as Phs by entailer!.
  rewrite (orig_old ov rl).
  unfold cfg_at, vl. Intros.
  destruct Hcfg as (Hidx & Hcs & Hnum & Hsize & Hpool).
  assert_PROP (isptr (c_cscf c)) as Pcs by entailer!.
  assert (Hcsp : is_pointer_or_null (Znth (c_idx c) (c_confs c)))
    by (rewrite Hcs; apply isptr_is_pointer_or_null; auto).
  forward. forward. fwd.
  match goal with |- context [@Znth ?A ?d (c_idx c) (c_confs c)] =>
    replace (@Znth A d (c_idx c) (c_confs c)) with (c_cscf c)
      by (rewrite <- Hcs; apply Znth_def_irrel; auto) end.
  forward.
  forward_if (temp _t'3 (Val.of_bool (andb (negb (st =? 0)) (c_size c <=? P - O)))).
  { assert (Hst : st <> 0) by (intro; subst; contradiction).
    rewrite (Hold Hst).
    forward. forward. forward. forward.
    { entailer!. apply prop_right. apply sameblock_off; auto. }
    entailer!.
    rewrite sub_pp_off by auto. simpl. unfold Int64.ltu.
    rewrite !Int64.unsigned_repr by rep_lia.
    destruct (Z.eqb_spec st 0); [contradiction|]. simpl.
    destruct (zlt (Zlength hbytes - O) (c_size c)), (Z.leb_spec (c_size c) (Zlength hbytes - O));
      try lia; reflexivity. }
  { forward. entailer!. repr0. reflexivity. }
  forward_if.
  { (* post-too-long *) typed_bool.
    sep_apply (buf_join ho (offset_val P hs) (o_last ho) hs hend hb).
    sep_apply (req_join c hplen hcp hb st (orig ov) r).
    forward. Exists (-5) (@nil bool). rewrite app_nil_r. unfold final.
    rewrite Enc, Eb. unfold cfg_at.
    rewrite <- Hpos, setpl_same. entailer!. }
  typed_bool.
  forward.
  sep_apply (buf_join ho (offset_val P hs) (o_last ho) hs hend hb).
  sep_apply (req_join c hplen hcp hb st (orig ov) r).
  rewrite <- (orig_old ov rl).
  eapply semax_pre; [| apply HK; auto].
  unfold cfg_at. rewrite <- Hpos, setpl_same. entailer!.
Qed.
