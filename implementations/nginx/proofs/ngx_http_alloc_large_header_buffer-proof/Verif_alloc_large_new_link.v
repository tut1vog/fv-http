(** * ngx_http_alloc_large_header_buffer, block 4c: the link of a new
    buffer (ngx_alloc_chain_link fails).

    [cl = ngx_alloc_chain_link(r->connection->pool);
     if (cl == NULL) return NGX_ERROR;
     cl->buf = b;] *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer Verif_alloc_large_defs
  Verif_alloc_large_lib Verif_alloc_large_new_cases.

Lemma blk_new_link {Espec : OracleKind} (w : W) (b bs : val) (MORE : statement) :
  pre_ok w -> head_ok w -> fr_cl (w_fr w) = nullval -> w_nbusy w < c_num (w_c w) ->
  (forall tk la, taken w tk la -> semax Delta_f (S2 w tk la) MORE (RETA w)) ->
  semax Delta_f (S1b w b bs) (Ssequence s_new_link MORE) (RETA w).
Proof.
  intros Hw Hh Ef Hlt HK.
  pose proof (final_no_link w b bs Hh Ef Hlt) as FNL.
  unfold orig_sep in FNL.
  open_w w. open_pre Hw. open_block.
  destruct fr as [fcl fb fnx fo fs fL fbytes].
  cbn [fr_cl fr_b fr_next fr_o fr_s fr_len fr_bytes] in *. subst fcl.
  rewrite req_split. unfold cfg_at, vl in *. Intros.
  set (HB := data_at Tsh tbuf _ hb).
  destruct Hcfg as (Hidx & Hcs & Hnum & Hsize & Hpool).
  forward; forward.
  forward_call (c_pool c, g, l ++ [true]).
  Intros cl. forward.
  destruct (eq_dec cl nullval) as [Ec0|Nc0].
  - forward_if; [|contradiction].
    sep_apply (req_join c hplen hcp hb st (orig ov) r). subst HB.
    sep_apply FNL.
    forward. Exists (-1) [true; false]. unfold cfg_at. rewrite app_ass. entailer!.
    apply derives_refl.
  - forward_if. { contradiction. }
    forward.
    assert_PROP (isptr bs) as Pbs by entailer!.
    sep_apply (req_join c hplen hcp hb st (orig ov) r). subst HB.
    pose proof (HK (Fr cl b Vundef (Bo bs bs (Vlong (Int64.repr 0)) (Vlong (Int64.repr 0)) R0)
                       bs (c_size c) (Zrepeat Vundef (c_size c))) [true; true]) as HK'.
    cbn [fr_cl fr_b fr_next fr_o fr_s fr_len fr_bytes] in HK'.
    eapply semax_pre; [| apply HK'].
    + rewrite if_true by auto. rewrite app_ass. unfold bufat, R0.
      cbn [o_pos o_last o_fp o_fl o_R]. entailer!. apply derives_refl.
    + repeat split; auto; try lia.
      { rewrite Zlength_Zrepeat by lia. reflexivity. }
      right. repeat split; auto.
Qed.
