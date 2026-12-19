(** * ngx_http_alloc_large_header_buffer, block 1: post-crlf.

    [if (request_line && r->state == 0) { r->header_in->pos = r->header_in->last
    = r->header_in->start; return NGX_OK; }] *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer Verif_alloc_large_defs
  Verif_alloc_large_lib.

Lemma blk_crlf {Espec : OracleKind} (w : W) (MORE : statement) :
  pre_ok w ->
  (crlf_ok w -> semax Delta_f (S0 w) MORE (RETA w)) ->
  semax Delta_f (S0 w) (cut 1 body MORE) (RETA w).
Proof.
  intros Hw HK. open_w w. open_pre Hw. open_block.
  rewrite req_split, buf_split. unfold vl in *. rewrite Hpos. Intros.
  forward_if (temp _t'1 (Val.of_bool (andb (negb (rl =? 0)) (st =? 0)))).
  { forward. forward. entailer!. rewrite cmpu_eq0 by lia.
    destruct (Z.eqb_spec rl 0); [contradiction|reflexivity]. }
  { forward. entailer!. repr0; reflexivity. }
  forward_if.
  { (* post-crlf *)
    typed_bool. apply andb_true_iff in Eb. destruct Eb as [E1 E2].
    apply negb_true_iff, Z.eqb_neq in E1. apply Z.eqb_eq in E2. subst st.
    do 8 forward.
    sep_apply (buf_join ho hs hs hs hend hb).
    sep_apply (req_join c hplen hcp hb 0 (orig ov) r).
    forward.
    Exists 0%Z (@nil bool). rewrite app_nil_r. unfold final.
    destruct (Z.eqb_spec rl 0); [contradiction|]. simpl.
    entailer!. }
  assert (Enc : andb (negb (rl =? 0)) (st =? 0) = false).
  { destruct (Z.eqb_spec rl 0), (Z.eqb_spec st 0); simpl; auto. subst st.
    match goal with H : typed_false _ _ |- _ =>
      unfold typed_false in H; simpl in H; discriminate end. }
  match goal with H : typed_false _ _ |- _ => clear H end.
  sep_apply (buf_join ho (offset_val P hs) (o_last ho) hs hend hb).
  sep_apply (req_join c hplen hcp hb st (orig ov) r).
  eapply semax_pre; [| apply HK; auto].
  rewrite <- Hpos, setpl_same. entailer!.
Qed.
