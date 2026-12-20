(** * ngx_http_alloc_large_header_buffer, block 4: the buffer is taken.

    [if (hc->free) { cl = hc->free; hc->free = cl->next; b = cl->buf; }
     else <a new buffer: Verif_alloc_large_new.v, Verif_alloc_large_new_link.v>] *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer Verif_alloc_large_defs
  Verif_alloc_large_lib Verif_alloc_large_new Verif_alloc_large_new_link.

#[local] Hint Resolve free_at_valid : valid_pointer.

Lemma blk_take {Espec : OracleKind} (w : W) (MORE : statement) :
  pre_ok w -> head_ok w ->
  (forall tk la, taken w tk la -> semax Delta_f (S2 w tk la) MORE (RETA w)) ->
  semax Delta_f (S1 w) (cut 1 (tail 5 body) MORE) (RETA w).
Proof.
  intros Hw Hh HK.
  assert (HN : fr_cl (w_fr w) = nullval ->
               semax Delta_f (S1 w) (Ssequence s_new MORE) (RETA w)).
  { intro Ef. apply (blk_new w MORE Hw Hh Ef). intros b bs Hlt.
    apply (blk_new_link w b bs MORE Hw Hh Ef Hlt HK). }
  open_w w. open_pre Hw. unfold s_new in HN. open_block.
  destruct fr as [fcl fb fnx fo fs fL fbytes]. unfold fre_ok in Hfr.
  cbn [fr_cl fr_b fr_next fr_o fr_s fr_len fr_bytes] in *.
  unfold vl in *.
  set (RQ := req_rep _ _ _ _ _ _ r). set (HB := data_at Tsh tbuf _ hb).
  assert_PROP (is_pointer_or_null fcl) as Pfr.
  { pose proof (free_at_ptr (Fr fcl fb fnx fo fs fL fbytes)) as FP. simpl in FP.
    go_lower. sep_apply FP. entailer!. }
  fwd.
  apply semax_if_seq.
  forward_if.
  { (* the buffer from hc->free *)
    assert (Nf : fcl <> nullval).
    { intro E; subst fcl. match goal with H : isptr nullval |- _ => inv H end. }
    unfold free_at, free_buf. cbn [fr_cl fr_b fr_next fr_o fr_s fr_len fr_bytes].
    rewrite if_false by auto. Intros.
    destruct (Hfr Nf) as (HfL & Hfb & Hfnx).
    forward; forward; forward; forward.
    assert_PROP (isptr fs) as Pfs by entailer!.
    pose proof (HK (Fr fcl fb fnx fo fs fL fbytes) []) as HK'.
    cbn [fr_cl fr_b fr_next fr_o fr_s fr_len fr_bytes] in HK'.
    subst RQ HB.
    eapply semax_pre; [| apply HK'].
    - rewrite if_false by auto. rewrite app_nil_r. entailer!.
    - split; [exact Pfs | split; [exact HfL | split; [exact Hfb | left; repeat split; auto]]]. }
  { (* a new buffer *)
    subst fcl. subst RQ HB.
    eapply semax_pre; [| apply HN; auto].
    entailer!. }
Qed.
