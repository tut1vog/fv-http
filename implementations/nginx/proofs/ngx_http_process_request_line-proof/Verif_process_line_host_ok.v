(** * ngx_http_process_request_line, part: post-absolute-host, a valid
    host (lines 1197-1202: ngx_http_set_virtual_server, then
    r->headers_in.server and r->port) *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_lemmas Verif_process_line_parts Verif_process_line_parts2
  Verif_process_line_hostdefs.

Set Printing Depth 300.
Section HostOk.
Context {Espec : OracleKind}.
Variable rec : list ev -> mpred.
Variable CONF : val -> globals -> mpred.
Variables (t : Z) (rd_msg rd_act : val) (F : fx) (S0 : xs) (mi : st) (gv : globals)
          (tr : list ev) (hp pp : val).
Local Notation Delta :=
  (func_tycontext f_ngx_http_process_request_line Vprog (Gprog rec CONF t rd_msg rd_act) nil).
Local Notation BRKA := (BRK rec CONF t rd_msg rd_act F S0 mi gv tr hp pp).

Lemma host_tail_ok S m ver hs he sh q Eacc X :
  (forall E fin, Host F gv S m ver E fin -> RUN t rd_msg rd_act F S0 mi gv (Eacc ++ E) fin) ->
  s_hs m = PAt hs -> s_he m = PAt he -> sublist hs he (q_cts (x_q S)) = map Vubyte sh ->
  vh_ret (host_model (bytes sh)) 0 q = NGX_OK ->
  isptr (snd (vh_host (host_model (bytes sh)) (he - hs) (offset_val hs (x_st S)) 0 q)) ->
  (exists sl sd, l_srv (x_L S) = (vl sl, sd)) ->
  semax Delta (htail_pre rec CONF F gv tr hp pp S hs he sh q Eacc X) s_htail
    (BR (host_post rec CONF F gv tr hp pp S hs he sh Eacc X) BRKA).
Proof.
  intros K Hms Hme Hsub Rok Hqp Hsrv.
  unfold s_htail, htail_pre, LOCS, FR, BR, GLOB. simpl app. abbreviate_semax.
  rewrite Rok. unfold NGX_OK.
  forward_if; [if_absurd|].
  forward_if; [if_absurd|].
  forward_call (F, S, hp, vh_host (host_model (bytes sh)) (he - hs) (offset_val hs (x_st S)) 0 q,
                false, X ++ vh_junk (host_model (bytes sh)) q, tr ++ Eacc, gv).
  Intros vret. destruct vret as [rcv lv]. cbn [fst snd] in *.
  destruct (Z.eq_dec rcv NGX_ERROR) as [Ve | Ve].
  - rewrite Ve. simpl (NGX_ERROR =? NGX_ERROR). unfold NGX_ERROR.
    forward_if; [|if_absurd].
    forward. unfold BRK.
    Exists (Eacc ++ [EvVS (vh_host (host_model (bytes sh)) (he - hs) (offset_val hs (x_st S)) 0 q) (-1)])
           (@None xs)
           (vh_host (host_model (bytes sh)) (he - hs) (offset_val hs (x_st S)) 0 q)
           (vh_port (host_model (bytes sh)) 0 q Vundef).
    unfold LOCS, FR, GLOB, fin_at; simpl app. rewrite <- !app_assoc. entailer!!.
    apply K. eapply host_vs_error; eauto.
  - rewrite (proj2 (Z.eqb_neq _ _) Ve).
    forward_if; [rc_absurd Ve|].
    Intros.
    destruct (vh_host_vl (host_model (bytes sh)) (he - hs) (offset_val hs (x_st S)) q)
      as (ha & hb & Ehv).
    destruct (vh_ok_port _ _ Rok) as (pn & Epn).
    rewrite Ehv in Hqp. simpl in Hqp.
    unfold REQ at 1, REQL at 1. simpl fold_right_sepcon.
    cbn [with_lvl f_r f_c f_rev f_lg f_pool f_fp f_lvl f_etmo]. Intros.
    rewrite Ehv, Epn. destruct Hsrv as (sl & sd & Hsrv). rewrite Hsrv.
    forward. forward. forward. forward. forward.
    { entailer!. match goal with Hx : tc_val' tushort (vi pn) |- _ => apply Hx; discriminate end. }
    assert_PROP (Int.unsigned (Int.repr pn) <= 65535) as Rpn.
    { entailer!; match goal with Hx : tc_val' tushort (vi pn) |- _ => apply Hx; discriminate end. }
    forward.
    rewrite zero_ext_inrange by (simpl; lia).
    unfold host_post. Exists q rcv lv. rewrite Ehv, Epn.
    unfold FR, GLOB; simpl app. entailer!!.
    rewrite <- app_assoc. req_unf.
    cbn [with_lvl f_r f_c f_rev f_lg f_pool f_fp f_lvl f_etmo]. cancel.
Qed.

End HostOk.
