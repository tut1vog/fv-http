(** * ngx_http_process_request_line, part: post-absolute-host (lines
    1178-1203), then post-next *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_lemmas Verif_process_line_parts Verif_process_line_parts2
  Verif_process_line_okdefs Verif_process_line_focus Verif_process_line_focus2
  Verif_process_line_hostdefs Verif_process_line_next
  Verif_process_line_host_ok Verif_process_line_host_err.

Set Printing Depth 300.
Section Host.
Context {Espec : OracleKind}.
Variable rec : list ev -> mpred.
Variable CONF : val -> globals -> mpred.
Variables (t : Z) (rd_msg rd_act : val) (F : fx) (S0 : xs) (mi : st) (gv : globals)
          (tr : list ev) (hp pp : val).
Local Notation Delta :=
  (func_tycontext f_ngx_http_process_request_line Vprog (Gprog rec CONF t rd_msg rd_act) nil).
Local Notation BRKA := (BRK rec CONF t rd_msg rd_act F S0 mi gv tr hp pp).

Lemma host_block S m ver Eacc X hv sb :
  (forall E fin, Host F gv S m ver E fin -> RUN t rd_msg rd_act F S0 mi gv (Eacc ++ E) fin) ->
  host_in S m -> isptr (x_st S) -> 0 < x_cap S <= Int64.max_signed ->
  p_ver (x_P S) = vl ver -> 0 <= ver <= Int64.max_unsigned ->
  (exists sl sd, l_srv (x_L S) = (vl sl, sd)) ->
  isptr (f_pool F) -> p_state (x_P S) = vl 0 -> 0 <= f_lvl F <= Int64.max_unsigned ->
  hdr_buf S sb -> len_ok S ->
  semax Delta
    (PROPx [] (LOCALx (LOCS F gv hp pp)
      (SEPx (rec (tr ++ Eacc) :: REQ F S :: junk X :: data_at Tsh t_str hv hp ::
             data_at Tsh tushort Vundef pp :: FR rec CONF F gv))))
    s_hn (BR FF BRKA).
Proof.
  intros K HI Hst Hcap Hver Hvr Hsrv Hpool Hst0 Hlvl Hbuf Hlen.
  unfold s_hn, LOCS, FR, BR, GLOB. simpl app. abbreviate_semax.
  destruct HI as [(Hm & Hhe) | (hs & he & sh & Hms & Hme & Hhs & Hhe & Hh1 & Hh2 & Hsh & Hsub)].
  - (* no host in the line *)
    rewrite (req_focus_host F S). Intros.
    rewrite Hhe. forward.
    forward_if (PROP () LOCAL (temp _r (f_r F); temp _c (f_c F); temp _rev (f_rev F);
                               lvar _port tushort pp; lvar _host t_str hp; gvars gv)
      SEP (rec (tr ++ Eacc); REQ F S; junk X; data_at Tsh t_str hv hp;
           data_at Tsh tushort Vundef pp; func_ptr' (recv_spec rec) (f_fp F); CONF (f_sc F) gv;
           fold_right_sepcon (GLOB gv))).
    + exfalso. exact H.
    + forward. rewrite (req_focus_host F S), Hhe. unfold GLOB. simpl fold_right_sepcon.
      entailer!!.
    + unfold GLOB. simpl fold_right_sepcon.
      eapply semax_pre; [|apply (next_block rec CONF t rd_msg rd_act F S0 mi gv tr hp pp F S ver Eacc hv Vundef X sb);
                          auto; intros E fin N; apply K; apply host_none; auto].
      unfold LOCS, FR, GLOB. simpl app. entailer!!.
  - rewrite (req_focus_host F S). Intros.
    rewrite Hhe. forward.
    forward_if (host_post rec CONF F gv tr hp pp S hs he sh Eacc X).
    { cts_test S he. }
    + rewrite Hhs. forward. forward. forward. { entailer!. apply prop_right. apply sameblock_off; auto. }
      forward. forward. forward.
      rewrite sub_pp_off by (auto; try lia; rep_lia).
      fold_focus req_focus_host F S ltac:(fun H => rewrite ?Hhs, ?Hhe in H).
      forward_call (F, S, hp, pp, hs, he, sh, Vundef).
      Intros q.
      assert_PROP (vh_ret (host_model (bytes sh)) 0 q = NGX_OK ->
                   isptr (snd (vh_host (host_model (bytes sh)) (he - hs) (offset_val hs (x_st S)) 0 q))) as Hqp.
      { sep_apply (vh_host_ptr (host_model (bytes sh)) sh (he - hs) (offset_val hs (x_st S)) q).
        { destruct (x_st S); try contradiction; auto. } entailer!. }
      sep_apply (vh_buf_junk (host_model (bytes sh)) sh q). forward.
      sep_apply (junk_merge X (vh_junk (host_model (bytes sh)) q)).
      destruct (vh_ret_cases (host_model (bytes sh)) q) as [Rok | [Rer | Rde]].
      * eapply semax_pre; [|apply (host_tail_ok rec CONF t rd_msg rd_act F S0 mi gv tr hp pp
                                     S m ver hs he sh q Eacc X K Hms Hme Hsub Rok (Hqp Rok) Hsrv)].
        unfold htail_pre, LOCS, FR, GLOB. simpl app. entailer!!.
      * eapply semax_pre; [|apply (host_tail_err rec CONF t rd_msg rd_act F S0 mi gv tr hp pp
                                     S m ver hs he sh q Eacc X K Hms Hme Hsub Rer)].
        unfold htail_pre, LOCS, FR, GLOB. simpl app. entailer!!.
      * eapply semax_pre; [|apply (host_tail_dec rec CONF t rd_msg rd_act F S0 mi gv tr hp pp
                                     S m ver hs he sh q Eacc X K Hms Hme Hsub Rde Hlvl)].
        unfold htail_pre, LOCS, FR, GLOB. simpl app. entailer!!.
    + exfalso. match goal with Hx : _ = nullval |- _ => destruct (x_st S); try contradiction; discriminate Hx end.
    + unfold host_post. Intros q rcv lv.
      destruct (vh_host_vl (host_model (bytes sh)) (he - hs) (offset_val hs (x_st S)) q)
        as (ha & hb & Ehv).
      eapply semax_pre; [|apply (next_block rec CONF t rd_msg rd_act F S0 mi gv tr hp pp
          (with_lvl F lv)
          (srv_set S (vh_host (host_model (bytes sh)) (he - hs) (offset_val hs (x_st S)) 0 q)
                     (vh_port (host_model (bytes sh)) 0 q Vundef)) ver
          (Eacc ++ [EvVS (vh_host (host_model (bytes sh)) (he - hs) (offset_val hs (x_st S)) 0 q) rcv])
          (vh_host (host_model (bytes sh)) (he - hs) (offset_val hs (x_st S)) 0 q)
          (vh_port (host_model (bytes sh)) 0 q Vundef)
          (X ++ vh_junk (host_model (bytes sh)) q) sb)].
      * unfold LOCS, FR, GLOB. simpl app. rewrite ?app_assoc.
        cbn [with_lvl f_r f_c f_rev f_fp f_sc]. entailer!!.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * reflexivity.
      * intros E fin N. apply Next_lvl in N. rewrite <- app_assoc. apply K. eapply host_ok; eauto.
      * exact Hver.
      * exact Hvr.
      * unfold srv_set, with_L; simpl. rewrite Ehv. eauto.
      * exact Hpool.
      * exact Hst0.
      * exact Hbuf.
      * exact Hlen.
Qed.

End Host.
