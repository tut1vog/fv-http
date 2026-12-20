(** * ngx_http_process_request_headers: NGX_HTTP_PARSE_INVALID_HEADER

    [ngx_log_error_sx(NGX_LOG_INFO, c->log, 0, ngx_fmt_invalid_x,
    r->header_end - r->header_name_start, r->header_name_start,
    *r->header_end); ngx_http_finalize_request(r, NGX_HTTP_BAD_REQUEST);
    break;] *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require Import VST.msl.iter_sepcon.
From NginxFV Require LogFmt.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs PrhInv PrhFmt
  PrhMem PrhLemmas PrhB.
Local Open Scope logic.

Ltac change_compspecs_warning A cs cs' ::= idtac.
Ltac tcs := solve [entailer!; first [apply isptr_is_pointer_or_null; auto | auto]].
Ltac fw := forward; try tcs.
Ltac unf := unfold req_mem, req_fields, pfx_fields, buf_rep.
Ltac skip_if :=
  match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
    forward_if (PROPx P (LOCALx Q (SEPx R))); [ discriminate | forward; entailer! | ] end.
Ltac rsimpl := cbn [s_buf s_m s_pf s_rl s_cnt s_ling s_hst s_lv s_cf s_els s_h s_ob set_h set_ob set_buf set_par set_rl
  set_cnt set_ling set_hst set_lv set_cf set_els] in *.

Section I.
Context {Espec : OracleKind}.
Variables (P : rp) (G : gl) (S0 : rs) (l : list ev) (g : gname).
Local Notation Delta0 := (func_tycontext f_ngx_http_process_request_headers Vprog (Gprog P) nil).
Hypothesis Gok : g_ok G.

Lemma b_inval its S a e1 S2 k m1 R :
  chain G S0 true its (RNext a S) ->
  (if a then pa G S e1 (inr S2) else e1 = [] /\ S2 = S) ->
  sinv S2 -> cf_ok G (s_cf S2) -> parse_of S2 = OInval m1 ->
  semax Delta0 (PRE_R P G l g its S2 e1 (OInval m1) k) ifs
    (loop1_ret_assert (INV P G S0 l g 0) (overridePost (BRK P G S0 l g 0) R)).
Proof.
  intros Hch Ha Hs2 Hcf Eo.
  destruct Gok as (Rsh & Tne & WF & Tent & Hhh & Ci & Ci2 & Ci3 & FCm & Pr & Pc & Plg & Pmc & Ppool).
  destruct R as [Rn Rb Rc Rr]. unfold overridePost, loop1_ret_assert.
  unfold PRE_R, ifs. abbreviate_semax. cbn [after ret_code].
  pose proof Hs2 as (Pb & Pbp & Hpos & Hlast & Hcap & Htl & _).
  destruct (inval_facts S2 m1 Hs2 Eo) as (a0 & d & Ha0 & Hd & Had & Hdl).
  skip_if. skip_if. skip_if.
  unf. Intros.
  assert_PROP (field_compatible (tarray tuchar (b_cap (s_buf S2))) [] (b_base (s_buf S2))) as FCb.
  { unfold parsedI; rsimpl. entailer!. }
  unfold parsedI, pf_after, opt_ptr'. rsimpl. cbn [p_hns p_hve] in *.
  rewrite Ha0, Hd.
  unfold conn_rep, conn_val. Intros rd rv pl er. fw. fw. fw. fw. fw.
  assert (Hdz : 0 <= d < Zlength (b_bs (s_buf S2))) by (unfold b_last in *; lia).
  assert_PROP (offset_val d (b_base (s_buf S2)) =
               field_address (tarray tuchar (b_cap (s_buf S2))) [ArraySubsc d] (b_base (s_buf S2))) as Ead.
  { entailer!. rewrite field_address_offset by (apply field_compatible_cons; simpl; split; [unfold b_last in *; lia | auto]).
    simpl. f_equal. lia. }
  forward.
  { entailer!. rewrite app_Znth1 by (rewrite Zlength_map; lia). rewrite Znth_map by lia.
    unfold Vubyte; simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
  rewrite app_Znth1 by (rewrite Zlength_map; lia). rewrite Znth_map by lia.
  set (x := Byte.unsigned (Znth d (b_bs (s_buf S2)))).
  assert (Hx : 0 <= x <= 255) by (subst x; rep_lia).
  sep_apply (frame_open P G _ngx_fmt_invalid_x fmt_invalid_x ltac:(fmt_in)).
  forward_call (LOG_INFO, g_lg G, 0, g_gv G _ngx_fmt_invalid_x, Ers, fmt_invalid_x, Tsh, b_base (s_buf S2),
                b_cap (s_buf S2), map Vubyte (b_bs (s_buf S2)) ++ b_tl (s_buf S2), a0, d - a0,
                sublist a0 d (b_bs (s_buf S2)), x, l ++ evs_of its ++ e1, g).
  { entailer!. apply sameblock_offsets; auto. }
  { entailer!. rewrite (sub_buf (b_cap (s_buf S2))) by (auto; unfold b_last in *; lia). reflexivity. }
  { cancel. }
  { unfold b_last in *. repeat split; auto; try rep_lia;
      try apply readable_Ers; try (left; reflexivity); try (right; left; reflexivity).
    - rewrite Zlength_app, Zlength_map; lia.
    - rewrite sublist_app1 by (rewrite ?Zlength_map; lia). rewrite sublist_map.
      replace (a0 + (d - a0)) with d by lia. reflexivity. }
  sep_apply (frame_close P G _ngx_fmt_invalid_x fmt_invalid_x ltac:(fmt_in)).
  set (lg1 := EvLog LOG_INFO (g_gv G _ngx_fmt_invalid_x) (LASX (sublist a0 d (b_bs (s_buf S2))) x)).
  forward_call (G, parsedI S2 m1, k, (g_r G, (rd, (rv, (g_lg G, (pl, (g_ct G, er)))))), 400, (l ++ evs_of its ++ e1) ++ [lg1], g,
                @nil val).
  { unf. unfold parsedI, pf_after, opt_ptr'. rsimpl. cbn [p_hns p_hve] in *. rewrite Ha0, Hd.
    unfold pend_rep, cv_recv; simpl iter_sepcon; cbn [fst snd]. cancel. }
  Intros cv.
  forward.
  set (e2 := [EvLog LOG_INFO (g_gv G _ngx_fmt_invalid_x)
                (LASX (sublist a0 d (b_bs (s_buf S2))) (Byte.unsigned (Znth d (b_bs (s_buf S2)))));
              EvFinalize 400]).
  destruct (chain_b_end G S0 its S a e1 S2 e2 None RGone) as [Hc He]; auto.
  { eapply PB_inval; eauto. }
  unfold BRK, FRAME, fin_rep, gone_rep.
  Exists (its ++ [IT S a e1 (Some S2) e2 None RGone]) RGone.
  rewrite He. subst e2 lg1 x. rewrite <- !app_assoc. simpl app.
  Exists cv (s_cf S2). unfold frame_rep. entailer!.
Qed.

End I.
