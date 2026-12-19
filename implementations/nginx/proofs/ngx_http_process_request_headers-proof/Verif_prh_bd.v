(** * ngx_http_process_request_headers: NGX_HTTP_PARSE_HEADER_DONE

    [r->request_length += r->header_in->pos - r->header_name_start;
    r->http_state = NGX_HTTP_PROCESS_REQUEST_STATE;
    rc = ngx_http_process_request_header(r); if (rc != NGX_OK) break;
    ngx_http_process_request(r); break;] *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs PrhInv
  PrhMem PrhLemmas PrhB.
Local Open Scope logic.

Ltac change_compspecs_warning A cs cs' ::= idtac.
Ltac tcs := solve [entailer!; first [apply isptr_is_pointer_or_null; auto | auto]].
Ltac fw := forward; try tcs.
Ltac unf := unfold req_mem, req_fields, prefix_fields, buf_rep, buf_val.
Ltac skip_if :=
  match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
    forward_if (PROPx P (LOCALx Q (SEPx R))); [ discriminate | forward; entailer! | ] end.
Ltac rsimpl := cbn [s_buf s_m s_pf s_rl s_cnt s_ling s_hst s_lv s_cf s_els s_h s_ob set_h set_ob set_buf set_par set_rl
  set_cnt set_ling set_hst set_lv set_cf set_els] in *.

Section D.
Context {Espec : OracleKind}.
Variables (P : rp) (G : gl) (S0 : rs) (l : list ev) (g : gname).
Local Notation Delta0 := (func_tycontext f_ngx_http_process_request_headers Vprog (Gprog P) nil).
Hypothesis Gok : g_ok G.

Lemma b_hdone its S a e1 S2 k k1 m1 R :
  chain G S0 true its (RNext a S) ->
  (if a then pa G S e1 (inr S2) else e1 = [] /\ S2 = S) ->
  sinv S2 -> cf_ok G (s_cf S2) -> parse_of S2 = OHDone k1 m1 ->
  semax Delta0 (PRE_R P G l g its S2 e1 (OHDone k1 m1) k) ifs
    (loop1_ret_assert (INV P G S0 l g 0) (overridePost (BRK P G S0 l g 0) R)).
Proof.
  intros Hch Ha Hs2 Hcf Eo.
  destruct Gok as (Rsh & Tne & WF & Tent & Hhh & Ci & Ci2 & Ci3 & FCm & Pr & Pc & Plg & Pmc & Ppool).
  destruct R as [Rn Rb Rc Rr]. unfold overridePost, loop1_ret_assert.
  unfold PRE_R, ifs. abbreviate_semax. cbn [after ret_code].
  pose proof Hs2 as (Pb & Pbp & Hpos & Hlast & Hcap & Htl & _).
  skip_if.
  forward_if; [| exfalso; match goal with H : Int64.repr _ <> _ |- _ => apply H; reflexivity end].
  destruct (hdone_facts S2 k1 m1 Hs2 Eo) as (a0 & Ha0 & Hak & Hk).
  set (S3 := parsedH S2 k1 m1).
  set (S4 := set_hst (vi 2) (set_rl (s_rl S2 + (k1 + 1 - a0)) S3)).
  unf. Intros.
  assert_PROP (field_compatible (tarray tuchar (b_cap (s_buf S2))) [] (b_base (s_buf S2))) as FCb.
  { subst S3. unfold parsedH, set_pos; rsimpl; cbn [b_base b_cap] in *. entailer!. }
  subst S3. unfold parsedH, pf_after, opt_ptr', set_pos. rsimpl. cbn [p_hns b_pos b_ptr b_base b_cap b_bs b_tl] in *.
  rewrite Ha0.
  fw. fw. fw. fw. forward.
  { pose proof (rl_hdone S2 k1 m1 a0 Hs2 Eo Ha0) as Hrl.
    entailer!. rewrite (sub_buf (b_cap (s_buf S2))) by (auto; unfold b_last in *; lia). simpl.
    apply andp_right; apply prop_right; [| apply sameblock_offsets; auto].
    rewrite !Int64.signed_repr by rep_lia. rep_lia. }
  simpl force_val. rewrite (sub_buf (b_cap (s_buf S2))) by (auto; unfold b_last in *; lia). simpl force_val.
  rewrite add64_repr.
  forward.
  forward_call (G, S4, k, l ++ evs_of its ++ e1, g).
  { subst S4. unf. unfold parsedH, pf_after, opt_ptr', set_pos, set_hst, set_rl. rsimpl.
    cbn [p_hns b_pos b_ptr b_base b_cap b_bs b_tl] in *. rewrite Ha0. cancel. }
  Intros rc.
  assert (Erl : s_rl S4 = s_rl S2 + (k1 + 1 - line_start m1)) by (unfold line_start; rewrite Ha0; reflexivity).
  rewrite Erl.
  forward_if.
  { (* rc != NGX_OK *)
    assert (Hrc0 : rc <> 0) by (intro; subst; contradiction).
    destruct (Z.eqb_spec rc 0); [contradiction|]. Intros cv.
    forward.
    set (e2 := [EvProcHeader (s_rl S2 + (k1 + 1 - line_start m1)) rc]
              ++ (if rc =? 0 then [EvProcRequest] else [])).
    destruct (chain_b_end G S0 its S a e1 S2 e2 None RGone) as [Hc He]; auto.
    { apply PB_done; auto. }
    unfold BRK, FRAME, fin_rep, gone_rep.
    Exists (its ++ [IT S a e1 (Some S2) e2 None RGone]) RGone.
    rewrite He. subst e2. destruct (Z.eqb_spec rc 0); [contradiction|].
    rewrite app_nil_r, <- !app_assoc. simpl app.
    Exists cv (s_cf S2). unfold frame_rep, srv_rep, srv1. entailer!.
    }
  assert (Hrc0 : rc = 0).
  { match goal with H : Int64.repr rc = Int64.zero |- _ =>
      change Int64.zero with (Int64.repr 0) in H; apply repr_inj_signed64 in H; auto; rep_lia end. }
  subst rc. rewrite Z.eqb_refl. Intros ab. destruct ab as [S5 k5]. simpl fst in *; simpl snd in *.
  forward_call (G, S5, k5, (l ++ evs_of its ++ e1) ++ [EvProcHeader (s_rl S2 + (k1 + 1 - line_start m1)) 0], g).
  Intros cv.
  forward.
  destruct (chain_b_end G S0 its S a e1 S2 ([EvProcHeader (s_rl S2 + (k1 + 1 - line_start m1)) 0]
            ++ (if 0 =? 0 then [EvProcRequest] else [])) None RGone) as [Hc He]; auto.
  { apply PB_done; auto. }
  unfold BRK, FRAME, fin_rep, gone_rep.
  Exists (its ++ [IT S a e1 (Some S2) ([EvProcHeader (s_rl S2 + (k1 + 1 - line_start m1)) 0] ++
            (if 0 =? 0 then [EvProcRequest] else [])) None RGone]) RGone.
  rewrite He. simpl app. rewrite <- !app_assoc. simpl app.
  Exists cv (s_cf S2). unfold frame_rep, srv_rep, srv1. entailer!.
Qed.

End D.
