(** * ngx_http_process_request_headers: the parser and its result

    [cscf = ...; rc = ngx_http_parse_header_line(r, r->header_in,
    cscf->underscores_in_headers);] then the four results: NGX_OK
    ([Verif_prh_ok.v]), NGX_HTTP_PARSE_HEADER_DONE, NGX_AGAIN and
    NGX_HTTP_PARSE_INVALID_HEADER. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs PrhInv
  PrhMem PrhLemmas PrhStale PrhMemB PrhB Verif_prh_ok Verif_prh_bd Verif_prh_bi PrhHinv.
From NginxFV Require Verif_header.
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


Section B.
Context {Espec : OracleKind}.
Variables (P : rp) (G : gl) (S0 : rs) (l : list ev) (g : gname).
Local Notation Delta0 := (func_tycontext f_ngx_http_process_request_headers Vprog (Gprog P) nil).
Hypothesis Gok : g_ok G.

Lemma add_vp_null R : R |-- R * valid_pointer nullval.
Proof. rewrite <- (sepcon_emp R) at 1. apply sepcon_derives; [auto | apply valid_pointer_null]. Qed.

Lemma b_again its S a e1 S2 k m1 R :
  chain G S0 true its (RNext a S) ->
  (if a then pa G S e1 (inr S2) else e1 = [] /\ S2 = S) ->
  sinv S2 -> cf_ok G (s_cf S2) -> 0 < b_last (s_buf S2) -> parse_of S2 = OAgain m1 ->
  stale_ok G S2 -> hinv S2 ->
  semax Delta0 (PRE_R P G l g its S2 e1 (OAgain m1) k) ifs
    (loop1_ret_assert (INV P G S0 l g 0) (overridePost (BRK P G S0 l g 0) R)).
Proof.
  intros Hch Ha Hs2 Hcf Hl2 Eo Hst2 Hh2.
  pose proof (hinv_again S2 m1 Hh2) as Hh3.
  destruct R as [Rn Rb Rc Rr]. unfold overridePost, loop1_ret_assert.
  unfold PRE_R, ifs. abbreviate_semax. cbn [after ret_code].
  skip_if. skip_if.
  forward_if; [| exfalso; match goal with H : Int64.repr _ <> _ |- _ => apply H; reflexivity end].
  forward.
  destruct (sinv_again S2 m1 Hs2 Hl2 Eo) as [Hs3 Hl3].
  pose proof (stale_again G S2 m1 Hs2 Eo Hst2) as Hst3.
  destruct (chain_b_end G S0 its S a e1 S2 [] None (RNext true (again_state S2 m1))) as [Hc He]; auto.
  { apply PB_again; auto. }
  unfold INV, loc, FRAME. simpl app.
  Exists (its ++ [IT S a e1 (Some S2) [] None (RNext true (again_state S2 m1))]) (again_state S2 m1) true k.
  rewrite He, app_nil_r.
  assert (Ecf3 : s_cf (again_state S2 m1) = s_cf S2) by reflexivity.
  rewrite Ecf3. entailer!.
Qed.

Lemma b_ok its S a e1 S2 k k1 m1 R :
  chain G S0 true its (RNext a S) ->
  (if a then pa G S e1 (inr S2) else e1 = [] /\ S2 = S) ->
  sinv S2 -> cf_ok G (s_cf S2) -> 0 < b_last (s_buf S2) -> parse_of S2 = ODone k1 m1 -> hinv S2 ->
  semax Delta0 (PRE_R P G l g its S2 e1 (ODone k1 m1) k) ifs
    (loop1_ret_assert (INV P G S0 l g 0) (overridePost (BRK P G S0 l g 0) R)).
Proof.
  intros Hch Ha Hs2 Hcf Hl2 Eo Hh2.
  destruct R as [Rn Rb Rc Rr]. unfold overridePost, loop1_ret_assert.
  unfold PRE_R, ifs. abbreviate_semax. cbn [after ret_code].
  forward_if (PROP (False) LOCAL () SEP ()).
  { eapply semax_pre; [| apply (ok_block P G S0 l g Gok its S a e1 S2 k1 m1 k _
                               {| RA_normal := Rn; RA_break := Rb; RA_continue := Rc; RA_return := Rr |}); auto].
    unfold PRE_OK. entailer!. }
  { exfalso. match goal with H : Int64.repr _ <> _ |- _ => apply H; reflexivity end. }
Qed.

Lemma part_b R :
  semax Delta0 (MIDA P G S0 l g 0) partB
    (loop1_ret_assert (INV P G S0 l g 0) (overridePost (BRK P G S0 l g 0) R)).
Proof.
  destruct Gok as (Rsh & Tne & WF & Tent & Hhh & Ci & Ci2 & Ci3 & FCm & Pr & Pc & Plg & Pmc & Ppool).
  unfold MIDA, loc, FRAME. simpl app.
  Intros its S a e1 S2 k. rename H into Hch, H0 into Ha, H1 into Hs2, H2 into Hcf, H3 into Hl2, H4 into Hst2, H5 into Hh2.
  destruct R as [Rn Rb Rc Rr]. unfold overridePost, loop1_ret_assert.
  unfold partB. abbreviate_semax.
  pose proof Hs2 as (Pb & Pbp & Hpos & Hlast & Hcap & Htl & _).
  pose proof Hcf as (Hci & Hcs & Hau & Hmx & Hig & Psc & Pcs & Hcin).
  sep_apply (req_to_parse P G S2 k Hs2). unfold parse_rep, rest_rep, srv_rep, srv1, frame_rep. Intros.
  fw. fw. forward.
  { entailer!. match goal with |- context [Znth ?i ?l] =>
      replace (Znth i l) with (c_cscf (s_cf S2)) by (symmetry; exact Hcs) end.
    apply isptr_is_pointer_or_null; auto. }
  match goal with |- context [Znth ?i ?l] =>
      replace (Znth i l) with (c_cscf (s_cf S2)) by (symmetry; exact Hcs) end.
  unfold cscf_val. fw. fw.
  rewrite <- (pre_of_eq S2 Hs2).
  pose proof (parse_pre S2 Hs2 Hl2) as (Hlc & Hh & Hi & Hn & Elc).
  (* [*r]'s and [*b]'s fields as the callee's unit has them *)
  assert_PROP (@field_compatible CompSpecs treq (DOT _main_conf) (g_r G)) as FCr0 by entailer!.
  assert (FCr : @field_compatible CompSpecs treq [] (g_r G))
    by (apply field_compatible_cons in FCr0; simpl in FCr0; tauto).
  assert_PROP (@field_compatible CompSpecs tbuf (DOT _pos) (b_ptr (s_buf S2))) as FCb0 by entailer!.
  assert (FCb : @field_compatible CompSpecs tbuf [] (b_ptr (s_buf S2)))
    by (apply field_compatible_cons in FCb0; simpl in FCb0; tauto).
  rewrite <- (req_at_cross _ _ _ _ _ _ _ _ FCr).
  rewrite (fx_pos _ _ FCb), (fx_last _ _ FCb).
  forward_call (Tsh, Tsh, Tsh, g_sh G, g_r G, b_ptr (s_buf S2), b_base (s_buf S2), b_bs (s_buf S2),
                b_pos (s_buf S2), c_au (s_cf S2), c_fx S2, st (s_m S2), hsh (s_m S2) mod 2 ^ 64,
                idx (s_m S2), c_lc (s_m S2), optz (hns (s_m S2)), g_gv G).
  { change (PH.f_up (c_fx S2)) with nullval. cancel. }
  change (PH.f_up (c_fx S2)) with nullval.
  destruct (parse_link S2 Hs2 Hl2) as (Erc & Erq & Epos & Ebuf & E1 & E2 & E3 & E4 & E5 & E6 & E7).
  rewrite (req_at_cross _ _ _ _ _ _ _ _ FCr).
  rewrite <- (fx_pos _ _ FCb), <- (fx_last _ _ FCb).
  fold (c_phl S2). unfold b_last in Epos. rewrite Erc, Erq, Epos.
  forward.
  assert (Hp3 : 0 <= b_pos (s_buf (after S2 (parse_of S2))) <= b_last (s_buf S2)).
  { destruct (parse_of S2) as [m1 | k1 m1 | k1 m1 | m1] eqn:Eo; cbn [after];
      unfold again_state, parsed, parsedH, parsedI; rsimpl; unfold set_pos; cbn [b_pos]; try lia.
    - destruct (done_facts S2 k1 m1 Hs2 Eo) as (a' & b & c & d & _ & _ & _ & _ & Q1 & Q2 & Q3 & Hk & _). lia.
    - destruct (hdone_facts S2 k1 m1 Hs2 Eo) as (a' & _ & Q1 & Hk). lia. }
  assert (E8 : s_h (after S2 (parse_of S2)) = s_h S2) by (destruct (parse_of S2); reflexivity).
  assert (E9 : s_ob (after S2 (parse_of S2)) = s_ob S2) by (destruct (parse_of S2); reflexivity).
  pose proof (parse_to_req P G S2 (after S2 (parse_of S2)) k Hs2 Ebuf Hp3 E1 E2 E3 E4 E5 E6 E7 E8 E9) as PT.
  unfold parse_rep, rest_rep in PT. rewrite Ebuf in PT.
  cbn [b_ptr b_base b_pos b_bs b_cap b_tl set_pos] in PT. unfold b_last in PT.
  sep_apply PT. clear PT.
  set (R := {| RA_normal := Rn; RA_break := Rb; RA_continue := Rc; RA_return := Rr |}).
  change (Rn) with (RA_normal R). change Rb with (RA_break R).
  change Rc with (RA_continue R). change Rr with (RA_return R).
  fold ifs.
  eapply semax_pre with (P' := PRE_R P G l g its S2 e1 (parse_of S2) k).
  { unfold PRE_R, frame_rep, srv_rep, srv1. entailer!. }
  unfold POSTCONDITION, abbreviate in *. subst Delta.
  destruct (parse_of S2) as [m1 | k1 m1 | k1 m1 | m1] eqn:Eo.
  - (* NGX_AGAIN *)
    exact (b_again its S a e1 S2 k m1 R Hch Ha Hs2 Hcf Hl2 Eo Hst2 Hh2).
  - (* NGX_OK *)
    exact (b_ok its S a e1 S2 k k1 m1 R Hch Ha Hs2 Hcf Hl2 Eo Hh2).
  - (* NGX_HTTP_PARSE_HEADER_DONE *)
    exact (b_hdone P G S0 l g Gok its S a e1 S2 k k1 m1 R Hch Ha Hs2 Hcf Eo).
  - (* NGX_HTTP_PARSE_INVALID_HEADER *)
    exact (b_inval P G S0 l g Gok its S a e1 S2 k m1 R Hch Ha Hs2 Hcf Eo).
Qed.

End B.
