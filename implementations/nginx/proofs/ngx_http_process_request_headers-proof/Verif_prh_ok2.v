(** * ngx_http_process_request_headers, NGX_OK: count >= max_headers (494) and ngx_list_push (500 on NULL) *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require Import VST.msl.iter_sepcon.
From NginxFV Require LogFmt.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs PrhInv PrhFmt
  PrhMem PrhMemB PrhLemmas PrhHinv PrhB PrhOK Verif_prh_ok3.
Import VST.floyd.proofauto.
Local Open Scope logic.

Ltac change_compspecs_warning A cs cs' ::= idtac.
Ltac tcs := solve [entailer!; first [apply isptr_is_pointer_or_null; auto | auto]].
Ltac fw := forward; try tcs.
Ltac unf := unfold req_mem, req_fields, pfx_fields, buf_rep.
Ltac rsimpl := cbn [s_buf s_m s_pf s_rl s_cnt s_ling s_hst s_lv s_cf s_els s_h s_ob set_h set_ob set_buf set_par set_rl
  set_cnt set_ling set_hst set_lv set_cf set_els] in *.

Ltac bad := exfalso; first
  [ match goal with H : ?x <> ?y |- _ => apply H; reflexivity end
  | match goal with H : Int.repr ?x = Int.zero |- _ =>
      change Int.zero with (Int.repr 0) in H; apply repr_inj_signed in H; rep_lia end
  | match goal with H : Int.repr ?x = Int.repr ?y |- _ => apply repr_inj_signed in H; rep_lia end
  | discriminate ].

Section K.
Context {Espec : OracleKind}.
Variables (P : rp) (G : gl) (S0 : rs) (l : list ev) (g : gname).
Local Notation Delta0 := (func_tycontext f_ngx_http_process_request_headers Vprog (Gprog P) nil).
Hypothesis Gok : g_ok G.

Lemma ok_cnt its S a e1 S2 k1 m1 k N R :
  chain G S0 true its (RNext a S) ->
  (if a then pa G S e1 (inr S2) else e1 = [] /\ S2 = S) ->
  sinv S2 -> cf_ok G (s_cf S2) -> 0 < b_last (s_buf S2) -> parse_of S2 = ODone k1 m1 -> hinv S2 ->
  semax Delta0 (OK1 P G l g its S2 k1 m1 e1 k) okR2 (okpost P G S0 l g N R).
Proof.
  intros Hch Ha Hs2 Hcf Hl2 Eo Hh2.
  pose proof Gok as (Rsh & Tne & WF & Tent & Hhh & Ci & Ci2 & Ci3 & FCm & Pr & Pc & Plg & Pmc & Ppool).
  pose proof Hs2 as (Pb & Pbp & Hpos & Hlast & Hcap & Htl & _ & _ & _ & _ & _ & _ & Hcnt & _).
  pose proof Hcf as (Hci & Hcs & Hau & Hmx & Hig & Psc & Pcs & Hcin).
  destruct R as [Rn Rb Rc Rr]. unfold okpost, overridePost, loop1_ret_assert.
  unfold OK1, LOCOK, okR2. abbreviate_semax. Intros. rename H into Hsk.
  set (D := done_state S2 k1 m1).
  assert (ED : s_cnt D = s_cnt S2 /\ s_cf D = s_cf S2) by (split; reflexivity). destruct ED as [Ec Ecf].
  unf. Intros. rewrite Ec.
  fw. fw.
  rewrite add64_repr.
  unfold srv_rep, srv1, cscf_val. Intros.
  fw.
  forward_if.
  { (* too many headers *)
    assert (Hge : c_mx (s_cf S2) <= s_cnt S2).
    { lia. }
    fw.
    unfold conn_rep, conn_val. Intros rd rv pl er. fw.
    sep_apply (frame_open P G _ngx_fmt_too_many fmt_too_many ltac:(fmt_in)).
    forward_call (LOG_INFO, g_lg G, 0, g_gv G _ngx_fmt_too_many, Ers, fmt_too_many, l ++ evs_of its ++ e1, g); try (match goal with |- semax _ _ _ _ => fail 1 | _ => first [solve [cancel] | solve [repeat split; auto; try rep_lia; try apply readable_Ers; first [apply fmt_timed_out_convs | apply fmt_too_large_convs | apply fmt_too_many_convs]]] end).
    sep_apply (frame_close P G _ngx_fmt_too_many fmt_too_many ltac:(fmt_in)).
    forward_call (G, set_ling (vi 1) (set_cnt (s_cnt S2 + 1) D), k, (g_r G, (rd, (rv, (g_lg G, (pl, (g_ct G, er)))))), 494,
                  (l ++ evs_of its ++ e1) ++ [EvLog LOG_INFO (g_gv G _ngx_fmt_too_many) LA0], g, @nil val).
    { unf. rsimpl. unfold pend_rep, cv_recv; simpl iter_sepcon; cbn [fst snd]. cancel. }
    Intros cv.
    forward.
    set (e2 := [EvLog LOG_INFO (g_gv G _ngx_fmt_too_many) LA0; EvFinalize 494]).
    destruct (chain_b_end G S0 its S a e1 S2 e2 None RGone) as [Hc He]; auto.
    { eapply PB_too_many; eauto. }
    unfold BRK, FRAME, fin_rep, gone_rep.
    Exists (its ++ [IT S a e1 (Some S2) e2 None RGone]) RGone.
    rewrite He. subst e2. rewrite <- !app_assoc. simpl app.
    Exists cv (s_cf S2). unfold frame_rep, srv_rep, srv1, cscf_val. entailer!. }
  assert (Hlt : s_cnt S2 < c_mx (s_cf S2)).
  { lia. }
  assert_PROP (field_compatible treq (DOT _headers_in DOT _headers) (g_r G)) as FCh by entailer!.
  forward_call (G, set_cnt (s_cnt S2 + 1) D, k, l ++ evs_of its ++ e1, g).
  { unf. rsimpl. cancel. }
  Intros vret. destruct vret as [[p lv] k2]. simpl fst in *; simpl snd in *.
  rename H into Hpn.
  destruct (eq_dec p nullval) as [Hp | Hp].
  { (* push failed *)
    subst p.
    forward_if; [| bad]. unfold conn_rep, conn_val. Intros rd rv pl er.
    forward_call (G, set_lv lv (set_cnt (s_cnt S2 + 1) D), k2, (g_r G, (rd, (rv, (g_lg G, (pl, (g_ct G, er)))))), 500,
                  (l ++ evs_of its ++ e1) ++ [EvPush nullval], g, @nil val).
    { unfold cv_recv; cbn [fst snd]. cancel. }
    Intros cv.
    forward.
    set (e2 := [EvPush nullval; EvClose 500]).
    destruct (chain_b_end G S0 its S a e1 S2 e2 None RGone) as [Hc He]; auto.
    { eapply PB_push_fail; eauto. }
    unfold BRK, FRAME, fin_rep, gone_rep.
    Exists (its ++ [IT S a e1 (Some S2) e2 None RGone]) RGone.
    rewrite He. subst e2. rewrite <- !app_assoc. simpl app.
    Exists cv (s_cf S2). unfold frame_rep, srv_rep, srv1, cscf_val. entailer!. }
  forward_if.
  { contradiction. }
  unfold MORE_COMMANDS, POSTCONDITION, abbreviate.
  eapply semax_pre; [| apply (ok_fill P G S0 l g Gok its S a e1 S2 k1 m1 N
     {| RA_normal := Rn; RA_break := Rb; RA_continue := Rc; RA_return := Rr |}); auto].
  unfold OK2, LOCOK, S_push. Exists p lv k2. entailer!.
  unfold srv_rep, srv1, cscf_val. cancel.
  apply derives_refl.
Qed.

End K.
