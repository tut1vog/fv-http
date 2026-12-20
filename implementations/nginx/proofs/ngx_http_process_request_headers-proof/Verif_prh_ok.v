(** * ngx_http_process_request_headers: the header line returned with NGX_OK

    [okblock]: request_length, the line skipped (invalid_header and
    ignore_invalid_headers), then [Verif_prh_ok2.v] .. [Verif_prh_ok5.v]. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require Import VST.msl.iter_sepcon.
From NginxFV Require LogFmt.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs PrhInv PrhFmt
  PrhMem PrhMemB PrhLemmas PrhHinv PrhStale PrhB PrhOK Verif_prh_ok2.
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

Lemma ok_block its S a e1 S2 k m1 k' N R :
  chain G S0 true its (RNext a S) ->
  (if a then pa G S e1 (inr S2) else e1 = [] /\ S2 = S) ->
  sinv S2 -> cf_ok G (s_cf S2) -> 0 < b_last (s_buf S2) -> parse_of S2 = ODone k m1 -> hinv S2 ->
  semax Delta0 (PRE_OK P G l g its S2 k m1 e1 k') okblock
    (overridePost N (loop1_ret_assert (INV P G S0 l g 0) (overridePost (BRK P G S0 l g 0) R))).
Proof.
  intros Hch Ha Hs2 Hcf Hl2 Eo Hh2.
  pose proof (hinv_done S2 k m1 Hh2) as HhD.
  pose proof Gok as (Rsh & Tne & WF & Tent & Hhh & Ci & Ci2 & Ci3 & FCm & Pr & Pc & Plg & Pmc & Ppool).
  pose proof Hs2 as (Pb & Pbp & Hpos & Hlast & Hcap & Htl & _).
  pose proof Hcf as (Hci & Hcs & Hau & Hmx & Hig & Psc & Pcs & Hcin).
  destruct (done_facts S2 k m1 Hs2 Eo) as (a0 & b0 & c0 & d0 & Ha0 & Hb0 & Hc0 & Hd0 & Hab & Hbc & Hd & Hk
    & Hfin & Hidx & Hlc & Hlcr).
  pose proof Hfin as (a' & b' & c' & d' & Ea & Eb & Ec & Ed & _ & _ & _ & _ & (_ & _ & _ & Hinv)).
  rewrite Ha0 in Ea; injection Ea as <-. rewrite Hb0 in Eb; injection Eb as <-.
  set (z := if valid (negb (c_au (s_cf S2) =? 0)) (bytes (b_bs (s_buf S2))) a0 b0 then 0 else 1) in Hinv.
  assert (Hz : z = 0 \/ z = 1) by (subst z; destruct valid; auto).
  clearbody z.
  pose proof (rl_done S2 k m1 a0 Hs2 Eo Ha0) as Hrl.
  destruct R as [Rn Rb Rc Rr]. unfold overridePost, loop1_ret_assert.
  unfold PRE_OK, okblock. abbreviate_semax.
  unf. Intros.
  assert_PROP (field_compatible (tarray tuchar (b_cap (s_buf S2))) [] (b_base (s_buf S2))) as FCb.
  { unfold parsed, set_pos; rsimpl; cbn [b_base b_cap] in *. entailer!. }
  unfold parsed, pf_after, opt_ptr', opt_int', set_pos. rsimpl.
  cbn [p_hns p_inv p_hve b_pos b_ptr b_base b_cap b_bs b_tl] in *.
  rewrite Ha0, Hinv, Hd0.
  fw. fw. fw. fw. forward.
  { entailer!. rewrite (sub_buf (b_cap (s_buf S2))) by (auto; unfold b_last in *; lia). simpl.
    apply andp_right; apply prop_right; [| apply sameblock_offsets; auto].
    rewrite !Int64.signed_repr by rep_lia. rep_lia. }
  simpl force_val. rewrite (sub_buf (b_cap (s_buf S2))) by (auto; unfold b_last in *; lia). simpl force_val.
  rewrite add64_repr.
  fw.
  unfold srv_rep, srv1, cscf_val. Intros.
  match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?Rr))) _ _ =>
    forward_if (PROPx P (LOCALx (temp _t'5 (vi (if skip S2 m1 then 1 else 0)) :: Q) (SEPx Rr))) end.
  { fw. forward. entailer!.
    unfold skip. rewrite Hinv.
    assert (z <> 0) by (intro E; rewrite E in *; contradiction).
    rewrite (proj2 (Z.eqb_neq z 0)) by auto. simpl.
    destruct (Z.eqb_spec (c_ig (s_cf S2)) 0) as [E|E].
    - rewrite E. reflexivity.
    - rewrite Int64.eq_false; [reflexivity|]. intro F. apply E.
      change Int64.zero with (Int64.repr 0) in F. apply repr_inj_signed64 in F; auto; rep_lia. }
  { forward. entailer!. unfold skip. rewrite Hinv.
    destruct Hz as [-> | ->]; [reflexivity|].
    exfalso. match goal with H : Int.repr 1 = _ |- _ => inversion H end. }
  match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?Rr))) _ _ =>
    forward_if (PROPx ((skip S2 m1 = false) :: P) (LOCALx Q (SEPx Rr))) end.
  { (* skipped *)
    destruct (skip S2 m1) eqn:Hsk; [| bad].
    unfold conn_rep, conn_val. Intros rd rv pl er. fw. fw. fw. fw.
    sep_apply (conn_fold P G rd rv pl er ltac:(assumption)).
    sep_apply (frame_open P G _ngx_fmt_invalid fmt_invalid ltac:(fmt_in)).
    forward_call (LOG_INFO, g_lg G, 0, g_gv G _ngx_fmt_invalid, Ers, fmt_invalid, Tsh, b_base (s_buf S2),
                  b_cap (s_buf S2), map Vubyte (b_bs (s_buf S2)) ++ b_tl (s_buf S2), a0, d0 - a0,
                  sublist a0 d0 (b_bs (s_buf S2)), l ++ evs_of its ++ e1, g).
    { entailer!. apply sameblock_offsets; auto. }
    { entailer!. rewrite (sub_buf (b_cap (s_buf S2))) by (auto; unfold b_last in *; lia). reflexivity. }
    { cancel. }
    { unfold b_last in *. repeat split; auto; try rep_lia;
      try apply readable_Ers; try (left; reflexivity); try (right; left; reflexivity).
      - rewrite Zlength_app, Zlength_map; lia.
      - rewrite sublist_app1 by (rewrite ?Zlength_map; lia). rewrite sublist_map.
        replace (a0 + (d0 - a0)) with d0 by lia. reflexivity. }
    sep_apply (frame_close P G _ngx_fmt_invalid fmt_invalid ltac:(fmt_in)).
    forward.
    destruct (sinv_done S2 k m1 Hs2 Hl2 Eo) as [Hs3 Hl3].
    pose proof (stale_done G S2 k m1 Hs2 Eo) as Hst3.
    set (e2 := [EvLog LOG_INFO (g_gv G _ngx_fmt_invalid)
                (LAS (sublist (optz (hns m1)) (optz (hve m1)) (b_bs (s_buf S2))))]).
    destruct (chain_b_end G S0 its S a e1 S2 e2 None (RNext false (done_state S2 k m1))) as [Hc He]; auto.
    { eapply PB_skip; eauto. }
    unfold INV, loc, FRAME. simpl app.
    Exists (its ++ [IT S a e1 (Some S2) e2 None (RNext false (done_state S2 k m1))])
           (done_state S2 k m1) false k'.
    rewrite He. subst e2. rewrite Ha0, Hd0 in *. cbn [optz] in *. rewrite <- !app_assoc. simpl app.
    entailer!.
    unf. unfold done_state, parsed, pf_after, opt_ptr', opt_int', set_pos, line_start.
    cbn [s_buf s_m s_pf s_rl s_cnt s_ling s_hst s_lv s_cf s_els s_h s_ob set_buf set_par set_rl
      p_hns p_inv p_hne p_hvs p_hve b_pos b_ptr b_base b_cap b_bs b_tl optz].
    rewrite Ha0, Hinv, Hd0. cbn [optz]. unfold srv_rep, srv1, cscf_val. cancel. }
  { forward. entailer!. destruct (skip S2 m1); [bad | auto]. }
  Intros.
  unfold MORE_COMMANDS, POSTCONDITION, abbreviate.
  eapply semax_pre; [| apply (ok_cnt P G S0 l g Gok its S a e1 S2 k m1 k' N {| RA_normal := Rn; RA_break := Rb; RA_continue := Rc; RA_return := Rr |}); auto].
  unfold OK1, LOCOK. entailer!.
  unf. unfold done_state, parsed, pf_after, opt_ptr', opt_int', set_pos, line_start.
  cbn [s_buf s_m s_pf s_rl s_cnt s_ling s_hst s_lv s_cf s_els s_h s_ob set_buf set_par set_rl
    p_hns p_inv p_hne p_hvs p_hve b_pos b_ptr b_base b_cap b_bs b_tl optz].
  rewrite Ha0, Hinv, Hd0. cbn [optz]. unfold srv_rep, srv1, cscf_val. cancel.
Qed.

End K.
