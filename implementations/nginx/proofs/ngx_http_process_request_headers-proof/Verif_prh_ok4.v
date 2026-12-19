(** * ngx_http_process_request_headers, NGX_OK: the lowcase key: memcpy from r->lowcase_header or ngx_strlow *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs PrhInv
  PrhMem PrhMemB PrhLemmas PrhHinv PrhB PrhOK Verif_prh_ok5.
Import VST.floyd.proofauto.
Local Open Scope logic.

Ltac change_compspecs_warning A cs cs' ::= idtac.
Ltac tcs := solve [entailer!; first [apply isptr_is_pointer_or_null; auto | auto]].
Ltac fw := forward; try tcs.
Ltac unf := unfold req_mem, req_fields, prefix_fields, buf_rep, buf_val.
Ltac rsimpl := cbn [s_buf s_m s_pf s_rl s_cnt s_ling s_hst s_lv s_cf s_els s_h s_ob set_h set_ob set_buf set_par set_rl
  set_cnt set_ling set_hst set_lv set_cf set_els] in *.

Ltac bad := exfalso; first
  [ match goal with H : ?x <> ?y |- _ => apply H; reflexivity end
  | match goal with H : Int.repr ?x = Int.zero |- _ =>
      change Int.zero with (Int.repr 0) in H; apply repr_inj_signed in H; rep_lia end
  | match goal with H : Int.repr ?x = Int.repr ?y |- _ => apply repr_inj_signed in H; rep_lia end
  | discriminate ].

Ltac sb := entailer!; first [apply sameblock_offsets; auto | apply prop_right; apply sameblock_offsets; auto].

Section K.
Context {Espec : OracleKind}.
Variables (P : rp) (G : gl) (S0 : rs) (l : list ev) (g : gname).
Local Notation Delta0 := (func_tycontext f_ngx_http_process_request_headers Vprog (Gprog P) nil).
Hypothesis Gok : g_ok G.

Lemma ok_low its S a e1 S2 k1 m1 N R :
  chain G S0 true its (RNext a S) ->
  (if a then pa G S e1 (inr S2) else e1 = [] /\ S2 = S) ->
  sinv S2 -> cf_ok G (s_cf S2) -> 0 < b_last (s_buf S2) -> parse_of S2 = ODone k1 m1 -> hinv S2 ->
  semax Delta0 (OK3 P G l g its S2 k1 m1 e1) okR14 (okpost P G S0 l g N R).
Proof.
  intros Hch Ha Hs2 Hcf Hl2 Eo Hh2.
  pose proof Gok as (Rsh & Tne & WF & Tent & Hhh & Ci & Ci2 & Ci3 & FCm & Pr & Pc & Plg & Pmc & Ppool).
  pose proof Hs2 as (Pb & Pbp & Hpos & Hlast & Hcap & Htl & _).
  pose proof Hcf as (Hci & Hcs & Hau & Hmx & Hig & Psc & Pcs & Hcin).
  destruct (done_facts S2 k1 m1 Hs2 Eo) as (a0 & b0 & c0 & d0 & Ha0 & Hb0 & Hc0 & Hd0 & Hab & Hbc & Hd & Hk
    & Hfin & Hidx & Hlc & Hlcr).
  unfold b_last in *.
  destruct R as [Rn Rb Rc Rr]. unfold okpost, overridePost, loop1_ret_assert.
  unfold OK3, LOCOK, okR14. abbreviate_semax. Intros p lv k q. rename H into Hsk, H0 into Hlt, H1 into Hp, H2 into Hq.
  assert (E1 : p_hns (s_pf (done_state S2 k1 m1)) = offset_val a0 (b_base (s_buf S2)))
    by (unfold done_state, parsed, pf_after, opt_ptr'; simpl; rewrite Ha0; reflexivity).
  assert (E2 : p_hne (s_pf (done_state S2 k1 m1)) = offset_val b0 (b_base (s_buf S2)))
    by (unfold done_state, parsed, pf_after, opt_ptr'; simpl; rewrite Hb0; reflexivity).
  assert (E3 : p_hvs (s_pf (done_state S2 k1 m1)) = offset_val c0 (b_base (s_buf S2)))
    by (unfold done_state, parsed, pf_after, opt_ptr'; simpl; rewrite Hc0; reflexivity).
  assert (E4 : p_hve (s_pf (done_state S2 k1 m1)) = offset_val d0 (b_base (s_buf S2)))
    by (unfold done_state, parsed, pf_after, opt_ptr'; simpl; rewrite Hd0; reflexivity).
  assert (E5 : hsh (s_m (done_state S2 k1 m1)) = hsh m1) by reflexivity.
  assert (E6 : s_buf (done_state S2 k1 m1) = set_pos (k1 + 1) (s_buf S2)) by reflexivity.
  assert (E7 : idx (s_m (done_state S2 k1 m1)) = idx m1) by reflexivity.
  assert (E8 : lc (s_m (done_state S2 k1 m1)) = lc m1) by reflexivity.
  set (nb := upd_Znth d0 (upd_Znth b0 (b_bs (s_buf S2)) Byte.zero) Byte.zero).
  assert (Hnb : Zlength nb = Zlength (b_bs (s_buf S2))) by (subst nb; rewrite !Zlength_upd_Znth; auto).
  assert (HL : Zlength (map Vubyte nb ++ b_tl (s_buf S2)) = b_cap (s_buf S2))
    by (rewrite Zlength_app, Zlength_map; lia).
  unfold S_nul. unf. Intros. rsimpl. rewrite E1, E2, E3, E4, E5, E6, E7, E8.
  unfold set_pos, nul_bufs, elt_of, el_val.
  cbn [b_ptr b_base b_cap b_bs b_tl b_pos e_hash e_klen e_kp e_vlen e_vp e_lk e_next].
  rewrite Ha0, Hb0, Hc0, Hd0. cbn [optz].
  change (b_bs (s_buf (done_state S2 k1 m1))) with (b_bs (s_buf S2)). fold nb.
  set (E := elt_of S2 m1 p q Vundef).
  assert (EE : E = EL p (hsh m1 mod 2 ^ 64) (b0 - a0) (offset_val a0 (b_base (s_buf S2))) (d0 - c0)
                      (offset_val c0 (b_base (s_buf S2))) q (lowb (sublist a0 b0 (b_bs (s_buf S2)))) Vundef).
  { subst E. unfold elt_of, name_of. rewrite Ha0, Hb0, Hc0, Hd0. reflexivity. }
  fw. fw.
  match goal with |- semax _ (PROPx ?Pp (LOCALx ?Q (SEPx ?Rr))) _ _ =>
    forward_if (PROPx [] (LOCALx Q
      (SEPx [data_at (g_sh G) tev (g_c G, vi 0) (g_rev G); frame_rep P G; conn_rep G;
             req_mem P G (stored_state (done_state S2 k1 m1) m1 lv E) k; srv_rep G (s_cf S2);
             ghost_var gsh1 (((l ++ evs_of its ++ e1) ++ [EvPush p]) ++ [EvPnalloc q]) g; RW P g]))) end.
  { (* memcpy from r->lowcase_header *)
    assert (Hi : b0 - a0 = idx m1).
    { apply Int64.same_if_eq in H. apply repr_inj_unsigned64 in H; rep_lia. }
    fw. fw.
    assert_PROP (field_compatible treq (DOT _lowcase_header) (g_r G)) as FCl by entailer!.
    rewrite (field_at_data_at Tsh treq (DOT _lowcase_header)). simpl nested_field_type.
    rewrite (arr_eq3 Tsh 32 (map vb (lc m1)) _ (b0 - a0)) by (rewrite ?Zlength_map; lia). Intros.
    forward_call (Tsh, Tsh, q, field_address treq (DOT _lowcase_header) (g_r G), b0 - a0, b0 - a0,
                  default_val (tarray tuchar (b0 - a0)), sublist 0 (b0 - a0) (map vb (lc m1))).
    { split.
      - unfold default_val. simpl. rewrite Zlength_Zrepeat; lia.
      - rewrite Zlength_sublist by (rewrite ?Zlength_map; lia). lia. }
    assert (HLc : Zlength (map vb (lc m1)) = 32) by (rewrite Zlength_map; auto).
    sep_apply (arr_merge Tsh 32 (b0 - a0) (sublist 0 (b0 - a0) (map vb (lc m1)))
                 (sublist (b0 - a0) 32 (map vb (lc m1))) (field_address treq (DOT _lowcase_header) (g_r G))
                 ltac:(lia) ltac:(rewrite Zlength_sublist; lia) ltac:(rewrite Zlength_sublist; lia)).
    rewrite sublist_rejoin, sublist_same by lia.
    change (tarray tuchar 32) with (nested_field_type treq (DOT _lowcase_header)).
    rewrite <- (field_at_data_at Tsh treq (DOT _lowcase_header)).
    rewrite sublist_nil, app_nil_r.
    rewrite (lowcase_vals (negb (c_au (s_cf S2) =? 0)) (b_bs (s_buf S2)) (lc m1) k1 m1 a0 b0) by (auto; lia).
    entailer!.
    unfold stored_state. unf. rsimpl. rewrite E1, E2, E3, E4, E5, E6, E7, E8. unfold set_pos, nul_bufs.
    cbn [b_ptr b_base b_cap b_bs b_tl b_pos]. rewrite Hb0, Hd0. cbn [optz].
    change (b_bs (s_buf (done_state S2 k1 m1))) with (b_bs (s_buf S2)). fold nb.
    rewrite iter_sepcon_app. simpl iter_sepcon. rewrite EE. unfold el_rep, el_val.
    cbn [e_p e_hash e_klen e_kp e_vlen e_vp e_lk e_lkb e_next]. rewrite sepcon_emp. cancel. }
  { (* ngx_strlow *)
    fw. fw. fw.
    assert (Es : sublist a0 b0 (map Vubyte nb ++ b_tl (s_buf S2)) = map Vubyte (sublist a0 b0 (b_bs (s_buf S2)))).
    { rewrite sublist_app1 by (rewrite ?Zlength_map; lia). rewrite sublist_map. subst nb.
      rewrite sublist_nul by lia. reflexivity. }
    rewrite (arr_mid Tsh (b_cap (s_buf S2)) (map Vubyte nb ++ b_tl (s_buf S2)) (b_base (s_buf S2)) a0 b0) by lia. Intros.
    rewrite Es.
    forward_call (Tsh, Tsh, q, offset_val a0 (b_base (s_buf S2)), sublist a0 b0 (b_bs (s_buf S2)), b0 - a0).
    { rewrite Zlength_sublist by lia. cancel. }
    { rewrite Zlength_sublist by lia. repeat split; auto; lia. }
    rewrite Zlength_sublist by lia.
    unfold lowered. rewrite sublist_same by (rewrite ?Zlength_sublist; lia). rewrite <- lowb_vals.
    entailer!.
    unfold stored_state. unf. rsimpl. rewrite E1, E2, E3, E4, E5, E6, E7, E8. unfold set_pos, nul_bufs.
    cbn [b_ptr b_base b_cap b_bs b_tl b_pos]. rewrite Hb0, Hd0. cbn [optz].
    change (b_bs (s_buf (done_state S2 k1 m1))) with (b_bs (s_buf S2)). fold nb.
    rewrite (arr_mid Tsh (b_cap (s_buf S2)) (map Vubyte nb ++ b_tl (s_buf S2)) (b_base (s_buf S2)) a0 b0) by lia. rewrite Es.
    rewrite iter_sepcon_app. simpl iter_sepcon. rewrite EE. unfold el_rep, el_val.
    cbn [e_p e_hash e_klen e_kp e_vlen e_vp e_lk e_lkb e_next]. rewrite sepcon_emp. cancel. }
  unfold MORE_COMMANDS, POSTCONDITION, abbreviate.
  eapply semax_pre; [| apply (ok_find P G S0 l g Gok its S a e1 S2 k1 m1 N
     {| RA_normal := Rn; RA_break := Rb; RA_continue := Rc; RA_return := Rr |}); auto].
  unfold OK4, LOCOK. Exists p lv k q. entailer!.
Qed.

End K.
