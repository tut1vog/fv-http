(** * ngx_http_process_request_headers, NGX_OK: the element: hash, key, value, the NUL stores; ngx_pnalloc (500 on NULL) *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs PrhInv
  PrhMem PrhMemB PrhLemmas PrhHinv PrhB PrhOK Verif_prh_ok3b.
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

Lemma ok_fill its S a e1 S2 k1 m1 N R :
  chain G S0 true its (RNext a S) ->
  (if a then pa G S e1 (inr S2) else e1 = [] /\ S2 = S) ->
  sinv S2 -> cf_ok G (s_cf S2) -> 0 < b_last (s_buf S2) -> parse_of S2 = ODone k1 m1 -> hinv S2 ->
  semax Delta0 (OK2 P G l g its S2 k1 m1 e1) okR5 (okpost P G S0 l g N R).
Proof.
  intros Hch Ha Hs2 Hcf Hl2 Eo Hh2.
  pose proof Gok as (Rsh & Tne & WF & Tent & Hhh & Ci & Ci2 & Ci3 & FCm & Pr & Pc & Plg & Pmc & Ppool).
  pose proof Hs2 as (Pb & Pbp & Hpos & Hlast & Hcap & Htl & _).
  pose proof Hcf as (Hci & Hcs & Hau & Hmx & Hig & Psc & Pcs & Hcin).
  destruct (done_facts S2 k1 m1 Hs2 Eo) as (a0 & b0 & c0 & d0 & Ha0 & Hb0 & Hc0 & Hd0 & Hab & Hbc & Hd & Hk
    & Hfin & Hidx & Hlc & Hlcr).
  unfold b_last in *.
  destruct R as [Rn Rb Rc Rr]. unfold okpost, overridePost, loop1_ret_assert.
  unfold OK2, LOCOK, okR5. abbreviate_semax. Intros p lv k. rename H into Hsk, H0 into Hlt, H1 into Hp.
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
  unfold S_push. unf. Intros. rsimpl. rewrite E1, E2, E3, E4, E5, E6. unfold set_pos.
  cbn [b_ptr b_base b_cap b_bs b_tl b_pos].
  assert_PROP (field_compatible (tarray tuchar (b_cap (s_buf S2))) [] (b_base (s_buf S2))) as FCb
    by entailer!.
  (* h->hash = r->header_hash *)
  fw. forward.
  (* h->key *)
  fw. fw. forward.
  { sb. }
  simpl force_val. rewrite (sub_buf (b_cap (s_buf S2))) by (auto; lia). simpl force_val.
  fw. forward.
  assert (HL : Zlength (map Vubyte (b_bs (s_buf S2)) ++ b_tl (s_buf S2)) = b_cap (s_buf S2))
    by (apply Zlength_buf; lia).
  (* h->key.data[h->key.len] = '\0' *)
  fw. fw.
  rewrite (arr_eq3 Tsh (b_cap (s_buf S2)) _ (b_base (s_buf S2)) a0) by lia. Intros.
  forward.
  change (Vint (Int.zero_ext 8 (Int.repr 0))) with (Vint (Int.repr 0)).
  sep_apply (arr_upd_merge Tsh (b_cap (s_buf S2)) _ (b_base (s_buf S2)) a0 b0 (Vint (Int.repr 0))
               ltac:(lia) ltac:(lia) HL).
  rewrite nul_upd by lia.
  set (bs1 := upd_Znth b0 (b_bs (s_buf S2)) Byte.zero).
  assert (Hbs1 : Zlength bs1 = Zlength (b_bs (s_buf S2))) by (subst bs1; rewrite Zlength_upd_Znth; auto).
  assert (HL1 : Zlength (map Vubyte bs1 ++ b_tl (s_buf S2)) = b_cap (s_buf S2))
    by (rewrite Zlength_app, Zlength_map; lia).
  (* h->value *)
  fw. fw. forward.
  { sb. }
  simpl force_val. rewrite (sub_buf (b_cap (s_buf S2))) by (auto; lia). simpl force_val.
  fw. forward.
  fw. fw.
  rewrite (arr_eq3 Tsh (b_cap (s_buf S2)) _ (b_base (s_buf S2)) c0) by lia. Intros.
  forward.
  change (Vint (Int.zero_ext 8 (Int.repr 0))) with (Vint (Int.repr 0)).
  sep_apply (arr_upd_merge Tsh (b_cap (s_buf S2)) _ (b_base (s_buf S2)) c0 d0 (Vint (Int.repr 0))
               ltac:(lia) ltac:(lia) HL1).
  rewrite nul_upd by lia.
  unfold MORE_COMMANDS, POSTCONDITION, abbreviate.
  eapply semax_pre; [| apply (ok_pn P G S0 l g Gok its S a e1 S2 k1 m1 N
     {| RA_normal := Rn; RA_break := Rb; RA_continue := Rc; RA_return := Rr |}); auto].
  unfold OK25, LOCOK. Exists p lv k. entailer!.
  unfold S_nul. unf. rsimpl. rewrite E1, E2, E3, E4, E5, E6. unfold set_pos, nul_bufs, elt_of, el_val.
  cbn [b_ptr b_base b_cap b_bs b_tl b_pos e_hash e_klen e_kp e_vlen e_vp e_lk e_next].
  rewrite Ha0, Hb0, Hc0, Hd0. cbn [optz]. subst bs1. rewrite vl_mod. unfold b_last; cbn [b_bs].
  rewrite ?Zlength_upd_Znth. cancel.
Qed.

End K.
