(** * ngx_http_process_request_headers, NGX_OK: ngx_hash_find and the handler; continue *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs PrhInv
  PrhMem PrhMemB PrhLemmas PrhHinv PrhStale PrhB PrhOK.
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

Lemma ok_find its S a e1 S2 k1 m1 N R :
  chain G S0 true its (RNext a S) ->
  (if a then pa G S e1 (inr S2) else e1 = [] /\ S2 = S) ->
  sinv S2 -> cf_ok G (s_cf S2) -> 0 < b_last (s_buf S2) -> parse_of S2 = ODone k1 m1 -> hinv S2 ->
  semax Delta0 (OK4 P G l g its S2 k1 m1 e1) okR15 (okpost P G S0 l g N R).
Proof.
  intros Hch Ha Hs2 Hcf Hl2 Eo Hh2.
  pose proof Gok as (Rsh & Tne & WF & Tent & Hhh & Ci & Ci2 & Ci3 & FCm & Pr & Pc & Plg & Pmc & Ppool).
  pose proof Hs2 as (Pb & Pbp & Hpos & Hlast & Hcap & Htl & _).
  pose proof Hcf as (Hci & Hcs & Hau & Hmx & Hig & Psc & Pcs & Hcin).
  destruct (done_facts S2 k1 m1 Hs2 Eo) as (a0 & b0 & c0 & d0 & Ha0 & Hb0 & Hc0 & Hd0 & Hab & Hbc & Hd & Hk
    & Hfin & Hidx & Hlc & Hlcr).
  unfold b_last in *.
  destruct R as [Rn Rb Rc Rr]. unfold okpost, overridePost, loop1_ret_assert.
  unfold OK4, LOCOK, okR15. abbreviate_semax. Intros p lv k q. rename H into Hsk, H0 into Hlt, H1 into Hp, H2 into Hq.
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
  set (D := done_state S2 k1 m1).
  set (E := elt_of S2 m1 p q Vundef).
  set (nm := lowb (sublist a0 b0 (b_bs (s_buf S2)))).
  assert (EE : E = EL p (hsh m1 mod 2 ^ 64) (b0 - a0) (offset_val a0 (b_base (s_buf S2))) (d0 - c0)
                      (offset_val c0 (b_base (s_buf S2))) q nm Vundef).
  { subst E nm. unfold elt_of, name_of. rewrite Ha0, Hb0, Hc0, Hd0. reflexivity. }
  assert (Hnm : Zlength nm = b0 - a0) by (subst nm; rewrite Zlength_lowb, Zlength_sublist; lia).
  assert (Hfe : find_val G (e_hash E) (e_lkb E) = find_val G (hsh m1 mod 2 ^ 64) nm) by (rewrite EE; reflexivity).
  set (Sst := stored_state D m1 lv E).
  assert (Est : s_els Sst = s_els D ++ [E]) by reflexivity.
  assert (Ecf : s_cf Sst = s_cf S2) by reflexivity.
  assert (Hst : st (s_m D) = SStart) by reflexivity.
  assert (HcD : s_cnt D < Int64.max_unsigned) by (change (s_cnt D) with (s_cnt S2); lia).
  assert (HbD : 0 <= optz (hne m1) < b_last (s_buf D)) by (rewrite Hb0; unfold b_last; simpl; lia).
  assert (HdD : 0 <= optz (hve m1) < b_last (s_buf D)) by (rewrite Hd0; unfold b_last; simpl; lia).
  assert (HlD : b_last (s_buf D) = Zlength (b_bs (s_buf S2))) by reflexivity.
  destruct (sinv_done S2 k1 m1 Hs2 ltac:(unfold b_last; lia) Eo) as [HsD _].
  pose proof (fields_in_done S2 k1 m1 Hs2 Eo) as HfD. fold D in HfD.
  assert (HhD : hinv D) by (apply hinv_done; exact Hh2).
  assert (Hbl : b_last (s_buf Sst) = b_last (s_buf D)).
  { unfold Sst, stored_state, nul_bufs, b_last. cbn [s_buf set_els set_lv set_cnt set_buf b_bs].
    unfold b_last in HbD, HdD.
    rewrite upd_Znth_Zlength by (rewrite upd_Znth_Zlength by lia; lia).
    rewrite upd_Znth_Zlength by lia. reflexivity. }
  assert (KI : in_buf (s_buf D) (e_kp E) (e_klen E)).
  { rewrite EE. exists a0. cbn [e_kp e_klen]. unfold b_last in *. rewrite HlD. split; [lia|]. split; [lia|].
    split; [lia | reflexivity]. }
  assert (VI : in_buf (s_buf D) (e_vp E) (e_vlen E)).
  { rewrite EE. exists c0. cbn [e_vp e_vlen]. unfold b_last in *. rewrite HlD. split; [lia|]. split; [lia|].
    split; [lia | reflexivity]. }
  assert (Hzb : Znth b0 (nul_bufs D m1) = Byte.zero /\ Znth d0 (nul_bufs D m1) = Byte.zero).
  { unfold nul_bufs. rewrite Hb0, Hd0. cbn [optz].
    assert (Lb : Zlength (b_bs (s_buf D)) = Zlength (b_bs (s_buf S2))) by exact HlD.
    split.
    - destruct (Z.eq_dec b0 d0) as [<- | Ne].
      + rewrite upd_Znth_same; [reflexivity|]. rewrite upd_Znth_Zlength; lia.
      + rewrite upd_Znth_diff; [| rewrite upd_Znth_Zlength; lia | rewrite upd_Znth_Zlength; lia | auto].
        rewrite upd_Znth_same; [reflexivity | lia].
    - rewrite upd_Znth_same; [reflexivity|]. rewrite upd_Znth_Zlength; lia. }
  (* the element, out of req_mem *)
  unfold req_mem at 1. fold Sst. rewrite Est, iter_sepcon_app. simpl iter_sepcon. rewrite sepcon_emp.
  unfold el_rep at 2. rewrite EE. unfold el_val. cbn [e_p e_hash e_klen e_kp e_vlen e_vp e_lk e_lkb e_next].
  Intros.
  fw. fw. fw.
  unfold frame_rep. Intros.
  assert (FCh : field_compatible tcmcf (DOT _headers_in_hash) (g_cmcf G)).
  { apply field_compatible_cons; split; auto. simpl. compute; auto. }
  forward_call (G, hsh m1 mod 2 ^ 64, Tsh, q, nm).
  { rewrite Hnm. entailer!. simpl. unfold field_address. rewrite if_true by auto. reflexivity. }
  { rewrite Hnm. cancel. }
  { pose proof (Z.mod_pos_bound (hsh m1) (2 ^ 64) ltac:(lia)). rep_lia. }
  forward.
  rewrite Hnm.
  pose (hhv := find_val G (hsh m1 mod 2 ^ 64) nm).
  assert (Hcase := find_val_cases G (hsh m1 mod 2 ^ 64) nm Gok). fold hhv in Hcase.
  assert (Ehv : hhv = find_val G (e_hash E) (e_lkb E)) by (rewrite Hfe; reflexivity).
  match goal with |- context [temp _hh ?v] => change v with hhv end.
  clearbody hhv.
  destruct Hcase as [Hn | (Hptr & off & f & Hinfo)].
  - (* not a known header *)
    subst hhv.
    match goal with |- semax _ (PROPx ?Pp (LOCALx ?Q (SEPx ?Rr))) _ _ =>
      forward_if (PROPx Pp (LOCALx (temp _t'10 (vi 0) :: Q) (SEPx Rr))) end.
    { exfalso. simpl in H. contradiction. }
    { forward. entailer!. }
    forward_if; [bad |].
    forward.
    destruct (sinv_stored D m1 lv E HsD Hst HcD HbD HdD ltac:(rewrite EE; simpl; rep_lia)) as [Hs3 Hl3].
    pose proof (stale_stored G D m1 lv E HfD) as Hst3. fold Sst in Hst3.
    pose proof (hinv_stored D m1 lv E HhD Hl3 KI VI) as Hh3. fold Sst in Hh3.
    set (e2 := [EvPush p; EvPnalloc q] ++ []).
    destruct (chain_b_end G S0 its S a e1 S2 e2 (Some E) (RNext false Sst)) as [Hc He]; auto.
    { subst e2. eapply PB_stored; eauto. rewrite <- Ehv. simpl. reflexivity. }
    unfold INV, loc, FRAME. simpl app.
    Exists (its ++ [IT S a e1 (Some S2) e2 (Some E) (RNext false Sst)]) Sst false k.
    rewrite He. subst e2. rewrite app_nil_r, <- !app_assoc. simpl app. rewrite Ecf.
    entailer!.
    unfold frame_rep, req_mem. rewrite Est, iter_sepcon_app. simpl iter_sepcon. rewrite sepcon_emp.
    rewrite EE. unfold el_rep, el_val. cbn [e_p e_hash e_klen e_kp e_vlen e_vp e_lk e_lkb e_next].
    cancel.
  - (* a known header: its handler *)
    destruct hhv as [| | | | | hb ho]; try contradiction.
    destruct (hh_info_in _ _ _ _ Hinfo) as [hnm Hin].
    assert (Hoff : is_slot off \/ off = 0 /\ f = g_gv G _ngx_http_process_proxy_connection).
    { rewrite Forall_forall in Hhh. exact (proj2 (Hhh _ Hin)). }
    assert (Hoff' : 0 <= off <= Int64.max_unsigned).
    { destruct Hoff as [(i & Hi & ->) | (-> & _)]; unfold slot_off; rep_lia. }
    unfold hh_rep.
    match goal with |- context [iter_sepcon ?F (g_hh G)] =>
      destruct (iter_sepcon_in F (g_hh G) _ Hin) as (L1 & L2 & Eit & EL); rewrite Eit end.
    cbn beta iota. Intros.
    destruct (sinv_stored D m1 lv E HsD Hst HcD HbD HdD ltac:(rewrite EE; simpl; rep_lia)) as [Hs3 Hl3].
    assert (HhS : hinv_els Sst (s_els D)).
    { apply (hinv_els_buf D Sst); try reflexivity; [lia | exact HhD]. }
    assert (NK : nul_after (s_buf Sst) (e_kp E) (e_klen E)).
    { rewrite EE. exists a0. cbn [e_kp e_klen]. unfold b_last in *. rewrite Hbl, HlD.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [reflexivity|].
      replace (a0 + (b0 - a0)) with b0 by lia. exact (proj1 Hzb). }
    assert (NV : nul_after (s_buf Sst) (e_vp E) (e_vlen E)).
    { rewrite EE. exists c0. cbn [e_vp e_vlen]. unfold b_last in *. rewrite Hbl, HlD.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [reflexivity|].
      replace (c0 + (d0 - c0)) with d0 by lia. exact (proj2 Hzb). }
    assert (HmS : b_last (s_buf Sst) <= Int64.max_signed).
    { rewrite Hbl. unfold b_last in *. rewrite HlD. lia. }
    forward_if (EX rc : Z, EX S' : rs, EX k' : Z,
      PROP (Int64.min_signed <= rc <= Int64.max_signed;
            rc = 0 -> h_step off Sst (s_els D) E S' /\ cf_ok G (s_cf S'))
      LOCAL (temp _t'10 (vi (if rc =? 0 then 0 else 1)); temp _rc (vl NGX_OK); temp _r (g_r G);
             temp _c (g_c G); temp _cmcf (g_cmcf G); gvars (g_gv G))
      SEP (dat (g_sh G) tev (g_c G, vi 0) (g_rev G); frame_rep P G;
           ghost_var gsh1 (((l ++ evs_of its ++ e1) ++ [EvPush p]) ++ [EvPnalloc q]) g; RW P g;
           if rc =? 0
           then req_mem P G S' k' * srv_rep G (s_cf S') * conn_rep G
           else (EX cv : reptype tconn, data_at Tsh tconn cv (g_c G)) * (EX C : cf, srv_rep G C))).
    { fw. fw.
      forward_call (Sst, s_els D, E, off, k, ((l ++ evs_of its ++ e1) ++ [EvPush p]) ++ [EvPnalloc q], g).
      { rewrite Ecf. unfold req_mem. rewrite Est, !iter_sepcon_app. simpl iter_sepcon. rewrite ?sepcon_emp.
        change (s_els D) with (s_els S2).
        rewrite EE. unfold el_rep, el_val. cbn [e_p e_hash e_klen e_kp e_vlen e_vp e_lk e_lkb e_next].
        cancel. }
      Intros vret. destruct vret as [[rc S'] k']. simpl fst in *; simpl snd in *.
      forward.
      Exists rc S' k'.
      entailer!.
      { destruct (Z.eqb_spec rc 0) as [->|Hrc]; [reflexivity|].
        unfold Int64.cmp. rewrite Int64.eq_false; [reflexivity|].
        intro HX. apply repr_inj_signed64 in HX; rep_lia. }
      change (e_p (elt_of S2 m1 p q Vundef)) with p.
      unfold frame_rep, hh_rep. rewrite Eit, !iter_sepcon_app. cbn beta iota. cancel.
      apply sepcon_derives; apply derives_refl'; f_equal; extensionality x;
        destruct x as [[[? ?] ?] ?]; reflexivity. }
    { exfalso. discriminate. }
    Intros rc S' k'. rename H into Hrcb, H0 into HcS.
    destruct (rc =? 0) eqn:Erc.
    + (* NGX_OK: next header *)
      apply Z.eqb_eq in Erc. subst rc. destruct (HcS eq_refl) as [Hstep HcC].
      forward_if; [bad |].
      forward.
      pose proof (sinv_hstep off Sst (s_els D) E S' Hs3 eq_refl Est Hstep) as Hs4.
      pose proof (stale_hstep G D m1 lv E off (s_els D) S' HfD Hstep) as Hst4.
      pose proof Hstep as (els0' & nx & H' & C & ES' & _ & _ & Hh4).
      set (e2 := [EvPush p; EvPnalloc q]).
      destruct (chain_b_end G S0 its S a e1 S2 e2 (Some E) (RNext false S')) as [Hc He]; auto.
      { subst e2. change [EvPush p; EvPnalloc q] with ([EvPush p; EvPnalloc q] ++ []).
        eapply PB_stored; eauto. rewrite <- Ehv. simpl.
        exists off, f. split; [exact Hinfo|]. right. exists S'. split; [exact Hstep | reflexivity]. }
      unfold INV, loc, FRAME. simpl app.
      Exists (its ++ [IT S a e1 (Some S2) e2 (Some E) (RNext false S')]) S' false k'.
      rewrite He. subst e2. rewrite <- !app_assoc. simpl app.
      entailer!.
      try rewrite ES'. unfold b_last in Hbl, HlD |- *. cbn [s_buf set_h set_cf set_els].
      rewrite Hbl, HlD. lia.
    + (* the handler finalized or closed the request *)
      assert (Hrc : rc <> 0) by (apply Z.eqb_neq; auto).
      forward_if; [| bad].
      forward.
      set (e2 := [EvPush p; EvPnalloc q]).
      destruct (chain_b_end G S0 its S a e1 S2 e2 (Some E) RGone) as [Hc He]; auto.
      { subst e2. change [EvPush p; EvPnalloc q] with ([EvPush p; EvPnalloc q] ++ []).
        eapply PB_stored with (lv := lv); eauto. rewrite <- Ehv. simpl.
        exists off, f. split; [exact Hinfo | left; reflexivity]. }
      unfold BRK, FRAME, fin_rep, gone_rep.
      Exists (its ++ [IT S a e1 (Some S2) e2 (Some E) RGone]) RGone.
      rewrite He. subst e2. rewrite <- !app_assoc. simpl app.
      Intros cv C'. Exists cv C'. entailer!.
Qed.

End K.
