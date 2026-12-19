(** * ngx_http_process_connection meets [ngx_http_header_handler_pt]

    nginx/ngx_http_process_connection-proof's contract (-ideal-current-line,
    [HdrDefs.ngx_http_process_connection_spec]) implies the contract of
    the function pointer type ([PrhDefs.handler_spec],
    nginx/ngx_http_header_handler_pt-ideal), when the caller's [RL] holds
    this unit's literals. *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
Require Import VST.concurrency.ghosts.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs HdlList HdlLib HdlEls HdlBuf.
From NginxFV Require HdrModel HdrDefs ngx_http_header_handlers.
Local Open Scope logic.

Lemma ct_x sh (v : val) r :
  field_at sh treq (DOT _headers_in DOT _connection_type) v r =
  @field_at HD.CompSpecs sh HD.treq (DOT HU._headers_in DOT HU._connection_type) v r.
Proof. xc. Qed.

Lemma vdata_x sh (v : val) p :
  field_at sh telt (DOT _value DOT _data) v p =
  @field_at HD.CompSpecs sh HD.telt (DOT HU._value DOT HU._data) v p.
Proof. xc. Qed.

Lemma conn_sub P G f R :
  f <> g_gv G _ngx_http_process_proxy_connection ->
  RL P = hh_lits (g_gv G) * R ->
  funspec_sub (snd HD.ngx_http_process_connection_spec) (handler_spec P G f).
Proof.
  intros Hf HRL.
  apply NDsubsume_subsume.
  { split; extensionality gv; reflexivity. }
  split; [split; reflexivity|].
  intros w; simpl in w; intros [ge args].
  destruct w as [[[[[[S els0] E] off] k] l] g].
  normalize. unfold_for_go_lower. simpl.
  Intros. rename H0 into Hels, H1 into Hcf, H2 into Hoff, H3 into Hinv, H5 into Hnk, H6 into Hnv,
    H11 into Hargs, H12 into Hgv.
  destruct Hoff as [(i & Hi & ->) | (_ & C)]; [| contradiction].
  pose proof Hinv as (Hch & Hloc & Hfl & Hsn & Hhv).
  pose proof Hch as (Hl31 & _).
  set (h := e_p E).
  destruct (chains_ok_snoc els0 (h_sl (s_h S)) E h i Hch Hi eq_refl) as (js & Hjs & Njs & Hch').
  set (v := Znth i (h_sl (s_h S))) in *.
  assert (Rjs : forall j, In j js -> 0 <= j < Zlength els0) by exact (chain_at_range _ _ _ Hjs).
  set (L := els0 ++ [E]).
  assert (HjsL : chain_at L v js) by (apply chain_at_app; exact Hjs).
  set (es := map (fun j => (e_p (Znth j L), vl (e_hash (Znth j L)))) js).
  destruct Hnv as (c & Hc0 & Hvn & Hcl & Hvp & Hz).
  set (B := s_buf S) in *.
  set (vb := sublist c (c + (e_vlen E + 1)) (b_bs B)).
  assert (Hvb : In Byte.zero vb).
  { rewrite <- Hz. unfold vb. replace (c + e_vlen E) with (e_vlen E + c) by lia.
    rewrite <- (Znth_sublist c (e_vlen E) (c + (e_vlen E + 1)) (b_bs B)) by (unfold b_last in Hcl; lia).
    apply Znth_In. rewrite Zlength_sublist by (unfold b_last in Hcl; lia). lia. }
  (* facts from memory *)
  unfold req_mem. rewrite Hels. fold L.
  getprop (field_compatible treq [] (g_r G)) FCr (sep_apply req_fields_fc; entailer!).
  getprop (Forall (fun E => field_compatible telt [] (e_p E)) L) FCL (sep_apply (els_fc L); entailer!).
  rewrite buf_rep_arr. fold B.
  getprop (field_compatible (tarray tuchar (b_cap B)) [] (b_base B) /\
           Zlength (map Vubyte (b_bs B) ++ b_tl B) = Z.max 0 (b_cap B)) FCB
    (sep_apply (arr_fc Tsh B); entailer!).
  destruct FCB as [FCB ZB].
  assert (ZB' : Zlength (map Vubyte (b_bs B) ++ b_tl B) = b_cap B).
  { apply arr_len; auto. rewrite Zlength_app, Zlength_map. unfold b_last in Hcl.
    pose proof (Zlength_nonneg (b_tl B)). lia. }
  rewrite Forall_forall in FCL.
  assert (FCE : field_compatible telt [] h).
  { apply FCL. unfold L. apply in_or_app. simpl. auto. }
  assert (FCes : Forall (fun e => @field_compatible HD.CompSpecs HD.telt [] (fst e)) es).
  { unfold es. rewrite Forall_map, Forall_forall. intros j Hj. simpl.
    apply fc_telt, FCL. apply Znth_In. specialize (Rjs j Hj).
    unfold L. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
  (* the parts the handler takes *)
  rewrite (arr_carve Tsh B c (e_vlen E + 1) FCB ZB') by (unfold b_last in Hcl |- *; lia).
  fold vb.
  unfold L. rewrite (els_take els0 E js Njs Rjs). fold L.
  rewrite hin_split, (slots_pick _ _ i Hi).
  rewrite (el_core_vsplit E).
  unfold hin_other.
  rewrite HRL.
  Exists (g_r G, h, slot_off i, es, Tsh, e_vp E, vb, h_ct (s_h S), g_gv G)
    (req_fields G S * data_at Tsh tbuf (buf_val B) (b_ptr B) * arr_out Tsh B c (e_vlen E + 1) *
     iter_sepcon (fun j => el_core (Znth j L)) js *
     els_rest els0 E js *
     (el_core_nv E * hashf E) *
     slots_ex (g_r G) (h_sl (s_h S)) i *
     (field_at Tsh treq (DOT _headers_in DOT _server) (vl (h_sn (s_h S)), h_sd (s_h S)) (g_r G) *
      field_at Tsh treq (DOT _headers_in DOT _msie) (Vint (Znth 0 (h_fl (s_h S)))) (g_r G) *
      field_at Tsh treq (DOT _headers_in DOT _msie6) (Vint (Znth 1 (h_fl (s_h S)))) (g_r G) *
      field_at Tsh treq (DOT _headers_in DOT _opera) (Vint (Znth 2 (h_fl (s_h S)))) (g_r G) *
      field_at Tsh treq (DOT _headers_in DOT _gecko) (Vint (Znth 3 (h_fl (s_h S)))) (g_r G) *
      field_at Tsh treq (DOT _headers_in DOT _chrome) (Vint (Znth 4 (h_fl (s_h S)))) (g_r G) *
      field_at Tsh treq (DOT _headers_in DOT _safari) (Vint (Znth 5 (h_fl (s_h S)))) (g_r G) *
      field_at Tsh treq (DOT _headers_in DOT _konqueror) (Vint (Znth 6 (h_fl (s_h S)))) (g_r G) *
      field_at Tsh treq (DOT _connection) (g_c G) (g_r G) *
      field_at Tsh treq (DOT _http_version) (vl (h_hv (s_h S))) (g_r G) *
      field_at Tsh treq (DOT _port) (h_port (s_h S)) (g_r G) *
      iter_sepcon (fun '(p, bs) => data_at Tsh (tarray tuchar (Zlength bs)) bs p) (h_px (s_h S))) *
     ob_rep (s_ob S) * RR P k * srv_rep G (s_cf S) * conn_rep G * HD.ua_lits (g_gv G) * R * RS P *
     ghost_var gsh1 l g).
  simpl.
  apply andp_right.
  - (* pre *)
    rewrite ptr_x, hslot_slot.
    replace (map fst es) with (map (fun j => e_p (Znth j L)) js)
      by (unfold es; rewrite map_map; reflexivity).
    rewrite <- (chain_cells L js v _ HjsL).
    unfold es. rewrite hashes_iter.
    rewrite nextf_cell, vdata_x, ct_x, Hvp, bytes_x.
    unfold hh_lits.
    entailer!.
    { repeat match goal with |- _ /\ _ => split end;
        first [apply fc_treq; auto | apply fc_telt; auto | exact FCes | unfold slot_off; rep_lia | auto]. }
  - (* post *)
    apply prop_right. intro rho'. Intros. rename H into Hret.
    set (L' := link els0 js h ++ [set_next nullval E]).
    set (v' := match js with [] => h | _ => v end).
    set (H' := HS (upd_Znth i (h_sl (s_h S)) v') (h_sn (s_h S)) (h_sd (s_h S))
                  (HdrModel.conn_type vb (h_ct (s_h S)))
                  (h_fl (s_h S)) (h_hv (s_h S)) (h_port (s_h S)) (h_px (s_h S))).
    set (S' := set_h H' (set_cf (s_cf S) (set_els L' S))).
    assert (Hch2 : chain_at L' v' (js ++ [Zlength els0])) by (apply chain_at_snoc; auto).
    assert (Hstep : h_step (slot_off i) S els0 E S').
    { exists (link els0 js h), nullval, H', (s_cf S). split; [reflexivity|].
      split; [apply map_unnext_link|]. split.
      - unfold h_ok, H'; simpl. split; [rewrite upd_Znth_Zlength by lia; auto|].
        split; [auto|]. split.
        + intros j Hj _ Hne. rewrite upd_Znth_diff' by (try lia; intro; subst; apply Hne; reflexivity).
          reflexivity.
        + split; [reflexivity|]. exists []. rewrite app_nil_r. reflexivity.
      - unfold hinv, hinv_els, S', H'; simpl. split; [exact Hch'|].
        split; [|split; [auto|split; auto]].
        apply (loc_ok_same _ (els0 ++ [E])).
        + unfold L'. rewrite !map_app, map_unnext_link. simpl. rewrite set_next_twice. reflexivity.
        + destruct (hinv_snoc S els0 E Hinv Hnk
                      ltac:(exists c; repeat split; auto; lia)) as (_ & X & _). exact X. }
    Exists 0 S' k.
    entailer!.
    rewrite Z.eqb_refl.
    unfold S'. cbn [s_els s_h s_buf s_ob s_cf set_h set_cf set_els].
    replace (req_fields G (set_h H' (set_cf (s_cf S) (set_els L' S)))) with (req_fields G S)
      by (destruct S; reflexivity).
    unfold L'. rewrite (els_put els0 E js Njs Rjs h). fold L'. fold L.
    rewrite hin_split. unfold hin_other.
    unfold H' at 1. cbn [h_sl]. rewrite slots_upd by auto.
    unfold H'. cbn [h_sn h_sd h_ct h_fl h_hv h_port h_px].
    rewrite ptr_x, hslot_slot.
    replace (map fst es ++ [h]) with (map (fun j => e_p (Znth j L')) (js ++ [Zlength els0])).
    2: { rewrite map_app. simpl. unfold es. rewrite map_map. simpl. f_equal.
         - apply map_ext_in. intros j Hj. apply (ep_L' els0 E js h).
           specialize (Rjs j Hj). rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
         - unfold L'. rewrite app_Znth2 by (rewrite Zlength_link; lia).
           rewrite Zlength_link, Z.sub_diag. reflexivity. }
    rewrite <- (chain_cells L' (js ++ [Zlength els0]) v' _ Hch2).
    unfold es. rewrite hashes_iter.
    rewrite buf_rep_arr. fold B.
    rewrite (arr_carve Tsh B c (e_vlen E + 1) FCB ZB') by (unfold b_last in Hcl |- *; lia).
    fold vb.
    rewrite (el_core_vsplit E). unfold hh_lits.
    rewrite <- vdata_x, <- ct_x, Hvp.
    change (@data_at HD.CompSpecs Tsh (tarray tuchar (Zlength vb)) (map Vubyte vb) (offset_val c (b_base B)))
      with (@data_at HD.CompSpecs Tsh (tarray tuchar (Zlength vb)) (map Vubyte vb) (offset_val c (b_base B))).
    rewrite <- bytes_x.
    cancel. apply derives_refl.
Qed.
