(** * ngx_http_process_unique_header_line meets [ngx_http_header_handler_pt]

    nginx/ngx_http_process_unique_header_line-proof's contract
    ([HdrDefs.ngx_http_process_unique_header_line_spec] at [Rq := uq_rest]: the
    caller's memory the handler does not read is handed over, [uq_rest])
    implies the contract of the function pointer type
    ([PrhDefs.handler_spec], nginx/ngx_http_header_handler_pt-ideal),
    when the caller's [RL] holds this handler's log format, a literal of
    its unit. *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
Require Import VST.concurrency.ghosts.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs HdlList HdlLib HdlEls HdlBuf HdlSub.
From NginxFV Require HdrModel HdrDefs ngx_http_header_handlers.
Local Open Scope logic.

Definition sA := slice.gsh1.
Definition sB := slice.gsh2.
Lemma jAB : sepalg.join sA sB Tsh. Proof. apply slice.gsh1_gsh2_join. Qed.
Lemma jBA : sepalg.join sB sA Tsh. Proof. apply sepalg.join_comm, jAB. Qed.
Lemma rA : readable_share sA. Proof. apply slice.readable_gsh1. Qed.
Lemma rB : readable_share sB. Proof. apply slice.readable_gsh2. Qed.
Definition sA1 := fst (slice.cleave sA).
Definition sA2 := snd (slice.cleave sA).
Definition sB1 := fst (slice.cleave sB).
Definition sB2 := snd (slice.cleave sB).
Lemma jA : sepalg.join sA1 sA2 sA. Proof. apply slice.cleave_join. Qed.
Lemma jB : sepalg.join sB1 sB2 sB. Proof. apply slice.cleave_join. Qed.
Lemma rA1 : readable_share sA1. Proof. apply slice.cleave_readable1, rA. Qed.
Lemma rA2 : readable_share sA2. Proof. apply slice.cleave_readable2, rA. Qed.
Lemma rB1 : readable_share sB1. Proof. apply slice.cleave_readable1, rB. Qed.
Lemma rB2 : readable_share sB2. Proof. apply slice.cleave_readable2, rB. Qed.

Lemma nul_in B p n : nul_after B p n -> in_buf B p n.
Proof. intros (a & ? & ? & ? & ? & _). exists a; repeat split; auto; lia. Qed.

(** What the caller hands over with the request: nothing when the field is
    empty ([x = false]); otherwise all the caller's memory but the
    connection's, the server configuration and the caller's frame, which
    the handler gives up (the request is finalized). *)
Definition uq_rest (x : bool) : mpred := if x then TT else emp.

Lemma unique_sub P G f R :
  f <> g_gv G _ngx_http_process_proxy_connection ->
  RL P = HD.lit (g_gv G) HU.___stringlit_1 HD.s_dup_fmt * R ->
  funspec_sub (snd (HD.ngx_http_process_unique_header_line_spec uq_rest)) (handler_spec P G f).
Proof.
  intros Hf HRL.
  apply NDsubsume_subsume_fupd.
  { split; extensionality gv; reflexivity. }
  split; [split; reflexivity|].
  intros w; simpl in w; intros [ge args].
  destruct w as [[[[[[S els0] E] off] k] l] g].
  normalize. unfold_for_go_lower. simpl. rewrite HRL.
  Intros. rename H0 into Hels, H1 into Hcf, H2 into Hoff, H3 into Hinv, H5 into Hnk, H6 into Hnv,
    H11 into Hargs, H12 into Hgv.
  destruct Hoff as [(i & Hi & ->) | (_ & C)]; [| contradiction].
  pose proof Hinv as (Hch & Hloc & Hfl & Hsn & Hhv).
  pose proof Hch as (Hl31 & _).
  destruct (chains_ok_snoc els0 (h_sl (s_h S)) E (e_p E) i Hch Hi eq_refl) as (js & Hjs & Njs & Hch').
  set (v := Znth i (h_sl (s_h S))) in *.
  assert (Ev : v = Znth i (h_sl (s_h S))) by reflexivity. clearbody v.
  assert (Rjs : forall j, In j js -> 0 <= j < Zlength els0) by exact (chain_at_range _ _ _ Hjs).
  set (L := els0 ++ [E]).
  (* a fresh record for the handler *)
  match goal with |- ?A |-- _ => rewrite <- (emp_sepcon A) end.
  eapply derives_trans; [apply sepcon_derives; [apply (new_record (@nil Z)) | apply derives_refl]|].
  eapply derives_trans; [apply fupd_frame_r|]. apply fupd_mono.
  Intros g'.
  (* facts from memory *)
  unfold req_mem. rewrite Hels. fold L.
  getprop (field_compatible treq [] (g_r G)) FCr (sep_apply req_fields_fc; entailer!).
  getprop (Forall (fun E => field_compatible telt [] (e_p E)) L) FCL (sep_apply (els_fc L); entailer!).
  rewrite buf_rep_arr.
  set (B := s_buf S) in *.
  getprop (field_compatible (tarray tuchar (b_cap B)) [] (b_base B) /\
           Zlength (map Vubyte (b_bs B) ++ b_tl B) = Z.max 0 (b_cap B)) FCB
    (sep_apply (arr_fc Tsh B); entailer!).
  destruct FCB as [FCB ZB].
  rewrite Forall_forall in FCL.
  assert (FCE : field_compatible telt [] (e_p E)).
  { apply FCL. unfold L. apply in_or_app. simpl. auto. }
  unfold L. rewrite (els_take els0 E js Njs Rjs). fold L.
  rewrite hin_split, (slots_pick _ _ i Hi), conn_split.
  unfold el_core at 2.
  rewrite (arr_join sA sB Tsh B jAB).
  rewrite (fa_join sA sB Tsh telt (DOT _key) _ (e_p E) jAB), (fa_join sA sB Tsh telt (DOT _value) _ (e_p E) jAB).
  unfold hin_other.
  destruct (eq_dec v nullval) as [Hv0 | Hv0].
  - (* post-first *)
    destruct js as [|j0 js'].
    2: { exfalso. simpl in Hjs. destruct Hjs as (Rj0 & Hq & _).
         assert (FCQ : field_compatible telt [] (e_p (Znth j0 L))).
         { apply FCL, Znth_In. unfold L. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
         unfold L in FCQ. rewrite app_Znth1 in FCQ by lia. rewrite Hq, Hv0 in FCQ.
         apply field_compatible_isptr in FCQ. exact FCQ. }
    pose proof Hnk as Hnk0. pose proof Hnv as Hnv0.
    destruct Hnk as (ck & Hck0 & Hkn & Hkl & Hkp & _).
    destruct Hnv as (cv & Hcv0 & Hvn & Hvl & Hvp & _).
    assert (ZB' : Zlength (map Vubyte (b_bs B) ++ b_tl B) = b_cap B).
    { apply arr_len; auto. rewrite Zlength_app, Zlength_map. unfold b_last in Hkl.
      pose proof (Zlength_nonneg (b_tl B)). lia. }
    set (kb := sublist ck (ck + e_klen E) (b_bs B)).
    set (vb := sublist cv (cv + e_vlen E) (b_bs B)).
    assert (Zk : Zlength kb = e_klen E) by (unfold kb, b_last in *; rewrite Zlength_sublist; lia).
    assert (Zv : Zlength vb = e_vlen E) by (unfold vb, b_last in *; rewrite Zlength_sublist; lia).
    rewrite (arr_carve sA B ck (e_klen E) FCB ZB') by (unfold b_last in *; lia).
    rewrite (arr_carve sB B cv (e_vlen E) FCB ZB') by (unfold b_last in *; lia).
    fold kb vb. rewrite <- Hkp, <- Hvp.
    cbn [iter_sepcon]. rewrite <- Ev, Hv0.
    evar (Fr : mpred).
    apply derives_trans with
      (@data_at CompSpecs Tsh (tptr telt) nullval (hslot (g_r G) i) * nextf E *
       @field_at CompSpecs Tsh treq (DOT _connection) (g_c G) (g_r G) *
       @field_at CompSpecs Tsh tconn (DOT _log) (g_lg G) (g_c G) *
       (@field_at CompSpecs sA telt (DOT _key) (vl (e_klen E), e_kp E) (e_p E) * bytes_at sA (e_kp E) kb) *
       (@field_at CompSpecs sB telt (DOT _value) (vl (e_vlen E), e_vp E) (e_p E) * bytes_at sB (e_vp E) vb) *
       ghost_var gsh1 (@nil Z) g' * HD.lit (g_gv G) HU.___stringlit_1 HD.s_dup_fmt * Fr).
    { subst Fr. frame_out. }
    subst Fr.
    rewrite (key_vrep sA E kb Zk), (val_vrep sB E vb Zv).
    match goal with |- _ * ?F |-- _ =>
      Exists (g_r G, e_p E, slot_off i, nullval, Tsh, g_c G, g_lg G, (sA, sB), e_kp E, kb, e_vp E, vb,
              (sA, sB), nullval, nullval, @nil byte, nullval, @nil byte, false, @nil Z, g', g_gv G) F end.
    simpl.
    apply andp_right.
    + (* pre *)
      rewrite ptr_x, hslot_slot, (nextf_cell E), fa_conn, log_x.
      try rewrite if_true by auto. unfold uq_rest.
      entailer!.
      { repeat match goal with |- _ /\ _ => split end;
          first [apply fc_treq; auto | apply fc_telt; auto | unfold slot_off; rep_lia
                | apply rA | apply rB | auto]. }
    + (* post-first *)
      destruct (EqDec_val nullval nullval) as [_|C]; [|contradiction].
      apply prop_right. intro rho'. Intros.
      sep_apply (drop_rec gsh1 (@nil Z) g').
      set (h := e_p E).
      set (L' := link els0 [] h ++ [set_next nullval E]).
      set (H' := HS (upd_Znth i (h_sl (s_h S)) h) (h_sn (s_h S)) (h_sd (s_h S)) (h_ct (s_h S))
                    (h_fl (s_h S)) (h_hv (s_h S)) (h_port (s_h S)) (h_px (s_h S))).
      set (S' := set_h H' (set_cf (s_cf S) (set_els L' S))).
      assert (Hstep : h_step (slot_off i) S els0 E S').
      { exists (link els0 [] h), nullval, H', (s_cf S). split; [reflexivity|].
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
          + destruct (hinv_snoc S els0 E Hinv Hnk0 Hnv0) as (_ & X & _). exact X. }
      Exists 0 S' k.
      entailer!.
      rewrite Z.eqb_refl.
      unfold S'. cbn [s_els s_h s_buf s_ob s_cf set_h set_cf set_els].
      replace (req_fields G (set_h H' (set_cf (s_cf S) (set_els L' S)))) with (req_fields G S)
        by (destruct S; reflexivity).
      unfold L'. rewrite (els_put els0 E [] Njs Rjs h). fold L'. fold L.
      rewrite hin_split. unfold hin_other.
      unfold H' at 1. cbn [h_sl]. rewrite slots_upd by auto.
      unfold H'. cbn [h_sn h_sd h_ct h_fl h_hv h_port h_px].
      rewrite ptr_x, hslot_slot.
      cbn [iter_sepcon app].
      assert (ZL' : Znth (Zlength els0) L' = set_next nullval E).
      { unfold L'. rewrite app_Znth2 by (rewrite Zlength_link; lia).
        rewrite Zlength_link, Z.sub_diag. reflexivity. }
      rewrite ZL', (nextf_cell (set_next nullval E)).
      rewrite buf_rep_arr. fold B.
      rewrite (arr_join sA sB Tsh B jAB).
      rewrite (arr_carve sA B ck (e_klen E) FCB ZB') by (unfold b_last in *; lia).
      rewrite (arr_carve sB B cv (e_vlen E) FCB ZB') by (unfold b_last in *; lia).
      fold kb vb. rewrite <- Hkp, <- Hvp.
      unfold el_core.
      rewrite (fa_join sA sB Tsh telt (DOT _key) _ (e_p E) jAB), (fa_join sA sB Tsh telt (DOT _value) _ (e_p E) jAB).
      unfold h. rewrite <- (key_vrep sA E kb Zk), <- (val_vrep sB E vb Zv).
      try rewrite conn_split.
      cbn [e_p set_next].
      rewrite <- fa_conn, <- log_x.
      cancel. apply derives_refl.
  - (* post-duplicate *)
    destruct js as [|j0 js']; [simpl in Hjs; contradiction|].
    destruct Hjs as (Rj0 & Hq & _).
    set (Q := Znth j0 els0) in *.
    assert (Hj0L : Znth j0 L = Q) by (unfold L, Q; rewrite app_Znth1 by lia; reflexivity).
    assert (FCQ : field_compatible telt [] (e_p Q)).
    { rewrite <- Hj0L. apply FCL, Znth_In. unfold L. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
    pose proof Hloc as Hloc'. unfold loc_ok in Hloc'. rewrite Forall_forall in Hloc'.
    destruct (Hloc' Q (Znth_In j0 els0 ltac:(lia))) as (Bq & HBq & Hqk & Hqv).
    (* h's key and value: two copies of the current buffer (share sA) *)
    rewrite (arr_join sA1 sA2 sA B jA).
    destruct (arr_carve_in sA1 B (e_kp E) (e_klen E) (nul_in _ _ _ Hnk) FCB ZB) as (hkb & Zhk & Chk).
    destruct (arr_carve_in sA2 B (e_vp E) (e_vlen E) (nul_in _ _ _ Hnv) FCB ZB) as (hvb & Zhv & Chv).
    sep_apply Chk. Intros R1. sep_apply Chv. Intros R2.
    (* q's: two copies of its buffer (share sB) *)
    sep_apply (ob_pick sB sA B (s_ob S) Bq jBA HBq). Intros R3.
    rewrite (arr_join sB1 sB2 sB Bq jB).
    getprop (field_compatible (tarray tuchar (b_cap Bq)) [] (b_base Bq) /\
             Zlength (map Vubyte (b_bs Bq) ++ b_tl Bq) = Z.max 0 (b_cap Bq)) FCBq
      (sep_apply (arr_fc sB1 Bq); entailer!).
    destruct FCBq as [FCBq ZBq].
    destruct (arr_carve_in sB1 Bq (e_kp Q) (e_klen Q) Hqk FCBq ZBq) as (qkb & Zqk & Cqk).
    destruct (arr_carve_in sB2 Bq (e_vp Q) (e_vlen Q) Hqv FCBq ZBq) as (qvb & Zqv & Cqv).
    sep_apply Cqk. Intros R4. sep_apply Cqv. Intros R5.
    (* the fields *)
    cbn [iter_sepcon]. rewrite !Hj0L.
    unfold el_core at 1, hashf at 1.
    rewrite (fa_join sB sA Tsh telt (DOT _key) _ (e_p Q) jBA), (fa_join sB sA Tsh telt (DOT _value) _ (e_p Q) jBA),
      (fa_join sB sA Tsh telt (DOT _hash) _ (e_p Q) jBA).
    rewrite (fa_join sB1 sB2 sB telt (DOT _key) _ (e_p Q) jB), (fa_join sB1 sB2 sB telt (DOT _value) _ (e_p Q) jB),
      (fa_join sB1 sB2 sB telt (DOT _hash) _ (e_p Q) jB).
    rewrite (fa_join sA1 sA2 sA telt (DOT _key) _ (e_p E) jA), (fa_join sA1 sA2 sA telt (DOT _value) _ (e_p E) jA).
    rewrite Ev in Hq, Hv0. rewrite <- Hq.
    Exists (g_r G, e_p E, slot_off i, e_p Q, Tsh, g_c G, g_lg G, (sA1, sA2), e_kp E, hkb, e_vp E, hvb,
            (sB1, sB2), vl (e_hash Q), e_kp Q, qkb, e_vp Q, qvb, true, @nil Z, g', g_gv G)
      (srv_rep G (s_cf S) * RS P * R * ghost_var gsh1 l g).
    simpl.
    apply andp_right.
    + (* pre *)
      rewrite ptr_x, hslot_slot, (nextf_cell E), fa_conn, log_x, hash_x.
      rewrite <- (key_vrep sA1 E hkb Zhk), <- (val_vrep sA2 E hvb Zhv),
        <- (key_vrep sB1 Q qkb Zqk), <- (val_vrep sB2 Q qvb Zqv).
      rewrite if_false by (rewrite Hq; auto).
      unfold uq_rest.
      entailer!.
      { repeat match goal with |- _ /\ _ => split end;
          first [apply fc_treq; auto | apply fc_telt; auto | unfold slot_off; rep_lia
                | apply rA1 | apply rA2 | apply rB1 | apply rB2 | right; apply fc_telt; auto | auto]. }
    + (* post-duplicate: the request is gone *)
      destruct (EqDec_val (e_p Q) nullval) as [E0|_]; [rewrite Hq in E0; contradiction|].
      apply prop_right. intro rho'. Intros.
      normalize. sep_apply (drop_rec gsh1 [400] g').
      Exists (-1) S k. rewrite <- da_conn. entailer!.
      simpl. Exists (s_cf S) cv. cancel.
Qed.
