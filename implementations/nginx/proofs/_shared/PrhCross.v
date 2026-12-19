(** * ngx_http_process_request_headers (nginx-1.31.10): [*r] and [*b] in two units

    The verified C is [c/ngx_http_process_request_headers.c].  Its
    [ngx_http_request_t] and [ngx_buf_t] start with the fields of the shim
    of ngx_http_parse_header_line ([c/ngx_http_parse_header_line.c]), in
    their order, so that the callee's contract
    ([Verif_header.ngx_http_parse_header_line_spec], stated in its own
    compilation unit) applies to the start of [*r] and [*b].  This file has
    the compspecs of this unit and the lemmas [req_split] and [buf_split]
    that cut [*r] and [*b] into the callee's struct and the other fields. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Verif_header ngx_http_parse_header_line.
From NginxFV Require Import ngx_http_process_request_headers.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Module PH := Verif_header.
Local Open Scope logic.

Notation treq := (Tstruct _ngx_http_request_s noattr).
Notation tbuf := (Tstruct _ngx_buf_s noattr).
Notation tlist := (Tstruct _ngx_list_s noattr).
Notation telt := (Tstruct _ngx_table_elt_s noattr).
Notation tconn := (Tstruct _ngx_connection_s noattr).
Notation tev := (Tstruct _ngx_event_s noattr).
Notation thh := (Tstruct _ngx_http_header_s noattr).
Notation tcscf := (Tstruct _ngx_http_core_srv_conf_s noattr).
Notation tcmcf := (Tstruct _ngx_http_core_main_conf_s noattr).
Notation thash := (Tstruct _ngx_hash_s noattr).
Notation tmod := (Tstruct _ngx_module_s noattr).
Notation tpool := (Tstruct _ngx_pool_s noattr).
Notation tlog := (Tstruct _ngx_log_s noattr).
Notation dat := (@data_at CompSpecs).

(** The callee's [*r]. *)
Definition prefix (up inv stv hv iv : val) (lc : list val) (hns hne hvs hve : val)
  : @reptype PH.CompSpecs PH.treq :=
  (up, (inv, (stv, (hv, (iv, (lc, (hns, (hne, (hvs, hve))))))))).

#[local] Instance CCE1 : change_composite_env CompSpecs PH.CompSpecs.
Proof. make_cs_preserve CompSpecs PH.CompSpecs. Defined.

Lemma fc_cross r :
  @field_compatible CompSpecs treq [] r -> @field_compatible PH.CompSpecs PH.treq [] r.
Proof.
  intros (Hp & Hl & Hs & Ha & Hn).
  destruct r; try contradiction.
  split; [exact I|]. split; [reflexivity|]. split.
  - simpl in Hs |- *. lia.
  - split; [|exact I].
    hnf in Ha |- *.
    eapply align_compatible_rec_Tstruct; [reflexivity | reflexivity |].
    intros i0 t0 z0 Ht Ho.
    destruct (Maps.PTree.get _ngx_http_request_s (@cenv_cs CompSpecs)) as [co|] eqn:Eco;
      [| vm_compute in Eco; discriminate].
    pose proof (@align_compatible_rec_Tstruct_inv (@cenv_cs CompSpecs) _ _ _ _ Eco Ha) as A.
    vm_compute in Eco. injection Eco as <-.
    cbn -[ident_eq] in Ht, Ho.
    revert Ht Ho.
    repeat match goal with
    | |- (if ?d then _ else _) = _ -> _ =>
        destruct d as [E|?];
        [ intros Ht Ho; injection Ht as <-;
          rewrite <- (@align_compatible_rec_change_composite CompSpecs PH.CompSpecs CCE1) by reflexivity;
          apply (A i0); subst i0; [vm_compute; reflexivity | vm_compute in Ho |- *; exact Ho] | ]
    end.
    intro Ht; discriminate Ht.
Qed.

Lemma fcb_cross b :
  @field_compatible CompSpecs tbuf [] b -> @field_compatible PH.CompSpecs PH.tbuf [] b.
Proof.
  intros (Hp & Hl & Hs & Ha & Hn).
  destruct b; try contradiction.
  split; [exact I|]. split; [reflexivity|]. split.
  - simpl in Hs |- *. lia.
  - split; [|exact I].
    hnf in Ha |- *.
    eapply align_compatible_rec_Tstruct; [reflexivity | reflexivity |].
    intros i0 t0 z0 Ht Ho.
    destruct (Maps.PTree.get _ngx_buf_s (@cenv_cs CompSpecs)) as [co|] eqn:Eco;
      [| vm_compute in Eco; discriminate].
    pose proof (@align_compatible_rec_Tstruct_inv (@cenv_cs CompSpecs) _ _ _ _ Eco Ha) as A.
    vm_compute in Eco. injection Eco as <-.
    cbn -[ident_eq] in Ht, Ho.
    revert Ht Ho.
    repeat match goal with
    | |- (if ?d then _ else _) = _ -> _ =>
        destruct d as [E|?];
        [ intros Ht Ho; injection Ht as <-;
          rewrite <- (@align_compatible_rec_change_composite CompSpecs PH.CompSpecs CCE1) by reflexivity;
          apply (A i0); subst i0; [vm_compute; reflexivity | vm_compute in Ho |- *; exact Ho] | ]
    end.
    intro Ht; discriminate Ht.
Qed.

Ltac fa_cross_tac fc :=
  let H := fresh in let H' := fresh in
  intro H; pose proof (fc _ H) as H';
  unfold field_at; apply andp_prop_ext;
  [ split; intro; apply field_compatible_cons; (split; [ vm_compute; auto 20 | auto ]) | ];
  intros _; unfold at_offset;
  match goal with |- ?F (offset_val ?n ?p) = ?G (offset_val ?m ?p) =>
    replace m with n by (vm_compute; reflexivity);
    apply (f_equal (fun h => h (offset_val n p))) end;
  apply (@data_at_rec_change_composite CompSpecs PH.CompSpecs CCE1); [apply JMeq_refl | reflexivity].

Section Cross.
Variables (sh : share) (r : val).
Hypothesis FC : @field_compatible CompSpecs treq [] r.

Lemma fx_up v : @field_at CompSpecs sh treq (DOT _upstream) v r =
  @field_at PH.CompSpecs sh PH.treq (DOT ngx_http_parse_header_line._upstream) v r.
Proof. revert FC. fa_cross_tac fc_cross. Qed.
Lemma fx_inv v : @field_at CompSpecs sh treq (DOT _invalid_header) v r =
  @field_at PH.CompSpecs sh PH.treq (DOT ngx_http_parse_header_line._invalid_header) v r.
Proof. revert FC. fa_cross_tac fc_cross. Qed.
Lemma fx_st v : @field_at CompSpecs sh treq (DOT _state) v r =
  @field_at PH.CompSpecs sh PH.treq (DOT ngx_http_parse_header_line._state) v r.
Proof. revert FC. fa_cross_tac fc_cross. Qed.
Lemma fx_hh v : @field_at CompSpecs sh treq (DOT _header_hash) v r =
  @field_at PH.CompSpecs sh PH.treq (DOT ngx_http_parse_header_line._header_hash) v r.
Proof. revert FC. fa_cross_tac fc_cross. Qed.
Lemma fx_li v : @field_at CompSpecs sh treq (DOT _lowcase_index) v r =
  @field_at PH.CompSpecs sh PH.treq (DOT ngx_http_parse_header_line._lowcase_index) v r.
Proof. revert FC. fa_cross_tac fc_cross. Qed.
Lemma fx_lh v : @field_at CompSpecs sh treq (DOT _lowcase_header) v r =
  @field_at PH.CompSpecs sh PH.treq (DOT ngx_http_parse_header_line._lowcase_header) v r.
Proof. revert FC. fa_cross_tac fc_cross. Qed.
Lemma fx_hns v : @field_at CompSpecs sh treq (DOT _header_name_start) v r =
  @field_at PH.CompSpecs sh PH.treq (DOT ngx_http_parse_header_line._header_name_start) v r.
Proof. revert FC. fa_cross_tac fc_cross. Qed.
Lemma fx_hne v : @field_at CompSpecs sh treq (DOT _header_name_end) v r =
  @field_at PH.CompSpecs sh PH.treq (DOT ngx_http_parse_header_line._header_name_end) v r.
Proof. revert FC. fa_cross_tac fc_cross. Qed.
Lemma fx_hvs v : @field_at CompSpecs sh treq (DOT _header_start) v r =
  @field_at PH.CompSpecs sh PH.treq (DOT ngx_http_parse_header_line._header_start) v r.
Proof. revert FC. fa_cross_tac fc_cross. Qed.
Lemma fx_hve v : @field_at CompSpecs sh treq (DOT _header_end) v r =
  @field_at PH.CompSpecs sh PH.treq (DOT ngx_http_parse_header_line._header_end) v r.
Proof. revert FC. fa_cross_tac fc_cross. Qed.
End Cross.

Section CrossB.
Variables (sh : share) (b : val).
Hypothesis FC : @field_compatible CompSpecs tbuf [] b.
Lemma fx_pos v : @field_at CompSpecs sh tbuf (DOT _pos) v b =
  @field_at PH.CompSpecs sh PH.tbuf (DOT ngx_http_parse_header_line._pos) v b.
Proof. revert FC. fa_cross_tac fcb_cross. Qed.
Lemma fx_last v : @field_at CompSpecs sh tbuf (DOT _last) v b =
  @field_at PH.CompSpecs sh PH.tbuf (DOT ngx_http_parse_header_line._last) v b.
Proof. revert FC. fa_cross_tac fcb_cross. Qed.
End CrossB.

(** The ten fields of the callee's shim, as fields of [*r] here, are the
    callee's [*r] ([field_compatible] of the whole [*r] here comes from
    the other fields). *)
Definition prefix_fields (sh : share) (up inv stv hv iv : val) (lc : list val)
    (hns hne hvs hve : val) (r : val) : mpred :=
  field_at sh treq (DOT _upstream) up r * field_at sh treq (DOT _invalid_header) inv r *
  spacer sh 12 16 r * field_at sh treq (DOT _state) stv r * field_at sh treq (DOT _header_hash) hv r *
  field_at sh treq (DOT _lowcase_index) iv r * field_at sh treq (DOT _lowcase_header) lc r *
  field_at sh treq (DOT _header_name_start) hns r * field_at sh treq (DOT _header_name_end) hne r *
  field_at sh treq (DOT _header_start) hvs r * field_at sh treq (DOT _header_end) hve r.

Lemma prefix_split sh up inv stv hv iv lc hns hne hvs hve r :
  @field_compatible CompSpecs treq [] r ->
  PH.dat sh PH.treq (prefix up inv stv hv iv lc hns hne hvs hve) r =
  prefix_fields sh up inv stv hv iv lc hns hne hvs hve r.
Proof.
  intro FC. unfold prefix_fields, prefix.
  unfold_data_at (@data_at PH.CompSpecs sh PH.treq _ r).
  rewrite <- (fx_up sh r FC), <- (fx_inv sh r FC), <- (fx_st sh r FC), <- (fx_hh sh r FC),
    <- (fx_li sh r FC), <- (fx_lh sh r FC), <- (fx_hns sh r FC), <- (fx_hne sh r FC),
    <- (fx_hvs sh r FC), <- (fx_hve sh r FC).
  apply pred_ext; cancel.
Qed.

(** [*b] is the callee's [ngx_buf_t] (pos, last) followed by start and end. *)
Lemma buf_split sh p l s e b :
  data_at sh tbuf (p, (l, (s, e))) b =
  PH.dat sh PH.tbuf (p, l) b * field_at sh tbuf (DOT _start) s b * field_at sh tbuf (DOT _end) e b.
Proof.
  apply pred_ext.
  - assert_PROP (@field_compatible CompSpecs tbuf [] b) as FC by entailer!.
    unfold_data_at (@data_at CompSpecs sh tbuf _ b).
    unfold_data_at (@data_at PH.CompSpecs sh PH.tbuf _ b).
    rewrite (fx_pos sh b FC), (fx_last sh b FC). cancel.
  - assert_PROP (@field_compatible CompSpecs tbuf (DOT _start) b) as FC0 by entailer!.
    assert (FC : @field_compatible CompSpecs tbuf [] b)
      by (apply field_compatible_cons in FC0; simpl in FC0; tauto).
    unfold_data_at (@data_at CompSpecs sh tbuf _ b).
    unfold_data_at (@data_at PH.CompSpecs sh PH.tbuf _ b).
    rewrite (fx_pos sh b FC), (fx_last sh b FC). cancel.
Qed.

(** Arrays of bytes have no struct in them: the same in both units. *)
Lemma arr_cross_uchar sh n (v : list val) p :
  @data_at CompSpecs sh (tarray tuchar n) v p = @data_at PH.CompSpecs sh (tarray tuchar n) v p.
Proof.
  rewrite (@data_at_change_composite CompSpecs PH.CompSpecs CCE1 sh (tarray tuchar n) v v);
    [reflexivity | apply JMeq_refl | reflexivity].
Qed.
Lemma arr_cross_schar sh n (v : list val) p :
  @data_at CompSpecs sh (tarray tschar n) v p = @data_at PH.CompSpecs sh (tarray tschar n) v p.
Proof.
  rewrite (@data_at_change_composite CompSpecs PH.CompSpecs CCE1 sh (tarray tschar n) v v);
    [reflexivity | apply JMeq_refl | reflexivity].
Qed.
