(** * ngx_http_process_request_headers (nginx-1.31.10): [*r] and [*b] in two units

    The verified C is [c/ngx_http_process_request_headers.c]; the callee's
    contract ([Verif_header.ngx_http_parse_header_line_spec]) is stated in
    the callee's own compilation unit and holds the ten fields of [*r] and
    the two of [*b] it uses one [field_at] each ([Verif_header.req_at]).
    In the unit of ngx_http_process_request_headers (UL: both C files
    include [clight/_shared/ngx_http_shim.h]) these fields have the same
    offsets and types in both units; in the header handlers' units (which
    keep the pre-UL shims, where [ngx_http_request_t] began with the
    callee's ten fields) too.  This file has the compspecs of this unit,
    the lemmas [fx_*] that move one field between the two units, and
    [req_at_cross]: the callee's [req_at] as fields of this unit. *)

Require Import VST.floyd.proofauto.
From NginxFV Require SpecHeader Verif_header ngx_http_parse_header_line.
From NginxFV Require Import ngx_http_process_request_headers.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog0 : varspecs. mk_varspecs prog. Defined.

(** The callee's static [lowcase] table and "HTTP" literal, which its
    contract holds, are globals of the callee's unit only (CL2-02: C does
    not export them, and this unit's copy no longer declares them extern).
    They are globals of the linked program, so they are added to this
    unit's [Vprog] with the callee's types, unless the unit's C already
    declares them (the header handlers' units, which keep their pre-CL2
    copies). *)
Definition Vextra : varspecs :=
  [(ngx_http_parse_header_line._lowcase, gvar_info ngx_http_parse_header_line.v_lowcase);
   (ngx_http_parse_header_line.___stringlit_1, gvar_info ngx_http_parse_header_line.v___stringlit_1)].
Definition Vprog : varspecs.
  let v := eval compute in
    (Vprog0 ++ List.filter (fun x => negb (List.existsb (Pos.eqb (fst x)) (map fst Vprog0))) Vextra) in
  exact v.
Defined.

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

(** The values of the ten fields of [*r] the callee uses, in its order. *)
Definition pfx : Type := val * (val * (val * (val * (val * (list val * (val * (val * (val * val)))))))).

Definition prefix (up inv stv hv iv : val) (lc : list val) (hns hne hvs hve : val) : pfx :=
  (up, (inv, (stv, (hv, (iv, (lc, (hns, (hne, (hvs, hve))))))))).

(** The values [Verif_header.req_at] gives the ten fields. *)
Definition rq_of (fx : PH.fixed) (buf : val) (stv hv iv : Z) (m : SpecHeader.pm) : pfx :=
  prefix (PH.f_up fx) (PH.opt_int (SpecHeader.inv m) (PH.f_inv fx))
    (Vlong (Int64.repr stv)) (Vlong (Int64.repr hv)) (Vlong (Int64.repr iv))
    (map PH.vb (SpecHeader.lc m))
    (PH.opt_ptr buf (SpecHeader.hns m) (PH.f_hns fx)) (PH.opt_ptr buf (SpecHeader.hne m) (PH.f_hne fx))
    (PH.opt_ptr buf (SpecHeader.hvs m) (PH.f_hvs fx)) (PH.opt_ptr buf (SpecHeader.hve m) (PH.f_hve fx)).

#[local] Instance CCE1 : change_composite_env CompSpecs PH.CompSpecs.
Proof. make_cs_preserve CompSpecs PH.CompSpecs. Defined.

Lemma fc_cross r :
  @field_compatible CompSpecs treq [] r -> @field_compatible PH.CompSpecs PH.treq [] r.
Proof.
  (* UL: both units' struct is the one of the shared header; in the header
     handlers' units (pre-UL shims) the callee's struct is a prefix. *)
  first
  [ intro H0; apply (proj1 (@field_compatible_change_composite CompSpecs PH.CompSpecs CCE1 treq
                              ltac:(reflexivity) [] _)); exact H0
  | intros (Hp & Hl & Hs & Ha & Hn);
    destruct r; try contradiction;
    split; [exact I|]; split; [reflexivity|]; split;
    [ simpl in Hs |- *; lia
    | split; [|exact I];
      hnf in Ha |- *;
      eapply align_compatible_rec_Tstruct; [reflexivity | reflexivity |];
      intros i0 t0 z0 Ht Ho;
      destruct (Maps.PTree.get _ngx_http_request_s (@cenv_cs CompSpecs)) as [co|] eqn:Eco;
        [| vm_compute in Eco; discriminate];
      pose proof (@align_compatible_rec_Tstruct_inv (@cenv_cs CompSpecs) _ _ _ _ Eco Ha) as A;
      vm_compute in Eco; injection Eco as <-;
      cbn -[ident_eq] in Ht, Ho;
      revert Ht Ho;
      repeat match goal with
      | |- (if ?d then _ else _) = _ -> _ =>
          destruct d as [E|?];
          [ intros Ht Ho; injection Ht as <-;
            rewrite <- (@align_compatible_rec_change_composite CompSpecs PH.CompSpecs CCE1) by reflexivity;
            apply (A i0); subst i0; [vm_compute; reflexivity | vm_compute in Ho |- *; exact Ho] | ]
      end;
      intro Ht; discriminate Ht ] ].
Qed.

Lemma fcb_cross b :
  @field_compatible CompSpecs tbuf [] b -> @field_compatible PH.CompSpecs PH.tbuf [] b.
Proof.
  (* UL: both units' struct is the one of the shared header; in the header
     handlers' units (pre-UL shims) the callee's struct is a prefix. *)
  first
  [ intro H0; apply (proj1 (@field_compatible_change_composite CompSpecs PH.CompSpecs CCE1 tbuf
                              ltac:(reflexivity) [] _)); exact H0
  | intros (Hp & Hl & Hs & Ha & Hn);
    destruct b; try contradiction;
    split; [exact I|]; split; [reflexivity|]; split;
    [ simpl in Hs |- *; lia
    | split; [|exact I];
      hnf in Ha |- *;
      eapply align_compatible_rec_Tstruct; [reflexivity | reflexivity |];
      intros i0 t0 z0 Ht Ho;
      destruct (Maps.PTree.get _ngx_buf_s (@cenv_cs CompSpecs)) as [co|] eqn:Eco;
        [| vm_compute in Eco; discriminate];
      pose proof (@align_compatible_rec_Tstruct_inv (@cenv_cs CompSpecs) _ _ _ _ Eco Ha) as A;
      vm_compute in Eco; injection Eco as <-;
      cbn -[ident_eq] in Ht, Ho;
      revert Ht Ho;
      repeat match goal with
      | |- (if ?d then _ else _) = _ -> _ =>
          destruct d as [E|?];
          [ intros Ht Ho; injection Ht as <-;
            rewrite <- (@align_compatible_rec_change_composite CompSpecs PH.CompSpecs CCE1) by reflexivity;
            apply (A i0); subst i0; [vm_compute; reflexivity | vm_compute in Ho |- *; exact Ho] | ]
      end;
      intro Ht; discriminate Ht ] ].
Qed.

Ltac fa_cross_tac_shared :=
  intros _; apply (f_equal (fun h => h _));
  apply (@field_at_change_composite CompSpecs PH.CompSpecs CCE1); [apply JMeq_refl | reflexivity].

Ltac fa_cross_tac fc :=
  first [ solve [fa_cross_tac_shared] | fa_cross_tac_prefix fc ]
with fa_cross_tac_prefix fc :=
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

(** The ten fields and the padding after [invalid_header], in the pre-UL
    layout of the header handlers' units (where [ngx_http_request_t]
    begins with them).  Not used in the unit of
    ngx_http_process_request_headers, which uses [pfx_fields]. *)
Definition prefix_fields (sh : share) (up inv stv hv iv : val) (lc : list val)
    (hns hne hvs hve : val) (r : val) : mpred :=
  field_at sh treq (DOT _upstream) up r * field_at sh treq (DOT _invalid_header) inv r *
  spacer sh 12 16 r * field_at sh treq (DOT _state) stv r * field_at sh treq (DOT _header_hash) hv r *
  field_at sh treq (DOT _lowcase_index) iv r * field_at sh treq (DOT _lowcase_header) lc r *
  field_at sh treq (DOT _header_name_start) hns r * field_at sh treq (DOT _header_name_end) hne r *
  field_at sh treq (DOT _header_start) hvs r * field_at sh treq (DOT _header_end) hve r.

(** The ten fields, one [field_at] each, without the padding (UL: in the
    final layout they are not contiguous). *)
Definition pfx_fields (sh : share) (up inv stv hv iv : val) (lc : list val)
    (hns hne hvs hve : val) (r : val) : mpred :=
  field_at sh treq (DOT _upstream) up r * field_at sh treq (DOT _invalid_header) inv r *
  field_at sh treq (DOT _state) stv r * field_at sh treq (DOT _header_hash) hv r *
  field_at sh treq (DOT _lowcase_index) iv r * field_at sh treq (DOT _lowcase_header) lc r *
  field_at sh treq (DOT _header_name_start) hns r * field_at sh treq (DOT _header_name_end) hne r *
  field_at sh treq (DOT _header_start) hvs r * field_at sh treq (DOT _header_end) hve r.

Definition pfx_at (sh : share) (t : pfx) (r : val) : mpred :=
  let '(up, (inv, (stv, (hv, (iv, (lc, (hns, (hne, (hvs, hve))))))))) := t in
  pfx_fields sh up inv stv hv iv lc hns hne hvs hve r.

(** The callee's [*r] is these fields of [*r] here. *)
Lemma req_at_cross sh fx buf stv hv iv m r :
  @field_compatible CompSpecs treq [] r ->
  fold_right_sepcon (PH.req_at sh fx buf stv hv iv m r) = pfx_at sh (rq_of fx buf stv hv iv m) r.
Proof.
  intro FC. unfold PH.req_at. cbn [fold_right_sepcon pfx_at rq_of prefix]. unfold pfx_fields.
  rewrite <- (fx_up sh r FC), <- (fx_inv sh r FC), <- (fx_st sh r FC), <- (fx_hh sh r FC),
    <- (fx_li sh r FC), <- (fx_lh sh r FC), <- (fx_hns sh r FC), <- (fx_hne sh r FC),
    <- (fx_hvs sh r FC), <- (fx_hve sh r FC).
  apply pred_ext; cancel.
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
