(** * CL05: the parse_chunked call edge, linked

    The chunked filter's proof (this unit) assumes [RbDefs.parse_chunked_spec]:
    the proved contract of ngx_http_parse_chunked
    ([Verif_chunked.ngx_http_parse_chunked_spec], unit
    ngx_http_parse_chunked-proof) restated over this unit's [ngx_buf_t],
    which has eight fields where the callee's shim has two ([pos], [last]).

    - [fc_nil], [fa_pos], [fa_last]: on a pointer that is a field-compatible
      eight-field buffer, the [pos] and [last] fields are the same memory in
      both composite environments (same offsets 0 and 8, same type);
    - [split_caller], [split_callee]: each [data_at] of the buffer is its
      fields; the six fields the callee does not name, and the trailing
      padding, are the frame [rest];
    - [ctx_x], [arr_x]: [ngx_http_chunked_t] and the byte array are the same
      type in both units ([change_composite_env]);
    - [parse_chunked_link]: [funspec_sub] from the proved contract to the
      restated one (precondition, postcondition, frame, return value);
    - [body_parse_chunked_as_caller]: with [semax_body_funspec_sub], the C
      body verified in the callee's unit satisfies the contract the caller
      assumed.

    What is left: the callee's Clight function is the one of its own unit
    (the same C file; this unit stages it) and the two units' programs are
    not linked into one program ([semax_prog]); that is program-level
    linking, not a contract gap. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecChunked VerifLib.
From NginxFV Require Verif_chunked RbDefs ngx_http_request_body_filters ngx_http_parse_chunked.
Module V := Verif_chunked.
Module R := RbDefs.
Module CR := ngx_http_request_body_filters.
Local Open Scope logic.

Notation tbuf := (Tstruct CR._ngx_buf_s noattr).

Lemma fc_nil b : @field_compatible R.CompSpecs tbuf nil b -> @field_compatible V.CompSpecs tbuf nil b.
Proof.
  intros FC. unfold field_compatible in *. destruct FC as (A & B & C & D & E).
  destruct b; try contradiction. simpl in C |- *.
  assert (Al : (8 | Ptrofs.unsigned i)).
  { unfold align_compatible in D.
    assert (D' := @align_compatible_rec_Tstruct_inv (@cenv_cs R.CompSpecs) CR._ngx_buf_s noattr _ _ ltac:(vm_compute; reflexivity) D CR._pos (tptr tuchar) 0 ltac:(reflexivity) ltac:(reflexivity)).
    inv D'; simpl in H; inv H; rewrite Z.add_0_r in H0; exact H0. }
  repeat split; auto; try lia.
  unfold align_compatible. eapply align_compatible_rec_Tstruct; [reflexivity|reflexivity|].
  intros i0 t0 z0 Ht Ho. simpl in Ht.
  repeat (if_tac in Ht; [subst i0; inv Ht; simpl in Ho; inv Ho;
             eapply align_compatible_rec_by_value; [reflexivity|];
             simpl; first [rewrite Z.add_0_r; exact Al | apply Z.divide_add_r; [exact Al | exists 1; reflexivity]] |]).
  discriminate.
Qed.

Lemma fa_pos sh (v : val) b :
  @field_compatible R.CompSpecs tbuf nil b ->
  @field_at R.CompSpecs sh tbuf (DOT CR._pos) v b = @field_at V.CompSpecs sh tbuf (DOT CR._pos) v b.
Proof.
  intros posC. unfold field_at. f_equal. f_equal. apply prop_ext.
  rewrite !field_compatible_cons. simpl.
  pose proof (fc_nil b posC).
  split; intros _; split; auto; cbv; auto 10.
Qed.

Lemma fa_last sh (v : val) b :
  @field_compatible R.CompSpecs tbuf nil b ->
  @field_at R.CompSpecs sh tbuf (DOT CR._last) v b = @field_at V.CompSpecs sh tbuf (DOT CR._last) v b.
Proof.
  intros FC. unfold field_at. f_equal. f_equal. apply prop_ext.
  rewrite !field_compatible_cons. simpl.
  pose proof (fc_nil b FC).
  split; intros _; split; auto; cbv; auto 10.
Qed.

Definition rest sh (cb : R.cbuf) b : mpred :=
  @field_at R.CompSpecs sh tbuf (DOT CR._start) (R.b_start cb) b *
  @field_at R.CompSpecs sh tbuf (DOT CR._end) (R.b_end cb) b *
  @field_at R.CompSpecs sh tbuf (DOT CR._tag) (R.b_tag cb) b *
  @field_at R.CompSpecs sh tbuf (DOT CR._temporary) (R.b_temp cb) b *
  @field_at R.CompSpecs sh tbuf (DOT CR._flush) (R.b_flush cb) b *
  @field_at R.CompSpecs sh tbuf (DOT CR._last_buf) (R.b_lb cb) b * spacer sh 52 56 b.

Section SC.
#[local] Existing Instance R.CompSpecs.
Lemma split_caller sh cb b :
  @data_at R.CompSpecs sh tbuf (R.buf_val cb) b =
  @field_at R.CompSpecs sh tbuf (DOT CR._pos) (R.b_pos cb) b *
  @field_at R.CompSpecs sh tbuf (DOT CR._last) (R.b_last cb) b * rest sh cb b.
Proof.
  unfold_data_at (data_at _ _ _ b). unfold rest. destruct cb; simpl.
  apply pred_ext; cancel.
Qed.

Lemma rest_fc sh cb b : rest sh cb b |-- !! field_compatible tbuf nil b.
Proof.
  unfold rest. Intros. saturate_local.
  match goal with H : field_compatible tbuf (DOT CR._start) b |- _ =>
    rewrite field_compatible_cons in H; destruct H as [_ H] end.
  apply prop_right; exact H.
Qed.

Lemma rest_fc' sh cb b : rest sh cb b = !! field_compatible tbuf nil b && rest sh cb b.
Proof. apply pred_ext; [apply andp_right; [apply rest_fc | auto] | apply andp_left2; auto]. Qed.

Lemma rest_set_pos sh cb p b : rest sh (R.set_pos cb p) b = rest sh cb b.
Proof. destruct cb; reflexivity. Qed.
End SC.

Section SV.
#[local] Existing Instance V.CompSpecs.
Lemma split_callee sh (p l : val) b :
  @data_at V.CompSpecs sh tbuf (p, l) b =
  @field_at V.CompSpecs sh tbuf (DOT CR._pos) p b * @field_at V.CompSpecs sh tbuf (DOT CR._last) l b.
Proof.
  unfold_data_at (data_at _ _ _ b). reflexivity.
Qed.
End SV.



#[local] Instance CCE : change_composite_env V.CompSpecs R.CompSpecs.
Proof. make_cs_preserve V.CompSpecs R.CompSpecs. Defined.

Notation tctx := (Tstruct CR._ngx_http_chunked_s noattr).

Lemma ctx_x sh (a c d : val) p : @data_at V.CompSpecs sh tctx (a, (c, d)) p = @data_at R.CompSpecs sh tctx (a, (c, d)) p.
Proof. erewrite (@data_at_change_composite V.CompSpecs R.CompSpecs _ sh tctx); [reflexivity | apply JMeq_refl | reflexivity]. Qed.

Lemma arr_x sh n (l : list val) p : @data_at V.CompSpecs sh (tarray tuchar n) l p = @data_at R.CompSpecs sh (tarray tuchar n) l p.
Proof. erewrite (@data_at_change_composite V.CompSpecs R.CompSpecs _ sh (tarray tuchar n)); [reflexivity | apply JMeq_refl | reflexivity]. Qed.

Theorem parse_chunked_link : funspec_sub (snd V.ngx_http_parse_chunked_spec) (snd R.parse_chunked_spec).
Proof.
  apply NDsubsume_subsume. { split; reflexivity. }
  split; [split; reflexivity|].
  intros (((((((((((((shb, shc), shs), r), b), ctx), buf), s), pos), kt), q0), sz0), len0), cb) [g args].
  simpl. normalize. unfold_for_go_lower. simpl. normalize.
  Exists (shb, shc, shs, r, b, ctx, buf, s, pos, kt, q0, sz0, len0) (rest shb cb b).
  simpl. unfold_for_go_lower. simpl. normalize.
  unfold R.res_of, V.res_of, R.opt_l, V.opt_l, RbModel.vl, V.vl.
  change ngx_http_parse_chunked._ngx_buf_s with CR._ngx_buf_s.
  change ngx_http_parse_chunked._ngx_http_chunked_s with CR._ngx_http_chunked_s.
  rewrite split_caller, H10, H11.
  assert_PROP (@field_compatible R.CompSpecs tbuf nil b) as FC.
  { sep_apply (rest_fc shb cb b). entailer!. }
  apply andp_right.
  2:{ rewrite split_callee, <- fa_pos, <- fa_last by exact FC. rewrite ctx_x, arr_x. cancel. }
  apply prop_right. split; [|split; [tauto | reflexivity]].
  intros rho'. Intros. rewrite split_callee, <- fa_pos, <- fa_last by exact FC.
  rewrite split_caller, rest_set_pos. destruct cb; simpl in *. subst.
  rewrite ctx_x, arr_x. entailer!.
Qed.

Corollary body_parse_chunked_as_caller :
  @semax_body V.Vprog V.Gprog V.CompSpecs ngx_http_parse_chunked.f_ngx_http_parse_chunked R.parse_chunked_spec.
Proof.
  destruct R.parse_chunked_spec as [i phi] eqn:E.
  assert (Ei : i = ngx_http_parse_chunked._ngx_http_parse_chunked) by (inversion E; reflexivity).
  subst i.
  eapply semax_body_funspec_sub; [exact V.body_ngx_http_parse_chunked | |].
  - replace phi with (snd R.parse_chunked_spec) by (rewrite E; reflexivity). exact parse_chunked_link.
  - compute. repeat constructor; simpl; intuition discriminate.
Qed.
