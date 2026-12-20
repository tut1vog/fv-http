(** * CL05: the parse_chunked call edge, linked

    The chunked filter's proof (this unit) assumes [RbDefs.parse_chunked_spec]:
    the proved contract of ngx_http_parse_chunked
    ([Verif_chunked.ngx_http_parse_chunked_spec], unit
    ngx_http_parse_chunked-proof) restated over this unit's whole
    [ngx_buf_t]; the callee's contract holds only [b->pos] and [b->last].
    Since UL08 both units' C include the shared shim
    [clight/_shared/ngx_http_shim.h]: [ngx_buf_t] and
    [ngx_http_chunked_t] are one definition.

    - [CCE], [fa_pos], [fa_last], [ctx_x], [arr_x]: the callee's [field_at]s
      and [data_at]s are the same predicates in this unit's composite
      environment ([field_at_change_composite]);
    - [split_caller]: the caller's [data_at] of the buffer is its 21
      fields; the 19 the callee does not name are the frame [rest];
    - [parse_chunked_link]: [funspec_sub] from the proved contract to the
      restated one (precondition, postcondition, frame, return value);
    - [body_parse_chunked_as_caller] (L1): with [semax_body_funspec_sub],
      the C body verified in the callee's unit satisfies the contract the
      caller assumed;
    - [cs_sub_chunked], [body_parse_chunked_caller_env] (L2): the callee's
      composite environment is contained in this unit's ([cspecs_sub]), so
      that result holds in this unit's environment too.  Before UL08 the
      callee's [ngx_buf_t] had two fields and this unit's eight, and the
      environments were not contained in each other.

    What is left: the callee's Clight function is the one of its own unit
    (the same C file; this unit stages it) and the two units' programs are
    not linked into one program ([semax_prog]); that is program-level
    linking (L3). *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecChunked VerifLib.
From NginxFV Require Verif_chunked RbDefs ngx_http_request_body_filters ngx_http_parse_chunked.
From NginxFV Require ShimEnv Verif_rb_ck_defs RbSpecChunked Verif_rb_chunked.
Module V := Verif_chunked.
Module R := RbDefs.
Module CR := ngx_http_request_body_filters.
Local Open Scope logic.

Notation tbuf := (Tstruct CR._ngx_buf_s noattr).

#[local] Instance CCE : change_composite_env V.CompSpecs R.CompSpecs.
Proof. make_cs_preserve V.CompSpecs R.CompSpecs. Defined.

Notation tctx := (Tstruct CR._ngx_http_chunked_s noattr).

Lemma fa_pos sh (v : val) b :
  @field_at V.CompSpecs sh tbuf (DOT CR._pos) v b = @field_at R.CompSpecs sh tbuf (DOT CR._pos) v b.
Proof.
  apply (f_equal (fun h => h b)).
  apply (@field_at_change_composite V.CompSpecs R.CompSpecs CCE); [apply JMeq_refl | reflexivity].
Qed.

Lemma fa_last sh (v : val) b :
  @field_at V.CompSpecs sh tbuf (DOT CR._last) v b = @field_at R.CompSpecs sh tbuf (DOT CR._last) v b.
Proof.
  apply (f_equal (fun h => h b)).
  apply (@field_at_change_composite V.CompSpecs R.CompSpecs CCE); [apply JMeq_refl | reflexivity].
Qed.

Lemma ctx_x sh (a c d : val) p : @data_at V.CompSpecs sh tctx (a, (c, d)) p = @data_at R.CompSpecs sh tctx (a, (c, d)) p.
Proof. erewrite (@data_at_change_composite V.CompSpecs R.CompSpecs _ sh tctx); [reflexivity | apply JMeq_refl | reflexivity]. Qed.

Lemma arr_x sh n (l : list val) p : @data_at V.CompSpecs sh (tarray tuchar n) l p = @data_at R.CompSpecs sh (tarray tuchar n) l p.
Proof. erewrite (@data_at_change_composite V.CompSpecs R.CompSpecs _ sh (tarray tuchar n)); [reflexivity | apply JMeq_refl | reflexivity]. Qed.

Section SC.
#[local] Existing Instance R.CompSpecs.

(** The fields of the buffer the callee does not name. *)
Definition rest sh (cb : R.cbuf) b : mpred :=
  field_at sh tbuf (DOT CR._file_pos) (R.b_fp cb) b *
  (field_at sh tbuf (DOT CR._file_last) (R.b_fl cb) b *
  (field_at sh tbuf (DOT CR._start) (R.b_start cb) b *
  (field_at sh tbuf (DOT CR._end) (R.b_end cb) b *
  (field_at sh tbuf (DOT CR._tag) (R.b_tag cb) b *
  (field_at sh tbuf (DOT CR._file) (R.b_file cb) b *
  (field_at sh tbuf (DOT CR._shadow) (R.b_shadow cb) b *
  (field_at sh tbuf (DOT CR._temporary) (R.b_temp cb) b *
  (field_at sh tbuf (DOT CR._memory) (R.b_mem cb) b *
  (field_at sh tbuf (DOT CR._mmap) (R.b_mmap cb) b *
  (field_at sh tbuf (DOT CR._recycled) (R.b_rec cb) b *
  (field_at sh tbuf (DOT CR._in_file) (R.b_infile cb) b *
  (field_at sh tbuf (DOT CR._flush) (R.b_flush cb) b *
  (field_at sh tbuf (DOT CR._sync) (R.b_sync cb) b *
  (field_at sh tbuf (DOT CR._last_buf) (R.b_lb cb) b *
  (field_at sh tbuf (DOT CR._last_in_chain) (R.b_lic cb) b *
  (field_at sh tbuf (DOT CR._last_shadow) (R.b_ls cb) b *
  (field_at sh tbuf (DOT CR._temp_file) (R.b_tf cb) b *
   field_at sh tbuf (DOT CR._num) (R.b_num cb) b))))))))))))))))).

Lemma withspacer_same sh be ed P p : ed - be = 0 -> withspacer sh be ed P p = P p.
Proof. intros. unfold withspacer. rewrite if_true by auto. reflexivity. Qed.

Lemma split_caller sh cb b :
  data_at sh tbuf (R.buf_val cb) b =
  field_at sh tbuf (DOT CR._pos) (R.b_pos cb) b *
  field_at sh tbuf (DOT CR._last) (R.b_last cb) b * rest sh cb b.
Proof.
  unfold data_at.
  rewrite (@field_at_Tstruct R.CompSpecs sh tbuf nil CR._ngx_buf_s noattr
             (R.buf_val cb) (R.buf_val cb) b eq_refl (JMeq_refl _)).
  let m := eval compute in (co_members (get_co CR._ngx_buf_s)) in
  change (co_members (get_co CR._ngx_buf_s)) with m.
  cbv [nested_sfieldlist_at VST.floyd.aggregate_pred.aggregate_pred.struct_pred
       VST.floyd.aggregate_pred.struct_pred list_rect fst snd].
  rewrite ?withspacer_same by (compute; reflexivity).
  unfold rest. destruct cb; unfold R.buf_val; simpl. rewrite sepcon_assoc. reflexivity.
Qed.

Lemma rest_set_pos sh cb p b : rest sh (R.set_pos cb p) b = rest sh cb b.
Proof. destruct cb; reflexivity. Qed.
End SC.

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
  change ngx_http_parse_chunked._pos with CR._pos.
  change ngx_http_parse_chunked._last with CR._last.
  rewrite split_caller.
  repeat match goal with
         | H : R.b_pos cb = _ |- _ => rewrite H
         | H : R.b_last cb = _ |- _ => rewrite H
         end.
  apply andp_right.
  2:{ rewrite fa_pos, fa_last, ctx_x, arr_x. cancel. }
  apply prop_right. split; [|split; [tauto | reflexivity]].
  intros rho'. Intros. rewrite fa_pos, fa_last, ctx_x, arr_x.
  rewrite split_caller, rest_set_pos. destruct cb; simpl in *. subst.
  entailer!.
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

(** ** L2: in the caller's composite environment *)

Lemma cs_sub_chunked : cspecs_sub V.CompSpecs R.CompSpecs.
Proof.
  split; [|split]; intros i; unfold sub_option; simpl;
  destruct (Maps.PTree.get i _) eqn:E; auto;
  revert E; compute; repeat (destruct i; try (intro E; discriminate E)); intro E; inversion E; reflexivity.
Qed.

Corollary body_parse_chunked_caller_env :
  @semax_body V.Vprog V.Gprog R.CompSpecs ngx_http_parse_chunked.f_ngx_http_parse_chunked R.parse_chunked_spec.
Proof.
  apply (@semax_body_cenv_sub V.CompSpecs R.CompSpecs cs_sub_chunked);
    [| exact body_parse_chunked_as_caller].
  simpl. repeat constructor.
Qed.

(** ** CL2-09: both bodies in the shared environment [ShimEnv] (UL09)

    The filter unit's environment and the parser's are both contained in
    the shim's whole one, so the parser's body meets the filter's contract
    there, and the filter's own body proof moves there too. *)
Lemma cs_sub_callee : cspecs_sub V.CompSpecs ShimEnv.CompSpecs.
Proof. ShimEnv.shim_sub. Qed.
Lemma cs_sub_caller : cspecs_sub R.CompSpecs ShimEnv.CompSpecs.
Proof. ShimEnv.shim_sub. Qed.

Corollary body_parse_chunked_shared_env :
  @semax_body V.Vprog V.Gprog ShimEnv.CompSpecs ngx_http_parse_chunked.f_ngx_http_parse_chunked R.parse_chunked_spec.
Proof.
  apply (@semax_body_cenv_sub V.CompSpecs ShimEnv.CompSpecs cs_sub_callee);
    [| exact body_parse_chunked_as_caller].
  simpl. repeat constructor.
Qed.

Corollary body_chunked_filter_shared_env ST PASSED :
  @semax_body R.Vprog (Verif_rb_ck_defs.Gprog ST PASSED) ShimEnv.CompSpecs
    CR.f_ngx_http_request_body_chunked_filter (RbSpecChunked.chunked_filter_spec ST PASSED).
Proof.
  apply (@semax_body_cenv_sub R.CompSpecs ShimEnv.CompSpecs cs_sub_caller);
    [| exact (Verif_rb_chunked.body_chunked ST PASSED)].
  simpl. repeat constructor.
Qed.
