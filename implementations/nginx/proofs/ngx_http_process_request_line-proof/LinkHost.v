(** * CL06: the validate_host call edge, linked

    ngx_http_process_request_line's proof (this unit) assumes
    [Verif_process_line_defs.vh_spec]: the proved contract of
    ngx_http_validate_host ([Verif_host.ngx_http_validate_host_spec], unit
    ngx_http_validate_host-proof) restated over this unit's [REQ]: the host
    bytes are [hs, he) of the request buffer that [REQ] owns, the pool is
    [r->pool], [alloc] is 0.

    - [req_len], [req_fc], [req_split]: [REQ] is the host bytes times the
      rest ([around]: every other field of [REQ] and the buffer before and
      after the host);
    - [str_x], [arr_x], [us_x]: [ngx_str_t], the byte arrays and
      [unsigned short] are the same type in both units;
    - [ret_x], [host_x], [port_x], [buf_x]: the two units' result functions
      agree ([NGX_ERR] and [NGX_ERROR] are both -1);
    - [validate_host_link]: [funspec_sub] from the proved contract to the
      restated one, with frame [around];
    - [body_validate_host_as_caller]: the C body verified in the callee's
      unit satisfies the contract the caller assumed;
    - [cs_sub], [body_validate_host_caller_env]: the callee's composite
      environment is contained in the caller's ([cspecs_sub]), so with
      [semax_body_cenv_sub] the body satisfies that contract in the
      caller's environment, the one the caller's proof is checked in.

    Left: as for CL05, the two Clight programs are not linked into one
    ([semax_prog]); the callee's own callees (ngx_pnalloc) stay its
    assumptions. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost.
From NginxFV Require ShimEnv.
From NginxFV Require Verif_host Verif_process_line_defs ngx_http_host_extract ngx_http_process_request_line.
Module V := Verif_host.
Module D := Verif_process_line_defs.
Local Open Scope logic.

#[local] Instance CCE : change_composite_env V.CompSpecs D.CompSpecs.
Proof. make_cs_preserve V.CompSpecs D.CompSpecs. Defined.

Lemma str_x sh (v : val * val) p :
  @data_at V.CompSpecs sh V.tstr v p = @data_at D.CompSpecs sh D.t_str v p.
Proof. erewrite (@data_at_change_composite V.CompSpecs D.CompSpecs _ sh V.tstr); [reflexivity | apply JMeq_refl | reflexivity]. Qed.

Lemma arr_x sh n (l : list val) p :
  @data_at V.CompSpecs sh (tarray tuchar n) l p = @data_at D.CompSpecs sh (tarray tuchar n) l p.
Proof. erewrite (@data_at_change_composite V.CompSpecs D.CompSpecs _ sh (tarray tuchar n)); [reflexivity | apply JMeq_refl | reflexivity]. Qed.

Lemma us_x sh (v : val) p :
  @data_at V.CompSpecs sh tushort v p = @data_at D.CompSpecs sh tushort v p.
Proof. erewrite (@data_at_change_composite V.CompSpecs D.CompSpecs _ sh tushort); [reflexivity | apply JMeq_refl | reflexivity]. Qed.

Lemma ret_x m a q : D.vh_ret m a q = V.vh_ret m a q.
Proof. destruct m as [[[? ?] ?]|]; reflexivity. Qed.
Lemma host_x m n d a q : D.vh_host m n d a q = V.vh_host m n d a q.
Proof. destruct m as [[[? ?] ?]|]; reflexivity. Qed.
Lemma port_x m a q pv : D.vh_port m a q pv = V.vh_port m a q pv.
Proof. destruct m as [[[? ?] ?]|]; reflexivity. Qed.
Lemma buf_x m s a q : D.vh_buf m s a q = V.vh_buf m s a q.
Proof.
  unfold D.vh_buf, V.vh_buf. change D.does_alloc with V.does_alloc.
  destruct m as [[[? ?] ?]|]; try reflexivity.
  destruct (V.does_alloc a b); try reflexivity. destruct (eq_dec q nullval); try reflexivity.
  first [apply arr_x | symmetry; apply arr_x].
Qed.

Section DS.
#[local] Existing Instance D.CompSpecs.

(** The rest of [REQ] around the host bytes [hs, he) of the buffer. *)
Definition others (F : D.fx) (S : D.xs) : list mpred :=
  firstn 35 (D.REQL F S) ++ skipn 36 (D.REQL F S).

Definition around (F : D.fx) (S : D.xs) (hs he : Z) : mpred :=
  fold_right_sepcon (others F S) *
  data_at Tsh (tarray tuchar hs) (sublist 0 hs (D.q_cts (D.x_q S))) (D.x_st S) *
  data_at Tsh (tarray tuchar (D.x_cap S - he)) (sublist he (D.x_cap S) (D.q_cts (D.x_q S)))
    (offset_val he (D.x_st S)).

Lemma req_last F S : D.REQ F S = fold_right_sepcon (others F S) * D.cts_at S.
Proof.
  unfold D.REQ, others. cbn [D.REQL firstn skipn app fold_right_sepcon].
  apply pred_ext; cancel.
Qed.

Lemma req_len F S : 0 <= D.x_cap S -> D.REQ F S |-- !! (Zlength (D.q_cts (D.x_q S)) = D.x_cap S).
Proof.
  intros Hc. rewrite req_last. unfold D.cts_at. entailer!.
Qed.

Lemma req_fc F S : D.REQ F S |-- !! field_compatible (tarray tuchar (D.x_cap S)) nil (D.x_st S).
Proof. rewrite req_last. unfold D.cts_at. entailer!. Qed.

Lemma req_split F S hs he : 0 <= hs <= he -> he <= D.x_cap S ->
  Zlength (D.q_cts (D.x_q S)) = D.x_cap S ->
  field_compatible (tarray tuchar (D.x_cap S)) nil (D.x_st S) ->
  D.REQ F S = data_at Tsh (tarray tuchar (he - hs)) (sublist hs he (D.q_cts (D.x_q S))) (offset_val hs (D.x_st S)) *
              around F S hs he.
Proof.
  intros H1 H2 Hl FC. rewrite req_last. unfold D.cts_at, around.
  rewrite (split3_data_at_Tarray_tuchar Tsh (D.x_cap S) hs he) by lia.
  rewrite !field_address0_offset by auto with field_compatible.
  simpl nested_field_offset. rewrite !Z.mul_1_l, !Z.add_0_l.
  replace (offset_val 0 (D.x_st S)) with (D.x_st S) by (destruct FC as [Hp _]; destruct (D.x_st S); try contradiction; simpl; rewrite Ptrofs.add_zero; reflexivity).
  apply pred_ext; cancel.
Qed.
End DS.

Theorem validate_host_link : funspec_sub (snd V.ngx_http_validate_host_spec) (snd D.vh_spec).
Proof.
  apply NDsubsume_subsume. { split; reflexivity. }
  split; [split; reflexivity|].
  intros (((((((F, Sx), h), pp), hs), he), sh), pv0) [g args].
  simpl. normalize. unfold_for_go_lower. simpl. normalize.
  assert_PROP (Zlength (D.q_cts (D.x_q Sx)) = D.x_cap Sx) as Hl.
  { sep_apply (req_len F Sx ltac:(lia)). entailer!. }
  assert_PROP (@field_compatible D.CompSpecs (tarray tuchar (D.x_cap Sx)) nil (D.x_st Sx)) as FC.
  { sep_apply (req_fc F Sx). entailer!. }
  assert_PROP (isptr pp) as Pp. { entailer!. }
  Exists (Tsh, Tsh, Tsh, h, offset_val hs (D.x_st Sx), sh, pp, pv0, D.f_pool F, 0) (around F Sx hs he).
  simpl. unfold_for_go_lower. simpl. normalize.
  unfold V.port_at. destruct (eq_dec pp nullval) as [E|_]; [subst; contradiction|].
  rewrite <- H3. unfold D.vl.
  apply andp_right.
  2:{ rewrite (req_split F Sx hs he) by (auto; lia). rewrite H4, H3.
      rewrite str_x, arr_x, us_x. cancel. }
  apply prop_right. split; [|split; [split; [apply writable_share_top|]; split; [apply readable_share_top|]; split; [apply writable_share_top|]; repeat split; rep_lia | reflexivity]].
  intros rho'. Intros x. Exists x.
  rewrite str_x. rewrite arr_x. rewrite ?buf_x. try rewrite us_x.
  unfold D.vh_host, V.vh_host, D.vh_port, V.vh_port. change D.does_alloc with V.does_alloc.
  rewrite (req_split F Sx hs he) by (auto; lia). rewrite H4, H3.
  entailer!.
Qed.

Corollary body_validate_host_as_caller :
  @semax_body V.Vprog V.Gprog V.CompSpecs ngx_http_host_extract.f_ngx_http_validate_host D.vh_spec.
Proof.
  destruct D.vh_spec as [i phi] eqn:E.
  assert (Ei : i = ngx_http_host_extract._ngx_http_validate_host) by (inversion E; reflexivity).
  subst i.
  eapply semax_body_funspec_sub; [exact V.body_ngx_http_validate_host | |].
  - replace phi with (snd D.vh_spec) by (rewrite E; reflexivity). exact validate_host_link.
  - compute. repeat constructor; simpl; intuition discriminate.
Qed.

(** The callee's composite environment (only [ngx_str_t]) is part of the
    caller's, so the body holds in the caller's environment too. *)
Lemma cs_sub : cspecs_sub V.CompSpecs D.CompSpecs.
Proof.
  split; [|split]; intros i; unfold sub_option; simpl;
  destruct (Maps.PTree.get i _) eqn:E; auto;
  revert E; compute; repeat (destruct i; try (intro E; discriminate E)); intro E; inversion E; reflexivity.
Qed.

Corollary body_validate_host_caller_env :
  @semax_body V.Vprog V.Gprog D.CompSpecs ngx_http_host_extract.f_ngx_http_validate_host D.vh_spec.
Proof.
  eapply semax_body_cenv_sub; [exact cs_sub | | exact body_validate_host_as_caller].
  simpl. repeat constructor.
Qed.

(** CL2-09: the same body in the shared environment [ShimEnv] (UL09). *)
Lemma cs_sub_shim : cspecs_sub V.CompSpecs ShimEnv.CompSpecs.
Proof. ShimEnv.shim_sub. Qed.

Corollary body_validate_host_shared_env :
  @semax_body V.Vprog V.Gprog ShimEnv.CompSpecs ngx_http_host_extract.f_ngx_http_validate_host D.vh_spec.
Proof.
  eapply semax_body_cenv_sub; [exact cs_sub_shim | | exact body_validate_host_as_caller].
  simpl. repeat constructor.
Qed.
