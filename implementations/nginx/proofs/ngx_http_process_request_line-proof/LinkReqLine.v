(** * CL03: the parse_request_line call edge, linked (UL pilot)

    ngx_http_process_request_line's proof (this unit) assumes
    [Verif_process_line_defs.parse_spec]: the parser's contract restated over
    this unit's [REQ].  The parser's proved contract
    ([Verif_request_line_defs.ngx_http_parse_request_line_spec], unit
    ngx_http_parse_request_line-proof-1.31.10) is stated over the same C
    struct: both units' C include [clight/_shared/ngx_http_shim.h]
    (UL, the final layout), so [ngx_http_request_t] has one definition, 47 fields, and the
    parser's contract owns 21 of them ([req_at]), [b->pos] and [b->last].

    - [usual_ident]: the caller's [_usual] is the parser's;
    - [cts_pre], [cts_post]: the caller's buffer memory [[st, st + cap)] is
      the parser's readable bytes and the [memory_block] after them;
    - [parse_link] (L1): [funspec_sub] from the proved contract to the
      restated one, for every [rec] and [CONF], with frame [around];
    - [body_parse_as_caller] (L1): the C body verified in the callee's unit
      satisfies the contract the caller assumed;
    - [cs_sub], [body_parse_caller_env] (L2): the callee's composite
      environment is contained in the caller's ([cspecs_sub]), so with
      [semax_body_cenv_sub] the body satisfies that contract in the
      caller's environment, the one the caller's proof is checked in.

    Left (L3): the two Clight programs are not linked into one
    ([semax_prog]).  The correspondence of the shared shim with nginx's own
    headers is a TCB item (docs/impl-closure.md, UL04). *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecRequestLine.
From NginxFV Require ShimEnv.
From NginxFV Require Verif_request_line_defs Verif_request_line Verif_process_line_defs
  ngx_http_parse_request_line ngx_http_process_request_line.
Module P := Verif_request_line_defs.
Module D := Verif_process_line_defs.
Module C := ngx_http_process_request_line.
Local Open Scope logic.

Notation t_req := (Tstruct C._ngx_http_request_s noattr).
Notation t_buf := (Tstruct C._ngx_buf_s noattr).
Notation fat := (@field_at D.CompSpecs).
Notation dat := (@data_at D.CompSpecs).

Lemma usual_ident : D._usual = ngx_http_parse_request_line._usual.
Proof. reflexivity. Qed.

#[local] Instance CCE : change_composite_env P.CompSpecs D.CompSpecs.
Proof. make_cs_preserve P.CompSpecs D.CompSpecs. Defined.

(** A [field_at] or [data_at] of the callee's environment is the same
    predicate in the caller's. *)
Ltac to_caller :=
  repeat match goal with
  | |- context [@field_at P.CompSpecs ?sh ?t ?gfs ?v ?p] =>
      erewrite (@field_at_change_composite P.CompSpecs D.CompSpecs CCE sh t gfs v);
        [| apply JMeq_refl | reflexivity]
  | |- context [@data_at P.CompSpecs ?sh ?t ?v ?p] =>
      erewrite (@data_at_change_composite P.CompSpecs D.CompSpecs CCE sh t v);
        [| apply JMeq_refl | reflexivity]
  end.

(** UL03: CompCert's layout of the shared structs, computed in both units'
    composite environments: [ngx_http_request_t] is 760 bytes, 8-aligned,
    with its 47 fields at these offsets (in declaration order), and
    [ngx_buf_t] is 120 bytes, in the parser's environment and in the
    caller's.  ([cs_sub] below gives the whole environment; this is the
    table a reader checks the shim against.) *)
Definition req_offsets (cs : compspecs) : list Z :=
  map (fun i => @nested_field_offset cs t_req [StructField i])
      (map name_member (co_members (@get_co D.CompSpecs C._ngx_http_request_s))).

Definition req_layout : list Z :=
  [0; 8; 16; 24; 32; 40; 48; 56; 432; 440; 448; 456; 472; 488; 504; 520; 528;
   536; 540; 544; 548; 552; 556; 560; 564; 568; 576; 584; 592; 600; 632; 640;
   648; 656; 664; 672; 680; 688; 696; 704; 712; 720; 728; 736; 744; 752; 754].

Lemma reqline_layout :
  @sizeof P.CompSpecs P.treq = 760 /\ @sizeof D.CompSpecs t_req = 760 /\
  @alignof P.CompSpecs P.treq = 8 /\ @alignof D.CompSpecs t_req = 8 /\
  req_offsets P.CompSpecs = req_layout /\ req_offsets D.CompSpecs = req_layout /\
  @sizeof P.CompSpecs P.tbuf = 120 /\ @sizeof D.CompSpecs t_buf = 120.
Proof. repeat split; vm_compute; reflexivity. Qed.

Section DS.
#[local] Existing Instance D.CompSpecs.

(** The fixed fields of the parser's contract, from the caller's [o] and
    [r->http_protocol.len]. *)
Definition fx_of (S : D.xs) (o : D.pf) : P.fixed :=
  P.Fx (D.p_ver o) (D.l_hplen (D.x_L S)) (D.p_hp o) (D.p_cx o) (D.p_qu o) (D.p_pl o) (D.p_em o)
       (D.p_us o) (D.p_ue o) (D.p_ux o) (D.p_as o) (D.p_rs o) (D.p_re o) (D.p_me o)
       (D.p_ss o) (D.p_se o) (D.p_hs o) (D.p_he o).

(** Everything of [REQ] that the parser does not own: the other ten fields
    of [*r], [*c], [*rev], [*c->log], [b->start] and [b->end], the rest of
    [*r->header_in] and [aux_at] (CL2-04). *)
Definition around (F : D.fx) (S : D.xs) : mpred :=
  let r := D.f_r F in let L := D.x_L S in
  fold_right_sepcon
  [ fat Tsh t_req (DOT C._connection) (D.f_c F) r;
    fat Tsh t_req (DOT C._pool) (D.f_pool F) r;
    fat Tsh t_req (DOT C._header_in) (D.x_hb S) r;
    fat Tsh t_req (DOT C._headers_in DOT C._headers) (D.l_list L) r;
    fat Tsh t_req (DOT C._headers_in DOT C._server) (D.l_srv L) r;
    fat Tsh t_req (DOT C._request_line) (D.l_line L) r;
    fat Tsh t_req (DOT C._method_name) (D.l_mname L) r;
    fat Tsh t_req (DOT C._schema) (D.l_schema L) r;
    fat Tsh t_req (DOT C._request_length) (D.l_len L) r;
    fat Tsh t_req (DOT C._port) (D.l_port L) r;
    D.conn_at F S; D.ev_at F S; D.log_at F (D.q_act (D.x_q S));
    fat Tsh t_buf (DOT C._start) (D.x_st S) (D.x_hb S);
    fat Tsh t_buf (DOT C._end) (offset_val (D.x_cap S) (D.x_st S)) (D.x_hb S);
    fat Tsh t_req (DOT C._srv_conf) (D.f_sc F) r; D.brest_at (D.x_hb S); D.aux_at F ].

Lemma buf_split (S : D.xs) :
  D.buf_at S =
  fat Tsh t_buf (DOT C._pos) (offset_val (D.q_pos (D.x_q S)) (D.x_st S)) (D.x_hb S) *
  fat Tsh t_buf (DOT C._last) (offset_val (D.q_last (D.x_q S)) (D.x_st S)) (D.x_hb S) *
  fat Tsh t_buf (DOT C._start) (D.x_st S) (D.x_hb S) *
  fat Tsh t_buf (DOT C._end) (offset_val (D.x_cap S) (D.x_st S)) (D.x_hb S).
Proof.
  reflexivity.
Qed.

Lemma cts_pre (st : val) (cap : Z) (cts : list val) (s : list byte) :
  Zlength cts = cap -> Zlength s <= cap ->
  sublist 0 (Zlength s) cts = map Vubyte s ->
  dat Tsh (tarray tuchar cap) cts st |--
  dat Tsh (tarray tuchar (Zlength s)) (map Vubyte s) st *
  memory_block Tsh (cap - Zlength s) (offset_val (Zlength s) st).
Proof.
  intros Hl Hc Hs. pose proof (Zlength_nonneg s).
  assert_PROP (field_compatible (tarray tuchar cap) nil st) as FC by entailer!.
  rewrite (split2_data_at_Tarray_tuchar Tsh cap (Zlength s)) by lia. rewrite Hs.
  rewrite field_address0_offset by auto with field_compatible.
  simpl nested_field_offset. rewrite Z.mul_1_l, Z.add_0_l.
  cancel. sep_apply data_at_memory_block. simpl sizeof. rewrite Z.mul_1_l, Z.max_r by lia.
  cancel.
Qed.

Lemma cts_post (st : val) (cap : Z) (cts : list val) (s : list byte) :
  Zlength cts = cap -> Zlength s <= cap ->
  field_compatible (tarray tuchar cap) nil st ->
  sublist 0 (Zlength s) cts = map Vubyte s ->
  dat Tsh (tarray tuchar (Zlength s)) (map Vubyte s) st *
  memory_block Tsh (cap - Zlength s) (offset_val (Zlength s) st) |--
  dat Tsh (tarray tuchar cap)
    (sublist 0 (Zlength s) cts ++ Zrepeat Vundef (cap - Zlength s)) st.
Proof.
  intros Hl Hc FC Hs. pose proof (Zlength_nonneg s).
  pose proof FC as FC'.
  apply (field_compatible_Tarray_split tuchar (Zlength s) cap st) in FC' as [_ FC2]; [|lia].
  rewrite field_address0_offset in FC2 by auto with field_compatible.
  simpl nested_field_offset in FC2. rewrite Z.mul_1_l, Z.add_0_l in FC2.
  rewrite (split2_data_at_Tarray_tuchar Tsh cap (Zlength s))
    by (rewrite ?Zlength_app, ?Zlength_sublist, ?Zlength_Zrepeat; lia).
  rewrite field_address0_offset by auto with field_compatible.
  simpl nested_field_offset. rewrite Z.mul_1_l, Z.add_0_l.
  rewrite sublist_app1, sublist_app2 by (rewrite ?Zlength_sublist; lia).
  rewrite Zlength_sublist by lia. rewrite Z.sub_0_r, sublist_sublist00, Hs by lia.
  rewrite Z.sub_diag, sublist_same by (rewrite ?Zlength_Zrepeat; lia).
  cancel.
  replace (memory_block Tsh (cap - Zlength s) (offset_val (Zlength s) st))
    with (memory_block Tsh (sizeof (tarray tuchar (cap - Zlength s))) (offset_val (Zlength s) st))
    by (simpl; f_equal; lia).
  rewrite memory_block_data_at_ by exact FC2.
  unfold data_at_, field_at_, data_at. apply derives_refl.
Qed.
End DS.

Ltac vals := unfold P.pval, D.pval, P.fval, D.fval, P.vl, D.vl, P.vs, D.vi, P.opt_l, D.opt_l in *.

(** L1: the parser's proved contract implies the contract the caller
    assumes, for every [rec] and [CONF].  Witnesses: the caller's [r], [b],
    buffer and model state; [fx_of] for the fields the parser only keeps;
    the table [usual] at [gv _usual] (Ews: [static], not [const]).  Frame:
    [rec tr], [CONF sc gv] and [around]. *)
Theorem parse_link (rec : list D.ev -> mpred) (CONF : val -> globals -> mpred) :
  funspec_sub (snd P.ngx_http_parse_request_line_spec) (snd (D.parse_spec rec CONF)).
Proof.
  apply NDsubsume_subsume. { split; reflexivity. }
  split; [split; reflexivity|].
  intros ((((((F, Sx), s), m0), o), tr), gv) [g args].
  simpl. normalize. unfold_for_go_lower. simpl. normalize.
  match goal with H : D.parse_pre _ _ _ _ |- _ => destruct H as (Hp & Hl & Hc & Hc0 & Hsafe & Hcts & HP) end.
  assert_PROP (Zlength (D.q_cts (D.x_q Sx)) = D.x_cap Sx /\
               @field_compatible D.CompSpecs (tarray tuchar (D.x_cap Sx)) nil (D.x_st Sx)) as HLF.
  { unfold D.REQ, D.REQL, D.cts_at. cbn [fold_right_sepcon]. entailer!. }
  destruct HLF as [Hlen FC].
  Exists (Tsh, Tsh, Tsh, Ews, D.f_r F, D.x_hb Sx, D.x_st Sx, s, D.x_cap Sx, D.q_pos (D.x_q Sx), m0,
          fx_of Sx o, gv) (rec tr * CONF (D.f_sc F) gv * around F Sx).
  simpl. unfold_for_go_lower. simpl. normalize.
  apply andp_right.
  2:{ unfold D.REQ, D.REQL, around, D.usual_at, D.cts_at. cbn [fold_right_sepcon].
      rewrite buf_split.
      sep_apply (cts_pre (D.x_st Sx) (D.x_cap Sx) (D.q_cts (D.x_q Sx)) s Hlen Hc Hcts).
      to_caller. rewrite HP. unfold D.pf_rep. cbn [D.p_method D.p_ver D.p_hp D.p_cx D.p_qu D.p_pl D.p_em
        D.p_state D.p_us D.p_ue D.p_ux D.p_as D.p_rs D.p_re D.p_me D.p_ss D.p_se D.p_hs D.p_he D.p_minor D.p_major].
      unfold fx_of; cbn [P.f_ver P.f_hplen P.f_hp P.f_cx P.f_qu P.f_pl P.f_em P.f_us P.f_ue P.f_ux P.f_as P.f_rs P.f_re P.f_me P.f_ss P.f_se P.f_hs P.f_he].
      vals. rewrite <- Hl. cancel. }
  apply prop_right. split; [|split; [|split; [reflexivity | split; [assumption | exact I]]]].
  2:{ split; [apply writable_share_top|]. split; [apply writable_share_top|].
      split; [apply readable_share_top|]. split; [apply writable_readable_share, writable_Ews|].
      split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hsafe | exact I]. }
  intros rho'.
  unfold D.REQ, D.REQL, around, D.usual_at, D.cts_at. rewrite !buf_split.
  unfold D.parse_upd, D.conn_at, D.ev_at, D.log_at.
  cbn [fold_right_sepcon D.x_q D.x_hb D.x_st D.x_cap D.x_ctmo D.x_hdl D.x_L D.x_P
       D.q_err D.q_rdy D.q_ts D.q_act D.q_pos D.q_last D.q_cts].
  to_caller. unfold D.pf_rep. cbn [D.p_method D.p_ver D.p_hp D.p_cx D.p_qu D.p_pl D.p_em
    D.p_state D.p_us D.p_ue D.p_ux D.p_as D.p_rs D.p_re D.p_me D.p_ss D.p_se D.p_hs D.p_he D.p_minor D.p_major].
  unfold fx_of; cbn [P.f_ver P.f_hplen P.f_hp P.f_cx P.f_qu P.f_pl P.f_em P.f_us P.f_ue P.f_ux P.f_as P.f_rs P.f_re P.f_me P.f_ss P.f_se P.f_hs P.f_he].
  unfold P.res_of, D.res_of in *. vals. rewrite <- Hl.
  Intros.
  sep_apply (cts_post (D.x_st Sx) (D.x_cap Sx) (D.q_cts (D.x_q Sx)) s Hlen Hc FC Hcts).
  entailer!.
Qed.

Corollary body_parse_as_caller rec CONF :
  @semax_body P.Vprog P.Gprog P.CompSpecs ngx_http_parse_request_line.f_ngx_http_parse_request_line
    (D.parse_spec rec CONF).
Proof.
  destruct (D.parse_spec rec CONF) as [i phi] eqn:E.
  assert (Ei : i = ngx_http_parse_request_line._ngx_http_parse_request_line)
    by (unfold D.parse_spec in E; inversion E; reflexivity).
  subst i.
  eapply semax_body_funspec_sub; [exact Verif_request_line.body_ngx_http_parse_request_line | |].
  - replace phi with (snd (D.parse_spec rec CONF)) by (rewrite E; reflexivity). apply parse_link.
  - compute. repeat constructor; simpl; intuition discriminate.
Qed.

(** L2: with one struct definition (UL02) the callee's composite
    environment is part of the caller's, so the body holds in the
    caller's environment too. *)
Lemma cs_sub : cspecs_sub P.CompSpecs D.CompSpecs.
Proof.
  split; [|split]; intros i; unfold sub_option; simpl;
  destruct (Maps.PTree.get i _) eqn:E; auto;
  revert E; compute; repeat (destruct i; try (intro E; discriminate E)); intro E; inversion E; reflexivity.
Qed.

Corollary body_parse_caller_env rec CONF :
  @semax_body P.Vprog P.Gprog D.CompSpecs ngx_http_parse_request_line.f_ngx_http_parse_request_line
    (D.parse_spec rec CONF).
Proof.
  eapply semax_body_cenv_sub; [exact cs_sub | | exact (body_parse_as_caller rec CONF)].
  simpl. repeat constructor.
Qed.

(** CL2-09: the same body in the shared environment [ShimEnv] (UL09), where
    the other links of the request-line caller (CL06, CL07a, CL08a) and the
    caller's own body ([LinkReadHeader.body_process_line_shared_env]) hold. *)
Lemma cs_sub_shim : cspecs_sub P.CompSpecs ShimEnv.CompSpecs.
Proof. ShimEnv.shim_sub. Qed.

Corollary body_parse_shared_env rec CONF :
  @semax_body P.Vprog P.Gprog ShimEnv.CompSpecs ngx_http_parse_request_line.f_ngx_http_parse_request_line
    (D.parse_spec rec CONF).
Proof.
  eapply semax_body_cenv_sub; [exact cs_sub_shim | | exact (body_parse_as_caller rec CONF)].
  simpl. repeat constructor.
Qed.
