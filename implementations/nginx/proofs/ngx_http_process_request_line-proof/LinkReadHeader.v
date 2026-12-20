(** * CL07a: the read_request_header call edge, linked

    ngx_http_process_request_line's proof (this unit) assumes
    [Verif_process_line_defs.read_spec]: the contract of
    ngx_http_read_request_header restated over this unit's [REQ], its
    events and its [RD].  The body is verified in its own unit
    ([Verif_read_header.body_ngx_http_read_request_header]) against its own
    contract, for every [rec] over its own events.  Linking:

    - [tev], [wf_ev], [term_ev]: the callee's events in the caller's terms
      (the callee names [c], [rev] and [c->log], which the caller's [fx]
      fixes; it records the [rq] it hands to finalize and close, which is
      the caller's state with that [rq]); what recv's contract says of each
      call; finalize and close, which take the request;
    - [R F S tr0]: the callee's [rec] for one call of the caller's: the
      caller's trace extended by the callee's events read through [tev],
      [wf_ev] of each, and the rest of the caller's [REQ] ([REST]) until
      finalize or close takes the request;
    - [rd_of]: the callee's five postconditions are the caller's [RD]
      (its two amendments included: the flags, from the callee's
      precondition and [wf_ev]; recv's result range, from [wf_ev]), and the
      trace ends in finalize or close exactly on NGX_ERROR;
    - [recv_link]: the caller's [recv_spec] (the ideal of [ngx_recv_pt], as
      the callee's proof states it) is below the callee's at [R];
    - [req_pre], [req_post]: [REQ] is the callee's [req_at] times [REST]
      (with the four bytes of padding of [ngx_event_t] before [handler]);
    - [RCONF]: the caller's [CONF sc gv] for this edge: the module index,
      [r->srv_conf]'s array and [client_header_timeout], the format string,
      and the callee's two string literals named as [RD] names them;
    - [Gl]: the callee's callee contracts, each the intersection over the
      caller's calls ([general_intersection]); [semax_body_witnesswise]
      (LinkGen) takes the body proof at [R] for each call to the caller's
      contract under [Gl];
    - [body_read_as_caller] (L1) and [body_read_shared_env] (L2, in the
      shim's whole composite environment [ShimEnv], which contains both
      units'; [body_process_line_shared_env]: the caller's body there too).

    Left (L3, [docs/impl-closure.md]): the two programs are not linked
    into one; [Gl] and the caller's other callee contracts stay
    assumptions; [CONF] must be established at program start.  The
    callee's two strings are named arrays, apart from the caller's string
    literals ([rd_names_apart]). *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib LinkGen SpecRequestLine.
From NginxFV Require SpecReadHeader Verif_read_header Verif_process_line_defs Verif_process_line ShimEnv
  ngx_http_read_request_header ngx_http_process_request_line.
Module V := SpecReadHeader.
Module D := Verif_process_line_defs.
Module RC := ngx_http_read_request_header.
Module C := ngx_http_process_request_line.
Local Open Scope logic.

(** ** The two units' states and events *)

Definition tq (q : V.rq) : D.rq :=
  D.RQ (V.q_err q) (V.q_rdy q) (V.q_ts q) (V.q_act q) (V.q_pos q) (V.q_last q) (V.q_cts q).
Definition qt (q : D.rq) : V.rq :=
  V.RQ (D.q_err q) (D.q_rdy q) (D.q_ts q) (D.q_act q) (D.q_pos q) (D.q_last q) (D.q_cts q).

(** The callee's events in the caller's terms: the callee names [c], [rev]
    and [c->log], which are fixed in the caller's [fx]; it records the
    state it hands to finalize and close as its [rq], which is the caller's
    state [S] with that [rq]. *)
Definition tev (S : D.xs) (e : V.ev) : D.ev :=
  match e with
  | V.EvRecv _ buf size n out rdy ts => D.EvRecv buf size n out rdy ts
  | V.EvAddTimer _ t => D.EvAddTimer t
  | V.EvHandleRead _ fl rc => D.EvHandleRead fl rc
  | V.EvLog lvl _ err fmt => D.EvLog lvl err fmt
  | V.EvFinalize _ rc q => D.EvFinalize rc (D.with_q S (tq q))
  | V.EvClose _ rc q => D.EvClose rc (D.with_q S (tq q))
  end.

(** What recv's contract guarantees of each call, kept in the trace. *)
Definition wf_ev (e : V.ev) : Prop :=
  match e with
  | V.EvRecv _ _ _ n _ rdy ts =>
      (n = NGX_AGAIN \/ n = D.NGX_ERROR \/ 0 <= n) /\ D.flag rdy /\ D.flag ts
  | _ => True
  end.

(** finalize and close take the request. *)
Definition term_ev (e : V.ev) : bool :=
  match e with V.EvFinalize _ _ _ | V.EvClose _ _ _ => true | _ => false end.

Definition fx_of (F : D.fx) (S : D.xs) : V.fx :=
  V.FX (D.f_r F) (D.f_c F) (D.f_rev F) (D.f_lg F) (D.x_hb S) (D.x_st S) (D.x_cap S)
       (D.f_fp F) (D.f_sc F) (D.f_lvl F).

Lemma tq_qt q : tq (qt q) = q.
Proof. destruct q; reflexivity. Qed.

Ltac nd := unfold NGX_AGAIN, D.NGX_ERROR, V.NGX_AGAIN, V.NGX_ERROR, V.NGX_OK, NGX_OK in *.

(** The callee's five postconditions, read in the caller's terms, are the
    caller's [RD]; the trace ends in finalize or close exactly when the
    result is NGX_ERROR. *)
Lemma rd_of (t : Z) (gv : globals) (rd_msg rd_act : val) (F : D.fx) (S : D.xs)
  (res : Z) (tr' : list V.ev) (q' : V.rq) :
  D.pre_buffer S -> D.flag (D.q_err (D.x_q S)) -> D.flag (D.q_rdy (D.x_q S)) ->
  D.flag (D.q_ts (D.x_q S)) ->
  gv RC._ngx_rrh_fmt_closed = rd_msg -> gv RC._ngx_rrh_action = rd_act ->
  Forall wf_ev tr' ->
  V.post_pending (fx_of F S) (qt (D.x_q S)) res tr' q' ->
  V.post_read (fx_of F S) (qt (D.x_q S)) res tr' q' ->
  V.post_again (fx_of F S) t (qt (D.x_q S)) res tr' q' ->
  V.post_closed (fx_of F S) gv (qt (D.x_q S)) res tr' ->
  V.post_result res q' ->
  D.RD t rd_msg rd_act F S res (map (tev S) tr') (D.with_q S (tq q')) /\
  existsb term_ev tr' = (res =? D.NGX_ERROR).
Proof.
  intros Hpb Ferr Frdy Fts Hm Ha Wf Ppend Pread Pagain Pclosed Pres.
  unfold D.pre_buffer in Hpb.
  unfold V.post_pending, V.post_read, V.post_again, V.post_closed, V.post_result,
    V.again_start, V.rbuf, V.rsize, V.after_recv, V.set_ts, fx_of, qt in *.
  unfold D.RD, D.post_pending, D.post_read, D.post_again, D.post_closed, D.post_result,
    D.again_start, D.rbuf, D.rsize, D.after_recv, D.set_ts.
  cbn [V.q_err V.q_rdy V.q_ts V.q_act V.q_pos V.q_last V.q_cts
       V.f_r V.f_c V.f_rev V.f_lg V.f_hb V.f_st V.f_cap V.f_fp V.f_sc V.f_lvl] in *.
  unfold V.NGX_OK, V.NGX_AGAIN, V.NGX_ERROR, V.NGX_LOG_INFO, NGX_OK, NGX_AGAIN, D.NGX_ERROR in *.
  remember (D.x_q S) as q0 eqn:EQ.
  destruct q0 as [err rdy ts act pos last cts].
  cbn [D.q_err D.q_rdy D.q_ts D.q_act D.q_pos D.q_last D.q_cts] in *.
  unfold D.flag in Ferr, Frdy, Fts.
  destruct Hpb as (Hp & Hl & Hc & Hlen).
  destruct (Z_lt_le_dec pos last) as [Hlt | Hge].
  { (* bytes pending *)
    destruct (Ppend Hlt) as (Er & Et & Eq). subst tr' q'.
    split.
    - eexists; split; [reflexivity|].
      split. { intros _. split; [exact Er | split; reflexivity]. }
      split. { intros; lia. }
      split. { intros; lia. }
      split. { intros; lia. }
      split. { cbn [tq D.q_last D.q_pos]. exact Pres. }
      split. { intros _. cbn [tq D.q_err D.q_rdy D.q_ts]. unfold D.flag. auto. }
      intros; lia.
    - simpl. subst res. symmetry. apply Z.eqb_neq. lia. }
  assert (Heq : pos = last) by lia. clear Hge.
  destruct Frdy as [R0 | R1].
  { (* rev not ready: no recv *)
    specialize (Pagain Heq [] (V.RQ err rdy ts act pos last cts) tr'
                  (or_introl (conj R0 (conj eq_refl eq_refl))) eq_refl).
    destruct Pagain as (rc & Erest & Eres & Eq'). cbn [V.q_ts V.q_err V.q_rdy V.q_act V.q_pos V.q_last V.q_cts] in *.
    split.
    - eexists; split; [reflexivity|].
      split. { intros; lia. }
      split. { intros; lia. }
      split.
      { intros _ pre q1 rest Hst Htr. destruct Hst as [(_ & Ep & Eq1) | (R1 & _)]; [|lia].
        subst pre q1. simpl in Htr. subst rest. exists rc. rewrite Erest.
        split; [|split; [exact Eres|]].
        - rewrite !map_app. cbn [D.q_ts D.q_err D.q_rdy D.q_act D.q_pos D.q_last D.q_cts].
          destruct (ts =? 0), (rc =? 0); reflexivity.
        - intros Hok. rewrite (Eq' Hok). reflexivity. }
      split. { intros; lia. }
      split. { cbn [tq D.q_last D.q_pos]. exact Pres. }
      split.
      { intros Hne. destruct (Z.eq_dec rc 0) as [Hok | Hok];
          [|rewrite (proj2 (Z.eqb_neq rc 0) Hok) in Eres; contradiction].
        rewrite (Eq' Hok). cbn [tq D.q_err D.q_rdy D.q_ts]. unfold D.flag. auto. }
      intros; lia.
    - rewrite Erest, !existsb_app. rewrite Eres.
      destruct (ts =? 0), (rc =? 0); reflexivity. }
  (* rev ready: recv is called *)
  destruct (Pread Heq R1) as (n & out & rdy' & ts' & rest & Etr & Hpos). subst tr'.
  inversion Wf as [|? ? Wh Wr]. destruct Wh as (Hn & Fr' & Ft').
  destruct (Z_lt_le_dec 0 n) as [Npos | Nle].
  { (* n bytes read *)
    destruct (Hpos Npos) as (Er & Erest & Hcap & Eq' & Hsub & Hbs). subst res q'.
    rewrite Erest in *.
    split.
    - eexists; split; [reflexivity|].
      split. { intros; lia. }
      split.
      { intros _ _. exists n, out, rdy', ts', []. split; [reflexivity|].
        intros _. cbn [tq D.q_cts]. cbn [V.q_cts] in Hsub, Hbs. auto 10. }
      split.
      { intros _ pre q1 rest0 Hst Htr. destruct Hst as [(R0 & _) | (_ & out1 & rdy1 & ts1 & Ep & Eq1)]; [lia|].
        subst pre. simpl in Htr. inversion Htr; subst; unfold NGX_AGAIN in *; exfalso; lia. }
      split. { intros _ _ n0 out0 rdy0 ts0 rest0 Htr Hn0. simpl in Htr. inversion Htr; subst; unfold NGX_AGAIN in *; exfalso; lia. }
      split. { cbn [tq D.q_last D.q_pos]. exact Pres. }
      split. { intros _. cbn [tq D.q_err D.q_rdy D.q_ts]. unfold D.flag. auto. }
      intros _ _ n0 out0 rdy0 ts0 rest0 Htr. simpl in Htr. inversion Htr; subst; unfold NGX_AGAIN in *; lia.
    - simpl. symmetry. apply Z.eqb_neq. lia. }
  destruct Hn as [nA | Hn'].
  { (* NGX_AGAIN *)
    subst n.
    specialize (Pagain Heq [V.EvRecv (D.f_c F) (offset_val last (D.x_st S)) (D.x_cap S - last) (-2) out rdy' ts']
                  (V.RQ err rdy' ts' act pos last (sublist 0 last cts ++ out)) rest).
    destruct Pagain as (rc & Erest & Eres & Eq').
    { right. split; [exact R1|]. exists out, rdy', ts'. split; reflexivity. }
    { reflexivity. }
    cbn [V.q_ts V.q_err V.q_rdy V.q_act V.q_pos V.q_last V.q_cts] in *.
    split.
    - eexists; split; [reflexivity|].
      split. { intros; lia. }
      split.
      { intros _ _. exists (-2), out, rdy', ts', (map (tev S) rest). split; [reflexivity|]. intros; lia. }
      split.
      { intros _ pre q1 rest0 Hst Htr. destruct Hst as [(R0 & _) | (_ & out1 & rdy1 & ts1 & Ep & Eq1)]; [lia|].
        subst pre q1. simpl in Htr. inversion Htr; subst out1 rdy1 ts1 rest0. exists rc. rewrite Erest.
        split; [|split; [exact Eres|]].
        - rewrite !map_app. cbn [D.q_ts D.q_err D.q_rdy D.q_act D.q_pos D.q_last D.q_cts].
          destruct (ts' =? 0), (rc =? 0); reflexivity.
        - intros Hok. rewrite (Eq' Hok). reflexivity. }
      split. { intros _ _ n0 out0 rdy0 ts0 rest0 Htr Hn0. simpl in Htr. inversion Htr; subst; unfold NGX_AGAIN in *; exfalso; lia. }
      split. { cbn [tq D.q_last D.q_pos]. exact Pres. }
      split.
      { intros Hne. destruct (Z.eq_dec rc 0) as [Hok | Hok];
          [|rewrite (proj2 (Z.eqb_neq rc 0) Hok) in Eres; contradiction].
        rewrite (Eq' Hok). cbn [tq D.q_err D.q_rdy D.q_ts]. unfold D.flag. auto. }
      intros _ _ n0 out0 rdy0 ts0 rest0 Htr. simpl in Htr. inversion Htr; subst. unfold NGX_AGAIN; auto.
    - simpl. rewrite Erest, !existsb_app. rewrite Eres.
      destruct (ts' =? 0), (rc =? 0); reflexivity. }
  (* 0 or NGX_ERROR: closed *)
  unfold D.NGX_ERROR in Hn'.
  assert (Hc0 : n = 0 \/ n = -1) by lia.
  destruct (Pclosed Heq R1 n out rdy' ts' rest eq_refl Hc0) as (Er & Erest).
  split.
  - eexists; split; [reflexivity|].
    split. { intros; lia. }
    split.
    { intros _ _. exists n, out, rdy', ts', (map (tev S) rest). split; [reflexivity|]. intros; lia. }
    split.
    { intros _ pre q1 rest0 Hst Htr. destruct Hst as [(R0 & _) | (_ & out1 & rdy1 & ts1 & Ep & Eq1)]; [lia|].
      subst pre. simpl in Htr. inversion Htr; subst; unfold NGX_AGAIN in *; exfalso; lia. }
    split.
    { intros _ _ n0 out0 rdy0 ts0 rest0 Htr Hn0. simpl in Htr. inversion Htr; subst n0 out0 rdy0 ts0 rest0.
      split; [exact Er|]. rewrite Erest, map_app. rewrite <- Hm, <- Ha.
      destruct (_ && _)%bool; reflexivity. }
    split. { exact Pres. }
    split. { intros Hne. contradiction. }
    intros _ _ n0 out0 rdy0 ts0 rest0 Htr. simpl in Htr. inversion Htr; subst; unfold NGX_AGAIN, D.NGX_ERROR in *; lia.
  - simpl. rewrite Erest, existsb_app. subst res. simpl.
    rewrite Bool.orb_true_r. reflexivity.
Qed.

Notation fat := (@field_at D.CompSpecs).
Notation dat := (@data_at D.CompSpecs).

#[local] Instance CCE : change_composite_env V.CompSpecs D.CompSpecs.
Proof. make_cs_preserve V.CompSpecs D.CompSpecs. Defined.

Ltac to_caller :=
  repeat match goal with
  | |- context [@field_at V.CompSpecs ?sh ?t ?gfs ?v ?p] =>
      erewrite (@field_at_change_composite V.CompSpecs D.CompSpecs CCE sh t gfs v);
        [| apply JMeq_refl | reflexivity]
  | |- context [@data_at V.CompSpecs ?sh ?t ?v ?p] =>
      erewrite (@data_at_change_composite V.CompSpecs D.CompSpecs CCE sh t v);
        [| apply JMeq_refl | reflexivity]
  end.

Section Link.
Variable rec : list D.ev -> mpred.
Variables (t : Z) (rd_msg rd_act : val) (shs : share).
Variable K : val -> globals -> mpred.

(** What of the caller's [REQ] the callee's [req_at] does not own: the
    other fields of [*r], [c->data], [c->timedout], [rev->data],
    [rev->timedout], [rev->handler] and the padding before it, the rest of
    [*r->header_in] and [aux_at] (CL2-04). *)
Definition REST (F : D.fx) (S : D.xs) : mpred :=
  let r := D.f_r F in let L := D.x_L S in let P := D.x_P S in
  fold_right_sepcon
  [ fat Tsh D.t_req (DOT C._pool) (D.f_pool F) r;
    fat Tsh D.t_req (DOT C._headers_in DOT C._headers) (D.l_list L) r;
    fat Tsh D.t_req (DOT C._headers_in DOT C._server) (D.l_srv L) r;
    fat Tsh D.t_req (DOT C._method) (D.p_method P) r;
    fat Tsh D.t_req (DOT C._http_version) (D.p_ver P) r;
    fat Tsh D.t_req (DOT C._request_line) (D.l_line L) r;
    fat Tsh D.t_req (DOT C._method_name) (D.l_mname L) r;
    fat Tsh D.t_req (DOT C._http_protocol) (D.l_hplen L, D.p_hp P) r;
    fat Tsh D.t_req (DOT C._schema) (D.l_schema L) r;
    fat Tsh D.t_req (DOT C._request_length) (D.l_len L) r;
    fat Tsh D.t_req (DOT C._port) (D.l_port L) r;
    fat Tsh D.t_req (DOT C._complex_uri) (D.p_cx P) r;
    fat Tsh D.t_req (DOT C._quoted_uri) (D.p_qu P) r;
    fat Tsh D.t_req (DOT C._plus_in_uri) (D.p_pl P) r;
    fat Tsh D.t_req (DOT C._empty_path_in_uri) (D.p_em P) r;
    fat Tsh D.t_req (DOT C._state) (D.p_state P) r;
    fat Tsh D.t_req (DOT C._uri_start) (D.p_us P) r;
    fat Tsh D.t_req (DOT C._uri_end) (D.p_ue P) r;
    fat Tsh D.t_req (DOT C._uri_ext) (D.p_ux P) r;
    fat Tsh D.t_req (DOT C._args_start) (D.p_as P) r;
    fat Tsh D.t_req (DOT C._request_start) (D.p_rs P) r;
    fat Tsh D.t_req (DOT C._request_end) (D.p_re P) r;
    fat Tsh D.t_req (DOT C._method_end) (D.p_me P) r;
    fat Tsh D.t_req (DOT C._schema_start) (D.p_ss P) r;
    fat Tsh D.t_req (DOT C._schema_end) (D.p_se P) r;
    fat Tsh D.t_req (DOT C._host_start) (D.p_hs P) r;
    fat Tsh D.t_req (DOT C._host_end) (D.p_he P) r;
    fat Tsh D.t_req (DOT C._http_minor) (D.p_minor P) r;
    fat Tsh D.t_req (DOT C._http_major) (D.p_major P) r;
    fat Tsh D.t_conn (DOT C._data) (D.f_r F) (D.f_c F);
    fat Tsh D.t_conn (DOT C._timedout) (D.vi (D.x_ctmo S)) (D.f_c F);
    fat Tsh D.t_ev (DOT C._data) (D.f_c F) (D.f_rev F);
    fat Tsh D.t_ev (DOT C._timedout) (D.vi (D.f_etmo F)) (D.f_rev F);
    fat Tsh D.t_ev (DOT C._handler) (D.x_hdl S) (D.f_rev F);
    spacer Tsh 20 24 (D.f_rev F); D.brest_at (D.x_hb S); D.aux_at F ].

(** The callee's [rec], for one call of the caller's: the caller's trace
    [tr0] extended by the callee's events read in the caller's terms;
    the facts recv's contract gives of each call; and, until finalize or
    close takes the request, the rest of the caller's [REQ]. *)
Definition R (F : D.fx) (S : D.xs) (tr0 : list D.ev) (l : list V.ev) : mpred :=
  !!(Forall wf_ev l) &&
  (rec (tr0 ++ map (tev S) l) * (if existsb term_ev l then emp else REST F S)).

(** The caller's [CONF sc gv] for this call edge: what the callee reads
    through [r->srv_conf] = [sc], the core module's index, the format string,
    and the callee's string literals named as the caller's [RD] names
    them; [K] is the rest of the configuration. *)
Definition RCONF (sc : val) (gv : globals) : mpred :=
  EX ci : Z, EX confs : list val, EX cscf : val,
  !!(readable_share shs /\ 0 <= ci < Zlength confs /\ Znth ci confs = cscf /\
     0 <= t <= Int64.max_unsigned /\
     gv RC._ngx_rrh_fmt_closed = rd_msg /\ gv RC._ngx_rrh_action = rd_act) &&
  (@data_at V.CompSpecs shs V.t_mod (Vlong (Int64.repr ci)) (gv RC._ngx_http_core_module) *
   @data_at V.CompSpecs shs (tarray (tptr tvoid) (Zlength confs)) confs sc *
   V.cscf_at shs t cscf * @cstring V.CompSpecs shs V.msg_closed (gv RC._ngx_rrh_fmt_closed) * K sc gv).

(** The callee's two strings are named arrays ([ngx_rrh_fmt_closed],
    [ngx_rrh_action]; note 6 of its C copy), not string literals: their
    names are none of the caller's eight literals, which [D.GLOB] holds at
    [gv ___stringlit_k] with the caller's messages.  With the literals the
    callee's format string was at [gv ___stringlit_1] too, and [RCONF]'s
    [cstring] and [GLOB]'s were two strings at one name in the frame of the
    call: the instantiated precondition was unsatisfiable. *)
Lemma rd_names_apart :
  Forall (fun i => i <> RC._ngx_rrh_fmt_closed /\ i <> RC._ngx_rrh_action)
    [C.___stringlit_1; C.___stringlit_2; C.___stringlit_3; C.___stringlit_4;
     C.___stringlit_5; C.___stringlit_6; C.___stringlit_7; C.___stringlit_8].
Proof. repeat constructor; intro H; vm_compute in H; discriminate. Qed.

Lemma recv_link F S tr0 :
  funspec_sub (D.recv_spec rec) (V.recv_spec (R F S tr0)).
Proof.
  apply NDsubsume_subsume. { split; reflexivity. }
  split; [split; reflexivity|].
  intros (((((((((((((sh, c), rev), fp), lg), err), rdy), ts), lvl), act), buf), size), cts), tr) [g args].
  simpl. normalize. unfold_for_go_lower. simpl. normalize.
  Exists (sh, c, rev, fp, lg, err, rdy, ts, lvl, act, buf, Zlength cts, cts, tr0 ++ map (tev S) tr)
         (if existsb term_ev tr then emp else REST F S).
  simpl. unfold_for_go_lower. simpl. normalize.
  unfold R at 1. Intros.
  apply andp_right.
  2:{ unfold V.conn_at, V.ev_at, V.log_at, D.rcv_conn, D.rcv_ev. to_caller. unfold D.vl. cancel. }
  apply prop_right. split; [|split; [split; [assumption|]; repeat split; rep_lia | reflexivity]].
  intros rho'. Intros n out rdy' ts'. Exists n out rdy' ts'.
  unfold V.conn_at, V.ev_at, V.log_at, D.rcv_conn, D.rcv_ev, R. to_caller.
  rewrite map_app, existsb_app, <- app_assoc. simpl. rewrite Bool.orb_false_r.
  unfold V.NGX_AGAIN, V.NGX_ERROR, NGX_AGAIN, D.NGX_ERROR, D.vl, V.flag, D.flag in *.
  entailer!.
  apply Forall_app. split; [assumption|]. constructor; [|constructor].
  simpl. unfold D.flag, NGX_AGAIN, D.NGX_ERROR. repeat split; auto; lia.
Qed.

Section DS.
#[local] Existing Instance D.CompSpecs.
Lemma ev_split (F : D.fx) (S : D.xs) :
  D.ev_at F S =
  fat Tsh D.t_ev (DOT C._data) (D.f_c F) (D.f_rev F) *
  fat Tsh D.t_ev (DOT C._ready) (D.vi (D.q_rdy (D.x_q S))) (D.f_rev F) *
  fat Tsh D.t_ev (DOT C._timedout) (D.vi (D.f_etmo F)) (D.f_rev F) *
  fat Tsh D.t_ev (DOT C._timer_set) (D.vi (D.q_ts (D.x_q S))) (D.f_rev F) *
  spacer Tsh 20 24 (D.f_rev F) *
  fat Tsh D.t_ev (DOT C._handler) (D.x_hdl S) (D.f_rev F).
Proof.
  unfold D.ev_at, D.t_ev. unfold_data_at (data_at _ _ _ _). apply pred_ext; cancel.
Qed.
End DS.

Lemma req_pre F S :
  D.REQ F S |-- REST F S * V.req_at Tsh (fx_of F S) (qt (D.x_q S)).
Proof.
  unfold D.REQ, D.REQL, REST, V.req_at, V.conn_at, V.ev_at, V.log_at,
    D.conn_at, D.log_at, D.buf_at, D.cts_at, fx_of, qt.
  rewrite ev_split.
  cbn [fold_right_sepcon V.f_r V.f_c V.f_rev V.f_lg V.f_hb V.f_st V.f_cap V.f_fp V.f_sc V.f_lvl
       V.q_err V.q_rdy V.q_ts V.q_act V.q_pos V.q_last V.q_cts].
  to_caller. unfold D.vi, D.vl. cancel.
Qed.

Lemma req_post F S q :
  REST F S * V.req_at Tsh (fx_of F S) q |-- D.REQ F (D.with_q S (tq q)).
Proof.
  unfold D.REQ, D.REQL, REST, V.req_at, V.conn_at, V.ev_at, V.log_at,
    D.conn_at, D.log_at, D.buf_at, D.cts_at, fx_of, D.with_q, tq.
  rewrite ev_split.
  cbn [fold_right_sepcon V.f_r V.f_c V.f_rev V.f_lg V.f_hb V.f_st V.f_cap V.f_fp V.f_sc V.f_lvl
       D.x_q D.x_hb D.x_st D.x_cap D.x_ctmo D.x_hdl D.x_L D.x_P
       D.q_err D.q_rdy D.q_ts D.q_act D.q_pos D.q_last D.q_cts].
  to_caller. unfold D.vi, D.vl. cancel.
Qed.

Lemma R_nil F S tr : R F S tr [] = rec tr * REST F S.
Proof.
  unfold R. simpl. rewrite app_nil_r. rewrite prop_true_andp by constructor. reflexivity.
Qed.

(** ** The link *)

(** The caller's witnesses of [read_spec]. *)
Definition W : Type := (D.fx * D.xs * list D.ev * globals)%type.
Definition Rw (w : W) : list V.ev -> mpred :=
  match w with (F, Sx, tr, _) => R F Sx tr end.

(** One of the callee's callee contracts, for every call of the caller:
    their intersection over the caller's witnesses. *)
Definition GI (s : (list V.ev -> mpred) -> ident * funspec)
  (H1 : forall w, typesig_of_funspec (snd (s (Rw w))) = typesig_of_funspec (snd (s (fun _ => emp))))
  (H2 : forall w, callingconvention_of_funspec (snd (s (Rw w))) =
                  callingconvention_of_funspec (snd (s (fun _ => emp)))) : ident * funspec :=
  (fst (s (fun _ => emp)), general_intersection (fun w => snd (s (Rw w))) H1 H2).

Definition Gl : funspecs :=
  [GI V.add_timer_spec (fun _ => eq_refl) (fun _ => eq_refl);
   GI V.handle_read_spec (fun _ => eq_refl) (fun _ => eq_refl);
   GI V.finalize_spec (fun _ => eq_refl) (fun _ => eq_refl);
   GI V.close_spec (fun _ => eq_refl) (fun _ => eq_refl);
   GI V.log_spec (fun _ => eq_refl) (fun _ => eq_refl);
   GI V.ngx_http_read_request_header_spec (fun _ => eq_refl) (fun _ => eq_refl)].

Lemma Gl_sub w : tycontext_subVG V.Vprog (V.Gprog (Rw w)) V.Vprog Gl.
Proof.
  apply subVG_pw; [reflexivity|]. unfold V.Gprog, Gl.
  repeat (apply Forall2_cons;
    [unfold GI; cbn [snd]; apply funspec_sub_iff;
     match goal with |- seplog.funspec_sub (general_intersection ?phi ?H1 ?H2) _ =>
       exact (generalintersection_sub phi H1 H2 _ eq_refl w) end|]).
  apply Forall2_nil.
Qed.

(** L1: the body of ngx_http_read_request_header, verified against its own
    contract in its own unit, satisfies the contract the caller assumed
    ([D.read_spec]) with [CONF := RCONF], for every [rec], under [Gl]: the
    callee's callee contracts, each for every call of the caller. *)
Theorem body_read_as_caller :
  @semax_body V.Vprog Gl V.CompSpecs RC.f_ngx_http_read_request_header (D.read_spec rec RCONF t rd_msg rd_act).
Proof.
  unfold D.read_spec.
  match goal with |- semax_body _ _ _ (?i, NDmk_funspec ?sig ?cc ?Wt ?P ?Q) =>
    apply (semax_body_witnesswise V.Vprog Gl _ i sig cc Wt P Q
             (fun w => V.Gprog (Rw w)) (fun w => snd (V.ngx_http_read_request_header_spec (Rw w)))) end.
  6:{ compute. repeat constructor; simpl; intuition discriminate. }
  1,2: reflexivity.
  1: intros w; exact (Verif_read_header.body_ngx_http_read_request_header (Rw w)).
  1: exact Gl_sub.
  intros (((F, Sx), tr), gv).
  apply NDsubsume_subsume. { split; reflexivity. }
  split; [split; reflexivity|].
  intros [] [g args].
  simpl. normalize. unfold_for_go_lower. simpl. normalize.
  unfold RCONF at 1. Intros ci confs cscf.
  sep_apply (D.func_ptr'_dup (D.recv_spec rec) (D.f_fp F)).
  Exists (Tsh, shs, fx_of F Sx, qt (D.x_q Sx), ci, confs, cscf, t, gv, @nil V.ev)
         (func_ptr' (D.recv_spec rec) (D.f_fp F) * K (D.f_sc F) gv).
  simpl. unfold_for_go_lower. simpl. normalize.
  apply andp_right.
  2:{ sep_apply (req_pre F Sx). rewrite R_nil.
      sep_apply (func_ptr'_mono (v := D.f_fp F) (recv_link F Sx tr)).
      entailer!. }
  apply prop_right.
  split; [|split; [|split; [reflexivity | split; [assumption | exact I]]]].
  2:{ split; [apply writable_share_top|]. repeat (split; [assumption|]). split; [lia|]. repeat (split; [assumption|]). exact I. }
  intros rho'. Intros res tr' q'.
  unfold R at 1. Intros.
  edestruct (rd_of t gv rd_msg rd_act F Sx res tr' q') as [HRD Hterm]; try eassumption.
  Exists res (map (tev Sx) tr') (D.with_q Sx (tq q')).
  unfold RCONF. Exists ci confs cscf.
  rewrite Hterm. change V.NGX_ERROR with D.NGX_ERROR.
  destruct (res =? D.NGX_ERROR).
  - unfold D.vl. entailer!.
  - sep_apply (req_post F Sx q'). unfold D.vl. entailer!.
Qed.

(** L2: one struct definition (UL02).  The two units' composite
    environments are different subsets of the shim's (each has the structs
    its C uses; the caller's lacks [ngx_module_t], [ngx_bufs_t] and
    [ngx_http_core_srv_conf_t]), so the common environment is the shim's
    whole one ([ShimEnv], UL09): both are contained in it, the callee's body
    satisfies the caller's contract in it, and so does the caller's body
    (its proof lifted from its own environment). *)
Lemma cs_sub_callee : cspecs_sub V.CompSpecs ShimEnv.CompSpecs.
Proof. ShimEnv.shim_sub. Qed.
Lemma cs_sub_caller : cspecs_sub D.CompSpecs ShimEnv.CompSpecs.
Proof. ShimEnv.shim_sub. Qed.

Corollary body_read_shared_env :
  @semax_body V.Vprog Gl ShimEnv.CompSpecs RC.f_ngx_http_read_request_header
    (D.read_spec rec RCONF t rd_msg rd_act).
Proof.
  eapply semax_body_cenv_sub; [exact cs_sub_callee | | exact body_read_as_caller].
  simpl. repeat constructor.
Qed.

Corollary body_process_line_shared_env :
  @semax_body D.Vprog (D.Gprog rec RCONF t rd_msg rd_act) ShimEnv.CompSpecs
    C.f_ngx_http_process_request_line (D.process_line_spec rec RCONF t rd_msg rd_act).
Proof.
  eapply semax_body_cenv_sub; [exact cs_sub_caller | |
    exact (Verif_process_line.body_ngx_http_process_request_line rec RCONF t rd_msg rd_act)].
  simpl. repeat constructor.
Qed.

End Link.
