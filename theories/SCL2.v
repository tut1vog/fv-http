(** * SC01-SC04, SC07 (file SCL2): the four TD-L2 claims against SD 1.0 and HS

    For each claim of TD-L2 this file states what the local witness gives
    on the frozen SD 1.0 ([SDAudit.BoundaryViolation] of a hop, the
    observation of [SCHS.hobs] / [HSDomain.pi]) and how it stands to the
    HS protocol domain ([HSProto.ProtoExec]).  The witnesses are the TD
    ones, unchanged ([TSL2.kw], [H2Stream.front_progressive] on
    [H2Stream.fl_cl0], the L2-3 payload, [NgxNgx.uri_write]).

    The SD 1.0 writer of a hop is the component that wrote the bytes, with
    one writer message per message it *meant* to send: the nginx front's
    forwarded request, the HTTP/2 front's translation of one HTTP/2
    message, the client's request, nginx's request built from one client
    request.  That segmentation is information each local model already
    has (each witness applies the component to one message); it is the
    only choice this file makes, and [SCHS.pi_hobs] shows it is HS-I's
    choice for PAIR executions.

    - L2-1 ([sc01_iff], [sc01_family], [sc01_rfc_family]): on the v0.6
      witness the SD 1.0 hop of (nginx front, back end with deviation d,
      strict) has a boundary violation exactly when d skips the content of
      POST /x.  Over the whole write class, every deviation is SD 1.0-safe
      on the writes it does not skip ([sc01_family]), and the RFC back end
      on all of nginx's writes ([sc01_rfc_family]).
    - L2-2 ([sc02_violation], [sc02_capped_safe]): the progressive HTTP/2
      front's output, read by an RFC back end in the protocol family, has
      a boundary violation; capped, it has none.  By HS, the output is not
      a [SpecSends] message ([sc02_not_sends]).
    - L2-3 ([sc03_proxy_violation], [sc03_server_safe]): on the client's
      bytes the proxy hop (skips GET content) has a boundary violation,
      the server hop has none; the proxy is outside [ProtoRecv]
      ([sc03_not_proto]) and the client's request is [SpecSends]
      ([sc03_sends]).  The claim's consequence (a response taken for the
      wrong resource) is not an SD 1.0 property and not in the model.
    - L2-4 ([sc04_violation]): nginx's request built from the decoded
      [$uri] is read as two requests by an RFC back end; by HS it is not
      [SpecSends] ([sc04_not_sends]).  Fixed instance only.

    No new axioms. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono Sound Complete Main Ambiguity ReqFwd ReqFwdDev
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDCore HSDomain HSSpec HSExec HSCons HSProto SCHS SCPair.
From FvHttp Require TSCand TSL2 BodyDev Kettle NgxReq H2Stream H2Msg H2Trans NgxNgx Pair Refine.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** Two shapes of one-write hops *)

Lemma xc_one x : xc [x] = [length x].
Proof. unfold xc, xlen. cbn. rewrite app_nil_r. reflexivity. Qed.

(** One write, two takes, the second starting inside the write. *)
Lemma bv_two x be fuel a b : rends be fuel 0 (xs [x]) = [a; b] -> 0 < a -> BoundaryViolation (hobs [x] be fuel).
Proof.
  intros E Ha. left. unfold hobs. rewrite E, xc_one. intros H.
  destruct (H (RM a (iv a b))) as (w & Iw & A & _).
  - unfold h1_r, ms, prev. cbn. auto.
  - unfold h1_w in Iw. cbn in Iw. destruct Iw as [<-|[]]. cbn in A. lia.
Qed.

(** One write, one take, ending at the end of the write. *)
Lemma safe_one x be fuel : 0 < length x -> rends be fuel 0 (xs [x]) = [length x] ->
  HopSI (hobs [x] be fuel) /\ Exclusive (hr (hobs [x] be fuel)).
Proof.
  intros L E. unfold hobs. rewrite E, xc_one.
  apply (hop_firstn_boundary [length x] 1); [|cbn; lia].
  intros j Lj. cbn in Lj. destruct j as [|j]; [cbn; exact L|lia].
Qed.

(** ** L2-1 (SC01) *)

Definition s_POST := Pair.s2b "POST".
Definition s_x := Pair.s2b "/x".

Lemma xspec_kw d : BodyDev.be_xspec d strict (qstream [TSL2.kw]) =
  if BodyDev.bd_skip d s_POST s_x then Some (s_POST, s_x, [], Kettle.w_prefix)
  else Some (s_POST, s_x, Kettle.w_prefix, []).
Proof.
  unfold BodyDev.be_xspec. destruct (spec strict (qstream [TSL2.kw])) as [r rest c| |] eqn:E;
    [|vm_compute in E; discriminate E|vm_compute in E; discriminate E].
  assert (Hr : req_method r = s_POST /\ req_target r = s_x /\ req_body r = Kettle.w_prefix /\ rest = [] /\
               field_values s_transfer_encoding (req_fields r) = [])
    by (vm_compute in E; injection E; intros; subst; vm_compute; repeat split).
  destruct Hr as (Hm & Ht & Hb & -> & Hte).
  unfold BodyDev.skips. rewrite Hm, Ht, Hte, Hb.
  replace (negb (bytes_eqb s_POST s_CONNECT)) with true by (vm_compute; reflexivity).
  cbn [is_nil_list]. rewrite !andb_true_r. rewrite app_nil_r. reflexivity.
Qed.

Lemma xspec_prefix d : BodyDev.be_xspec d strict Kettle.w_prefix =
  Some (Pair.s2b "GET", Pair.s2b "/evil", [], []).
Proof.
  unfold BodyDev.be_xspec. destruct (spec strict Kettle.w_prefix) as [r rest c| |] eqn:E;
    [|vm_compute in E; discriminate E|vm_compute in E; discriminate E].
  assert (Hr : req_method r = Pair.s2b "GET" /\ req_target r = Pair.s2b "/evil" /\ req_body r = [] /\ rest = [])
    by (vm_compute in E; injection E; intros; subst; repeat split).
  destruct Hr as (Hm & Ht & Hb & ->). rewrite Hm, Ht, Hb.
  destruct (BodyDev.skips _ _ _ _); reflexivity.
Qed.

Lemma xspec_nil d : BodyDev.be_xspec d strict [] = None.
Proof. unfold BodyDev.be_xspec. rewrite spec_nil. reflexivity. Qed.

Lemma kw_xs : xs [qw_bytes TSL2.kw] = qstream [TSL2.kw].
Proof. reflexivity. Qed.

Lemma rends_kw_skip d : BodyDev.bd_skip d s_POST s_x = true ->
  rends (BodyDev.be_xspec d strict) 3 0 (xs [qw_bytes TSL2.kw]) = [53; 84].
Proof.
  intros S. rewrite kw_xs. cbn [rends]. rewrite xspec_kw, S. rewrite xspec_prefix, xspec_nil.
  vm_compute. reflexivity.
Qed.

Lemma kw_xok d : BodyDev.bd_skip d s_POST s_x = false -> BodyDev.qw_xok d TSL2.kw.
Proof.
  intros S. split; [apply qw_ok_ctl_wider, Pair.ngx_front_ok, (proj1 TSL2.kw_front)|].
  left. replace (qw_m TSL2.kw) with s_POST by (vm_compute; reflexivity).
  replace (qw_t TSL2.kw) with s_x by (vm_compute; reflexivity). exact S.
Qed.

(** Over the whole write class: a back end with deviation [d] keeps SD 1.0
    boundary integrity on every connection of writes it does not skip, or
    whose content is empty. *)
Theorem sc01_family d q ws fuel : Forall (BodyDev.qw_xok d) ws ->
  SD10pos ws (BodyDev.be_xspec d q) fuel.
Proof. intros H. exact (pi_boundary_on _ ws _ fuel H (BodyDev.faithful_xspec d q)). Qed.

(** [TSL2R.sd_contrast]'s safe side, on SD 1.0 and over all of nginx's
    writes, not only the witness. *)
Theorem sc01_rfc_family ws fuel : Forall Pair.ngx_front ws -> SD10pos ws (be_spec strict) fuel.
Proof.
  intros H. exact (pi_boundary ws _ fuel (Forall_impl _ Pair.ngx_front_ok H) (faithful_spec strict)).
Qed.

Theorem sc01_skip_violation d : BodyDev.bd_skip d s_POST s_x = true ->
  BoundaryViolation (pi [TSL2.kw] (BodyDev.be_xspec d strict) 3).
Proof.
  intros S. rewrite pi_hobs. cbn [map]. apply (bv_two _ _ _ 53 84); [exact (rends_kw_skip d S)|lia].
Qed.

(** On the v0.6 witness the SD 1.0 verdict depends on exactly the bit the
    TD mechanism names ([TSL2.cl0_iff_skip] at the level of views). *)
Theorem sc01_iff d :
  BoundaryViolation (pi [TSL2.kw] (BodyDev.be_xspec d strict) 3) <-> BodyDev.bd_skip d s_POST s_x = true.
Proof.
  destruct (BodyDev.bd_skip d s_POST s_x) eqn:S; split; intros H; auto.
  - exact (sc01_skip_violation d S).
  - exfalso. apply (sd10_of_pos _ _ _ (sc01_family d strict [TSL2.kw] 3 (Forall_cons _ (kw_xok d S) (Forall_nil _)))).
    exact H.
  - discriminate H.
Qed.

(** The TD-Σ predicate and SD 1.0 fail together on the witness.  The first
    half is the statement of [TSL2R.skip_sd] (#600), reproved here from
    [TSL2] because that file is not in this baseline. *)
Theorem sc01_both d : BodyDev.bd_skip d s_POST s_x = true ->
  ~ TSCand.SD TSCand.MDEV (TSCand.sys TSCand.MDEV (Pair.ngx_front, d, strict)) /\
  BoundaryViolation (pi [TSL2.kw] (BodyDev.be_xspec d strict) 3).
Proof.
  intros S. split; [|exact (sc01_skip_violation d S)].
  intros H. destruct TSL2.kw_front as [Fw _].
  destruct (H 3 [TSL2.kw] (Forall_cons _ Fw (Forall_nil _))) as (k & _ & K).
  cbn [TSCand.sys TSCand.SD TSCand.SD_pair fst snd] in K. unfold Refine.observed in K.
  rewrite TSL2.cl0_iff_skip in K. change (Pair.s2b "POST") with s_POST in K. change (Pair.s2b "/x") with s_x in K.
  rewrite S in K. unfold TSL2.two in K.
  destruct k as [|[|k]]; cbn in K; discriminate.
Qed.

(** The deviating back end is not in the HS recipient family. *)
Theorem sc01_not_proto d : BodyDev.bd_skip d s_POST s_x = true -> ~ ProtoRecv (BodyDev.be_xspec d strict).
Proof.
  intros S (q & _ & E).
  pose proof (f_equal (fun f => f (qstream [TSL2.kw])) E) as H. cbn beta in H.
  rewrite xspec_kw, S in H. unfold be_spec in H.
  destruct (spec q (qstream [TSL2.kw])) as [r rest c| |] eqn:Es; try discriminate.
  injection H as _ _ _ Hr. apply spec_accept in Es.
  destruct (spec strict (qstream [TSL2.kw])) as [r' rest' c'|s|] eqn:E2; try (vm_compute in E2; discriminate E2).
  assert (rest' = []) as -> by (vm_compute in E2; injection E2; intros; subst; reflexivity).
  apply spec_accept in E2.
  destruct (req_unique _ _ _ _ _ _ _ _ _ Es E2) as (_ & Er). rewrite Er in Hr.
  vm_compute in Hr. discriminate Hr.
Qed.

(** The bytes nginx forwards are a byte-level specification message. *)
Theorem sc01_kw_sends : SpecSends (qw_bytes TSL2.kw).
Proof.
  exists s_POST, s_x, [Pair.s2b "Host:backend"; Pair.s2b "Content-Length:31"],
         [(Pair.s2b "Host", Pair.s2b "backend"); (Pair.s2b "Content-Length", Pair.s2b "31")],
         Kettle.w_prefix, Kettle.w_prefix, [].
  split; [vm_compute; reflexivity|].
  split; [apply matchb_spec; vm_compute; reflexivity|].
  split; [apply matchb_spec; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [constructor; [apply matchb_spec; vm_compute; reflexivity|constructor; [apply matchb_spec; vm_compute; reflexivity|constructor]]|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; lia|].
  split; [apply Forall_forall; intros v Hv; vm_compute in Hv; destruct Hv as [<-|[]]; apply matchb_spec; vm_compute; reflexivity|].
  split; [intros H; exfalso; apply H; vm_compute; reflexivity|].
  apply (BB_length _ _ 31 Kettle.w_prefix []).
  - vm_compute. reflexivity.
  - intros H. vm_compute in H. discriminate H.
  - apply Forall_forall; intros v Hv; vm_compute in Hv; destruct Hv as [<-|[]]; apply matchb_spec; vm_compute; reflexivity.
  - apply Forall_forall; intros v Hv; vm_compute in Hv; destruct Hv as [<-|[]]; vm_compute; reflexivity.
  - rewrite app_nil_r. reflexivity.
  - vm_compute. reflexivity.
Qed.

(** SC07 for L2-1.  The RFC contrast execution is covered by HS and its
    SD 1.0 safety is [hs_proto_no]'s; the violating execution is covered
    by no [ProtoExec] execution, and with the writer in [SpecSends] HS
    itself places the fault on the reader. *)
Theorem sc07_l21 d : BodyDev.bd_skip d s_POST s_x = true ->
  (exists t, ProtoExec t /\ ce_n t = 0 /\ cobs t 0 = pi [TSL2.kw] (be_spec strict) 3) /\
  SD10 [TSL2.kw] (be_spec strict) 3 /\
  ~ (exists t k, ProtoExec t /\ k <= ce_n t /\ cobs t k = pi [TSL2.kw] (BodyDev.be_xspec d strict) 3) /\
  ~ ProtoRecv (BodyDev.be_xspec d strict).
Proof.
  intros S.
  assert (Hw : Forall (fun w => SpecSends (qw_bytes w)) [TSL2.kw]) by (constructor; [exact sc01_kw_sends|constructor]).
  assert (Hr : ProtoRecv (be_spec strict)) by (exists strict; split; reflexivity).
  split.
  - rewrite pi_hobs. apply sc07_cover; [exact (proj2 (Forall_map _ _ _) Hw)|exact Hr].
  - split; [exact (sc07_transfer_pi _ _ 3 Hw Hr)|]. split.
    + exact (sc07_nogo _ (sc01_skip_violation d S)).
    + apply (sc07_reader_of_writer [qw_bytes TSL2.kw] _ 3).
      * pose proof (sc01_skip_violation d S) as B. rewrite pi_hobs in B. exact B.
      * exact (proj2 (Forall_map _ _ _) Hw).
Qed.

(** ** L2-2 (SC02) *)

Definition x2 : bytes :=
  match H2Stream.front_progressive H2Msg.p_loose false H2Trans.t_base H2Stream.fl_cl0 [H2Trans.evil_request] [] with
  | Some (x, _) => x | None => [] end.
Definition x2c : bytes :=
  match H2Stream.front_progressive H2Msg.p_loose true H2Trans.t_base H2Stream.fl_cl0 [H2Trans.evil_request] [] with
  | Some (x, _) => x | None => [] end.

Theorem sc02_violation : BoundaryViolation (hobs [x2] (be_spec strict) 3).
Proof. apply (bv_two _ _ _ 47 78); [vm_compute; reflexivity|lia]. Qed.

Theorem sc02_violation_req : BoundaryViolation (hobs [x2] (be_spec lenient_req) 3).
Proof. apply (bv_two _ _ _ 47 78); [vm_compute; reflexivity|lia]. Qed.

Theorem sc02_capped_safe : HopSI (hobs [x2c] (be_spec strict) 3) /\ Exclusive (hr (hobs [x2c] (be_spec strict) 3)).
Proof. apply safe_one; vm_compute; [lia|reflexivity]. Qed.

(** The back end is in the protocol family, so by HS the front's output is
    not a specification message: the fault HS can see is the writer's. *)
Theorem sc02_not_sends : ~ SpecSends x2.
Proof.
  intros H. apply (sc07_writer_of_reader [x2] (be_spec strict) 3 sc02_violation).
  - exists strict. split; reflexivity.
  - constructor; [exact H|constructor].
Qed.

(** ** L2-3 (SC03) *)

(** The payload of [TSL2X.w_get_cl] (#600), with the same definition. *)
Definition w_get_cl : bytes := NgxReq.req_of ["GET /x HTTP/1.1"; "Host: a"; "Content-Length: 31"] Kettle.w_prefix.
Definition proxy3 : backend := BodyDev.be_xspec (BodyDev.cl0_methods [Pair.s2b "GET"]) strict.

Theorem sc03_proxy_violation : BoundaryViolation (hobs [w_get_cl] proxy3 3).
Proof. apply (bv_two _ _ _ 48 79); [vm_compute; reflexivity|lia]. Qed.

Theorem sc03_server_safe : HopSI (hobs [w_get_cl] (be_spec strict) 3) /\ Exclusive (hr (hobs [w_get_cl] (be_spec strict) 3)).
Proof. apply safe_one; vm_compute; [lia|reflexivity]. Qed.

Theorem sc03_not_proto : ~ ProtoRecv proxy3.
Proof.
  intros (q & _ & E).
  pose proof (f_equal (fun f => f w_get_cl) E) as H. cbn beta in H.
  replace (proxy3 w_get_cl) with (Some (Pair.s2b "GET", Pair.s2b "/x", @nil byte, Kettle.w_prefix)) in H
    by (vm_compute; reflexivity).
  unfold be_spec in H. destruct (spec q w_get_cl) as [r rest c| |] eqn:Es; try discriminate.
  injection H as _ _ _ Hr. apply spec_accept in Es.
  destruct (spec strict w_get_cl) as [r' rest' c'|s|] eqn:E2; try (vm_compute in E2; discriminate E2).
  assert (rest' = []) as -> by (vm_compute in E2; injection E2; intros; subst; reflexivity).
  apply spec_accept in E2.
  destruct (req_unique _ _ _ _ _ _ _ _ _ Es E2) as (_ & Er). rewrite Er in Hr.
  vm_compute in Hr. discriminate Hr.
Qed.

Theorem sc03_sends : SpecSends w_get_cl.
Proof.
  exists (Pair.s2b "GET"), s_x, [Pair.s2b "Host: a"; Pair.s2b "Content-Length: 31"],
         [(Pair.s2b "Host", Pair.s2b "a"); (Pair.s2b "Content-Length", Pair.s2b "31")],
         Kettle.w_prefix, Kettle.w_prefix, [].
  split; [vm_compute; reflexivity|].
  split; [apply matchb_spec; vm_compute; reflexivity|].
  split; [apply matchb_spec; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [constructor; [apply matchb_spec; vm_compute; reflexivity|constructor; [apply matchb_spec; vm_compute; reflexivity|constructor]]|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; lia|].
  split; [apply Forall_forall; intros v Hv; vm_compute in Hv; destruct Hv as [<-|[]]; apply matchb_spec; vm_compute; reflexivity|].
  split; [intros H; exfalso; apply H; vm_compute; reflexivity|].
  apply (BB_length _ _ 31 Kettle.w_prefix []).
  - vm_compute. reflexivity.
  - intros H. vm_compute in H. discriminate H.
  - apply Forall_forall; intros v Hv; vm_compute in Hv; destruct Hv as [<-|[]]; apply matchb_spec; vm_compute; reflexivity.
  - apply Forall_forall; intros v Hv; vm_compute in Hv; destruct Hv as [<-|[]]; vm_compute; reflexivity.
  - rewrite app_nil_r. reflexivity.
  - vm_compute. reflexivity.
Qed.

(** SC07 for L2-3: the server hop is an HS execution; the proxy hop is
    none, and HS places the fault on the proxy. *)
Theorem sc07_l23 :
  (exists t, ProtoExec t /\ ce_n t = 0 /\ cobs t 0 = hobs [w_get_cl] (be_spec strict) 3) /\
  ~ (exists t k, ProtoExec t /\ k <= ce_n t /\ cobs t k = hobs [w_get_cl] proxy3 3) /\
  ~ ProtoRecv proxy3.
Proof.
  assert (Hw : Forall SpecSends [w_get_cl]) by (constructor; [exact sc03_sends|constructor]).
  split; [apply sc07_cover; [exact Hw|exists strict; split; reflexivity]|].
  split; [exact (sc07_nogo _ sc03_proxy_violation)|].
  exact (sc07_reader_of_writer _ _ 3 sc03_proxy_violation Hw).
Qed.

(** ** L2-4 (SC04) *)

Theorem sc04_violation : BoundaryViolation (pi [NgxNgx.uri_write] (be_spec strict) 3).
Proof. rewrite pi_hobs. cbn [map]. apply (bv_two _ _ _ 28 77); [vm_compute; reflexivity|lia]. Qed.

(** The same with nginx's own request reader as the back end (the TD
    reader [NgxNgx.rd1] gives the same two views). *)
Theorem sc04_violation_ngx : BoundaryViolation (pi [NgxNgx.uri_write] (be_ngx NgxReq.lim0) 3).
Proof. rewrite pi_hobs. cbn [map]. apply (bv_two _ _ _ 28 77); [vm_compute; reflexivity|lia]. Qed.

(** The safe side of L2-4 (TD's MC4-2) on SD 1.0: over the whole widened
    nginx write class, nginx as back end keeps boundary integrity.  The
    witness [uri_write] is therefore outside that class. *)
Theorem sc04_safe_family lim ws fuel : Forall NgxNgx.ngx_front_x ws -> SD10pos ws (be_ngx lim) fuel.
Proof. intros H. exact (pi_boundary_on _ ws _ fuel H (NgxNgx.faithful_x lim)). Qed.

Corollary sc04_outside_class : ~ NgxNgx.ngx_front_x NgxNgx.uri_write.
Proof.
  intros H. apply (sd10_of_pos _ _ _ (sc04_safe_family NgxReq.lim0 [NgxNgx.uri_write] 3 (Forall_cons _ H (Forall_nil _)))).
  exact sc04_violation_ngx.
Qed.

Theorem sc04_not_sends : ~ SpecSends (qw_bytes NgxNgx.uri_write).
Proof.
  intros H. apply (sc07_writer_of_reader [qw_bytes NgxNgx.uri_write] (be_spec strict) 3).
  - pose proof sc04_violation as B. rewrite pi_hobs in B. exact B.
  - exists strict. split; reflexivity.
  - constructor; [exact H|constructor].
Qed.

(** ** Summary: where HS puts each violation *)
Theorem sc07_attribution :
  (forall d, BodyDev.bd_skip d s_POST s_x = true -> SpecSends (qw_bytes TSL2.kw) /\ ~ ProtoRecv (BodyDev.be_xspec d strict)) /\
  (ProtoRecv (be_spec strict) /\ ~ SpecSends x2) /\
  (SpecSends w_get_cl /\ ~ ProtoRecv proxy3) /\
  (ProtoRecv (be_spec strict) /\ ~ SpecSends (qw_bytes NgxNgx.uri_write)).
Proof.
  assert (Hr : ProtoRecv (be_spec strict)) by (exists strict; split; reflexivity).
  split; [intros d S; split; [exact sc01_kw_sends|exact (proj2 (proj2 (proj2 (sc07_l21 d S))))]|].
  split; [split; [exact Hr|exact sc02_not_sends]|].
  split; [split; [exact sc03_sends|exact sc03_not_proto]|].
  split; [exact Hr|exact sc04_not_sends].
Qed.

(** ** SC06 / SC-F04: what each violation rests on

    [bv_two] needs only [rends = [a; b]] and [0 < a]: it proves the
    violation and nothing about closing or discarding, nor that [a] lies
    before the end of the write.  [Inside] records what the four fixed
    instances give in addition, by computation: the first take returns as
    its rest exactly the suffix of the input from [a] (no byte of the
    input is dropped or invented by that take), [a] lies strictly inside
    the single write, and the second take ends at the end of the write.
    Whether the second take *consumed* or *closed and discarded* is not
    decided by these facts: the type [ReqFwd.backend] does not say, and
    the violation does not depend on it (its anchor [a] is fixed by the
    first take alone).  That last reading is backend semantics: for
    [be_spec] the rest is the parser's rest by definition ([SCHS.be_spec_suf]). *)
Definition Inside (be : backend) (x : bytes) (a b : nat) : Prop :=
  (exists m t c, be (xs [x]) = Some (m, t, c, skipn a (xs [x]))) /\
  0 < a < length x /\ rends be 3 0 (xs [x]) = [a; b] /\ b = length x.

Lemma bv_inside x be a b : Inside be x a b -> BoundaryViolation (hobs [x] be 3).
Proof. intros (_ & (Ha & _) & E & _). exact (bv_two x be 3 a b E Ha). Qed.

Theorem sc06_l21 d : BodyDev.bd_skip d s_POST s_x = true ->
  Inside (BodyDev.be_xspec d strict) (qw_bytes TSL2.kw) 53 84.
Proof.
  intros S. split; [|split; [vm_compute; lia|split; [exact (rends_kw_skip d S)|vm_compute; reflexivity]]].
  rewrite kw_xs, xspec_kw, S. exists s_POST, s_x, []. vm_compute. reflexivity.
Qed.

Theorem sc06_l22 : Inside (be_spec strict) x2 47 78.
Proof.
  split; [eexists; eexists; eexists; vm_compute; reflexivity|].
  split; [vm_compute; lia|split; vm_compute; reflexivity].
Qed.

Theorem sc06_l23 : Inside proxy3 w_get_cl 48 79.
Proof.
  split; [eexists; eexists; eexists; vm_compute; reflexivity|].
  split; [vm_compute; lia|split; vm_compute; reflexivity].
Qed.

Theorem sc06_l24 : Inside (be_spec strict) (qw_bytes NgxNgx.uri_write) 28 77 /\
                   Inside (be_ngx NgxReq.lim0) (qw_bytes NgxNgx.uri_write) 28 77.
Proof.
  split; (split; [eexists; eexists; eexists; vm_compute; reflexivity|];
          split; [vm_compute; lia|split; vm_compute; reflexivity]).
Qed.
