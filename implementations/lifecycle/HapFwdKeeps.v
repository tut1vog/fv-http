(** * IV558: what [FwdCorr] keeps of the request's meaning

    The question is of the decisions that the project already models for a
    request, for the present domain, and not of meaning in general.

    - [Agree]: method, target, version, body, and the values of the six
      fields that these decisions look at ([looked]).  [corr_agree]:
      [FwdCorr] gives it for a request of the domain; [ngx_agree]: so does
      nginx's [Corresponds]; [agree_trans]: so it holds from the client to
      nginx ([end_to_end]);
    - [decisions_kept]: under [Agree] these come out the same: how long the
      body is, and whether the framing forces a close, for every profile
      ([ReqBody], [Framing]); the target URI ([target_of]) and the
      authority; the target for the next hop, whether a proxy sees itself in
      Via, Max-Forwards; whether 100 (Continue) is expected;
    - [persistence_free]: whatever [FwdCorr] accepts, it also accepts an
      output that does not persist; [persistence_open]: a request with two
      valid outputs that differ in it.  So it does not determine
      persistence.  [upgrade_free], [te_free], [underscore_free]: it accepts
      any value of such a field.  These are about the relation; nothing is
      said of whether the outputs are valid or whether HAProxy makes them;
    - [FwdMore]: a stronger relation, without a record of HAProxy in it:
      no Upgrade, no name with "_", at most "trailers" in TE, and the
      options of Connection are those passed on, with at most "close" behind
      them.  Every message of HAProxy has it ([sent_more]).
      [more_persistence]: persistence towards the server is then decided by
      whether HAProxy added "close", whatever the client asked for;
      [ngx_persistence]: and nginx reads it as HAProxy wrote it.

    No axiom. *)
From Stdlib Require String.
From Stdlib Require Import List Bool NArith Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser Proxy Server HFVia HFProxy HFTargetUri HapHeaders.
From FvHttp Require HFField.
From FvHapBridge Require Import HapHtx HapEmit.
From IVHF Require NgxHF.
From IVLife Require Import HapOutput HapForward HapOptions HapRules HapFwdC HapToNgx.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** What the decisions look at *)
Definition looked : list bytes := [Grammar.s_host; Grammar.s_content_length; s_transfer_encoding; Grammar.s_expect; s_max_forwards; s_via_n].
Record Agree (q a : request) : Prop := mkAgree {
  ag_method : req_method a = req_method q;
  ag_target : req_target a = req_target q;
  ag_version : req_version a = req_version q;
  ag_body : req_body a = req_body q;
  ag_values : forall n, In n looked -> field_values n (req_fields a) = field_values n (req_fields q) }.
Lemma agree_trans q a c : Agree q a -> Agree a c -> Agree q c.
Proof. intros [M T V B F] [M' T' V' B' F']. split; try congruence. intros n I. rewrite (F' n I). exact (F n I). Qed.

Theorem corr_agree q a : ser_ok q = true -> FwdCorr q a -> Agree q a.
Proof.
  intros Ok C. pose proof C as [M T V B _ Te _]. split; try assumption. destruct (ser_parts q Ok) as (NT & _). intros n I. cbn [looked In] in I.
  destruct I as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; [..|rewrite Te, NT; reflexivity| | |]; (apply (corr_values q a _ C), kept_name; [reflexivity|]; intros I; cbn [In] in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I).
Qed.
Lemma ngx_values_same n fs : NgxHF.kept_name n = true -> field_values n (NgxHF.kept fs) = field_values n fs.
Proof.
  intros K. unfold field_values, NgxHF.kept. induction fs as [|f fs IH]; [reflexivity|]. cbn [filter]. destruct (bytes_eqb (lower (fst f)) n) eqn:E.
  - assert (Kf : NgxHF.kept_name (fst f) = true) by (apply bytes_eqb_eq in E; rewrite <- (name_lower (fst f)), E; exact K). rewrite Kf. cbn [filter]. rewrite E. cbn [map]. f_equal. exact IH.
  - destruct (NgxHF.kept_name (fst f)); cbn [filter]; rewrite ?E; exact IH.
Qed.
Theorem ngx_agree a c : NgxHF.Corresponds a c -> Agree a c.
Proof.
  intros [M T V F B _]. split; try assumption. intros n I. rewrite F. apply ngx_values_same. cbn [looked In] in I. destruct I as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; reflexivity.
Qed.
Corollary end_to_end q a c : ser_ok q = true -> FwdCorr q a -> NgxHF.Corresponds a c -> Agree q c.
Proof. intros Ok C N. exact (agree_trans _ _ _ (corr_agree _ _ Ok C) (ngx_agree _ _ N)). Qed.

(** ** The decisions that come out the same *)
Section KEPT.
Variables q a : request.
Hypothesis A : Agree q a.
Lemma te_same : field_values s_transfer_encoding (req_fields a) = field_values s_transfer_encoding (req_fields q).
Proof. apply (ag_values _ _ A). cbn. auto. Qed.
Lemma cl_same : field_values s_content_length (req_fields a) = field_values s_content_length (req_fields q).
Proof. apply (ag_values _ _ A). cbn. auto. Qed.
Lemma host_same : field_values s_host (req_fields a) = field_values s_host (req_fields q).
Proof. apply (ag_values _ _ A). cbn. auto. Qed.
End KEPT.
Lemma agree_sym q a : Agree q a -> Agree a q.
Proof. intros [M T V B F]. split; try congruence. intros n I. symmetry. exact (F n I). Qed.
Lemma framing_one q a p k f : Agree q a -> Framing p k (req_fields q) f -> Framing p k (req_fields a) f.
Proof.
  intros A H. pose proof (te_same _ _ A) as Te. pose proof (cl_same _ _ A) as Cl. inversion H; subst; rewrite <- ?Te, <- ?Cl in *; [apply FR_chunked|eapply FR_length|apply FR_none]; eassumption.
Qed.
Lemma body_one q a p k x b tr x' f : Agree q a -> Body p k (req_fields q) x b tr x' f -> Body p k (req_fields a) x b tr x' f.
Proof.
  intros A H. pose proof (te_same _ _ A) as Te. pose proof (cl_same _ _ A) as Cl. inversion H; subst; rewrite <- ?Te, <- ?Cl in *; [apply B_chunked|eapply B_length|apply B_none]; try eassumption; reflexivity.
Qed.
Record Decisions (q a : request) : Prop := mkDecisions {
  dc_framing : forall p k f, Framing p k (req_fields a) f <-> Framing p k (req_fields q) f;
  dc_body : forall p k x b tr x' f, ReqBody p (req_method a) k (req_fields a) x b tr x' f <-> ReqBody p (req_method q) k (req_fields q) x b tr x' f;
  dc_uri : forall cx, target_of cx a = target_of cx q;
  dc_authority : effective_authority a = effective_authority q;
  dc_next : forall px, next_target px a = next_target px q;
  dc_loop : forall px, LoopOk px a <-> LoopOk px q;
  dc_max : mf_value (req_fields a) = mf_value (req_fields q) /\ mf_applies (req_method a) = mf_applies (req_method q);
  dc_expect : expects a = expects q }.
Theorem decisions_kept q a : Agree q a -> Decisions q a.
Proof.
  intros A. pose proof A as [M T V B F]. pose proof (agree_sym _ _ A) as A'. pose proof (host_same _ _ A) as Ho.
  assert (Au : effective_authority a = effective_authority q) by (unfold effective_authority; rewrite T, Ho; reflexivity).
  split.
  - intros p k f. split; [exact (framing_one _ _ p k f A')|exact (framing_one _ _ p k f A)].
  - intros p k x b tr x' f. unfold ReqBody. rewrite M. destruct (bytes_eqb (req_method q) s_CONNECT).
    + split; intros (E1 & E2 & E3 & Fr); (split; [exact E1|split; [exact E2|split; [exact E3|]]]); [exact (framing_one _ _ _ _ _ A' Fr)|exact (framing_one _ _ _ _ _ A Fr)].
    + split; [exact (body_one _ _ _ _ _ _ _ _ _ A')|exact (body_one _ _ _ _ _ _ _ _ _ A)].
  - intros cx. unfold target_of, host_field. rewrite M, T, Ho. reflexivity.
  - exact Au.
  - intros px. unfold next_target. rewrite M, T. reflexivity.
  - intros px. unfold LoopOk, authority_of, seen_by. rewrite M, T, Au, (F s_via_n) by (cbn; auto 7). tauto.
  - unfold mf_value. rewrite M, (F s_max_forwards) by (cbn; auto 7). auto.
  - unfold expects, elems_lower. rewrite (F Grammar.s_expect) by (cbn; auto 7). reflexivity.
Qed.

(** ** What [FwdCorr] does not carry *)
Definition add (a : request) (n v : bytes) : request := mkRequest (req_method a) (req_target a) (req_version a) (req_fields a ++ [(n, v)]) (req_body a) (req_trailers a).
Lemma add_corr q a n v : FwdCorr q a -> kept (n, v) = false -> lower n <> s_transfer_encoding -> FwdCorr q (add a n v).
Proof. exact (corr_omits q a n v). Qed.
Lemma add_values a n v m : field_values m (req_fields (add a n v)) = field_values m (req_fields a) ++ (if bytes_eqb (lower n) m then [v] else []).
Proof. cbn [add req_fields]. rewrite HFField.fv_app. f_equal. unfold field_values. cbn [filter fst]. destruct (bytes_eqb (lower n) m); reflexivity. Qed.

Theorem persistence_free q a : FwdCorr q a -> exists a', FwdCorr q a' /\ forall k, persistent k (req_fields a') = false.
Proof.
  intros C. exists (add a s_connection s_close). split; [apply add_corr; [exact C|reflexivity|discriminate]|]. intros k. unfold persistent. cbn [add req_fields]. rewrite options_app, existsb_app.
  replace (existsb (bytes_eqb s_close) (conn_options [(s_connection, s_close)])) with true by (vm_compute; reflexivity). rewrite orb_true_r. reflexivity.
Qed.
(** So one request has two outputs, both valid as HF has it, with the two
    decisions. *)
Import String.StringSyntax.
Local Open Scope string_scope.
Definition q_plain : request := mkRequest (String.list_byte_of_string "GET") (String.list_byte_of_string "/") (1, 1) [(Grammar.s_host, String.list_byte_of_string "a")] [] [].
Local Close Scope string_scope.
Theorem persistence_open : ser_ok q_plain = true /\ FwdCorr q_plain q_plain /\ FwdCorr q_plain (add q_plain s_connection s_close) /\ ser_ok (add q_plain s_connection s_close) = true /\
  persistent 1 (req_fields q_plain) = true /\ persistent 1 (req_fields (add q_plain s_connection s_close)) = false.
Proof.
  assert (C : FwdCorr q_plain q_plain) by (split; vm_compute; reflexivity). split; [vm_compute; reflexivity|]. split; [exact C|]. split; [apply add_corr; [exact C|reflexivity|discriminate]|]. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity.
Qed.
Theorem upgrade_free q a v : FwdCorr q a -> exists a', FwdCorr q a' /\ In v (field_values H1Ser.s_upgrade (req_fields a')).
Proof. intros C. exists (add a H1Ser.s_upgrade v). split; [apply add_corr; [exact C|reflexivity|discriminate]|]. rewrite add_values. apply in_app_iff. right. left. reflexivity. Qed.
Theorem te_free q a v : FwdCorr q a -> exists a', FwdCorr q a' /\ In v (field_values s_te_n (req_fields a')).
Proof. intros C. exists (add a s_te_n v). split; [apply add_corr; [exact C|reflexivity|discriminate]|]. rewrite add_values. apply in_app_iff. right. left. reflexivity. Qed.
Theorem underscore_free q a n v : FwdCorr q a -> has_us n = true -> lower n = n -> exists a', FwdCorr q a' /\ In v (field_values n (req_fields a')).
Proof.
  intros C U L. exists (add a n v). split.
  - apply add_corr; [exact C|unfold kept; cbn [fst]; rewrite U; reflexivity|]. rewrite L. intros ->. discriminate U.
  - rewrite add_values, L. replace (bytes_eqb n n) with true by (symmetry; apply bytes_eqb_eq; reflexivity). apply in_app_iff. right. left. reflexivity.
Qed.

(** ** A stronger relation, of the messages that HAProxy makes *)
Record FwdMore (q a : request) : Prop := mkMore {
  mo_corr : FwdCorr q a;
  mo_upgrade : field_values H1Ser.s_upgrade (req_fields a) = [];
  mo_underscore : forall n, has_us n = true -> field_values n (req_fields a) = [];
  mo_te : Forall (fun v => v = s_trailers) (field_values s_te_n (req_fields a));
  mo_options : exists o, (o = [] \/ o = [s_close]) /\ conn_options (req_fields a) = filter passes (conn_options (req_fields q)) ++ o }.
Theorem sent_more p c q a : Sent p c q a -> FwdMore q a.
Proof.
  intros S. split; [exact (se_corr _ _ _ _ S)|exact (upgrade_gone p c q a S)|exact (us_gone p c q a S)| |].
  - rewrite (te_out p c q a S). apply Forall_forall. intros v I. apply in_map_iff in I as (w & E & _). symmetry. exact E.
  - exists (own_opt p c). split; [unfold own_opt; destruct (own_conn p (d_hdrs_out c)); auto|exact (options_out p c q a S)].
Qed.
Lemma passes_close l : existsb (bytes_eqb s_close) (filter passes l) = false.
Proof.
  apply not_true_iff_false. intros E. apply existsb_exists in E as (w & I & E). apply bytes_eqb_eq in E. subst w. apply filter_In in I as (_ & P). vm_compute in P. discriminate P.
Qed.
Theorem more_persistence q a : FwdMore q a -> (persistent 1 (req_fields a) = true <-> conn_options (req_fields a) = filter passes (conn_options (req_fields q))).
Proof.
  intros [_ _ _ _ (o & Ho & E)]. unfold persistent. rewrite E, existsb_app, passes_close. cbn [orb Nat.leb]. rewrite andb_true_r. destruct Ho as [->| ->].
  - rewrite app_nil_r. split; reflexivity.
  - split; [intros X; vm_compute in X; discriminate X|]. intros X. apply (f_equal (@length _)) in X. rewrite length_app in X. cbn in X. lia.
Qed.
Theorem ngx_persistence a c k : NgxHF.Corresponds a c -> persistent k (req_fields c) = persistent k (req_fields a).
Proof. intros [_ _ _ F _ _]. unfold persistent, conn_options. rewrite F, (ngx_values_same s_connection) by reflexivity. reflexivity. Qed.
