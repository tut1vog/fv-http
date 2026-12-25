(** * From the client's request to the one HAProxy sends on (IV366, IV370)

    [client_record]: what HAProxy holds once it has read [ser q]: the
    method, target, version and body of [q], and as header list the fields
    of [q] run through the reference's [index_all] (names with "_" and a
    second Host gone, Connection without "close" and "keep-alive", Upgrade
    without "h2c" and "h2").  [HapMany.Holds] forgets the order of that
    list; this does not.

    [FlagsOf]: what the flags word of the finished section has to say of
    [q] (IV-O380).  It is a premise: [HeadSpec.HeadFlags] speaks of three
    bits only, and [HapState.head_next] ties H1_MF_CLEN to the state but
    not to a field.

    [forward]: put together with [HapOutput]: if [D] hands the request on,
    then [W] writes the octets of one request, [fwd_request], that meets
    [ser_ok] and corresponds to [q] ([FwdCorr]).  [forward_held]: the
    same from the state of the demultiplexer.

    No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser FwdSer ReqFwd ReqFwdSp HSSend HFOctets HapReqLine HapHeaders HapReq HapFull HapFwd.
From FvHttp Require HFNegotiate DowngradeUnchecked Facts Mono.
From HapFV Require Import HapOct HapState HapObs HapInc HapIncObs HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapHtx HapEmit.
From IVHF Require Import HapHF.
From IVLife Require Import HapOutput.
Import ListNotations.
Local Open Scope list_scope.

Definition FlagsOf (q : request) (fl : N) : Prop :=
  hflag F_VER_11 fl = (1 <=? snd (req_version q)) /\
  exists s out, index_all false ix0 (req_fields q) = Some (s, out) /\
    hflag F_CLEN fl = match ix_clen s with Some _ => true | None => false end /\ hflag F_CHNK fl = ix_chnk s /\ hflag F_XFER_ENC fl = ix_te s /\
    hflag F_CONN_UPG fl = ix_upg s /\ hflag F_UPG_HDR fl = ix_upghdr s.

(** ** The fields that go through *)

(** All names but Connection, Upgrade, TE, Transfer-Encoding, and names
    with "_". *)
Definition kept (f : field) : bool :=
  negb (has_us (fst f)) && negb (bytes_eqb (lower (fst f)) s_connection) && negb (bytes_eqb (lower (fst f)) HapHeaders.s_upgrade) &&
  negb (bytes_eqb (lower (fst f)) s_te) && negb (bytes_eqb (lower (fst f)) s_transfer_encoding).

Lemma digits_clean v : matches content_length v -> v <> [] /\ forallb is_dig v = true.
Proof.
  intros H. split; [exact (Facts.not_nullable_nonempty content_length v eq_refl H)|]. assert (A : alpha_ok is_dig content_length = true) by reflexivity.
  pose proof (alpha_ok_sound _ _ _ A H) as F. apply forallb_forall. rewrite Forall_forall in F. exact F.
Qed.

Lemma index_flr s0 n v s o : index false s0 (n, v) = Some (s, o) -> matchb field_name n = true -> matchb field_line_rest v = true -> forallb xfield_ok o = true.
Proof.
  intros H Hn Hv. assert (K : forall v', matchb field_line_rest v' = true -> forallb xfield_ok [(n, v')] = true) by (intros v' E; cbn [forallb]; unfold xfield_ok; cbn [fst snd]; rewrite Hn, E; reflexivity).
  unfold index in H. destruct (has_us n); [injection H as _ <-; reflexivity|].
  destruct (ieq n s_transfer_encoding); [destruct (te_parse s0 v); [|discriminate]; injection H as _ <-; exact (K _ Hv)|].
  destruct (ieq n s_content_length).
  { destruct (cl_parse (ix_clen s0) v) as [[[cl w] b]|] eqn:E; [|discriminate]. destruct b; injection H as _ <-; [|reflexivity]. apply K.
    destruct (ix_clen s0) as [m|]; [unfold cl_parse in E; destruct (cl_loop _ _ _) as [[? ?]|]; [|discriminate]; injection E; discriminate|].
    destruct (cl_parse_w _ _ _ E) as [M _]. apply matchb_spec, flr_iff. destruct (digits_clean w M) as [_ D]. unfold all. apply Forall_forall. rewrite forallb_forall in D. intros b Hb. specialize (D b Hb). clear -D. destruct b; vm_compute in *; congruence. }
  destruct (ieq n s_connection); [unfold conn_parse in H; destruct (is_nil _); injection H as _ <-; [reflexivity|exact (K _ (flr_rw _ _ Hv))]|].
  destruct (ieq n HapHeaders.s_upgrade); [unfold upg_parse in H; destruct (is_nil _); injection H as _ <-; [reflexivity|exact (K _ (flr_rw _ _ Hv))]|].
  destruct (_ && _); [destruct (ix_host s0); [destruct (ieq2 v b); [|discriminate]; injection H as _ <-; reflexivity|destruct (auth_forbidden v); [discriminate|]]|]; injection H as _ <-; exact (K _ Hv).
Qed.

Lemma index_all_flr fs : forall s0 s out, index_all false s0 fs = Some (s, out) -> forallb field_ok fs = true -> forallb xfield_ok out = true.
Proof.
  induction fs as [|[n v] fs IH]; intros s0 s out H F; cbn [index_all] in H; [injection H as _ <-; reflexivity|].
  destruct (index false s0 (n, v)) as [[s1 o]|] eqn:E; [|discriminate]. destruct (index_all false s1 fs) as [[s2 o']|] eqn:Ea; [|discriminate]. injection H as _ <-.
  cbn [forallb] in F. apply andb_true_iff in F as [Ff F]. unfold field_ok in Ff. cbn [fst snd] in Ff. rewrite !andb_true_iff in Ff. destruct Ff as [[Hn Hv] _].
  rewrite forallb_app, (index_flr _ _ _ _ _ E Hn Hv). exact (IH _ _ _ Ea F).
Qed.

Lemma te_loop_same f : forall s x s', te_loop f s x = Some s' -> ix_resp s' = ix_resp s /\ ix_host s' = ix_host s /\ ix_clen s' = ix_clen s /\ ix_upghdr s' = ix_upghdr s.
Proof.
  induction f as [|f IH]; intros s x s' H; cbn [te_loop] in H; [injection H as <-; auto|]. destruct x as [|c x]; [injection H as <-; auto|]. destruct (hap_lws c); [exact (IH _ _ _ H)|].
  destruct (fve _ _ _) as [w r]. destruct r as [|r0 [|r1 r]]; [|discriminate|]; (destruct (te_word s _) as [s1|] eqn:E; [|discriminate]); destruct (IH _ _ _ H) as (-> & -> & -> & ->);
    revert E; unfold te_word; destruct (is_nil _); try discriminate; destruct (ieq _ s_chunked); cbn [set_te ix_tec]; destruct (ix_tec s); try discriminate; intros E; injection E as <-; auto.
Qed.
Lemma te_parse_same s v s' : te_parse s v = Some s' -> ix_resp s' = ix_resp s /\ ix_host s' = ix_host s /\ ix_clen s' = ix_clen s /\ ix_upghdr s' = ix_upghdr s.
Proof. unfold te_parse. destruct (is_nil v); [discriminate|]. intros H. exact (te_loop_same _ _ _ _ H). Qed.

(** No Upgrade field is left when the flag is not set. *)
Lemma index_upg s0 f s o : index false s0 f = Some (s, o) -> ix_upghdr s = false -> ix_upghdr s0 = false /\ field_values HapHeaders.s_upgrade o = [].
Proof.
  destruct f as [n v]. unfold index. intros H U.
  assert (K : forall v', ieq n HapHeaders.s_upgrade = false -> field_values HapHeaders.s_upgrade [(n, v')] = []) by (intros v' E; unfold ieq in E; unfold field_values; cbn [filter fst]; rewrite E; reflexivity).
  destruct (has_us n); [injection H as <- <-; auto|].
  destruct (ieq n s_transfer_encoding) eqn:E1.
  { assert (E : ieq n HapHeaders.s_upgrade = false) by (unfold ieq in *; apply bytes_eqb_eq in E1; rewrite E1; reflexivity).
    destruct (te_parse s0 v) as [s1|] eqn:P; [|discriminate]. injection H as <- <-. split; [|exact (K _ E)]. destruct (te_parse_same _ _ _ P) as (_ & _ & _ & K1). congruence. }
  destruct (ieq n s_content_length) eqn:E2.
  { assert (E : ieq n HapHeaders.s_upgrade = false) by (unfold ieq in *; apply bytes_eqb_eq in E2; rewrite E2; reflexivity).
    destruct (cl_parse _ _) as [[[cl w] []]|]; [| |discriminate]; injection H as <- <-; auto. }
  destruct (ieq n s_connection) eqn:E3.
  { assert (E : ieq n HapHeaders.s_upgrade = false) by (unfold ieq in *; apply bytes_eqb_eq in E3; rewrite E3; reflexivity).
    unfold conn_parse in H. destruct (is_nil _); injection H as <- <-; auto. }
  destruct (ieq n HapHeaders.s_upgrade) eqn:E4.
  { unfold upg_parse in H. cbn [negb] in H. destruct (is_nil _) eqn:N; injection H as <- <-; cbn [set_upghdr ix_upghdr] in U; apply orb_false_iff in U as [U0 U1]; [auto|discriminate U1]. }
  destruct (_ && _); [destruct (ix_host s0); [destruct (ieq2 v b); [|discriminate]|destruct (auth_forbidden v); [discriminate|]]|]; injection H as <- <-; auto.
Qed.
Lemma index_all_upg fs : forall s0 s out, index_all false s0 fs = Some (s, out) -> ix_upghdr s = false -> ix_upghdr s0 = false /\ field_values HapHeaders.s_upgrade out = [].
Proof.
  induction fs as [|f fs IH]; intros s0 s out H U; cbn [index_all] in H; [injection H as <- <-; auto|].
  destruct (index false s0 f) as [[s1 o]|] eqn:E; [|discriminate]. destruct (index_all false s1 fs) as [[s2 o']|] eqn:Ea; [|discriminate]. injection H as <- <-.
  destruct (IH _ _ _ Ea U) as [U1 F1]. destruct (index_upg _ _ _ _ E U1) as [U0 F0]. rewrite fv_app, F0, F1. auto.
Qed.

(** The others keep their name, value and place. *)
Lemma index_all_kept fs : forall s0 s out, index_all false s0 fs = Some (s, out) -> ix_resp s0 = false ->
  (length (field_values s_host fs) <= 1 /\ (field_values s_host fs <> [] -> ix_host s0 = None)) ->
  (length (field_values s_content_length fs) <= 1 /\ (field_values s_content_length fs <> [] -> ix_clen s0 = None)) -> Forall (matches content_length) (field_values s_content_length fs) ->
  filter kept out = filter kept fs.
Proof.
  induction fs as [|[n v] fs IH]; intros s0 s out H R (H1 & H2) (L1 & L2) M; cbn [index_all] in H; [injection H as _ <-; reflexivity|].
  destruct (index false s0 (n, v)) as [[s1 o]|] eqn:Ei; [|discriminate]. destruct (index_all false s1 fs) as [[s2 o']|] eqn:Ea; [|discriminate]. injection H as _ <-.
  rewrite filter_app. change (filter kept ((n, v) :: fs)) with (filter kept ([(n, v)] ++ fs)). rewrite filter_app.
  unfold field_values in H1, H2, L1, L2, M. cbn [filter fst] in H1, H2, L1, L2, M.
  unfold index in Ei. destruct (has_us n) eqn:Eu.
  { injection Ei as <- <-. cbn [filter app]. unfold kept at 2. cbn [fst]. rewrite Eu. cbn [negb andb app].
    assert (Nh : bytes_eqb (lower n) s_host = false) by exact (us_not_ieq n s_host Eu eq_refl). assert (Nc : bytes_eqb (lower n) s_content_length = false) by exact (us_not_ieq n s_content_length Eu eq_refl).
    rewrite Nh in H1, H2. rewrite Nc in L1, L2, M. exact (IH _ _ _ Ea R (conj H1 H2) (conj L1 L2) M). }
  unfold ieq in Ei. destruct (bytes_eqb (lower n) s_transfer_encoding) eqn:E1.
  { destruct (te_parse s0 v) as [s3|] eqn:P; [|discriminate]. injection Ei as <- <-. f_equal. destruct (te_parse_same _ _ _ P) as (K1 & K2 & K3 & _).
    apply bytes_eqb_eq in E1. rewrite E1 in H1, H2, L1, L2, M. cbn [bytes_eqb] in *. refine (IH _ _ _ Ea _ (conj H1 _) (conj L1 _) M); [congruence|rewrite K2; exact H2|rewrite K3; exact L2]. }
  destruct (bytes_eqb (lower n) s_content_length) eqn:E2.
  { assert (Nh : bytes_eqb (lower n) s_host = false) by (apply bytes_eqb_eq in E2; rewrite E2; reflexivity). rewrite Nh in H1, H2. rewrite (L2 ltac:(discriminate)) in Ei.
    cbn [map snd] in M, L1. inversion M as [|? ? Mv M']; subst. destruct (cl_parse None v) as [[[cl w] b]|] eqn:P; [|discriminate]. pose proof (cl_parse_first _ _ _ _ P) as ->. destruct (digits_clean v Mv) as [Nv Dv].
    pose proof (cl_parse_word v cl w Nv Dv P) as ->. injection Ei as <- <-. f_equal. fold (field_values s_content_length fs) in L1, M'. refine (IH _ _ _ Ea R (conj H1 H2) _ M').
    destruct (field_values s_content_length fs); [|cbn [length] in L1; lia]. split; [cbn; lia|congruence]. }
  destruct (bytes_eqb (lower n) s_connection) eqn:E3.
  { assert (Nh : bytes_eqb (lower n) s_host = false) by (apply bytes_eqb_eq in E3; rewrite E3; reflexivity). rewrite Nh in H1, H2.
    assert (Z : forall v', filter kept [(n, v')] = []) by (intros v'; cbn [filter]; unfold kept; cbn [fst]; rewrite E3, andb_false_r; reflexivity).
    unfold conn_parse in Ei. rewrite Z. replace (filter kept o) with (@nil field) by (destruct (is_nil _); injection Ei as _ <-; [reflexivity|symmetry; apply Z]). cbn [app].
    destruct (is_nil _); injection Ei as <- _; exact (IH _ _ _ Ea R (conj H1 H2) (conj L1 L2) M). }
  destruct (bytes_eqb (lower n) HapHeaders.s_upgrade) eqn:E4.
  { assert (Nh : bytes_eqb (lower n) s_host = false) by (apply bytes_eqb_eq in E4; rewrite E4; reflexivity). rewrite Nh in H1, H2.
    assert (Z : forall v', filter kept [(n, v')] = []) by (intros v'; cbn [filter]; unfold kept; cbn [fst]; rewrite E4, andb_false_r; reflexivity).
    unfold upg_parse in Ei. rewrite Z. replace (filter kept o) with (@nil field) by (destruct (is_nil _); injection Ei as _ <-; [reflexivity|symmetry; apply Z]). cbn [app].
    destruct (is_nil _); injection Ei as <- _; exact (IH _ _ _ Ea R (conj H1 H2) (conj L1 L2) M). }
  rewrite R in Ei. cbn [negb andb] in Ei. destruct (bytes_eqb (lower n) s_host) eqn:E5.
  - rewrite (H2 ltac:(discriminate)) in Ei. destruct (auth_forbidden v); [discriminate|]. injection Ei as <- <-. f_equal. cbn [map length] in H1. fold (field_values s_host fs) in H1.
    refine (IH _ _ _ Ea R _ (conj L1 L2) M). destruct (field_values s_host fs); [|cbn [length] in H1; lia]. split; [cbn; lia|congruence].
  - injection Ei as <- <-. f_equal. exact (IH _ _ _ Ea R (conj H1 H2) (conj L1 L2) M).
Qed.

Lemma index_all_chnk fs : forall s0 s out, index_all false s0 fs = Some (s, out) -> field_values s_transfer_encoding fs = [] -> ix_chnk s = ix_chnk s0.
Proof.
  induction fs as [|[n v] fs IH]; intros s0 s out H T; cbn [index_all] in H; [injection H as <- _; reflexivity|].
  destruct (index false s0 (n, v)) as [[s1 o]|] eqn:Ei; [|discriminate]. destruct (index_all false s1 fs) as [[s2 o']|] eqn:Ea; [|discriminate]. injection H as <- _.
  unfold field_values in T. cbn [filter fst] in T. destruct (bytes_eqb (lower n) s_transfer_encoding) eqn:E1; [discriminate T|]. rewrite (IH _ _ _ Ea T).
  unfold index in Ei. unfold ieq in Ei. rewrite E1 in Ei. unfold conn_parse, upg_parse in Ei.
  repeat match type of Ei with context [if ?b then _ else _] => destruct b | context [match ?b with _ => _ end] => destruct b end; try discriminate; injection Ei as <- _; reflexivity.
Qed.

Lemma kept_lower hs : filter kept (map lower_hdr hs) = map lower_hdr (filter kept hs).
Proof.
  induction hs as [|f hs IH]; [reflexivity|]. cbn [map filter]. assert (E : kept (lower_hdr f) = kept f) by (unfold kept, lower_hdr; cbn [fst]; rewrite has_us_lower, lower2; reflexivity).
  rewrite E, IH. destruct (kept f); reflexivity.
Qed.
Lemma kept_trimf hs : filter kept (map trimf hs) = map trimf (filter kept hs).
Proof. induction hs as [|f hs IH]; [reflexivity|]. cbn [map filter]. change (kept (trimf f)) with (kept f). rewrite IH. destruct (kept f); reflexivity. Qed.
Lemma kept_not f : lower (fst f) = s_connection \/ lower (fst f) = HapHeaders.s_upgrade \/ lower (fst f) = s_te \/ lower (fst f) = s_transfer_encoding -> kept f = false.
Proof. unfold kept. intros [E|[E|[E|E]]]; rewrite E; cbn [bytes_eqb]; destruct (has_us (fst f)); reflexivity. Qed.
Lemma kept_post fl hs : filter kept (post_hdrs fl hs) = filter kept hs.
Proof.
  unfold post_hdrs. destruct (hflag F_CONN_UPG fl), (hflag F_UPG_HDR fl); try reflexivity; unfold cut_upgrade, drop_upgrade; induction hs as [|f hs IH]; try reflexivity.
  - cbn [flat_map]. rewrite filter_app. change (f :: hs) with ([f] ++ hs). rewrite filter_app. f_equal; [|exact IH]. unfold ieq. destruct (bytes_eqb (lower (fst f)) s_connection) eqn:E; [|reflexivity]. apply bytes_eqb_eq in E.
    cbv zeta. cbn [filter]. rewrite (kept_not f) by auto. destruct (is_nil _); [reflexivity|]. cbn [filter]. rewrite kept_not by auto. reflexivity.
  - cbn [filter]. destruct (ieq (fst f) HapHeaders.s_upgrade) eqn:E; cbn [negb]; [unfold ieq in E; apply bytes_eqb_eq in E; rewrite (kept_not f) by auto; exact IH|]. cbn [filter]. rewrite IH. reflexivity.
Qed.
Lemma kept_out1 hs : Forall (fun f : field => lower (fst f) = fst f) hs -> filter kept (flat_map out1 hs) = filter kept hs.
Proof.
  induction 1 as [|[n v] hs L _ IH]; [reflexivity|]. cbn [fst] in L. cbn [flat_map]. rewrite filter_app, IH. change ((n, v) :: hs) with ([(n, v)] ++ hs). rewrite filter_app. f_equal.
  assert (Z : (n = s_connection \/ n = s_te \/ n = s_transfer_encoding) -> forall v', kept (n, v') = false) by (intros O v'; apply kept_not; cbn [fst]; rewrite L; tauto).
  unfold out1. cbn [fst snd]. destruct (bytes_eqb n s_transfer_encoding) eqn:E1; [apply bytes_eqb_eq in E1; cbn [filter]; rewrite Z by auto; reflexivity|].
  destruct (bytes_eqb n s_connection) eqn:E2; [apply bytes_eqb_eq in E2; destruct (is_nil _); cbn [filter]; rewrite ?Z by auto; reflexivity|].
  destruct (bytes_eqb n s_te) eqn:E3; [apply bytes_eqb_eq in E3; destruct (te_trailers v); cbn [filter]; rewrite ?Z by auto; reflexivity|reflexivity].
Qed.

(** In order, whatever stands in Connection, Upgrade and TE. *)
Theorem fwd_kept p r : filter kept (fwd_fields p r) = map lower_hdr (filter kept (hr_hdrs r)).
Proof.
  unfold fwd_fields. rewrite filter_app, (kept_out1 (d_hdrs_out r) (lower_all _)). unfold own_conn. destruct (_ && _); cbn [filter]; rewrite app_nil_r; unfold d_hdrs_out; rewrite kept_lower, kept_post; reflexivity.
Qed.

(** ** The Connection field that is sent (IV374) *)
Definition nonempty (v : bytes) : bool := negb (is_nil v).
Theorem fwd_connection p r : field_values s_connection (fwd_fields p r) =
  filter nonempty (map conn_left (field_values s_connection (d_hdrs_out r))) ++
  (if negb (conn_has HapHeaders.s_upgrade (d_hdrs_out r)) && closes p (d_hdrs_out r) && negb (p_fake_ka p) then [s_close] else []).
Proof.
  unfold fwd_fields. rewrite fv_app. f_equal; [|unfold own_conn; destruct (_ && _); reflexivity]. pose proof (lower_all (post_hdrs (hr_flags r) (hr_hdrs r))) as L. fold (d_hdrs_out r) in L.
  induction L as [|[n v] hs L _ IH]; [reflexivity|]. cbn [fst] in L. cbn [flat_map]. rewrite fv_app, IH. unfold out1. cbn [fst snd]. unfold field_values at 1 3. cbn [filter fst]. rewrite L.
  destruct (bytes_eqb n s_connection) eqn:E2.
  - apply bytes_eqb_eq in E2. subst n. cbn [bytes_eqb map snd filter]. change (bytes_eqb s_connection s_transfer_encoding) with false. cbv iota. unfold nonempty at 2. destruct (is_nil (conn_left v)); reflexivity.
  - destruct (bytes_eqb n s_transfer_encoding); [reflexivity|]. destruct (bytes_eqb n s_te); [destruct (te_trailers v)|]; cbn [filter fst map]; rewrite ?L, ?E2; reflexivity.
Qed.

(** ** Correspondence *)

(** [q]: the client's request; [a]: the one sent on.  Not said of
    Connection, Upgrade and TE ([fwd_connection], [fwd_upgrade]), nor of
    names with "_", which are gone. *)
Record FwdCorr (q a : request) : Prop := mkFwdCorr {
  fc_method : req_method a = req_method q;
  fc_target : req_target a = req_target q;
  fc_version : req_version a = req_version q;
  fc_body : req_body a = req_body q;
  fc_fields : filter kept (req_fields a) = map lower_hdr (filter kept (req_fields q));
  fc_te : field_values s_transfer_encoding (req_fields a) = [];
  fc_trailers : req_trailers a = []
}.

Lemma kept_values n fs : (forall f, lower (fst f) = n -> kept f = true) -> field_values n (filter kept fs) = field_values n fs.
Proof.
  intros K. unfold field_values. induction fs as [|f fs IH]; [reflexivity|]. cbn [filter]. destruct (bytes_eqb (lower (fst f)) n) eqn:E.
  - rewrite (K f) by (apply bytes_eqb_eq; exact E). cbn [filter]. rewrite E. cbn [map]. f_equal. exact IH.
  - destruct (kept f); cbn [filter]; rewrite ?E; exact IH.
Qed.
(** So Host, Content-Length and every such name have the same values. *)
Corollary corr_values q a n : FwdCorr q a -> (forall f : field, lower (fst f) = n -> kept f = true) -> field_values n (req_fields a) = field_values n (req_fields q).
Proof. intros C K. rewrite <- (kept_values n _ K), (fc_fields _ _ C), fv_lower. exact (kept_values n _ K). Qed.

Theorem fwd_upgrade p r : in_dom r = true -> Good r -> field_values HapHeaders.s_upgrade (fwd_fields p r) = [].
Proof.
  intros Dom [_ _ _ Gu]. unfold in_dom in Dom. rewrite !andb_true_iff, !negb_true_iff in Dom. destruct Dom as [[[[_ Nu] _] _] _].
  unfold fwd_fields. rewrite fv_app, (fv_out1 _ (d_hdrs_out r)) by (try discriminate; exact (lower_all _)). unfold d_hdrs_out at 1. rewrite fv_lower, (fv_post_upg _ _ Nu Gu). unfold own_conn. destruct (negb _ && _ && _); reflexivity.
Qed.

(** ** What HAProxy holds *)
Section CLIENT.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (cap : nat).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (HR : HeadReads (whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Local Abbreviation Completes := (Completes K Kq C cap).

Lemma ser_parts q : ser_ok q = true -> field_values s_transfer_encoding (req_fields q) = [] /\ host_ok 1 (req_fields q) = true /\ req_version q = (1, 1) /\ forallb field_ok (req_fields q) = true /\
  cl_ok (req_fields q) (req_body q) = true /\ matchb method_r (req_method q) = true /\ matchb request_target (req_target q) = true /\ target_ok strict (req_method q) (req_target q) = true.
Proof.
  unfold ser_ok. rewrite !andb_true_iff. intros [[[[[[[[[[H1 H2] H3] H4] H5] H6] H7] H8] H9] H10] _]. repeat split; try assumption.
  - destruct (field_values _ _); [reflexivity|discriminate].
  - apply Nat.eqb_eq in H4, H5. destruct (req_version q). cbn in *. congruence.
Qed.

Theorem client_record q y r rest : ser_ok q = true -> req_method q <> m_connect -> Completes (ser q ++ y) r rest ->
  rest = y /\ hl_m (r_line r) = req_method q /\ hl_u (r_line r) = req_target q /\ ver11 (hl_v (r_line r)) = true /\ r_data r = req_body q /\ r_tlrs r = [] /\
  exists s, index_all false ix0 (req_fields q) = Some (s, r_hdrs r).
Proof.
  intros Ok Nc A. destruct (ser_parts q Ok) as (NT & Ho & Ve & _). destruct (host_one _ Ho) as (h & Hh). pose proof (ser_roundtrip q y Ok) as RQ.
  destruct (completes_model K Kok Kq C cap OK QOK HR Hcap _ _ _ _ _ _ _ A RQ Nc NT) as (T & cl & M).
  destruct (hap_req_agree _ _ _ _ _ _ _ _ _ _ _ _ _ M RQ) as (H1 & H2 & H3 & H4). destruct (hap_req_agree_full _ _ _ _ _ _ _ _ _ _ _ _ _ M RQ) as (H5 & s & out & addh & Hi & Hu & Hf).
  destruct (index_all_host1 _ h Hh ix0 s out eq_refl eq_refl Hi) as [Hs _]. rewrite Hs in Hu. rewrite (uri_check_host _ _ _ _ Hu), app_nil_r in Hf.
  repeat (split; [congruence|]). split; [|split; [congruence|split; [exact T|exists s; rewrite Hf; exact Hi]]].
  assert (Vo : vsn_ok (hl_v (r_line r)) = true).
  { destruct (completes_head K Kok Kq C cap OK QOK _ _ _ A) as (c0 & wb & E & (st & len & (x & Hh0) & _) & Lc). destruct (HR _ _ _ _ _ _ _ Hh0 ltac:(lia)) as (_ & H). destruct (H ltac:(congruence)) as (? & ? & ? & ? & _ & _ & _ & _ & V & _). exact V. }
  rewrite Ve in H5. unfold vsn_ok in Vo. apply orb_true_iff in Vo as [E|E]; apply bytes_eqb_eq in E; rewrite E in *; [discriminate H5|reflexivity].
Qed.

(** The record that [D] starts from, whatever body length the
    demultiplexer notes: with another than the body has, [D] is outside. *)
Definition rec_from (r : hreq) (len : N) : hrec := HRec (r_line r) (r_hdrs r) (r_flags r) len (r_data r).

Theorem client_good q y r rest len : ser_ok q = true -> req_method q <> m_connect -> Completes (ser q ++ y) r rest -> FlagsOf q (r_flags r) -> body_whole_b (rec_from r len) = true ->
  Good (rec_from r len) /\ Sound (rec_from r len) /\ filter kept (r_hdrs r) = filter kept (req_fields q).
Proof.
  intros Ok Nc A (Fv & s' & out' & Hi' & Fc & _ & _ & _ & Fu) B. destruct (client_record _ _ _ _ Ok Nc A) as (_ & Em & Et & Ev & Ed & _ & s & Hi). rewrite Hi in Hi'. injection Hi' as <- <-.
  destruct (ser_parts q Ok) as (NT & Ho & Ve & Fk & Cl & Mm & Mt & Tf).
  assert (H1 : length (field_values s_host (req_fields q)) <= 1) by (destruct (host_one _ Ho) as (h & ->); cbn; lia).
  assert (L1 : length (field_values s_content_length (req_fields q)) <= 1 /\ Forall (matches content_length) (field_values s_content_length (req_fields q))).
  { unfold cl_ok in Cl. destruct (field_values s_content_length (req_fields q)) as [|v [|v2 vs]]; [cbn; auto|split; [cbn; lia|constructor; [apply matchb_spec; apply andb_true_iff in Cl as [Cl _]; exact Cl|constructor]]|discriminate Cl]. }
  destruct L1 as [L1 L2]. pose proof (index_all_kept _ _ _ _ Hi eq_refl (conj H1 (fun _ => eq_refl)) (conj L1 (fun _ => eq_refl)) L2) as Kp.
  assert (Fvs : forall n, (forall f : field, lower (fst f) = n -> kept f = true) -> field_values n (r_hdrs r) = field_values n (req_fields q)) by (intros n Kn; rewrite <- (kept_values n _ Kn), Kp; exact (kept_values n _ Kn)).
  assert (Kh : forall n, has_us n = false -> bytes_eqb n s_connection || bytes_eqb n HapHeaders.s_upgrade || bytes_eqb n s_te || bytes_eqb n s_transfer_encoding = false -> forall f : field, lower (fst f) = n -> kept f = true).
  { intros n U N f <-. rewrite has_us_lower in U. rewrite !orb_false_iff in N. destruct N as [[[N1 N2] N3] N4]. unfold kept. rewrite U, N1, N2, N3, N4. reflexivity. }
  split; [|split; [|exact Kp]].
  - constructor; cbn [rec_from hr_line hr_hdrs hr_flags hr_len].
    + exact (index_all_flr _ _ _ _ Hi Fk).
    + rewrite Ev, Fv, Ve. reflexivity.
    + rewrite (Fvs s_content_length (Kh s_content_length eq_refl eq_refl)), Fc. pose proof (index_all_cl _ _ _ _ _ Hi) as Hc. cbn [ix0 ix_clen] in Hc. destruct Hc as [[E1 ->]|(v & cl & w & E1 & E2 & E3)]; [exact E1|].
      rewrite E3. rewrite E1 in *. inversion L2 as [|? ? Mv _]; subst. destruct (digits_clean v Mv) as [Nv Dv]. pose proof (cl_parse_word v cl w Nv Dv E2) as ->. exists v. split; [reflexivity|]. rewrite E2. do 3 f_equal.
      destruct (cl_parse_w _ _ _ E2) as [_ V]. unfold cl_ok in Cl. rewrite E1 in Cl. apply andb_true_iff in Cl as [_ Cl]. apply Nat.eqb_eq in Cl.
      unfold body_whole_b in B. cbn [rec_from hr_flags hr_len hr_data] in B. rewrite Fc, E3 in B. apply N.eqb_eq in B. rewrite B, Ed, <- Cl, V. symmetry. apply N2Nat.id.
    + rewrite Fu. intros U. exact (proj2 (index_all_upg _ _ _ _ Hi U)).
  - constructor; cbn [rec_from hr_line hr_hdrs]; rewrite ?Em, ?Et; try assumption.
    unfold host_ok in *. rewrite fv_trimf, (Fvs s_host (Kh s_host eq_refl eq_refl)), <- fv_trimf.
    replace (map trimf (req_fields q)) with (req_fields q); [exact Ho|]. symmetry. rewrite <- (map_id (req_fields q)) at 2. apply map_ext_in. intros f Hf. rewrite forallb_forall in Fk. exact (proj2 (field_ok_xfield f (Fk f Hf))).
Qed.

(** ** All together (IV377, IV379) *)
Theorem forward p q y r rest len h : ser_ok q = true -> req_method q <> m_connect -> Completes (ser q ++ y) r rest -> FlagsOf q (r_flags r) -> D (rec_from r len) = DFwd h ->
  let a := fwd_request p (rec_from r len) in
  ser_ok a = true /\ FwdCorr q a /\
  exists o, W p h = Some o /\ o = qw_bytes_sp (mkQw hex (req_method q) (req_target q) (fwd_fields p (rec_from r len)) QLen (req_body q)) /\
    (forall z, Req strict (o ++ z) a z (negb (persistent 1 (req_fields a)))) /\ (forall q', ser_ok q' = true -> ser q' <> o).
Proof.
  intros Ok Nc A F HD a. destruct (d_message _ _ HD) as (Dom & _). assert (B : body_whole_b (rec_from r len) = true) by (unfold in_dom in Dom; apply andb_true_iff in Dom as [_ Dom]; exact Dom).
  destruct (client_good _ _ _ _ _ Ok Nc A F B) as (G & S & Kp). destruct (client_record _ _ _ _ Ok Nc A) as (_ & Em & Et & _ & Ed & _). destruct (ser_parts q Ok) as (_ & _ & Ve & Fk & _).
  destruct (w_request p _ _ G S HD) as (Oa & o & HW & Eo & Rd). split; [exact Oa|]. split.
  - constructor; unfold a, fwd_request; cbn [req_method req_target req_version req_body req_fields req_trailers rec_from hr_line hr_data]; try congruence.
    + rewrite kept_trimf, fwd_kept. change (hr_hdrs (rec_from r len)) with (r_hdrs r). rewrite Kp, map_map. apply map_ext_in. intros f Hf. apply filter_In in Hf as [Hf _]. rewrite forallb_forall in Fk. pose proof (proj2 (field_ok_xfield f (Fk f Hf))) as T.
      unfold trimf, lower_hdr in *. cbn [fst snd]. f_equal. exact (f_equal snd T).
    + rewrite fv_trimf, fwd_te. reflexivity.
  - exists o. split; [exact HW|]. split; [rewrite Eo; cbn [rec_from hr_line hr_data]; rewrite Em, Et, Ed; reflexivity|]. split; [exact Rd|exact (w_not_ser p _ _ _ G S HD HW)].
Qed.

(** The same in HF's terms (IV-F111): the octets [o], alone, are the
    request [a], whatever follows them on the connection. *)
Lemma octets_all o a c : (forall z, Req strict (o ++ z) a z c) -> ReqOctets strict o a c.
Proof. intros H. destruct (proj1 (req_octets strict _ _ _ _) (H [])) as (u & E & U). rewrite !app_nil_r in E. rewrite E. exact U. Qed.
Theorem forward_octets p q y r rest len h : ser_ok q = true -> req_method q <> m_connect -> Completes (ser q ++ y) r rest -> FlagsOf q (r_flags r) -> D (rec_from r len) = DFwd h ->
  let a := fwd_request p (rec_from r len) in
  exists o, W p h = Some o /\ ReqOctets strict o a (negb (persistent 1 (req_fields a))) /\ ser_ok a = true /\ FwdCorr q a.
Proof.
  intros Ok Nc A F HD a. destruct (forward p _ _ _ _ _ _ Ok Nc A F HD) as (Oa & Co & o & HW & _ & Rd & _). exists o. split; [exact HW|]. split; [exact (octets_all _ _ _ Rd)|]. split; [exact Oa|exact Co].
Qed.

(** When [D] hands on, in terms of [q]: with the body length noted right,
    everything but the four cases that the domain leaves out, and the two
    that HAProxy refuses. *)
Theorem decides q y r rest : ser_ok q = true -> req_method q <> m_connect -> Completes (ser q ++ y) r rest -> FlagsOf q (r_flags r) ->
  plain_target (req_target q) = true -> (hflag F_CONN_UPG (r_flags r) && hflag F_UPG_HDR (r_flags r) = false) ->
  let c := rec_from r (N.of_nat (length (req_body q))) in D c = DRefuse /\ refused c = true \/ exists h, D c = DFwd h.
Proof.
  intros Ok Nc A F Pt Nu c. pose proof F as (Fv & s' & out' & Hi' & Fc & Fk & Fx & _). destruct (client_record _ _ _ _ Ok Nc A) as (_ & Em & Et & _ & Ed & _ & s & Hi). rewrite Hi in Hi'. injection Hi' as <- <-.
  destruct (ser_parts q Ok) as (NT & _ & Ve & _ & Cl & _).
  assert (Dm : in_dom c = true).
  { unfold in_dom, c. cbn [rec_from hr_flags hr_line]. rewrite Fv, Ve, Fk, Fx, Nu, Em, Et, Pt. pose proof (index_all_te _ _ _ _ _ Hi) as Te. rewrite NT in Te. cbn in Te. rewrite Te.
    pose proof (index_all_chnk _ _ _ _ Hi NT) as Ck. rewrite Ck. replace (is_connect (find_meth (req_method q))) with false by (symmetry; destruct (find_meth (req_method q)) eqn:E; try reflexivity; exfalso; exact (Nc (find_connect _ E))).
    cbn. unfold body_whole_b. cbn [rec_from hr_flags hr_len hr_data]. rewrite Fc, Ed. pose proof (index_all_cl _ _ _ _ _ Hi) as Hc. cbn [ix0 ix_clen] in Hc. destruct Hc as [[E1 ->]|(v & cl & w & E1 & _ & ->)]; [unfold cl_ok in Cl; rewrite E1 in Cl; exact Cl|apply N.eqb_refl]. }
  unfold D. rewrite Dm. cbn [negb]. destruct (refused c); [left; auto|right; eexists; reflexivity].
Qed.
(** ** From the state of the demultiplexer (IV364)

    [D] reads [HapDemux.dst] itself.  That the body length noted there is
    the number of octets handed on is not a premise: it holds for every
    finished run without the chunked coding. *)
Definition Counted (q : hapreq) : Prop :=
  match q_state q with
  | MHdr _ => True
  | MData => hflag F_CHNK (q_flags q) = false -> (N.of_nat (length (q_data q)) + q_curr q = q_body q)%N
  | MDone => hflag F_CHNK (q_flags q) = false -> N.of_nat (length (q_data q)) = q_body q
  | _ => hflag F_CHNK (q_flags q) = true
  end.

Lemma counted_step T q e q' : StagesOk T -> Counted q -> HStage T q e q' -> Counted q'.
Proof.
  intros SO I St. unfold Counted in *. destruct St; cbn [q_state q_flags q_curr q_body q_data q_eat q_fail] in *; try exact I; try exact Logic.I;
    match goal with H : q_state _ = _ |- _ => rewrite H in I end; try exact I; try exact Logic.I.
  - pose proof (head_state _ SO _ _ _ _ _ _ _ H1) as N. destruct st; cbn in N; try contradiction; destruct N as [N1 N2]; cbn; try exact N1; intros _; [reflexivity|rewrite N2; reflexivity].
  - destruct (q_curr q - N.of_nat k =? 0)%N eqn:Z.
    + apply N.eqb_eq in Z. destruct (hflag F_CHNK (q_flags q)); [reflexivity|]. intros F. specialize (I F). rewrite length_app, length_firstn. lia.
    + intros F. specialize (I F). rewrite length_app, length_firstn. lia.
  - intros F. specialize (I F). lia.
  - destruct (n =? 0)%N; [exact I|congruence].
  - congruence.
Qed.
Lemma counted_run T q h q' : StagesOk T -> HapRun T q h q' -> Counted q -> Counted q'.
Proof. intros SO R. induction R as [q|q h q1 e q2 _ IH St]; intros I; [exact I|exact (counted_step _ _ _ _ SO (IH I) St)]. Qed.

Theorem record_held b tr o w : DRun K (quiet_stages K Kq C) (no_undo K) cap b tr (o, w) -> d_stat K w = DBlk ->
  exists r, Completes (b ++ d_recvd K tr) r (skipn (offs o) (d_buf K w)) /\ d_flags K w = r_flags r /\ rec_of K w = Some (rec_from r (d_body K w)) /\
    (hflag F_CHNK (r_flags r) = false -> d_body K w = N.of_nat (length (r_data r))).
Proof.
  intros R G. destruct (demux_quiet K Kok Kq C cap OK _ _ _ _ R G) as (evs & Q & Dn). destruct (quiet_req K Kok C OK Kq QOK _ _ _ Q) as (h0 & n & l0 & hs0 & _ & Hr).
  pose proof (ic_whole _ _ _ OK _ (qk_k0 K Kok C Kq QOK)) as SO.
  destruct (hrun_done _ SO _ _ _ Hr Dn) as (c & wb & st & len & l & _ & Hl & _). cbn [d_view q_line] in Hl.
  pose proof (counted_run _ _ _ _ SO Hr Logic.I) as Ct. unfold Counted in Ct. cbn [d_view q_state q_flags q_body q_data] in Ct. rewrite Dn in Ct.
  exists (HReqd l (d_hdrs K w) (d_flags K w) (d_data K w) (d_tlrs K w)). split; [exists b, tr, o, w; repeat split; assumption|]. split; [reflexivity|].
  split; [unfold rec_of; rewrite Dn, Hl; reflexivity|]. intros F. symmetry. exact (Ct F).
Qed.

(** The whole of it, from the state that HAProxy holds: [D] is applied to
    [rec_of w], and refuses or hands on. *)
Theorem forward_held p q y b tr o w : ser_ok q = true -> req_method q <> m_connect ->
  DRun K (quiet_stages K Kq C) (no_undo K) cap b tr (o, w) -> d_stat K w = DBlk -> b ++ d_recvd K tr = ser q ++ y ->
  FlagsOf q (d_flags K w) -> plain_target (req_target q) = true -> hflag F_CONN_UPG (d_flags K w) && hflag F_UPG_HDR (d_flags K w) = false ->
  exists c, rec_of K w = Some c /\
    (D c = DRefuse /\ refused c = true \/
     exists h x a, D c = DFwd h /\ W p h = Some x /\ ser_ok a = true /\ FwdCorr q a /\ ReqOctets strict x a (negb (persistent 1 (req_fields a)))).
Proof.
  intros Ok Nc R G E F Pt Nu. destruct (record_held _ _ _ _ R G) as (r & A & Ef & Er & Lb). rewrite E in A. rewrite Ef in F, Nu.
  assert (Ln : d_body K w = N.of_nat (length (req_body q))).
  { destruct (client_record _ _ _ _ Ok Nc A) as (_ & _ & _ & _ & Ed & _). rewrite <- Ed. apply Lb. destruct F as (_ & s & out & Hi & _ & Ck & _). rewrite Ck. exact (index_all_chnk _ _ _ _ Hi (proj1 (ser_parts q Ok))). }
  rewrite Ln in Er. eexists. split; [exact Er|]. destruct (decides _ _ _ _ Ok Nc A F Pt Nu) as [X|(h & HD)]; [left; exact X|right].
  destruct (forward_octets p _ _ _ _ _ _ Ok Nc A F HD) as (x & HW & Rd & Oa & Co). do 3 eexists. split; [exact HD|]. split; [exact HW|]. split; [exact Oa|]. split; [exact Co|exact Rd].
Qed.
End CLIENT.
