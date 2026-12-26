(** * HAProxy's forwarded request against HF's rules for proxies (IV460 to IV482)

    [HFProxy.FwdReq lv px q q'] lists what RFC 9110 §7.6, §7.7 and RFC 9112
    §3.2 let a proxy with the configuration [px] do to a request [q].  Here
    [q] is a client's request and [a] what a strict reader takes from
    HAProxy's text for it ([HapOptions.Sent]).  Each rule is taken by
    itself, for every [px]:

    - kept whatever the configuration: [rules_kept], [rule_length];
    - kept exactly under a condition on the request: [rule_max] (§7.6.2),
      [rule_host_named], [rule_fields] (§5.1),
      [rule_proxy_auth] (§11.7.2);
    - the fields that Connection names (§7.6.1): [rule_named]: such a field
      goes on with its value, so it is allowed only as a field of the
      proxy's own with the very value received.  [named_twice]: no one
      configuration allows two requests with different values.
      [rule_keep_alive]: Keep-Alive with its option, never;
    - the fields known to be for one hop: [rule_known], [te_out];
    - Via (§7.6.3): [rule_via]: none is added, so [never_forwarded]: no [px]
      whose name is not in the request's Via already allows the output;
    - [forward_iff]: the whole of [FwdReq] is equivalent to what is left of the
      rules once those of [rules_kept] are taken out;
    - [only_via]: for a request and a configuration with all seven conditions
      of [Simple], the request [with_via a], which is [a] with one member of
      Via added to the record, has every rule of [FwdReq], at every level.
      Nothing is said of a run that sends [with_via a].

    Of the function models [HapHtx.D] and [HapEmit.W], in the domain of [D]
    (no rule of the configuration adds or removes a field).  No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Arith Lia.
From FvHttp Require Import HapHeaders HapReq HapFull HapFwd ReqFwd ReqFwdSp.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser FwdSer Proxy LastHop ClientReq Server HFContext HFStatus HFVia HFProxy.
From FvHttp Require HFField HFTargetUri.
From HapFV Require Import HapState.
From FvHapBridge Require Import HapHtx HapEmit.
From IVLife Require HapLength.
From IVLife Require Import HapOutput HapForward HapOptions.
Import ListNotations.
Local Open Scope list_scope.

(** ** The target *)
Lemma plain_none m t : plain_target t = true -> uri_authority t = None /\ target_authority t = None /\ origin_target m t = t.
Proof.
  destruct t as [|c t]; [discriminate|]. cbn [plain_target]. intros H. apply orb_true_iff in H.
  assert (C : c = Byte.x2f \/ c = Byte.x2a) by (destruct H as [H|H]; apply byte_eqb_eq in H; auto). clear H.
  assert (Hs : http_scheme (c :: t) = None).
  { unfold http_scheme. cbn [split_first]. replace (byte_eqb c COLON) with false by (destruct C as [->| ->]; reflexivity). destruct (split_first COLON t) as [[u r]|]; [|reflexivity]. destruct C as [->| ->]; reflexivity. }
  split; [|split].
  - unfold uri_authority. cbn [split_first]. replace (byte_eqb c COLON) with false by (destruct C as [->| ->]; reflexivity). destruct (split_first COLON t) as [[u [|x [|y r]]]|]; try reflexivity.
    destruct C as [->| ->]; reflexivity.
  - unfold target_authority. rewrite Hs. reflexivity.
  - unfold origin_target, target_rest. rewrite Hs. reflexivity.
Qed.

(** ** Fields *)
Definition Touched (n : bytes) : Prop := has_us n = true \/ In n [s_connection; H1Ser.s_upgrade; s_te_n; s_transfer_encoding].
Lemma kept_name n : has_us n = false -> ~ In n [s_connection; H1Ser.s_upgrade; s_te_n; s_transfer_encoding] -> forall f : field, lower (fst f) = n -> kept f = true.
Proof.
  intros U N f <-. rewrite has_us_lower in U. unfold kept. rewrite U. cbn [In] in N.
  rewrite (eqb_no (lower (fst f)) s_connection), (eqb_no (lower (fst f)) HapHeaders.s_upgrade), (eqb_no (lower (fst f)) s_te), (eqb_no (lower (fst f)) s_transfer_encoding); [reflexivity|..]; intros E; apply N; rewrite E; auto 6.
Qed.

Lemma index_us n fs : has_us n = true -> forall s0 s out, HapHeaders.index_all false s0 fs = Some (s, out) -> field_values n out = [].
Proof.
  intros U. induction fs as [|[m v] fs IH]; intros s0 s out H; cbn [HapHeaders.index_all] in H; [injection H as _ <-; reflexivity|].
  destruct (HapHeaders.index false s0 (m, v)) as [[s1 o]|] eqn:Ei; [|discriminate]. destruct (HapHeaders.index_all false s1 fs) as [[s2 o']|] eqn:Ea; [|discriminate]. injection H as _ <-.
  rewrite HFField.fv_app, (IH _ _ _ Ea), app_nil_r. unfold HapHeaders.index in Ei. destruct (has_us m) eqn:Um; [injection Ei as _ <-; reflexivity|].
  assert (K : forall w, field_values n [(m, w)] = []).
  { intros w. unfold field_values. cbn [filter fst]. rewrite eqb_no; [reflexivity|]. intros E. rewrite <- E, has_us_lower in U. congruence. }
  repeat match type of Ei with
  | context [let (_, _) := ?x in _] => destruct x
  | context [if ?b then _ else _] => destruct b
  | context [match ?b with _ => _ end] => destruct b
  end; try discriminate; injection Ei as _ <-; auto.
Qed.

Lemma index_te fs : forall s0 s out, HapHeaders.index_all false s0 fs = Some (s, out) -> field_values s_te_n out = field_values s_te_n fs.
Proof.
  induction fs as [|[m v] fs IH]; intros s0 s out H; cbn [HapHeaders.index_all] in H; [injection H as _ <-; reflexivity|].
  destruct (HapHeaders.index false s0 (m, v)) as [[s1 o]|] eqn:Ei; [|discriminate]. destruct (HapHeaders.index_all false s1 fs) as [[s2 o']|] eqn:Ea; [|discriminate]. injection H as _ <-.
  change ((m, v) :: fs) with ([(m, v)] ++ fs). rewrite !HFField.fv_app, (IH _ _ _ Ea). f_equal. unfold field_values. cbn [filter fst]. destruct (bytes_eqb (lower m) s_te_n) eqn:E.
  - apply bytes_eqb_eq in E. unfold HapHeaders.index, HapHeaders.ieq in Ei. rewrite <- (has_us_lower m), E in Ei. change (has_us s_te_n) with false in Ei.
    change (bytes_eqb s_te_n s_transfer_encoding) with false in Ei. change (bytes_eqb s_te_n s_content_length) with false in Ei. change (bytes_eqb s_te_n s_connection) with false in Ei.
    change (bytes_eqb s_te_n HapHeaders.s_upgrade) with false in Ei. change (bytes_eqb s_te_n s_host) with false in Ei. rewrite andb_false_r in Ei. injection Ei as _ <-. cbn [filter fst]. rewrite E. reflexivity.
  - assert (K : forall w, map snd (filter (fun f : field => bytes_eqb (lower (fst f)) s_te_n) [(m, w)]) = []) by (intros w; cbn [filter fst]; rewrite E; reflexivity).
    unfold HapHeaders.index in Ei.
    repeat match type of Ei with
    | context [let (_, _) := ?x in _] => destruct x
    | context [if ?b then _ else _] => destruct b
    | context [match ?b with _ => _ end] => destruct b
    end; try discriminate; injection Ei as _ <-; auto.
Qed.

Section ONE.
Variables (p : phi) (c : hrec) (q a : request) (px : proxy).
Hypothesis S : Sent p c q a.
Local Abbreviation Q := (req_fields q).
Local Abbreviation A := (req_fields a).

Theorem same_values n : ~ Touched n -> field_values n A = field_values n Q.
Proof.
  intros N. apply (corr_values _ _ _ (se_corr _ _ _ _ S)), kept_name; [destruct (has_us n) eqn:U; [destruct (N (or_introl U))|reflexivity]|intros I; exact (N (or_intror I))].
Qed.
(** Names with an underscore are gone ("delete-underscore-in-header-name"). *)
Theorem us_gone n : has_us n = true -> field_values n A = [].
Proof.
  intros U. rewrite (se_out _ _ _ _ S). unfold fwd_request. cbn [req_fields]. rewrite fv_trimf.
  rewrite fwd_values; [|intros ->; discriminate U..]. destruct (se_index _ _ _ _ S) as (s & Hi). rewrite (index_us n Q U _ _ _ Hi). reflexivity.
Qed.
(** Of TE at most "trailers" is left, a line for a line. *)
Theorem te_out : field_values s_te_n A = map (fun _ => s_trailers) (filter te_trailers (field_values s_te_n (hr_hdrs c))).
Proof.
  rewrite (se_out _ _ _ _ S). unfold fwd_request. cbn [req_fields]. rewrite fv_trimf. unfold fwd_fields. rewrite HFField.fv_app.
  assert (O : field_values s_te_n (own_conn p (d_hdrs_out c)) = []) by (unfold own_conn; destruct (_ && _ && _); reflexivity). rewrite O, app_nil_r.
  rewrite <- (d_keeps c s_te_n ltac:(discriminate) ltac:(discriminate)). pose proof (lower_all (post_hdrs (hr_flags c) (hr_hdrs c))) as L. fold (d_hdrs_out c) in L.
  clear O. induction L as [|[n v] hs Ln _ IH]; [reflexivity|]. cbn [fst] in Ln. cbn [flat_map]. rewrite HFField.fv_app, map_app, IH. change ((n, v) :: hs) with ([(n, v)] ++ hs). rewrite HFField.fv_app, filter_app, map_app. f_equal.
  unfold out1, field_values. cbn [fst snd filter]. rewrite Ln. destruct (bytes_eqb n s_te_n) eqn:E.
  - apply bytes_eqb_eq in E. subst n. change (bytes_eqb s_te_n s_transfer_encoding) with false. change (bytes_eqb s_te_n s_connection) with false. change (bytes_eqb s_te_n s_te) with true. cbv iota. cbn [map snd filter]. destruct (te_trailers v); reflexivity.
  - destruct (bytes_eqb n s_transfer_encoding); [reflexivity|]. destruct (bytes_eqb n s_connection); [destruct (is_nil _); cbn [filter fst]; rewrite ?Ln, ?E; reflexivity|].
    change s_te with s_te_n. rewrite E. cbn [filter fst]. rewrite Ln, E. reflexivity.
Qed.
Lemma upgrade_gone : field_values H1Ser.s_upgrade A = [].
Proof.
  rewrite (se_out _ _ _ _ S). unfold fwd_request. cbn [req_fields]. rewrite fv_trimf. change H1Ser.s_upgrade with HapHeaders.s_upgrade. rewrite (fwd_upgrade p c (se_dom _ _ _ _ S) (se_good _ _ _ _ S)). reflexivity.
Qed.

Ltac untouched := let X := fresh in intros [X|X]; [vm_compute in X; discriminate X|cbn [In] in X; repeat (destruct X as [X|X]; [vm_compute in X; discriminate X|]); exact X].

(** ** The rules that hold for every request and every configuration (IV460 to IV464, IV467) *)
Lemma target_plain : plain_target (req_target q) = true.
Proof. rewrite <- (se_target _ _ _ _ S). pose proof (se_dom _ _ _ _ S) as D0. unfold in_dom in D0. rewrite !andb_true_iff in D0. tauto. Qed.
Theorem rules_kept :
  te_plain Q = true /\ next_scheme px (req_target q) = true /\ req_method a = req_method q /\ req_target a = next_target px q /\ req_version a = (1, 1) /\
  uri_authority (req_target q) = None /\ field_values s_host A = field_values s_host Q /\ field_values s_authorization A = field_values s_authorization Q /\
  req_body a = req_body q /\ req_trailers a = [] /\ field_values s_transfer_encoding A = [] /\ field_values H1Ser.s_upgrade A = [].
Proof.
  destruct (ser_parts q (se_ok _ _ _ _ S)) as (T & _ & V & _). destruct (plain_none (req_method q) _ target_plain) as (U1 & U2 & U3). pose proof (se_corr _ _ _ _ S) as [C1 C2 C3 C4 _ C6 C7].
  split; [unfold te_plain; rewrite T; reflexivity|]. split; [unfold next_scheme; rewrite U1; reflexivity|]. split; [exact C1|].
  split; [unfold next_target; rewrite U3, C2; destruct (px_next _ _); reflexivity|]. split; [congruence|]. split; [exact U1|].
  split; [apply same_values; untouched|]. split; [apply same_values; untouched|]. split; [exact C4|]. split; [exact C7|]. split; [exact C6|exact upgrade_gone].
Qed.

(** The target is in origin-form or "*", or the method is CONNECT: never
    absolute-form, where the Host sent is always that of the target. *)
Lemma forward_none : forward_host (req_method q) (req_target q) = None.
Proof.
  destruct (plain_none (req_method q) _ target_plain) as (U & _ & _). destruct (ser_parts q (se_ok _ _ _ _ S)) as (_ & _ & _ & _ & _ & _ & _ & T).
  destruct (HFTargetUri.form_ok _ _ _ T) as (M & _). unfold forward_host. destruct (HFTargetUri.form_of _ _); try exact U.
  exfalso. destruct (HFTargetUri.absolute_letter _ M) as (b & r & E & N1 & N2). pose proof target_plain as P. rewrite E in P. cbn [plain_target] in P. rewrite N1, N2 in P. discriminate P.
Qed.

(** ** The rules that hold under a condition on the request (IV463, IV465, IV466, IV468, IV469, IV474) *)

(** Max-Forwards goes on as it was.  For TRACE and OPTIONS with a value the
    rule fails whatever [px_max] is; zero is not answered. *)
Theorem max_same : field_values s_max_forwards A = field_values s_max_forwards Q. Proof. apply same_values. untouched. Qed.
Theorem rule_max : MfOk px q a <-> (mf_applies (req_method q) = true -> mf_value Q = None).
Proof.
  pose proof max_same as E. assert (V : mf_value A = mf_value Q) by (unfold mf_value; rewrite E; reflexivity). unfold MfOk. rewrite E, V. split.
  - intros (_ & H) M. destruct (mf_value Q) as [n|]; [exfalso|reflexivity]. destruct (H n M eq_refl) as (N & X). injection X as X. lia.
  - intros H. split; [auto|]. intros n M X. rewrite (H M) in X. discriminate X.
Qed.

(** Host goes on, named by Connection or not. *)
Theorem rule_host_named : field_values s_host A <> [].
Proof.
  destruct rules_kept as (_ & _ & _ & _ & _ & _ & -> & _). destruct (ser_parts q (se_ok _ _ _ _ S)) as (_ & H & _). destruct (host_one _ H) as (h & ->). discriminate.
Qed.

(** Content-Length: the right number, in its decimal text.  That the text
    is this one is not from the grammar, which allows "05", but from what
    HAProxy accepts ([HapLength]). *)
Theorem rule_length : cl_ok A (req_body a) = true /\
  (field_values s_content_length A = [] \/ field_values s_content_length A = [dec (length (req_body a))]).
Proof.
  destruct (ser_parts a (se_valid _ _ _ _ S)) as (_ & _ & _ & _ & L & _). split; [exact L|]. rewrite (same_values s_content_length) by untouched. rewrite (fc_body _ _ (se_corr _ _ _ _ S)). exact (HapLength.length_text _ _ _ _ S).
Qed.

(** §5.1: every field but those for one hop goes on unchanged, names with
    an underscore aside. *)
Theorem rule_fields :
  (forall n, EndToEnd px remade_req (conn_options Q) n -> field_values n A = field_values n Q) <->
  (forall n, EndToEnd px remade_req (conn_options Q) n -> has_us n = true -> field_values n Q = []).
Proof.
  split; intros H n E.
  - intros U. rewrite <- (H n E). exact (us_gone n U).
  - destruct (has_us n) eqn:U; [rewrite (us_gone n U), (H n E U); reflexivity|]. apply same_values. intros [X|X]; [congruence|]. destruct E as (_ & K & R & _). cbn in X, K, R. tauto.
Qed.

(** §11.7.2: Proxy-Authorization is relayed, which is allowed unless
    Connection names it. *)
Theorem rule_proxy_auth : HopAuth px Q A s_proxy_authorization <->
  field_values s_proxy_authorization Q = [] \/ field_values s_proxy_authorization Q = px_gen px s_proxy_authorization \/ ~ In s_proxy_authorization (conn_options Q).
Proof. unfold HopAuth, Kept. rewrite (same_values s_proxy_authorization) by untouched. tauto. Qed.

(** ** Connection (IV471, IV472) *)
Lemma own_in o : In o (own_opt p c) -> o = s_close.
Proof. unfold own_opt. destruct (own_conn _ _); [intros []|intros [<-|[]]; reflexivity]. Qed.
Theorem option_in o : In o (conn_options A) <-> In o (conn_options Q) /\ passes o = true \/ In o (own_opt p c).
Proof. rewrite (options_out _ _ _ _ S), in_app_iff, filter_In. tauto. Qed.

(** A field that Connection names is not removed. *)
Theorem rule_named n : In n (conn_options Q) -> ~ Touched n -> field_values n Q <> [] ->
  field_values n A = field_values n Q /\
  (field_values n A = [] \/ Own px A n <-> field_values n Q = px_gen px n /\ (passes n = true \/ In n (own_opt p c))).
Proof.
  intros I T N. pose proof (same_values n T) as E. split; [exact E|]. unfold Own. rewrite E, option_in.
  assert (NT : n <> s_transfer_encoding) by (intros ->; apply T; right; cbn; tauto). tauto.
Qed.

(** "Connection: keep-alive" with Keep-Alive: the option is taken away and
    the field stays, so that nothing announces it any more. *)
Theorem rule_keep_alive lv : In s_keep_alive_n (conn_options Q) -> field_values s_keep_alive_n Q <> [] -> ~ HopOk lv px remade_req Q A.
Proof.
  intros I N (_ & H & _). assert (T : ~ Touched s_keep_alive_n) by untouched. destruct (rule_named _ I T N) as (_ & R).
  destruct (proj1 R (H _ I ltac:(cbn; intros X; repeat (destruct X as [X|X]; [discriminate X|]); exact X))) as (_ & [X|X]); [discriminate X|discriminate (own_in _ X)].
Qed.

(** §7.6.1, SHOULD: Keep-Alive and Proxy-Connection go on also when nothing
    names them. *)
Theorem rule_known n : In n [s_keep_alive_n; s_proxy_connection] -> ~ In n (conn_options Q) -> field_values n Q <> [] ->
  Kept Q A n /\ ~ HopOk Should px remade_req Q A.
Proof.
  intros K I N. assert (T : ~ Touched n) by (destruct K as [<-|[<-|[]]]; untouched). pose proof (same_values n T) as E. split; [split; assumption|]. intros (_ & _ & H).
  destruct (H n ltac:(cbn in *; tauto)) as [X|[(_ & [X|(X & _)])|(X & _)]]; [congruence| | |destruct (X eq_refl)];
    [|exfalso; apply T; rewrite X; right; cbn; tauto].
  apply option_in in X as [(X & _)|X]; [exact (I X)|]. apply own_in in X. destruct K as [<-|[<-|[]]]; discriminate X.
Qed.

(** ** Via (IV473) *)
Theorem rule_via lv v : seen_by px Q = false -> ~ ViaOk lv v px Q A.
Proof.
  intros N (old & _ & own & E & cm & M). rewrite (same_values s_via_n) in E by untouched. unfold seen_by in N. rewrite E, existsb_app in N. apply orb_false_iff in N as (_ & N).
  cbn [existsb] in N. rewrite (via_by_own _ _ _ _ M) in N. discriminate N.
Qed.
Corollary never_forwarded lv : seen_by px Q = false -> ~ FwdReq lv px q a.
Proof. intros N F. exact (rule_via lv _ N (fq_via _ _ _ _ F)). Qed.

(** ** What is left of the eighteen rules (IV482)

    The rules of [rules_kept] and [rule_length] ask nothing; these seven remain, each
    a condition on the request and the configuration alone, but for
    [HopOk] and [ViaOk], which the theorems above treat. *)
Theorem forward_iff lv : FwdReq lv px q a <->
  LoopOk px q /\ ~ In s_host (conn_options Q) /\ HopOk lv px remade_req Q A /\
  (field_values s_proxy_authorization Q = [] \/ field_values s_proxy_authorization Q = px_gen px s_proxy_authorization \/ ~ In s_proxy_authorization (conn_options Q)) /\
  (forall n, EndToEnd px remade_req (conn_options Q) n -> has_us n = true -> field_values n Q = []) /\
  ViaOk lv (1, 1) px Q A /\ (mf_applies (req_method q) = true -> mf_value Q = None).
Proof.
  destruct rules_kept as (R1 & R2 & R3 & R4 & R5 & _ & R7 & R8 & R9 & R10 & _). pose proof forward_none as R6. destruct (ser_parts q (se_ok _ _ _ _ S)) as (_ & _ & V & _).
  pose proof rule_host_named as Nh. pose proof rule_max as Rm. pose proof rule_length as (_ & Rl0). pose proof (canon_length_ok a Rl0) as Rl. pose proof rule_fields as Rf. pose proof rule_proxy_auth as Ra. split.
  - intros F. pose proof (fq_via _ _ _ _ F) as Fv. rewrite V in Fv. split; [exact (fq_loop _ _ _ _ F)|]. split; [intros I; exact (Nh (fq_host_gone _ _ _ _ F R6 I))|]. split; [exact (fq_hop _ _ _ _ F)|].
    split; [exact (proj1 Ra (fq_proxy_auth _ _ _ _ F))|]. split; [exact (proj1 Rf (fq_fields _ _ _ _ F))|]. split; [exact Fv|exact (proj1 Rm (fq_max _ _ _ _ F))].
  - intros (H1 & H2 & H3 & H4 & H6 & H7 & H8). constructor; try assumption; try tauto; try congruence.
    + rewrite R10. apply no_trailers_ok.
Qed.

(** ** All but Via (IV482) *)

(** The output with a Via line behind it, as a configured rule could add
    it. *)
Definition with_via (r : request) : request :=
  mkRequest (req_method r) (req_target r) (req_version r) (req_fields r ++ [(s_via, via_text (via_version (1, 1)) (px_name px) None)]) (req_body r) (req_trailers r).

(** What the rules above ask of the request and of the configuration. *)
Record Simple : Prop := mkSimple {
  sm_opts : forall o, In o (conn_options Q) -> In o [s_close; s_keep_alive_n; H1Ser.s_upgrade];
  sm_hop : forall n, In n [s_close; s_keep_alive_n; s_proxy_connection; s_te_n] -> field_values n Q = [];
  sm_max : mf_applies (req_method q) = true -> mf_value Q = None;
  sm_us : forall n, has_us n = true -> field_values n Q <> [] -> px_blocks px n = true;
  sm_loop : LoopOk px q;
  sm_name : matchb received_by (px_name px) = true;
  sm_own : px_own px s_close = true }.

Lemma via_values n : field_values n (req_fields (with_via a)) = field_values n A ++ (if bytes_eqb s_via_n n then [via_text (via_version (1, 1)) (px_name px) None] else []).
Proof. cbn [with_via req_fields]. rewrite HFField.fv_app. f_equal. apply fv_one. Qed.
Lemma via_other n : n <> s_via_n -> field_values n (req_fields (with_via a)) = field_values n A.
Proof. intros N. rewrite via_values, eqb_no by congruence. apply app_nil_r. Qed.

Theorem only_via lv : Simple -> FwdReq lv px q (with_via a).
Proof.
  intros [Op Hp Mx Us Lo Nm Ow]. destruct rules_kept as (R1 & R2 & R3 & R4 & R5 & _ & R7 & R8 & R9 & R10 & _ & R12). pose proof forward_none as R6.
  destruct (ser_parts q (se_ok _ _ _ _ S)) as (_ & _ & V & _).
  assert (No : forall n, In n (conn_options Q) -> n = s_close \/ n = s_keep_alive_n \/ n = H1Ser.s_upgrade) by (intros n I; specialize (Op n I); cbn in Op; intuition).
  assert (Te : field_values s_te_n A = []).
  { rewrite te_out. destruct (se_index _ _ _ _ S) as (s & Hi). rewrite (index_te _ _ _ _ Hi), (Hp s_te_n) by (cbn; tauto). reflexivity. }
  assert (Gone : forall n, In n [s_close; s_keep_alive_n; H1Ser.s_upgrade; s_proxy_connection; s_te_n; s_transfer_encoding] -> field_values n (req_fields (with_via a)) = []).
  { intros n I. rewrite via_other by (cbn in I; repeat (destruct I as [<-|I]; [discriminate|]); destruct I). cbn [In] in I.
    destruct I as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; [rewrite same_values by untouched; apply Hp; cbn; tauto|rewrite same_values by untouched; apply Hp; cbn; tauto|exact R12|rewrite same_values by untouched; apply Hp; cbn; tauto|exact Te|exact (fc_te _ _ (se_corr _ _ _ _ S))]. }
  constructor; try assumption; cbn [with_via req_method req_target req_version req_body req_trailers].
  - intros u E. congruence.
  - intros _ _. rewrite via_other by discriminate. exact R7.
  - intros _ I. destruct (No _ I) as [X|[X|X]]; discriminate X.
  - split; [|split].
    + intros o I. unfold conn_options in I. rewrite via_other in I by discriminate. fold (conn_options A) in I. apply option_in in I as [(I & P)|I]; [|rewrite (own_in _ I); exact Ow].
      destruct (No _ I) as [->|[->| ->]]; discriminate P.
    + intros n I _. left. apply Gone. destruct (No _ I) as [->|[->| ->]]; cbn; tauto.
    + intros n I. left. apply Gone. cbn in *. tauto.
  - right. right. split; [rewrite via_other by discriminate; apply same_values; untouched|]. intros I. destruct (No _ I) as [X|[X|X]]; discriminate X.
  - rewrite via_other by discriminate. apply canon_length_ok. exact (proj2 rule_length).
  - intros n E. assert (Nv : n <> s_via_n) by (intros ->; destruct E as (_ & _ & E & _); cbn in E; tauto). rewrite (via_other n Nv). revert n E Nv. intros n E _. revert n E. apply rule_fields.
    intros n (_ & _ & _ & B) U. destruct (field_values n Q) eqn:X; [reflexivity|]. rewrite (Us n U) in B by (rewrite X; discriminate). discriminate B.
  - intros _. rewrite via_other by discriminate. exact R8.
  - exists (via_elems (field_values s_via_n Q)). split.
    + replace (mem s_via_n (conn_options Q)) with false; [apply VE_same|]. symmetry. apply not_true_iff_false. intros I. apply mem_In in I. destruct (No _ I) as [X|[X|X]]; discriminate X.
    + rewrite V. assert (M : ViaMember (via_version (1, 1)) (px_name px) None (via_text (via_version (1, 1)) (px_name px) None)) by (apply via_text_member; [apply matchb_spec; reflexivity|apply matchb_spec; exact Nm|exact I]).
      eexists. split; [|exists None; exact M]. rewrite via_values. change (bytes_eqb s_via_n s_via_n) with true. cbv iota. rewrite via_elems_app, (via_elems_one _ _ _ _ M), same_values by untouched. reflexivity.
  - destruct (proj2 rule_max Mx) as (M1 & M2). unfold MfOk, mf_value. rewrite via_other by discriminate. split; [exact M1|exact M2].
  - intros _. exact R9.
  - rewrite R10. apply no_trailers_ok.
Qed.
End ONE.

(** ** One configuration for two requests (IV472)

    A proxy may have a field of its own with the name that Connection gave.
    But its value is then the proxy's, the same for every request. *)
Theorem named_twice p c q a p' c' q' a' px lv lv' n : Sent p c q a -> Sent p' c' q' a' -> ~ Touched n -> ~ In n remade_req ->
  In n (conn_options (req_fields q)) -> In n (conn_options (req_fields q')) ->
  field_values n (req_fields q) <> [] -> field_values n (req_fields q') <> [] -> field_values n (req_fields q) <> field_values n (req_fields q') ->
  ~ (HopOk lv px remade_req (req_fields q) (req_fields a) /\ HopOk lv' px remade_req (req_fields q') (req_fields a')).
Proof.
  intros S S' T R I I' N N' D ((_ & H & _) & (_ & H' & _)). destruct (rule_named p c q a px S n I T N) as (_ & X). destruct (rule_named p' c' q' a' px S' n I' T N') as (_ & X').
  destruct (proj1 X (H n I R)) as (E & _). destruct (proj1 X' (H' n I' R)) as (E' & _). congruence.
Qed.
