(** REF-X11 on.  The entries of HF that apply to the three HTTP/1.1
    programs and had no theorem, or only part of one: the target a request
    names and whether it is served, the exchange with its conditions, the
    change of protocol, the client's Content-Length, and, for the proxy,
    the cleaning of both field sections, the trailers and a 206. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SenderRules HFUri HFOrigin HFResource HFTargetUri HFAuthority HFContext HFSyntax HFStatus HFMethod HFProcessing
  HFField HFTrailer HFFieldPolicyRoute HFExchange HFProxy HFClientRead HFServerRead HFDuplex.
From FvHttp Require RefConform HFCacheAdmission HFLengthPolicy HFRenegotiate HFTrailerRelay HFTranslateTrailers HFRelayPartial HFH3Message HFSwitch HFProcessing Origin.
From FvHttp Require Import Proxy Conditional HFConditional RefPolicy RefServer RefApp RefDuty RefSwitch RefObligations RefCalendar RefOutbound RefFields RefProxy HFProcessing.
Import ListNotations.

(** ** Which target, and may it be served *)
Definition clear_in := mkIn None false None.
Definition https_target q :=
  match target_of clear_in q with
  | Some u => match ident_of u with Some i => match o_scheme (i_origin i) with Https => true | Http => false end | None => false end
  | None => false end.
Definition taken q := match destination q with VServe _ _ => true | _ => false end.
(** The connection is not secured and the program trusts no gateway, so an
    https target is not served; and what is served has a target. *)
Definition target_known q := exists u i, target_of clear_in q = Some u /\ ident_of u = Some i /\ HttpUri false u /\ RouteOk Should site plain_link q (VServe u i).
Theorem admission q : OriginAdmission false true (https_target q) false (taken q) /\ (taken q = true -> target_known q).
Proof.
  unfold taken. pose proof (route_ok Should site plain_link q) as R. fold (destination q) in R.
  destruct (destination q) as [u i| |]; try (split; [intros X; discriminate X|intros X; discriminate X]).
  inversion R as [u' i' T I U F _| | |]; subst. change (target_of clear_in q = Some u) in T. split.
  - intros _. right. split; [reflexivity|]. unfold https_target. rewrite T, I. unfold fit in F. cbn in F. destruct (o_scheme (i_origin i)); [intros X; discriminate X|discriminate F].
  - intros _. exists u,i. split; [exact T|]. split; [exact I|]. split; [exact (proj2 U eq_refl)|exact R].
Qed.
(** Nothing is done for a request that is not taken: the origin server
    refuses it, and the proxy does not forward it. *)
Theorem taken_first q : (policy q = None -> taken q = true) /\ (eligible q = true -> taken q = true).
Proof. unfold policy, eligible, taken. destruct (destination q); split; intros X; first [reflexivity|discriminate X]. Qed.

(** ** The exchange, with the limits of the method registry *)
Theorem registered reg lv pre q o : Processing lv (method_ctx ordinary_app (choices pre) lv tt q) q o ->
  HFCacheAdmission.registered_processing reg lv (method_ctx ordinary_app (choices pre) lv tt q) q o.
Proof.
  intros P. split; [exact P|]. intros r ->. destruct (allowed_already _ _ _ _ P) as (_ & _ & X & _). discriminate X.
Qed.
Definition carries q (o : HFProcessing.outcome) (r : resp) :=
  match o with
  | OPerform r' | ONotModified r' | OFailed r' | OAlready r' | OPartial r' | OUnsat r' => r' = r
  | OReject => RejectOk ordinary_app Should tt q r
  | OForward _ => False end.
Theorem final_registered d reg q cl r w k : reply q cl = (r,w,k) -> k <> CTunnel ->
  let x := method_ctx ordinary_app (choices (decided q)) Should tt q in
  HFExchange.Exchange ordinary_app (choices (decided q)) Should tt q tt (to_resp (dated d r)) /\
  exists o, HFCacheAdmission.registered_processing reg Should x q o /\ carries q o (to_resp (dated d r)).
Proof.
  intros A K x. destruct (RefConform.dated_on d r) as (o & ->). pose proof (final_exchange o _ _ _ _ _ A K) as E. fold (on o r) in *. split; [exact E|].
  inversion E as [s' r' P _|v s' r' P C _|v s' r' P C _|s' r' P C _]; subst; eexists; (split; [apply registered; exact P|]).
  - reflexivity.
  - destruct C as [->|[->| ->]]; reflexivity.
  - destruct C as [->| ->]; reflexivity.
  - exact C.
Qed.
(** Both for one answer: no success, and no judgment on a condition,
    without a target that may be served. *)
Definition granted (r : response) := is_2xx (rsp_status r) || (rsp_status r =? 304) || (rsp_status r =? 412).
Record entry_duties q r : Prop := {
  ed_admission : OriginAdmission false true (https_target q) false (granted r) /\ (granted r = true -> taken q = true /\ target_known q);
  ed_exchange : exists pre, HFExchange.Exchange ordinary_app (choices pre) Should tt q tt (to_resp r) /\
    forall reg, exists o, HFCacheAdmission.registered_processing reg Should (method_ctx ordinary_app (choices pre) Should tt q) q o /\ carries q o (to_resp r) }.
Lemma granted_taken q cl r w k : reply q cl = (r,w,k) -> granted r = true -> taken q = true.
Proof.
  unfold reply, policy, taken. destruct (destination q) as [u i|st|]; [reflexivity| |]; intros A G; exfalso.
  - destruct (Nat.eqb st 421); injection A as <- _ _; discriminate G.
  - injection A as <- _ _. discriminate G.
Qed.
Theorem entries_met d q cl r w k : reply q cl = (r,w,k) -> k <> CTunnel -> entry_duties q (dated d r).
Proof.
  intros A K. assert (G : granted (dated d r) = granted r) by (unfold granted; now rewrite dated_status). constructor.
  - rewrite G. pose proof (granted_taken _ _ _ _ _ A) as T. destruct (admission q) as [X Y]. split; [|intros E; split; [exact (T E)|exact (Y (T E))]].
    intros E. exact (X (T E)).
  - exists (decided q). split; [exact (proj1 (final_registered d (fun _ => None) _ _ _ _ _ A K))|]. intros reg. exact (proj2 (final_registered d reg _ _ _ _ _ A K)).
Qed.
(** The upload that is refused before its content is in. *)
Theorem early_met d q : early_upload q = true -> entry_duties q (dated d early413).
Proof.
  intros U. assert (G : granted (dated d early413) = false) by (unfold granted; now rewrite dated_status). constructor.
  - rewrite G. split; discriminate.
  - exists 413. destruct (RefConform.dated_on d early413) as (o & ->). pose proof (early_exchange o q U) as E. fold (on o early413) in *. split; [exact E|]. intros reg.
    inversion E as [s' r' P _|v s' r' P C _|v s' r' P C _|s' r' P C _]; subst; eexists; (split; [apply registered; exact P|]).
    + reflexivity.
    + destruct C as [->|[->| ->]]; reflexivity.
    + destruct C as [->| ->]; reflexivity.
    + exact C.
Qed.
(** A CONNECT that is granted, with its Date line. *)
Theorem connect_exchange o q : req_method q = s_CONNECT -> req_target q = local_address ->
  HFExchange.Exchange service_app (choices 200) Should tt q tt (on o (empty_ok false)).
Proof.
  intros M T.
  assert (S : forall p, req_method p = s_CONNECT -> req_target p = local_address -> MethodSem service_app Should tt p tt (on o (empty_ok false))).
  { clear q M T. intros q M T.
    assert (S : Served service_app tt q).
    { change (supported (req_method q) = true /\ In (req_method q) (if bytes_eqb (req_target q) local_address then [s_CONNECT] else [])).
      rewrite M,T. split; [reflexivity|left; reflexivity]. }
    exists tt. split; [|exact I]. unfold Effect,is_m. rewrite M. change (bytes_eqb s_CONNECT _) with false. split.
    - apply A_connect; [exact M|exact S|apply same_refl|rewrite T; reflexivity|destruct o; reflexivity].
    - split; [rewrite M; destruct o; apply framed_bare; reflexivity|]. split; [split; [destruct o; discriminate|destruct o; reflexivity]|].
      exists Dispatched. split.
      + intros u E. rewrite M in E. discriminate.
      + intros _. destruct S as [I0 A]. split.
        * intros E. rewrite M in E. discriminate.
        * split; [intros _ N; contradiction|intros E; rewrite M in E; discriminate]. }
  apply E_method; [|now apply (S (bare q))]. apply AP_plain.
  - intros X. apply admitb_spec in X. unfold admitb in X. rewrite M in X. cbn in X. repeat (apply andb_true_iff in X as [X ?]); discriminate.
  - destruct (S (bare q) M T) as (s1 & E & _). split; [now exists s1|]. split; [destruct o; unfold one_ctype; cbn; lia|discriminate].
Qed.

(** ** Upgrade *)
Lemma one_proto : HFSyntax.Send COMMA ProtoOk [echo_protocol] echo_protocol.
Proof.
  assert (H : HFSyntax.Send COMMA ProtoOk [echo_protocol] (echo_protocol ++ [])).
  { apply S_some; [|constructor]. split; [split; [discriminate|reflexivity]|exact I]. }
  exact H.
Qed.
Theorem upgrade_accepted q : policy q = None -> can_upgrade q = true -> HFRenegotiate.accepted ref_proto q [] upgrade.
Proof.
  intros P U. unfold can_upgrade in U. rewrite !andb_true_iff in U. destruct U as [[[[[_ V] X] A] B] O].
  apply Nat.leb_le in V. apply negb_true_iff in X. apply member_true in B. constructor.
  - reflexivity.
  - intros _. split; [left; reflexivity|]. split; [discriminate|]. intros w [<-|[]]. exists [echo_protocol]. split; [discriminate|].
    exact one_proto.
  - discriminate.
  - intros i j a b _ _ _ [].
  - intros u [<-|[]]. split; [split; [split; [discriminate|reflexivity]|exact I]|].
    exists echo_protocol. split; [|split; reflexivity]. unfold HFRenegotiate.offered. destruct (snd (req_version q)); [lia|exact B].
  - right. change (honours q). unfold honours, initial_record, echo_body. repeat split; intros M; rewrite M; reflexivity.
  - congruence.
Qed.
(** The client's offer. *)
Theorem upgrade_invited m t h b chunk expect up : HFRenegotiate.invitation (fun _ _ => False) (cli_req m t h b chunk expect up).
Proof.
  split; [|intros i j a c _ _ _ []]. intros Pr. unfold HFRenegotiate.present, HFRenegotiate.named in *.
  destruct up; [|exfalso; apply Pr; unfold cli_req, extras, cli_frame; destruct chunk, expect, (option_type m b), (is_nil_list (ua_cl m b)); reflexivity].
  assert (E : field_values s_upgrade (req_fields (cli_req m t h b chunk expect true)) = [echo_protocol] /\ conn_options (req_fields (cli_req m t h b chunk expect true)) = [s_upgrade]).
  { unfold cli_req, extras, cli_frame, conn_options. destruct chunk, expect, (option_type m b), (is_nil_list (ua_cl m b)); split; reflexivity. }
  destruct E as [E C]. rewrite C. split; [left; reflexivity|]. unfold protos. rewrite E. split; [discriminate|].
  intros w [<-|[]]. exists [echo_protocol]. split; [discriminate|]. exact one_proto.
Qed.

(** What the program does when it changes protocol. *)
Theorem switch_entries d q r : authorized q r ->
  req_method q = s_CONNECT /\ HFExchange.Exchange service_app (choices 200) Should tt q tt (to_resp (dated d r)) \/
  req_method q <> s_CONNECT /\ HFRenegotiate.accepted ref_proto q [] (dated d r).
Proof.
  intros (P & S & [(M & T & -> & _)|(M & -> & V & X & A & B & O)]); [left|right]; (split; [exact M|]).
  - destruct (RefConform.dated_on d (empty_ok false)) as (o & ->). now apply connect_exchange.
  - rewrite (proj1 (dated_noop d upgrade [] ltac:(cbn; lia))). apply upgrade_accepted; [exact P|]. unfold can_upgrade.
    rewrite S, X, O, (proj2 (Nat.leb_le _ _) V). cbn [negb andb]. rewrite andb_true_r. apply andb_true_iff. split; apply mem_In; assumption.
Qed.

(** ** Every final response of the origin server
    What its request was to it: answered; the start of another protocol;
    or refused, because the content that came after a 100 was not in form. *)
Inductive concluded q r : Prop :=
| CC_answered : entry_duties q r -> concluded q r
| CC_switched d r0 : authorized q r0 -> r = dated d r0 -> target_known q ->
    req_method q = s_CONNECT /\ HFExchange.Exchange service_app (choices 200) Should tt q tt (to_resp r) \/
    req_method q <> s_CONNECT /\ HFRenegotiate.accepted ref_proto q [] r -> concluded q r
| CC_malformed d st : In st [400;501;505] -> r = dated d (bare_answer st) -> concluded q r.
Lemma switch_concludes d q cl r w : reply q cl = (r,w,CTunnel) -> concluded q (dated d r).
Proof.
  intros A. destruct (reply_switch _ _ _ _ A) as (Au & _). apply (CC_switched q _ d r Au eq_refl); [|now apply switch_entries].
  apply (proj2 (admission q)), (proj1 (taken_first q)), (proj1 Au).
Qed.

(** ** The client's Content-Length: no exception is claimed. *)
Theorem client_length m t h b chunk expect up : let q := cli_req m t h b chunk expect up in let a := anticipates_content m = true in
  HFLengthPolicy.ua_length (a \/ b <> []) a b (req_fields q) False False.
Proof.
  intros q a. unfold HFLengthPolicy.ua_length, HFLengthPolicy.exclusive, HFLengthPolicy.optional_count, HFLengthPolicy.has_length,
    HFLengthPolicy.no_transfer, HFLengthPolicy.recommended, HFLengthPolicy.indicates, HFLengthPolicy.length_values.
  assert (V : field_values s_content_length (req_fields q) = (if chunk then [] else if is_nil_list (ua_cl m b) then [] else [dec (length b)]) /\
    field_values s_transfer_encoding (req_fields q) = if chunk then [s_chunked] else []).
  { unfold q, cli_req, extras, cli_frame. destruct chunk, expect, up, (option_type m b), (is_nil_list (ua_cl m b)); split; reflexivity. }
  destruct V as [-> ->]. destruct chunk.
  - split; [intros X; now destruct X|]. split; [now left|]. split; [intros _ X; discriminate X|]. now left.
  - split; [reflexivity|]. unfold ua_cl. split; [|split].
    + destruct (is_nil_list _); [now left|right]. exists (dec (length b)). split; [reflexivity|]. exact (dec_ok _).
    + intros X _. left. unfold is_nil. destruct b as [|c b]; [|discriminate]. destruct X as [X|X]; [|contradiction]. unfold a in X. rewrite X. discriminate.
    + intros -> N. left. destruct (anticipates_content m) eqn:E; [exfalso; now apply N|reflexivity].
Qed.

(** ** The proxy: both field sections *)
Lemma clear_values fs section n : field_values n (ClearHop fs section) = if existsb (bytes_eqb n) (s_connection :: conn_options fs) then [] else field_values n section.
Proof.
  unfold ClearHop, field_values. induction section as [|[k v] l IH]; [now destruct (existsb _ _)|]. cbn [filter fst].
  destruct (bytes_eqb (lower k) n) eqn:E.
  - apply bytes_eqb_eq in E. rewrite E. destruct (existsb (bytes_eqb n) _) eqn:X; cbn [negb]; [exact IH|]. cbn [filter fst]. rewrite E, HFProxy.eqb_refl_b. cbn [map]. now rewrite IH.
  - destruct (existsb (bytes_eqb (lower k)) _); cbn [negb]; [exact IH|]. cbn [filter fst]. now rewrite E.
Qed.
Definition anew n := In n [s_connection;s_via_n;s_content_length;s_host;s_max_forwards].
(** The fields sent are the cleaned ones, less those of the hop that need
    no naming in Connection, and those that the proxy writes itself. *)
Definition request_sections q a := exists h t, Removed (req_fields q) (req_trailers q) h t /\ req_trailers a = [] /\
  (forall n, HopName (req_fields q) n -> ~ anew n -> field_values n (req_fields a) = []) /\
  forall n, ~ anew n -> field_values n (req_fields a) = if existsb (bytes_eqb n) hop_known then [] else field_values n h.
Theorem request_cleaned q a : relay_req gateway q = Some a -> request_sections q a.
Proof.
  intros R. exists (ClearHop (req_fields q) (req_fields q)),(ClearHop (req_fields q) (req_trailers q)). split; [split; reflexivity|].
  unfold relay_req in R. destruct (_ && _); [|discriminate]. destruct (mf_cap gateway q) as [[q1 new]|] eqn:Mf; [|discriminate]. cbv zeta in R.
  destruct (ser_ok _); [|discriminate]. injection R as <-. split; [reflexivity|]. cbn [req_fields fwd].
  assert (G : forall n, ~ anew n -> field_values n (fwd_fields (px_name gateway) (host_set q1) ++ new) =
    if existsb (bytes_eqb n) hop_known then [] else field_values n (ClearHop (req_fields q) (req_fields q))).
  { intros n N. unfold anew in N. cbn [In] in N.
    destruct (mf_cap_spec _ _ _ _ Mf) as [_ Mo]. destruct (Mo n ltac:(intros ->; tauto)) as [M1 M2].
    assert (Op : conn_options (req_fields (host_set q1)) = conn_options (req_fields q)).
    { apply conn_options_same. rewrite host_set_other by discriminate. exact (proj1 (Mo s_connection ltac:(discriminate))). }
    rewrite field_values_app, M2, app_nil_r, fwd_values, Op, (host_set_other q1 n) by (intros ->; tauto). rewrite M1, clear_values.
    rewrite (HFProxy.eqb_neq s_via_n n), (HFProxy.eqb_neq s_content_length n) by (intros <-; tauto).
    replace (if is_nil (req_body (host_set q1)) then [] else []) with (@nil bytes) by now destruct (is_nil _). cbn [List.app]. rewrite app_nil_r.
    unfold hop. rewrite existsb_app. cbn [existsb hop_known]. rewrite (HFProxy.eqb_neq n s_connection), (HFProxy.eqb_neq n s_content_length) by (intros ->; tauto). cbn [orb]. rewrite orb_false_r.
    destruct (existsb _ (conn_options (req_fields q))), (bytes_eqb n s_keep_alive_n), (bytes_eqb n s_proxy_connection), (bytes_eqb n s_te_n), (bytes_eqb n s_transfer_encoding), (bytes_eqb n s_upgrade); reflexivity. }
  split; [|exact G]. intros n H N. etransitivity; [exact (G n N)|]. rewrite (HFFieldPolicyRoute.stripped _ _ _ H). now destruct (existsb _ _).
Qed.
Lemma response_values m r a n : relay_resp gateway m r = Some a -> n <> s_via_n -> n <> s_content_length ->
  field_values n (rsp_fields a) = if hop (conn_options (rsp_fields r)) n then [] else field_values n (rsp_fields r).
Proof.
  unfold relay_resp. cbn [gateway px_clock px_name]. destruct (_ && _); [|discriminate]. intros [= <-] V L.
  cbn [rfwd rsp_fields]. rewrite rfwd_values, (HFProxy.eqb_neq s_via_n n), (HFProxy.eqb_neq s_content_length n) by congruence. cbn [List.app]. apply app_nil_r.
Qed.
Definition anew_down n := In n [s_connection;s_via_n;s_content_length].
Definition response_sections r a := exists h t, Removed (rsp_fields r) (rsp_trailers r) h t /\ rsp_trailers a = [] /\
  (forall n, HopName (rsp_fields r) n -> ~ anew_down n -> field_values n (rsp_fields a) = []) /\
  forall n, ~ anew_down n -> field_values n (rsp_fields a) = if existsb (bytes_eqb n) hop_known then [] else field_values n h.
Theorem response_cleaned m r a last : relay_resp gateway m r = Some a -> response_sections r (relayed_as last a).
Proof.
  intros R. set (b := relayed_as last a). exists (ClearHop (rsp_fields r) (rsp_fields r)),(ClearHop (rsp_fields r) (rsp_trailers r)). split; [split; reflexivity|].
  split. { unfold relay_resp in R. cbn [gateway px_clock px_name] in R. destruct (_ && _); [|discriminate]. injection R as <-. unfold b, relayed_as. now destruct (_ && _). }
  assert (G : forall n, ~ anew_down n -> field_values n (rsp_fields b) =
    if existsb (bytes_eqb n) hop_known then [] else field_values n (ClearHop (rsp_fields r) (rsp_fields r))).
  { intros n N. unfold anew_down in N. cbn [In] in N.
    replace (field_values n (rsp_fields b)) with (field_values n (rsp_fields a)) by (unfold b, relayed_as; destruct (_ && _); [symmetry; apply closing_values; intros ->; tauto|reflexivity]).
    rewrite (response_values _ _ _ _ R) by (intros ->; tauto). rewrite clear_values.
    unfold hop. rewrite existsb_app. cbn [existsb hop_known]. rewrite (HFProxy.eqb_neq n s_connection), (HFProxy.eqb_neq n s_content_length) by (intros ->; tauto). cbn [orb]. rewrite orb_false_r.
    destruct (existsb _ (conn_options (rsp_fields r))), (bytes_eqb n s_keep_alive_n), (bytes_eqb n s_proxy_connection), (bytes_eqb n s_te_n), (bytes_eqb n s_transfer_encoding), (bytes_eqb n s_upgrade); reflexivity. }
  split; [|exact G]. intros n H N. etransitivity; [exact (G n N)|]. rewrite (HFFieldPolicyRoute.stripped _ _ _ H). now destruct (existsb _ _).
Qed.

(** ** The proxy: trailers of a response
    All of them are dropped, and the request that the proxy sent upstream
    does not promise otherwise. What is left of this entry is a condition
    on the message that goes out, [LinesOk]: a name stands on several lines
    only where its definition, in the table [d], allows it. It is needed
    and it is enough ([trailers_dropped]).

    The proxy itself repeats no name but Via, a list. A name that is
    repeated in what goes out was repeated by the upstream server, on the
    very same lines, and is not one of the hop's ([repeats_passed]). So the
    condition can be asked of those lines alone ([relayed_lines]). It does
    not follow from what the proxy accepts: RFC 9110, Section 5.3 forbids to
    "generate" such lines, which by Section 2.2 is asked of the one that
    creates them and not of one that forwards them, and the proxy forwards
    them unchanged (RefH1Ex.repeated_etag_forwarded). *)
Definition trailers_relayed a r out := forall d valid chain needed, HFTrailerRelay.definitions d ->
  (LinesOk d (rsp_fields out) <->
   HFTrailerRelay.relay_response Should d needed (HFTranslateTrailers.One false) valid (req_fields a) chain (rsp_fields r) (rsp_trailers r)
     (ClearHop (rsp_fields r) (rsp_fields r)) (rsp_fields out) (rsp_trailers out)).
Definition repeats_passed r out := forall n, 2 <= length (field_values n (rsp_fields out)) ->
  n = s_via_n /\ field_values n (rsp_fields r) <> [] \/ (n = s_content_length \/ hop (conn_options (rsp_fields r)) n = false) /\ field_values n (rsp_fields out) = field_values n (rsp_fields r).
Theorem trailers_dropped q a m r b last : relay_req gateway q = Some a -> relay_resp gateway m r = Some b -> trailers_relayed a r (relayed_as last b).
Proof.
  intros Q R d valid chain needed D. set (out := relayed_as last b).
  assert (W : wants_trailers (req_fields a) = false).
  { destruct (wants_trailers (req_fields a)) eqn:W; [|reflexivity]. destruct (own_te _ _ _ _ (relay_req_ok _ _ _ gateway_name Q) eq_refl W) as [X _]. discriminate X. }
  assert (T : rsp_trailers out = []).
  { unfold relay_resp in R. cbn [gateway px_clock px_name] in R. destruct (_ && _); [|discriminate]. injection R as <-. unfold out, relayed_as. now destruct (_ && _). }
  rewrite T. split.
  - intros L. split; [intros X; congruence|]. split; [exact D|]. split.
    + split; [|split; [intros X; now destruct X|constructor]]. apply no_trailers. exact L.
    + exists []. split; [split; [apply use_discard|intros X; congruence]|]. intros n. split; [auto|]. split; [intros X; now destruct X|now left].
  - intros (_ & _ & (G & _) & _). exact (proj1 (message_lines _ _ _ (tg_lines _ _ _ _ _ _ G))).
Qed.
Theorem repeats_kept m r b last : relay_resp gateway m r = Some b -> repeats_passed r (relayed_as last b).
Proof.
  intros R n H. set (out := relayed_as last b) in *.
  assert (Nc : n <> s_connection).
  { intros ->. pose proof (relayed_silent _ _ _ R) as S. unfold out, relayed_as in H. destruct (_ && _); [|rewrite S in H; cbn in H; lia].
    change (field_values s_connection (rsp_fields (closing b))) with (s_close :: field_values s_connection (rsp_fields b)) in H. rewrite S in H. cbn in H. lia. }
  assert (E : field_values n (rsp_fields out) = field_values n (rsp_fields b)) by (unfold out, relayed_as; destruct (_ && _); [now apply closing_values|reflexivity]).
  rewrite E in *. destruct (bytes_eqb n s_via_n) eqn:E1.
  { left. apply bytes_eqb_eq in E1. subst n. split; [reflexivity|]. intros Z. unfold relay_resp in R. cbn [gateway px_clock px_name] in R. destruct (_ && _); [|discriminate]. injection R as <-.
    cbn [rfwd rsp_fields] in H. rewrite rfwd_values, Z in H. change (bytes_eqb s_via_n s_via_n) with true in H. change (bytes_eqb s_content_length s_via_n) with false in H. destruct (hop _ _); cbn in H; lia. }
  right.
  destruct (bytes_eqb n s_content_length) eqn:E2.
  - apply bytes_eqb_eq in E2. subst n. unfold relay_resp in R. cbn [gateway px_clock px_name] in R. destruct (_ && _); [|discriminate]. injection R as <-.
    cbn [rfwd rsp_fields] in H |- *. rewrite rfwd_values in H |- *. rewrite (proj2 (hop_spec _ s_content_length)) in H |- * by (left; cbn; tauto).
    change (bytes_eqb s_via_n s_content_length) with false in *. change (bytes_eqb s_content_length s_content_length) with true in *. cbn [List.app] in *.
    destruct (bodiless _ _); [destruct (no_cl _ _); [cbn in H; lia|auto]|cbn in H; lia].
  - rewrite (response_values _ _ _ _ R) in * by (intros ->; rewrite HFProxy.eqb_refl_b in *; discriminate). destruct (hop _ n); [cbn in H; lia|auto].
Qed.
Theorem relayed_lines d r out : repeats_passed r out -> repeats d s_via_n = true ->
  (forall n, n = s_content_length \/ hop (conn_options (rsp_fields r)) n = false -> 2 <= length (field_values n (rsp_fields r)) -> repeats d n = true) -> LinesOk d (rsp_fields out).
Proof. intros P V L n H. destruct (P n H) as [[-> _]|[N E]]; [exact V|]. rewrite E in H. exact (L n N H). Qed.
(** HF's table of the fields that RFC 9110 defines is one to which the entry applies. *)
Lemma std_definitions au : HFTrailerRelay.definitions (std au) /\ repeats (std au) s_via_n = true.
Proof.
  split; [|destruct au; reflexivity]. intros n P R. unfold permitted, repeats, std in P, R. unfold HFTrailerRelay.list_based, std.
  destruct (mem n std_lists); [eauto|]. destruct (mem n std_single); [discriminate|]. destruct (bytes_eqb n _); discriminate.
Qed.

(** ** The proxy: a 206 *)
Definition part_kept r out := rsp_status r = 206 ->
  field_values Origin.s_content_range (rsp_fields out) = field_values Origin.s_content_range (rsp_fields r) /\
  field_values Origin.s_content_type (rsp_fields out) = field_values Origin.s_content_type (rsp_fields r) /\
  (HFRelayPartial.envelope (rsp_fields out) <-> HFRelayPartial.envelope (rsp_fields r)).
Theorem part_described m r a last : relay_resp gateway m r = Some a -> unusable m r = false -> part_kept r (relayed_as last a).
Proof.
  intros R U S. set (out := relayed_as last a). unfold unusable, lost_part in U. rewrite S in U. cbn [Nat.eqb andb] in U. rewrite !orb_false_iff in U. destruct U as [_ [_ [Cr Ct]]].
  assert (G : forall n, In n [Origin.s_content_range;Origin.s_content_type] -> mem n (conn_options (rsp_fields r)) = false -> field_values n (rsp_fields out) = field_values n (rsp_fields r)).
  { intros n I E. transitivity (field_values n (rsp_fields a)).
    - unfold out, relayed_as. destruct (_ && _); [apply closing_values|reflexivity]. destruct I as [<-|[<-|[]]]; discriminate.
    - rewrite (response_values _ _ _ _ R) by (destruct I as [<-|[<-|[]]]; discriminate). destruct (hop _ n) eqn:H; [|reflexivity]. exfalso.
      apply hop_spec in H as [H|H]; [|apply mem_In in H; congruence]. destruct I as [<-|[<-|[]]]; cbn in H; intuition discriminate. }
  pose proof (G _ (or_introl eq_refl) Cr) as A. pose proof (G _ (or_intror (or_introl eq_refl)) Ct) as B.
  split; [exact A|]. split; [exact B|]. unfold HFRelayPartial.envelope.
  split; intros (v & md & bnd & X & Y); exists v,md,bnd; (split; [|exact Y]); [rewrite <- X; symmetry; exact B|rewrite <- X; exact B].
Qed.

(** What a delivered response went through. *)
Lemma delivered_from q last e x w z again : proxy_out q last e x = Deliver w z again -> exists r a k,
  client_says RoleProxy e (req_method q) x = CRead r z k /\ unusable (req_method q) r = false /\ relay_resp gateway (req_method q) r = Some a /\
  again = interim (rsp_status r) /\ w = (if again && (snd (req_version q) =? 0) then [] else rser (relayed_as last a)).
Proof.
  unfold proxy_out. destruct (client_says _ _ _ _) as [r y k| | | |]; try discriminate. destruct (unusable _ _) eqn:U; [discriminate|].
  destruct (relay_resp _ _ _) as [a|] eqn:E; [|discriminate]. intros D. exists r,a,k.
  assert (T : rsp_status a = rsp_status r) by (unfold relay_resp in E; cbn [gateway px_clock px_name] in E; destruct (_ && _); [injection E as <-; reflexivity|discriminate]).
  destruct (interim (rsp_status r)) eqn:I; injection D as <- <- <-; (split; [reflexivity|]); (split; [exact U|]); (split; [exact E|]); (split; [reflexivity|]).
  - unfold relayed_as. rewrite T, I, andb_false_r. now destruct (snd (req_version q)).
  - reflexivity.
Qed.
Lemma forwarded_from e x q u z cl : proxy_in e x = Forward q u z cl -> exists a, relay_req gateway q = Some a /\ u = ser a /\ taken q = true.
Proof.
  unfold proxy_in. destruct (server_says _ _ _) as [b y k|[s|]| |]; try discriminate. destruct (expects_continue b); [discriminate|].
  destruct (eligible b) eqn:E; [|discriminate]. destruct (relay_req _ b) as [a|] eqn:F; [|discriminate]. intros [= <- <- <- <-].
  exists a. split; [exact F|]. split; [reflexivity|now apply taken_first].
Qed.

(** ** For everything that was forwarded
    What the program does for a request that it forwards, and for a
    response that it passes on. [RefRelayConform.relay_run] has both for
    every one in the whole execution, and not only for the one at hand. *)
Definition request_duties q a := taken q = true /\ target_known q /\ OriginAdmission false true (https_target q) false (taken q) /\ request_sections q a.
Definition response_duties a r out := response_sections r out /\ part_kept r out /\ trailers_relayed a r out /\ repeats_passed r out.
Theorem request_done q a : relay_req gateway q = Some a -> taken q = true -> request_duties q a.
Proof. intros R T. destruct (admission q) as [A K]. split; [exact T|]. split; [exact (K T)|]. split; [exact A|now apply request_cleaned]. Qed.
Theorem response_done q a m r b last : relay_req gateway q = Some a -> relay_resp gateway m r = Some b -> unusable m r = false -> response_duties a r (relayed_as last b).
Proof.
  intros Q R U. split; [exact (response_cleaned _ _ _ last R)|]. split; [exact (part_described _ _ _ last R U)|]. split; [exact (trailers_dropped _ _ _ _ _ last Q R)|exact (repeats_kept _ _ _ last R)].
Qed.
