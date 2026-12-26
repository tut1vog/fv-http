(** RFC 9110 §§9–13. Compose application, proxy and cache rules. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response Conditional Range Cache
  Origin Server Proxy Sender SenderRules HFField HFContext HFStatus HFMethod HFClient HFUri HFProxy HFTargetUri
  HFPartial HFMedia HFAuth HFAccess HFRequestFields HFAccept HFNegotiate HFNegotiated
  HFConditional HFProcessing HFResponsePolicy HFCacheValidate HFCacheRangeInvalidation
  HFCachePolicyStore HFCachePolicyUse.
From FvHttp Require Import HFMethodsAudit HFResponseFields HFTrailer.
From FvHttp Require HFRequestPolicy HFRequestPolicyFields HFResponsePolicyStatus
  HFDirectTunnel HFTranslateTunnel HFSwitch HFTarget.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.
Module RP := HFRequestPolicy.
Module D := HFDirectTunnel.
Module L := HFTranslateTunnel.
Module T := HFSwitch.

(** An explicit conservative implementation choice where the two
    readings of automatic retry disagree. *)
Definition retry_proxy reg again q :=
  c_idempotent (classify reg (req_method q)) && negb again.
Theorem retry_intersection reg k again q :
  retry_proxy reg again q = true <->
  RP.automatic RP.ByMethod Should reg RProxy k again q /\
  RP.automatic RP.ByRequest Should reg RProxy k again q.
Proof.
  unfold retry_proxy. rewrite andb_true_iff,negb_true_iff.
  split.
  - intros [M R]. unfold RP.automatic,proxy_by_request. auto 8.
  - intros [[A [_ B]] _]. auto.
Qed.
Theorem retry_refused reg k q :
  k_idempotent k = true -> c_idempotent (classify reg (req_method q)) = false ->
  RP.automatic RP.ByRequest Should reg RProxy k false q /\ retry_proxy reg false q = false.
Proof.
  intros K M. split; [apply (proj1 (RP.distinct_readings Should reg k q K M))|].
  unfold retry_proxy. now rewrite M.
Qed.

(** Extension registration includes the actual reuse predicate.
    Unknown definitions confer no storage right. *)
Record cache_spec := CacheSpec {
  properties : props;
  reuse_if : option (bytes -> stored -> Prop)
}.
Definition declared_props (entry : bytes -> option cache_spec) m :=
  match entry m with
  | None => None
  | Some e =>
      let p := properties e in
      Some (mkProps (c_safe p) (c_idempotent p)
        (match reuse_if e with None => false | Some _ => c_cacheable p end))
  end.
Definition described entry st :=
  let m := s_req_method st in
  if is_standard_method m then get_or_head m = true \/ m = s_POST_h
  else exists e rule, entry m = Some e /\ c_cacheable (properties e) = true /\
                      reuse_if e = Some rule.
Theorem storage_definition impl entry r st policy ignore reason cap q resp ended fs part :
  methods impl = declared_props entry ->
  store impl standard r st policy ignore reason cap q resp ended (Some (fs,part)) ->
  described entry st.
Proof.
  intros E H. destruct (saved_method _ _ _ _ _ _ _ _ _ _ _ _ H) as [M _].
  rewrite E in M. unfold described,classify in *. destruct (is_standard_method _) eqn:B.
  - cbn [standard_props c_cacheable] in M. now rewrite orb_true_iff,bytes_eqb_eq in M.
  - unfold declared_props in M. destruct (entry _) as [e|]; [|discriminate].
    destruct (reuse_if e) as [p|] eqn:R; [|discriminate]. exists e,p. auto.
Qed.
Definition defined_reuse (entry : bytes -> option cache_spec) m st :=
  exists e rule, entry (s_req_method st) = Some e /\ reuse_if e = Some rule /\
    c_cacheable (properties e) = true /\ rule m st.
Theorem extension_reuse entry r u m q valid obs s out :
  is_standard_method (s_req_method (value s)) = false ->
  (forall n st, is_standard_method (s_req_method st) = false ->
    (permits_method r n st <-> defined_reuse entry n st)) ->
  permission_to_use standard r u m q valid obs s out ->
  defined_reuse entry m (value s).
Proof.
  intros E R H. apply R; [assumption|].
  exact (proj1 (proj1 (reuse_checks _ _ _ _ _ _ _ _ H))).
Qed.

(** The application supplies its route and requested operation through
    a view with no body. Rejection and incidental effects remain free. *)
Definition ignores_body {St Op : Type} (A : app St) (operation : request -> Op) :=
  forall q, In (req_method q) [s_GET;s_HEAD_c;s_DELETE_h] ->
    a_target A q = a_target A (replace_content q []) /\
    operation q = operation (replace_content q []).
Theorem same_operation {St Op : Type} (A : app St) (operation : request -> Op) cx q b :
  ignores_body A operation -> In (req_method q) [s_GET;s_HEAD_c;s_DELETE_h] ->
  target_of cx (replace_content q b) = target_of cx q /\
  a_target A (replace_content q b) = a_target A q /\
  operation (replace_content q b) = operation q /\
  forall s, a_cur A s (a_target A (replace_content q b)) = a_cur A s (a_target A q).
Proof.
  intros I M. destruct (I q M) as [R O]. destruct (I (replace_content q b) M) as [R' O'].
  change (a_target A (replace_content q b) = a_target A (replace_content q [])) in R'.
  change (operation (replace_content q b) = operation (replace_content q [])) in O'.
  split; [reflexivity|]. rewrite R',R,O',O. auto.
Qed.
Definition replies_like_get {St} (A : app St) g r (why : bytes -> Prop) :=
  HeadOf A Should g r /\
  forall n, n = s_content_length \/ n = s_transfer_encoding ->
    values n r = values n g \/ (a_late A n = true /\ values n r = []) \/ why n.
Theorem head_fields {St} (A : app St) g r n :
  replies_like_get A g r (fun _ => False) ->
  values n r = values n g \/ (a_late A n = true /\ values n r = []).
Proof.
  intros [(_&_&_&_&F) C]. destruct (list_eq_dec Byte.byte_eq_dec n s_content_length);
    [specialize (C n); tauto|].
  destruct (list_eq_dec Byte.byte_eq_dec n s_transfer_encoding);
    [specialize (C n); tauto|apply F; auto].
Qed.

(** An HTTP/1.1 101 follows the separate Upgrade path. A CONNECT
    tunnel is entered only at the end of a successful header section. *)
Definition at_boundary st :=
  if (200 <=? st) && (st <? 300) then L.Active else L.Refused.
Theorem connect_boundary p eof st minor fs data :
  (at_boundary st = L.Active <-> 200 <= st < 300) /\
  (at_boundary st = L.Active ->
    RBody p eof s_CONNECT st minor fs data [] [] data CTunnel /\
    L.pending L.Text L.Active [data] data) /\
  (at_boundary st = L.Refused -> st <> 101 ->
    ~ RBody p eof s_CONNECT st minor fs data [] [] data CTunnel).
Proof.
  unfold at_boundary. destruct ((200 <=? st) && (st <? 300)) eqn:B.
  - rewrite andb_true_iff,Nat.leb_le,Nat.ltb_lt in B.
    split; [tauto|]. split; [|discriminate]. intros _. split; [now apply D.ignore_lengths|].
    replace (L.pending L.Text L.Active [data] data) with
      (L.pending L.Text L.Active [data] (concat [data])) by (cbn; now rewrite app_nil_r).
    constructor.
  - split.
    + split; [discriminate|]. intros [A Z]. apply Nat.leb_le in A. apply Nat.ltb_lt in Z.
      rewrite A,Z in B. discriminate.
    + split; [discriminate|]. intros _ N H.
      assert (F : tunnel s_CONNECT st = false).
      { unfold tunnel. rewrite (proj2 (bytes_eqb_eq _ _) eq_refl),(proj2 (Nat.eqb_neq _ _) N).
        cbn [andb]. now rewrite B. }
      inversion H; subst; try congruence. destruct forced; discriminate.
Qed.
Theorem active_both ch1 ch2 traffic1 traffic2 a b st :
  200 <= st < 300 -> L.carries ch1 traffic1 a -> L.carries ch2 traffic2 b ->
  L.pending ch1 (at_boundary st) [a] a /\ L.pending ch2 (at_boundary st) [b] b.
Proof.
  intros [A B] _ _. unfold at_boundary.
  rewrite (proj2 (Nat.leb_le _ _) A),(proj2 (Nat.ltb_lt _ _) B).
  pose proof (L.Deliver ch1 [a]) as X. pose proof (L.Deliver ch2 [b]) as Y.
  cbn [concat] in X,Y. rewrite app_nil_r in X,Y. auto.
Qed.

Definition check_connect (reject : nat) a :=
  if target_ok strict s_CONNECT a then None else Some reject.
Theorem invalid_destination a :
  (~ D.destination a \/ target_port a = 0 \/ port_ok a = false) ->
  check_connect 400 a = Some 400 /\
  forall code, 400 <= code < 600 -> check_connect code a = Some code.
Proof.
  intros H. unfold check_connect. destruct (target_ok _ _ _) eqn:E; [|auto].
  apply D.target_check in E. destruct H as [N|[Z|F]].
  - contradiction.
  - exfalso. exact (D.no_default _ Z E).
  - destruct E as (_&_&P). congruence.
Qed.
Theorem connect_empty lv c q :
  ClientReq lv c q -> req_method q = s_CONNECT -> req_body q = [].
Proof.
  intros [H _] M. unfold ClientReq.client_ok in H. rewrite !andb_true_iff in H.
  assert (K : H1Ser.ser_ok q = true) by tauto.
  unfold H1Ser.ser_ok in K. rewrite M,(proj2 (bytes_eqb_eq _ _) eq_refl) in K.
  apply andb_true_iff in K as [_ V]. destruct (req_body q); [reflexivity|discriminate].
Qed.
Theorem channel_payload ch traffic b :
  L.carries ch traffic b ->
  L.pending ch L.Held [b] [] /\ L.pending ch L.Refused [b] [] /\
  L.pending ch L.Active [b] b /\
  match ch,traffic with
  | L.Text,L.Octets pieces => b = concat pieces
  | L.Two i,L.Payloads j xs => i = j /\ b = HFH2Tunnel.text xs
  | L.Three i,L.QuicFrames j xs => i = j
  | _,_ => False
  end.
Proof.
  intros C. split; [constructor|]. split; [constructor|]. split.
  - pose proof (L.Deliver ch [b]) as E. cbn [concat] in E. now rewrite app_nil_r in E.
  - destruct C; auto.
Qed.

(** Closed transports have no live queue. Historical byte counters
    remain available for the prefix and failure theorems. *)
Definition queues t :=
  if T.t_shut t then ([],[]) else (T.rest_up t,T.rest_down t).
Definition detected t :=
  T.t_dend t <> HFServerRead.EOpen \/ T.t_uend t <> HFServerRead.EOpen.
Definition finish_tunnel t :=
  T.mkTun (T.t_din t) (if T.t_ufail t then T.t_uout t else T.t_din t)
          (T.t_uin t) (if T.t_dfail t then T.t_dout t else T.t_uin t)
          (T.t_dend t) (T.t_uend t) (T.t_ufail t) (T.t_dfail t) true true.
Theorem close_run t :
  T.TRun T.tfresh t -> detected t -> T.t_shut t = false ->
  T.TRun t (finish_tunnel t).
Proof.
  intros R N F. destruct (T.tunnel_blind _ R) as [U D0].
  pose proof (T.rest_up_eq _ U) as A. pose proof (T.rest_down_eq _ D0) as B.
  destruct t as [di uo ui do_ de ue uf df cl sh]. cbn in F. subst sh.
  unfold T.rest_up,T.rest_down in A,B. cbn in A,B,N |- *.
  assert (C : T.TRun (T.mkTun di uo ui do_ de ue uf df cl false)
                     (T.mkTun di uo ui do_ de ue uf df true false)).
  { destruct cl; [constructor|]. eapply T.TR_step; [constructor|apply T.T_detect; auto]. }
  assert (P : T.TRun (T.mkTun di uo ui do_ de ue uf df cl false)
                     (T.mkTun di (if uf then uo else di) ui do_ de ue uf df true false)).
  { destruct uf; [assumption|].
    pose proof (T.T_up (T.mkTun di uo ui do_ de ue false df true false)
      (skipn (length uo) di) eq_refl eq_refl ltac:(cbn; rewrite <- A; apply T.begins_self)) as X.
    cbn in X. rewrite <- A in X. eapply T.TR_step; eauto. }
  assert (Q : T.TRun (T.mkTun di uo ui do_ de ue uf df cl false)
                     (T.mkTun di (if uf then uo else di) ui (if df then do_ else ui)
                        de ue uf df true false)).
  { destruct df; [assumption|].
    pose proof (T.T_down (T.mkTun di (if uf then uo else di) ui do_ de ue uf false true false)
      (skipn (length do_) ui) eq_refl eq_refl ltac:(cbn; rewrite <- B; apply T.begins_self)) as X.
    cbn in X. rewrite <- B in X. eapply T.TR_step; eauto. }
  eapply T.TR_step; [exact Q|]. apply T.T_close; [reflexivity|reflexivity| |].
  - intros _. destruct uf; [right; reflexivity|left; apply skipn_all].
  - intros _. destruct df; [right; reflexivity|left; apply skipn_all].
Qed.
Theorem close_complete t u :
  T.TRun T.tfresh t -> detected t -> T.t_shut t = false ->
  T.TRun (finish_tunnel t) u ->
  T.TRun t u /\ T.t_shut u = true /\ queues u = ([],[]) /\
  (T.t_ufail t = false -> T.t_uout u = T.t_din t) /\
  (T.t_dfail t = false -> T.t_dout u = T.t_uin t).
Proof.
  intros R N F H. split; [eapply T.trun_trans; [apply close_run; eauto|exact H]|].
  destruct (T.tunnel_closed _ _ H eq_refl) as (Z&A&B&_).
  unfold queues. rewrite Z,A,B. cbn [finish_tunnel T.t_uout T.t_dout].
  repeat split; intros E; now rewrite E.
Qed.

Definition options_described (describes : bytes -> bytes -> Prop) q :=
  forall v, field_values s_content_type (req_fields q) = [v] -> describes v (req_body q).
Theorem options_payload lv c q describes :
  ClientReq lv c q -> req_method q = s_OPTIONS_c -> req_body q <> [] ->
  options_described describes q ->
  exists v, field_values s_content_type (req_fields q) = [v] /\
      matches media_type v /\ describes v (req_body q).
Proof.
  intros (_&_&_&O&_) M N D0. destruct (O M N) as (v&V&H).
  exists v. split; [exact V|]. split; [now apply matchb_spec|auto].
Qed.
Inductive trace_chain lv (origin : request -> Prop) : request -> list request -> request -> Prop :=
| trace_origin q : origin q -> trace_chain lv origin q [] q
| at_limit q : mf_value (req_fields q) = Some 0 -> trace_chain lv origin q [] q
| forwarded q px next prior last :
    FwdReq lv px q next -> trace_chain lv origin next prior last ->
    trace_chain lv origin q (q::prior) last.
Theorem first_zero lv origin q prior last :
  req_method q = s_TRACE_c -> trace_chain lv origin q prior last ->
  req_method last = s_TRACE_c /\
  Forall (fun h => mf_value (req_fields h) <> Some 0) prior.
Proof.
  intros M R. induction R as [q O|q Z|q px next prior last F R IH]; try (split; auto).
  all: specialize (IH (eq_trans (fq_method _ _ _ _ F) M)); destruct IH as [X Y]; auto.
  constructor; [intros Z; exact (trace_limit _ _ _ _ M Z F)|exact Y].
Qed.
Theorem reflect_at_last {St} (A : app St) s s' origin q prior last r :
  req_method q = s_TRACE_c -> trace_chain Should origin q prior last ->
  Effect A Should s last s' r -> is_2xx (status r) = true ->
  Forall (fun h => mf_value (req_fields h) <> Some 0) prior /\
  status r = 200 /\ rbody r = a_reflect A (drop_sensitive (r_sensitive (a_rules A)) last).
Proof.
  intros M C H Z. destruct (first_zero _ _ _ _ _ M C) as [K N].
  destruct (HFTarget.trace_reflects A _ _ _ _ K H Z) as [V [_ W]]. auto.
Qed.

Theorem trace_destination lv origin q prior last :
  trace_chain lv origin q prior last ->
  origin last \/ mf_value (req_fields last) = Some 0.
Proof. intros C. induction C; auto. Qed.

(** External contact and representation semantics are inputs. *)
Definition contact {Person : Type} mailbox (controller : Person)
    (reaches : bytes -> Person -> Prop) sender q :=
  FromOk mailbox Should sender q /\
  forall w, field_values s_from (req_fields q) = [w] ->
    fr_mail sender = Some w /\ reaches w controller.
Theorem from_contact {Person : Type} mailbox (controller : Person) reaches sender q :
  contact mailbox controller reaches sender q ->
  field_values s_from (req_fields q) <> [] ->
  exists w, field_values s_from (req_fields q) = [w] /\
    mailbox w /\ fr_mail sender = Some w /\ reaches w controller.
Proof.
  intros ([[A|(w&A&B)] _]&R) N; [contradiction|].
  exists w. auto.
Qed.
Definition receive_trailers d q hd tr hd' kept :=
  if wants_trailers (req_fields q)
  then hd' = hd /\ kept = tr else TrailerUse d hd tr hd' kept.
Theorem trailers_kept d ts q hd tr hd' kept :
  TeField ts (field_values H1Ser.s_te_n (req_fields q)) ->
  (exists t, In t ts /\ says_trailers t = true) ->
  receive_trailers d q hd tr hd' kept ->
  TrailerUse d hd tr hd' kept /\ kept = tr.
Proof.
  intros F W. unfold receive_trailers. rewrite (proj2 (te_wants ts q F) W).
  intros [-> ->]. split; [apply use_keep|reflexivity].
Qed.

(** Distinguish a forwarded field from a new hop field of the same
    name. A Connection nomination never authorizes editing the old value. *)
Definition unmodified px src dst n :=
  if mem n (conn_options src)
  then field_values n dst = [] \/ (Own px dst n /\ px_own px n = true)
  else field_values n dst = field_values n src.
Theorem response_fields lv px m r r' n :
  FwdResp lv px m r r' -> In n [s_allow;s_www_auth;s_auth_info] ->
  unmodified px (rsp_fields r) (rsp_fields r') n.
Proof.
  intros F I. unfold unmodified. destruct (mem n _) eqn:M.
  - apply mem_In in M. destruct (fr_hop _ _ _ _ _ F) as [X [Y _]].
    assert (N : ~ In n remade_resp).
    { destruct I as [<-|[<-|[<-|[]]]]; unfold remade_resp; cbn [In]; intuition discriminate. }
    destruct (Y n M N) as [A|A]; [auto|right; split; [exact A|eapply own_enabled; eauto]].
  - apply (fr_untouched _ _ _ _ _ F); [exact I|].
    intros K. apply mem_In in K. congruence.
Qed.
Theorem authorization_field lv px q q' :
  FwdReq lv px q q' ->
  unmodified px (req_fields q) (req_fields q') s_authorization.
Proof.
  intros F. unfold unmodified. destruct (mem _ _) eqn:M.
  - apply mem_In in M. eapply named_is_own; [exact F|exact M|].
    unfold remade_req. cbn [In]. intuition discriminate.
  - apply (fq_auth _ _ _ _ F). intros K. apply mem_In in K. congruence.
Qed.

Definition actual_location (resource : uref -> bytes) target w id :=
  resource (created_at target (parse_ref w)) = id.
Theorem primary_created names primary resource target describes r :
  RP.post_creation Should names primary (actual_location resource target) describes r ->
  names <> [] ->
  exists w u, values s_location r = [w] /\ location_meant (status r) target w = Some u /\
              In (resource u) names /\ resource u = primary.
Proof.
  intros P N. destruct (P eq_refl N) as (I&S&(w&W&K)&_).
  unfold actual_location in K. exists w,(created_at target (parse_ref w)).
  rewrite S,K. auto.
Qed.
Definition redirect_choice (resource : uref -> bytes) target r preferred :=
  300 <= status r < 400 /\ exists w, values s_location r = [w] /\
    resource (redirect_to target (parse_ref w)) = preferred.
Theorem preferred_location resource target r preferred :
  redirect_choice resource target r preferred ->
  exists w u, values s_location r = [w] /\
    location_meant (status r) target w = Some u /\ resource u = preferred.
Proof.
  intros ([A B]&w&W&K). exists w,(redirect_to target (parse_ref w)).
  unfold location_meant. rewrite (proj2 (Nat.eqb_neq (status r) 201) ltac:(lia)),
    (proj2 (Nat.leb_le _ _) A),(proj2 (Nat.ltb_lt _ _) B). auto.
Qed.

Inductive retry_meaning := ExpectedRecovery (time : nat) | EarliestRedirect (time : nat).
Definition meaning st rcv v :=
  if st =? 503 then Some (ExpectedRecovery (due rcv v))
  else if (300 <=? st) && (st <? 400) then Some (EarliestRedirect (due rcv v))
  else None.
Theorem retry_time y rcv now r w v :
  values s_retry_after r = [w] -> read_retry y w = Some v ->
  (status r = 503 -> meaning (status r) rcv v = Some (ExpectedRecovery (due rcv v))) /\
  (300 <= status r < 400 ->
    meaning (status r) rcv v = Some (EarliestRedirect (due rcv v))) /\
  (Waited y rcv now r <-> due rcv v <= now).
Proof.
  intros W V. split; [intros ->; reflexivity|]. split.
  - intros [A B]. unfold meaning. rewrite (proj2 (Nat.eqb_neq (status r) 503) ltac:(lia)),
      (proj2 (Nat.leb_le _ _) A),(proj2 (Nat.ltb_lt _ _) B). reflexivity.
  - split.
    + intros (w'&v'&K&H&T0). assert (w' = w) by congruence. subst w'. congruence.
    + intros D0. exists w,v. auto.
Qed.

Definition insufficient g q r (hidden : Prop) :=
  Challenged Should at_origin g q r /\
  (gd_judge g q = Inadequate -> status r = 404 -> hidden).
Theorem visible_forbidden g q r hidden :
  insufficient g q r hidden -> gd_judge g q = Inadequate -> ~ hidden -> status r = 403.
Proof.
  intros [C K] I N. destruct (cd_refuses _ _ _ _ _ C eq_refl I) as [F|M]; [exact F|].
  exfalso. exact (N (K I M)).
Qed.

(** A local challenge or authentication result is addressed to one
    adjacent client. Even a repeated value is issued on a new hop. *)
Record hop := Hop { issuer : nat; adjacent : nat; auth_values : list bytes }.
Definition applicable h peer := adjacent h = peer /\ auth_values h <> [].
Definition challenge_for lv g q r h :=
  Challenged lv at_proxy g q r /\
  let vs := values s_proxy_auth r in
  (vs <> [] -> exists c, In c (read_challenges vs) /\ gd_fits g q c) /\
  auth_values h = vs.
Theorem challenge_scope lv g q r sender peer client :
  challenge_for lv g q r (Hop sender peer (values s_proxy_auth r)) ->
  let vs := values s_proxy_auth r in
  let h := Hop sender peer vs in
  (status r = 407 \/ vs <> []) ->
  (applicable h client <-> client = peer) /\
  exists c, In c (read_challenges vs) /\ gd_fits g q c.
Proof.
  intros [C [R _]] vs h H.
  assert (K : exists c, In c (read_challenges vs) /\ gd_fits g q c).
  { destruct H as [M|N]; [exact (challenge_applies _ _ _ _ _ C M)|exact (R N)]. }
  split; [|exact K]. destruct K as (c&I&_).
  assert (N : vs <> []) by (intros F; rewrite F in I; contradiction).
  change ((peer = client /\ vs <> []) <-> client = peer). intuition congruence.
Qed.

Definition proxy_result (domain : nat -> nat) px old next :=
  issuer next = adjacent old /\
  (auth_values next = [] \/ auth_values next = px_gen px s_proxy_auth_info \/
   (domain (issuer old) = domain (issuer next) /\ auth_values next = auth_values old)).
Theorem next_client domain px old next peer :
  proxy_result domain px old next -> applicable next peer ->
  adjacent next = peer /\
  (domain (issuer old) <> domain (issuer next) -> auth_values next = px_gen px s_proxy_auth_info).
Proof. unfold proxy_result,applicable. intuition. Qed.
Theorem result_forward domain px lv m r r' sender peer client :
  FwdResp lv px m r r' ->
  domain sender = domain peer ->
  proxy_result domain px (Hop sender peer (field_values s_proxy_auth_info (rsp_fields r)))
    (Hop peer client (field_values s_proxy_auth_info (rsp_fields r'))).
Proof.
  intros F D0. split; [reflexivity|].
  destruct (fr_proxy_auth _ _ _ _ _ F s_proxy_auth_info (or_intror (or_introl eq_refl)))
    as [A|[A|[A _]]]; cbn; auto.
Qed.

(** A proactive implementation may combine the decoded preferences
    with implicit information for any status, including error bodies. *)
Definition proactive {Info : Type} R (rank : nat -> Info -> HFNegotiate.wishes -> HFNegotiate.variant -> nat)
    st info ds fs av :=
  choose R false (rank st info) ds (wishes_of fs) av.
Theorem all_statuses {Info : Type} R (rank : nat -> Info -> HFNegotiate.wishes -> HFNegotiate.variant -> nat)
    st info ds fs av :
  RangesOk R -> av <> [] ->
  exists v, proactive R rank st info ds fs av = HFNegotiate.Chosen v /\
    Negotiates R Should ds (wishes_of fs) av (HFNegotiate.Chosen v) /\
    forall u, In u av -> (forall d, In d ds -> fitb R (wishes_of fs) d (vr_about u) = true) ->
      plain_due R (wishes_of fs) av = false ->
      rank st info (wishes_of fs) u <= rank st info (wishes_of fs) v.
Proof.
  intros K A. destruct (choose_sends R (rank st info) ds (wishes_of fs) av A) as [v H].
  exists v. split; [exact H|]. split; [rewrite <- H; now apply choose_ok|].
  intros u I F P. exact (proj1 (choose_best R _ _ _ _ _ _ _ H I F P)).
Qed.
Theorem choose_plain R rank ds p av :
  PlainDue (weigh R p) p av ->
  exists v, choose R false rank ds p av = HFNegotiate.Chosen v /\
    HFValidator.ab_codings (vr_about v) = [] /\ vr_body v = HFValidator.ab_data (vr_about v).
Proof.
  intros [N [(x&l&W) A]].
  assert (D0 : plain_due R p av = true).
  { unfold plain_due. rewrite W. apply andb_true_iff. split.
    - destruct av as [|u av]; [contradiction|].
      rewrite (plain_coding R p _ (vr_about u)). apply fitb_weigh. apply A. now left.
    - apply forallb_forall. intros u I. apply negb_true_iff.
      unfold fitb. rewrite (proj2 (A u I)). reflexivity. }
  destruct (choose_sends R rank ds p av N) as [v V]. exists v. split; [exact V|].
  pose proof (sift_spec R p ds (pool R p av)) as S0. unfold choose in V.
  destruct (sift _ _ _ _) as [[|h t] k]; [discriminate|].
  injection V as <-. pose proof (proj1 S0 _ (top_in (rank p) t h)) as I.
  unfold pool in I. rewrite D0 in I. apply in_map_iff in I as (u&<-&_). auto.
Qed.

(** The selected version and the reference year are taken from one
    origin's clock, even when another endpoint performs the comparison. *)
Record origin_clock (V : Type) := Clock {
  current : bytes -> civil;
  modified : bytes -> V -> option civil
}.
Arguments current {V}.
Arguments modified {V}.
Definition synchronized {V} (cl : origin_clock V) version x :=
  civil_ok (current cl (x_uri x)) = true /\
  x_year x = c_year (current cl (x_uri x)) /\
  r_lm (x_rep x) = option_map to_seconds (modified cl (x_uri x) version).
Definition origin_date {V} (cl : origin_clock V) version x q name d lm :=
  (exists v, field_values name (req_fields q) = [v] /\
    http_date (c_year (current cl (x_uri x))) v = Some d) /\
  exists stamp, modified cl (x_uri x) version = Some stamp /\ to_seconds stamp = lm.
Theorem clock_fields {V} (cl : origin_clock V) version x q name d lm :
  synchronized cl version x ->
  (DateIs x name q d /\ r_lm (x_rep x) = Some lm <->
    origin_date cl version x q name d lm).
Proof.
  intros [_ [Y M]]. unfold DateIs,origin_date. rewrite Y,M.
  destruct (modified _ _ _) as [stamp|]; cbn [option_map].
  - split; [intros [A [= K]]; split; [exact A|exists stamp; auto]|].
    intros [A [s [[= <-] E]]]. now rewrite E.
  - split; [intros [_ H]; discriminate|intros [_ [s [H _]]]; discriminate].
Qed.
Theorem since_clock {V} (cl : origin_clock V) version x q d lm :
  synchronized cl version x ->
  (IMS_applies x q d lm <-> get_or_head (req_method q) = true /\
    origin_date cl version x q s_if_modified_since d lm).
Proof. intros H. unfold IMS_applies. now rewrite (clock_fields cl version _ _ _ _ _ H). Qed.
Theorem until_clock {V} (cl : origin_clock V) version x q d lm :
  synchronized cl version x ->
  (IUS_applies x q d lm <-> origin_date cl version x q s_if_unmodified_since d lm).
Proof. apply clock_fields. Qed.

(** RFC 9110 local evaluation. The liberal RFC 9111 alternative is
    characterized separately instead of silently treating it as strict. *)
Theorem hit_schedule lv x q o stages :
  x_role x = RCacheHit -> Admit x q -> schedule lv x q o stages ->
  (exists next, o = OForward next /\ stages = [Checked (x_pre x);Relay]) \/
  exists v, stages = [Checked (x_pre x);Evaluated v;finish o] /\ follows v o /\
    (v = v1 x q \/ lv = Lax /\ passed12 x q = true /\ v = v5 x q).
Proof.
  intros R A [_ H]. apply admitb_spec in A.
  destruct o; try (left; eexists; split; [reflexivity|exact H]).
  all: right; rewrite A in H; destruct H as (v&P&F&K);
    exists v; split; [exact K|split; [exact F|]];
    apply prec_iff in P; unfold skip3 in P; intuition congruence.
Qed.
Theorem hit_exec x q bnd b :
  x_role x = RCacheHit -> Admit x q -> wf x q -> x_base x b ->
  one_ctype b -> HFProcessing.Chosen x q bnd b ->
  schedule Should x q (exec x q bnd b)
    [Checked (x_pre x);Evaluated (v1 x q);finish (exec x q bnd b)].
Proof.
  intros R A W B C K.
  destruct (scheduled _ _ _ _ (exec_recommended x q bnd b W (fun _ => B) C K)) as [s S].
  assert (N : forall next, exec x q bnd b <> OForward next).
  { intros next. unfold exec. rewrite (proj1 A),(proj2 (admitb_spec _ _) A).
    destruct (hf_eval x q); try discriminate.
    unfold exec_range. repeat match goal with
      | |- context[match ?y with _ => _ end] => destruct y eqn:?
      end; discriminate. }
  now rewrite <- (local_order _ _ _ _ A N S).
Qed.
Lemma reached_three x q : passed12 x q = true -> v1 x q = v3 x q.
Proof.
  unfold passed12,v1,v2. destruct (is_origin x); [|reflexivity].
  cbn [andb]. destruct (presentb _ _).
  - destruct (match_any _ _ _); [reflexivity|discriminate].
  - destruct (date_field (x_year x) s_if_unmodified_since (req_fields q)), (r_lm (x_rep x)); try reflexivity.
    destruct (_ <? _); [discriminate|reflexivity].
Qed.
Theorem third_step x q :
  passed12 x q = true -> present s_if_none_match q ->
  (INM_false x q ->
    hf_eval x q = if get_or_head (req_method q) then PNotModified else PFailed) /\
  (~ INM_false x q -> v1 x q = v5 x q).
Proof.
  intros P N. pose proof (reached_three _ _ P) as A.
  pose proof (hf_eval_verdict x q) as H. rewrite A in H |- *.
  unfold v3 in H |- *. rewrite (proj2 (presentb_spec _ _) N) in H |- *.
  destruct (match_any _ _ _) eqn:E.
  - split; [|intros F; exfalso; apply F; now apply inm_spec].
    intros _. destruct (get_or_head _), (hf_eval _ _); try contradiction; reflexivity.
  - split; [intros F; apply inm_spec in F; congruence|auto].
Qed.
Theorem third_reply x q bnd b :
  Admit x q -> passed12 x q = true -> present s_if_none_match q -> INM_false x q ->
  exec x q bnd b =
    if get_or_head (req_method q)
    then ONotModified (mkResp 304 (gen_304 (rfields b)) [])
    else OFailed (mkResp 412 [] (err_body q)).
Proof.
  intros A P N F. unfold exec. rewrite (proj1 A),(proj2 (admitb_spec _ _) A),
    (proj1 (third_step _ _ P N) F). destruct (get_or_head _); reflexivity.
Qed.

Theorem fourth_step x q d lm :
  passed12 x q = true -> ~ present s_if_none_match q -> IMS_applies x q d lm ->
  (d < lm -> v1 x q = v5 x q) /\
  (lm <= d -> hf_eval x q = PNotModified).
Proof.
  intros P N (G&D0&M). pose proof (reached_three _ _ P) as V.
  unfold v3,v4 in V. apply date_field_spec in D0.
  rewrite (proj2 (presentb_false _ _) N),D0,M,G in V.
  destruct (lm <=? d) eqn:B.
  - apply Nat.leb_le in B. split; [lia|]. intros _.
    pose proof (hf_eval_verdict x q) as H. rewrite V in H.
    destruct (hf_eval _ _); [contradiction|reflexivity|contradiction].
  - apply Nat.leb_gt in B. split; [auto|lia].
Qed.
Theorem fourth_reply x q d lm bnd b :
  Admit x q -> passed12 x q = true -> ~ present s_if_none_match q ->
  IMS_applies x q d lm -> lm <= d ->
  let r := mkResp 304 (gen_304 (rfields b)) [] in
  exec x q bnd b = ONotModified r /\ Gen304 Should x q b r /\
  forall f, In f (rfields r) -> In (lower (fst f)) keep304 /\ In f (rfields b).
Proof.
  intros A P N I B r. split.
  - unfold exec. now rewrite (proj1 A),(proj2 (admitb_spec _ _) A),
      (proj2 (fourth_step _ _ _ _ P N I) B).
  - split; [apply gen_304_ok|]. intros f F. apply filter_In in F as [U K].
    apply existsb_exists in K as [n [J E]]. apply bytes_eqb_eq in E. now rewrite E.
Qed.

(** Step five. Applicability includes a satisfiable byte range and a
    usable multipart boundary. Unsatisfiable ranges keep their 416 path. *)
Theorem fifth_switch x q bnd b :
  Admit x q -> v1 x q = v5 x q -> req_method q = s_GET ->
  present s_range q -> present s_if_range q ->
  (IR_true x q -> exec x q bnd b = exec_range x q bnd true b) /\
  (~ IR_true x q -> exec x q bnd b = OPerform b).
Proof.
  intros A V M R I. unfold exec. rewrite (proj1 A),(proj2 (admitb_spec _ _) A).
  pose proof (hf_eval_verdict x q) as H. rewrite V in H.
  unfold v5 in H. destruct (step5_spec x q) as (flag&K&F). rewrite K in H.
  destruct (hf_eval _ _) as [h| |]; try contradiction.
  cbn [agrees] in H. subst h. split.
  - intros T0. rewrite (proj2 F ltac:(unfold RangeOpen; auto)). reflexivity.
  - intros T0. destruct flag; [exfalso; apply T0; exact (proj2 (proj2 (proj1 F eq_refl)) I)|].
    reflexivity.
Qed.
Definition applicable_range x q bnd b :=
  status b = 200 /\ x_range x = true /\ x_data x <> [] /\
  exists v l rs, field_values s_range (req_fields q) = [v] /\ read1 x v = RdBytes l /\
    x_bytes x = true /\
    range_decision true true (req_method q) [v] (length (x_data x)) = RPartial rs /\
    ((length rs =? 1) || boundary_ok bnd (ctype_of b) (x_data x) rs) = true.
Theorem fifth_reply x q bnd b :
  Admit x q -> v1 x q = v5 x q -> req_method q = s_GET ->
  present s_range q -> present s_if_range q -> status b = 200 ->
  (IR_true x q -> applicable_range x q bnd b ->
   exists r, exec x q bnd b = OPartial r /\ status r = 206) /\
  (~ IR_true x q -> exec x q bnd b = OPerform b /\ status b = 200).
Proof.
  intros A V M R I B. destruct (fifth_switch x q bnd b A V M R I) as [Y N].
  split; [|auto]. intros T0 (_&X&D0&v&l&rs&F&H&U&K&L0).
  rewrite (Y T0). unfold exec_range. rewrite B,X,F,H,U,K,L0.
  assert (Z : is_nil_list (x_data x) = false).
  { destruct (x_data x); [contradiction|reflexivity]. }
  rewrite Z. eexists. split; [reflexivity|].
  unfold resp206. destruct (resp_206_parts _ _ _ _ _ _). reflexivity.
Qed.

Theorem multiplex_empty c fs es ext hop other gs pieces tr :
  (HFH2Message.request c s_CONNECT fs es ->
    exists fin, es = [HFH2Frames.Head fin fs]) /\
  (HFH3Message.request_message ext hop other s_CONNECT gs pieces tr ->
    pieces = [] /\ tr = None).
Proof.
  split.
  - intros (_&fin&tail&->&E). exists fin.
    change (tail = []) in E. now rewrite E.
  - intros (_&_&H&_). apply H. reflexivity.
Qed.
Theorem boundary_relay remote a d u p t st :
  L.relay remote a d u p t -> 200 <= st < 300 ->
  at_boundary st = L.Active /\
  HFConn.Begins (T.t_uout t) (T.t_din t) /\
  HFConn.Begins (T.t_dout t) (T.t_uin t).
Proof.
  intros H [A B]. split; [|exact (L.transparent _ _ _ _ _ _ H)].
  unfold at_boundary. rewrite (proj2 (Nat.leb_le _ _) A),(proj2 (Nat.ltb_lt _ _) B).
  reflexivity.
Qed.
Theorem range_ignored x q bnd b :
  Admit x q -> v1 x q = v5 x q -> req_method q = s_GET ->
  present s_range q -> present s_if_range q -> status b = 200 ->
  IR_true x q -> (x_range x = false \/ x_data x = [] \/
    exists v, field_values s_range (req_fields q) = [v] /\
      (read1 x v = RdUnknown \/ read1 x v = RdInvalid)) ->
  exec x q bnd b = OPerform b /\ status b = 200.
Proof.
  intros A V M R I B K N. split; [|exact B].
  rewrite (proj1 (fifth_switch x q bnd b A V M R I) K).
  unfold exec_range. rewrite B. destruct N as [-> | [-> | (v&F&U)]].
  - reflexivity.
  - rewrite orb_true_r. reflexivity.
  - rewrite F. destruct U as [-> | ->]; destruct (_ || _); reflexivity.
Qed.

(** All creation responses can use this resource check, independently
    of the POST-specific recommendation to include a Location. *)
Theorem creation_location resource target r w primary :
  status r = 201 -> values s_location r = [w] ->
  actual_location resource target w primary ->
  exists u, location_meant (status r) target w = Some u /\
    u = resolve target (parse_ref w) /\ resource u = primary.
Proof. intros -> _ H. exists (created_at target (parse_ref w)). auto. Qed.

Definition content_free {A} (f : request -> A) q := f (replace_content q []).
Theorem independent_by_construction {St Op} (A : app St) (operation : request -> Op) :
  (forall q, In (req_method q) [s_GET;s_HEAD_c;s_DELETE_h] ->
   a_target A q = content_free (a_target A) q) ->
  ignores_body A (content_free operation).
Proof. intros H q I. split; [exact (H _ I)|reflexivity]. Qed.

Theorem no_definition impl entry c st :
  methods impl = declared_props entry ->
  is_standard_method (s_req_method st) = false ->
  (entry (s_req_method st) = None \/
   exists e, entry (s_req_method st) = Some e /\ reuse_if e = None) ->
  ~ method_rule impl c st.
Proof.
  intros M S0 D0 [H _]. unfold classify in H. rewrite M,S0 in H.
  unfold declared_props in H. destruct D0 as [X|(e&X&Y)];
    rewrite X in H; [discriminate|rewrite Y in H; discriminate].
Qed.
