(** RFC 9110 §§9–13. These results join existing HF judgments at the
    boundary between sender, recipient, cache and extension author. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response Conditional Range Cache
  Origin Server Proxy Sender SenderRules HFField HFContext HFStatus HFMethod HFClient HFUri HFProxy HFTargetUri
  HFPartial HFMedia HFAuth HFAccess HFRequestFields HFAccept HFNegotiate HFNegotiated
  HFConditional HFProcessing HFResponsePolicy HFCacheValidate HFCacheRangeInvalidation
  HFCachePolicyStore HFCachePolicyUse.
From FvHttp Require HFRegistry.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** §§9.1, 11.1. Registration is advice to authors. The two lists are
    snapshots of accepted entries, never filters on received messages. *)
Definition method_listed catalog name :=
  exists e, In e catalog /\ HFRegistry.method_ok e /\ HFRegistry.method_name e = name.
Definition scheme_listed catalog name :=
  exists e, In e catalog /\ HFRegistry.auth_ok e /\
    lower (HFRegistry.scheme e) = lower name.
Definition registrations lv methods schemes new_methods new_schemes :=
  lv = Should ->
  Forall (method_listed methods) new_methods /\
  Forall (scheme_listed schemes) new_schemes.

Theorem method_record ms ss names auth n :
  registrations Should ms ss names auth -> In n names ->
  matches method_r n /\ exists e, In e ms /\ HFRegistry.method_name e = n /\
    HFRegistry.reference (HFRegistry.method_spec e) <> [].
Proof.
  intros H I. destruct (H eq_refl) as [M _]. rewrite Forall_forall in M.
  destruct (M n I) as (e & E & [T _] & <-).
  split; [exact T|]. exists e. split; [exact E|]. split; [reflexivity|apply HFRegistry.present].
Qed.

Theorem scheme_record ms ss names auth n :
  registrations Should ms ss names auth -> In n auth ->
  exists e, In e ss /\ lower (HFRegistry.scheme e) = lower n /\
    HFRegistry.reference (HFRegistry.auth_spec e) <> [].
Proof.
  intros H I. destruct (H eq_refl) as [_ M]. rewrite Forall_forall in M.
  destruct (M n I) as (e & E & _ & K). exists e. split; [exact E|].
  split; [exact K|apply HFRegistry.present].
Qed.

(** §§9.2.3, 9.3. The standard policy has no negotiated override.
    This covers both complete and partial admission. *)
Theorem saved_method impl r st policy ignore reason cap q resp ended fs part :
  store impl standard r st policy ignore reason cap q resp ended (Some (fs,part)) ->
  method_rule impl (config r) st.
Proof.
  intros S. apply admitted in S. destruct S as [H _]. now apply base_only in H.
Qed.

Theorem post_requirements impl r st kept ignore reason :
  admission impl standard r st kept ignore reason -> s_req_method st = s_POST_h ->
  explicit_info (config r) (s_resp st) /\
  exists loc, field_values s_content_location (s_resp st) = [loc] /\
    same_location impl loc (s_uri st).
Proof.
  intros [M _] P. apply base_only in M. exact (proj2 (proj2 M) P).
Qed.

Theorem not_storable impl r st kept ignore reason :
  In (s_req_method st) [s_PUT_h;s_DELETE_h;s_CONNECT_c;s_OPTIONS_c;s_TRACE_c] ->
  ~ admission impl standard r st kept ignore reason.
Proof.
  intros I [M _]. apply base_only in M. destruct M as [C _].
  destruct I as [E|[E|[E|[E|[E|[]]]]]]; rewrite <- E in C; discriminate.
Qed.

Theorem write_invalidates reg m code target others before after :
  In m [s_PUT_h;s_DELETE_h] -> 200 <= code < 300 ->
  HFCacheRangeInvalidation.event reg m code target others before after ->
  forall s, In s after -> identity s = target -> invalid s = true.
Proof.
  intros I C H s. eapply every_variant; [exact H|].
  apply non_error. split; [destruct I as [<-|[<-|[]]]; reflexivity|lia].
Qed.

Theorem reuse_checks r u m q valid obs s out :
  permission_to_use standard r u m q valid obs s out ->
  compatible r m (value s) /\
  (In (mkDir d_no_cache None) (cc (s_resp (value s))) -> valid s out).
Proof.
  intros H. split; [|eapply repeated_no_cache; exact H].
  destruct H as [[_ [M _]] _]. now apply base_only in M.
Qed.

(** Body bytes are not inputs to target reconstruction. This statement
    does not restrict an application's decision to reject a request. *)
Definition replace_content q b := mkRequest (req_method q) (req_target q)
  (req_version q) (req_fields q) b (req_trailers q).
Theorem target_independent cx q b :
  target_of cx (replace_content q b) = target_of cx q /\
  req_method (replace_content q b) = req_method q.
Proof. split; reflexivity. Qed.

Theorem get_range multi gap h t p ps :
  validb p = true ->
  let q := range_ask multi gap h t p ps in
  req_method q = s_GET /\
  exists v, field_values s_range (req_fields q) = [v] /\
    parse_ranges v = RBytes (map closed (plan multi gap p ps)).
Proof.
  intros V. destruct (range_ask_ok multi false gap h t p ps V) as [M [R _]]. auto.
Qed.

Theorem options_scope t :
  form_of s_OPTIONS_c t = FAsterisk <-> t = asterisk.
Proof.
  unfold form_of. change (bytes_eqb s_OPTIONS_c s_CONNECT) with false.
  destruct (bytes_eqb t [x2a]) eqn:E.
  - apply bytes_eqb_eq in E. subst. split; reflexivity.
  - split.
    + destruct t as [|b l]; [discriminate|]. destruct (byte_eqb b x2f); discriminate.
    + intros ->. discriminate.
Qed.

Theorem trace_limit lv px q q' :
  req_method q = s_TRACE_c -> mf_value (req_fields q) = Some 0 ->
  ~ FwdReq lv px q q'.
Proof.
  intros M Z F. destruct (fq_max _ _ _ _ F) as [_ H].
  rewrite M in H. exact (proj1 (H 0 eq_refl Z) eq_refl).
Qed.

(** §§10–11. Keep the Connection exception visible: a listed field
    must instead go through the hop-by-hop removal rules of §7.6.1. *)
Theorem auth_info_unchanged lv px m r r' :
  FwdResp lv px m r r' -> ~ In s_auth_info (conn_options (rsp_fields r)) ->
  field_values s_auth_info (rsp_fields r') = field_values s_auth_info (rsp_fields r).
Proof.
  intros F. apply (fr_untouched _ _ _ _ _ F). right. right. now left.
Qed.

Theorem highest_known pl w r q q' c k :
  Answered Should pl w r q q' c k ->
  wl_creds w c k /\ wl_knows w (scheme k) = true /\
  forall d, In d (read_challenges (values (pl_asks pl) r)) ->
    wl_knows w (scheme d) = true -> wl_rank w (scheme d) <= wl_rank w (scheme k).
Proof.
  intros [t _ [_ [K R]] C S _ _ _]. rewrite S. auto.
Qed.

(** §12. Preferences in a response refer to later requests for the
    same resource. This event is optional and advisory; the server's
    current capabilities can change before the next request. *)
Definition advertises (first : request) (r : resp) (next : request)
    (resource : request -> bytes) media_types encodings :=
  resource first = resource next /\
  ws_type (wishes_of (rfields r)) = media_types /\
  ws_coding (wishes_of (rfields r)) = encodings.

Theorem response_preferences first next resource types codings base st body :
  resource first = resource next -> Silent base ->
  let p := mkWishes types None codings None in
  AskOk p -> advertises first (mkResp st (base ++ ask_fields p) body)
    next resource types codings.
Proof.
  intros E S p O. unfold advertises. cbn [rfields].
  rewrite (ask_read p base O S). auto.
Qed.

Definition follows_media (ci : bytes -> bool) types q :=
  exists v m, field_values s_ctype (req_fields q) = [v] /\
    read_media v = Some m /\ type_weight ci types m > 0.

Theorem preferred_type first r next resource types codings ci :
  advertises first r next resource (Some types) codings ->
  follows_media ci types next ->
  exists v m w, resource first = resource next /\
    ws_type (wishes_of (rfields r)) = Some types /\
    field_values s_ctype (req_fields next) = [v] /\ read_media v = Some m /\
    TypeWeight ci types m w /\ w <> 0.
Proof.
  intros [E [T _]] (v & m & V & M & W).
  exists v,m,(type_weight ci types m). repeat split; auto using type_weight_ok; lia.
Qed.

Theorem coding_refusal takes tt other q r :
  Refuses415 Should takes tt other q UnsupportedCoding r ->
  status r = 415 /\ values (dim_field DCoding) r <> [] /\ TakesTrue takes r.
Proof.
  intros [S _ _ T A]. split; [exact S|]. split; [apply T; reflexivity|exact A].
Qed.

(** Compare actual alternative codings for a single purpose.
    Identity (no coding) is handled separately by CodingWeight. *)
Definition preference prefs_ c := name_weight ckey prefs_ c.
Definition best_coding prefs_ choices :=
  match filter (fun c => 0 <? preference prefs_ c) choices with
  | [] => None
  | c :: rest => Some (top (preference prefs_) c rest)
  end.

Theorem highest_positive prefs_ choices c :
  best_coding prefs_ choices = Some c ->
  In c choices /\ 0 < preference prefs_ c /\
  forall d, In d choices -> preference prefs_ d <= preference prefs_ c.
Proof.
  unfold best_coding.
  destruct (filter _ choices) as [|a l] eqn:E; [discriminate|].
  intros H. injection H as <-.
  pose proof (top_in (preference prefs_) l a) as I.
  rewrite <- E in I. apply filter_In in I as [M P]. apply Nat.ltb_lt in P.
  split; [assumption|]. split; [assumption|]. intros d D.
  destruct (Nat.eq_dec (preference prefs_ d) 0) as [Z|N]; [lia|].
  apply top_most. rewrite <- E. apply filter_In. split; [exact D|].
  apply Nat.ltb_lt. lia.
Qed.

(** The user's configured defaults are actual media ranges. The UI's
    accepted settings are an input, not inferred from request traffic. *)
Definition configurable lv (closed : bool) (defaults : list (media * nat))
    (can_set : list (media * nat) -> Prop) :=
  lv = Should -> closed = false -> defaults <> [] ->
  forall replacement, Forall range_ok replacement -> can_set replacement.

Theorem replace_defaults defaults can_set replacement :
  configurable Should false defaults can_set -> defaults <> [] ->
  Forall range_ok replacement ->
  can_set replacement /\ AcceptSent Should replacement [join_list (map range_text replacement)].
Proof.
  intros C D R. split; [apply C; auto|now apply accept_written].
Qed.

(** A concrete form of language guidance is to flag tags that the user
    expects to match but that Basic Filtering would actually exclude. *)
Definition missed languages intended :=
  filter (fun t => language_weight basic languages t =? 0) intended.
Definition guidance lv languages intended (shown_tags : list bytes) :=
  lv = Should -> incl (missed languages intended) shown_tags.

Example english_fallback :
  missed (read_prefs [B "en-gb"]) [B "en-US";B "en-GB"] = [B "en-US"] /\
  missed (read_prefs [B "en-gb, en;q=0.7"]) [B "en-US";B "en-GB"] = [].
Proof. vm_compute. auto. Qed.

Theorem warn_unmatched languages intended shown_tags tag :
  guidance Should languages intended shown_tags ->
  In tag intended -> language_weight basic languages tag = 0 -> In tag shown_tags.
Proof.
  intros H I W. apply (H eq_refl). apply filter_In. split; [exact I|].
  now apply Nat.eqb_eq.
Qed.

(** §§13.1, 13.2.2. An author supplies the extension condition and the
    deployment it targets. Safe omission means unknown recipients can
    proceed without violating the required property of the operation. *)
Definition deployable (scope knows signalled safe_without : request -> Prop) :=
  (forall q, scope q -> safe_without q) \/
  (forall q, scope q -> knows q) \/
  ((forall q, scope q -> signalled q) /\ (forall q, signalled q -> knows q)).

Theorem unknown_safe scope knows signalled safe_without q :
  deployable scope knows signalled safe_without -> scope q -> ~ knows q ->
  safe_without q.
Proof. unfold deployable. firstorder. Qed.

(** The order is not [cond_names], which lists fields for forwarding.
    A specification can insert extensions at any position, provided
    it describes an unambiguous order including the existing names. *)
Definition base_order :=
  [s_if_match;s_if_unmodified_since;s_if_none_match;s_if_modified_since;s_if_range].
Definition conditional_order lv extra order :=
  lv = Should ->
  Forall (fun n => matches token n /\ lower n = n) order /\
  NoDup order /\ incl extra order /\
  filter (fun n => mem n cond_names) order = base_order.

Theorem extension_position extra order n :
  conditional_order Should extra order -> In n extra ->
  exists prefix suffix, order = prefix ++ n :: suffix /\
    ~ In n prefix /\ ~ In n suffix.
Proof.
  intros H I. destruct (H eq_refl) as [_ [D [All _]]].
  destruct (in_split n order (All n I)) as (l & r & E).
  exists l,r. split; [exact E|]. rewrite E in D.
  apply NoDup_remove_2 in D. rewrite in_app_iff in D. tauto.
Qed.

(** Forwarding has its own rule. Every admitted local decision is
    evaluated between the normal checks and the final action. *)
Theorem local_order x q o stages :
  Admit x q -> (forall next, o <> OForward next) ->
  schedule Should x q o stages ->
  stages = [Checked (x_pre x); Evaluated (v1 x q); finish o].
Proof.
  intros A L [_ S]. apply admitb_spec in A.
  destruct o; try solve [exfalso; eapply L; reflexivity];
    rewrite A in S; destruct S as (v & P & _ & E);
    apply prec_should_iff in P; now rewrite P in E.
Qed.

(** A field sensitivity classifier can inspect the value as well as the
    name. Its coverage assumption is required only on this request. *)
Theorem no_sensitive_trace lv c q (secret : field -> Prop) :
  ClientReq lv c q -> req_method q = s_TRACE_c ->
  (forall f, In f (req_fields q ++ req_trailers q) ->
     secret f -> c_sensitive c (lower (fst f)) = true) ->
  forall f, In f (req_fields q ++ req_trailers q) -> ~ secret f.
Proof.
  intros H M C f I S. specialize (C f I S).
  pose proof (proj2 (client_trace _ _ _ H M)) as E.
  rewrite <- E in I. cbn [drop_sensitive req_fields req_trailers] in I.
  apply in_app_or in I as [F|F]; apply filter_In in F as [_ P];
    rewrite C in P; discriminate.
Qed.

(** Distinguish the initial method token from later casing of names. *)
Theorem standard_spelling name :
  In name standard_methods ->
  matches method_r name /\
  Forall (fun c => 65 <= bnat c <= 90) name.
Proof.
  intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];
    (split; [apply matchb_spec; reflexivity|]).
  all: repeat (apply Forall_cons; [vm_compute; lia|]); apply Forall_nil.
Qed.

Example case_sensitive :
  is_standard_method (B "GET") = true /\ is_standard_method (B "get") = false /\
  matches method_r (B "get").
Proof. split; [reflexivity|]. split; [reflexivity|apply matchb_spec; reflexivity]. Qed.

Example quality_defaults :
  is_q (B "Q") = true /\ is_q (B "q") = true /\
  read_prefs [B "gzip, br;Q=0"] = [(B "gzip",full);(B "br",0)].
Proof. vm_compute. auto. Qed.

Example chosen_gzip :
  best_coding (read_prefs [B "br;q=0, gzip;q=0.4, *;q=0.2"])
    [B "br"; B "deflate"; B "gzip"] = Some (B "gzip").
Proof. vm_compute. reflexivity. Qed.

Example custom_condition :
  conditional_order Should [B "if-version"]
    [s_if_match;s_if_unmodified_since;B "if-version";s_if_none_match;
     s_if_modified_since;s_if_range].
Proof.
  intros _. split.
  - repeat (constructor; [split; [apply matchb_spec; reflexivity|reflexivity]|]).
    constructor.
  - split.
    + repeat (constructor; [cbn [In]; intuition discriminate|]). constructor.
    + split; [intros n [<-|[]]; right; right; now left|reflexivity].
Qed.
