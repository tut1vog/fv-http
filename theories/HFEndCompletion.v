(** RFC 9110 §§14–18. Input observations (application meanings,
    deadlines and authorizations) must be fixed independently. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import SenderRules Bytes Abnf Grammar Spec Response H1Ser RSer Conditional
  Range Cache CacheMore Origin Server HFContext HFStatus HFMethod HFUri HFField HFVia
  HFSyntax HFPartial HFReceive HFProcessing HFAgent HFResponseFields HFResponsePolicyRange
  HFResponsePolicyStatus HFRegistry HFExtension HFPrivacy HFLengthPolicy HFEndAudit.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** Resolve suffix and open-ended specifications before comparing costs. *)
Definition economical len gap multi need h specs q :=
  RangeAsk Should multi need gap h specs q /\
  wasteful gap (satisfiable len specs) = false.
Theorem resolved_cost len gap multi need h specs q p x xs :
  economical len gap multi need h specs q -> satisfiable len specs = p::x::xs ->
  cost gap (p::x::xs) <= S (snd (covering p (x::xs))) - fst (covering p (x::xs)).
Proof. intros [_ N] E. rewrite E in N. apply Nat.ltb_ge. exact N. Qed.

(** Unit-specific response decoder supplies the selected parts. *)
Definition respond (supported : bytes -> Prop) (satisfies : bytes -> bytes -> Prop)
    (decode : resp -> list bytes) unit specs r :=
  supported unit -> satisfiable_by satisfies unit specs ->
    status r = 206 /\ decode r <> [] /\
    Forall (fun spec => In spec specs /\ satisfies unit spec) (decode r).
Theorem selected_part supported satisfies decode unit specs r :
  respond supported satisfies decode unit specs r -> supported unit ->
  satisfiable_by satisfies unit specs ->
  status r = 206 /\ exists s, In s (decode r) /\ In s specs /\ satisfies unit s.
Proof.
  intros R S X. destruct (R S X) as [E [N F]]. split; auto.
  destruct (decode r) as [|s rest]; [contradiction|]. inversion F; subst.
  exists s. auto using in_eq.
Qed.

Definition partial_contract {St} (A : app St) (client : bytes -> bool) s q p :=
  client (a_target A q) = true /\ r_partial_put (a_rules A) (a_target A q) = true /\
  put_kind A q = CRPartialPut /\ PutAsks A s q p.
Theorem requested_patch {St} (A : app St) client s q p :
  partial_contract A client s q p ->
  exists old a z len, a_cur A s (a_target A q) = Some old /\
    put_range q = Some (a,z,len) /\
    p_data p = splice a z (req_body q) (p_data old) /\ p_fields p = p_fields old.
Proof.
  intros [_ [_ [K P]]]. unfold PutAsks in P. rewrite K in P. unfold patched in P.
  destruct (a_cur _ _ _) as [old|] eqn:O; [|discriminate].
  destruct (put_range q) as [[[a z] len]|] eqn:E; [|discriminate].
  cbn zeta in P. destruct (_ && _) in P; [|discriminate].
  injection P as <-. exists old,a,z,len. auto.
Qed.

(** Count consecutive informational responses at the message layer.
    101 terminates HTTP message processing. *)
Fixpoint final_message (xs : list resp) :=
  match xs with
  | [] => None
  | r::rs => if (status r <? 200) && negb (status r =? 101)
             then final_message rs else Some r
  end.
Theorem consume_interim q prefix r :
  Forall (fun x => status x <> 101 /\ InterimOk q x) prefix ->
  200 <= status r < 600 -> Framed (req_method q) r ->
  Replies q (prefix ++ [r]) /\ final_message (prefix ++ [r]) = Some r.
Proof.
  intros P R F. induction P as [|x xs [N I] _ [A B]].
  - split; [constructor; auto|]. cbn [final_message List.app].
    rewrite (proj2 (Nat.ltb_ge _ _) (proj1 R)). reflexivity.
  - split; [apply R_interim; auto|]. cbn [final_message List.app].
    rewrite (proj2 (Nat.ltb_lt _ _) (proj2 (proj1 I))), (proj2 (Nat.eqb_neq _ _) N).
    exact B.
Qed.
Definition continuing q interim final (head_received rejected : bool) :=
  head_received = true /\ rejected = false /\ status interim = 100 /\
  InterimOk q interim /\ 200 <= status final < 600 /\ Framed (req_method q) final.
Theorem continue_final q interim final received rejected :
  continuing q interim final received rejected -> Replies q [interim;final].
Proof.
  intros [_ [_ [C [I [R F]]]]]. apply R_interim; [lia|exact I|constructor; auto].
Qed.

Inductive topic := Target | TargetMetadata | ActionReport | ActionResult |
  Capabilities | Echo | Tunnel.
Definition meanings m :=
  if bytes_eqb m s_GET then [Target] else
  if bytes_eqb m s_HEAD_c then [TargetMetadata] else
  if bytes_eqb m s_POST_h then [ActionReport;ActionResult] else
  if bytes_eqb m s_PUT_h || bytes_eqb m s_DELETE_h then [ActionReport] else
  if bytes_eqb m s_OPTIONS_c then [Capabilities] else
  if bytes_eqb m s_TRACE_c then [Echo] else
  if bytes_eqb m s_CONNECT_c then [Tunnel] else [].
Theorem method_table :
  map meanings standard_methods =
    [[Target];[TargetMetadata];[ActionReport;ActionResult];[ActionReport];
     [ActionReport];[Tunnel];[Capabilities];[Echo]].
Proof. reflexivity. Qed.

Definition preferred_validators available q r :=
  validators available q r (fun _ => False) /\
  (exists tag, tag_of available = Some (mkEtag false tag)) /\
  field_values s_last_modified available <> [].
Theorem strong_pair available q r :
  preferred_validators available q r -> get_or_head (req_method q) = true ->
  status r = 200 -> (exists tag, tag_of (rfields r) = Some (mkEtag false tag)) /\
  values s_last_modified r <> [].
Proof.
  intros [V [[tag T] L]] M E. split.
  - exists tag. unfold tag_of in *.
    assert (A : field_values s_etag available <> []) by (intros X; rewrite X in T; discriminate).
    destruct (V M E s_etag (or_introl eq_refl) A) as [Q|[]]. unfold values in Q. now rewrite Q.
  - eapply validators_sent; eauto. right; left; reflexivity.
Qed.
Definition after_action {St} (A : app St) q post (meta : bytes -> Prop) r :=
  status r = 204 /\ rbody r = [] /\
  forall n, meta n -> values n r <> [] -> exists selected,
    a_cur A post (a_target A q) = Some selected /\
    values n r = field_values n (p_fields selected).
Theorem single_subject {St} (A : app St) q post meta r n m :
  after_action A q post meta r -> meta n -> meta m ->
  values n r <> [] -> values m r <> [] ->
  exists rep, values n r = field_values n (p_fields rep) /\
              values m r = field_values m (p_fields rep).
Proof.
  intros [_ [_ H]] N M X Y. destruct (H _ N X) as (a & A1 & B).
  destruct (H _ M Y) as (b & A2 & C). exists a. split; congruence.
Qed.

Definition missing (parts : list (nat * bytes)) i :=
  negb (existsb (fun p => (fst p <=? i) && (i <? fst p + length (snd p))) parts).
Definition assess r needed parts remaining :=
  Holds206 r parts /\ remaining = filter (missing parts) needed.
Theorem still_needed r needed parts remaining i :
  assess r needed parts remaining ->
  (In i remaining <-> In i needed /\ forall a data, In (a,data) parts ->
    i < a \/ a + length data <= i).
Proof.
  intros [_ ->]. rewrite filter_In. unfold missing. rewrite negb_true_iff.
  split.
  - intros [I E]. split; auto. intros a data J.
    destruct (le_lt_dec a i); [right|auto]. apply Nat.ltb_ge.
    destruct (i <? a + length data) eqn:B; [|reflexivity].
    exfalso. apply Bool.diff_false_true. rewrite <- E. apply existsb_exists.
    exists (a,data). split; auto. cbn [fst snd]. rewrite B. now apply Nat.leb_le in l; rewrite l.
  - intros [I H]. split; auto. apply not_true_iff_false.
    intros E. apply existsb_exists in E as ([a data] & J & T).
    apply andb_true_iff in T as [A B]. apply Nat.leb_le in A. apply Nat.ltb_lt in B.
    cbn in A,B. specialize (H a data J). lia.
Qed.

Definition cautious ag (sensitive : bytes -> Prop) :=
  forall n, sensitive n -> ag_auto ag n = false -> ag_drops ag n = true.
Theorem remove_sensitive ag sensitive d u q st ref next q' n :
  Redirects Should ag d u q st ref next q' -> cautious ag sensitive ->
  sensitive n -> n <> s_host -> ag_auto ag n = false ->
  field_values n (req_fields q') = [].
Proof.
  intros R C N H A. destruct (gone (req_method q) (req_method q') n) eqn:G.
  - exact (rd_content _ _ _ _ _ _ _ _ _ R eq_refl n G).
  - rewrite (rd_rest _ _ _ _ _ _ _ _ _ R eq_refl n H A G), (C n N A). reflexivity.
Qed.
Definition indirect q r (links : bytes -> list bytes) :=
  status r = 303 /\ OneLocation r /\ (req_method q <> s_HEAD_c ->
    forall v, values s_location r = [v] -> In v (links (rbody r))).
Theorem see_link q r links :
  indirect q r links -> req_method q <> s_HEAD_c ->
  exists v, values s_location r = [v] /\ In v (links (rbody r)).
Proof. intros [_ [[v [E _]] H]] N. exists v; auto. Qed.

Definition unauthorized {St} (A : app St) f q r s t :=
  status r = 401 /\ Holds f q SUnauthenticated /\ Same A s t.
Theorem unapplied {St} (A : app St) f q r s t :
  unauthorized A f q r s t ->
  a_cur A t (a_target A q) = a_cur A s (a_target A q).
Proof. intros [_ [_ E]]. apply E. Qed.

Definition diagnostics_for reads truth q r conflict why versions :=
  Tells reads Should truth q r /\
  (status r = 409 -> conflict <> [] /\ In (T_conflict conflict) truth) /\
  (status r = 505 -> why <> [] /\ In (T_versions why versions) truth).
Theorem diagnose reads truth q r source why versions :
  diagnostics_for reads truth q r source why versions -> req_method q <> s_HEAD_c ->
  (status r = 409 -> source <> [] /\ In (T_conflict source) (reads r)) /\
  (status r = 505 -> why <> [] /\ In (T_versions why versions) (reads r)).
Proof.
  intros [T [C V]] M. split; intros E.
  - destruct (C E) as [N I]. split; [exact N|apply T; auto].
  - destruct (V E) as [N I]. split; [exact N|apply T; auto].
Qed.
Definition upgrade_required (needed : list bytes) r :=
  status r = 426 /\ needed <> [] /\ list_elems (values s_upgrade r) = needed.
Theorem required_protocol needed r :
  upgrade_required needed r -> exists n, In n needed /\ In n (list_elems (values s_upgrade r)).
Proof. intros [_ [N E]]. rewrite E. destruct needed; [contradiction|eauto using in_eq]. Qed.
Theorem over_budget x q b base specs :
  Reading x q (RdBytes specs) -> excessive x specs = true ->
  MayIgnore x q b base /\ Refusable x (RdBytes specs).
Proof.
  intros R E. split.
  - right; right; left. exists (RdBytes specs). split; [exact R|].
    right; right; exists specs. auto.
  - right. exists specs. auto.
Qed.

(** Design-time checklists use specification references whose text is
    supplied and interpreted by the registrant. *)
Record method_notes := MethodNotes {
  general_use : specification; request_content : specification;
  cache_semantics : option specification; conditions : specification;
  partial_results : specification
}.
Definition reviewed_method entry props notes :=
  approved (MethodRequest entry) IETFReview /\
  safe entry = c_safe props /\ idempotent entry = c_idempotent props /\
  method_design (method_name entry) props
    (reference (general_use notes) <> []) (reference (request_content notes) <> [])
    (cache_semantics notes <> None) (reference (conditions notes) <> [])
    (reference (partial_results notes) <> []).
Theorem caching_document entry props notes :
  reviewed_method entry props notes -> c_cacheable props = true ->
  exists d, cache_semantics notes = Some d /\ reference d <> [].
Proof.
  intros [_ [_ [_ [_ [_ [_ [_ [_ [_ C]]]]]]]]] H.
  specialize (C H). destruct (cache_semantics notes); [eauto using present|contradiction].
Qed.
Record code_notes := CodeNotes {
  applies_to : specification; trigger : specification;
  scope : specification; association : specification; heuristic : option bool
}.
Definition reviewed_code entry notes :=
  approved (CodeRequest entry) IETFReview /\
  code_design entry (reference (applies_to notes) <> [])
    (reference (association notes) <> []) (200 <= code entry -> heuristic notes <> None).
Theorem final_caching entry notes :
  reviewed_code entry notes -> 200 <= code entry -> exists b, heuristic notes = Some b.
Proof.
  intros [_ [_ [_ [_ C]]]] H. specialize (C H).
  destruct (heuristic notes); [eauto|contradiction].
Qed.

Definition reviewed_field f (appointed standard consulted deployed : Prop) :=
  appointed /\ approved (FieldRequest f) ExpertReview /\
  (standard -> HFRegistry.state f = HFRegistry.Permanent) /\
  (HFRegistry.state f = HFRegistry.Permanent -> standard \/ (consulted /\ deployed)).
Theorem nonstandard_field f appointed standard consulted deployed :
  reviewed_field f appointed standard consulted deployed ->
  ~standard -> HFRegistry.state f = HFRegistry.Permanent ->
  consulted /\ deployed /\ documents f <> [].
Proof.
  intros [_ [A [_ P]]] N S. destruct (P S) as [C|[C D]]; [contradiction|].
  split; [exact C|]. split; [exact D|exact (proj2 (expert_admission _ _ A S))].
Qed.
Inductive repeats := ListValue | Singleton | IndependentLines.
Definition reader {M : Type} (style : repeats) (read : list bytes -> option M)
    (join : list bytes -> bytes) (xs : list bytes) :=
  match xs,style with
  | [],_ => None
  | _::_::_,Singleton => None
  | _,ListValue => read [join xs]
  | _,_ => read xs
  end.
Theorem duplicate_singleton {M} (read : list bytes -> option M) join x y xs :
  reader Singleton read join (x::y::xs) = None.
Proof. reflexivity. Qed.
Theorem list_reader {M} syntax (read : list bytes -> option M) encode join xs :
  field_design syntax read encode join true -> xs <> [] ->
  reader ListValue read join xs = read xs.
Proof. intros [_ C] N. destruct xs as [|a [|b xs]]; [contradiction| |]; symmetry; apply C; auto. Qed.
Definition explicit_dispatch {M} (lookup : bytes -> option M) names :=
  forall n, ~ In (lower n) names -> lookup n = None.
Theorem no_prefix_rule {M} (lookup : bytes -> option M) names n suffix :
  explicit_dispatch lookup names -> ~In (lower (n ++ suffix)) names ->
  lookup (n ++ suffix) = None.
Proof. intros H N. apply H,N. Qed.
Theorem through_codings pos encode forward :
  compatible_units pos encode -> compatible_units pos forward ->
  forall data, pos (forward (encode data)) = pos data.
Proof. intros A B d. rewrite B. apply A. Qed.
Definition coding_admission transfer purpose_ok r t proc :=
  proc = review Codings /\ HFRegistry.coding transfer purpose_ok r t.
Theorem coding_review transfer purpose_ok r t proc k u :
  coding_admission transfer purpose_ok r t proc ->
  transfer k u -> lower (name r) = lower k ->
  proc = IETFReview /\ purpose_ok t /\ forall i o, t i o <-> u i o.
Proof. intros [-> [_ [_ [P H]]]] T N. split; [reflexivity|split; [exact P|exact (H k u T N)]]. Qed.

Definition parameter_read (accept : bytes -> bool) w := accept (read_value w).
Theorem generic_parameter accept v a b :
  PValue v a -> PValue v b -> parameter_read accept a = parameter_read accept b.
Proof. intros A B. unfold parameter_read. now rewrite (pvalue_reads _ _ A),(pvalue_reads _ _ B). Qed.

(** §17. Filters constrain observed releases. The criteria and observation
    completeness must be validated in the deployment. *)
Definition reveal_only {A : Type} (needed consent : A -> bool) :=
  filter (fun x => needed x && consent x).
Theorem disclosure {A} (needed consent : A -> bool) xs x :
  In x (reveal_only needed consent xs) <->
    In x xs /\ needed x = true /\ consent x = true.
Proof. unfold reveal_only. rewrite filter_In,andb_true_iff. reflexivity. Qed.
Record log_entry := Log { item : bytes; expires : nat; personal : bool }.
Definition logs now (authorized : bool) log :=
  if authorized then minimize (fun e => negb (personal e) || (now <? expires e)) log
  else [].
Theorem log_access now authorized log e :
  In e (logs now authorized log) ->
  authorized = true /\ (personal e = true -> now < expires e).
Proof.
  unfold logs. destruct authorized; [|contradiction].
  intros H. apply remaining in H as [_ D]. split; [reflexivity|].
  intros P. rewrite P in D. apply Nat.ltb_lt; exact D.
Qed.
Definition within_bounds max_bytes max_wait (chunks : list bytes) duration :=
  length (concat chunks) <= max_bytes /\ duration <= max_wait.
Theorem bounded_prefix max_bytes max_wait chunks tail duration :
  within_bounds max_bytes max_wait (chunks ++ tail) duration ->
  within_bounds max_bytes max_wait chunks duration.
Proof. unfold within_bounds. rewrite concat_app,length_app. lia. Qed.

Definition isolated (sensitive untrusted : bytes -> Prop) (dictionary : bytes -> option nat) :=
  forall x y i, sensitive x -> untrusted y -> dictionary x = Some i ->
    dictionary y <> Some i.
Theorem no_mixing secret attacker dict x y :
  isolated secret attacker dict -> secret x -> attacker y ->
  dict x = dict y -> dict x = None.
Proof.
  intros P X Y E. destruct (dict x) as [i|] eqn:D; auto.
  exfalso. exact (P x y i X Y D (eq_sym E)).
Qed.

Inductive maintenance := Ordinary | ClearCookies | EnterPrivate | ClearSaved | ChangeUser.
Definition maintain {A : Type} event (xs : list A) :=
  cache_reset (match event with Ordinary => false | _ => true end) xs.
Theorem privacy_action {A} event (xs : list A) :
  event <> Ordinary -> maintain event xs = [].
Proof. destruct event; congruence || reflexivity. Qed.
Theorem discard_saved {A} (xs : list A) x : ~In x (maintain ClearSaved xs).
Proof. apply after_reset. Qed.

Record destination := Domain { host : bytes; port : nat; tenant : nat; realm : bytes }.
Definition same_space a b :=
  host a = host b /\ port a = port b /\ tenant a = tenant b /\ realm a = realm b.
Definition auto_credentials a b trust transport :=
  same_space a b /\ relay_credentials trust true /\ exchange_credentials true transport true.
Theorem no_cross_tenant a b trust transport :
  auto_credentials a b trust transport ->
  tenant a = tenant b /\ realm a = realm b /\ trust = true /\ transport = true.
Proof.
  intros [[_ [_ [T R]]] [L E]]. split; [exact T|]. split; [exact R|].
  split; [destruct trust; [reflexivity|discriminate (L eq_refl)]|apply E; reflexivity].
Qed.
Definition protected_info confidential (fields : list field) :=
  forall n, In n [B "authentication-info";B "proxy-authentication-info"] ->
    field_values n fields <> [] -> confidential = true.
Theorem plain_info fields n :
  protected_info false fields ->
  In n [B "authentication-info";B "proxy-authentication-info"] ->
  field_values n fields = [].
Proof.
  intros P N. destruct (field_values n fields) eqn:E; auto.
  discriminate (P n N ltac:(congruence)).
Qed.

(** §18. Registry snapshot and changes specified by this edition. *)
Definition controller (_ : registry) := (B "IETF",B "iesg@ietf.org").
Inductive transport := TCP | UDP.
Record port_entry := Service {
  service : bytes; number : nat; protocol : transport;
  assignee : option bytes; contact : option bytes; source : bytes
}.
Definition fallback old default := match old with Some x => Some x | None => Some (default : bytes) end.
Definition port_update r :=
  if (number r =? 80) || (number r =? 443)
  then Service (service r) (number r) (protocol r) (fallback (assignee r) (B "IESG"))
    (fallback (contact r) (B "IETF_Chair")) (B "RFC9110")
  else r.
Theorem port_assignment r :
  In (service r,number r) scheme_ports ->
  source (port_update r) = B "RFC9110" /\ protocol (port_update r) = protocol r /\
  assignee (port_update r) = fallback (assignee r) (B "IESG") /\
  contact (port_update r) = fallback (contact r) (B "IETF_Chair").
Proof.
  intros [E|[E|[]]]; injection E as _ N; unfold port_update; rewrite <- N; auto.
Qed.
Definition schemes := map (fun e => (fst e,HFRegistry.Permanent)) scheme_ports.
Theorem permanent_schemes :
  schemes = [(B "http",HFRegistry.Permanent);(B "https",HFRegistry.Permanent)].
Proof. reflexivity. Qed.
Definition http_upgrade :=
  (B "HTTP", B "Hypertext Transfer Protocol", B "2.5", registered_upgrade (B "HTTP")).
Theorem expected_version v :
  snd http_upgrade v <->
  exists a b, is_digit_s a = true /\ is_digit_s b = true /\ v = [a;x2e;b].
Proof. unfold http_upgrade,registered_upgrade. cbn [snd]. split; [tauto|intros E; split; auto]. Qed.
Inductive prior := StandardName | Experimental | ReservedName | Informational |
  NoStatus | Already (s : HFRegistry.standing).
Definition migrate name old (expert : option HFRegistry.standing) :=
  if bytes_eqb (lower name) (B "content-md5") then HFRegistry.Obsoleted else
  match expert with
  | Some s => s
  | None => match old with
    | NoStatus => Provisional | Already s => s | _ => HFRegistry.Permanent end
  end.
Theorem missing_status name :
  lower name <> B "content-md5" -> migrate name NoStatus None = Provisional.
Proof.
  intros N. unfold migrate. destruct (bytes_eqb _ _) eqn:E; [|reflexivity].
  apply bytes_eqb_eq in E. contradiction.
Qed.

Definition registered_codes : list (nat * bytes * bytes) :=
  [(100,B "Continue",B "15.2.1");
   (101,B "Switching Protocols",B "15.2.2");
   (200,B "OK",B "15.3.1");
   (201,B "Created",B "15.3.2");
   (202,B "Accepted",B "15.3.3");
   (203,B "Non-Authoritative Information",B "15.3.4");
   (204,B "No Content",B "15.3.5");
   (205,B "Reset Content",B "15.3.6");
   (206,B "Partial Content",B "15.3.7");
   (300,B "Multiple Choices",B "15.4.1");
   (301,B "Moved Permanently",B "15.4.2");
   (302,B "Found",B "15.4.3");
   (303,B "See Other",B "15.4.4");
   (304,B "Not Modified",B "15.4.5");
   (305,B "Use Proxy",B "15.4.6");
   (306,B "(Unused)",B "15.4.7");
   (307,B "Temporary Redirect",B "15.4.8");
   (308,B "Permanent Redirect",B "15.4.9");
   (400,B "Bad Request",B "15.5.1");
   (401,B "Unauthorized",B "15.5.2");
   (402,B "Payment Required",B "15.5.3");
   (403,B "Forbidden",B "15.5.4");
   (404,B "Not Found",B "15.5.5");
   (405,B "Method Not Allowed",B "15.5.6");
   (406,B "Not Acceptable",B "15.5.7");
   (407,B "Proxy Authentication Required",B "15.5.8");
   (408,B "Request Timeout",B "15.5.9");
   (409,B "Conflict",B "15.5.10");
   (410,B "Gone",B "15.5.11");
   (411,B "Length Required",B "15.5.12");
   (412,B "Precondition Failed",B "15.5.13");
   (413,B "Content Too Large",B "15.5.14");
   (414,B "URI Too Long",B "15.5.15");
   (415,B "Unsupported Media Type",B "15.5.16");
   (416,B "Range Not Satisfiable",B "15.5.17");
   (417,B "Expectation Failed",B "15.5.18");
   (418,B "(Unused)",B "15.5.19");
   (421,B "Misdirected Request",B "15.5.20");
   (422,B "Unprocessable Content",B "15.5.21");
   (426,B "Upgrade Required",B "15.5.22");
   (500,B "Internal Server Error",B "15.6.1");
   (501,B "Not Implemented",B "15.6.2");
   (502,B "Bad Gateway",B "15.6.3");
   (503,B "Service Unavailable",B "15.6.4");
   (504,B "Gateway Timeout",B "15.6.5");
   (505,B "HTTP Version Not Supported",B "15.6.6")].

Definition registered_fields : list (bytes * HFRegistry.standing * bytes) :=
  [(B "Accept",HFRegistry.Permanent,B "12.5.1");
   (B "Accept-Charset",HFRegistry.Deprecated,B "12.5.2");
   (B "Accept-Encoding",HFRegistry.Permanent,B "12.5.3");
   (B "Accept-Language",HFRegistry.Permanent,B "12.5.4");
   (B "Accept-Ranges",HFRegistry.Permanent,B "14.3");
   (B "Allow",HFRegistry.Permanent,B "10.2.1");
   (B "Authentication-Info",HFRegistry.Permanent,B "11.6.3");
   (B "Authorization",HFRegistry.Permanent,B "11.6.2");
   (B "Connection",HFRegistry.Permanent,B "7.6.1");
   (B "Content-Encoding",HFRegistry.Permanent,B "8.4");
   (B "Content-Language",HFRegistry.Permanent,B "8.5");
   (B "Content-Length",HFRegistry.Permanent,B "8.6");
   (B "Content-Location",HFRegistry.Permanent,B "8.7");
   (B "Content-Range",HFRegistry.Permanent,B "14.4");
   (B "Content-Type",HFRegistry.Permanent,B "8.3");
   (B "Date",HFRegistry.Permanent,B "6.6.1");
   (B "ETag",HFRegistry.Permanent,B "8.8.3");
   (B "Expect",HFRegistry.Permanent,B "10.1.1");
   (B "From",HFRegistry.Permanent,B "10.1.2");
   (B "Host",HFRegistry.Permanent,B "7.2");
   (B "If-Match",HFRegistry.Permanent,B "13.1.1");
   (B "If-Modified-Since",HFRegistry.Permanent,B "13.1.3");
   (B "If-None-Match",HFRegistry.Permanent,B "13.1.2");
   (B "If-Range",HFRegistry.Permanent,B "13.1.5");
   (B "If-Unmodified-Since",HFRegistry.Permanent,B "13.1.4");
   (B "Last-Modified",HFRegistry.Permanent,B "8.8.2");
   (B "Location",HFRegistry.Permanent,B "10.2.2");
   (B "Max-Forwards",HFRegistry.Permanent,B "7.6.2");
   (B "Proxy-Authenticate",HFRegistry.Permanent,B "11.7.1");
   (B "Proxy-Authentication-Info",HFRegistry.Permanent,B "11.7.3");
   (B "Proxy-Authorization",HFRegistry.Permanent,B "11.7.2");
   (B "Range",HFRegistry.Permanent,B "14.2");
   (B "Referer",HFRegistry.Permanent,B "10.1.3");
   (B "Retry-After",HFRegistry.Permanent,B "10.2.3");
   (B "Server",HFRegistry.Permanent,B "10.2.4");
   (B "TE",HFRegistry.Permanent,B "10.1.4");
   (B "Trailer",HFRegistry.Permanent,B "6.6.2");
   (B "Upgrade",HFRegistry.Permanent,B "7.8");
   (B "User-Agent",HFRegistry.Permanent,B "10.1.5");
   (B "Vary",HFRegistry.Permanent,B "12.5.5");
   (B "Via",HFRegistry.Permanent,B "7.6.3");
   (B "WWW-Authenticate",HFRegistry.Permanent,B "11.6.1");
   (B "*",HFRegistry.Permanent,B "12.5.5")].

Theorem status_snapshot :
  map (fun row => fst (fst row)) registered_codes = standard_status /\
  forallb (fun row => negb (is_nil (snd (fst row)) || is_nil (snd row))) registered_codes = true.
Proof. split; reflexivity. Qed.
Definition defined_field (row : bytes * HFRegistry.standing * bytes) :=
  let n := lower (fst (fst row)) in
  bytes_eqb n (B "*") || match std true n with Some _ => true | None => false end.
Theorem field_snapshot :
  length registered_fields = 43 /\ forallb defined_field registered_fields = true /\
  map (fun row => fst (fst row))
    (filter (fun row => match snd (fst row) with HFRegistry.Deprecated => true | _ => false end)
      registered_fields) = [B "Accept-Charset"].
Proof. vm_compute. auto. Qed.

(** §14.6 cross-reference in §18.8. *)
Definition range_media := (B "multipart",B "byteranges",B "boundary",
  [B "7bit";B "8bit";B "binary"],B "COMMON",B "IESG",B "RFC9110 14.6").
Definition valid_range_encoding e :=
  let '(_,_,_,encodings,_,_,_) := range_media in In e encodings.
Theorem no_base64 : ~ valid_range_encoding (B "base64").
Proof. intros [E|[E|[E|[]]]]; discriminate. Qed.

(** EID 9162. A comma alone preserves elements under exactly the
    same closed-quote hypothesis as HFField.combined_elems. *)
Fixpoint compact (xs : list bytes) :=
  match xs with
  | [] => []
  | [x] => x
  | x::rest => x ++ COMMA :: compact rest
  end.
Theorem comma_only xs :
  Forall (Whole COMMA) xs -> list_elems [compact xs] = list_elems xs.
Proof.
  induction 1 as [|a xs A _ IH]; [reflexivity|]. destruct xs as [|x xs]; [reflexivity|].
  change (list_elems [a ++ COMMA :: compact (x::xs)] = list_elems (a::x::xs)).
  unfold list_elems in *. cbn [flat_map] in *.
  rewrite !app_nil_r in IH. rewrite app_nil_r,(split_app _ _ A).
  rewrite !map_app, !filter_app, IH, map_app, filter_app. reflexivity.
Qed.
Theorem optional_space n fs :
  Forall (Whole COMMA) (field_values n fs) ->
  list_elems [compact (field_values n fs)] = list_elems [combined n fs].
Proof. intros H. rewrite (comma_only _ H). symmetry. apply combined_elems,H. Qed.

(** Appendix A and EID 9164. Optional first member plus a required
    nonempty member after every comma, for a #element production. *)
Definition expansion E xs w :=
  (xs = [] /\ w = []) \/
  exists a rest suffix, xs = a::rest /\ w = a ++ suffix /\ E a /\ More COMMA E rest suffix.
Theorem expand_list E xs w : expansion E xs w <-> Send COMMA E xs w.
Proof.
  split.
  - intros [[-> ->]|(a & rest & suffix & -> & -> & A & R)]; constructor; auto.
  - intros [|a rest suffix A R]; [left;auto|right; exists a,rest,suffix;auto].
Qed.

(** EID 7599. A zero-length body still follows general framing for
    GET/205. The status-specific obligation bans generating data. *)
Theorem reset_framing r :
  Framed s_GET r -> status r = 205 ->
  bodiless s_GET (status r) = false /\ rbody r = [].
Proof. intros F S. split; [rewrite S; reflexivity|apply (fr_empty _ _ F); auto]. Qed.

From FvHttp Require HFH3Message.
Theorem sent_length m st fs data hyp origin known exception :
  response_length m st fs data hyp origin known exception ->
  length_values fs <> [] ->
  exists v n, length_values fs = [v] /\ HFH3Message.decimal v n /\
    ((metadata m st /\ n = hyp) \/ (~ metadata m st /\ n = length data)).
Proof.
  intros [_ [F [M O]]] N.
  assert (A : ~ HFH3Message.forbidden_length m st) by auto.
  destruct (Nat.eq_dec st 304) as [E|E].
  - assert (T : metadata m st) by (right;auto).
    destruct (M A T) as [C|(v & C & D)]; [contradiction|exists v,hyp;auto].
  - destruct (bytes_eqb m s_HEAD) eqn:B.
    + apply bytes_eqb_eq in B. assert (T : metadata m st) by (left;auto).
      destruct (M A T) as [C|(v & C & D)]; [contradiction|exists v,hyp;auto].
    + assert (T : ~metadata m st).
      { intros [H|H]; [apply bytes_eqb_eq in H|]; congruence. }
      destruct (proj1 (O A T)) as [C|(v & C & D)]; [contradiction|exists v,(length data);auto].
Qed.

Theorem request_length meaning anticipated data fs omit add :
  ua_length meaning anticipated data fs omit add -> length_values fs <> [] ->
  exists v, length_values fs = [v] /\ HFH3Message.decimal v (length data).
Proof. intros [_ [[E|H] _]] N; [contradiction|exact H]. Qed.

(** Verified EID 8268 removes only B.2 paragraph 8. The current
    absolute-form processing rule is in RFC 9112 §3.2.2. *)
Definition changes9110 := filter (fun n => negb (n =? 8)) (seq 1 9).
Theorem change_ownership n :
  In n changes9110 <-> 1 <= n <= 9 /\ n <> 8.
Proof. unfold changes9110. rewrite filter_In, in_seq,negb_true_iff,Nat.eqb_neq. lia. Qed.

Definition private_target (sensitive : bytes -> bool) args :=
  filter (fun a => negb (sensitive a)) args.
Theorem hidden_query sensitive args a :
  sensitive a = true -> ~ In a (private_target sensitive args).
Proof. intros S I. apply filter_In in I as [_ N]. rewrite S in N. discriminate. Qed.
Definition privacy_fields (relevant approved : field -> bool) fs :=
  reveal_only relevant approved fs.
Theorem omit_extra relevant approved fs f :
  relevant f = false \/ approved f = false -> ~ In f (privacy_fields relevant approved fs).
Proof. intros P I. apply disclosure in I. intuition congruence. Qed.

Definition history_risk (customized warned : bool) fields :=
  (customized = true -> warned = true) /\
  (warned = false -> (fields : list field) = []).
Theorem no_silent_details customized fields :
  history_risk customized false fields -> customized = false /\ fields = [].
Proof. intros [W N]. split; [destruct customized;auto;discriminate (W eq_refl)|auto]. Qed.

(** Sender, recipient, exceptional field spelling, and specification
    references for the negotiated-use and forwarding policies. *)
Record field_notes := FieldNotes {
  allowed_contexts : specification; scope_of_use : specification;
  intervening_hops : specification; repeats_rule : repeats;
  selection : option specification; invalid_input : specification
}.
Definition field_contract {M} syntax (read : list bytes -> option M) encode join
    request_specific notes :=
  field_design syntax read encode join
    (match repeats_rule notes with ListValue => true | _ => false end) /\
  (request_specific = true -> selection notes <> None) /\
  (forall v, ~syntax v -> read [v] = None).
Theorem invalid_not_sent {M} syntax (read : list bytes -> option M) encode join
    request_specific notes v :
  field_contract syntax read encode join request_specific notes -> ~ syntax v ->
  read [v] = None /\ forall x, encode x <> v.
Proof. intros [[E _] [_ D]] N. split; [auto|]. intros x H. apply N. rewrite <- H. apply E. Qed.

From FvHttp Require Import HFResource HFOrigin HFAuthority HFCoreAudit.
Theorem direct_protection {Addr Cert} (W : world Addr Cert) c o cx q target
    lv a s x y z t events :
  o_scheme o = Https -> exchange W c o cx q target lv a s x y z t events ->
  Authoritative W c o /\ ch_cert c <> None /\ x /\ y.
Proof.
  intros S X. destruct (secure_both_ways _ _ _ _ _ _ _ _ _ _ _ _ _ _ S X) as [A [P _]].
  split; assumption.
Qed.

(** A documented field-value policy can choose quoted syntax for every
    member, preserving commas both within and between field lines. *)
Definition quoted_member w := exists value, Quoted value w.
Theorem delimited_members xs :
  Forall quoted_member xs -> list_elems [join_list xs] = xs.
Proof.
  intros Q. pose proof (join_sends _ _ Q) as S.
  pose proof (send_recv _ _ _ _ S) as R.
  assert (D : forall e, quoted_member e -> Solid COMMA e).
  { intros e [v V]. exact (solid_quoted COMMA v e eq_refl V). }
  exact (proj1 (proj2 (respaced _ _ _ D R))).
Qed.
Theorem quoted_comma :
  list_elems [join_list [B """a,b"""; B """c"""]] = [B """a,b"""; B """c"""].
Proof. reflexivity. Qed.

(** The remaining fields of the multipart registration. Empty lists
    denote entries for which the registration specified no values. *)
Record media_details := MediaDetails {
  optional_parameters : list bytes; security_section : bytes;
  interoperability : option bytes; application : bytes;
  fragment_notes : option bytes; deprecated_names : list bytes;
  magic_numbers : list bytes; extensions : list bytes; mac_codes : list bytes;
  contacts : bytes; restrictions : list bytes; authors : bytes
}.
Definition byteranges_details := MediaDetails [] (B "17") None
  (B "HTTP multiple ranges") None [] [] [] [] (B "Authors' Addresses") []
  (B "Authors' Addresses").
Definition media_update := (range_media, byteranges_details, B "12.5.1").
Theorem parameter_note :
  snd media_update = B "12.5.1" /\ optional_parameters (snd (fst media_update)) = [].
Proof. split; reflexivity. Qed.
