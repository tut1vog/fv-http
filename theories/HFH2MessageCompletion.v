(** RFC 9113 §§8–11. Endpoint, intermediary and registry compositions. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFGiven
  HFH2Fields HFH2Frames HFH2Message HFH2Examples.
From FvHttp Require HFH2Push HFH2State HFH2EnvelopeTLS HFH2EnvelopeSignals
  HFH2StateErrors HFH2DetailCodes HFH2ControlUse HFTranslateTarget HFWebTarget
  HFOrigin HFTargetUri HFResource.
Import ListNotations String.StringSyntax.
Module T := HFH2EnvelopeTLS.
Module G := HFH2EnvelopeSignals.
Module E := HFH2StateErrors.
Module C := HFH2DetailCodes.
Module P := HFH2Push.
Module S := HFH2State.
Module U := HFH2ControlUse.
Module X := HFTranslateTarget.

(** TLS reactions are immediate dispositions of the entire connection. *)
Inductive disposition := Continue | Terminate (why : E.fault).
Definition outcome a :=
  match a with
  | T.Proceed => Continue
  | T.ProtocolError => Terminate (E.Connection,E.ProtocolError)
  | T.InadequateSecurity => Terminate (E.Connection,E.OtherCode 12)
  end.
Definition tls_result (allowed : T.reaction -> Prop) result :=
  exists a, allowed a /\ outcome a = result.
Theorem inadequate unmet :
  tls_result (T.immediate_failure unmet) Continue /\
  (tls_result (T.immediate_failure unmet) (Terminate (E.Connection,E.OtherCode 12)) <-> unmet) /\
  G.registry (C.fault_number (E.OtherCode 12)) = Some G.InadequateSecurity.
Proof.
  unfold tls_result,T.immediate_failure. split; [exists T.Proceed; auto|].
  split; [|reflexivity]. split.
  - intros (a&[->|[M ->]]&R); [discriminate|assumption].
  - intros M. exists T.InadequateSecurity. auto.
Qed.
Theorem key_size finite n :
  T.small_exchange finite n ->
  tls_result (T.immediate_failure (T.small_exchange finite n)) Continue /\
  tls_result (T.immediate_failure (T.small_exchange finite n))
    (Terminate (E.Connection,E.OtherCode 12)).
Proof. intros L. destruct (inadequate (T.small_exchange finite n)) as [A [B _]]. tauto. Qed.
Theorem appendix_suite n r :
  tls_result (T.suite_reaction n) r <->
    r = Continue \/ T.prohibited n = true /\ r = Terminate (E.Connection,E.OtherCode 12).
Proof.
  unfold tls_result,T.suite_reaction. split.
  - intros (a&[->|[H ->]]&<-); auto.
  - intros [->|[H ->]]; [exists T.Proceed|exists T.InadequateSecurity]; auto.
Qed.
Theorem renegotiation privacy before r :
  tls_result (T.on_renegotiation privacy before) r <->
  (privacy /\ before /\ r = Continue) \/
  (~ (privacy /\ before) /\ r = Terminate (E.Connection,E.ProtocolError)).
Proof.
  unfold tls_result,T.on_renegotiation,T.renegotiate. split.
  - intros (a&[[[A B] ->]|[H ->]]&<-); auto.
  - intros [[A [B ->]]|[H ->]]; [exists T.Proceed|exists T.ProtocolError]; auto.
Qed.
Theorem post_handshake :
  ~ T.post_send T.CertificateRequest /\
  outcome (T.post_receive T.CertificateRequest) = Terminate (E.Connection,E.ProtocolError) /\
  G.registry (C.fault_number E.ProtocolError) = Some G.Protocol.
Proof. split; [apply T.no_post_auth|split; reflexivity]. Qed.

(** The same certificate and target-host inputs must satisfy the full
    fresh-handshake checklist on reuse. *)
Definition fresh_checks {Cert : Type} (checks : list (bytes -> Cert -> Prop)) host cert :=
  Forall (fun check => check host cert) checks.
Definition reuse {Cert : Type} (checks : list (bytes -> Cert -> Prop)) host cert auth ip :=
  T.origin_reuse true auth ip (fresh_checks checks host cert) true.
Theorem reuse_iff {Cert : Type} checks host (cert : Cert) auth ip :
  reuse checks host cert auth ip <->
  auth /\ forall check, In check checks -> check host cert.
Proof.
  unfold reuse,T.origin_reuse,fresh_checks. rewrite Forall_forall. tauto.
Qed.

Inductive transport := GoAway (g : G.notice) | OtherTraffic | TcpClose.
Definition initiated_close trace (justified : Prop) :=
  exists prior, trace = prior ++ [TcpClose] /\ ~ In TcpClose prior /\
    G.close_policy (exists g, In (GoAway g) prior) justified.
Theorem before_tcp trace :
  initiated_close trace False ->
  exists pre g post, trace = pre ++ GoAway g :: post ++ [TcpClose] /\
    ~ In TcpClose (pre ++ GoAway g :: post).
Proof.
  intros (prior&->&N&[(g&I)|F]); [|contradiction].
  apply in_split in I as (pre&post&->). exists pre,g,post.
  rewrite <- app_assoc. split; [reflexivity|exact N].
Qed.

(** Preserve registrations while updating bibliographic references. *)
Inductive registry_key :=
| Alpn (id : bytes) | FrameType (n : nat) | Setting (n : nat)
| ErrorCode (n : Z) | Method (name : bytes).
Definition revise (k : registry_key) (rfc : Z) (section_id : list nat) :=
  if Z.eqb rfc 7540%Z then
    (k,9113%Z,match k with
            | Method m => if bytes_eqb m (B "PRI") then [3;4] else section_id
            | _ => section_id
            end)
  else (k,rfc,section_id).
Theorem registry_update k sec :
  revise (Method (B "PRI")) 7540%Z sec = (Method (B "PRI"),9113%Z,[3;4]) /\
  (k <> Method (B "PRI") -> revise k 7540%Z sec = (k,9113%Z,sec)).
Proof.
  split; [reflexivity|]. intros N. destruct k; try reflexivity.
  unfold revise. destruct (bytes_eqb name (B "PRI")) eqn:D;
    [apply bytes_eqb_eq in D; congruence|reflexivity].
Qed.

(** Request control data. Validation of a received block must use its
    own :method, even when malformedness quantifies over all methods. *)
Theorem required_values c m fs :
  valid c (Request m) fs -> m <> s_CONNECT ->
  field_values (B ":method") fs = [m] /\ matches method_r m /\
  exists s p, field_values (B ":scheme") fs = [s] /\
    field_values (B ":path") fs = [p] /\ matches scheme_r s /\
    (HFWebTarget.web_path m p \/
      other_scheme c m s p (field_values (B ":authority") fs)).
Proof.
  intros V N. destruct (required _ _ _ V) as [M [[_ [R (s&p&A&B&D&Q)]]|[E _]]];
    [|contradiction].
  split; [exact M|]. split; [exact R|]. exists s,p. cbn zeta in Q. tauto.
Qed.
Theorem missing_request c fs fin es :
  (field_values (B ":method") fs = [] \/
   (field_values (B ":method") fs <> [s_CONNECT] /\
    (field_values (B ":scheme") fs = [] \/ field_values (B ":path") fs = []))) ->
  malformed_request c (Head fin fs :: es).
Proof.
  intros H m fields (V&f&tail&Eq&_). injection Eq as _ <- _.
  destruct (required _ _ _ V) as [M _].
  assert (N : m <> s_CONNECT) by (intros ->; intuition congruence).
  destruct (required_values _ _ _ V N) as (_&_&s&p&A&B&_). intuition congruence.
Qed.
Theorem classic_required c fs fin es :
  field_values (B ":method") fs = [s_CONNECT] ->
  ~ extended_connect c fs -> ~ classic fs ->
  malformed_request c (Head fin fs :: es).
Proof.
  intros M X K m fields (V&f&tail&Eq&_). injection Eq as _ <- _.
  destruct (required _ _ _ V) as [A [[N _]|[_ H]]]; intuition congruence.
Qed.

(** Source can be either a direct URI or the result of translation.
    Non-web schemes use the externally supplied handler. *)
Definition generated c m u fs :=
  send c (Request m) fs /\ m <> s_CONNECT /\
  exists s, u_sch u = Some s /\ field_values (B ":scheme") fs = [s] /\
    match HFResource.scheme_of s with
    | Some _ => field_values (B ":path") fs = [X.path_for m u]
    | None => field_values (B ":path") fs = [u_path u ++ pre [x3f] (u_qry u)]
    end.
Theorem source_controls c m u fs :
  generated c m u fs ->
  field_values (B ":method") fs = [m] /\ matches method_r m /\
  exists s, u_sch u = Some s /\ field_values (B ":scheme") fs = [s] /\
    matches scheme_r s /\
    (HFResource.scheme_of s = None ->
     other_scheme c m s (u_path u ++ pre [x3f] (u_qry u))
       (field_values (B ":authority") fs)).
Proof.
  intros ([V _]&N&s&U&A&Q).
  destruct (required _ _ _ V) as [M [[_ [R (s'&p&D&B&H&L)]]|[E _]]]; [|contradiction].
  assert (s' = s) by congruence. subst s'. split; [assumption|]. split; [assumption|].
  exists s. split; [assumption|]. split; [assumption|]. split; [assumption|].
  intros F. rewrite F in Q. assert (p = u_path u ++ pre [x3f] (u_qry u)) by congruence.
  subst p. destruct L as [[[J|J] _]|[_ [_ L]]]; [| |exact L].
  - pose proof (proj2 (HFResource.scheme_of_iff s HFResource.Http) J). congruence.
  - pose proof (proj2 (HFResource.scheme_of_iff s HFResource.Https) J). congruence.
Qed.
Theorem web_query c m u fs s sc q :
  generated c m u fs -> u_sch u = Some s -> HFResource.scheme_of s = Some sc ->
  u_qry u = Some q ->
  field_values (B ":path") fs =
    [(if is_nil (u_path u) then [x2f] else u_path u) ++ x3f :: q].
Proof.
  intros (_&_&z&Z&_&H) U F Q. assert (z = s) by congruence. subst z.
  rewrite F in H. unfold X.path_for,HFTargetUri.server_wide,SenderRules.path_query in H.
  now rewrite Q,andb_false_r in H.
Qed.
Definition published_path m u :=
  if bytes_eqb m s_OPTIONS && is_nil (u_path u)
  then [x2a] else SenderRules.path_query (u_path u) (u_qry u).
Theorem options_versions u :
  u_path u = [] ->
  published_path s_OPTIONS u = [x2a] /\
  X.path_for s_OPTIONS u =
    match u_qry u with None => [x2a] | Some q => x2f::x3f::q end.
Proof.
  intros E. unfold published_path,X.path_for,HFTargetUri.server_wide,SenderRules.path_query.
  rewrite E. destruct (u_qry u); split; reflexivity.
Qed.
Theorem slash m u :
  u_path u = [] -> m <> s_OPTIONS ->
  X.path_for m u = x2f :: pre [x3f] (u_qry u).
Proof.
  intros E N. unfold X.path_for,HFTargetUri.server_wide,SenderRules.path_query.
  destruct (bytes_eqb m s_OPTIONS) eqn:F; [now apply bytes_eqb_eq in F|].
  rewrite E. destruct (u_qry u); reflexivity.
Qed.

(** Scheme comparison uses the parsed host, percent normalization,
    host case and the numeric port with the scheme-specific default. *)
Import HFResource.
Definition web_origin sc a :=
  HFOrigin.mkOrigin sc (HFOrigin.host_norm (a_host (parse_auth a)))
    (HFOrigin.port_num sc (a_port (parse_auth a))).
Definition uri_of sc a := mkRef (Some (HFResource.scheme_name sc)) (Some a) [] None None.
Theorem authority_iff sc a h :
  web_origin sc a = web_origin sc h <->
  HFOrigin.SameOrigin (uri_of sc a) (uri_of sc h).
Proof.
  unfold HFOrigin.SameOrigin,HFOrigin.origin_of,uri_of. cbn [u_sch u_auth].
  rewrite (proj2 (HFResource.scheme_of_iff (scheme_name sc) sc) ltac:(destruct sc; reflexivity)).
  fold (web_origin sc a) (web_origin sc h). split.
  - intros ->. eexists; auto.
  - intros (x&A&B). congruence.
Qed.
Definition consistent {A : Type} (key : bytes -> A) a h :=
  match a,h with Some x,Some y => key x = key y | _,_ => True end.
Definition direct sc control a h :=
  a = control /\ HFWebTarget.syntax a /\ consistent (web_origin sc) a h.
Definition compare_host {A : Type} (origin : bool) sc (custom : bytes -> A) a h
    (malformed why : Prop) :=
  ~ (if origin then consistent custom a h else consistent (web_origin sc) a h) ->
    malformed \/ why.
Theorem same_entity sc ctl a h :
  direct sc ctl (Some a) (Some h) ->
  HFOrigin.SameOrigin (uri_of sc a) (uri_of sc h).
Proof. intros [_ [_ C0]]. apply authority_iff. exact C0. Qed.
Theorem non_origin {A : Type} sc (custom : bytes -> A) a h bad why :
  compare_host false sc custom (Some a) (Some h) bad why <->
  (~ HFOrigin.SameOrigin (uri_of sc a) (uri_of sc h) -> bad \/ why).
Proof. rewrite <- authority_iff. reflexivity. Qed.

(** Validate both hops and check the resulting HTTP/1 serialization. *)
Definition to_http1 c m u fs dest q :=
  valid c (Request m) fs /\ X.to_one X.H2 m u fs dest q /\ H1Ser.ser_ok q = true.
Theorem request_line c m u fs dest q tail :
  to_http1 c m u fs dest q ->
  field_values (B ":method") fs = [req_method q] /\
  target_ok strict (req_method q) (req_target q) = true /\
  Req strict (H1Ser.ser q ++ tail) q tail (negb (persistent 1 (req_fields q))).
Proof.
  intros [V [[_ [M _]] K]]. split.
  - rewrite M. exact (proj1 (required _ _ _ V)).
  - split; [|now apply H1Ser.ser_roundtrip].
    unfold H1Ser.ser_ok in K. rewrite !andb_true_iff in K. tauto.
Qed.

Definition safe_rewrite c d k remove choices dst :=
  U.translate c k remove choices dst /\ send d k dst /\
  Forall (fun f => ~ remove f) dst.
Theorem removal c d k remove choices dst f :
  safe_rewrite c d k remove choices dst -> remove f ->
  ~ In (f,U.Preserve) choices /\ ~ In f dst /\
  forall g xs, In (g,U.Replace xs) choices -> ~ In f xs.
Proof.
  intros [A [_ B]] F. split; [eapply U.never_preserved; eauto|].
  assert (N : ~ In f dst) by (rewrite Forall_forall in B; exact (fun I => B f I F)).
  split; [exact N|]. intros g xs I J. apply N. destruct A as [_ [_ ->]].
  apply in_flat_map. exists (g,U.Replace xs). auto.
Qed.

Theorem request_hops c d m fs gs es ys n :
  m <> s_CONNECT -> request c m fs es -> request d m gs ys ->
  body es = body ys -> Announces fs n ->
  length (body ys) = n /\ forall k, Announces gs k -> k = n.
Proof.
  intros N F G Q A. pose proof (request_length _ _ _ _ _ N F A) as L.
  rewrite Q in L. split; [exact L|]. intros k B.
  rewrite <- L. symmetry. eapply request_length; eauto.
Qed.
Theorem response_hops c d m st fs gs es ys n :
  response c m st fs es -> response d m st gs ys ->
  body es = body ys -> Announces fs n ->
  if no_body m st then body es = [] /\ body ys = []
  else length (body ys) = n /\ forall k, Announces gs k -> k = n.
Proof.
  intros F G Q A. destruct (no_body m st) eqn:N.
  - rewrite <- Q. split; eapply no_response_body; eauto.
  - pose proof (response_length _ _ _ _ _ _ F N A) as L.
    rewrite Q in L. split; [exact L|]. intros k B.
    rewrite <- L. symmetry. eapply response_length; eauto.
Qed.

(** Arbitrary finite chains of field-block fragments, with only the
    last continuation carrying END_HEADERS. *)
Section Blocks.
Context {A : Type} (decode : A -> bytes -> option (A * list field)) (verify : bool).
Definition more_frames i mids z :=
  map (More i false) mids ++ [More i true z].
Lemma assemble t n op a mids z u fs :
  decode t (a ++ concat mids ++ z) = Some (u,fs) ->
  run decode verify t (Some (Pending (S n) op a))
    (more_frames (S n) mids z) [(S n,Fields op fs)] u None.
Proof.
  revert a. induction mids as [|b mids IH]; intros a D.
  - eapply Consume with (x := Some (S n,Fields op fs)).
    + cbn [concat app] in D. rewrite final_fragment,D. reflexivity.
    + constructor.
  - cbn [more_frames map app]. eapply Consume with (x:=None).
    + cbn [step owner]. rewrite Nat.eqb_refl. reflexivity.
    + apply IH. cbn [concat] in D. now rewrite <- !app_assoc in *.
Qed.
Theorem finish_headers t n a mids z u fs :
  decode t (a ++ concat mids ++ z) = Some (u,fs) ->
  let i := S n in
  step decode verify t None (First i (Headers true) false a) =
    Advanced t (Some (Pending i (Headers true) a)) None /\
  run decode verify t None (First i (Headers true) false a :: more_frames i mids z)
      [(i,Fields (Headers true) fs)] u None /\
  project i [(i,Fields (Headers true) fs)] = [Head true fs].
Proof.
  intros D i. split; [reflexivity|]. split.
  - eapply Consume with (x:=None); [reflexivity|]. now apply assemble.
  - unfold project,for_stream. cbn [flat_map fst]. now rewrite Nat.eqb_refl.
Qed.
Theorem promise_block c facts enabled n parent_state id prior fs t u a mids z :
  P.send_promise c facts P.Server enabled (S n) parent_state id prior fs ->
  decode t (a ++ concat mids ++ z) = Some (u,fs) ->
  (exists m, valid c (Request m) fs /\ P.safe facts m /\ P.cacheable_method facts m) /\
  run decode verify t None
    (First (S n) (Promise id) false a :: more_frames (S n) mids z)
    [(S n,Fields (Promise id) fs)] u None /\
  (forall q, step decode verify t (Some q) (First (S n) (Promise id) false a) =
    ConnectionError ProtocolError).
Proof.
  intros (_&_&_&_&_&[M _]&_) D. split; [exact M|]. split.
  - eapply Consume with (x:=None); [reflexivity|]. now apply assemble.
  - intros q. reflexivity.
Qed.
Theorem direct_data c k fs t n fin padded pl d :
  valid c k fs -> pad_sender padded pl d ->
  (forall f, In f fs -> lower (fst f) <> s_transfer_encoding) /\
  step decode verify t None (Data (S n) fin padded pl) =
     Advanced t None (Some (S n,Payload fin d (length pl))) /\
  body (project (S n) [(S n,Payload fin d (length pl))]) = d.
Proof.
  intros V D. split.
  - intros f I E0. eapply (prohibited c k fs f I); [rewrite E0; unfold forbidden; cbn [In]; tauto|exact V].
  - split.
    + cbn [step]. now rewrite (sender_padding_ok verify padded pl d D).
    + rewrite project_data. change (d ++ [] = d). apply app_nil_r.
Qed.
End Blocks.

(** A pushed request has only its promised block. Neither endpoint
    can use the request direction of the promised stream. *)
Definition stream_op e :=
  match e with Head fin _ => S.Headers fin | Chunk fin _ => S.Data fin end.
Fixpoint events_from who dir s es :=
  match es with
  | [] => Some s
  | e :: tail =>
    match S.advance who s dir (stream_op e) with
    | None => None
    | Some next => events_from who dir next tail
    end
  end.
Theorem push_request_empty es :
  events_from HFH2Control.Client S.Local P.ReservedRemote es <> None <-> es = [].
Proof. destruct es as [|[fin fs|fin d] es]; cbn; intuition discriminate. Qed.
Theorem no_promised_extra e es :
  events_from HFH2Control.Server S.Remote P.ReservedLocal (e::es) = None /\
  events_from HFH2Control.Server S.Remote P.HalfRemote (e::es) = None /\
  events_from HFH2Control.Client S.Local P.HalfLocal (e::es) = None.
Proof. destruct e; repeat split; reflexivity. Qed.
Lemma finish_push c es :
  finish c ResponseTrailer es ->
  events_from HFH2Control.Server S.Local P.HalfRemote es = Some P.Closed /\
  events_from HFH2Control.Client S.Remote P.HalfLocal es = Some P.Closed.
Proof. intros F. induction F; auto. Qed.
Theorem push_response c m st fs es :
  response c m st fs es ->
  events_from HFH2Control.Server S.Local P.ReservedLocal es = Some P.Closed /\
  events_from HFH2Control.Client S.Remote P.ReservedRemote es = Some P.Closed.
Proof.
  intros (_&_&_&infos&fin&tail&->&I&L&_).
  assert (D : forall s t,
    (s = P.ReservedLocal \/ s = P.HalfRemote) ->
    (t = P.ReservedRemote \/ t = P.HalfLocal) ->
    events_from HFH2Control.Server S.Local s (infos ++ Head fin fs :: tail) = Some P.Closed /\
    events_from HFH2Control.Client S.Remote t (infos ++ Head fin fs :: tail) = Some P.Closed).
  { induction I as [|e rest (code&hdr&->&V&R) I IH]; intros s t [-> | ->] [-> | ->].
    all: try (apply (IH P.HalfRemote P.HalfLocal); auto).
    all: destruct fin; [cbn [closing] in L; subst tail; split; reflexivity|apply (finish_push _ _ L)]. }
  apply D; auto.
Qed.
Theorem promised_lifecycle c f id parent fs m st h es ok px :
  P.delivery c f id parent fs m st h es ok px ->
  parent <> id /\
  events_from HFH2Control.Server S.Local P.ReservedLocal (project id es) = Some P.Closed /\
  events_from HFH2Control.Client S.Remote P.ReservedRemote (project id es) = Some P.Closed.
Proof.
  intros D. split; [eapply P.separate_stream; eauto|].
  destruct D as (_&_&_&_&R&_). eapply push_response; eauto.
Qed.

(** The two traces start in Open because the request is unfinished.
    A final response never leaves a pending HTTP message before reset. *)
Lemma open_response c m st fs es :
  response c m st fs es ->
  events_from HFH2Control.Server S.Local P.Open es = Some P.HalfLocal /\
  events_from HFH2Control.Client S.Remote P.Open es = Some P.HalfRemote.
Proof.
  intros (_&_&_&infos&fin&tail&->&I&L&_).
  induction I as [|e rest (code&hdr&->&V&R) I IH]; [|exact IH].
  destruct fin; cbn [closing] in L.
  - subst tail; split; reflexivity.
  - change (events_from HFH2Control.Server S.Local P.Open tail = Some P.HalfLocal /\
            events_from HFH2Control.Client S.Remote P.Open tail = Some P.HalfRemote).
    induction L; auto.
Qed.
Definition answer := (nat * list field * list event)%type.
Definition full_independent (decide : list event -> list event -> answer) seen st fs es :=
  forall unseen, decide seen unseen = (st,fs,es).
Definition status_only (decide : list event -> list event -> answer) seen unseen :=
  fst (fst (decide seen unseen)).
Theorem independent_answer c m st fs es decide seen :
  response c m st fs es -> full_independent decide seen st fs es ->
  early c m st fs es (status_only decide) seen NoReset false False /\
  early c m st fs es (status_only decide) seen RstNoError false False /\
  forall r s, decide seen r = decide seen s.
Proof.
  intros R D. assert (I : independent (status_only decide) seen st).
  { intros r. unfold status_only. now rewrite D. }
  destruct (may_abort _ _ _ _ _ _ _ R I) as [A B].
  split; [exact B|]. split; [exact A|]. intros r s. now rewrite (D r),(D s).
Qed.
Inductive outbound := SendPart (e : event) | SendReset (reason : G.known).
Definition early_trace es signal :=
  map SendPart es ++ match signal with NoReset => [] | RstNoError => [SendReset G.NoError] end.
Theorem after_answer c m st fs es decide seen :
  response c m st fs es -> full_independent decide seen st fs es ->
  early c m st fs es (status_only decide) seen RstNoError false False /\
  early_trace es RstNoError = early_trace es NoReset ++ [SendReset G.NoError] /\
  exists a b,
    events_from HFH2Control.Server S.Local P.Open es = Some a /\
    events_from HFH2Control.Client S.Remote P.Open es = Some b /\
    S.advance HFH2Control.Server a S.Local S.Reset = Some P.Closed /\
    S.advance HFH2Control.Client b S.Remote S.Reset = Some P.Closed.
Proof.
  intros R D. destruct (open_response _ _ _ _ _ R) as [A B].
  split; [exact (proj1 (proj2 (independent_answer _ _ _ _ _ _ _ R D)))|].
  split; [unfold early_trace; now rewrite app_nil_r|].
  exists P.HalfLocal,P.HalfRemote. auto.
Qed.

Definition interim := [(B ":status",B "100")].
Lemma valid_continue : valid base (Response 100) interim.
Proof.
  valid_section interim (@nil field).
  exists (B "100"). split; [reflexivity|]. split; [apply matchb_spec; reflexivity|].
  split; [reflexivity|discriminate].
Qed.
Example continue_trailer :
  response base (B "POST") 200 ok
    [Head false interim;Head false ok;Chunk false (B "hi");Head true etag].
Proof.
  split; [exact valid_ok|]. split; [lia|]. split; [reflexivity|].
  exists [Head false interim],false,[Chunk false (B "hi");Head true etag].
  split; [reflexivity|]. split.
  - constructor; [|constructor]. exists 100,interim. split; [reflexivity|].
    split; [exact valid_continue|lia].
  - split; [apply Nonfinal,LastTrailer,valid_etag|].
    split; [unfold trailer_free; lia|].
    change (check_length ok [Chunk false (B "hi");Head true etag]).
    intros n [_ [_ F]]. inversion F; subst. reflexivity.
Qed.

(** DATA serialization preserves every application byte and introduces
    neither a transfer coding nor its per-chunk envelope. *)
Theorem data_sequence {A : Type} (decode : A -> bytes -> option (A * list field))
    verify t n parts :
  let i := S n in
  let frames := map (fun p => Data i (fst p) false (snd p)) parts in
  let items := map (fun p => (i,Payload (fst p) (snd p) (length (snd p)))) parts in
  run decode verify t None frames items t None /\
  body (project i items) = concat (map snd parts).
Proof.
  cbv zeta. induction parts as [|[fin d] parts [R B]].
  - split; [constructor|reflexivity].
  - cbn [map fst snd concat]. split.
    + eapply Consume with (x:=Some (S n,Payload fin d (length d))); [reflexivity|exact R].
    + rewrite project_data. cbn [body flat_map content]. now rewrite B.
Qed.

Theorem checked_uri c m u fs :
  valid c (Request m) fs -> X.projected X.H2 m u fs -> u_frag u = None ->
  http_uri_ok false u = true /\ parse_ref (print_ref u) = u /\
  exists a, field_values (B ":authority") fs = [a] /\
    target_authority (print_ref u) = u_auth u /\ host_port u = Some a.
Proof.
  intros V P0 F. pose proof (X.clean_uri _ _ _ _ P0) as H.
  assert (R : parse_ref (print_ref u) = u) by (apply parse_print; eapply http_uwf; eauto).
  split; [now apply http_uri_ok_iff|]. split; [exact R|].
  destruct (X.route_field _ _ _ _ P0) as (a&A&W).
  exists a. split; [exact W|]. split; [|exact A].
  rewrite (target_authority_uri false (print_ref u)) by now rewrite R. now rewrite R.
Qed.
Theorem translated_length c m u fs dest q es n tail :
  to_http1 c m u fs dest q -> request c m fs es -> Announces fs n ->
  req_body q = body es ->
  length (req_body q) = n /\ H1Ser.cl_ok (req_fields q) (req_body q) = true /\
  Req strict (H1Ser.ser q ++ tail) q tail (negb (persistent 1 (req_fields q))).
Proof.
  intros T0 R A B. destruct (request_line _ _ _ _ _ _ tail T0) as (_&_&W).
  destruct T0 as [_ [[D _] K]]. split.
  - rewrite B. exact (request_length _ _ _ _ _ (X.not_connect _ _ _ _ D) R A).
  - split; [unfold H1Ser.ser_ok in K; rewrite !andb_true_iff in K; tauto|exact W].
Qed.
Theorem path_choice c m u fs s sc :
  HttpUri false u -> generated c m u fs -> u_sch u = Some s -> scheme_of s = Some sc ->
  (field_values (B ":path") fs = [[x2a]] ->
    m = s_OPTIONS /\ u_path u = [] /\ u_qry u = None) /\
  (u_path u <> [] ->
   field_values (B ":path") fs = [u_path u ++ pre [x3f] (u_qry u)]).
Proof.
  intros URI ([V _]&N&z&Z&_&H) U0 F. assert (z = s) by congruence. subst z.
  rewrite F in H. unfold X.path_for,HFTargetUri.server_wide,SenderRules.path_query in H.
  destruct (path_rooted _ (hu_path _ _ URI)) as [D|(xs&D)]; rewrite D in H |- *.
  - split; [|contradiction]. destruct (u_qry u); cbn [is_nil] in H.
    + rewrite andb_false_r in H. cbn [app] in H. congruence.
    + destruct (bytes_eqb m s_OPTIONS) eqn:J; cbn [andb] in H; [apply bytes_eqb_eq in J; auto|cbn [app] in H; congruence].
  - cbn [is_nil] in H. rewrite andb_false_r in H.
    destruct (u_qry u) as [q|] eqn:Q; cbn [andb pre app] in H |- *; unfold SLASH in *; split; congruence.
Qed.

(** For external schemes, a normalizer must be faithful to the scheme's
    entity relation in both directions. A constant callback alone cannot
    discharge this contract for distinct entities. *)
Definition faithful {A : Type} (key : bytes -> A) (entity : bytes -> bytes -> Prop) :=
  forall x y, key x = key y <-> entity x y.
Theorem scheme_agreement {A : Type} (key : bytes -> A) entity a h :
  faithful key entity -> (consistent key (Some a) (Some h) <-> entity a h).
Proof. intros F. exact (F a h). Qed.
Theorem web_faithful sc :
  faithful (web_origin sc) (fun a h => HFOrigin.SameOrigin (uri_of sc a) (uri_of sc h)).
Proof. intros a h. apply authority_iff. Qed.

From FvHttp Require HFHpack.
Theorem single_promise p verify ctx n id last b t fs :
  HFHpack.decode p ctx b = Some (t,fs) ->
  (last = true ->
    step (HFHpack.decode p) verify ctx None (First (S n) (Promise id) last b) =
      Advanced t None (Some (S n,Fields (Promise id) fs))) /\
  (forall q, step (HFHpack.decode p) verify ctx (Some q)
    (First (S n) (Promise id) last b) = ConnectionError ProtocolError).
Proof.
  intros D. split; [intros ->; cbn [step block]; now rewrite D|intros q; reflexivity].
Qed.
Theorem pending_more p verify ctx n op b fragments :
  run (HFHpack.decode p) verify ctx None
    (First (S n) op false b :: map (More (S n) false) fragments)
    [] ctx (Some (Pending (S n) op (b ++ concat fragments))).
Proof.
  eapply Consume with (x:=None); [reflexivity|].
  revert b. induction fragments as [|f fragments IH]; intros b.
  - cbn [concat map]. rewrite app_nil_r. constructor.
  - cbn [map concat]. eapply Consume with (x:=None).
    + cbn [step owner]. rewrite Nat.eqb_refl. reflexivity.
    + rewrite app_assoc. apply IH.
Qed.
