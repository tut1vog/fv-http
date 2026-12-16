(** * Web application firewalls: what the rules see, what the back end runs

    A WAF in this model is an inspector.  It is not a parser of its own:
    both open-source WAFs modelled here inspect the request that the
    server they are embedded in has already parsed.

    - ModSecurity v3 (libmodsecurity 3.0.18) through the nginx connector
      (ModSecurity-nginx 1.0.5).  The connector hands libmodsecurity
      [r->unparsed_uri] and the method of the request line
      ([msc_process_uri]), every header nginx stored ([headers_in]), and
      the body nginx has read: [ngx_http_read_client_request_body] is
      called from the access phase, so the whole body is read, and
      de-chunked, before the content phase (proxy_pass) starts; the
      buffers are passed with [msc_append_request_body]
      ([ngx_http_modsecurity_access.c]).
    - Coraza 3.8.1 as a Go [net/http] middleware ([coraza/http],
      [coraza-caddy] 2.7.0): [processRequest] passes [req.Method],
      [req.URL.String()], [req.Header], [req.Host] and the values of
      [req.TransferEncoding], then reads the body that [net/http] has
      de-framed ([tx.ReadRequestBodyFrom(req.Body)]) before calling the
      next handler.

    So for an in-line WAF the bytes are cut into requests once, by its
    host's parser, and the question "does the WAF see what the back end
    runs" becomes two questions:

    - Framing: does the back end take, from the bytes the host forwards,
      exactly the requests the host parsed?  That is the pair theorem of
      the host (front end) and the back end ([ReqFwd.be_stream_prefix],
      [ReqFwdDev.be_stream_prefix_on]), already proved for nginx in front
      of nginx, HAProxy and every RFC profile.
    - Coverage: did the WAF look at the whole of each request it let
      through?  Here the one WAF-specific decision is the request body
      limit ([SecRequestBodyLimit], [SecRequestBodyLimitAction]).

    Definitions:
    - [insp]: what the rules see of one request (method, target, fields,
      the part of the content inspected); [iview] its method, target and
      inspected content.
    - [waf_cfg], [waf_body]: body access, limit and limit action; both
      implementations as instances ([modsec_cfg], [coraza_cfg]), with
      their one difference: libmodsecurity refuses a body longer than the
      limit ([limit < len + current_size], [transaction.cc]), Coraza a body
      as long as the limit ([requestBodyBuffer.length == RequestBodyLimit]
      after [io.CopyN], [transaction.go]).
    - [waf_front F c rules]: one forwarded request [w] of front-end class
      [F], with the inspection [i] made of the same parse, that the rules
      let through.

    Results:
    - [waf_no_bypass]: for any front-end class on which the back end is
      faithful, any rules, and a configuration that inspects the whole
      body ([full]; [full_reject]: body access on and action Reject), the
      requests the back end runs are, position by position, the requests
      the rules inspected and let through: same method, same target, same
      content, and never one more.  [waf_exec_allowed]: so every request
      the back end runs passed the rules.
    - Instances, ModSecurity in nginx: [msn_no_bypass_ngx],
      [msn_no_bypass_hap], [msn_no_bypass_rfc], [msn_no_bypass_h2_ngx],
      [msn_no_bypass_h2_hap], [msn_no_bypass_h3_ngx],
      [msn_no_bypass_cl0] (a CL.0 back end, under [BodyDev]'s side
      condition).
    - In-process (the WAF and the application share one parse, as with
      Coraza's [WrapHandler]): [coraza_app_body] (the handler reads the
      inspected part, then the rest, so the whole body),
      [inproc_no_bypass] (with a [full] configuration the application runs
      the content the rules inspected), [inproc_partial_bypass].
    - Bypasses, each computed on the models, each with a rule that the
      run request would fail:
      [partial_bypass] (ProcessPartial, both WAFs: the content past the
      limit runs uninspected; no parser disagreement needed),
      [msn_set_cl_bypass] ([proxy_set_header Content-Length 0], keep-alive
      upstream), [msn_cl0_bypass] (a CL.0 back end),
      [msn_uri_var_bypass] ([$uri] in [proxy_pass]: the rules see the
      encoded target, the back end runs a second request),
      [msn_ws_101_bypass] (the tunnel after an unexpected 101 is never
      inspected).  Each is a smuggling witness already in the repository
      ([NgxNgx], [BodyDev]): a pair that smuggles is a WAF that is
      bypassed, whatever the rules.
    - [coraza_rejects_at_limit]: the limit boundary differs by one byte
      between the two WAFs (not a bypass: Coraza refuses more).

    Scope: HTTP/1.1 to the back end; rule engine On (in DetectionOnly
    nothing is refused and every request is let through); what the rules
    do with the parts they see (transformations, CRS paranoia levels) is
    left abstract: [rules] is any predicate.  Coraza's host (Go
    [net/http] and its reverse proxy) is a front-end class parameter here,
    to be instantiated by the Go [net/http] model; ModSecurity v2 on
    Apache httpd likewise by the httpd model. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser FwdSer ReqFwd Pair ReqFwdDev BodyDev.
From FvHttp Require NgxReq NgxTomcat NgxNgx NgxH2Pair Kettle Tunnel Expect EnvoyPair ApacheReq ApachePair GoReq GoPair.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** What the rules see *)

Record insp := mkInsp {
  in_m : bytes;
  in_t : bytes;
  in_fs : list field;
  in_body : bytes;
}.

Definition iview (i : insp) : bytes * bytes * bytes := (in_m i, in_t i, in_body i).

(** ** The body limit *)

Inductive limit_action := LReject | LPartial.

(** [wc_at_limit]: whether a body exactly as long as the limit is over
    it (Coraza) or not (libmodsecurity). *)
Record waf_cfg := mkWaf {
  wc_access : bool;
  wc_limit : N;
  wc_action : limit_action;
  wc_at_limit : bool;
}.

(** libmodsecurity: [if (limit > 0 && limit < len + current_size)];
    Coraza: [length + writingBytes >= RequestBodyLimit], and after
    [io.CopyN(.., RequestBodyLimit - length)] a full buffer. *)
Definition over (c : waf_cfg) (n : nat) : bool :=
  if wc_at_limit c then (wc_limit c <=? N.of_nat n)%N
  else ((0 <? wc_limit c) && (wc_limit c <? N.of_nat n))%N.

(** The part of a content of length [n] the rules see, or [None] when the
    WAF refuses the request for its length (403 from libmodsecurity, 413
    from Coraza).  With body access off the rules see no content; with
    ProcessPartial they see the first [limit] bytes (libmodsecurity
    writes [spaceLeft] bytes and returns 0, the connector stops passing
    buffers; Coraza copies [RequestBodyLimit - length] bytes). *)
Definition waf_body (c : waf_cfg) (b : bytes) : option bytes :=
  if negb (wc_access c) then Some []
  else if over c (length b) then
    match wc_action c with
    | LReject => None
    | LPartial => Some (firstn (N.to_nat (wc_limit c)) b)
    end
  else Some b.

(** libmodsecurity: [SecRequestBodyAccess] unset counts as On
    ([requestBodyAccess]), [SecRequestBodyLimit] unset is 134217728
    ([kRequestBodyDefaultLimit]), the action unset is Reject
    ([bodyLimitAction]).  Coraza: body access Off, 134217728, Reject
    ([NewWAF] in [waf.go]); [coraza.conf-recommended]: On, 13107200,
    Reject. *)
Definition modsec_cfg (lim : N) (a : limit_action) : waf_cfg := mkWaf true lim a false.
Definition coraza_cfg (lim : N) (a : limit_action) : waf_cfg := mkWaf true lim a true.
Definition modsec_default : waf_cfg := modsec_cfg 134217728%N LReject.
Definition coraza_default : waf_cfg := mkWaf false 134217728%N LReject true.
Definition coraza_recommended : waf_cfg := coraza_cfg 13107200%N LReject.

(** A configuration inspects the whole content of every request it lets
    through. *)
Definition full (c : waf_cfg) : Prop :=
  forall b ib, waf_body c b = Some ib -> ib = b.

Theorem full_reject c : wc_access c = true -> wc_action c = LReject -> full c.
Proof.
  intros Ha Hr b ib. unfold waf_body. rewrite Ha. cbn [negb].
  destruct (over c (length b)); [rewrite Hr; discriminate|congruence].
Qed.

Corollary full_modsec lim : full (modsec_cfg lim LReject).
Proof. apply full_reject; reflexivity. Qed.

Corollary full_coraza lim : full (coraza_cfg lim LReject).
Proof. apply full_reject; reflexivity. Qed.

(** Body access off, or ProcessPartial, is not [full]: there is a content
    the WAF lets through and does not see whole. *)
Theorem not_full_off lim a al : ~ full (mkWaf false lim a al).
Proof.
  intros H. specialize (H [x00] [] eq_refl). discriminate.
Qed.

Theorem not_full_partial c : wc_access c = true -> wc_action c = LPartial -> (0 < wc_limit c)%N ->
  ~ full c.
Proof.
  intros Ha Hp Hl H. set (n := N.to_nat (wc_limit c)). set (b := repeat x00 (S n)).
  assert (Hn : N.of_nat (length b) = (wc_limit c + 1)%N).
  { unfold b, n. rewrite repeat_length. lia. }
  assert (Ho : over c (length b) = true).
  { unfold over. rewrite Hn.
    destruct (wc_at_limit c); [apply N.leb_le; lia|].
    apply andb_true_iff. split; apply N.ltb_lt; lia. }
  assert (E : waf_body c b = Some (firstn n b)).
  { unfold waf_body. rewrite Ha, Ho, Hp. reflexivity. }
  apply H in E. apply (f_equal (@length _)) in E.
  rewrite length_firstn in E. unfold b in E. rewrite repeat_length in E. lia.
Qed.

(** The two limits differ by one byte. *)
Theorem coraza_rejects_at_limit :
  waf_body (coraza_cfg 4%N LReject) (repeat x61 4) = None /\
  waf_body (modsec_cfg 4%N LReject) (repeat x61 4) = Some (repeat x61 4) /\
  waf_body (modsec_cfg 4%N LReject) (repeat x61 5) = None.
Proof. repeat split. Qed.

(** ** A WAF in a front end

    One forwarded request [w] (the bytes the front end writes to the back
    end are [qw_bytes w]) together with the inspection [i] of the same
    parse: the rules saw the method and target the front end forwards and
    the part [waf_body] keeps of the content it forwards, and let the
    request through.  Requests the rules refuse are not forwarded and do
    not appear.  The inspected fields are left free: they are the
    client's fields, which the front end rewrites ([Pair.ngx_req_hidden],
    [proxy_set_header]) and no theorem below depends on. *)
Definition waf_front (F : qwrite -> Prop) (c : waf_cfg) (rules : insp -> bool)
  (iw : insp * qwrite) : Prop :=
  F (snd iw) /\ in_m (fst iw) = qw_m (snd iw) /\ in_t (fst iw) = qw_t (snd iw) /\
  waf_body c (qw_body (snd iw)) = Some (in_body (fst iw)) /\ rules (fst iw) = true.

Lemma waf_front_view F c rules iw : full c -> waf_front F c rules iw ->
  iview (fst iw) = qw_view (snd iw).
Proof.
  intros Hc (_ & Hm & Ht & Hb & _). apply Hc in Hb.
  unfold iview, qw_view. rewrite Hm, Ht, Hb. reflexivity.
Qed.

Lemma views_firstn F c rules k : forall iws, full c -> Forall (waf_front F c rules) iws ->
  map qw_view (firstn k (map snd iws)) = map iview (firstn k (map fst iws)).
Proof.
  induction k as [|k IH]; intros iws Hc H; [reflexivity|].
  destruct iws as [|iw iws]; [reflexivity|]. inversion H as [|? ? Hw Hws]; subst.
  cbn [map firstn]. rewrite (waf_front_view F c rules iw Hc Hw), (IH iws Hc Hws). reflexivity.
Qed.

Lemma rules_firstn F c rules k : forall iws, Forall (waf_front F c rules) iws ->
  Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof.
  induction k as [|k IH]; intros iws H; [constructor|].
  destruct iws as [|iw iws]; [constructor|]. inversion H as [|? ? Hw Hws]; subst.
  cbn [map firstn]. constructor; [exact (proj2 (proj2 (proj2 (proj2 Hw))))|exact (IH iws Hws)].
Qed.

(** **** No bypass

    Whatever the rules, if the back end is faithful on the front end's
    writes and the WAF inspects whole contents, the back end runs a
    prefix of the inspected-and-allowed requests, position by position,
    and nothing else. *)
Theorem waf_no_bypass (F P : qwrite -> Prop) be c rules fuel iws :
  (forall w, F w -> P w) -> faithful_on P be -> full c ->
  Forall (waf_front F c rules) iws ->
  exists k, k <= length iws /\
    be_stream be fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof.
  intros HFP Hf Hc H.
  assert (Hp : Forall P (map snd iws)).
  { apply Forall_map. eapply Forall_impl; [|exact H]. intros iw (Hw & _). apply HFP, Hw. }
  destruct (be_stream_prefix_on P be fuel (map snd iws) Hf Hp) as (k & Hk & Hs).
  rewrite length_map in Hk. exists k. split; [exact Hk|]. split.
  - rewrite Hs. exact (views_firstn F c rules k iws Hc H).
  - exact (rules_firstn F c rules k iws H).
Qed.

(** Read the other way: each request the back end runs is one the rules
    inspected, whole, and let through. *)
Corollary waf_exec_allowed (F P : qwrite -> Prop) be c rules fuel iws :
  (forall w, F w -> P w) -> faithful_on P be -> full c ->
  Forall (waf_front F c rules) iws ->
  Forall (fun v => exists i, In i (map fst iws) /\ rules i = true /\ iview i = v)
         (be_stream be fuel (qstream (map snd iws))).
Proof.
  intros HFP Hf Hc H.
  destruct (waf_no_bypass F P be c rules fuel iws HFP Hf Hc H) as (k & _ & Hs & Hr).
  rewrite Hs. apply Forall_map. apply Forall_forall. intros i Hi.
  exists i. split; [rewrite <- (firstn_skipn k (map fst iws)); apply in_or_app; left; exact Hi|]. split; [|reflexivity].
  rewrite Forall_forall in Hr. exact (Hr i Hi).
Qed.

(** ** ModSecurity in nginx

    The front-end classes are nginx's forwarding models: [NgxNgx.ngx_front_x]
    (any [proxy_set_header] that is not a framing header, default,
    keep-alive and WebSocket configurations, CTL octets in values, opaque
    targets), [Pair.ngx_front] (strict), and the HTTP/2 and HTTP/3
    front ends of [NgxH2Pair].  The connector reads the body in the access
    phase, before the proxy module runs, so with [proxy_request_buffering
    off] as well the forwarded body is the one inspected; [ngx_fwd]'s
    [buffering] flag only chooses the framing on the upstream side.  The
    target is [r->unparsed_uri], which [proxy_pass] without a URI part
    forwards as it is: the [ngx_fwd] model. *)

Theorem msn_no_bypass_ngx lim c rules fuel iws : full c ->
  Forall (waf_front NgxNgx.ngx_front_x c rules) iws ->
  exists k, k <= length iws /\
    be_stream (be_ngx lim) fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof. apply waf_no_bypass with (P := NgxNgx.ngx_front_x); [auto|apply NgxNgx.faithful_x]. Qed.

Theorem msn_no_bypass_hap c rules fuel iws : full c ->
  Forall (waf_front NgxNgx.ngx_front_x c rules) iws ->
  exists k, k <= length iws /\
    be_stream be_hap fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof. apply waf_no_bypass with (P := qw_ok_dev); [exact NgxNgx.ngx_front_x_ok|exact faithful_dev_hap]. Qed.

Lemma faithful_spec_on q : faithful_on qw_ok (be_spec q).
Proof. exact (faithful_spec q). Qed.

Theorem msn_no_bypass_rfc q c rules fuel iws : full c ->
  Forall (waf_front ngx_front c rules) iws ->
  exists k, k <= length iws /\
    be_stream (be_spec q) fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof. apply waf_no_bypass with (P := qw_ok); [exact ngx_front_ok|exact (faithful_spec_on q)]. Qed.

(** HTTP/2 and HTTP/3 clients: nginx's downgrade is in [qw_ok_ws]. *)
Theorem msn_no_bypass_h2_ngx lim c rules fuel iws : full c ->
  Forall (waf_front NgxH2Pair.ngx_h2_front c rules) iws ->
  exists k, k <= length iws /\
    be_stream (be_ngx lim) fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof.
  apply waf_no_bypass with (P := NgxH2Pair.qw_ok_ws);
    [exact NgxH2Pair.ngx_h2_front_ws|exact (NgxH2Pair.faithful_ws_ngx lim)].
Qed.

Theorem msn_no_bypass_h2_hap c rules fuel iws : full c ->
  Forall (waf_front NgxH2Pair.ngx_h2_front c rules) iws ->
  exists k, k <= length iws /\
    be_stream be_hap fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof.
  apply waf_no_bypass with (P := NgxH2Pair.qw_ok_ws);
    [exact NgxH2Pair.ngx_h2_front_ws|exact NgxH2Pair.faithful_ws_hap].
Qed.

Theorem msn_no_bypass_h3_ngx lim c rules fuel iws : full c ->
  Forall (waf_front NgxH2Pair.ngx_h3_front c rules) iws ->
  exists k, k <= length iws /\
    be_stream (be_ngx lim) fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof.
  apply waf_no_bypass with (P := NgxH2Pair.qw_ok_ws);
    [exact NgxH2Pair.ngx_h3_front_ws|exact (NgxH2Pair.faithful_ws_ngx lim)].
Qed.

(** A back end with a CL.0 deviation [d], under [BodyDev]'s side
    condition: the deviation does not fire on a request with content. *)
Theorem msn_no_bypass_cl0 d q c rules fuel iws : full c ->
  Forall (waf_front (fun w => ngx_front_ctl w /\ (bd_skip d (qw_m w) (qw_t w) = false \/ qw_body w = []))
            c rules) iws ->
  exists k, k <= length iws /\
    be_stream (be_xspec d q) fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof.
  apply waf_no_bypass with (P := qw_xok d); [|exact (faithful_xspec d q)].
  intros w [Hw Hd]. split; [exact (ngx_front_ctl_ok w Hw)|exact Hd].
Qed.

(** ** In process

    Coraza's [WrapHandler] (and the Caddy module) replaces [req.Body] by
    [io.MultiReader(rbr, req.Body)]: the inspected part, then what is left
    of the original body.  The handler reads the whole content, whatever
    the configuration.  (With body access off [req.Body] is not
    replaced.) *)
Definition coraza_app_body (c : waf_cfg) (b : bytes) : option bytes :=
  match waf_body c b with
  | Some ib => Some (if wc_access c then ib ++ skipn (length ib) b else b)
  | None => None
  end.

Theorem coraza_app_body_whole c b ib : coraza_app_body c b = Some ib -> ib = b.
Proof.
  unfold coraza_app_body, waf_body.
  destruct (wc_access c) eqn:Ea; cbn [negb]; [|congruence].
  destruct (over c (length b)); [destruct (wc_action c)|]; try discriminate;
    intros H; injection H as <-.
  - rewrite length_firstn. destruct (Nat.le_ge_cases (N.to_nat (wc_limit c)) (length b)) as [Hl|Hl].
    + rewrite Nat.min_l by exact Hl. apply firstn_skipn.
    + rewrite Nat.min_r by exact Hl. rewrite firstn_all2 by exact Hl. rewrite skipn_all. apply app_nil_r.
  - rewrite skipn_all. apply app_nil_r.
Qed.

(** One parse, one inspection, one run: the application runs the whole
    content of every request the WAF lets through, so it runs what the
    rules inspected when the configuration is [full]. *)
Theorem inproc_exec c b ib : waf_body c b = Some ib -> coraza_app_body c b = Some b.
Proof.
  intros H. destruct (coraza_app_body c b) as [ab|] eqn:E.
  - rewrite (coraza_app_body_whole c b ab E). reflexivity.
  - unfold coraza_app_body in E. rewrite H in E. discriminate.
Qed.

Corollary inproc_no_bypass c b ib : full c -> waf_body c b = Some ib -> coraza_app_body c b = Some ib.
Proof. intros Hc H. rewrite (inproc_exec c b ib H). f_equal. symmetry. exact (Hc b ib H). Qed.

(** ** Bypasses *)

(** Substring test, for rules that look for a pattern. *)
Fixpoint prefixb (p s : bytes) : bool :=
  match p, s with
  | [], _ => true
  | a :: p', b :: s' => Byte.eqb a b && prefixb p' s'
  | _ :: _, [] => false
  end.

Fixpoint infixb (p s : bytes) : bool :=
  prefixb p s || match s with [] => false | _ :: s' => infixb p s' end.

(** A rule on the content, and a rule on the target. *)
Definition no_evil (i : insp) : bool := negb (infixb (s2b "evil") (in_body i)).
Definition not_path (pth : bytes) (i : insp) : bool := negb (bytes_eqb (in_t i) pth).

(** **** ProcessPartial

    A POST whose content is "aaaaevil", a limit of 4 bytes.  Both WAFs
    inspect "aaaa" and let it through; nginx forwards the whole content
    and the back end runs it.  No parser disagrees with another: the
    bypass is in the coverage alone. *)
Definition hb_a : field := (s2b "Host", s2b "a").
Definition pp_body : bytes := s2b "aaaaevil".
Definition pp_write : qwrite := ngx_fwd ph true one_chunk (s2b "POST") (s2b "/x") [hb_a] false pp_body.
Definition pp_insp : insp := mkInsp (s2b "POST") (s2b "/x") [hb_a] (s2b "aaaa").

Theorem partial_bypass :
  (forall c, c = modsec_cfg 4%N LPartial \/ c = coraza_cfg 4%N LPartial ->
     waf_front NgxNgx.ngx_front_x c no_evil (pp_insp, pp_write)) /\
  be_stream (be_ngx NgxReq.lim0) 3 (qw_bytes pp_write) = [(s2b "POST", s2b "/x", pp_body)] /\
  be_stream be_hap 3 (qw_bytes pp_write) = [(s2b "POST", s2b "/x", pp_body)] /\
  be_stream (be_spec strict) 3 (qw_bytes pp_write) = [(s2b "POST", s2b "/x", pp_body)] /\
  (forall fs, no_evil (mkInsp (s2b "POST") (s2b "/x") fs pp_body) = false).
Proof.
  split; [|split; [|split; [|split]]].
  - intros c Hc. split; [|split; [|split; [|split]]].
    + apply NgxNgx.ngx_front_x_wider.
      exists ph, true, one_chunk, (s2b "POST"), (s2b "/x"), [hb_a], false, pp_body.
      split; [reflexivity|]. split; [vm_compute; reflexivity|cbn; discriminate].
    + reflexivity.
    + reflexivity.
    + destruct Hc as [->| ->]; vm_compute; reflexivity.
    + vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - intros fs. vm_compute. reflexivity.
Qed.

(** The same in process: Coraza's handler reads "aaaaevil", the rules
    saw "aaaa". *)
Theorem inproc_partial_bypass :
  waf_body (coraza_cfg 4%N LPartial) pp_body = Some (s2b "aaaa") /\
  coraza_app_body (coraza_cfg 4%N LPartial) pp_body = Some pp_body /\
  no_evil (mkInsp (s2b "POST") (s2b "/x") [] (s2b "aaaa")) = true /\
  no_evil (mkInsp (s2b "POST") (s2b "/x") [] pp_body) = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** With Reject the same request is refused by both, so it is in no
    [waf_front]. *)
Theorem partial_rejected :
  waf_body (modsec_cfg 4%N LReject) pp_body = None /\ waf_body (coraza_cfg 4%N LReject) pp_body = None.
Proof. split; vm_compute; reflexivity. Qed.

(** **** A smuggling pair is a WAF bypass

    Each witness below is a request the rules inspected and let through
    (the WAF inspects whole contents: [modsec_default]), after which the
    back end runs a request the rules never saw as a request, and that a
    rule on its target refuses. *)

(** [proxy_set_header Content-Length 0], keep-alive upstream
    ([NgxNgx.ngx_ngx_set_cl_smuggles]): the content "GET /admin ..." is
    inspected as content of POST /p. *)
Definition setcl_insp : insp := mkInsp (s2b "POST") (s2b "/p") [] NgxNgx.admin.

Theorem msn_set_cl_bypass :
  waf_front (fun _ => True) modsec_default (not_path (s2b "/admin")) (setcl_insp, NgxNgx.cl0_ka) /\
  be_stream (be_ngx NgxReq.lim0) 3 (qw_bytes NgxNgx.cl0_ka) =
    [(s2b "POST", s2b "/p", []); (s2b "GET", s2b "/admin", [])] /\
  (forall fs b, not_path (s2b "/admin") (mkInsp (s2b "GET") (s2b "/admin") fs b) = false).
Proof.
  split; [|split].
  - split; [exact I|]. repeat split; vm_compute; reflexivity.
  - vm_compute. reflexivity.
  - intros fs b. reflexivity.
Qed.

(** A CL.0 back end behind nginx with ModSecurity
    ([BodyDev.cl0_backend_smuggles]): the rules inspect POST /x whose
    content is "GET /evil ..."; the back end runs GET /evil. *)
Theorem msn_cl0_bypass :
  exists w i, waf_front ngx_front modsec_default (not_path (s2b "/evil")) (i, w) /\
    be_stream (be_xspec cl0_all strict) 3 (qstream [w]) =
      [(s2b "POST", s2b "/x", []); (s2b "GET", s2b "/evil", [])] /\
    (forall fs b, not_path (s2b "/evil") (mkInsp (s2b "GET") (s2b "/evil") fs b) = false).
Proof.
  destruct cl0_backend_smuggles as (w & Hf & Hv & Hs).
  unfold qw_view in Hv. injection Hv as Hm Ht Hb.
  exists w, (mkInsp (s2b "POST") (s2b "/x") [] Kettle.w_prefix). split; [|split; [exact Hs|reflexivity]].
  split; [exact Hf|]. cbn [fst snd in_m in_t in_body]. rewrite Hm, Ht, Hb.
  repeat split; vm_compute; reflexivity.
Qed.

(** [proxy_pass http://b$uri] ([NgxNgx.ngx_ngx_uri_var_smuggles]): the
    rules see [r->unparsed_uri], still percent-encoded; nginx forwards
    the decoded path, which carries CR LF, and the back end runs GET
    /admin. *)
Definition uri_insp : insp := mkInsp (s2b "GET") NgxNgx.uri_t [] [].

Theorem msn_uri_var_bypass :
  match NgxReq.ngx_req NgxReq.lim0 NgxNgx.uri_req with
  | NgxReq.NAccept m t _ _ b _ _ => Some (m, t, b) | _ => None end =
    Some (in_m uri_insp, in_t uri_insp, in_body uri_insp) /\
  not_path (s2b "/admin") uri_insp = true /\
  NgxNgx.rd1 (qw_bytes NgxNgx.uri_write) = [(s2b "GET", s2b "/a", []); (s2b "GET", s2b "/admin", [])].
Proof. split; [|split]; vm_compute; reflexivity. Qed.

(** Keep-alive configuration, an upstream that answers 101 to a request
    without [Upgrade] ([NgxNgx.ngx_ngx_ka_101_smuggles]): nginx tunnels
    the client's next bytes, which ModSecurity does not inspect (it sees
    HTTP requests only), and the back end runs them as GET /admin. *)
Definition ws_insp : insp := mkInsp (s2b "GET") (s2b "/s") [] [].

Theorem msn_ws_101_bypass :
  waf_front (fun _ => True) modsec_default (not_path (s2b "/admin")) (ws_insp, NgxNgx.st_ka) /\
  NgxNgx.rd1 (qw_bytes NgxNgx.st_ka ++ NgxNgx.admin) =
    [(s2b "GET", s2b "/s", []); (s2b "GET", s2b "/admin", [])].
Proof.
  split.
  - split; [exact I|]. repeat split; vm_compute; reflexivity.
  - vm_compute. reflexivity.
Qed.

(** ** Back ends that may close

    Some back ends may close the connection after a request instead of
    reading on ([Expect.faithful_close_on]: Apache httpd, Tomcat, Envoy).
    The same theorem, through [Expect.be_stream_prefix_close]. *)
Theorem waf_no_bypass_close (F P : qwrite -> Prop) be c rules fuel iws :
  (forall w, F w -> P w) -> Expect.faithful_close_on P be -> full c ->
  Forall (waf_front F c rules) iws ->
  exists k, k <= length iws /\
    be_stream be fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof.
  intros HFP Hf Hc H.
  assert (Hp : Forall P (map snd iws)).
  { apply Forall_map. eapply Forall_impl; [|exact H]. intros iw (Hw & _). apply HFP, Hw. }
  destruct (Expect.be_stream_prefix_close P be fuel (map snd iws) Hf Hp) as (k & Hk & Hs).
  rewrite length_map in Hk. exists k. split; [exact Hk|]. split.
  - rewrite Hs. exact (views_firstn F c rules k iws Hc H).
  - exact (rules_firstn F c rules k iws H).
Qed.

(** ModSecurity with nginx in front of Apache httpd 2.4.72
    ([ApacheReq.apache_be]); nginx's class is [NgxTomcat.ngx_front_vis]
    (visible-ASCII targets). *)
Theorem msn_no_bypass_ap be c rules fuel iws : ApacheReq.apache_be be -> full c ->
  Forall (waf_front NgxTomcat.ngx_front_vis c rules) iws ->
  exists k, k <= length iws /\
    be_stream be fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof.
  intros Hb. apply waf_no_bypass_close with (P := NgxTomcat.qw_ok_vis);
    [exact NgxTomcat.ngx_front_vis_ok|exact (ApacheReq.apache_faithful be Hb)].
Qed.

(** ** ModSecurity v2 in Apache httpd

    mod_security2 2.9.16 reads the whole body in its fixups hook
    ([hook_request_late] -> [read_request_body], before the handler, so
    before mod_proxy_http) and refuses a body longer than
    [SecRequestBodyLimit] with 413 under Reject ([apache2_io.c]:
    [reqbody_length + buflen > reqbody_limit]): the [modsec_cfg]
    semantics with [LReject].  Under ProcessPartial it stops after the
    bucket that crosses the limit, so the inspected prefix depends on
    the bucket split; only the [full] configurations are used here.

    The front-end class is httpd's [ApachePair.ap_front].  [waf_front]
    asks the inspected target to be the forwarded one: ModSecurity sees
    [r->unparsed_uri], mod_proxy_http forwards the target it
    canonicalized (or the one received, with [nocanon]), so these
    theorems speak of requests whose canonical form is the received
    target; [ApachePair.ap_crlf_target_smuggles] is what happens when the
    two differ and mod_proxy's own check is off. *)
Definition modsec2_cfg (lim : N) : waf_cfg := modsec_cfg lim LReject.

Theorem msa_no_bypass_ngx lim c rules fuel iws : full c ->
  Forall (waf_front ApachePair.ap_front c rules) iws ->
  exists k, k <= length iws /\
    be_stream (be_ngx lim) fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof.
  apply waf_no_bypass with (P := qw_ok_dev); [|exact (faithful_dev_ngx lim)].
  intros w Hw. exact (EnvoyPair.vis_dev _ (ApachePair.ap_front_ok _ Hw)).
Qed.

Theorem msa_no_bypass_hap c rules fuel iws : full c ->
  Forall (waf_front ApachePair.ap_front c rules) iws ->
  exists k, k <= length iws /\
    be_stream be_hap fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof.
  apply waf_no_bypass with (P := qw_ok_dev); [|exact faithful_dev_hap].
  intros w Hw. exact (EnvoyPair.vis_dev _ (ApachePair.ap_front_ok _ Hw)).
Qed.

Theorem msa_no_bypass_rfc q c rules fuel iws : full c ->
  Forall (waf_front ApachePair.ap_front c rules) iws ->
  exists k, k <= length iws /\
    be_stream (be_spec q) fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof.
  apply waf_no_bypass with (P := NgxTomcat.qw_ok_vis);
    [exact ApachePair.ap_front_ok|exact (EnvoyPair.faithful_vis_spec q)].
Qed.

Theorem msa_no_bypass_ap be c rules fuel iws : ApacheReq.apache_be be -> full c ->
  Forall (waf_front ApachePair.ap_front c rules) iws ->
  exists k, k <= length iws /\
    be_stream be fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof.
  intros Hb. apply waf_no_bypass_close with (P := NgxTomcat.qw_ok_vis);
    [exact ApachePair.ap_front_ok|exact (ApacheReq.apache_faithful be Hb)].
Qed.

Corollary full_modsec2 lim : full (modsec2_cfg lim).
Proof. apply full_modsec. Qed.

(** ** Coraza in Go [net/http]

    Coraza's host is Go's server and reverse proxy ([GoPair.go_front]:
    what [httputil.ReverseProxy] writes upstream).  Coraza reads the body
    before the next handler runs ([ReadRequestBodyFrom], then the
    [MultiReader]), so the forwarded body is the one inspected; with
    Reject it is whole ([full_coraza]).  [waf_front] asks the inspected
    target to be the forwarded one: Coraza sees [req.URL.String()], the
    proxy writes [URL.RequestURI()] (the path escaped again, the raw
    query), so these theorems speak of requests on which the two agree
    (an origin-form target that Go's escaping leaves as it is). *)
Theorem coraza_no_bypass_ngx lim c rules fuel iws : full c ->
  Forall (waf_front GoPair.go_front c rules) iws ->
  exists k, k <= length iws /\
    be_stream (be_ngx lim) fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof.
  apply waf_no_bypass with (P := qw_ok_dev); [|exact (faithful_dev_ngx lim)].
  intros w Hw. exact (EnvoyPair.vis_dev _ (GoPair.go_front_ok _ Hw)).
Qed.

Theorem coraza_no_bypass_hap c rules fuel iws : full c ->
  Forall (waf_front GoPair.go_front c rules) iws ->
  exists k, k <= length iws /\
    be_stream be_hap fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof.
  apply waf_no_bypass with (P := qw_ok_dev); [|exact faithful_dev_hap].
  intros w Hw. exact (EnvoyPair.vis_dev _ (GoPair.go_front_ok _ Hw)).
Qed.

Theorem coraza_no_bypass_rfc q c rules fuel iws : full c ->
  Forall (waf_front GoPair.go_front c rules) iws ->
  exists k, k <= length iws /\
    be_stream (be_spec q) fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof.
  apply waf_no_bypass with (P := NgxTomcat.qw_ok_vis);
    [exact GoPair.go_front_ok|exact (EnvoyPair.faithful_vis_spec q)].
Qed.

Theorem coraza_no_bypass_ap be c rules fuel iws : ApacheReq.apache_be be -> full c ->
  Forall (waf_front GoPair.go_front c rules) iws ->
  exists k, k <= length iws /\
    be_stream be fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof.
  intros Hb. apply waf_no_bypass_close with (P := NgxTomcat.qw_ok_vis);
    [exact GoPair.go_front_ok|exact (ApacheReq.apache_faithful be Hb)].
Qed.

Theorem coraza_no_bypass_go be c rules fuel iws : GoReq.go_be be -> full c ->
  Forall (waf_front GoPair.go_front c rules) iws ->
  exists k, k <= length iws /\
    be_stream be fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof.
  intros Hb. apply waf_no_bypass_close with (P := NgxTomcat.qw_ok_vis);
    [exact GoPair.go_front_ok|exact (GoReq.go_faithful be Hb)].
Qed.

(** A Go back end behind the two ModSecurity hosts. *)
Theorem msn_no_bypass_go be c rules fuel iws : GoReq.go_be be -> full c ->
  Forall (waf_front NgxTomcat.ngx_front_vis c rules) iws ->
  exists k, k <= length iws /\
    be_stream be fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof.
  intros Hb. apply waf_no_bypass_close with (P := NgxTomcat.qw_ok_vis);
    [exact NgxTomcat.ngx_front_vis_ok|exact (GoReq.go_faithful be Hb)].
Qed.

Theorem msa_no_bypass_go be c rules fuel iws : GoReq.go_be be -> full c ->
  Forall (waf_front ApachePair.ap_front c rules) iws ->
  exists k, k <= length iws /\
    be_stream be fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
Proof.
  intros Hb. apply waf_no_bypass_close with (P := NgxTomcat.qw_ok_vis);
    [exact ApachePair.ap_front_ok|exact (GoReq.go_faithful be Hb)].
Qed.

