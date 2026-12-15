(** * The browser as an HTTP/1.1 client: client-side desync

    James Kettle's client-side desync (2022, "Browser-Powered Desync
    Attacks") is a pair: a browser in front, a server behind.  The server
    answers a POST without reading the content its Content-Length
    announces and keeps the connection ([BodyDev]); the browser reuses
    the connection for its next request; the server reads the content as
    the start of that next request.  The attacker is a web page in the
    victim's browser: it chooses what [fetch] (or a form) may choose and
    nothing else.

    This file has the browser half and the pair theorems.

    - [fetch], [fetch_allowed]: what a page can make the browser send.
      From the Fetch standard and Chromium's [net::HttpUtil]: the method
      is a token and not CONNECT, TRACE or TRACK; in [no-cors] mode and
      for forms only GET, HEAD and POST and only CORS-safelisted fields
      (whose values have no CTL); GET and HEAD carry no content; no field
      named Host, Content-Length, Transfer-Encoding, Connection, ... (the
      forbidden request-header names, [forbidden_names], with the
      [proxy-]/[sec-] prefixes); field values carry no NUL, CR or LF.  The
      target comes from the URL serializer and is a valid origin-form.
      [Cors] mode fetches that need a preflight are included as if the
      preflight passed, which only makes the safety theorems stronger.
    - [br_write]: what the browser writes ([HttpNetworkTransaction::
      BuildRequestHeaders], [HttpStreamParser::SendRequest] in Chromium):
      the request line with HTTP/1.1, Host, [Connection: keep-alive],
      Content-Length when there is content or the method is POST or PUT
      ("0" for an empty POST), then the browser's own fields and the
      page's.  The page never touches the framing ([br_write_framing]).
    - [br_write_ok]: every write is one [ReqFwd.qser] can produce, CTL in
      field values allowed ([qw_ok_ctl]); without the [Cors] mode the
      strict [qw_ok] holds ([br_write_ok_simple]).
    - Pair theorems: [pair_browser_on] for any back end faithful on the
      browser's writes, with instances for every RFC profile (so also
      [node_profile], [TomcatProfile.tomcat_profile],
      [EnvoyProfile.envoy_profile]), nginx, HAProxy, Node.js ([be_node]),
      the Tomcat back-end class and the early answer that closes
      ([Expect.be_eclose]).  No client-side desync against any of them.
    - [pair_browser_xspec]: a CL.0 back end ([BodyDev]) is safe for every
      page whose fetches with content avoid the method/target where the
      deviation fires; [browser_get_only_safe]: a back end that skips the
      content of some methods but not of POST is safe against every
      [no-cors] or form attacker.
    - Witnesses: [csd_smuggles] (a [no-cors] POST to a path the server
      answers without reading the content smuggles [GET /evil]);
      [csd_hijack] (the victim's next navigation on the same connection
      is read as the attacker's request, so the victim gets its answer).
    - Connection reuse, from source: [chrome_reuse]
      ([HttpStreamParser::CanReuseConnection], [HttpResponseHeaders::
      IsKeepAlive]) and [firefox_reuse] ([nsHttpConnection::
      OnHeadersAvailable], [nsHttpTransaction::HandleContentStart],
      [nsHttpConnection::CanReuse]).  [csd_needs_reuse]: without reuse
      the server reads nothing but the attacker's own bytes on that
      connection.  [chrome_extra_no_reuse]: Chromium drops a connection
      that has bytes after the response; [incomplete_leftover_waits] and
      [complete_leftover_answered] say why published payloads leave the
      smuggled request incomplete.  [reuse_disagree]: the two browsers
      read [Connection: keep-alive, close] differently.

    Confidence.  The request writer and the attacker's capabilities come
    from standards text and Chromium source; the reuse policy is read off
    Chromium (main) and Firefox (main) source and has no standard behind
    it.  Timing (whether the server's next answer is already in the
    browser's buffer when it finishes a response) is an input to the
    reuse functions, not modelled.  The browsers' response parsers are not
    modelled: the reuse functions take the response's view (status,
    version, Connection tokens, whether its end can be found).  See
    [docs/browser-client.md]. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Main Stream Ambiguity
  H1Ser FwdSer ReqFwd Pair Kettle ReqFwdDev BodyDev Expect.
From FvHttp Require PingoraFwd NgxTomcat TomcatProfile.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** What a page can ask for *)

Inductive mode := NoCors | Cors | Form.

Record fetch := mkFetch {
  f_mode : mode;
  f_method : bytes;
  f_target : bytes;
  f_hdrs : list field;   (** the fields the page sets *)
  f_body : bytes;
}.

Definition m_GET : bytes := s2b "GET".
Definition m_HEAD : bytes := s2b "HEAD".
Definition m_POST : bytes := s2b "POST".
Definition m_PUT : bytes := s2b "PUT".

Definition in_names (n : bytes) (ns : list bytes) : bool := existsb (bytes_eqb (lower n)) ns.

(** Fetch: the forbidden methods, compared case-insensitively. *)
Definition forbidden_methods : list bytes := [s2b "connect"; s2b "trace"; s2b "track"].

(** Chromium [kForbiddenHeaderFields] (net/http/http_util.cc), which is
    the Fetch standard's list. *)
Definition forbidden_names : list bytes :=
  map s2b ["accept-charset"; "accept-encoding"; "access-control-request-headers";
    "access-control-request-method"; "connection"; "content-length"; "cookie";
    "cookie2"; "date"; "dnt"; "expect"; "host"; "keep-alive"; "origin"; "referer";
    "set-cookie"; "te"; "trailer"; "transfer-encoding"; "upgrade"; "user-agent"; "via"].

Definition has_prefix (p u : bytes) : bool := bytes_eqb (firstn (length p) u) p.

Definition name_allowed (n : bytes) : bool :=
  negb (in_names n forbidden_names) &&
  negb (has_prefix (s2b "proxy-") (lower n)) && negb (has_prefix (s2b "sec-") (lower n)).

(** The CORS-safelisted request-header names; their values have no CTL
    other than HTAB, so they are strict field values. *)
Definition safelisted : list bytes :=
  map s2b ["accept"; "accept-language"; "content-language"; "content-type"].

Definition simple_method (m : bytes) : bool :=
  bytes_eqb m m_GET || bytes_eqb m m_HEAD || bytes_eqb m m_POST.

Definition bodyless_method (m : bytes) : bool := bytes_eqb m m_GET || bytes_eqb m m_HEAD.

Definition fetch_allowed (f : fetch) : bool :=
  let m := f_method f in
  matchb method_r m && negb (in_names m forbidden_methods) &&
  matchb request_target (f_target f) && target_ok strict m (f_target f) &&
  forallb (fun h => name_allowed (fst h)) (f_hdrs f) &&
  (negb (bodyless_method m) || is_nil (f_body f)) &&
  match f_mode f with
  | NoCors => simple_method m && forallb field_ok (f_hdrs f) &&
              forallb (fun h => in_names (fst h) safelisted) (f_hdrs f)
  | Form => (bytes_eqb m m_GET || bytes_eqb m m_POST) && is_nil_list (f_hdrs f)
  | Cors => forallb field_ok_ctl (f_hdrs f)
  end.

(** ** What the browser writes *)

Definition conn_ka : field := (s2b "Connection", s2b "keep-alive").

Definition br_cl (f : fetch) : list field :=
  if negb (is_nil (f_body f)) || bytes_eqb (f_method f) m_POST || bytes_eqb (f_method f) m_PUT
  then [cl_hdr (length (f_body f))] else [].

(** [ua]: the browser's own fields (User-Agent, Accept, Cookie, Origin,
    Referer, the Sec-Fetch fields): anything valid that is not a framing field. *)
Definition ua_ok (ua : list field) : bool :=
  forallb field_ok ua &&
  forallb (fun f => negb (in_names (fst f) NgxTomcat.framing_names)) ua.

Definition host_ok_v (hostv : bytes) : bool :=
  field_ok (host_hdr hostv) && matchb host_value hostv.

Definition br_fields (hostv : bytes) (ua : list field) (f : fetch) : list field :=
  host_hdr hostv :: conn_ka :: br_cl f ++ ua ++ f_hdrs f.

Definition br_write (hostv : bytes) (ua : list field) (f : fetch) : qwrite :=
  mkQw hex (f_method f) (f_target f) (br_fields hostv ua f) QLen (f_body f).

(** ** Field lookups *)

Lemma fv_none nm (l : list field) :
  forallb (fun f => negb (in_names (fst f) NgxTomcat.framing_names)) l = true ->
  In nm NgxTomcat.framing_names -> field_values nm l = [].
Proof.
  intros H Hin. induction l as [|[n v] l IH]; [reflexivity|].
  cbn [forallb fst] in H. apply andb_true_iff in H as [Hn Hl].
  unfold field_values. cbn [filter fst]. destruct (bytes_eqb (lower n) nm) eqn:E.
  - exfalso. apply bytes_eqb_eq in E. subst nm. apply negb_true_iff in Hn.
    unfold in_names in Hn. assert (existsb (bytes_eqb (lower n)) NgxTomcat.framing_names = true).
    { apply existsb_exists. exists (lower n). split; [exact Hin|apply bytes_eqb_eq; reflexivity]. }
    congruence.
  - exact (IH Hl).
Qed.

Lemma framing_forbidden n :
  in_names n forbidden_names = false -> in_names n NgxTomcat.framing_names = false.
Proof.
  unfold in_names. intros H. apply not_true_iff_false. intros Hx.
  apply existsb_exists in Hx as (y & Hy & Hey). apply bytes_eqb_eq in Hey. subst y.
  assert (existsb (bytes_eqb (lower n)) forbidden_names = true).
  { apply existsb_exists. exists (lower n). split; [|apply bytes_eqb_eq; reflexivity].
    cbn in Hy. cbn. tauto. }
  congruence.
Qed.

Lemma hdrs_no_framing (f : fetch) :
  fetch_allowed f = true ->
  forallb (fun h => negb (in_names (fst h) NgxTomcat.framing_names)) (f_hdrs f) = true.
Proof.
  unfold fetch_allowed. rewrite !andb_true_iff. intros [[[[[[_ _] _] _] Hn] _] _].
  apply forallb_forall. intros h Hh. eapply forallb_forall in Hn; [|exact Hh].
  unfold name_allowed in Hn. rewrite !andb_true_iff in Hn. destruct Hn as [[Hn _] _].
  apply negb_true_iff in Hn. rewrite (framing_forbidden _ Hn). reflexivity.
Qed.

Lemma in_host : In s_host NgxTomcat.framing_names. Proof. cbn. auto. Qed.
Lemma in_cl : In s_content_length NgxTomcat.framing_names. Proof. cbn. auto. Qed.
Lemma in_te : In s_transfer_encoding NgxTomcat.framing_names. Proof. cbn. auto. Qed.

Lemma br_cl_values f nm :
  bytes_eqb s_content_length nm = false -> field_values nm (br_cl f) = [].
Proof.
  intros H. unfold br_cl. destruct (_ || _ || _); [|reflexivity].
  assert (E : lower (fst (cl_hdr (length (f_body f)))) = s_content_length) by reflexivity.
  unfold field_values. cbn [filter]. rewrite E, H. reflexivity.
Qed.

(** The tail after Host and Connection, for the three framing names. *)
Lemma tail_values hostv ua f nm :
  ua_ok ua = true -> fetch_allowed f = true -> In nm NgxTomcat.framing_names ->
  field_values nm (br_fields hostv ua f) =
    (if bytes_eqb s_host nm then [hostv] else []) ++ field_values nm (br_cl f).
Proof.
  intros Hua Hf Hin. unfold ua_ok in Hua. apply andb_true_iff in Hua as [_ Hua].
  unfold br_fields.
  change (host_hdr hostv :: conn_ka :: br_cl f ++ ua ++ f_hdrs f)
    with ([host_hdr hostv; conn_ka] ++ br_cl f ++ ua ++ f_hdrs f).
  rewrite !field_values_app, (fv_none nm ua Hua Hin), (fv_none nm _ (hdrs_no_framing f Hf) Hin).
  rewrite !app_nil_r. cbn in Hin.
  destruct Hin as [<-|[<-|[<-|[]]]]; reflexivity.
Qed.

(** ** The page never touches the framing *)

Theorem br_write_framing hostv ua f :
  ua_ok ua = true -> fetch_allowed f = true ->
  field_values s_transfer_encoding (qw_fs (br_write hostv ua f)) = [] /\
  field_values s_content_length (qw_fs (br_write hostv ua f)) = field_values s_content_length (br_cl f) /\
  field_values s_host (qw_fs (br_write hostv ua f)) = [hostv].
Proof.
  intros Hua Hf. cbn [qw_fs br_write].
  rewrite (tail_values hostv ua f _ Hua Hf in_te), (tail_values hostv ua f _ Hua Hf in_cl),
          (tail_values hostv ua f _ Hua Hf in_host).
  rewrite (br_cl_values f s_transfer_encoding eq_refl), (br_cl_values f s_host eq_refl).
  repeat split; reflexivity.
Qed.

(** ** Every write is a [qser] write *)

Lemma field_ok_ctl_all l : forallb field_ok l = true -> forallb field_ok_ctl l = true.
Proof.
  intros H. apply forallb_forall. intros x Hx. apply field_ok_ctl_wider.
  eapply forallb_forall in H; [exact H|exact Hx].
Qed.

Lemma br_cl_ok f : forallb field_ok (br_cl f) = true.
Proof. unfold br_cl. destruct (_ || _ || _); cbn [forallb]; [rewrite cl_hdr_ok|]; reflexivity. Qed.

Lemma conn_ka_ok : field_ok conn_ka = true.
Proof. vm_compute. reflexivity. Qed.

Lemma hdrs_ctl f : fetch_allowed f = true -> forallb field_ok_ctl (f_hdrs f) = true.
Proof.
  unfold fetch_allowed. rewrite !andb_true_iff. intros [_ Hm].
  destruct (f_mode f).
  - rewrite !andb_true_iff in Hm. destruct Hm as [[_ H] _]. exact (field_ok_ctl_all _ H).
  - exact Hm.
  - rewrite !andb_true_iff in Hm. destruct Hm as [_ H].
    destruct (f_hdrs f); [reflexivity|discriminate].
Qed.

Lemma not_connect f : fetch_allowed f = true -> bytes_eqb (f_method f) s_CONNECT = false.
Proof.
  unfold fetch_allowed. rewrite !andb_true_iff. intros [[[[[[_ Hm] _] _] _] _] _].
  apply not_true_iff_false. intros E. apply bytes_eqb_eq in E. rewrite E in Hm.
  vm_compute in Hm. discriminate.
Qed.

Lemma body_cl f : fetch_allowed f = true -> cl_ok (br_cl f) (f_body f) = true.
Proof.
  intros _. unfold br_cl, cl_ok.
  destruct (negb (is_nil (f_body f)) || _ || _) eqn:E.
  - assert (E1 : lower (fst (cl_hdr (length (f_body f)))) = s_content_length) by reflexivity.
    unfold field_values. cbn [filter]. rewrite E1, (proj2 (bytes_eqb_eq _ _) eq_refl). cbn [map].
    rewrite cl_hdr_snd.
    destruct (dec_ok (length (f_body f))) as [Hd Hv]. apply matchb_spec in Hd.
    rewrite Hd, Hv, Nat.eqb_refl. reflexivity.
  - cbn. rewrite !orb_false_iff in E. destruct E as [[E _] _].
    destruct (f_body f); [reflexivity|discriminate].
Qed.

Theorem br_write_ok hostv ua f :
  host_ok_v hostv = true -> ua_ok ua = true -> fetch_allowed f = true ->
  qw_ok_ctl (br_write hostv ua f).
Proof.
  intros Hh Hua Hf. pose proof Hf as Hf'. pose proof Hua as Hua'.
  destruct (br_write_framing hostv ua f Hua Hf) as (Hte & Hcl & Hho).
  unfold host_ok_v in Hh. apply andb_true_iff in Hh as [Hhf Hhv].
  unfold ua_ok in Hua'. apply andb_true_iff in Hua' as [Hua1 _].
  unfold fetch_allowed in Hf'. rewrite !andb_true_iff in Hf'.
  destruct Hf' as [[[[[[Hm _] Ht] Htg] _] _] _].
  split; [apply hex_hx_ok|]. split.
  - unfold qser_ok_ctl. cbn [qw_m qw_t qw_fs br_write].
    rewrite Hm, Ht, Htg, (not_connect f Hf). cbn [negb andb].
    unfold host_ok. cbn [qw_fs br_write] in Hho. rewrite Hho. cbv zeta. cbn [length Nat.leb Nat.eqb orb andb forallb]. rewrite Hhv. cbn [andb].
    unfold br_fields. cbn [forallb]. rewrite (field_ok_ctl_wider _ Hhf), (field_ok_ctl_wider _ conn_ka_ok).
    rewrite !forallb_app, (field_ok_ctl_all _ (br_cl_ok f)), (field_ok_ctl_all _ Hua1), (hdrs_ctl f Hf).
    reflexivity.
  - cbn [qfr_ok qw_fs qw_fr qw_body br_write]. split; [exact Hte|].
    unfold cl_ok. cbn [qw_fs br_write] in Hcl. rewrite Hcl. exact (body_cl f Hf).
Qed.

(** Without the [Cors] mode every field is a strict one. *)
Theorem br_write_ok_simple hostv ua f :
  host_ok_v hostv = true -> ua_ok ua = true -> fetch_allowed f = true -> f_mode f <> Cors ->
  qw_ok (br_write hostv ua f).
Proof.
  intros Hh Hua Hf Hmode. destruct (br_write_ok hostv ua f Hh Hua Hf) as (Hx & Hq & Hfr).
  split; [exact Hx|]. split; [|exact Hfr].
  unfold qser_ok_ctl in Hq. unfold qser_ok. rewrite !andb_true_iff in Hq |- *.
  destruct Hq as [[[[[Hm Ht] Htg] _] Hho] Hcn]. repeat split; auto.
  unfold host_ok_v in Hh. apply andb_true_iff in Hh as [Hhf _].
  unfold ua_ok in Hua. apply andb_true_iff in Hua as [Hua _].
  cbn [qw_fs br_write br_fields forallb]. rewrite Hhf, conn_ka_ok, !forallb_app, br_cl_ok, Hua.
  cbn [andb]. unfold fetch_allowed in Hf. rewrite !andb_true_iff in Hf. destruct Hf as [_ Hmd].
  destruct (f_mode f).
  - rewrite !andb_true_iff in Hmd. destruct Hmd as [[_ H] _]. exact H.
  - congruence.
  - rewrite !andb_true_iff in Hmd. destruct Hmd as [_ H]. destruct (f_hdrs f); [reflexivity|discriminate].
Qed.

(** ** One connection

    The browser does not pipeline (neither Chromium nor Firefox has an
    HTTP/1.1 pipeline today): it writes a request, reads the response,
    and writes the next request on the same connection only if it decided
    to reuse it.  What the server reads is then the concatenation of the
    writes the browser put on that connection, which is [qstream]. *)

Definition br_conn (hostv : bytes) (ua : list field) (fs : list fetch) : bytes :=
  qstream (map (br_write hostv ua) fs).

Definition br_ok (hostv : bytes) (ua : list field) : Prop :=
  host_ok_v hostv = true /\ ua_ok ua = true.

(** **** The pair theorem

    Whatever pages run in the browser, the requests the server takes from
    the connection are, position by position, the requests the browser
    wrote; so the browser's i-th response is the server's answer to the
    browser's i-th request. *)
Theorem pair_browser_on (P : qwrite -> Prop) be hostv ua fuel fs :
  faithful_on P be -> br_ok hostv ua ->
  (forall f, fetch_allowed f = true -> P (br_write hostv ua f)) ->
  Forall (fun f => fetch_allowed f = true) fs ->
  exists k, k <= length fs /\
    be_stream be fuel (br_conn hostv ua fs) = map qw_view (firstn k (map (br_write hostv ua) fs)).
Proof.
  intros Hb _ HP Hfs. unfold br_conn.
  destruct (be_stream_prefix_on P be fuel (map (br_write hostv ua) fs) Hb) as (k & Hk & E).
  - apply Forall_map. eapply Forall_impl; [|exact Hfs]. exact HP.
  - exists k. split; [rewrite length_map in Hk; exact Hk|exact E].
Qed.

Lemma br_P_ctl hostv ua : br_ok hostv ua ->
  forall f, fetch_allowed f = true -> qw_ok_ctl (br_write hostv ua f).
Proof. intros [Hh Hu] f Hf. exact (br_write_ok hostv ua f Hh Hu Hf). Qed.

(** Every RFC profile: so Node.js's, Tomcat's and Envoy's profiles too. *)
Corollary pair_browser_spec q hostv ua fuel fs :
  br_ok hostv ua -> Forall (fun f => fetch_allowed f = true) fs ->
  exists k, k <= length fs /\
    be_stream (be_spec q) fuel (br_conn hostv ua fs) = map qw_view (firstn k (map (br_write hostv ua) fs)).
Proof. intros H. apply (pair_browser_on qw_ok_ctl); [apply faithful_ctl_spec|exact H|exact (br_P_ctl _ _ H)]. Qed.

Corollary pair_browser_ngx lim hostv ua fuel fs :
  br_ok hostv ua -> Forall (fun f => fetch_allowed f = true) fs ->
  exists k, k <= length fs /\
    be_stream (be_ngx lim) fuel (br_conn hostv ua fs) = map qw_view (firstn k (map (br_write hostv ua) fs)).
Proof.
  intros H. apply (pair_browser_on qw_ok_dev); [apply faithful_dev_ngx|exact H|].
  intros f Hf. apply qw_ok_ctl_dev, (br_P_ctl _ _ H _ Hf).
Qed.

Corollary pair_browser_hap hostv ua fuel fs :
  br_ok hostv ua -> Forall (fun f => fetch_allowed f = true) fs ->
  exists k, k <= length fs /\
    be_stream be_hap fuel (br_conn hostv ua fs) = map qw_view (firstn k (map (br_write hostv ua) fs)).
Proof.
  intros H. apply (pair_browser_on qw_ok_dev); [apply faithful_dev_hap|exact H|].
  intros f Hf. apply qw_ok_ctl_dev, (br_P_ctl _ _ H _ Hf).
Qed.

Lemma faithful_on_qw_ok be : faithful be -> faithful_on qw_ok be.
Proof. intros [Hn Hf]. split; [exact Hn|]. exact Hf. Qed.

(** Node.js itself (llhttp, [PingoraFwd.be_node]): its faithfulness is
    proved on strict writes, which is every page without the [Cors] mode. *)
Corollary pair_browser_node hostv ua fuel fs :
  br_ok hostv ua -> Forall (fun f => fetch_allowed f = true /\ f_mode f <> Cors) fs ->
  exists k, k <= length fs /\
    be_stream PingoraFwd.be_node fuel (br_conn hostv ua fs) =
      map qw_view (firstn k (map (br_write hostv ua) fs)).
Proof.
  intros [Hh Hu] Hfs. unfold br_conn.
  destruct (be_stream_prefix_on qw_ok PingoraFwd.be_node fuel (map (br_write hostv ua) fs)
              (faithful_on_qw_ok _ PingoraFwd.faithful_node)) as (k & Hk & E).
  - apply Forall_map. eapply Forall_impl; [|exact Hfs].
    intros f [Hf Hm]. exact (br_write_ok_simple hostv ua f Hh Hu Hf Hm).
  - exists k. split; [rewrite length_map in Hk; exact Hk|exact E].
Qed.

(** A server that answers early and closes, and the Tomcat back-end
    class (lazy content read, closes after an early answer). *)
Theorem pair_browser_close (P : qwrite -> Prop) be hostv ua fuel fs :
  faithful_close_on P be -> br_ok hostv ua ->
  (forall f, fetch_allowed f = true -> P (br_write hostv ua f)) ->
  Forall (fun f => fetch_allowed f = true) fs ->
  exists k, k <= length fs /\
    be_stream be fuel (br_conn hostv ua fs) = map qw_view (firstn k (map (br_write hostv ua) fs)).
Proof.
  intros Hb _ HP Hfs. unfold br_conn.
  destruct (be_stream_prefix_close P be fuel (map (br_write hostv ua) fs) Hb) as (k & Hk & E).
  - apply Forall_map. eapply Forall_impl; [|exact Hfs]. exact HP.
  - exists k. split; [rewrite length_map in Hk; exact Hk|exact E].
Qed.

Corollary pair_browser_eclose early q hostv ua fuel fs :
  br_ok hostv ua -> Forall (fun f => fetch_allowed f = true) fs ->
  exists k, k <= length fs /\
    be_stream (be_eclose early q) fuel (br_conn hostv ua fs) =
      map qw_view (firstn k (map (br_write hostv ua) fs)).
Proof. intros H. apply (pair_browser_close qw_ok_ctl); [apply faithful_eclose|exact H|exact (br_P_ctl _ _ H)]. Qed.

Corollary pair_browser_tomcat be hostv ua fuel fs :
  NgxTomcat.tomcat_be be -> br_ok hostv ua -> Forall (fun f => fetch_allowed f = true) fs ->
  exists k, k <= length fs /\
    be_stream be fuel (br_conn hostv ua fs) = map qw_view (firstn k (map (br_write hostv ua) fs)).
Proof.
  intros Ht H. apply (pair_browser_close qw_ok_ctl); [apply NgxTomcat.tomcat_faithful, Ht|exact H|exact (br_P_ctl _ _ H)].
Qed.

(** ** A server that skips the content: where it is safe *)

Theorem pair_browser_xspec d q hostv ua fuel fs :
  br_ok hostv ua ->
  Forall (fun f => fetch_allowed f = true /\
                   (bd_skip d (f_method f) (f_target f) = false \/ f_body f = [])) fs ->
  exists k, k <= length fs /\
    be_stream (be_xspec d q) fuel (br_conn hostv ua fs) =
      map qw_view (firstn k (map (br_write hostv ua) fs)).
Proof.
  intros H Hfs. unfold br_conn.
  destruct (be_stream_prefix_on (qw_xok d) (be_xspec d q) fuel (map (br_write hostv ua) fs)
              (faithful_xspec d q)) as (k & Hk & E).
  - apply Forall_map. eapply Forall_impl; [|exact Hfs].
    intros f [Hf Hd]. split; [exact (br_P_ctl _ _ H _ Hf)|exact Hd].
  - exists k. split; [rewrite length_map in Hk; exact Hk|exact E].
Qed.

(** Only POST carries content in [no-cors] mode and in forms, so a server
    that skips the content of GET, HEAD, OPTIONS, ... but reads it for
    POST is safe against every such page. *)
Lemma simple_body_post f :
  fetch_allowed f = true -> f_mode f <> Cors -> f_body f <> [] -> f_method f = m_POST.
Proof.
  unfold fetch_allowed. rewrite !andb_true_iff. intros [[_ Hb] Hmd] Hm Hne.
  assert (Hbl : bodyless_method (f_method f) = false).
  { destruct (bodyless_method _); [|reflexivity]. destruct (f_body f); [congruence|discriminate]. }
  unfold bodyless_method in Hbl. apply orb_false_iff in Hbl as [Hg Hh].
  destruct (f_mode f).
  - rewrite !andb_true_iff in Hmd. destruct Hmd as [[Hs _] _]. unfold simple_method in Hs.
    rewrite Hg, Hh in Hs. apply bytes_eqb_eq. exact Hs.
  - congruence.
  - rewrite !andb_true_iff in Hmd. destruct Hmd as [Hs _]. rewrite Hg in Hs. apply bytes_eqb_eq. exact Hs.
Qed.

Theorem browser_get_only_safe ms q hostv ua fuel fs :
  existsb (bytes_eqb m_POST) ms = false ->
  br_ok hostv ua -> Forall (fun f => fetch_allowed f = true /\ f_mode f <> Cors) fs ->
  exists k, k <= length fs /\
    be_stream (be_xspec (cl0_methods ms) q) fuel (br_conn hostv ua fs) =
      map qw_view (firstn k (map (br_write hostv ua) fs)).
Proof.
  intros Hp H Hfs. apply pair_browser_xspec; [exact H|].
  eapply Forall_impl; [|exact Hfs]. intros f [Hf Hm]. split; [exact Hf|].
  destruct (f_body f) eqn:Eb; [right; reflexivity|left].
  rewrite (simple_body_post f Hf Hm ltac:(rewrite Eb; discriminate)). exact Hp.
Qed.

(** The usual instance: a server that skips the content of GET, HEAD and
    OPTIONS requests. *)
Corollary browser_get_head_options_safe q hostv ua fuel fs :
  br_ok hostv ua -> Forall (fun f => fetch_allowed f = true /\ f_mode f <> Cors) fs ->
  exists k, k <= length fs /\
    be_stream (be_xspec (cl0_methods [m_GET; m_HEAD; s2b "OPTIONS"]) q) fuel (br_conn hostv ua fs) =
      map qw_view (firstn k (map (br_write hostv ua) fs)).
Proof. apply browser_get_only_safe. reflexivity. Qed.

(** That needs the attacker to be held to [no-cors] or a form: with
    [Cors] (a preflight the server lets through) a page can send content
    with OPTIONS, and that server reads it as a request. *)
Definition f_opt : fetch := mkFetch Cors (s2b "OPTIONS") (s2b "/x") [] w_prefix.

Theorem cors_options_smuggles :
  fetch_allowed f_opt = true /\
  be_stream (be_xspec (cl0_methods [m_GET; m_HEAD; s2b "OPTIONS"]) strict) 3
    (br_conn (s2b "a") [] [f_opt]) =
    [(s2b "OPTIONS", s2b "/x", []); (s2b "GET", s2b "/evil", [])].
Proof. split; vm_compute; reflexivity. Qed.

(** ** Witnesses: the client-side desync *)

Definition ua0 : list field := [].
Definition host_a : bytes := s2b "a".

(** The attacker's page: [fetch('/x', {method: 'POST', mode: 'no-cors',
    body: 'GET /evil HTTP/1.1\r\nHost: a\r\n\r\n'})]. *)
Definition f_att : fetch := mkFetch NoCors m_POST (s2b "/x") [] w_prefix.

Definition skip_x : BodyDev := cl0_paths (fun t => bytes_eqb t (s2b "/x")).

Lemma f_att_allowed : fetch_allowed f_att = true.
Proof. vm_compute. reflexivity. Qed.

Lemma br_ok_a : br_ok host_a ua0.
Proof. split; vm_compute; reflexivity. Qed.

Theorem csd_smuggles :
  fetch_allowed f_att = true /\
  qw_view (br_write host_a ua0 f_att) = (m_POST, s2b "/x", w_prefix) /\
  be_stream (be_xspec skip_x strict) 3 (br_conn host_a ua0 [f_att]) =
    [(m_POST, s2b "/x", []); (s2b "GET", s2b "/evil", [])].
Proof. split; [exact f_att_allowed|]. split; vm_compute; reflexivity. Qed.

(** The hijack.  The page leaves the smuggled request incomplete
    ([w_hold']: a request line and a field name with no end of line), the
    victim's browser then navigates on the same connection ([f_victim]).
    The server reads the victim's request line as part of a field value
    and answers [/redirect] to the victim's navigation to [/]. *)
Definition f_victim : fetch := mkFetch Form m_GET (s2b "/") [] [].

Lemma f_victim_allowed : fetch_allowed f_victim = true.
Proof. vm_compute. reflexivity. Qed.

Definition w_hold' : bytes := s2b "GET /redirect HTTP/1.1" ++ CRLF_b ++ s2b "X: y".
Definition f_hold' : fetch := mkFetch NoCors m_POST (s2b "/x") [] w_hold'.

Lemma f_hold'_allowed : fetch_allowed f_hold' = true.
Proof. vm_compute. reflexivity. Qed.

Theorem csd_hijack :
  map qw_view (map (br_write host_a ua0) [f_hold'; f_victim]) =
    [(m_POST, s2b "/x", w_hold'); (m_GET, s2b "/", [])] /\
  be_stream (be_xspec skip_x strict) 3 (br_conn host_a ua0 [f_hold'; f_victim]) =
    [(m_POST, s2b "/x", []); (m_GET, s2b "/redirect", [])].
Proof. split; vm_compute; reflexivity. Qed.

(** Why the smuggled request is left incomplete.  A complete one is read,
    and so answered, before the victim's request exists: its answer is
    then either in the browser's buffer when the first answer ends (and
    Chromium drops the connection, [chrome_extra_no_reuse]) or read as
    the answer to the victim's request; which one is timing.  An
    incomplete one makes the server wait: nothing is answered until the
    victim's bytes arrive, and the browser sees a clean end of the
    first answer. *)
Theorem complete_leftover_answered :
  be_stream (be_xspec skip_x strict) 3 (br_conn host_a ua0 [f_att]) =
    [(m_POST, s2b "/x", []); (s2b "GET", s2b "/evil", [])].
Proof. vm_compute. reflexivity. Qed.

Theorem incomplete_leftover_waits :
  be_stream (be_xspec skip_x strict) 3 (br_conn host_a ua0 [f_hold']) =
    [(m_POST, s2b "/x", [])].
Proof. vm_compute. reflexivity. Qed.

(** ** Connection reuse

    What the browser looks at once a response has been read: the status,
    the minor version, the Connection and Proxy-Connection tokens in
    order (lower case), and whether the response's end can be found
    (Content-Length or chunked as the final coding; otherwise it ends
    with the connection).  [extra]: bytes after the response are already
    in the browser's read buffer. *)
Record rview := mkRv {
  rv_status : nat;
  rv_minor : nat;
  rv_conn : list bytes;
  rv_framed : bool;
}.

Definition t_ka : bytes := s2b "keep-alive".
Definition t_close : bytes := s2b "close".

Fixpoint first_ka (ts : list bytes) : option bool :=
  match ts with
  | [] => None
  | t :: ts' => if bytes_eqb t t_ka then Some true
                else if bytes_eqb t t_close then Some false else first_ka ts'
  end.

(** Chromium, [HttpStreamParser::CanReuseConnection]: the end can be
    found ([CanFindEndOfResponse]), the response is keep-alive
    ([HttpResponseHeaders::IsKeepAlive]: the first [keep-alive] or
    [close] token decides, otherwise HTTP/1.1 yes and HTTP/1.0 no), and
    no data is buffered past the response ([IsMoreDataBuffered],
    [discarded_extra_data_]). *)
Definition chrome_reuse (r : rview) (extra : bool) : bool :=
  rv_framed r &&
  match first_ka (rv_conn r) with Some b => b | None => negb (rv_minor r =? 0) end &&
  negb extra.

(** Firefox, [nsHttpConnection::OnHeadersAvailable]: any [close] token
    wins, a 408 closes, HTTP/1.0 is persistent only with [keep-alive];
    [nsHttpTransaction::HandleContentStart]: an unframed response ends
    with the connection, chunked with Content-Length is not reused.
    Bytes past the response are pushed back ([PushBack]) and dropped when
    the next transaction is activated ([nsHttpConnection::Activate]), so
    [extra] does not stop reuse; [CanReuse] only refuses a connection
    whose socket has unread data when it goes idle. *)
Definition firefox_reuse (r : rview) (extra : bool) : bool :=
  rv_framed r && negb (rv_status r =? 408) && negb (existsb (bytes_eqb t_close) (rv_conn r)) &&
  (if rv_minor r =? 0 then existsb (bytes_eqb t_ka) (rv_conn r) else true).

Theorem chrome_extra_no_reuse r : chrome_reuse r true = false.
Proof. unfold chrome_reuse. rewrite andb_false_r. reflexivity. Qed.

Theorem firefox_extra_ignored r : firefox_reuse r true = firefox_reuse r false.
Proof. reflexivity. Qed.

Theorem unframed_no_reuse r e :
  rv_framed r = false -> chrome_reuse r e = false /\ firefox_reuse r e = false.
Proof. intros H. unfold chrome_reuse, firefox_reuse. rewrite H. auto. Qed.

(** A plain HTTP/1.1 answer with Content-Length: both reuse. *)
Definition r_plain : rview := mkRv 200 1 [] true.

Theorem plain_reused : chrome_reuse r_plain false = true /\ firefox_reuse r_plain false = true.
Proof. split; reflexivity. Qed.

Theorem reuse_disagree :
  let r := mkRv 200 1 [t_ka; t_close] true in
  chrome_reuse r false = true /\ firefox_reuse r false = false.
Proof. split; vm_compute; reflexivity. Qed.

Theorem reuse_disagree_extra :
  chrome_reuse r_plain true = false /\ firefox_reuse r_plain true = true.
Proof. split; reflexivity. Qed.

(** The browser's connection: after each answer it reads, the reuse
    decision [k] says whether the next request goes on this connection. *)
Fixpoint conn_fetches (ks : list bool) (fs : list fetch) : list fetch :=
  match fs, ks with
  | [], _ => []
  | f :: _, [] => [f]
  | f :: fs', k :: ks' => f :: (if k then conn_fetches ks' fs' else [])
  end.

(** Without reuse, the server's reading of the connection is decided by
    the attacker's write alone: whatever it smuggles is made of the
    page's own bytes, and no later request of the victim is on it. *)
Theorem csd_needs_reuse be fuel hostv ua f ks fs :
  be_stream be fuel (br_conn hostv ua (conn_fetches (false :: ks) (f :: fs))) =
  be_stream be fuel (qw_bytes (br_write hostv ua f)).
Proof. cbn [conn_fetches br_conn map qstream flat_map]. rewrite app_nil_r. reflexivity. Qed.

(** And with it, the hijack goes through: the server's answer to the
    skipped POST is a plain keep-alive answer, both browsers reuse. *)
Theorem csd_hijack_reused :
  chrome_reuse r_plain false = true /\ firefox_reuse r_plain false = true /\
  be_stream (be_xspec skip_x strict) 3
    (br_conn host_a ua0 (conn_fetches [chrome_reuse r_plain false] [f_hold'; f_victim])) =
    [(m_POST, s2b "/x", []); (m_GET, s2b "/redirect", [])].
Proof. split; [reflexivity|split; [reflexivity|vm_compute; reflexivity]]. Qed.
