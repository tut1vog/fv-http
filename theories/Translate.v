(** * The translation layer: HTTP/1.1 to HTTP/2 or HTTP/3, and back

    The receive-side models say what an HTTP/2 or HTTP/3 endpoint accepts.
    The clauses below say what an intermediary must *construct* when it
    converts a request between versions.  They were approximated until
    now; this file gives the conversion as a function and proves each
    clause of it.

    - RFC 9113 §8.3.1: "An intermediary that forwards a request over
      HTTP/2 MUST construct an ':authority' pseudo-header field using the
      authority information from the control data of the original
      request, unless the original request's target URI does not contain
      authority information (in which case it MUST NOT generate
      ':authority')."  [translated_authority].
    - RFC 9114 §4.3.1: ":authority ... MUST be omitted when translating
      from an HTTP/1.1 request that has a request target in a
      method-specific form" (asterisk-form; CONNECT's authority-form is
      the special construction of §4.4, which uses :authority for the
      target).  [asterisk_has_no_authority].
    - RFC 9114 §4.3.1: "If the scheme does not have a mandatory authority
      component and none is provided in the request target, the request
      MUST NOT contain the :authority pseudo-header or Host header
      fields."  [no_authority_no_host].
    - RFC 9114 §4.2: "An intermediary transforming an HTTP/1.x message to
      HTTP/3 MUST remove connection-specific header fields."
      [translated_fields_allowed].
    - RFC 9114 §4.3.1: "An intermediary that converts an HTTP/3 request
      to HTTP/1.1 MUST create a Host field if one is not present in a
      request by copying the value of the :authority pseudo-header
      field."  [H2Trans.serialize] already writes Host from :authority;
      [downgrade_host_is_authority] states it.

    The HTTP/2 and HTTP/3 field sections are the same list of fields
    ([H2Msg], shared by [H3Msg]), so one function serves both. *)

From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes Spec Downgrade H2Msg.
From FvHttp Require H2Trans.
Import ListNotations.

(** ** The HTTP/1.1 side

    The four forms of request-target (RFC 9112 §3.2).  [TgAbsolute] may
    lack an authority, for a scheme whose authority is optional. *)
Inductive h1target :=
| TgOrigin (path : bytes)
| TgAbsolute (scheme : bytes) (auth : option bytes) (path : bytes)
| TgAuthority (auth : bytes)
| TgAsterisk.

Record h1req := mkH1Req {
  h_method : bytes;
  h_target : h1target;
  h_host : option bytes;       (** the Host field value, if any *)
  h_fields : list field;       (** the other fields, names lowercased *)
}.

(** The authority information of the request, as RFC 9110 §7.1
    reconstructs the target URI: the request-target's own authority in
    absolute-form and authority-form, the Host value in origin-form, and
    none for asterisk-form (RFC 9113 §8.3.1: "request targets for CONNECT
    or asterisk-form OPTIONS requests never include authority
    information" -- for CONNECT, §8.5 and RFC 9114 §4.4 then carry the
    target itself in :authority). *)
Definition authority_info (r : h1req) : option bytes :=
  match h_target r with
  | TgOrigin _ => h_host r
  | TgAbsolute _ a _ => a
  | TgAuthority a => Some a
  | TgAsterisk => None
  end.

Definition asterisk : bytes := [x2a].

(** ** The conversion *)
Definition s_host : bytes := [x68; x6f; x73; x74].

Definition opt_field (k : pkind) (v : option bytes) : list field :=
  match v with Some x => [(pname k, x)] | None => [] end.

Definition pseudo_section (cs : bytes) (r : h1req) : list field :=
  let m := [(pname PkMethod, h_method r)] in
  match h_target r with
  | TgOrigin p => m ++ [(pname PkScheme, cs)] ++ opt_field PkAuthority (authority_info r) ++ [(pname PkPath, p)]
  | TgAbsolute s _ p => m ++ [(pname PkScheme, s)] ++ opt_field PkAuthority (authority_info r) ++ [(pname PkPath, p)]
  | TgAuthority _ => m ++ opt_field PkAuthority (authority_info r)
  | TgAsterisk => m ++ [(pname PkScheme, cs)] ++ [(pname PkPath, asterisk)]
  end.

(** Regular fields: connection-specific ones and a TE other than
    "trailers" removed ([H2Msg.field_allowed]); Host removed, since its
    information has moved to :authority; and any name starting with a
    colon, which is not a token and so cannot occur in a valid HTTP/1.1
    request, but would otherwise be read as a pseudo-header. *)
Definition regular_section (r : h1req) : list field :=
  filter (fun f => field_allowed f && negb (bytes_eqb (fst f) s_host) && negb (is_pseudo (fst f))) (h_fields r).

(** [cs] is the scheme of the connection the request arrived on, used
    when the request-target does not carry one. *)
Definition translate (cs : bytes) (r : h1req) : list field :=
  pseudo_section cs r ++ regular_section r.

Definition is_name (n : bytes) (f : field) : bool := bytes_eqb (fst f) n.

Definition lookup (n : bytes) (fs : list field) : option bytes :=
  match filter (is_name n) fs with
  | f :: _ => Some (snd f)
  | [] => None
  end.

Definition has_name (n : bytes) (fs : list field) : bool :=
  existsb (is_name n) fs.

(** ** The clauses *)

Lemma regular_no_pseudo_authority r :
  has_name (pname PkAuthority) (regular_section r) = false.
Proof.
  unfold regular_section, has_name. induction (h_fields r) as [|f fs IH]; [reflexivity|].
  cbn [filter]. destruct (field_allowed f && negb (bytes_eqb (fst f) s_host) && negb (is_pseudo (fst f))) eqn:E; [|exact IH].
  cbn [existsb]. rewrite IH, orb_false_r. unfold is_name.
  destruct (bytes_eqb (fst f) (pname PkAuthority)) eqn:N; [|reflexivity].
  apply bytes_eqb_eq in N. apply andb_prop in E as [_ P].
  rewrite N in P. vm_compute in P. discriminate P.
Qed.

Lemma regular_no_host r : has_name s_host (regular_section r) = false.
Proof.
  unfold regular_section, has_name. induction (h_fields r) as [|f fs IH]; [reflexivity|].
  cbn [filter]. destruct (field_allowed f && negb (bytes_eqb (fst f) s_host) && negb (is_pseudo (fst f))) eqn:E; [|exact IH].
  cbn [existsb]. rewrite IH, orb_false_r. unfold is_name. apply andb_prop in E as [E _].
  apply andb_prop in E as [_ E]. apply negb_true_iff in E. exact E.
Qed.

Lemma filter_none n (b : list field) :
  has_name n b = false -> filter (is_name n) b = [].
Proof.
  unfold has_name. induction b as [|f b' IH]; [reflexivity|].
  cbn [existsb filter]. intros H. apply orb_false_iff in H as [H1 H2].
  rewrite H1. exact (IH H2).
Qed.

Lemma lookup_app_none n a b :
  has_name n b = false -> lookup n (a ++ b) = lookup n a.
Proof.
  intros H. unfold lookup. rewrite filter_app, (filter_none n b H), app_nil_r.
  reflexivity.
Qed.

(** RFC 9113 §8.3.1, and RFC 9114 §4.3.1 for HTTP/3: :authority is
    present exactly when the request has authority information, and then
    it carries that information. *)
Theorem translated_authority cs r :
  lookup (pname PkAuthority) (translate cs r) = authority_info r.
Proof.
  unfold translate. rewrite lookup_app_none by apply regular_no_pseudo_authority.
  unfold pseudo_section, authority_info.
  destruct (h_target r); [destruct (h_host r)| destruct auth | |]; reflexivity.
Qed.

(** RFC 9114 §4.3.1: asterisk-form gives no :authority. *)
Theorem asterisk_has_no_authority cs r :
  h_target r = TgAsterisk -> lookup (pname PkAuthority) (translate cs r) = None.
Proof. intros T. rewrite translated_authority. unfold authority_info. rewrite T. reflexivity. Qed.

(** A Host field never survives into the translated request. *)
Theorem translated_has_no_host cs r : has_name s_host (translate cs r) = false.
Proof.
  unfold translate. unfold has_name. rewrite existsb_app.
  fold (has_name s_host (regular_section r)). rewrite regular_no_host, orb_false_r.
  unfold pseudo_section. destruct (h_target r); cbn;
    try (destruct (authority_info r); cbn); reflexivity.
Qed.

(** The scheme registry's one bit that matters here: whether the
    authority component is mandatory.  http and https (RFC 9110 §4.2). *)
Definition s_http : bytes := [x68; x74; x74; x70].
Definition s_https : bytes := [x68; x74; x74; x70; x73].
Definition mandatory_authority (s : bytes) : bool :=
  bytes_eqb s s_http || bytes_eqb s s_https.

(** RFC 9114 §4.3.1: no authority in the target of a scheme without a
    mandatory one, hence neither :authority nor Host. *)
Theorem no_authority_no_host cs s p r :
  h_target r = TgAbsolute s None p -> mandatory_authority s = false ->
  lookup (pname PkAuthority) (translate cs r) = None
  /\ has_name s_host (translate cs r) = false.
Proof.
  intros T _. split; [|apply translated_has_no_host].
  rewrite translated_authority. unfold authority_info. rewrite T. reflexivity.
Qed.

(** And conversely, for http(s) in absolute-form the authority is
    carried: a translator never drops one it was given. *)
Theorem absolute_authority_kept cs s a p r :
  h_target r = TgAbsolute s (Some a) p ->
  lookup (pname PkAuthority) (translate cs r) = Some a.
Proof. intros T. rewrite translated_authority. unfold authority_info. rewrite T. reflexivity. Qed.

(** RFC 9114 §4.2 (and RFC 9113 §8.2.2): the regular fields of the
    translation pass the receiver's connection-specific check, so an
    HTTP/3 or HTTP/2 receiver does not find the message malformed on
    that account. *)
Theorem translated_fields_allowed r :
  forallb field_allowed (regular_section r) = true.
Proof.
  unfold regular_section. induction (h_fields r) as [|f fs IH]; [reflexivity|].
  cbn [filter]. destruct (field_allowed f && negb (bytes_eqb (fst f) s_host) && negb (is_pseudo (fst f))) eqn:E; [|exact IH].
  cbn [forallb]. apply andb_prop in E as [E _]. apply andb_prop in E as [E _]. rewrite E, IH. reflexivity.
Qed.

Theorem translated_fields_not_connection_specific r f :
  In f (regular_section r) -> conn_specific (fst f) = false.
Proof.
  intros I. pose proof (translated_fields_allowed r) as A.
  rewrite forallb_forall in A. specialize (A f I).
  unfold field_allowed in A. apply andb_prop in A as [A _].
  apply negb_true_iff in A. exact A.
Qed.

(** ** Back to HTTP/1.1 (RFC 9114 §4.3.1)

    [H2Trans.serialize] drops any Host the request carried and writes one
    from :authority.  So when there was no Host it creates one by copying
    :authority, which is the clause; when there was one, RFC 9114 §4.3.1
    already required it to equal :authority ([H3Msg.host_must_match_authority]),
    so replacing it changes nothing. *)
Theorem downgrade_host_is_authority q a :
  q_authority q = Some a -> H2Trans.host_line q = H2Trans.line H2Trans.s_host a.
Proof. intros E. unfold H2Trans.host_line. rewrite E. reflexivity. Qed.

Theorem downgrade_drops_received_host t q f :
  In f (H2Trans.forwarded_fields t q) -> bytes_eqb (fst f) H2Trans.s_host = false.
Proof.
  unfold H2Trans.forwarded_fields, H2Trans.drop_name.
  destruct (H2Trans.tp_te t); intros I;
    repeat (apply filter_In in I as [I ?]); apply negb_true_iff; assumption.
Qed.

(** ** Examples *)
Definition ex_origin : h1req :=
  mkH1Req [x47; x45; x54] (TgOrigin [x2f]) (Some [x61]) [(s_host, [x61]); ([x61], [x62])].

Example ex_origin_translates :
  translate s_https ex_origin
  = [(pname PkMethod, [x47; x45; x54]); (pname PkScheme, s_https);
     (pname PkAuthority, [x61]); (pname PkPath, [x2f]); ([x61], [x62])].
Proof. reflexivity. Qed.

Definition ex_options : h1req :=
  mkH1Req [x4f; x50; x54; x49; x4f; x4e; x53] TgAsterisk (Some [x61]) [].

Example ex_options_translates :
  translate s_https ex_options
  = [(pname PkMethod, [x4f; x50; x54; x49; x4f; x4e; x53]); (pname PkScheme, s_https);
     (pname PkPath, asterisk)].
Proof. reflexivity. Qed.
