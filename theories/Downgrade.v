(** * The decision-point catalogue for HTTP/2, HTTP/3 and downgrade.

    This file is the schema half of [docs/h2-h3-design.md]: it adds the
    H2, H3 and translation (T) decision points to the catalogue, and gives
    the shape of the downgrade queries.  It carries no semantics -- the
    front end, the serializer and the message type are parameters here --
    so that the schema can be checked (it type-checks, the catalogue is
    finite and enumerable, the impact annotation refines the H1 one)
    before any of the three layers is formalized.

    Three changes to the schema are forced by H2/H3 and are visible below;
    see [docs/h2-h3-design.md] §9:

    - a Rocq inductive cannot be extended, so the open catalogue is a sum
      of per-version sub-catalogues ([XPoint]);
    - choices are no longer booleans, so a profile is a dependent function
      ([XProfile]) rather than a record;
    - [Catalogue.affects_framing : Point -> bool] is too coarse: almost no
      H2 point moves a boundary on its own hop, while nine of them move
      the boundary downstream after translation to HTTP/1.1 ([Impact]).

    Nothing in [theories/] is modified by this file. *)

From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Exec Catalogue Stream.
Import ListNotations.

(** ** Choice types used by more than one point *)

(** How strictly a receiver validates field names and values: the two
    tiers of RFC 9113 §8.2.1 (the MUST minimum and the SHOULD full check
    against RFC 9110 §5.1/§5.5).  Both tiers are RFC-internal for H2;
    only [VFull] is for H3 ([h3_level_rfc] below). *)
Inductive ValidationLevel := VMinimal | VFull.

(** How strictly a receiver validates a pseudo-header *value*.  Three
    levels, one per reading of the gap described in
    [docs/h2-h3-design.md] §6.2, each attested by an implementation:

    - [PlFieldValue]: only the field-value rules of §8.2.1 (no NUL, CR or
      LF), so SP passes.  Go (x/net/http2 via
      internal/httpcommon.NewServerRequest: [:path] must start with "/"
      and parse as a request URI, which admits SP).
    - [PlByteClass]: a byte class that excludes SP, CTL and DEL but
      admits bytes outside the URI syntax, 0x80-0xFF included.  nghttp2
      ([VALID_PATH_CHARS] in lib/nghttp2_helper.c).
    - [PlSyntax]: the full syntax of the pseudo-header, i.e. RFC 3986 for
      [:path] and a token for [:method].  nginx
      ([ngx_http_v2_parse_path] calls [ngx_http_parse_uri];
      [ngx_http_v2_parse_method] admits only [A-Z_-]). *)
Inductive PseudoLevel := PlFieldValue | PlByteClass | PlSyntax.

(** RFC 9113 §8.1.1: an intermediary may detect the content-length
    mismatch only once the content is complete, by which time it may
    already have forwarded the header section. *)
Inductive ClTiming := ClAtEnd | ClProgressive.

(** RFC 9113 §5.1 vs §6.1 on DATA for a stream that is not yet open.
    §5.1 makes it a connection error of type PROTOCOL_ERROR; §6.1, read
    on its own, a stream error of type STREAM_CLOSED for every state
    other than "open" and "half-closed (local)", idle included.  Read
    with §5.4 (escalation and generic codes) the two agree on §5.1's
    answer ([H2Errata.the_joint_answer]); §6.1's own answer violates §5.1.
    Under RFC 7540, which lacks the generic-code sentence, no receiver
    meets both ([H2Errata.rfc7540_cannot_meet_both]).  The point records
    which reading an implementation took. *)
Inductive IdleReading := Idle51 | Idle61Literal.

(** RFC 9114 §7.2.4: a repeated setting identifier.  Mirrors
    [H3Settings.dup_reaction]; [Schema.to_dup] is the bijection. *)
Inductive DupReact := DrError | DrFirst | DrLast.

(** RFC 9114 §6.2: an unknown unidirectional stream type.  Mirrors
    [H3Stream2.unk_reaction]. *)
Inductive UnkReact := UrAbort | UrDiscard.

(** 0-RTT and the remembered QPACK capacity.  RFC 9114 §7.2.4.2 only
    forbids reducing a remembered value ([ZrNoReduce]); RFC 9204 §3.2.3
    requires a remembered non-zero capacity to be repeated exactly
    ([ZrExact]).  An implementation that checks the HTTP/3 rule alone is
    conforming to one document and not to the other. *)
Inductive ZeroRttCap := ZrNoReduce | ZrExact.

(** ** HTTP/2: wire and message layers *)
Inductive PointH2 :=
| H2MaxFrameSize            (** RFC 9113 §4.2 *)
| H2PadVerify               (** RFC 9113 §6.1, §6.2, §6.6: MAY *)
| H2ContinuationLimit       (** no clause: an implementation limit *)
| H2FieldNameValidation     (** RFC 9113 §8.2.1: MUST minimal / SHOULD full *)
| H2FieldValueValidation    (** RFC 9113 §8.2.1 *)
| H2PseudoValueValidation   (** RFC 9113 §8.2.1 + §8.3.1: the gap, §6.2 *)
| H2ClCheckTiming           (** RFC 9113 §8.1.1 *)
| H2HostAuthorityCheck      (** RFC 9113 §8.3.1: SHOULD *)
| H2MaxFieldSection         (** RFC 9113 §6.5.2: MAY *)
| H2ConnSpecificFields      (** RFC 9113 §8.2.2: MUST, no freedom *)
| H2TrailerPseudo           (** RFC 9113 §8.1, §8.3: MUST, no freedom *)
| H2TeValue                 (** RFC 9113 §8.2.2: only "trailers" *)
| H2IdleData.               (** RFC 9113 §5.1 vs §6.1: see [IdleReading] *)

(** ** HTTP/3: wire and message layers *)
Inductive PointH3 :=
| H3KnownFrameTypes         (** RFC 9114 §4.1, §9: unknown frames are ignored *)
| H3FieldValidation         (** RFC 9114 §4.2 + §10.3: one level only, §6.1 *)
| H3PseudoValueValidation   (** RFC 9114 §4.1.2: listed as malformed *)
| H3ClCheckTiming           (** RFC 9114 §4.1.2 *)
| H3AuthorityHostAgree      (** RFC 9114 §4.3.1: MUST be equal *)
| H3MaxFieldSection         (** RFC 9114 §4.2.2: MAY *)
| H3QpackBlockedStreams     (** RFC 9204 §5 *)
| H3TruncatedLastFrame      (** RFC 9114 §7.1: MUST, no freedom *)
| H3DupSetting              (** RFC 9114 §7.2.4: MAY error, else unspecified *)
| H3PromiseCompare          (** RFC 9114 §7.2.5: SHOULD compare *)
| H3LargerRic               (** RFC 9204 §2.2.1: MAY reject a larger count *)
| H3UnknownUniStream        (** RFC 9114 §6.2: abort or discard *)
| H3ZeroRttCapacity.        (** RFC 9114 §7.2.4.2 vs RFC 9204 §3.2.3 *)

(** ** Translation to HTTP/1.1
    Six of these ten points have no clause at all, not even a SHOULD, so
    every value of them is RFC-internal.  That is the structural reason
    why ambiguity is expected here rather than in H1; see
    [docs/h2-h3-design.md] §7. *)
Inductive PointT :=
| TTargetForm               (** RFC 9112 §3.2: origin- or absolute-form *)
| TPathReencode             (** unspecified *)
| TMethodRecheck            (** unspecified *)
| TTrailers                 (** RFC 9110 §6.5.1: discard / chunked / merge *)
| TBodyFraming              (** unspecified *)
| THostFromAuthority        (** RFC 9113 §8.3.1: MUST replace *)
| TConnectionFields         (** unspecified *)
| TTeTrailers               (** unspecified in the H2 -> H1 direction *)
| TCookieJoin               (** RFC 9113 §8.2.3: MUST, no freedom *)
| TFieldOrder.              (** unspecified *)

Inductive TargetForm := TfOrigin | TfAbsolute.
Inductive Recheck := RVerbatim | RChecked.
Inductive TrailerMode := TrDiscard | TrChunked | TrMergeIfSafe.
Inductive BodyFraming := BfClFromData | BfClVerbatim | BfChunked.
Inductive ConnFields := CfClose | CfKeepAlive | CfNone.
Inductive TeMode := TeDrop | TeForward.
Inductive FieldOrder := FoAsReceived | FoCanonical.

(** ** The catalogue
    One wrapper constructor per version, added once; later scope growth
    extends a sub-catalogue instead of this type. *)
Inductive XPoint :=
| XH1 (k : Point)
| XH2 (k : PointH2)
| XH3 (k : PointH3)
| XT  (k : PointT).

Definition RfcChoiceH2 (k : PointH2) : Type :=
  match k with
  | H2MaxFrameSize => nat
  | H2PadVerify => bool
  | H2ContinuationLimit => option nat
  | H2FieldNameValidation => ValidationLevel
  | H2FieldValueValidation => ValidationLevel
  | H2PseudoValueValidation => PseudoLevel
  | H2ClCheckTiming => ClTiming
  | H2HostAuthorityCheck => bool
  | H2MaxFieldSection => option nat
  | H2ConnSpecificFields => unit
  | H2TrailerPseudo => unit
  | H2TeValue => unit
  | H2IdleData => IdleReading
  end.

Definition RfcChoiceH3 (k : PointH3) : Type :=
  match k with
  | H3KnownFrameTypes => list nat
  | H3FieldValidation => ValidationLevel
      (** The same type as H2, although RFC 9114 leaves no freedom here
          ([h3_level_rfc]): implementations share one validator between
          the two versions (nginx's [ngx_http_v3_validate_header] is its
          [ngx_http_v2_validate_header] policy, byte for byte), so the
          schema has to be able to express one level used in both. *)
  | H3PseudoValueValidation => PseudoLevel
  | H3ClCheckTiming => ClTiming
  | H3AuthorityHostAgree => bool
      (** The type of [H2HostAuthorityCheck]: one check, a SHOULD in
          RFC 9113 §8.3.1 and a MUST in RFC 9114 §4.3.1.  Which values
          conform is said by [conformsH3], not by the type. *)
  | H3MaxFieldSection => option nat
  | H3QpackBlockedStreams => nat
  | H3TruncatedLastFrame => unit
  | H3DupSetting => DupReact
  | H3PromiseCompare => bool         (** [true]: compare *)
  | H3LargerRic => bool              (** [true]: reject at once *)
  | H3UnknownUniStream => UnkReact
  | H3ZeroRttCapacity => ZeroRttCap
  end.

Definition RfcChoiceT (k : PointT) : Type :=
  match k with
  | TTargetForm => TargetForm
  | TPathReencode => Recheck
  | TMethodRecheck => Recheck
  | TTrailers => TrailerMode
  | TBodyFraming => BodyFraming
  | THostFromAuthority => unit
  | TConnectionFields => ConnFields
  | TTeTrailers => TeMode
  | TCookieJoin => unit
  | TFieldOrder => FieldOrder
  end.

Definition XRfcChoice (k : XPoint) : Type :=
  match k with
  | XH1 k => RfcChoice k
  | XH2 k => RfcChoiceH2 k
  | XH3 k => RfcChoiceH3 k
  | XT k => RfcChoiceT k
  end.

(** ** Impact
    [ISelf]: can move a boundary on this hop.  [IDown]: can move a
    boundary on the HTTP/1.1 hop after translation.  The H1 points keep
    their old classification ([impact_refines_h1] below). *)
Inductive Impact := INone | ISelf | IDown | IBoth.

Definition impactH2 (k : PointH2) : Impact :=
  match k with
  | H2FieldNameValidation | H2FieldValueValidation | H2PseudoValueValidation
  | H2ClCheckTiming | H2ConnSpecificFields => IDown
  | _ => INone
  end.

Definition impactH3 (k : PointH3) : Impact :=
  match k with
  | H3FieldValidation | H3PseudoValueValidation | H3ClCheckTiming => IDown
  | _ => INone
  end.

Definition impactT (k : PointT) : Impact :=
  match k with
  | TTargetForm | TPathReencode | TMethodRecheck | TTrailers
  | TBodyFraming | THostFromAuthority => IDown
  | TConnectionFields => ISelf
  | _ => INone
  end.

Definition impact (k : XPoint) : Impact :=
  match k with
  | XH1 k => if affects_framing k then ISelf else INone
  | XH2 k => impactH2 k
  | XH3 k => impactH3 k
  | XT k => impactT k
  end.

(** ** RFC-internal choices differ between H2 and H3
    RFC 9113 §8.2.1 offers two tiers; RFC 9114 §4.2 with §10.3 offers
    only the full check.  Hence a shared validator at the MUST minimum is
    conforming for H2 and not for H3 -- the asymmetry noted in
    [docs/h2-h3-design.md] §6.1. *)
Definition h2_level_rfc (l : ValidationLevel) : bool := true.
Definition h3_level_rfc (l : ValidationLevel) : bool :=
  match l with VFull => true | VMinimal => false end.

Theorem h3_level_rfc_stronger l : h3_level_rfc l = true -> h2_level_rfc l = true.
Proof. intros _. reflexivity. Qed.

Theorem h3_level_rfc_strictly_stronger :
  exists l, h2_level_rfc l = true /\ h3_level_rfc l = false.
Proof. exists VMinimal. split; reflexivity. Qed.

(** The other three asymmetries between the documents, in the same
    form: one value type, one predicate per document.  See
    [docs/profile-design.md], "跨文档的严格性不对称".

    A2, pseudo-header values: RFC 9113 leaves the three readings of
    [PseudoLevel] open; RFC 9114 §4.1.2 lists an invalid pseudo-header
    value as malformed, which only [PlSyntax] enforces. *)
Definition h2_pseudo_rfc (l : PseudoLevel) : bool := true.
Definition h3_pseudo_rfc (l : PseudoLevel) : bool :=
  match l with PlSyntax => true | _ => false end.

Theorem h3_pseudo_rfc_stronger l :
  h3_pseudo_rfc l = true -> h2_pseudo_rfc l = true.
Proof. intros _. reflexivity. Qed.

Theorem h3_pseudo_rfc_strictly_stronger :
  exists l, h2_pseudo_rfc l = true /\ h3_pseudo_rfc l = false.
Proof. exists PlByteClass. split; reflexivity. Qed.

(** A3, Host against [:authority]: SHOULD in RFC 9113 §8.3.1, MUST in
    RFC 9114 §4.3.1. *)
Definition h2_host_rfc (b : bool) : bool := true.
Definition h3_host_rfc (b : bool) : bool := b.

Theorem h3_host_rfc_strictly_stronger :
  h2_host_rfc false = true /\ h3_host_rfc false = false
  /\ forall b, h3_host_rfc b = true -> b = true.
Proof. split; [reflexivity|split; [reflexivity|]]. intros b H; exact H. Qed.

(** A4, the remembered QPACK capacity under 0-RTT: RFC 9114 §7.2.4.2
    alone admits both readings, RFC 9204 §3.2.3 only the exact one.  A
    stack is conforming when it obeys both documents, so the catalogue
    uses the stronger predicate ([conformsH3]).  [Schema] ties the two
    values to [H3Settings.compatible] and [Qpack.qpack_0rtt_ok]. *)
Definition h3settings_zr_rfc (z : ZeroRttCap) : bool := true.
Definition qpack_zr_rfc (z : ZeroRttCap) : bool :=
  match z with ZrExact => true | ZrNoReduce => false end.

Theorem qpack_zr_rfc_strictly_stronger :
  h3settings_zr_rfc ZrNoReduce = true /\ qpack_zr_rfc ZrNoReduce = false.
Proof. split; reflexivity. Qed.

(** The idle-DATA reading: only §5.1's conforms.  §6.1's answer taken on
    its own is a stream error of type STREAM_CLOSED, which RFC 9113 §5.4
    does not turn into §5.1's connection error of type PROTOCOL_ERROR
    ([H2Errata.the_6_1_answer_violates_5_1]). *)
Definition idle_rfc (r : IdleReading) : bool :=
  match r with Idle51 => true | Idle61Literal => false end.

(** ** Conformance per point
    Which values of a point's type the RFCs allow.  Every point admits
    every value of its type except the five above, whose type is shared
    across documents of different strictness. *)
Definition conformsH2 (k : PointH2) : RfcChoiceH2 k -> bool :=
  match k return RfcChoiceH2 k -> bool with
  | H2FieldNameValidation => h2_level_rfc
  | H2FieldValueValidation => h2_level_rfc
  | H2PseudoValueValidation => h2_pseudo_rfc
  | H2HostAuthorityCheck => h2_host_rfc
  | H2IdleData => idle_rfc
  | _ => fun _ => true
  end.

Definition conformsH3 (k : PointH3) : RfcChoiceH3 k -> bool :=
  match k return RfcChoiceH3 k -> bool with
  | H3FieldValidation => h3_level_rfc
  | H3PseudoValueValidation => h3_pseudo_rfc
  | H3AuthorityHostAgree => h3_host_rfc
  | H3ZeroRttCapacity => qpack_zr_rfc
  | _ => fun _ => true
  end.

Definition XConforms (k : XPoint) : XRfcChoice k -> bool :=
  match k return XRfcChoice k -> bool with
  | XH1 _ => fun _ => true
  | XH2 k => conformsH2 k
  | XH3 k => conformsH3 k
  | XT _ => fun _ => true
  end.

(** The point of a shared type: one validator used for both versions is
    one value, and whether it conforms is a per-version question. *)
Theorem shared_value_conforms_in_one_version_only :
  conformsH2 H2FieldNameValidation VMinimal = true
  /\ conformsH3 H3FieldValidation VMinimal = false
  /\ conformsH2 H2PseudoValueValidation PlByteClass = true
  /\ conformsH3 H3PseudoValueValidation PlByteClass = false
  /\ conformsH2 H2HostAuthorityCheck false = true
  /\ conformsH3 H3AuthorityHostAgree false = false.
Proof. repeat split. Qed.

(** The new annotation agrees with the old one on the H1 points, so every
    result stated with [affects_framing] keeps its meaning. *)
Theorem impact_refines_h1 (k : Point) :
  impact (XH1 k) = (if affects_framing k then ISelf else INone).
Proof. reflexivity. Qed.

(** No H2 or H3 point moves a boundary on its own hop: within one version
    the framing is fixed by the length prefixes.  The whole downgrade risk
    is in [IDown]; see [docs/h2-h3-design.md] §2. *)
Theorem h2_no_self_impact (k : PointH2) : impact (XH2 k) <> ISelf.
Proof. destruct k; simpl; discriminate. Qed.

Theorem h3_no_self_impact (k : PointH3) : impact (XH3 k) <> ISelf.
Proof. destruct k; simpl; discriminate. Qed.

(** ** Deviations
    The vocabulary is per point and finite, as in
    [docs/profile-design.md]; where a point has no vocabulary yet, a
    deviation can still be recorded as [Opaque], which takes that profile
    out of search.  The six vocabularies below are exactly the ones the
    published H2 downgrade vectors need ([docs/h2-h3-design.md] §8), which
    is the schema's coverage check: none of them needed [Opaque]. *)
(** [DropInvalid]: keep the message and drop the offending field, rather
    than treating the message as malformed.  nginx does this for every
    field name outside [a-z0-9-] that is not already rejected
    ([r->invalid_header] with [ignore_invalid_headers], in both its v2
    and v3 validators); it is the H2 counterpart of [Deviation.name_kept]
    in the H1 layer.  A configuration option, not a bug, and still a
    deviation: RFC 9113 §8.2.1 says malformed. *)
Inductive NameDev := AcceptColon | AcceptUpper | AcceptNameCtl | DropInvalid.
Inductive ValueDev := AcceptCrLf | AcceptNul | AcceptEdgeWs.
(** [DropInvalidPseudo]: a pseudo-header whose name has a byte outside
    the field-name syntax is dropped rather than making the message
    malformed (nginx's HTTP/3 receiver, [NgxH3.ngx3_dev_drop_pseudo]). *)
Inductive PseudoDev := AcceptPseudoCtl | AcceptPseudoSp | AllowDupPseudo | DropInvalidPseudo.
Inductive ClDev := NeverCheck.
Inductive TrailerDev := MergeUnconditionally.
Inductive HostDev := KeepBoth | AppendSecond.

(** The request line (Tomcat gap G6).  [SkipBareCr]: a lone CR before
    the method is skipped as if it were an empty line (nginx, Tomcat).
    [Http09]: a request line without a version is a whole request (nginx,
    Tomcat).  [TargetExtraBytes]: bytes outside request-target are taken
    into the target (nginx: '#'; HAProxy: any 0x21-0x7E but '#').
    [MinorDigits]: a minor version of more than one digit (nginx).
    [AsteriskAnyMethod]: asterisk-form with a method other than OPTIONS
    (HAProxy, for methods it does not know). *)
(** DATA on an idle stream that is neither of the two readings: the
    frame is dropped without any error.  nginx does this, because it
    cannot tell an idle stream from a closed one it no longer tracks
    ([NgxH2]). *)
Inductive IdleDev := IgnoreOnIdle.

(** A connection-specific field RFC 9113 §8.2.2 lists, accepted.  No
    modelled implementation takes it: it was recorded for nginx from a
    reading of the HTTP/2 code alone, and the measurement on nginx 1.31.10
    showed that its HTTP/1 header handler refuses Proxy-Connection from
    HTTP/2 on ([NgxH2.ngx_refuses_proxy_connection]). *)
Inductive ConnDev := AcceptProxyConnection.

Inductive LeadDev := SkipBareCr.
Inductive ReqLineDev := Http09 | TargetExtraBytes | MinorDigits | AsteriskAnyMethod.

Definition DevVocab (k : XPoint) : Type :=
  match k with
  | XH2 H2FieldNameValidation => NameDev
  | XH2 H2FieldValueValidation => ValueDev
  | XH2 H2PseudoValueValidation => PseudoDev
  | XH2 H2TrailerPseudo => PseudoDev
  | XH2 H2ClCheckTiming => ClDev
  | XH3 H3FieldValidation => NameDev
  | XH3 H3PseudoValueValidation => PseudoDev
  | XH3 H3ClCheckTiming => ClDev
  | XT TTrailers => TrailerDev
  | XT THostFromAuthority => HostDev
  | XH2 H2IdleData => IdleDev
  | XH2 H2ConnSpecificFields => ConnDev
  | XH1 PtSkipLeadingEmpty => LeadDev
  | XH1 PtLenientRequestLine => ReqLineDev
  | _ => Empty_set
  end.

(** An opaque deviation is referred to by a tag; its semantics is given by
    a definition supplied with the implementation's refinement proof, not
    here. *)
Inductive OpaqueTag := Opq (n : nat).

Inductive XChoice (k : XPoint) :=
| Rfc (c : XRfcChoice k)
| Dev (d : DevVocab k)
| Opaque (t : OpaqueTag).

Arguments Rfc {k} c.
Arguments Dev {k} d.
Arguments Opaque {k} t.

(** A profile is a dependent function, not a record: the choice types
    differ per point. *)
Definition XProfile := forall k : XPoint, XChoice k.

(** RFC-conforming: every point takes a value of its type that the
    RFCs allow ([XConforms]).  A value of the type that does not conform
    is still recorded as [Rfc]: it is what a shared validator does, and
    the predicate, not the constructor, says which document it breaks. *)
Definition RfcProfileX (p : XProfile) : Prop :=
  forall k, exists c, p k = Rfc c /\ XConforms k c = true.

(** Searchable: no point carries an opaque deviation. *)
Definition Searchable (p : XProfile) : Prop :=
  forall k t, p k <> Opaque t.

Theorem rfc_profile_searchable p : RfcProfileX p -> Searchable p.
Proof.
  intros H k t. destruct (H k) as [c [Hc _]]. rewrite Hc. discriminate.
Qed.

(** ** The catalogue is finite and enumerable
    Search over a slice needs the point set to be enumerable; it is, and
    the enumeration is complete. *)
Definition all_h1 : list Point :=
  [PtLineEnd PStart; PtLineEnd PFields; PtLineEnd PTrailer;
   PtObsFold PStart; PtObsFold PFields; PtObsFold PTrailer;
   PtSkipLeadingEmpty; PtLenientRequestLine; PtConsumeWsLines;
   PtTeWithCl; PtClDuplicates; PtTeInHttp10; PtOtherCodings;
   PtBareCr PStart; PtBareCr PFields; PtBareCr PTrailer; PtBareCrChunk;
   PtNulSp PStart; PtNulSp PFields; PtNulSp PTrailer;
   PtCtl PStart; PtCtl PFields; PtCtl PTrailer; PtUserinfo; PtChunkedParams; PtWsColon; PtCompParams].

Definition all_h2 : list PointH2 :=
  [H2MaxFrameSize; H2PadVerify; H2ContinuationLimit; H2FieldNameValidation;
   H2FieldValueValidation; H2PseudoValueValidation; H2ClCheckTiming;
   H2HostAuthorityCheck; H2MaxFieldSection; H2ConnSpecificFields;
   H2TrailerPseudo; H2TeValue; H2IdleData].

Definition all_h3 : list PointH3 :=
  [H3KnownFrameTypes; H3FieldValidation; H3PseudoValueValidation;
   H3ClCheckTiming; H3AuthorityHostAgree; H3MaxFieldSection;
   H3QpackBlockedStreams; H3TruncatedLastFrame; H3DupSetting;
   H3PromiseCompare; H3LargerRic; H3UnknownUniStream; H3ZeroRttCapacity].

Definition all_t : list PointT :=
  [TTargetForm; TPathReencode; TMethodRecheck; TTrailers; TBodyFraming;
   THostFromAuthority; TConnectionFields; TTeTrailers; TCookieJoin;
   TFieldOrder].

Definition all_points : list XPoint :=
  map XH1 all_h1 ++ map XH2 all_h2 ++ map XH3 all_h3 ++ map XT all_t.

Theorem all_points_complete (k : XPoint) : In k all_points.
Proof.
  unfold all_points, all_h1, all_h2, all_h3, all_t.
  destruct k as [k|k|k|k];
    [destruct k as [pos|pos| | | | | | | |pos| |pos|pos| | | | ]; try destruct pos
    |destruct k|destruct k|destruct k];
    cbn [map app]; repeat (first [ apply in_eq | apply in_cons ]).
Qed.

(** 63 points: 27 for H1 (24 of which carry a real choice; [PtObsFold
    PStart], [PtNulSp PStart] and [PtCtl PStart] are [unit]), 13 for H2,
    13 for H3, 10 for translation. *)
Theorem all_points_count : length all_points = 63.
Proof. reflexivity. Qed.

(** ** The queries
    The front end, the serializer and the H2/H3 wire type are parameters:
    this file fixes the shape of the statements, the layers come later
    ([docs/h2-h3-design.md] §11). *)
Section Queries.

  (** Bytes of one H2 connection, or of one H3 request stream. *)
  Variable Wire : Type.

  (** What the front end takes from the wire: a list of abstract
      messages, or nothing if it rejects.  Abstract messages are the
      existing [Spec.request]; H2/H3 do not need a new message type. *)
  Variable front : XProfile -> Wire -> option (list request).

  (** How the front end re-serializes a message for an HTTP/1.1 back end;
      driven by the T points of its profile. *)
  Variable serialize : XProfile -> request -> bytes.

  Record Deploy := mkDeploy {
    d_front : XProfile;   (** H2/H3 wire, message and translation choices *)
    d_back : Profile;     (** the back end's H1 profile: the existing record *)
  }.

  Definition RfcDeploy (d : Deploy) : Prop := RfcProfileX (d_front d).

  Definition serialize_all (p : XProfile) (ms : list request) : bytes :=
    concat (map (serialize p) ms).

  (** No downgrade smuggling: what the front end accepted is exactly what
      the back end takes from the bytes the front end sends.  Note the
      equality: unlike [Stream.Agree], prefix agreement is not good
      enough here, since bytes left unconsumed on the H1 connection are
      precisely the smuggled request. *)
  Definition TransAgree (d : Deploy) : Prop :=
    forall w ms,
      front (d_front d) w = Some ms ->
      fst (stream (d_back d) (serialize_all (d_front d) ms)) = ms.

  (** [TransAgree] up to SP runs in field values ([SpRun.req_sim]): the
      only latitude [Ambiguity.req_unique] leaves between HTTP/1.1
      profiles, so the form in which the query can hold for every back
      end.  Method, target, version, content and the number of requests
      are still exact.  [DowngradeAgree.trans_agree_h2] and
      [DowngradeAgree.trans_agree_h3] prove it. *)
  Definition TransAgreeSim (d : Deploy) : Prop :=
    forall w ms,
      front (d_front d) w = Some ms ->
      Forall2 req_sim ms (fst (stream (d_back d) (serialize_all (d_front d) ms))).

  Theorem trans_agree_sim d : TransAgree d -> TransAgreeSim d.
  Proof.
    intros H w ms Hf. rewrite (H w ms Hf). clear Hf.
    induction ms as [|m ms IH]; [constructor|constructor; [apply req_sim_refl|exact IH]].
  Qed.

  (** An RFC-level hole: a deployment that uses only RFC-internal choices
      and still disagrees.  [docs/h2-h3-design.md] §7 lists three
      candidate witnesses; [DowngradeAgree] shows that none of them is
      available at [BfClFromData] with [ClAtEnd]. *)
  Definition DowngradeAmbiguous : Prop :=
    exists d, RfcDeploy d /\ ~ TransAgree d.

  (** Routing, as opposed to framing: the back end must resolve the
      target the front end resolved.  Kept separate on purpose; see
      [docs/h2-h3-design.md] §6.4. *)
  Variable target_of : request -> bytes.

  Definition RouteAgree (d : Deploy) : Prop :=
    forall w ms,
      front (d_front d) w = Some ms ->
      map target_of (fst (stream (d_back d) (serialize_all (d_front d) ms)))
      = map target_of ms.

  (** The two queries are independent: framing agreement does not give
      routing agreement, which is why [RouteAgree] is not folded into
      [TransAgree].  (Framing agreement does give it when the target is
      read off the same message list, so the interesting direction is the
      one that fails: a deployment can agree on routing and disagree on
      framing.  Both directions are left to the layer that defines
      [front] and [serialize].) *)
  Theorem trans_agree_gives_route d : TransAgree d -> RouteAgree d.
  Proof. intros H w ms Hf. rewrite (H w ms Hf). reflexivity. Qed.

  (** The same through [TransAgreeSim], for a [target_of] that SP runs in
      field values do not change (the request target, for one). *)
  Theorem trans_agree_sim_gives_route d :
    (forall r r', req_sim r r' -> target_of r = target_of r') ->
    TransAgreeSim d -> RouteAgree d.
  Proof.
    intros Ht H w ms Hf. specialize (H w ms Hf).
    remember (fst (stream (d_back d) (serialize_all (d_front d) ms))) as rs eqn:Ers.
    clear Ers Hf.
    induction H as [|m r ms rs Hs _ IH]; [reflexivity|].
    simpl. rewrite IH, (Ht m r Hs). reflexivity.
  Qed.

End Queries.
