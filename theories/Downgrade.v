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
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Catalogue Stream.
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
| H2TeValue.                (** RFC 9113 §8.2.2: only "trailers" *)

(** ** HTTP/3: wire and message layers *)
Inductive PointH3 :=
| H3KnownFrameTypes         (** RFC 9114 §4.1, §9: unknown frames are ignored *)
| H3FieldValidation         (** RFC 9114 §4.2 + §10.3: one level only, §6.1 *)
| H3PseudoValueValidation   (** RFC 9114 §4.1.2: listed as malformed *)
| H3ClCheckTiming           (** RFC 9114 §4.1.2 *)
| H3AuthorityHostAgree      (** RFC 9114 §4.3.1: MUST be equal *)
| H3MaxFieldSection         (** RFC 9114 §4.2.2: MAY *)
| H3QpackBlockedStreams     (** RFC 9204 §5 *)
| H3TruncatedLastFrame.     (** RFC 9114 §7.1: MUST, no freedom *)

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
  | H3AuthorityHostAgree => unit
  | H3MaxFieldSection => option nat
  | H3QpackBlockedStreams => nat
  | H3TruncatedLastFrame => unit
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
Inductive PseudoDev := AcceptPseudoCtl | AcceptPseudoSp | AllowDupPseudo.
Inductive ClDev := NeverCheck.
Inductive TrailerDev := MergeUnconditionally.
Inductive HostDev := KeepBoth | AppendSecond.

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

Definition RfcProfileX (p : XProfile) : Prop :=
  forall k, exists c, p k = Rfc c.

(** Searchable: no point carries an opaque deviation. *)
Definition Searchable (p : XProfile) : Prop :=
  forall k t, p k <> Opaque t.

Theorem rfc_profile_searchable p : RfcProfileX p -> Searchable p.
Proof. intros H k t. destruct (H k) as [c Hc]. rewrite Hc. discriminate. Qed.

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
   H2TrailerPseudo; H2TeValue].

Definition all_h3 : list PointH3 :=
  [H3KnownFrameTypes; H3FieldValidation; H3PseudoValueValidation;
   H3ClCheckTiming; H3AuthorityHostAgree; H3MaxFieldSection;
   H3QpackBlockedStreams; H3TruncatedLastFrame].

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

(** 57 points: 27 for H1 (24 of which carry a real choice; [PtObsFold
    PStart], [PtNulSp PStart] and [PtCtl PStart] are [unit]), 12 for H2,
    8 for H3, 10 for translation. *)
Theorem all_points_count : length all_points = 57.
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

  (** An RFC-level hole: a deployment that uses only RFC-internal choices
      and still disagrees.  [docs/h2-h3-design.md] §7 lists three
      candidate witnesses. *)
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

End Queries.
