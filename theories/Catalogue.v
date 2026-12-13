(** * The decision-point catalogue.

    A [Profile] is a record of flags; this file presents the same data as a
    typed catalogue of decision points, each indexed by (position, kind of
    decision) and carrying its own RFC choice type.  [view] and [build] are
    mutually inverse, so the record and the catalogue are interchangeable:
    proofs and extraction keep using the record, while queries and later
    protocol versions extend the catalogue.

    Extending the scope means adding constructors to [Point]; every result
    stated per point then asks for one new obligation per new point rather
    than a re-proof. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec.
Import ListNotations.

(** ** Points *)
Inductive Point :=
| PtLineEnd (pos : Pos)         (** RFC 9112 §2.2: a bare LF ends a line *)
| PtObsFold (pos : Pos)         (** RFC 9112 §5.2: obs-fold *)
| PtSkipLeadingEmpty            (** RFC 9112 §2.2 *)
| PtLenientRequestLine          (** RFC 9112 §3 *)
| PtConsumeWsLines              (** RFC 9112 §2.2 *)
| PtTeWithCl                    (** RFC 9112 §6.3 *)
| PtClDuplicates                (** RFC 9110 §8.6 *)
| PtTeInHttp10                  (** RFC 9112 §6.1 *)
| PtOtherCodings                (** RFC 9112 §6.1 *)
| PtBareCr (pos : Pos)          (** RFC 9112 §2.2: bare CR replaced by SP *)
| PtBareCrChunk                 (** RFC 9112 §2.2, in chunk lines *)
| PtNulSp (pos : Pos)           (** RFC 9110 §5.5: NUL in a field value replaced by SP *)
| PtCtl (pos : Pos)            (** RFC 9110 §5.5: other CTL retained in a field value *)
| PtUserinfo                    (** RFC 9110 §4.2.4: userinfo in an http(s) target accepted *)
| PtChunkedParams               (** RFC 9112 §7: parameters on chunked accepted *)
| PtWsColon                     (** RFC 9112 §5.1: whitespace before a field colon removed (responses) *)
| PtCompParams.                 (** RFC 9112 §7.2: parameters on a compression coding accepted *)

(** The RFC choice at a point.  [unit] marks a position where the RFC leaves
    no freedom: there are no field lines in the start-line, so obs-fold has
    no choice there.  A deviation can still be attached to such a point. *)
Definition RfcChoice (k : Point) : Type :=
  match k with
  | PtObsFold PStart | PtNulSp PStart | PtCtl PStart => unit
  | _ => bool
  end.

(** Whether a point can move a message boundary, as opposed to only
    changing the message or the accept/reject verdict.  Used by the framing
    queries: see [docs/profile-design.md]. *)
Definition affects_framing (k : Point) : bool :=
  match k with
  | PtObsFold PStart | PtNulSp PStart | PtCtl PStart => false
  | _ => true
  end.

(** ** The catalogue view of a record *)
Definition view (p : Profile) (k : Point) : RfcChoice k :=
  match k return RfcChoice k with
  | PtLineEnd pos => bare_lf p pos
  | PtObsFold PStart => tt
  | PtObsFold PFields => unfold_obs_fold_fields p
  | PtObsFold PTrailer => unfold_obs_fold_trailer p
  | PtSkipLeadingEmpty => skip_leading_empty p
  | PtLenientRequestLine => lenient_request_line p
  | PtConsumeWsLines => consume_ws_lines p
  | PtTeWithCl => te_with_cl p
  | PtClDuplicates => cl_duplicates p
  | PtTeInHttp10 => te_in_http10 p
  | PtOtherCodings => other_codings p
  | PtBareCr pos => bare_cr p pos
  | PtBareCrChunk => bare_cr_chunk p
  | PtNulSp PStart => tt
  | PtNulSp PFields => nul_sp_fields p
  | PtNulSp PTrailer => nul_sp_trailer p
  | PtCtl PStart => tt
  | PtCtl PFields => ctl_fields p
  | PtCtl PTrailer => ctl_trailer p
  | PtUserinfo => userinfo_ok p
  | PtChunkedParams => chunked_params p
  | PtWsColon => ws_colon p
  | PtCompParams => comp_params p
  end.

Definition build (c : forall k, RfcChoice k) : Profile :=
  mkProfile (c (PtLineEnd PStart)) (c (PtLineEnd PFields)) (c (PtLineEnd PTrailer))
            (c PtSkipLeadingEmpty) (c PtLenientRequestLine) (c PtConsumeWsLines)
            (c (PtObsFold PFields)) (c (PtObsFold PTrailer))
            (c PtTeWithCl) (c PtClDuplicates) (c PtTeInHttp10) (c PtOtherCodings)
            (c (PtBareCr PStart)) (c (PtBareCr PFields)) (c (PtBareCr PTrailer)) (c PtBareCrChunk)
            (c (PtNulSp PFields)) (c (PtNulSp PTrailer)) (c (PtCtl PFields)) (c (PtCtl PTrailer))
            (c PtUserinfo) (c PtChunkedParams) (c PtWsColon) (c PtCompParams).

(** [view] loses nothing: the record is exactly the catalogue. *)
Theorem view_build (c : forall k, RfcChoice k) k : view (build c) k = c k.
Proof.
  destruct k as [pos|pos| | | | | | | |pos| |pos|pos| | | | ]; try reflexivity;
    destruct pos; try reflexivity.
  (* the [unit] points: both sides are the unique element of [unit] *)
  - destruct (c (PtObsFold PStart)). reflexivity.
  - destruct (c (PtNulSp PStart)). reflexivity.
  - destruct (c (PtCtl PStart)). reflexivity.
Qed.

Theorem build_view (p : Profile) : build (view p) = p.
Proof. destruct p; reflexivity. Qed.

(** Two profiles that agree at every point are equal, so a statement
    quantified over the catalogue covers every profile. *)
Theorem view_inj (p q : Profile) : (forall k, view p k = view q k) -> p = q.
Proof.
  intros H. rewrite <- (build_view p), <- (build_view q).
  unfold build. rewrite !H. reflexivity.
Qed.

(** ** RFC-internal profiles
    Every [Profile] is RFC-internal: the record can only express RFC
    choices.  Deviations will be a second constructor of the choice type
    (see [docs/profile-design.md]); this lemma is what makes the
    "counterexample inside [RfcProfile] is an RFC-level hole" reading
    sound for the fragment formalized today. *)
Definition RfcProfile (p : Profile) : Prop := exists c, p = build c.

Theorem every_profile_rfc (p : Profile) : RfcProfile p.
Proof. exists (view p). symmetry. apply build_view. Qed.

(** ** Pointwise order
    [profile_le] is exactly the pointwise order on the catalogue's boolean
    points, which is what the monotonicity results in [Mono.v] use. *)
Theorem profile_le_pointwise (p q : Profile) :
  profile_le p q <->
  (forall pos, bare_lf p pos = true -> bare_lf q pos = true) /\
  (forall pos, unfold_obs_fold p pos = true -> unfold_obs_fold q pos = true) /\
  (skip_leading_empty p = true -> skip_leading_empty q = true) /\
  (lenient_request_line p = true -> lenient_request_line q = true) /\
  (consume_ws_lines p = true -> consume_ws_lines q = true) /\
  (te_with_cl p = true -> te_with_cl q = true) /\
  (cl_duplicates p = true -> cl_duplicates q = true) /\
  (te_in_http10 p = true -> te_in_http10 q = true) /\
  (other_codings p = true -> other_codings q = true) /\
  (forall pos, bare_cr p pos = true -> bare_cr q pos = true) /\
  (bare_cr_chunk p = true -> bare_cr_chunk q = true) /\
  (forall pos, nul_sp p pos = true -> nul_sp q pos = true) /\
  (forall pos, ctl_ok p pos = true -> ctl_ok q pos = true) /\
  (userinfo_ok p = true -> userinfo_ok q = true) /\
  (chunked_params p = true -> chunked_params q = true) /\
  (ws_colon p = true -> ws_colon q = true) /\
  (comp_params p = true -> comp_params q = true).
Proof.
  unfold profile_le. split.
  - intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12
            & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24).
    repeat split; auto; intros pos; destruct pos; simpl; auto; discriminate.
  - intros (HL & HF & H4 & H5 & H6 & H9 & H10 & H11 & H12 & HC & H16 & HN & HT & HU & HP & HW & HCP).
    repeat split; auto;
      [apply (HL PStart)|apply (HL PFields)|apply (HL PTrailer)
      |apply (HF PFields)|apply (HF PTrailer)
      |apply (HC PStart)|apply (HC PFields)|apply (HC PTrailer)
      |apply (HN PFields)|apply (HN PTrailer)|apply (HT PFields)|apply (HT PTrailer)].
Qed.
