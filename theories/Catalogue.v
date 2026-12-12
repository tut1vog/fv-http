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
| PtOtherCodings.               (** RFC 9112 §6.1 *)

(** The RFC choice at a point.  [unit] marks a position where the RFC leaves
    no freedom: there are no field lines in the start-line, so obs-fold has
    no choice there.  A deviation can still be attached to such a point. *)
Definition RfcChoice (k : Point) : Type :=
  match k with
  | PtObsFold PStart => unit
  | _ => bool
  end.

(** Whether a point can move a message boundary, as opposed to only
    changing the message or the accept/reject verdict.  Used by the framing
    queries: see [docs/profile-design.md]. *)
Definition affects_framing (k : Point) : bool :=
  match k with
  | PtObsFold PStart => false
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
  end.

Definition build (c : forall k, RfcChoice k) : Profile :=
  mkProfile (c (PtLineEnd PStart)) (c (PtLineEnd PFields)) (c (PtLineEnd PTrailer))
            (c PtSkipLeadingEmpty) (c PtLenientRequestLine) (c PtConsumeWsLines)
            (c (PtObsFold PFields)) (c (PtObsFold PTrailer))
            (c PtTeWithCl) (c PtClDuplicates) (c PtTeInHttp10) (c PtOtherCodings).

(** [view] loses nothing: the record is exactly the catalogue. *)
Theorem view_build (c : forall k, RfcChoice k) k : view (build c) k = c k.
Proof.
  destruct k as [pos|pos| | | | | | | ]; try reflexivity;
    destruct pos; try reflexivity.
  (* PtObsFold PStart: both sides are the unique element of [unit] *)
  destruct (c (PtObsFold PStart)). reflexivity.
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
  (other_codings p = true -> other_codings q = true).
Proof.
  unfold profile_le. split.
  - intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12).
    repeat split; auto; intros pos; destruct pos; simpl; auto; discriminate.
  - intros (HL & HF & H4 & H5 & H6 & H9 & H10 & H11 & H12).
    repeat split; auto;
      [apply (HL PStart)|apply (HL PFields)|apply (HL PTrailer)
      |apply (HF PFields)|apply (HF PTrailer)].
Qed.
