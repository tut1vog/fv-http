(** * Locality: which decision points a downgrade counterexample can use

    [docs/profile-design.md] §"搜索" asks for a locality lemma: a search
    over profiles is only honest if one can say which points a
    counterexample is allowed to use, and fix the rest.  For HTTP/1.1
    that lemma was deferred, because [Ambiguity.req_unique] already shows
    the formalized H1 fragment has no RFC-level counterexample to search
    for.  The downgrade layer is where the search actually runs, so the
    lemma is needed here, and the four-valued [Downgrade.Impact]
    annotation is what makes it statable: [INone] points cannot move a
    boundary on either hop, [ISelf] only on this hop, [IDown] only after
    translation.

    The slice is cut in four independent steps, one per class of point:

    - the wire points ([H2MaxFrameSize], [H2PadVerify],
      [H2ContinuationLimit], and their H3 counterparts) drop out because
      the front end's message is a function of the bytes alone --
      [H2Wire.assemble_profile_free], lifted here through an abstract
      HPACK decoder to the whole front end ([pipeline_profile_free]);
    - the message points ([H2FieldNameValidation] and the other three
      coordinates of [H2Msg.mprofile]) drop out because the query is
      *monotone* in them: a counterexample under any message profile is
      a counterexample under the loosest one ([m_slice_irrelevant]).
      This is the one step with real content, and it is where
      [H2Msg.accept_monotone] is used;
    - the points whose RFC choice type is [unit] drop out because they
      have a single RFC value ([rigid_points]).  They stay in the
      catalogue because their *deviation* vocabularies are not empty;
    - the H1 points stay with the back end's [Spec.Profile], where the
      existing H1 catalogue already covers them.

    What is left is [rfc_slice]: eight points.  The slice cannot be cut
    further by this argument alone, and [slice_needs_body_framing] shows
    one coordinate of it is genuinely load-bearing. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Stream Catalogue Downgrade
  H2Wire H2Msg H2Trans.
Import ListNotations.

(** ** The front end is profile-free, HPACK included

    The F layer is a parameter, as in [docs/h2-h3-design.md] §5: the
    decoder is any function from the encoded section to a field list.
    The statement below holds for every such decoder, so no result here
    waits on HPACK. *)
Section FrontEnd.

  Variable dec : bytes -> option (list field).

  Definition decode_all (m : h2msg)
    : option (list field * list bytes * list field) :=
    match dec (m_header m) with
    | None => None
    | Some fs =>
        match m_trailer m with
        | None => Some (fs, m_data m, [])
        | Some tb =>
            match dec tb with
            | None => None
            | Some tr => Some (fs, m_data m, tr)
            end
        end
    end.

  (** The whole H2 front end on one stream: wire, field decoding,
      message layer.  [ok] and [verify] are the two wire decision
      points, [p] the four message ones. *)
  Definition pipeline (ok : nat -> bool) (verify : bool) (p : mprofile)
    (sid : nat) (x : bytes) : option h2req :=
    match front ok verify sid x with
    | AOk m =>
        match decode_all m with
        | Some (fs, data, tr) => accept p fs data tr
        | None => None
        end
    | _ => None
    end.

  Lemma front_profile_free ok1 ok2 v1 v2 sid x m1 m2 :
    front ok1 v1 sid x = AOk m1 -> front ok2 v2 sid x = AOk m2 -> m1 = m2.
  Proof.
    unfold front.
    destruct (frames ok1 x) as [fs1| |] eqn:F1; try discriminate.
    destruct (glue v1 fs1) as [us1| |] eqn:G1; try discriminate.
    destruct (frames ok2 x) as [fs2| |] eqn:F2; try discriminate.
    destruct (glue v2 fs2) as [us2| |] eqn:G2; try discriminate.
    intros A1 A2.
    exact (assemble_profile_free ok1 ok2 v1 v2 x sid fs1 fs2 us1 us2 m1 m2
             F1 G1 A1 F2 G2 A2).
  Qed.

  (** The wire and message points decide *whether*, never *what*.  So no
      counterexample can use them to move a boundary: two front ends
      that differ in all six and both accept the same bytes hold the
      same request. *)
  Theorem pipeline_profile_free ok1 ok2 v1 v2 p1 p2 sid x q1 q2 :
    pipeline ok1 v1 p1 sid x = Some q1 ->
    pipeline ok2 v2 p2 sid x = Some q2 ->
    q1 = q2.
  Proof.
    unfold pipeline.
    destruct (front ok1 v1 sid x) as [m1| | |] eqn:E1; try discriminate.
    destruct (front ok2 v2 sid x) as [m2| | |] eqn:E2; try discriminate.
    assert (m1 = m2) as <- by (eapply front_profile_free; eassumption).
    destruct (decode_all m1) as [[[fs data] tr]|]; [|discriminate].
    intros H1 H2. eapply accept_profile_free; eassumption.
  Qed.

End FrontEnd.

(** ** The query, in computational form

    One message, one translation, one HTTP/1.1 back end.  Agreement is
    "the back end takes exactly one request": the smuggled request is
    the second one, and a back end that rejects takes none, which is a
    denial of service and not a framing disagreement -- the same reading
    as in [docs/h2-h3-design.md] §7. *)
Definition agrees1 (p : mprofile) (t : tprofile) (b : Profile)
  (fs : list field) (data : list bytes) (tr : list field) : bool :=
  match front_then_back p t b fs data tr with
  | None => true
  | Some r => match fst r with [_] => true | _ => false end
  end.

Definition TAgree (p : mprofile) (t : tprofile) (b : Profile) : Prop :=
  forall fs data tr, agrees1 p t b fs data tr = true.

(** Note that [agrees1] counts a back end that answers 400 as a
    disagreement, so [TAgree] fails at every value of the slice on a
    request without [:authority] (no Host after translation,
    [DowngradeAgree.ex_no_authority_rejected]).  The positive results are
    therefore stated for clean translations
    ([DowngradeAgree.tagree_on_clean]) and for the translator that checks
    cleanliness itself ([DowngradeAgree.tagree_chk_from_data], which
    holds for every message and back-end profile). *)

(** ** The message points drop out of the search

    Strictness only removes inputs from the front end's domain, so
    agreement is inherited by every stricter message profile. *)
Theorem tagree_stricter p p' t b :
  mp_le p p' = true -> TAgree p t b -> TAgree p' t b.
Proof.
  intros Hle H fs data tr.
  unfold agrees1, front_then_back.
  destruct (accept p' fs data tr) as [q|] eqn:E; [|reflexivity].
  specialize (H fs data tr). unfold agrees1, front_then_back in H.
  rewrite (accept_monotone p p' fs data tr q Hle E) in H. exact H.
Qed.

(** [H2Msg.p_loose] is the bottom of [mp_le]: the MUST minimum of
    RFC 9113 §8.2.1 at both validation points, pseudo-header values
    checked as field values only, and no Host/[:authority] comparison. *)
Lemma mp_le_loosest p : mp_le p_loose p = true.
Proof. destruct p as [a b c d]; destruct a, b, c, d; reflexivity. Qed.

(** So the four message coordinates can be fixed at their loosest value:
    searching them adds nothing.  This is the step that cuts the slice
    from twelve points to eight. *)
Theorem m_slice_irrelevant t b :
  TAgree p_loose t b <-> (forall p, TAgree p t b).
Proof.
  split.
  - intros H p. exact (tagree_stricter p_loose p t b (mp_le_loosest p) H).
  - intros H. exact (H p_loose).
Qed.

Corollary counterexample_at_loosest t b :
  (exists p, ~ TAgree p t b) -> ~ TAgree p_loose t b.
Proof.
  intros [p Hp] H. apply Hp.
  exact (tagree_stricter p_loose p t b (mp_le_loosest p) H).
Qed.

(** ** The points with a single RFC value

    Six points of the catalogue have [unit] as their RFC choice type:
    the clause leaves no freedom, and the point exists only to carry
    deviations ([Downgrade.DevVocab]).  Enumerating them is enumerating
    one value.  [H3AuthorityHostAgree] also admits a single conforming
    value, but its type is [bool], shared with [H2HostAuthorityCheck], so
    it is cut by its predicate instead
    ([Downgrade.h3_host_rfc_strictly_stronger]). *)
Theorem rigid_points :
  (forall c1 c2 : XRfcChoice (XH2 H2ConnSpecificFields), c1 = c2)
  /\ (forall c1 c2 : XRfcChoice (XH2 H2TrailerPseudo), c1 = c2)
  /\ (forall c1 c2 : XRfcChoice (XH2 H2TeValue), c1 = c2)
  /\ (forall c1 c2 : XRfcChoice (XH3 H3TruncatedLastFrame), c1 = c2)
  /\ (forall c1 c2 : XRfcChoice (XT TCookieJoin), c1 = c2)
  /\ (forall c1 c2 : XRfcChoice (XT THostFromAuthority), c1 = c2).
Proof. repeat split; intros c1 c2; destruct c1, c2; reflexivity. Qed.

(** ** The slice

    What survives the three cuts above, among the H2, H3 and T points.
    The H1 points are not here: they belong to the back end's
    [Spec.Profile], and [Ambiguity.req_unique] already settles them. *)
Definition rfc_slice : list XPoint :=
  [ XT TTargetForm
  ; XT TPathReencode
  ; XT TMethodRecheck
  ; XT TTrailers
  ; XT TBodyFraming
  ; XT TConnectionFields
  ; XH2 H2ClCheckTiming
  ; XH3 H3ClCheckTiming ].

Theorem rfc_slice_count : length rfc_slice = 8.
Proof. reflexivity. Qed.

(** The slice is sound against the impact annotation: no point in it was
    classified as unable to move a boundary. *)
Theorem rfc_slice_matters k : In k rfc_slice -> impact k <> INone.
Proof.
  intros H. repeat (destruct H as [<-|H]; [discriminate|]). contradiction.
Qed.

(** Seven of the eight are translation points, and six of those have no
    clause at all behind them; see [docs/h2-h3-design.md] §7 for why the
    ambiguity is expected to live exactly there. *)
Definition is_t (k : XPoint) : bool :=
  match k with XT _ => true | _ => false end.

Theorem rfc_slice_mostly_translation :
  length (filter is_t rfc_slice) = 6.
Proof. reflexivity. Qed.

(** ** The slice is not vacuous

    [TBodyFraming] cannot be dropped: at [BfClVerbatim] the query fails
    on the witness of [H2Trans.ex_cl_verbatim_smuggles], and at
    [BfClFromData] the same input agrees.  So the coordinate changes the
    answer, which is what justifies keeping it in the slice. *)
Theorem slice_needs_body_framing : ~ TAgree p_loose t_verbatim lenient.
Proof.
  intros H. specialize (H fl_post_nocl [evil_request] []).
  vm_compute in H. discriminate.
Qed.

Example body_framing_other_value_agrees :
  agrees1 p_loose t_base lenient fl_post_nocl [evil_request] [] = true.
Proof. vm_compute. reflexivity. Qed.
