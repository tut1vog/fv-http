(** * HTTP/3 message semantics (H3-S3)

    Stage H3-S3 of [docs/h3-requirements.md]: RFC 9114 §4.1, §4.1.2, §4.2,
    §4.3, §4.3.1, §4.3.2, §4.4 and §10.3.  Most of it is the HTTP/2
    message layer verbatim -- the projection, the field checks and the
    pseudo-header checks of [H2Msg], the response direction and CONNECT
    of [H2Resp] -- because that is exactly what
    [H3Wire.mp_h3_conforming] was for: HTTP/3 is HTTP/2's message layer
    with less freedom, so the strict end of the HTTP/2 profile lattice is
    the HTTP/3 reading.

    Three things are genuinely HTTP/3's own and are added here:

    - the Host / [:authority] agreement, which RFC 9113 §8.3.1 states as
      a SHOULD and RFC 9114 §4.3.1 as a MUST ("If both fields are
      present, they MUST contain the same value").  So an HTTP/3
      conforming profile must have [mp_host_check] set, which RFC 9113
      leaves free: [h3_strictly_stronger_at_host].  This is a third
      cross-version asymmetry, after the two [H3Wire] records.
    - §4.3.1's requirement that a scheme with a mandatory authority
      component come with an authority, from either source.
    - the error codes: everything malformed is a *stream* error of type
      H3_MESSAGE_ERROR (§4.1.2), and the CONNECT stream's frame rule is a
      *connection* error of type H3_FRAME_UNEXPECTED (§4.4). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Downgrade H2Wire H2Frame H2Msg H2Resp H3Wire
                           H3Frame.
Import ListNotations.

(** ** Conforming profiles

    [H3Wire.mp_h3_conforming] pins the two validation points and the
    pseudo-header level.  RFC 9114 §4.3.1 pins one more. *)
Definition h3_mp_ok (p : mprofile) : bool :=
  mp_h3_conforming p && mp_host_check p.

Theorem h3_mp_ok_forces_host_check p :
  h3_mp_ok p = true -> mp_host_check p = true.
Proof.
  unfold h3_mp_ok. intros H. apply andb_prop in H. apply H.
Qed.

Theorem h3_mp_ok_is_h3_conforming p :
  h3_mp_ok p = true -> mp_h3_conforming p = true.
Proof.
  unfold h3_mp_ok. intros H. apply andb_prop in H. apply H.
Qed.

(** The Host check is the asymmetry: a profile may be strict about names,
    values and pseudo-header syntax -- so RFC 9113 conforming at its
    strictest -- and still not treat a disagreeing Host as malformed,
    which RFC 9114 forbids. *)
Theorem h3_strictly_stronger_at_host :
  exists p, mp_h3_conforming p = true /\ h3_mp_ok p = false.
Proof.
  exists (mkMProfile VFull VFull PlSyntax false). split; reflexivity.
Qed.

(** ** Schemes with a mandatory authority component (§4.3.1) *)
Definition http_scheme : bytes := [x68; x74; x74; x70].
Definition https_scheme : bytes := [x68; x74; x74; x70; x73].

Definition mandatory_authority (s : bytes) : bool :=
  bytes_eqb s http_scheme || bytes_eqb s https_scheme.

Definition host_fields (fs : list field) : list field :=
  filter (fun f => bytes_eqb (fst f) host_name) fs.

Definition authority_present (q : h2req) : bool :=
  match q_authority q with
  | Some _ => true
  | None => negb (Nat.eqb (length (host_fields (q_fields q))) 0)
  end.

(** §4.3.1: "If these fields are present, they MUST NOT be empty." *)
Definition nonempty_authority (q : h2req) : bool :=
  (match q_authority q with
   | None => true
   | Some a => negb (Nat.eqb (length a) 0)
   end)
  && forallb (fun f => negb (Nat.eqb (length (snd f)) 0))
             (host_fields (q_fields q)).

(** §4.3.1: "If both fields are present, they MUST contain the same
    value."  The same value, byte for byte: stricter than RFC 9113's
    comparison of the entities after normalization ([H2Msg.host_agrees_n]),
    one more place where HTTP/3 leaves less freedom. *)
Definition h3_authority_ok (q : h2req) : bool :=
  (negb (mandatory_authority (q_scheme q)) || authority_present q)
  && nonempty_authority q
  && host_agrees (q_authority q) (q_fields q).

(** ** The HTTP/3 message layer

    [H2Msg.accept] already enforces the projection, the field checks, the
    content-length consistency and -- when [mp_host_check] is set -- the
    Host agreement.  HTTP/3 adds [h3_authority_ok]. *)
Definition h3_accept (p : mprofile) (fs : list field) (data : list bytes)
                     (tr : list field) : option h2req :=
  match accept p fs data tr with
  | None => None
  | Some q => if h3_authority_ok q then Some q else None
  end.

(** HTTP/3 accepts a subset of what HTTP/2 accepts, and when it accepts,
    it produces the same request: the added clauses only reject. *)
Theorem h3_accept_refines_h2 p fs data tr q :
  h3_accept p fs data tr = Some q -> accept p fs data tr = Some q.
Proof.
  unfold h3_accept. destruct (accept p fs data tr) as [q'|] eqn:A; [|discriminate].
  destruct (h3_authority_ok q'); [intros H; exact H|discriminate].
Qed.

Theorem h3_accept_profile_free p1 p2 fs data tr q1 q2 :
  h3_accept p1 fs data tr = Some q1 ->
  h3_accept p2 fs data tr = Some q2 ->
  q1 = q2.
Proof.
  intros H1 H2.
  apply h3_accept_refines_h2 in H1. apply h3_accept_refines_h2 in H2.
  exact (accept_profile_free _ _ _ _ _ _ _ H1 H2).
Qed.

(** ** Malformed is a stream error (§4.1.2)

    "Malformed requests or responses that are detected MUST be treated as
    a stream error of type H3_MESSAGE_ERROR."  Unlike the frame and
    stream layers, where every verdict kills the connection, nothing at
    the message layer does -- so a malformed message cannot be used to
    take down a connection carrying other requests. *)
Inductive h3msgv := MvAccept (q : h2req) | MvMalformed.

Definition h3_msg_verdict (p : mprofile) (fs : list field) (data : list bytes)
                          (tr : list field) : h3msgv :=
  match h3_accept p fs data tr with
  | Some q => MvAccept q
  | None => MvMalformed
  end.

Definition msg_err (v : h3msgv) : option h3err :=
  match v with
  | MvAccept _ => None
  | MvMalformed => Some H3_MESSAGE_ERROR
  end.

Definition stream_error (e : h3err) : bool :=
  match e with H3_MESSAGE_ERROR => true | _ => false end.

Theorem h3_malformed_is_stream_error p fs data tr e :
  msg_err (h3_msg_verdict p fs data tr) = Some e -> stream_error e = true.
Proof.
  unfold msg_err, h3_msg_verdict. destruct (h3_accept p fs data tr);
    [discriminate|intros H; injection H as <-; reflexivity].
Qed.

Theorem h3_malformed_never_connection_error p fs data tr :
  msg_err (h3_msg_verdict p fs data tr) <> Some H3_FRAME_UNEXPECTED
  /\ msg_err (h3_msg_verdict p fs data tr) <> Some H3_CLOSED_CRITICAL_STREAM.
Proof.
  unfold msg_err, h3_msg_verdict. destruct (h3_accept p fs data tr);
    split; discriminate.
Qed.

(** An intermediary cannot forward what it did not accept (§4.1.2), and a
    client cannot accept a malformed response: both are the statement
    that the layer yields no message at all in that case. *)
Theorem malformed_yields_no_message p fs data tr :
  h3_msg_verdict p fs data tr = MvMalformed -> h3_accept p fs data tr = None.
Proof.
  unfold h3_msg_verdict. destruct (h3_accept p fs data tr);
    [discriminate|intros _; reflexivity].
Qed.

(** ** Pseudo-header fields (§4.3) *)

(** §4.3: "Endpoints MUST NOT generate pseudo-header fields other than
    those defined in this document", and §4.3's "undefined or invalid
    pseudo-header fields" are malformed.  A request direction knows four
    names; anything else with a leading colon is rejected whatever its
    position. *)
Theorem undefined_pseudo_is_malformed n v fs data tr :
  is_pseudo n = true -> pkind_of n = None ->
  project ((n, v) :: fs) data tr = None.
Proof.
  intros P K. unfold project.
  destruct (existsb (fun f => is_pseudo (fst f)) tr); [reflexivity|].
  cbn [split_pseudo]. rewrite P, K. reflexivity.
Qed.

(** §4.3: "Pseudo-header fields defined for requests MUST NOT appear in
    responses; pseudo-header fields defined for responses MUST NOT appear
    in requests."  [:status] in the request direction is one of those
    undefined names. *)
Theorem status_in_request_is_malformed v fs data tr :
  project ((status_name, v) :: fs) data tr = None.
Proof.
  apply undefined_pseudo_is_malformed; reflexivity.
Qed.

(** §4.3: "Pseudo-header fields MUST NOT appear in trailer sections." *)
Theorem pseudo_in_trailers_is_malformed fs data tr :
  existsb (fun f => is_pseudo (fst f)) tr = true ->
  project fs data tr = None.
Proof. intros H. unfold project. rewrite H. reflexivity. Qed.

(** ** A second request on a stream is never accepted (§4.1)

    "A client MUST send only a single request on a given stream" and a
    receiver treats more as malformed.  [h3_read] is the whole request
    reader for one stream: frames ([H3Wire.h3_front]), the field-section
    decoder [dec] (QPACK, a parameter here as HPACK is in [Locality]),
    then [h3_accept].  A second request's header section carries its
    pseudo-header fields; [H3Wire.h3_second_headers_fate] says it is a
    frame error or the trailer section, and in the trailer section a
    pseudo-header field is malformed (§4.3).  So the two separate
    theorems -- three HEADERS are a frame error, pseudo-headers in
    trailers are malformed -- compose: no decoder and no profile accept
    a stream carrying a second request.  The error is not always the
    same: H3_FRAME_UNEXPECTED when the frame sequence is already wrong,
    a malformed message (H3_MESSAGE_ERROR, §4.1.2) otherwise. *)
Definition h3_read (reject : nat -> bool) (dec : bytes -> option (list field))
  (p : mprofile) (ended : bool) (x : bytes) : option h2req :=
  match h3_front reject ended x with
  | NOk m =>
      match dec (n_header m) with
      | None => None
      | Some hs =>
          match n_trailer m with
          | None => h3_accept p hs (n_data m) []
          | Some t =>
              match dec t with
              | None => None
              | Some tr => h3_accept p hs (n_data m) tr
              end
          end
      end
  | _ => None
  end.

Theorem h3_second_request_never_accepted reject dec p ended x fs h :
  h3_frames reject x = HOk fs ->
  nth_error (headers_payloads fs) 1 = Some h ->
  (forall tr, dec h = Some tr -> existsb (fun f => is_pseudo (fst f)) tr = true) ->
  h3_read reject dec p ended x = None.
Proof.
  intros F N P. unfold h3_read.
  destruct (h3_second_headers_fate reject ended x fs h F N) as [E|[E|[m [E T]]]];
    rewrite E; [reflexivity|reflexivity|].
  destruct (dec (n_header m)) as [hs|]; [|reflexivity].
  rewrite T. destruct (dec h) as [tr|] eqn:D; [|reflexivity].
  unfold h3_accept, accept.
  rewrite (pseudo_in_trailers_is_malformed hs (n_data m) tr (P tr eq_refl)).
  reflexivity.
Qed.

(** ** The whole outcome of a request stream (T02)

    [h3_read] answers one question -- was a request accepted -- and so
    returns [None] for a stream that is still open, a frame error, a
    field section that does not decode and a malformed message alike.
    The third external review (T02) asked for the reader to keep these
    apart, as the HTTP/1.1 reader does with accept / reject / need-more.
    [h3_outcome] is that reader; [h3_read] is its projection onto
    acceptance ([h3_read_is_projection]), so every theorem about
    [h3_read] is a theorem about [h3_outcome] too.

    - [OWait]: the stream has not ended and no error has been found;
    - [OFrameErr e]: a connection error of the frame layer,
      H3_FRAME_UNEXPECTED (wrong frame sequence or a frame type the
      receiver rejects, §4.1, §7.2) or H3_FRAME_ERROR (ended inside a
      frame, §7.1);
    - [OIncomplete]: the stream ended before any HEADERS frame,
      H3_REQUEST_INCOMPLETE (§4.1);
    - [ODecodeErr]: a field section the decoder [dec] cannot decode --
      for QPACK a connection error of type QPACK_DECOMPRESSION_FAILED
      (RFC 9204 §2.2); [dec] is a parameter here, so the code is the
      decoder's;
    - [OMalformed]: a malformed message, the stream error
      H3_MESSAGE_ERROR (§4.1.2);
    - [OAccept q]: the request. *)
Inductive h3out :=
| OWait
| OFrameErr (e : h3err)
| OIncomplete
| ODecodeErr
| OMalformed
| OAccept (q : h2req)
| OBlocked.     (** waiting for another stream: the QPACK encoder stream (U01) *)

Definition h3_outcome (reject : nat -> bool) (dec : bytes -> option (list field))
  (p : mprofile) (ended : bool) (x : bytes) : h3out :=
  match h3_front reject ended x with
  | NOpen => OWait
  | NErr => OFrameErr H3_FRAME_UNEXPECTED
  | NTrunc => OFrameErr H3_FRAME_ERROR
  | NIncomplete => OIncomplete
  | NOk m =>
      match dec (n_header m),
            match n_trailer m with None => Some [] | Some t => dec t end with
      | Some hs, Some tr =>
          match h3_accept p hs (n_data m) tr with
          | Some q => OAccept q
          | None => OMalformed
          end
      | _, _ => ODecodeErr
      end
  end.

Definition out_accepted (o : h3out) : option h2req :=
  match o with OAccept q => Some q | _ => None end.

Theorem h3_read_is_projection reject dec p ended x :
  h3_read reject dec p ended x = out_accepted (h3_outcome reject dec p ended x).
Proof.
  unfold h3_read, h3_outcome.
  destruct (h3_front reject ended x) as [m| | | |]; try reflexivity.
  destruct (dec (n_header m)) as [hs|]; [|reflexivity].
  destruct (n_trailer m) as [t|]; [destruct (dec t) as [tr|]; [|reflexivity]|];
    cbv beta iota; destruct (h3_accept _ _ _ _); reflexivity.
Qed.

(** Progress: once the stream has ended, the reader has decided. *)
Theorem h3_outcome_progress reject dec p x :
  h3_outcome reject dec p true x <> OWait.
Proof.
  unfold h3_outcome. pose proof (h3_front_ended_decides reject x) as D.
  destruct (h3_front reject true x) as [m| | | |]; try discriminate;
    [|intros _; apply D; reflexivity].
  destruct (dec (n_header m)), (match n_trailer m with None => Some [] | Some t => dec t end);
    try discriminate; cbv beta iota; destruct (h3_accept _ _ _ _); discriminate.
Qed.

Theorem h3_outcome_wait_iff reject dec p ended x :
  h3_outcome reject dec p ended x = OWait <-> h3_front reject ended x = NOpen.
Proof.
  unfold h3_outcome. split; [|intros ->; reflexivity].
  destruct (h3_front reject ended x) as [m| | | |]; try discriminate; [|intros _; reflexivity].
  destruct (dec (n_header m)), (match n_trailer m with None => Some [] | Some t => dec t end);
    try discriminate; cbv beta iota; destruct (h3_accept _ _ _ _); discriminate.
Qed.

Theorem h3_outcome_wait_not_ended reject dec p ended x :
  h3_outcome reject dec p ended x = OWait -> ended = false.
Proof.
  intros H. apply h3_outcome_wait_iff in H. exact (h3_front_open_not_ended _ _ _ H).
Qed.

(** T01 at this level: a stream that ends cleanly inside a frame is a
    frame error -- H3_FRAME_ERROR, or H3_FRAME_UNEXPECTED if a rejected
    frame type came before the truncated frame -- never "waiting". *)
Theorem h3_outcome_truncated reject dec p x :
  h3_scan true x = SErr H3_FRAME_ERROR ->
  h3_outcome reject dec p true x = OFrameErr H3_FRAME_ERROR
  \/ h3_outcome reject dec p true x = OFrameErr H3_FRAME_UNEXPECTED.
Proof.
  intros H. unfold h3_outcome.
  destruct (h3_front_truncation_agrees reject x H) as [E|E]; rewrite E; [left|right]; reflexivity.
Qed.

Theorem h3_outcome_truncated_open reject dec p x :
  h3_frames reject x = HTrunc -> h3_assemble false (h3_done reject x) <> NErr ->
  h3_outcome reject dec p false x = OWait.
Proof. intros H N. unfold h3_outcome. rewrite (h3_front_trunc_open _ _ H N). reflexivity. Qed.

(** Which errors are the connection's and which the stream's: the
    frame layer and the decoder close the connection, an incomplete or
    malformed request only its stream (§4.1, §4.1.2). *)
Definition out_kills_connection (o : h3out) : bool :=
  match o with OFrameErr _ | ODecodeErr => true | _ => false end.

Theorem h3_outcome_malformed_is_message_error reject dec p ended x :
  h3_outcome reject dec p ended x = OMalformed ->
  exists m hs tr, h3_front reject ended x = NOk m
    /\ msg_err (h3_msg_verdict p hs (n_data m) tr) = Some H3_MESSAGE_ERROR.
Proof.
  unfold h3_outcome. destruct (h3_front reject ended x) as [m| | | |]; try discriminate.
  destruct (dec (n_header m)) as [hs|];
    destruct (match n_trailer m with None => Some [] | Some t => dec t end) as [tr|];
    try discriminate.
  cbv beta iota. destruct (h3_accept p hs (n_data m) tr) eqn:A; [discriminate|].
  intros _. exists m, hs, tr. split; [reflexivity|].
  unfold msg_err, h3_msg_verdict. rewrite A. reflexivity.
Qed.

(** T02: a second request on a stream that has ended is an *error*, not
    merely "not accepted": a frame error when the frame sequence already
    shows it, otherwise the second header section is the trailer
    section, which either does not decode or is malformed. *)
Theorem h3_second_request_is_error reject dec p x fs h :
  h3_frames reject x = HOk fs ->
  nth_error (headers_payloads fs) 1 = Some h ->
  (forall tr, dec h = Some tr -> existsb (fun f => is_pseudo (fst f)) tr = true) ->
  h3_outcome reject dec p true x = OFrameErr H3_FRAME_UNEXPECTED
  \/ h3_outcome reject dec p true x = ODecodeErr
  \/ h3_outcome reject dec p true x = OMalformed.
Proof.
  intros F N P. unfold h3_outcome.
  destruct (h3_second_headers_fate_ended reject x fs h F N) as [E|[m [E T]]];
    rewrite E; [left; reflexivity|right].
  rewrite T. cbv beta iota.
  destruct (dec (n_header m)) as [hs|]; [|left; reflexivity].
  destruct (dec h) as [tr|] eqn:D; [|left; reflexivity].
  right. cbv beta iota. unfold h3_accept, accept.
  rewrite (pseudo_in_trailers_is_malformed hs (n_data m) tr (P tr eq_refl)).
  reflexivity.
Qed.

(** On a stream that has not ended yet the same input may still be
    waiting -- but it is never accepted. *)
Theorem h3_second_request_open reject dec p ended x fs h :
  h3_frames reject x = HOk fs ->
  nth_error (headers_payloads fs) 1 = Some h ->
  (forall tr, dec h = Some tr -> existsb (fun f => is_pseudo (fst f)) tr = true) ->
  forall q, h3_outcome reject dec p ended x <> OAccept q.
Proof.
  intros F N P q E.
  pose proof (h3_second_request_never_accepted reject dec p ended x fs h F N P) as R.
  rewrite h3_read_is_projection, E in R. discriminate.
Qed.

(** ** Field sections that wait for the encoder stream (U01)

    [h3_outcome] takes the field-section decoder as
    [bytes -> option (list field)]: decoded or failed.  A QPACK decoder
    has a third answer -- the section is blocked until the encoder stream
    delivers the entries it references (RFC 9204 §2.1.2, §2.2.1;
    [Qpack.secv]'s [SecBlocked]) -- so a request stream that has ended
    may still be waiting, on another stream.  The fourth external review
    (U01) pointed out that [h3_outcome_progress] therefore only speaks of
    decoders that never block.  [h3_outcome_q] takes a three-way decoder
    and has a sixth outcome, [OBlocked]: waiting for the encoder stream,
    as opposed to [OWait], waiting for request-stream bytes.

    - [h3_outcome_is_q]: [h3_outcome] is the special case of a decoder
      that never blocks, so every theorem about it is one about
      [h3_outcome_q] for such decoders;
    - [h3_q_progress]: once the request stream has ended the reader never
      waits for request-stream bytes; [h3_q_ended_outcomes]: it has
      decided, or it waits for the encoder stream, and only a blocked
      field section of this stream makes it wait ([h3_q_blocked_why]);
    - [h3_q_final_stable], [h3_q_unblocked_decides]: against a decoder
      whose answers other than "blocked" do not change as the encoder
      stream advances (a section is decoded once), a decided outcome
      stays decided, and once no field section of the stream is blocked
      the outcome is decided.  For QPACK, a section is blocked exactly
      while the Insert Count is below its Required Insert Count
      ([Qpack.qsection_blocked_iff]), and stops being blocked as inserts
      arrive ([Qpack.qsection_unblocks]). *)
Inductive qdec := QdOk (fs : list field) | QdBlocked | QdErr.

Definition lift_dec (dec : bytes -> option (list field)) (ord : nat) (y : bytes) : qdec :=
  match dec y with Some fs => QdOk fs | None => QdErr end.

Definition h3_msg_out (p : mprofile) (hs : list field) (data : list bytes) (tr : list field) : h3out :=
  match h3_accept p hs data tr with Some q => OAccept q | None => OMalformed end.

Definition h3_outcome_q (reject : nat -> bool) (dq : nat -> bytes -> qdec)
  (p : mprofile) (ended : bool) (x : bytes) : h3out :=
  match h3_front reject ended x with
  | NOpen => OWait
  | NErr => OFrameErr H3_FRAME_UNEXPECTED
  | NTrunc => OFrameErr H3_FRAME_ERROR
  | NIncomplete => OIncomplete
  | NOk m =>
      match dq 0 (n_header m) with
      | QdBlocked => OBlocked
      | QdErr => ODecodeErr
      | QdOk hs =>
          match n_trailer m with
          | None => h3_msg_out p hs (n_data m) []
          | Some t =>
              match dq 1 t with
              | QdBlocked => OBlocked
              | QdErr => ODecodeErr
              | QdOk tr => h3_msg_out p hs (n_data m) tr
              end
          end
      end
  end.

Theorem h3_outcome_is_q reject dec p ended x :
  h3_outcome reject dec p ended x = h3_outcome_q reject (lift_dec dec) p ended x.
Proof.
  unfold h3_outcome, h3_outcome_q, lift_dec, h3_msg_out.
  destruct (h3_front reject ended x) as [m| | | |]; try reflexivity.
  destruct (dec (n_header m)) as [hs|]; [|destruct (n_trailer m); reflexivity].
  destruct (n_trailer m) as [t|]; [destruct (dec t)|]; reflexivity.
Qed.

Lemma h3_msg_out_decided p hs data tr :
  h3_msg_out p hs data tr <> OWait /\ h3_msg_out p hs data tr <> OBlocked.
Proof. unfold h3_msg_out. destruct (h3_accept p hs data tr); split; discriminate. Qed.

Theorem h3_q_progress reject dq p x : h3_outcome_q reject dq p true x <> OWait.
Proof.
  unfold h3_outcome_q. pose proof (h3_front_ended_decides reject x) as D.
  destruct (h3_front reject true x) as [m| | | |]; try discriminate;
    [|intros _; apply D; reflexivity].
  destruct (dq 0 (n_header m)) as [hs| |]; try discriminate.
  destruct (n_trailer m) as [t|]; [destruct (dq 1 t) as [tr| |]; try discriminate|];
    apply h3_msg_out_decided.
Qed.

Theorem h3_q_blocked_why reject dq p ended x :
  h3_outcome_q reject dq p ended x = OBlocked ->
  exists m, h3_front reject ended x = NOk m
    /\ (dq 0 (n_header m) = QdBlocked
        \/ exists hs t, dq 0 (n_header m) = QdOk hs /\ n_trailer m = Some t /\ dq 1 t = QdBlocked).
Proof.
  unfold h3_outcome_q. destruct (h3_front reject ended x) as [m| | | |]; try discriminate.
  intros H. exists m. split; [reflexivity|].
  destruct (dq 0 (n_header m)) as [hs| |] eqn:Dh; [|left; reflexivity|discriminate].
  right. destruct (n_trailer m) as [t|] eqn:T; [|exfalso; exact (proj2 (h3_msg_out_decided _ _ _ _) H)].
  destruct (dq 1 t) eqn:Dt; [exfalso; exact (proj2 (h3_msg_out_decided _ _ _ _) H)| |discriminate].
  exists hs, t. repeat split; assumption.
Qed.

(** After the end of the request stream: decided, or waiting for the
    encoder stream -- and with a decoder that never blocks, decided. *)
Theorem h3_q_ended_outcomes reject dq p x :
  h3_outcome_q reject dq p true x = OBlocked
  \/ (h3_outcome_q reject dq p true x <> OWait /\ h3_outcome_q reject dq p true x <> OBlocked).
Proof.
  destruct (h3_outcome_q reject dq p true x) eqn:E; try (right; split; discriminate).
  - exfalso. exact (h3_q_progress reject dq p x E).
  - left. reflexivity.
Qed.

Theorem h3_q_never_blocked reject dq p ended x :
  (forall o y, dq o y <> QdBlocked) -> h3_outcome_q reject dq p ended x <> OBlocked.
Proof.
  intros N B. destruct (h3_q_blocked_why _ _ _ _ _ B) as (m & _ & [E|(hs & t & _ & _ & E)]);
    exact (N _ _ E).
Qed.

(** [dq2] is [dq1] later on the connection: every answer of [dq1] other
    than "blocked" is kept.  This is a hypothesis here; [QpackH3] proves
    it for a concrete QPACK decoder connection that decodes each section
    once, on delivery ([QpackH3.qc_dec_later]), and shows that it fails
    for a decoder that re-decodes the same bytes against the later table
    ([QpackH3.redecode_breaks_dec_later]). *)
Definition dec_later (dq1 dq2 : nat -> bytes -> qdec) : Prop :=
  forall o y, dq1 o y <> QdBlocked -> dq2 o y = dq1 o y.

Theorem h3_q_final_stable reject dq1 dq2 p ended x :
  dec_later dq1 dq2 ->
  h3_outcome_q reject dq1 p ended x <> OBlocked ->
  h3_outcome_q reject dq2 p ended x = h3_outcome_q reject dq1 p ended x.
Proof.
  intros L. unfold h3_outcome_q.
  destruct (h3_front reject ended x) as [m| | | |]; try reflexivity.
  destruct (dq1 0 (n_header m)) as [hs| |] eqn:D1; [| intros N; exfalso; exact (N eq_refl)|].
  - rewrite (L _ _ ltac:(rewrite D1; discriminate)), D1.
    destruct (n_trailer m) as [t|]; [|reflexivity].
    destruct (dq1 1 t) as [tr| |] eqn:T1; [| intros N; exfalso; exact (N eq_refl)|];
      rewrite (L _ _ ltac:(rewrite T1; discriminate)), T1; reflexivity.
  - rewrite (L _ _ ltac:(rewrite D1; discriminate)), D1. reflexivity.
Qed.

Theorem h3_q_unblocked_decides reject dq p x :
  (forall m, h3_front reject true x = NOk m ->
     dq 0 (n_header m) <> QdBlocked /\ forall t, n_trailer m = Some t -> dq 1 t <> QdBlocked) ->
  h3_outcome_q reject dq p true x <> OWait /\ h3_outcome_q reject dq p true x <> OBlocked.
Proof.
  intros H. split; [apply h3_q_progress|]. intros B.
  destruct (h3_q_blocked_why _ _ _ _ _ B) as (m & F & [E|(hs & t & _ & T & E)]);
    destruct (H m F) as [Hh Ht]; [exact (Hh E)|exact (Ht t T E)].
Qed.

(** §4.3: "All pseudo-header fields MUST appear in the header section
    before regular header fields", and one after a regular field is
    malformed. *)
Theorem pseudo_after_regular_is_malformed n v m w fs data tr :
  is_pseudo n = false -> is_pseudo m = true ->
  project ((n, v) :: (m, w) :: fs) data tr = None.
Proof.
  intros Pn Pm. unfold project.
  destruct (existsb (fun f => is_pseudo (fst f)) tr); [reflexivity|].
  cbn [split_pseudo]. rewrite Pn, Pm. reflexivity.
Qed.

(** §4.3.1: "All HTTP/3 requests MUST include exactly one value for the
    :method, :scheme, and :path pseudo-header fields" -- a missing one is
    malformed, and a repeated one is too, because [ps_add] refuses it. *)
Theorem missing_pseudo_is_malformed fs data tr :
  (match split_pseudo false ps_empty fs with
   | None => True
   | Some (ps, _) => ps_method ps = None \/ ps_scheme ps = None
                     \/ ps_path ps = None
   end) ->
  existsb (fun f => is_pseudo (fst f)) tr = false ->
  project fs data tr = None.
Proof.
  intros H T. unfold project. rewrite T.
  destruct (split_pseudo false ps_empty fs) as [[ps regular]|] eqn:S;
    [|reflexivity].
  destruct (ps_method ps) eqn:M; destruct (ps_scheme ps) eqn:Sc;
    destruct (ps_path ps) eqn:Pa; try reflexivity;
    destruct H as [H|[H|H]]; congruence.
Qed.

Theorem repeated_pseudo_is_malformed k v w p :
  ps_add k v p = None \/ (exists p', ps_add k v p = Some p'
                                     /\ ps_add k w p' = None).
Proof.
  destruct k, p as [m s a q].
  - destruct m; [left; reflexivity|].
    right. exists (mkPseudos (Some v) s a q). split; reflexivity.
  - destruct s; [left; reflexivity|].
    right. exists (mkPseudos m (Some v) a q). split; reflexivity.
  - destruct a; [left; reflexivity|].
    right. exists (mkPseudos m s (Some v) q). split; reflexivity.
  - destruct q; [left; reflexivity|].
    right. exists (mkPseudos m s a (Some v)). split; reflexivity.
Qed.

(** §4.3.1: ":path MUST NOT be empty", and §4.3.1's authority "MUST NOT
    include the deprecated userinfo subcomponent".  Both are the
    [PlSyntax] level, which every HTTP/3 conforming profile has. *)
Theorem empty_path_is_malformed p fs data tr q :
  mp_h3_conforming p = true -> project fs data tr = Some q ->
  q_path q = [] -> accept p fs data tr = None.
Proof.
  intros C PR E. unfold mp_h3_conforming in C.
  destruct (mp_name p), (mp_value p), (mp_pseudo p) eqn:L; try discriminate.
  unfold accept. rewrite PR. unfold guards. rewrite L.
  unfold pseudo_checks. cbn [pseudo_value_ok]. rewrite E.
  unfold path_syntax. cbn [andb].
  rewrite andb_false_r, andb_false_l, andb_false_r. reflexivity.
Qed.

Lemma authority_syntax_userinfo a : In x40 a -> authority_syntax a = false.
Proof.
  unfold authority_syntax. induction a as [|b a' IH]; [inversion 1|].
  intros U. cbn [forallb]. destruct U as [E|U'].
  - subst b. rewrite (proj2 (byte_eqb_eq x40 x40) eq_refl).
    cbn [negb andb]. rewrite andb_false_r. reflexivity.
  - rewrite (IH U'), andb_false_r. reflexivity.
Qed.

Theorem userinfo_in_authority_is_malformed p fs data tr q a :
  mp_h3_conforming p = true -> project fs data tr = Some q ->
  q_authority q = Some a -> In x40 a -> accept p fs data tr = None.
Proof.
  intros C PR A U. unfold mp_h3_conforming in C.
  destruct (mp_name p), (mp_value p), (mp_pseudo p) eqn:L; try discriminate.
  unfold accept. rewrite PR. unfold guards. rewrite L.
  unfold pseudo_checks. rewrite A. cbn [pseudo_value_ok].
  rewrite (authority_syntax_userinfo a U), andb_false_r, andb_false_r.
  reflexivity.
Qed.

(** ** The authority requirement (§4.3.1) *)
Theorem authority_required_for_http p fs data tr q :
  h3_accept p fs data tr = Some q ->
  mandatory_authority (q_scheme q) = true ->
  authority_present q = true.
Proof.
  unfold h3_accept. destruct (accept p fs data tr) as [q'|]; [|discriminate].
  destruct (h3_authority_ok q') eqn:H; [|discriminate].
  intros E. injection E as <-. intros M.
  unfold h3_authority_ok in H. apply andb_prop in H as [H _].
  apply andb_prop in H as [H _].
  rewrite M in H. cbn [negb orb] in H. exact H.
Qed.

Theorem missing_authority_for_http_is_malformed p fs data tr q :
  accept p fs data tr = Some q ->
  mandatory_authority (q_scheme q) = true ->
  authority_present q = false ->
  h3_accept p fs data tr = None.
Proof.
  intros A M P. unfold h3_accept. rewrite A.
  unfold h3_authority_ok. rewrite M, P. cbn [negb orb andb]. reflexivity.
Qed.

Theorem empty_authority_is_malformed p fs data tr q :
  accept p fs data tr = Some q -> q_authority q = Some [] ->
  h3_accept p fs data tr = None.
Proof.
  intros A E. unfold h3_accept. rewrite A.
  unfold h3_authority_ok, nonempty_authority. rewrite E.
  cbn [length Nat.eqb negb andb]. rewrite andb_false_r. reflexivity.
Qed.

(** §4.3.1's Host agreement: the same value, byte for byte. *)
Theorem host_must_match_authority p fs data tr q :
  h3_accept p fs data tr = Some q ->
  host_agrees (q_authority q) (q_fields q) = true.
Proof.
  unfold h3_accept. destruct (accept p fs data tr) as [q'|]; [|discriminate].
  destruct (h3_authority_ok q') eqn:H; [|discriminate].
  intros E. injection E as <-. unfold h3_authority_ok in H.
  apply andb_prop in H as [_ H]. exact H.
Qed.

(** Equivalent but different spellings are one entity for HTTP/2 and
    two values for HTTP/3: "a" and "A:80" over http. *)
Definition q_spellings : h2req :=
  mkH2Req [x47; x45; x54] http_scheme (Some [x61]) [x2f] [(host_name, [x41; COLON; x38; x30])] [] [].

Theorem h3_stricter_than_h2_on_spelling :
  host_agrees_n (q_scheme q_spellings) (q_authority q_spellings) (q_fields q_spellings) = true
  /\ h3_authority_ok q_spellings = false.
Proof. split; vm_compute; reflexivity. Qed.

(** ** The response direction (§4.3.2, §4.1) *)

(** §4.3.2: ":status MUST be included in all responses; otherwise, the
    response is malformed." *)
Theorem response_needs_status p m fs data tr :
  split_status false None fs = None -> accept_resp p m fs data tr = None.
Proof.
  intros S. unfold accept_resp, project_resp. rewrite S.
  destruct (existsb (fun f => is_pseudo (fst f)) tr); reflexivity.
Qed.

(** §4.1: "A response MAY consist of multiple messages when and only when
    one or more interim responses (1xx) precede a final response" --
    unboundedly many, and nothing after the final one. *)
Theorem h3_interim_chain_unbounded n :
  interim_chain n RStart = Some RInterim \/ n = 0.
Proof.
  destruct n as [|n']; [right; reflexivity|left].
  apply interim_responses_unbounded.
Qed.

(** §4.1 says the interim responses precede "a final response", and the
    shared stage machine enforces it: an interim response that ends the
    stream is not accepted ([H2Resp.interim_end_stream_is_malformed]),
    and §4.5 ("HTTP/3 does not support the 101 (Switching Protocols)
    informational status code") is [H2Resp.switching_protocols_rejected]. *)
Theorem h3_interim_needs_final st c :
  (st = RStart \/ st = RInterim) -> informational c = true ->
  resp_headers st true c = None.
Proof. apply interim_end_stream_is_malformed. Qed.

Theorem h3_nothing_after_final c : resp_headers RFinal false c = None.
Proof. apply headers_after_final_is_malformed. Qed.

(** §4.1: "On a given stream, receipt of multiple requests ... MUST be
    treated as malformed."  On the HTTP/3 side the stronger structural
    fact holds: a stream yields at most one request at all
    ([H3Wire.h3_at_most_one_request]), so a second one is not merely
    malformed, it cannot be expressed. *)
Theorem h3_one_request_per_stream reject ended x :
  length (h3_requests reject ended x) <= 1.
Proof. apply h3_at_most_one_request. Qed.

(** §4.1: "Clients MUST NOT discard complete responses as a result of
    having their request terminated abruptly." *)
Theorem h3_reset_keeps_complete_response l :
  rr_stage (rrun_of l) = RDone ->
  rrun_of (l ++ [EvRst NO_ERROR]) = rrun_of l.
Proof. apply rst_no_error_keeps_response. Qed.

(** The clause protects *complete* responses only: a final response
    whose stream has not ended is truncated by the reset.  (An earlier
    version kept it, reading "final headers received" as "complete".) *)
Theorem h3_reset_before_end_loses_response l e :
  rr_stage (rrun_of l) = RFinal ->
  rr_complete (rrun_of (l ++ [EvRst e])) = false.
Proof. intros H. apply (rst_before_end_stream_loses_it l e H). Qed.

(** ** CONNECT (§4.4)

    "A CONNECT request MUST be constructed as follows": no :scheme, no
    :path, an :authority that is the host and port.  Receipt of any other
    known frame type on a CONNECT stream is a *connection* error of type
    H3_FRAME_UNEXPECTED -- the one place where this stage leaves the
    message layer and raises a connection error. *)
Definition h3_connect_frame_verdict (ty : nat) : option h3err :=
  if Nat.eqb ty FT_DATA then None
  else if h3_known_type ty then Some H3_FRAME_UNEXPECTED
  else None.                     (** unknown types are ignored (§9) *)

Theorem connect_allows_only_data ty :
  h3_known_type ty = true -> Nat.eqb ty FT_DATA = false ->
  h3_connect_frame_verdict ty = Some H3_FRAME_UNEXPECTED.
Proof.
  intros K D. unfold h3_connect_frame_verdict. rewrite D, K. reflexivity.
Qed.

Theorem connect_data_ok : h3_connect_frame_verdict FT_DATA = None.
Proof. reflexivity. Qed.

Theorem connect_ignores_unknown_frames ty :
  h3_known_type ty = false -> h3_connect_frame_verdict ty = None.
Proof.
  intros K. unfold h3_connect_frame_verdict, h3_known_type in *.
  destruct (Nat.eqb ty FT_DATA) eqn:D; [reflexivity|].
  unfold h3_known_type. rewrite K. reflexivity.
Qed.

(** A CONNECT request carries no :scheme and no :path (§4.4), which is
    the HTTP/2 projection already proved. *)
Theorem h3_connect_rejects_scheme v fs :
  project_connect ((pname PkMethod, connect_method)
                     :: (pname PkScheme, v) :: fs) = None.
Proof. apply connect_rejects_scheme. Qed.

Theorem h3_connect_rejects_path v fs :
  project_connect ((pname PkMethod, connect_method)
                     :: (pname PkPath, v) :: fs) = None.
Proof. apply connect_rejects_path. Qed.

Theorem h3_connect_needs_authority :
  project_connect [(pname PkMethod, connect_method)] = None.
Proof. apply connect_needs_authority. Qed.

(** ** Field names and values (§4.2 with §10.3) *)

(** §10.3: "Requests or responses containing invalid field names MUST be
    treated as malformed", and the same for a character not permitted in
    a field value.  At [VFull] -- which every HTTP/3 conforming profile
    has -- one bad field in the header section is enough. *)
Theorem invalid_field_rejected p fs data tr q f :
  project fs data tr = Some q -> In f (q_fields q) ->
  name_ok (mp_name p) (fst f) && value_ok (mp_value p) (snd f)
  && field_allowed f = false ->
  accept p fs data tr = None.
Proof.
  intros PR IN BAD. unfold accept. rewrite PR. unfold guards.
  assert (field_checks p (q_fields q) = false) as FC.
  { unfold field_checks. clear PR.
    induction (q_fields q) as [|g gs IH]; [inversion IN|].
    cbn [forallb]. destruct IN as [E|IN'].
    - subst g. rewrite BAD. reflexivity.
    - rewrite (IH IN'), andb_false_r. reflexivity. }
  rewrite FC. cbn [andb]. reflexivity.
Qed.

(** §4.1: "Transfer codings ... are not defined for HTTP/3; the
    Transfer-Encoding header field MUST NOT be used."  It is one of the
    connection-specific names of [H2Msg.conn_specific], so a header
    section carrying it is malformed at every profile, and the verdict is
    a stream error of type H3_MESSAGE_ERROR. *)
Definition te_field_name : bytes :=
  lower [x54; x72; x61; x6e; x73; x66; x65; x72; x2d; x45; x6e; x63; x6f; x64; x69; x6e; x67].

Theorem transfer_encoding_is_malformed p fs data tr q v :
  project fs data tr = Some q -> In (te_field_name, v) (q_fields q) ->
  msg_err (h3_msg_verdict p fs data tr) = Some H3_MESSAGE_ERROR.
Proof.
  intros PR IN.
  assert (A : accept p fs data tr = None).
  { apply (invalid_field_rejected p fs data tr q (te_field_name, v) PR IN).
    unfold field_allowed. cbn [fst]. rewrite andb_false_r. reflexivity. }
  unfold msg_err, h3_msg_verdict, h3_accept. rewrite A. reflexivity.
Qed.

(** ** Worked messages *)

Definition p_h3 : mprofile := mkMProfile VFull VFull PlSyntax true.

Example p_h3_is_conforming : h3_mp_ok p_h3 = true.
Proof. reflexivity. Qed.

Definition f_method : field := (pname PkMethod, [x47; x45; x54]).
Definition f_scheme : field := (pname PkScheme, http_scheme).
Definition f_path : field := (pname PkPath, [x2f]).
Definition f_authority : field := (pname PkAuthority, [x61]).

Example plain_get_accepted :
  h3_accept p_h3 [f_method; f_scheme; f_authority; f_path] [] []
  = Some (mkH2Req [x47; x45; x54] http_scheme (Some [x61]) [x2f] [] [] []).
Proof. vm_compute. reflexivity. Qed.

(** http with neither :authority nor Host: malformed under §4.3.1, while
    the HTTP/2 layer accepts it. *)
Example http_without_authority_rejected :
  h3_accept p_h3 [f_method; f_scheme; f_path] [] [] = None.
Proof. vm_compute. reflexivity. Qed.

Example http_without_authority_accepted_by_h2 :
  accept p_h3 [f_method; f_scheme; f_path] [] []
  = Some (mkH2Req [x47; x45; x54] http_scheme None [x2f] [] [] []).
Proof. vm_compute. reflexivity. Qed.

(** A Host field supplies the authority instead. *)
Example host_supplies_authority :
  h3_accept p_h3 [f_method; f_scheme; f_path; (host_name, [x61])] [] []
  = Some (mkH2Req [x47; x45; x54] http_scheme None [x2f]
                  [(host_name, [x61])] [] []).
Proof. vm_compute. reflexivity. Qed.

(** A Host that disagrees with :authority: malformed in HTTP/3, because
    [mp_host_check] is mandatory. *)
Example disagreeing_host_rejected :
  h3_accept p_h3 [f_method; f_scheme; f_authority; f_path;
                  (host_name, [x62])] [] [] = None.
Proof. vm_compute. reflexivity. Qed.

(** The same message at an RFC 9113 conforming profile that does not run
    the Host check: accepted.  This is the asymmetry of
    [h3_strictly_stronger_at_host], as a concrete message. *)
Example disagreeing_host_accepted_without_the_check :
  accept (mkMProfile VFull VFull PlSyntax false)
         [f_method; f_scheme; f_authority; f_path; (host_name, [x62])] [] []
  = Some (mkH2Req [x47; x45; x54] http_scheme (Some [x61]) [x2f]
                  [(host_name, [x62])] [] []).
Proof. vm_compute. reflexivity. Qed.

Example empty_authority_rejected :
  h3_accept p_h3 [f_method; f_scheme; (pname PkAuthority, []); f_path] [] []
  = None.
Proof. vm_compute. reflexivity. Qed.

Example empty_host_rejected :
  h3_accept p_h3 [f_method; f_scheme; f_path; (host_name, [])] [] [] = None.
Proof. vm_compute. reflexivity. Qed.

Example userinfo_authority_rejected :
  h3_accept p_h3 [f_method; f_scheme;
                  (pname PkAuthority, [x75; x40; x61]); f_path] [] [] = None.
Proof. vm_compute. reflexivity. Qed.

Example uppercase_field_name_rejected :
  h3_accept p_h3 [f_method; f_scheme; f_authority; f_path;
                  ([x58; x2d; x41], [x31])] [] [] = None.
Proof. vm_compute. reflexivity. Qed.

Example connection_specific_field_rejected :
  h3_accept p_h3 [f_method; f_scheme; f_authority; f_path;
                  (lower [x43; x6f; x6e; x6e; x65; x63; x74; x69; x6f; x6e],
                   [x63; x6c; x6f; x73; x65])] [] [] = None.
Proof. vm_compute. reflexivity. Qed.

Example pseudo_after_regular_rejected :
  h3_accept p_h3 [f_method; f_scheme; ([x61], [x62]); f_path] [] [] = None.
Proof. vm_compute. reflexivity. Qed.

Example trailer_pseudo_rejected :
  h3_accept p_h3 [f_method; f_scheme; f_authority; f_path] [] [f_method]
  = None.
Proof. vm_compute. reflexivity. Qed.

Example status_pseudo_in_request_rejected :
  h3_accept p_h3 [f_method; f_scheme; f_authority; f_path;
                  (status_name, [x32; x30; x30])] [] [] = None.
Proof. vm_compute. reflexivity. Qed.

Example repeated_method_rejected :
  h3_accept p_h3 [f_method; f_method; f_scheme; f_authority; f_path] [] []
  = None.
Proof. vm_compute. reflexivity. Qed.

(** CONNECT on a stream that then carries a HEADERS frame: a connection
    error, not a malformed message. *)
Example connect_headers_is_connection_error :
  h3_connect_frame_verdict FT_HEADERS = Some H3_FRAME_UNEXPECTED.
Proof. vm_compute. reflexivity. Qed.

Example connect_settings_is_connection_error :
  h3_connect_frame_verdict FT_SETTINGS = Some H3_FRAME_UNEXPECTED.
Proof. vm_compute. reflexivity. Qed.

Example connect_grease_frame_ok : h3_connect_frame_verdict 33 = None.
Proof. vm_compute. reflexivity. Qed.
