(** * The desync families of James Kettle's research, as statements about
      this specification

    [docs/kettle-mapping.md] maps the published attack classes onto the
    decision points, deviations and theorems of this development.  Most
    rows of that mapping are already carried by existing theorems; three
    of them are about the *body* of a request rather than its header
    section, and nothing in [theories/] stated them before.  This file
    states those three, so that the mapping is checked and not only
    asserted.

    The three families, in the vocabulary of the mapping document:

    - CL.0 / H2.0 (the "back end ignores Content-Length" family, 2022):
      the front end frames the request by Content-Length, the back end
      treats the content as absent, and the content becomes the start of
      the next request on the same connection.
    - 0.CL (2025): the reverse pair -- the front end treats the content
      as absent and the back end frames it by Content-Length.
    - Expect-based desyncs and the early-response gadget (2025): a final
      response sent before the content is read, on a connection that is
      then reused.

    What the three have in common, and what is stated here, is that none
    of them is a *reading of the bytes* that any RFC profile offers: on
    the smuggling payload the model's framing is unique, and the two
    readings the attack needs differ in whether the content was read at
    all.  So each one costs a deviation on one of the two hops, and the
    deviation is not in the field grammar (where this development's
    deviation vocabularies live) but in the body-framing step.  That is a
    gap in the catalogue, not a theorem about an implementation, and it
    is written down as such in the mapping document.

    [ngx_req] is here as the one implementation model that covers the
    body: nginx reads exactly the Content-Length bytes, so the CL.0
    reading is not nginx's either. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono Sound SpRun Complete
  Prefix Main Stream Ambiguity NgxReq.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** The payload

    One POST whose content is, byte for byte, a complete request.  This
    is the shape every member of the family uses: the attacker's prefix
    sits in a place that one hop calls content and the other hop calls
    the start of a request. *)

Definition w_prefix : bytes := req_of ["GET /evil HTTP/1.1"; "Host: a"] [].

(** 31 bytes: the two field lines with their CRLFs, then the empty line. *)
Example prefix_length : length w_prefix = 31.
Proof. vm_compute. reflexivity. Qed.

Definition w_cl : bytes :=
  req_of ["POST /x HTTP/1.1"; "Host: a"; "Content-Length: 31"] w_prefix.

(** The same bytes with a Content-Length of zero: the framing a 0.CL
    front end believes in. *)
Definition w_cl0 : bytes :=
  req_of ["POST /x HTTP/1.1"; "Host: a"; "Content-Length: 0"] w_prefix.

(** ** The prefix is a request on its own

    Needed by every member of the family: whichever hop declines to read
    the content finds a well-formed request where the content began. *)

Theorem prefix_is_a_request :
  exists r c, Req strict w_prefix r [] c /\ req_target r = s2b "/evil".
Proof.
  destruct (spec strict w_prefix) as [r rest c|s|] eqn:E; try (vm_compute in E; discriminate).
  pose proof (spec_accept _ _ _ _ _ E) as HR.
  vm_compute in E. injection E as <- <- <-.
  eexists; eexists; split; [exact HR|vm_compute; reflexivity].
Qed.

(** ** CL.0: no RFC profile reads the content as a second request

    On [w_cl] every profile that accepts reads one request whose content
    is exactly the prefix, and leaves nothing on the connection.  So the
    "content is absent" reading the back end of a CL.0 pair takes is not
    an RFC-internal choice of this fragment -- it is a deviation, and one
    in the body-framing step rather than in any field-level deviation
    vocabulary. *)

Theorem cl0_needs_a_deviation :
  forall p r rest c, Req p w_cl r rest c -> rest = [] /\ req_body r = w_prefix.
Proof.
  intros p r rest c H.
  apply (Req_mono p lenient (profile_le_lenient p)) in H.
  destruct (spec_complete lenient _ _ _ _ H) as (r' & c' & E & Hs).
  vm_compute in E. injection E as <- <- <-.
  destruct Hs as (_ & _ & _ & _ & Hb & _).
  split; [reflexivity|]. rewrite Hb. vm_compute. reflexivity.
Qed.

(** nginx 1.31.10 reads the content the same way ([NgxReq.ngx_req]
    frames it by Content-Length), so CL.0 is not nginx's reading
    either.  [acc_view] is content, remainder, close. *)

Theorem cl0_not_nginx : acc_view (ngx_req lim0 w_cl) = Some (w_prefix, [], false).
Proof. vm_compute. reflexivity. Qed.

(** ** 0.CL: the smuggled request is what the back end reads

    The dual reading, with the same bytes: a Content-Length of zero ends
    the request at the empty line, and the prefix is then the next
    request on the connection.  Both readings are forced -- the model
    offers no choice on either payload -- which is the precise sense in
    which a 0.CL pair needs the two hops to disagree about one header
    rather than about the grammar. *)

Theorem zero_cl_second_request :
  forall p r rest c, Req p w_cl0 r rest c -> rest = w_prefix /\ req_body r = [].
Proof.
  intros p r rest c H.
  apply (Req_mono p lenient (profile_le_lenient p)) in H.
  destruct (spec_complete lenient _ _ _ _ H) as (r' & c' & E & Hs).
  vm_compute in E. injection E as <- <- <-.
  destruct Hs as (_ & _ & _ & _ & Hb & _).
  split; [vm_compute; reflexivity|]. rewrite Hb. reflexivity.
Qed.

(** On the connection, the two requests: the victim's and the
    attacker's.  [stream] is the per-connection reader of
    [theories/Stream.v]. *)

Theorem zero_cl_stream_takes_two :
  map req_target (fst (stream lenient w_cl0)) = [s2b "/x"; s2b "/evil"]
  /\ map req_target (fst (stream strict w_cl0)) = [s2b "/x"; s2b "/evil"].
Proof. split; vm_compute; reflexivity. Qed.

(** ** The early-response gadget, on the specification's own terms

    An Expect-based or early-response desync keeps a connection whose
    next bytes are the unread content.  [Stream.stream_comparable]
    already says that two RFC profiles never disagree about where a
    request ends; what the gadget does is leave bytes *behind* a
    response, which is outside the request-side relation entirely.  The
    one statement the request side can make is the one above: those
    bytes are a request, and every profile reads them as the same
    request.  [req_unique] gives the general form; here it is on this
    payload. *)

Theorem leftover_reading_is_unique :
  forall p q r1 rest1 c1 r2 rest2 c2,
    Req p w_prefix r1 rest1 c1 -> Req q w_prefix r2 rest2 c2 ->
    req_sim r1 r2 /\ rest1 = rest2.
Proof. intros p q r1 rest1 c1 r2 rest2 c2 H1 H2. exact (req_unique p q _ _ _ _ _ _ _ H1 H2). Qed.
