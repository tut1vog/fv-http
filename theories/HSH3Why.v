(** * HS671 (file HSH3Why): what the attribution fact says, and what it does not

    SD 2.0's HTTP/3 extraction attributes a response to a request with
    [TRConn3.Answers].  HS671 asks the three questions the review set out,
    and keeps them apart:

    - **Is the response carried on the request's own stream?**
      [answers_same_stream]: yes, and by construction - the fact names one
      stream number [i] twice, once for each direction.
    - **Had the request arrived before the response began?**
      [answers_request_first]: yes, in the sense the frozen definition
      fixes - when the server began that response it had already read a
      HEADERS or DATA unit of the request.  An unknown frame does not
      count; a HEADERS unit read but not yet decoded does.
    - **Was the response generated for that request?**  Not answered, and
      not answerable here.  [answers_from_any_request] shows why: the
      premises of [TRConn3.N_for] are met by *any* HEADERS or DATA unit
      the server has read on the stream, whatever it contains and
      whatever the response contains.  No relation between the two is required, so the
      fact cannot record one.

    The third question is not closed by proving the first two, and this
    file does not use them for it.  What the server read is not what it
    answered: [asked_by_needs_one_unit] needs a single unit, and
    [asked_by_without_done] shows attribution standing on a history where
    the request has not been read to its end.  The reason is registered
    as an HF gap, confirmed by the HF line and scoped to the HTTP/3
    direct path with the origin answering: neither [HFXH3Free.XRun] nor
    [HFXH3End.CRun] nor [HFXBackH3.h3_back] records why a response was
    written, so generation has no witness to be extracted from.  The gap
    is not everywhere - [HFXBack.BGive] records what each proxied
    response was made from, and HTTP/1.1 has [HXOrder.Made_for] - which
    is why it is registered against HTTP/3 alone.  HS does not close it
    by assuming correct attribution.

    **Which domain this is.**  [answers_same_stream],
    [answers_request_first], [answers_from_any_request] and
    [asked_by_needs_one_unit] hold of every [list cev]; the concrete
    facts [fit_answers] and the like are about the four connections of
    HS670. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXH3End HFXConform HFXBudget HFXH3JointEx HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit HSH3Once
  HSH3Mix HSH3Cut HSH3Fin HSH3Blk HSH3Msg HSH3Read HSH3Hold HSH3Live HSH3Part HSH3Core HSH3Safe
  TRCommon TRGate TRDesync TRDesyncThree TRExact3 TRConn3 TRUnits TRUnits3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The first question: the stream *)

(** The fact names one stream number, for both halves: the response half
    [(i, false)] at the octet where that response begins, and the request
    half [(i, true)] at its start.  There is no fact pairing one stream
    with another. *)
Theorem answers_same_stream t m q :
  Conn3 t (Answers m q) -> exists i f, is_req i /\ m = ((i, false), f) /\ q = ((i, true), 0).
Proof. intros H. apply conn3_answers in H as (i & f & _ & _ & _ & Rq & _ & -> & -> & _). now exists i, f. Qed.

(** ** The second question: the order *)

(** When the server began that response it had read a frame unit of the
    request.  [TRConn3.made_asked] turns the frozen side condition
    [~ Unasked_at] into the moment and the reading. *)
Theorem answers_request_first t m q :
  Conn3 t (Answers m q) ->
  exists i f t1, is_req i /\ m = ((i, false), f) /\ Starts_at t i f t1 /\ Asked_by i t1.
Proof.
  intros H. inversion H as [| | | | | i f z l h Rq I U E | ]; subst.
  destruct (made_asked t i f z l h I U) as (t1 & S & A). now exists i, f, t1.
Qed.

(** ** The third question: what was it generated from? *)

(** A single HEADERS or DATA unit read on the stream is all [Asked_by]
    asks for. *)
Theorem asked_by_needs_one_unit i t1 x :
  In x (heard AtServer i (xs t1)) -> of_message (snd x) = true -> Asked_by i t1.
Proof. intros I M. now exists x. Qed.

(** And that is all the attribution fact asks for either: given a response
    span and one frame unit read before it began, the fact follows.  The
    unit is arbitrary - its bytes, its fields, its place in the request do
    not enter - and so are the bytes of the response.  Nothing here ties
    the one to the other, which is why [Answers] cannot be read as "this
    response was generated for that request". *)
Theorem answers_from_any_request t i f z l h t1 x :
  (forall y, In y (said AtServer i (xs t)) -> fst y <> []) ->
  is_req i -> In (f, z, l, h) (msgs false false 0 (full3 t false i)) ->
  Starts_at t i f t1 -> In x (heard AtServer i (xs t1)) -> of_message (snd x) = true ->
  Conn3 t (Answers ((i, false), f) ((i, true), 0)).
Proof.
  intros Sd Rq I S Ix Mx. apply (N_for t i f z l h Rq I).
  exact (early_asked t i f t1 Sd S (asked_by_needs_one_unit i t1 x Ix Mx)).
Qed.

(** The request need not have been read to its end.  On a history of
    octet events alone - no declaration in it - the server has not
    declared the request complete, so [Asked_whole] fails while
    [Asked_by], and with it the attribution, holds. *)
Theorem asked_by_without_done i (t : list xev) :
  Asked_by i (map CX t) -> ~ Asked_whole i (map CX t).
Proof.
  intros _ (_ & I). apply in_split in I as (t1 & t2 & E).
  exact (cx_no_done t AtServer i t1 t2 E).
Qed.

(** ** What the extraction cannot tell apart

    The frozen extraction has one other rule for a response span: when the
    server had read nothing of the request on that stream, the span is a
    [TRConn3.Stray].  Its sufficient condition is the mirror of
    [answers_from_any_request] - a span, and nothing read before it began:

    - whether that response was in fact made for the request on this
      stream, which had not been read yet;
    - whether it was made for the request on another stream;
    - whether it was made for no request at all.

    All three give the same [Stray], because the rule looks only at what
    was read.  SD 2.0's HTTP/3 extraction therefore cannot distinguish
    them, and [TRConn3.Unasked_at] must not be read as "for no request":
    that reading is an extraction convention (SD2-F53), and the gap
    against the provenance model the HF line is building is registered
    here, not closed.  The frozen five core properties are untouched. *)
Theorem stray_from_any_unread t i f z l h t1 :
  is_req i -> In (f, z, l, h) (msgs false false 0 (full3 t false i)) ->
  Starts_at t i f t1 -> ~ Asked_by i t1 ->
  Conn3 t (Stray ((i, false), f)).
Proof. intros Rq I S N. apply (N_none t i f z l h Rq I). now exists t1. Qed.

(** ** The four connections of HS670 *)

(** Each of them has its attribution fact, and by [answers_request_first]
    each of those carries the stream and the order - and nothing else. *)
(** The response of HS660's exchange: twelve octets on stream 0, from
    octet 0, attributed to the request on that same stream. *)
Theorem fit_answers : Conn3 fit_c (Answers ((0, false), 0) ((0, true), 0)).
Proof.
  assert (T : turnb [] fit_c = true) by (vm_compute; reflexivity).
  assert (I : In (0, 12, true, false) (msgs false false 0 (full3 fit_c false 0))) by (vm_compute; now left).
  exact (N_for fit_c 0 0 12 true false eq_refl I (in_turn_at fit_c 0 0 T eq_refl)).
Qed.

(** The same of the other three, each on the streams it uses. *)
Theorem part_answers : Conn3 part_c (Answers ((0, false), 0) ((0, true), 0)).
Proof.
  assert (T : turnb [] part_c = true) by (vm_compute; reflexivity).
  assert (I : In (0, 12, true, false) (msgs false false 0 (full3 part_c false 0))) by (vm_compute; now left).
  exact (N_for part_c 0 0 12 true false eq_refl I (in_turn_at part_c 0 0 T eq_refl)).
Qed.

Theorem mix_answers_zero : Conn3 mix_c (Answers ((0, false), 0) ((0, true), 0)).
Proof.
  assert (T : turnb [] mix_c = true) by (vm_compute; reflexivity).
  assert (I : In (0, 12, true, false) (msgs false false 0 (full3 mix_c false 0))) by (vm_compute; now left).
  exact (N_for mix_c 0 0 12 true false eq_refl I (in_turn_at mix_c 0 0 T eq_refl)).
Qed.

Theorem mix_answers_four : Conn3 mix_c (Answers ((4, false), 0) ((4, true), 0)).
Proof.
  assert (T : turnb [] mix_c = true) by (vm_compute; reflexivity).
  assert (I : In (0, 5, true, false) (msgs false false 0 (full3 mix_c false 4))) by (vm_compute; now left).
  exact (N_for mix_c 4 0 5 true false eq_refl I (in_turn_at mix_c 4 0 T eq_refl)).
Qed.

(** HS666's cancelled exchange has no response span on its first stream at
    all, so no attribution fact there: the reset ended the exchange before
    the server wrote a message.  Its second stream carries one. *)
Theorem cut_no_answer_zero f : ~ Conn3 cut_c (Answers ((0, false), f) ((0, true), 0)).
Proof.
  intros H. apply conn3_answers in H as (i & f0 & z & l & h & _ & I & E & _ & _).
  inversion E; subst. vm_compute in I. exact I.
Qed.

Theorem cut_answers_four : Conn3 cut_c (Answers ((4, false), 0) ((4, true), 0)).
Proof.
  assert (T : turnb [] cut_c = true) by (vm_compute; reflexivity).
  assert (I : In (0, 5, true, false) (msgs false false 0 (full3 cut_c false 4))) by (vm_compute; now left).
  exact (N_for cut_c 4 0 5 true false eq_refl I (in_turn_at cut_c 4 0 T eq_refl)).
Qed.
