(** * HS639: HS enters pure HTTP/2 (HS-VI-B, second group)

    HF-X is frozen, so HS uses it only through the interfaces of
    [docs/hf-x-viii-v1.md] section 6, and only at the strength each of
    them asks for:

    - [HFXConform.H2Conforms] with [h2_both] gives the two ends the same
      reading of the frames, and nothing about messages;
    - [HFXH2Into.Behaves] is stronger: it also moves each end's own book
      of the streams, and [HFXH2Into.into_run] turns a pair of such ends
      into an execution of [HFXH2Wire.WRun];
    - [HFXH2Msg.delivered_said] then says, on a [WRun], that a message
      read whole on a stream is the message of that number the other end
      generated on that stream.

    So HS's first statement about pure HTTP/2 is the composition of the
    last two: on a connection whose two ends each behave, the message an
    end delivered on a stream is the one the other end generated there.
    Attribution inside one connection is by stream and number; across a
    proxy it is not given at all ([HFXH2PairEx.stream_wrong]).  That the
    local correspondences add up to one transaction history is not
    assumed to follow from them, and is left to the joint transaction
    work of SD-TR.

    No axiom; no file of HF, of HCC-X or of another line is changed.
    HTTP/2 to HTTP/1.1 conversion is out of scope here. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Same HFXH2Free HFXH2Accept HFXH2Into.
From FvHttp Require HFHpack.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation length := List.length.

Set Default Goal Selector "!".

Section H2.
Variables (pol : endpoint -> HFHpack.policy) (limit : endpoint -> Z) (big : Z).
Hypothesis wide : forall e, (limit e <= big)%Z.

(** ** The execution domain

    A pure HTTP/2 connection, each end doing what HF's machine does with
    the octets it is given, neither end told what the other meant. *)
Definition H2Normal (t : list iev) (s : ist) (L : endpoint -> loc) : Prop :=
  IRun t s /\ forall e, Behaves (pol e) (limit e) e t (L e).

(** ** Message origin on a stream

    The execution [h] is the same event by event as [t], but for the
    refusals, of which [h] has none. *)
Theorem h2_stream_origin t s L : H2Normal t s L ->
  exists h w, WRun HFHpack.arbitrary big h w /\ map shape h = filter no_refusal t /\
    forall who i k m, Delivered h who i k m -> Generated h (other who) i k m.
Proof.
  intros (R & B). destruct (into_run pol limit big wide t s L R B) as (h & w & Rw & Es).
  exists h, w. split; [exact Rw|]. split; [exact Es|].
  intros who i k m D. exact (delivered_said _ _ _ _ _ _ _ _ Rw D).
Qed.

(** What one end kept on a stream is a front of what the other said
    there, on the same execution. *)
Theorem h2_stream_front t s L : H2Normal t s L ->
  exists h w, WRun HFHpack.arbitrary big h w /\ map shape h = filter no_refusal t /\
    forall who i, Front (kept_units who i h) (said_units (other who) i h).
Proof.
  intros (R & B). destruct (into_run pol limit big wide t s L R B) as (h & w & Rw & Es).
  exists h, w. split; [exact Rw|]. split; [exact Es|].
  intros who i. exact (kept_said _ _ _ _ who i Rw).
Qed.

End H2.
