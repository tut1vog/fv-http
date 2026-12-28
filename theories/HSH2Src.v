(** * HS644: the stream a response is delivered on, and where it came from

    HS640 paired the instances of a stream; this file asks what that
    pairing does and does not say about the origin of a response.

    - [resp_origin]: in every wire run, a response message delivered
      whole to the client on stream [i] as its [k]-th is the message the
      server generated on stream [i] as its [k]-th.  This is the
      response direction of HF-X's [HFXH2Msg.delivered_said], and it is
      general: no example, no extra hypothesis;
    - [req_origin]: the same in the request direction;
    - the converse fails: [lost_undelivered] is a run where the server
      generated the response whole and wrote it whole, and the client
      never has it whole - generation is not delivery;
    - [AfterRequest] is a necessary condition for a response to be an
      answer: by some point of the run the server had the whole request
      of that stream and had said nothing on that stream yet.
      [one_after] shows HS641's run meets it;
    - [early_no_request]: on HF-X's [early] the server never has a whole
      request on stream 1 at all, while the client has the response
      whole ([HFXH2Ex.answered_early]).  So "generated on the stream the
      request came on" does not give "generated in answer to that
      request".

    What this leaves open (P3).  [AfterRequest] is necessary, not
    sufficient: that the server's response was computed from that
    request is a fact about the server's own processing, which HF-X does
    not model - it belongs to a server model (SD-TR's transaction
    refinement), not to the protocol's framing.  This file states the
    protocol-level part and registers the rest.

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Same HFXH2Ex HSH2Origin HSH2Pair HSH2One.
From FvHttp Require HFH2Frames HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.

Set Default Goal Selector "!".

(** ** Delivery names the generator *)

Theorem resp_origin pol limit t s i k m :
  WRun pol limit t s -> Delivered t Client i k m -> Generated t Server i k m.
Proof. intros R D. exact (delivered_said _ _ _ _ Client i k m R D). Qed.

Theorem req_origin pol limit t s i k m :
  WRun pol limit t s -> Delivered t Server i k m -> Generated t Client i k m.
Proof. intros R D. exact (delivered_said _ _ _ _ Server i k m R D). Qed.

(** ** The converse fails: generated and written is not delivered *)

(** In [HFXH2Ex.lost] the server generated the response whole and wrote
    it whole, ten of the twelve octets of its last frame arrived, and
    that frame is never read ([HFXH2Ex.cut_short]).  The client has no
    whole message on stream 1. *)
Theorem lost_undelivered :
  Generated (told lost) Server 1 0 (said_units Server 1 (told lost)) /\
  forall m, ~ Delivered (told lost) Client 1 0 m.
Proof.
  split; [split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]|].
  intros m (N & W). vm_compute in N. injection N as <-.
  destruct W as (m0 & u & E & H). symmetry in E.
  apply app_eq_unit in E as [(_ & E)|(_ & E)]; [|discriminate E].
  injection E as E'. subst u. destruct H as [F|(_ & F)]; vm_compute in F; discriminate F.
Qed.

(** ** A necessary condition for being an answer *)

(** By some point of the run the server had the whole request of that
    stream, and had said nothing on that stream up to then. *)
Definition AfterRequest (t : list wev) (i k : nat) (q r : list uinst) : Prop :=
  Delivered t Server i 0 q /\ Generated t Server i k r /\
  exists t1 t2, t = t1 ++ t2 /\ kept_units Server i t1 = q /\ said_units Server i t1 = [].

Theorem one_after :
  AfterRequest (told one) 1 0 (kept_units Server 1 (told one)) (said_units Server 1 (told one)).
Proof.
  split; [split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]|].
  split; [split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]|].
  exists (firstn 4 (told one)), (skipn 4 (told one)).
  split; [symmetry; apply firstn_skipn|]. split; vm_compute; reflexivity.
Qed.

(** On [HFXH2Ex.early] the client has the response whole while the server
    never has a whole request on that stream, so no [AfterRequest] can
    hold there: the stream of a response does not make it an answer. *)
Theorem early_no_request : forall m, ~ Delivered (told early) Server 1 0 m.
Proof.
  intros m (N & W). vm_compute in N. injection N as <-.
  destruct W as (m0 & u & E & H). symmetry in E.
  apply app_eq_unit in E as [(_ & E)|(_ & E)]; [|discriminate E].
  injection E as E'. subst u. destruct H as [F|(_ & F)]; vm_compute in F; discriminate F.
Qed.

Theorem early_not_after : forall q r k, ~ AfterRequest (told early) 1 k q r.
Proof. intros q r k (D & _ & _). exact (early_no_request q D). Qed.
