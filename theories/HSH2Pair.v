(** * HS640: stream identity, request instance, response instance

    HTTP/2 names each exchange by a stream, so the correspondence HS had
    to rebuild from order and byte intervals in HTTP/1.1 is, here, read
    off the stream number and the place of the message in that stream.
    This file writes that down and says exactly how much of it is a
    theorem.

    - [ReqInst], [RspInst]: the k-th whole message one end generated on
      stream i, in the request or the response direction
      ([HFXH2Msg.Generated]);
    - [inst_unique]: the stream and the place settle the instance - an
      end generates at most one whole message there;
    - [wire_req_inst], [wire_rsp_inst]: on a [HFXH2Wire.WRun], a message
      an end read whole on a stream is the instance the other end
      generated there ([HFXH2Msg.delivered_said]);
    - [wire_exchange], [inst_pair_unique]: so when both directions of one
      place on one stream are read whole, the two ends have the same pair
      of instances, and that pair is unique.

    What this does *not* say: that the response instance was generated
    *for* the request instance.  The events of a connection carry the
    stream and the place, not the reason, so P3 of this group stays open
    here, and across a proxy even the stream says nothing
    ([HFXH2PairEx.stream_wrong]).  Nor is it assumed that these local
    correspondences add up to one transaction history (P4): that is for
    SD-TR's joint transaction work.

    No axiom; no file of HF, of HCC-X or of another line is changed.
    HTTP/2 to HTTP/1.1 conversion is out of scope here. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Same HFXH2Free HFXH2Accept HFXH2Into HSH2Origin.
From FvHttp Require HFHpack.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation length := List.length.

Set Default Goal Selector "!".

(** ** The instances a stream names *)

Definition ReqInst (h : list wev) (i k : nat) (m : list uinst) : Prop := Generated h Client i k m.
Definition RspInst (h : list wev) (i k : nat) (m : list uinst) : Prop := Generated h Server i k m.
Definition Exchange (h : list wev) (i k : nat) (q r : list uinst) : Prop :=
  ReqInst h i k q /\ RspInst h i k r.

(** The stream and the place settle the instance. *)
Lemma inst_unique h who i k m m' : Generated h who i k m -> Generated h who i k m' -> m = m'.
Proof. intros (N & _) (N' & _). rewrite N in N'. injection N' as <-. reflexivity. Qed.

Lemma inst_pair_unique h i k q r q' r' :
  Exchange h i k q r -> Exchange h i k q' r' -> q = q' /\ r = r'.
Proof.
  intros (Gq & Gr) (Gq' & Gr').
  split; [exact (inst_unique _ _ _ _ _ _ Gq Gq')|exact (inst_unique _ _ _ _ _ _ Gr Gr')].
Qed.

(** ** What a whole read gives, on a wire execution *)

Theorem wire_req_inst pol limit h w i k m :
  WRun pol limit h w -> Delivered h Server i k m -> ReqInst h i k m.
Proof. intros R D. exact (delivered_said _ _ _ _ _ _ _ _ R D). Qed.

Theorem wire_rsp_inst pol limit h w i k m :
  WRun pol limit h w -> Delivered h Client i k m -> RspInst h i k m.
Proof. intros R D. exact (delivered_said _ _ _ _ _ _ _ _ R D). Qed.

Theorem wire_exchange pol limit h w i k q r :
  WRun pol limit h w -> Delivered h Server i k q -> Delivered h Client i k r ->
  Exchange h i k q r.
Proof.
  intros R Dq Dr.
  split; [exact (wire_req_inst _ _ _ _ _ _ _ R Dq)|exact (wire_rsp_inst _ _ _ _ _ _ _ R Dr)].
Qed.

(** ** On the frozen domain of HS639 *)

Section H2.
Variables (pol : endpoint -> HFHpack.policy) (limit : endpoint -> Z) (big : Z).
Hypothesis wide : forall e, (limit e <= big)%Z.

Theorem h2_exchange t s L : H2Normal pol limit t s L ->
  exists h w, WRun HFHpack.arbitrary big h w /\ map shape h = filter no_refusal t /\
    (forall i k q r, Delivered h Server i k q -> Delivered h Client i k r -> Exchange h i k q r) /\
    (forall i k q r q' r', Exchange h i k q r -> Exchange h i k q' r' -> q = q' /\ r = r').
Proof.
  intros (R & B). destruct (into_run pol limit big wide t s L R B) as (h & w & Rw & Es).
  exists h, w. split; [exact Rw|]. split; [exact Es|]. split.
  - intros i k q r Dq Dr. exact (wire_exchange _ _ _ _ _ _ _ _ Rw Dq Dr).
  - intros i k q r q' r' E E'. exact (inst_pair_unique _ _ _ _ _ _ _ E E').
Qed.

End H2.
