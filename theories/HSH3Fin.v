(** * HS665 (file HSH3Fin): the two concurrent streams are two complete
      exchanges, each with its own end

    HS663 showed two heterogeneous requests answered in the opposite
    order, but only at the frame and field-delivery layers: its
    [HSH3Mix.mix_answers_in_reverse] says nothing about FIN, so
    "completed" was not yet a claim about message lifetime.  The review
    (F338) asked for that gap to be closed, and this file closes it on
    HS663's own witness.

    - [fin_upto4]: at the end of HS663's first phase the server has
      ended stream 4 and has *not* ended stream 0;
    - [fin_zero_ends], [fin_order]: stream 0 ends later, and the two
      server ends come in that order;
    - [fin_records]: on each stream, in each direction, what one end read
      is what the other wrote - the two streams' records do not cross;
    - [a4_valid]: the second response, a bare 200 with no body, is a
      valid final message - HTTP/3 needs no content-length for that;
    - [fin_exchange_zero], [fin_exchange_four]: each stream carries a
      complete exchange in [HFH3Lifecycle.exchange]'s sense;
    - [mix_completes_in_reverse] collects it: the reverse-order claim now
      holds at the message layer too.

    Attribution is still outside the model: that a given response was
    *generated for* the request on its stream is not in
    [HFXH3Free.XRun] (F311, F312), and the instance-splitting question
    (which reads make up one message) is F337.  Safe, Viol and Gap stay
    OPEN on this domain. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFWebTarget
  HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXConform HFXBudget HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit HSH3Mix.
From FvHttp Require XH3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** Where each stream ends *)

(** HS663's first phase: stream 4 is ended by both ends, stream 0 is not
    ended by the server - it has not even been written on. *)
Theorem fin_upto4 :
  In (XFin AtClient 4) mix_upto4 /\ In (XFin AtServer 4) mix_upto4
  /\ ~ In (XFin AtServer 0) mix_upto4
  /\ In (XFin AtClient 0) mix_upto4.
Proof.
  split; [vm_compute; tauto|]. split; [vm_compute; tauto|].
  split; [|vm_compute; tauto].
  intros I. vm_compute in I.
  repeat (destruct I as [E|I]; [discriminate E|]). exact I.
Qed.

(** Stream 0 ends later, in the whole execution. *)
Theorem fin_zero_ends : In (XFin AtClient 0) mix_t /\ In (XFin AtServer 0) mix_t.
Proof. split; vm_compute; tauto. Qed.

(** And the server's two ends come in the reverse order of the requests. *)
Theorem fin_order :
  nth_error mix_t 27 = Some (XFin AtServer 4)
  /\ nth_error mix_t 43 = Some (XFin AtServer 0).
Proof. split; vm_compute; reflexivity. Qed.

(** ** The records of the two streams do not cross *)

Theorem fin_records :
  heard_frames AtServer 0 mix_t = said_frames AtClient 0 mix_t
  /\ heard_frames AtClient 0 mix_t = said_frames AtServer 0 mix_t
  /\ heard_frames AtServer 4 mix_t = said_frames AtClient 4 mix_t
  /\ heard_frames AtClient 4 mix_t = said_frames AtServer 4 mix_t.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
Qed.

(** ** The second response is a valid message *)

(** [HSH3Mix.a4] is a bare 200: no content-length, no body.  HTTP/3
    frames the body by the stream's end, so that is a final message. *)
Lemma a4_layout : layout unextended no_hop ResponseHead a4.
Proof.
  exists [(status_name, B "200")], [].
  split; [reflexivity|]. split; [|constructor].
  constructor; [|constructor]. split; [reflexivity|].
  split; [reflexivity|]. split; [discriminate|]. left. reflexivity.
Qed.

Lemma a4_valid : final_message unextended no_hop get a4 [] None.
Proof.
  exists 200. split.
  - split; [exact a4_layout|]. exists (B "200").
    split; [reflexivity|]. split; [apply matchb_spec; reflexivity|].
    split; [reflexivity|]. lia.
  - split; [lia|]. split; [exact I|]. split; [now intros _|]. right.
    split; [intros [E _]; discriminate|].
    right. split; [unfold no_content; intuition (discriminate || lia)|].
    left. reflexivity.
Qed.

(** ** Each stream carries a complete exchange *)

Theorem fin_events :
  said_events AtClient 0 mix_t = qstream
  /\ said_events AtServer 0 mix_t = XH3.rs0
  /\ said_events AtClient 4 mix_t = [Headers q2]
  /\ said_events AtServer 4 mix_t = [Headers a4].
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
Qed.

Theorem fin_exchange_zero :
  exchange unextended no_hop no_extra 0 0
    (said_events AtClient 0 mix_t) (said_events AtServer 0 mix_t) get.
Proof.
  destruct fin_events as (E1 & E2 & _). rewrite E1, E2. exact XH3.stream0.
Qed.

Theorem fin_exchange_four :
  exchange unextended no_hop no_extra 4 4
    (said_events AtClient 4 mix_t) (said_events AtServer 4 mix_t) get.
Proof.
  destruct fin_events as (_ & _ & E3 & E4). rewrite E3, E4.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - exists q2, [], None. split; [reflexivity|exact q2_valid].
  - exists [], a4, []. left. split; [reflexivity|].
    split; [constructor|exact a4_valid].
Qed.

(** Stream 4's exchange is complete already in the first phase: its two
    messages are whole there, and the records match. *)
Theorem fin_four_complete_early :
  said_events AtClient 4 mix_upto4 = [Headers q2]
  /\ said_events AtServer 4 mix_upto4 = [Headers a4]
  /\ heard_frames AtClient 4 mix_upto4 = said_frames AtServer 4 mix_upto4
  /\ exchange unextended no_hop no_extra 4 4
       (said_events AtClient 4 mix_upto4) (said_events AtServer 4 mix_upto4) get.
Proof.
  assert (E3 : said_events AtClient 4 mix_upto4 = [Headers q2]) by reflexivity.
  assert (E4 : said_events AtServer 4 mix_upto4 = [Headers a4]) by reflexivity.
  split; [exact E3|]. split; [exact E4|]. split; [reflexivity|].
  rewrite E3, E4. split; [reflexivity|]. split; [reflexivity|]. split.
  - exists q2, [], None. split; [reflexivity|exact q2_valid].
  - exists [], a4, []. left. split; [reflexivity|].
    split; [constructor|exact a4_valid].
Qed.

(** ** Reverse-order completion, at the message layer *)

Theorem mix_completes_in_reverse :
  (exists s, H3Fit mix_t s 128 1 128 1)
  /\ In (XFin AtServer 4) mix_upto4
  /\ ~ In (XFin AtServer 0) mix_upto4
  /\ said_frames AtServer 0 mix_upto4 = []
  /\ In (XFin AtServer 0) mix_t
  /\ heard_frames AtServer 0 mix_t = said_frames AtClient 0 mix_t
  /\ heard_frames AtClient 4 mix_t = said_frames AtServer 4 mix_t
  /\ exchange unextended no_hop no_extra 4 4
       (said_events AtClient 4 mix_upto4) (said_events AtServer 4 mix_upto4) get
  /\ exchange unextended no_hop no_extra 0 0
       (said_events AtClient 0 mix_t) (said_events AtServer 0 mix_t) get
  /\ exchange unextended no_hop no_extra 4 4
       (said_events AtClient 4 mix_t) (said_events AtServer 4 mix_t) get.
Proof.
  destruct fin_upto4 as (_ & F4 & N0 & _).
  destruct fin_zero_ends as (_ & Z).
  destruct fin_records as (R1 & _ & _ & R4).
  split; [exact mix_is_a_pair|]. split; [exact F4|]. split; [exact N0|].
  split; [reflexivity|]. split; [exact Z|].
  split; [exact R1|]. split; [exact R4|].
  split; [exact (proj2 (proj2 (proj2 fin_four_complete_early)))|].
  split; [exact fin_exchange_zero|exact fin_exchange_four].
Qed.
