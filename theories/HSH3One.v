(** * HS657 (file HSH3One): one request, carried whole, and where the
      witness stops

    HS655 froze the domain and HS656 named the two directions of a request
    stream.  Neither produced an execution that carries a request and its
    response.  This file does: [one_t] is a single-request HTTP/3
    execution of [HSH3Dom.H3Dom] on request stream 0.

    The client writes one HEADERS frame and ends its lane; the server
    reads it, has its decoder deliver the request's fields, writes a
    HEADERS frame and two DATA frames, and ends its own lane; the client
    reads all three and has its decoder deliver the response's fields.

    - [one_is_a_run]: it is an execution of the domain;
    - [one_units]: **both ends are conforming at the unit level** - every
      lane's record is a record of units of a request stream read with
      HF's readers ([HFXH3Units.Units] at [HFXH3Units.kind0 0]), so the
      octets really are a HEADERS frame and two DATA frames and not an
      assertion of this file;
    - [request_from_the_clients_record], [response_from_the_servers_record]:
      the request the server read is exactly the client's record on the
      client's lane, and the response the client read is exactly the
      server's record on the server's lane.  Nothing is left unread
      ([nothing_left_unread]), so the prefix of [HSH3Dom.read_is_prefix]
      is the whole of it here;
    - [one_request_events], [one_response_events]: the messages those
      records stand for, under the fields each writer holds its HEADERS
      frame to carry, are HF's own example request and response;
    - [one_exchange]: and those two messages are an exchange of a request
      for a response on stream 0 ([HFH3Lifecycle.exchange], from
      [XH3.stream0]).  So the witness reaches HF's message layer;
    - [one_both_ended]: both lanes are ended, so by
      [HSH3Inst.closed_after_fin] neither record can grow.

    Where the witness stops, exactly:

    - the two [XDec] events deliver the fields the writers hold their
      HEADERS frames to carry, and *nothing in [XRun] forces that*: the
      transport carries no meaning (HS655).  Here it is so by
      construction, which is a witness that the agreement is *possible*,
      not a proof that it is forced.  Forcing it needs each end's QPACK
      conformance ([HFXH3Plays.fields_agree], [HFXH3Joint.count_window])
      and is HS659's and HS660's work;
    - for the same reason the field blocks are not claimed to encode those
      fields.  [one_units] is about the frames, not about QPACK;
    - Safe, Viol and Gap stay **OPEN** on this domain: no safety verdict
      is defined on [XRun] yet.  What this file adds is non-emptiness - a
      complete single-request execution exists, so the later results are
      not about an empty domain. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport
  HFHpackWire HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFXH3Free HFXH3Units HSH3Dom HSH3Inst.
From FvHttp Require XH3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The execution *)

Definition qblk : bytes := [x00].
Definition ablk : bytes := [x01].
Definition qhead : bytes := [x01; x01] ++ qblk.
Definition ahead : bytes := [x01; x01] ++ ablk.
Definition da : bytes := [x00; x01] ++ B "a".
Definition db : bytes := [x00; x01] ++ B "b".
Definition qsec : section := SectionData 0 0 0 [].
Definition asec : section := SectionData 0 0 0 [].

Definition one_t : list xev :=
  [ XSay AtClient 0 qhead (UFrame (FHeaders qblk)) (Some query)
  ; XFin AtClient 0
  ; XArrive AtClient 0 3
  ; XRead AtServer 0 qhead (UFrame (FHeaders qblk))
  ; XDec AtServer (Deliver qsec query None) 0
  ; XSay AtServer 0 ahead (UFrame (FHeaders ablk)) (Some answer)
  ; XSay AtServer 0 da (UFrame (FData (B "a"))) None
  ; XSay AtServer 0 db (UFrame (FData (B "b"))) None
  ; XFin AtServer 0
  ; XArrive AtServer 0 9
  ; XRead AtClient 0 ahead (UFrame (FHeaders ablk))
  ; XRead AtClient 0 da (UFrame (FData (B "a")))
  ; XRead AtClient 0 db (UFrame (FData (B "b")))
  ; XDec AtClient (Deliver asec answer None) 0 ].

Theorem one_is_a_run : exists s, H3Dom one_t s.
Proof.
  eexists. split.
  - apply xgo_ok. vm_compute. reflexivity.
  - intros i J. vm_compute in J.
    repeat (destruct J as [<-|J]; [apply legal_small; lia|]). destruct J.
Qed.

(** ** Both ends read units of a request stream *)


Theorem one_units :
  Units unlimited (kind0 0) (said AtClient 0 one_t)
  /\ Units unlimited (kind0 0) (heard AtServer 0 one_t)
  /\ Units unlimited (kind0 0) (said AtServer 0 one_t)
  /\ Units unlimited (kind0 0) (heard AtClient 0 one_t).
Proof.
  assert (Q : Units unlimited (kind0 0) [(qhead, UFrame (FHeaders qblk))]).
  { apply Un_one with (k := kind0 0); [vm_compute; reflexivity|].
    vm_compute (next_kind (kind0 0) (UFrame (FHeaders qblk))). apply Un_none. }
  assert (R : Units unlimited (kind0 0)
            [(ahead, UFrame (FHeaders ablk)); (da, UFrame (FData (B "a"))); (db, UFrame (FData (B "b")))]).
  { apply Un_one with (k := kind0 0); [vm_compute; reflexivity|].
    vm_compute (next_kind (kind0 0) (UFrame (FHeaders ablk))).
    apply Un_one with (k := kind0 0); [vm_compute; reflexivity|].
    vm_compute (next_kind (kind0 0) (UFrame (FData (B "a")))).
    apply Un_one with (k := kind0 0); [vm_compute; reflexivity|].
    vm_compute (next_kind (kind0 0) (UFrame (FData (B "b")))). apply Un_none. }
  split; [exact Q|]. split; [exact Q|]. split; exact R.
Qed.

(** ** The records match, with nothing left unread *)

Theorem request_from_the_clients_record :
  heard_frames AtServer 0 one_t = said_frames AtClient 0 one_t.
Proof. reflexivity. Qed.

Theorem response_from_the_servers_record :
  heard_frames AtClient 0 one_t = said_frames AtServer 0 one_t.
Proof. reflexivity. Qed.

Theorem nothing_left_unread :
  octets (heard AtServer 0 one_t) = octets (said AtClient 0 one_t)
  /\ octets (heard AtClient 0 one_t) = octets (said AtServer 0 one_t).
Proof. split; reflexivity. Qed.

(** ** The messages those records stand for *)

Definition ev_of (x : bytes * unit3 * option (list field)) : list event :=
  match snd (fst x), snd x with
  | UFrame (FHeaders _), Some fs => [Headers fs]
  | UFrame (FData d), _ => [Data d]
  | _, _ => []
  end.

Definition said_events who i t : list event := flat_map ev_of (sayings who i t).

Theorem one_request_events : said_events AtClient 0 one_t = qstream.
Proof. reflexivity. Qed.

Theorem one_response_events : said_events AtServer 0 one_t = XH3.rs0.
Proof. reflexivity. Qed.

Theorem one_exchange :
  exchange unextended no_hop no_extra 0 0 qstream XH3.rs0 get.
Proof. exact XH3.stream0. Qed.

(** ** The blocks do not parse as field sections (F316) *)

(** This execution is a witness at the transport and frame layers, and
    deliberately not at QPACK's.  Its blocks are one octet each, and
    [HFQpackWire.parse_section] needs the Required Insert Count *and*
    further octets for the Delta Base, so neither block parses.  The
    registration is machine-checked, as a regression that keeps the
    difference between this domain and a QPACK-conforming one visible: a
    witness of the conforming kind is HS660's, and [HFXH3Ex] has the
    pieces for it ([HFXH3Ex.client_writes], [HFXH3Ex.server_reads],
    [HFXH3Ex.example_agrees]). *)
Theorem blocks_do_not_parse (t : table) (id : nat) :
  HFQpackWire.parse_section unlimited t id qblk = None
  /\ HFQpackWire.parse_section unlimited t id ablk = None.
Proof. split; vm_compute; reflexivity. Qed.

(** Both sections here have a Required Insert Count of zero, so
    [HFQpackDecode.acknowledge] asks for no acknowledgement on them, and
    the two [XDec] events carry none. *)
Theorem no_acknowledgement_owed :
  HFQpackDecode.acknowledge qsec = None /\ HFQpackDecode.acknowledge asec = None.
Proof. split; reflexivity. Qed.

(** ** Both lanes are ended *)

Theorem one_both_ended :
  In (XFin AtClient 0) one_t /\ In (XFin AtServer 0) one_t.
Proof. split; vm_compute; tauto. Qed.

(** ** The witness, in one statement *)

(** The exchange, stated on the execution's own records rather than on
    HF's example lists (F317). *)
Theorem one_exchange_on_the_records :
  exchange unextended no_hop no_extra 0 0
    (said_events AtClient 0 one_t) (said_events AtServer 0 one_t) get.
Proof. rewrite one_request_events, one_response_events. exact one_exchange. Qed.

Theorem one_request_carried_whole :
  (exists s, H3Dom one_t s)
  /\ Units unlimited (kind0 0) (said AtClient 0 one_t)
  /\ Units unlimited (kind0 0) (heard AtServer 0 one_t)
  /\ Units unlimited (kind0 0) (said AtServer 0 one_t)
  /\ Units unlimited (kind0 0) (heard AtClient 0 one_t)
  /\ heard_frames AtServer 0 one_t = said_frames AtClient 0 one_t
  /\ heard_frames AtClient 0 one_t = said_frames AtServer 0 one_t
  /\ octets (heard AtServer 0 one_t) = octets (said AtClient 0 one_t)
  /\ octets (heard AtClient 0 one_t) = octets (said AtServer 0 one_t)
  /\ In (XFin AtClient 0) one_t
  /\ In (XFin AtServer 0) one_t
  /\ exchange unextended no_hop no_extra 0 0
        (said_events AtClient 0 one_t) (said_events AtServer 0 one_t) get.
Proof.
  split; [exact one_is_a_run|].
  destruct one_units as (U1 & U2 & U3 & U4).
  split; [exact U1|]. split; [exact U2|]. split; [exact U3|]. split; [exact U4|].
  split; [exact request_from_the_clients_record|].
  split; [exact response_from_the_servers_record|].
  destruct nothing_left_unread as (O1 & O2).
  split; [exact O1|]. split; [exact O2|].
  destruct one_both_ended as (F1 & F2).
  split; [exact F1|]. split; [exact F2|exact one_exchange_on_the_records].
Qed.
