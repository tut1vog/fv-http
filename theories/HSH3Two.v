(** * HS658 (file HSH3Two): two concurrent requests, answered in the
      opposite order

    HS657 carried one request whole.  A single request cannot tell a
    correct attribution from a lucky one: with one stream and one
    response, any map from responses to requests is right.  This file
    gives the witness the review asked for - **two requests with
    different content, two responses with different content, completed in
    the opposite order** - so that nothing in it can be satisfied by
    equality of content or by delivery happening to follow the order of
    the requests.

    On request stream 0 the client asks HF's example request; on request
    stream 4 it asks a different one ([q2]: another authority and another
    path), and both requests are whole before either is answered.  The
    server then answers stream 4 first, whole, and only afterwards writes
    a single octet on stream 0; the two responses differ in their bodies.

    - [two_is_a_run]: it is an execution of [HSH3Dom.H3Dom];
    - [two_units]: every lane's record is a record of units of a request
      stream read with HF's readers, so both ends are conforming at the
      unit level on both streams;
    - [requests_differ], [responses_differ]: the two requests, and the two
      responses, differ as records - the witness is heterogeneous;
    - [answered_in_reverse]: at the point where stream 4's response is
      written whole and its lane ended, and the client has read all of it,
      the server has written **nothing at all** on stream 0.  The
      responses complete in the opposite order to the requests;
    - [read_per_stream]: on each stream, what an end read is exactly the
      other end's record *on that stream*.  Neither stream's record
      enters the other, although the two were open at the same time and
      completed out of order;
    - [two_request_events], [two_response_events], [two_exchanges]: the
      four records stand for four messages, two requests and two
      responses, and each stream's pair is an exchange
      ([HFH3Lifecycle.exchange]) on that stream - stream 0 from
      [XH3.stream0], stream 4 from [exch2] proved here for [q2];
    - [two_requests_reverse_order] collects it.

    What this does **not** establish is attribution: that each response
    was *generated for* the request on its stream.  The execution shows
    that the records do not cross and that an out-of-order, heterogeneous
    pair of exchanges is possible; why the server wrote a given response
    on a given stream is not in [XRun] (F311, F312).  Safe, Viol and Gap
    stay OPEN on this domain. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFWebTarget
  HFH3ControlWire HFH3Control HFH3Transport
  HFHpackWire HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFXH3Free HFXH3Units HSH3Dom HSH3Inst HSH3One.
From FvHttp Require XH3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** A second request, with other content *)

Definition q2 := [(method_name,get); (scheme_name,s_https);
                  (authority_name,B "b"); (path_name,B "/x")].

Lemma q2_layout : layout unextended no_hop RequestHead q2.
Proof.
  exists q2, []. split; [reflexivity|]. split; [|constructor].
  unfold q2. repeat (apply Forall_cons; [split; [reflexivity|];
    split; [reflexivity|]; split; [discriminate|]; left;
    cbn [fst allowed_control In]; auto 6 |]). constructor.
Qed.

Lemma q2_control : request_control no_extra q2 get.
Proof.
  split; [reflexivity|]. right. exists s_https, (B "/x"), (Some (B "b")), None.
  do 4 (split; [reflexivity|]). split; [discriminate|].
  split; [apply matchb_spec; reflexivity|]. split; [apply matchb_spec; reflexivity|].
  left. split; [right; reflexivity|].
  split; [left; apply matchb_spec; reflexivity|].
  split; [apply matchb_spec; reflexivity|].
  split; [exact I|]. unfold h3_required. cbn [agreement]. intuition discriminate.
Qed.

Lemma q2_valid : request_message unextended no_hop no_extra get q2 [] None.
Proof.
  split; [split; [exact q2_layout|exact q2_control]|].
  split; [exact I|]. split; [discriminate|]. left. reflexivity.
Qed.

Theorem exch2 : exchange unextended no_hop no_extra 4 4 [Headers q2] XH3.rs4 get.
Proof.
  destruct XH3.stream4 as (M & R & _ & A).
  split; [exact M|]. split; [exact R|]. split; [|exact A].
  exists q2, [], None. split; [reflexivity|exact q2_valid].
Qed.

(** ** The execution *)

(** The field blocks parse as field sections (F316): each gives a
    Required Insert Count of 0 and a Delta Base of 0 - so no dynamic
    reference and no blocking - and then static-table indexed field lines.
    The four blocks differ. *)
Definition blk0 : bytes := [x00; x00; xd1].
Definition blk4 : bytes := [x00; x00; xd1; xc1].
Definition rblk0 : bytes := [x00; x00; xd9].
Definition rblk4 : bytes := [x00; x00; xd9; xc1].
Definition qh0 : bytes := [x01; x03] ++ blk0.
Definition qh4 : bytes := [x01; x04] ++ blk4.
Definition rh0 : bytes := [x01; x03] ++ rblk0.
Definition rh4 : bytes := [x01; x04] ++ rblk4.
Definition dc : bytes := [x00; x01] ++ B "c".
Definition dd : bytes := [x00; x01] ++ B "d".
Definition sec0 : section := SectionData 0 0 0 [Indexed (Static 17)].
Definition sec4 : section := SectionData 4 0 0 [Indexed (Static 17); Indexed (Static 1)].
Definition rsec0 : section := SectionData 0 0 0 [Indexed (Static 25)].
Definition rsec4 : section := SectionData 4 0 0 [Indexed (Static 25); Indexed (Static 1)].

(** Both requests are whole, then stream 4 is answered whole, then
    stream 0. *)
Definition two_pre : list xev :=
  [ XSay AtClient 0 qh0 (UFrame (FHeaders blk0)) (Some query)
  ; XFin AtClient 0
  ; XSay AtClient 4 qh4 (UFrame (FHeaders blk4)) (Some q2)
  ; XFin AtClient 4
  ; XArrive AtClient 0 5
  ; XArrive AtClient 4 6
  ; XRead AtServer 0 qh0 (UFrame (FHeaders blk0))
  ; XRead AtServer 4 qh4 (UFrame (FHeaders blk4))
  ; XDec AtServer (Deliver sec0 query None) 0
  ; XDec AtServer (Deliver sec4 q2 None) 0
  ; XSay AtServer 4 rh4 (UFrame (FHeaders rblk4)) (Some answer)
  ; XSay AtServer 4 dc (UFrame (FData (B "c"))) None
  ; XSay AtServer 4 dd (UFrame (FData (B "d"))) None
  ; XFin AtServer 4
  ; XArrive AtServer 4 12
  ; XRead AtClient 4 rh4 (UFrame (FHeaders rblk4))
  ; XRead AtClient 4 dc (UFrame (FData (B "c")))
  ; XRead AtClient 4 dd (UFrame (FData (B "d")))
  ; XDec AtClient (Deliver rsec4 answer None) 0 ].

Definition two_post : list xev :=
  [ XSay AtServer 0 rh0 (UFrame (FHeaders rblk0)) (Some answer)
  ; XSay AtServer 0 da (UFrame (FData (B "a"))) None
  ; XSay AtServer 0 db (UFrame (FData (B "b"))) None
  ; XFin AtServer 0
  ; XArrive AtServer 0 11
  ; XRead AtClient 0 rh0 (UFrame (FHeaders rblk0))
  ; XRead AtClient 0 da (UFrame (FData (B "a")))
  ; XRead AtClient 0 db (UFrame (FData (B "b")))
  ; XDec AtClient (Deliver rsec0 answer None) 0 ].

Definition two_t : list xev := two_pre ++ two_post.

Lemma legal_upto n : n < 16 -> in_range n.
Proof.
  intros H. unfold in_range. change (2 ^ 62)%Z with 4611686018427387904%Z. lia.
Qed.

Theorem two_is_a_run : exists s, H3Dom two_t s.
Proof.
  eexists. split.
  - apply xgo_ok. vm_compute. reflexivity.
  - intros i J. vm_compute in J.
    repeat (destruct J as [<-|J]; [apply legal_upto; lia|]). destruct J.
Qed.

(** ** Both ends read units of a request stream, on both streams *)


Definition UnitsOK : Prop :=
  Units unlimited (kind0 0) (said AtClient 0 two_t)
  /\ Units unlimited (kind0 0) (heard AtServer 0 two_t)
  /\ Units unlimited (kind0 0) (said AtServer 0 two_t)
  /\ Units unlimited (kind0 0) (heard AtClient 0 two_t)
  /\ Units unlimited (kind0 4) (said AtClient 4 two_t)
  /\ Units unlimited (kind0 4) (heard AtServer 4 two_t)
  /\ Units unlimited (kind0 4) (said AtServer 4 two_t)
  /\ Units unlimited (kind0 4) (heard AtClient 4 two_t).

Theorem two_units : UnitsOK.
Proof.
  assert (Q0 : Units unlimited (kind0 0) [(qh0, UFrame (FHeaders blk0))]).
  { apply Un_one with (k := kind0 0); [vm_compute; reflexivity|].
    vm_compute (next_kind (kind0 0) (UFrame (FHeaders blk0))). apply Un_none. }
  assert (Q4 : Units unlimited (kind0 4) [(qh4, UFrame (FHeaders blk4))]).
  { apply Un_one with (k := kind0 4); [vm_compute; reflexivity|].
    vm_compute (next_kind (kind0 4) (UFrame (FHeaders blk4))). apply Un_none. }
  assert (R0 : Units unlimited (kind0 0)
      [(rh0, UFrame (FHeaders rblk0)); (da, UFrame (FData (B "a"))); (db, UFrame (FData (B "b")))]).
  { apply Un_one with (k := kind0 0); [vm_compute; reflexivity|].
    vm_compute (next_kind (kind0 0) (UFrame (FHeaders rblk0))).
    apply Un_one with (k := kind0 0); [vm_compute; reflexivity|].
    vm_compute (next_kind (kind0 0) (UFrame (FData (B "a")))).
    apply Un_one with (k := kind0 0); [vm_compute; reflexivity|].
    vm_compute (next_kind (kind0 0) (UFrame (FData (B "b")))). apply Un_none. }
  assert (R4 : Units unlimited (kind0 4)
      [(rh4, UFrame (FHeaders rblk4)); (dc, UFrame (FData (B "c"))); (dd, UFrame (FData (B "d")))]).
  { apply Un_one with (k := kind0 4); [vm_compute; reflexivity|].
    vm_compute (next_kind (kind0 4) (UFrame (FHeaders rblk4))).
    apply Un_one with (k := kind0 4); [vm_compute; reflexivity|].
    vm_compute (next_kind (kind0 4) (UFrame (FData (B "c")))).
    apply Un_one with (k := kind0 4); [vm_compute; reflexivity|].
    vm_compute (next_kind (kind0 4) (UFrame (FData (B "d")))). apply Un_none. }
  split; [exact Q0|]. split; [exact Q0|]. split; [exact R0|]. split; [exact R0|].
  split; [exact Q4|]. split; [exact Q4|]. split; [exact R4|exact R4].
Qed.

(** ** The blocks parse, and the delivered sections are the parsed ones *)

(** Unlike HS657's one-octet blocks, these parse: the Required Insert
    Count is 0 and the Delta Base is 0, so a reader needs no dynamic entry
    and is never blocked, and the field lines are static-table references
    (F316).  Each [XDec] here delivers the section its block parses to,
    and its last argument is the place of that section among the units
    read on its lane, which for each of these frames is the first, [0]
    (HS-F320).

    What the lines *decode to* is another matter, and [blocks_decode_not_declared]
    settles it in the open (HS-F319): the request blocks carry one and two
    static references where the declared requests have four fields, and the
    first response block carries one where the declared response has two,
    so what a reader decodes here is *not* what the writer holds the frame
    to carry.  This execution is a witness at the frame layer, and of
    parsing; an encoding that decodes to the declared fields is HS660's. *)
Theorem blocks_parse (t : table) :
  HFQpackWire.parse_section unlimited t 0 blk0 = Some sec0
  /\ HFQpackWire.parse_section unlimited t 4 blk4 = Some sec4
  /\ HFQpackWire.parse_section unlimited t 0 rblk0 = Some rsec0
  /\ HFQpackWire.parse_section unlimited t 4 rblk4 = Some rsec4.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.

Theorem blocks_decode_not_declared :
  (exists fs, HFQpackSection.decode_section (start 0) false sec0 = Decoded fs /\ fs <> query)
  /\ (exists fs, HFQpackSection.decode_section (start 0) false sec4 = Decoded fs /\ fs <> q2)
  /\ (exists fs, HFQpackSection.decode_section (start 0) false rsec0 = Decoded fs /\ fs <> answer).
Proof.
  split; [eexists; split; [vm_compute; reflexivity|vm_compute; intros E; discriminate E]|].
  split; eexists; split; [vm_compute; reflexivity|vm_compute; intros E; discriminate E|vm_compute; reflexivity|vm_compute; intros E; discriminate E].
Qed.

Theorem no_blocking_and_no_acknowledgement :
  HFQpackDecode.acknowledge sec0 = None /\ HFQpackDecode.acknowledge sec4 = None
  /\ HFQpackDecode.acknowledge rsec0 = None /\ HFQpackDecode.acknowledge rsec4 = None.
Proof. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity. Qed.

(** ** The witness is heterogeneous *)

Theorem requests_differ : said_frames AtClient 0 two_t <> said_frames AtClient 4 two_t.
Proof. vm_compute. intros E. discriminate E. Qed.

Theorem responses_differ : said_frames AtServer 0 two_t <> said_frames AtServer 4 two_t.
Proof. vm_compute. intros E. discriminate E. Qed.

Theorem request_fields_differ : query <> q2.
Proof. vm_compute. intros E. discriminate E. Qed.

(** ** Answered in the opposite order *)

Theorem answered_in_reverse :
  said_frames AtServer 4 two_pre = [FHeaders rblk4; FData (B "c"); FData (B "d")]
  /\ heard_frames AtClient 4 two_pre = [FHeaders rblk4; FData (B "c"); FData (B "d")]
  /\ In (XFin AtServer 4) two_pre
  /\ said_frames AtServer 0 two_pre = []
  /\ said_frames AtServer 0 two_t = [FHeaders rblk0; FData (B "a"); FData (B "b")]
  /\ said_frames AtClient 0 two_pre = said_frames AtClient 0 two_t.
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  split; [vm_compute; tauto|]. split; [reflexivity|].
  split; reflexivity.
Qed.

(** ** Nothing crosses between the two streams *)

Theorem read_per_stream :
  heard_frames AtServer 0 two_t = said_frames AtClient 0 two_t
  /\ heard_frames AtServer 4 two_t = said_frames AtClient 4 two_t
  /\ heard_frames AtClient 0 two_t = said_frames AtServer 0 two_t
  /\ heard_frames AtClient 4 two_t = said_frames AtServer 4 two_t.
Proof. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity. Qed.

(** ** The messages, and an exchange on each stream *)

Theorem two_request_events :
  said_events AtClient 0 two_t = qstream
  /\ said_events AtClient 4 two_t = [Headers q2].
Proof. split; reflexivity. Qed.

Theorem two_response_events :
  said_events AtServer 0 two_t = XH3.rs0
  /\ said_events AtServer 4 two_t = XH3.rs4.
Proof. split; reflexivity. Qed.

Theorem two_exchanges :
  exchange unextended no_hop no_extra 0 0 qstream XH3.rs0 get
  /\ exchange unextended no_hop no_extra 4 4 [Headers q2] XH3.rs4 get.
Proof. split; [exact XH3.stream0|exact exch2]. Qed.

(** ** The witness, in one statement *)

Theorem two_requests_reverse_order :
  (exists s, H3Dom two_t s)
  /\ UnitsOK
  /\ said_frames AtClient 0 two_t <> said_frames AtClient 4 two_t
  /\ said_frames AtServer 0 two_t <> said_frames AtServer 4 two_t
  /\ query <> q2
  /\ said_frames AtServer 0 two_pre = []
  /\ In (XFin AtServer 4) two_pre
  /\ In (XFin AtServer 0) two_t
  /\ heard_frames AtServer 0 two_t = said_frames AtClient 0 two_t
  /\ heard_frames AtServer 4 two_t = said_frames AtClient 4 two_t
  /\ heard_frames AtClient 0 two_t = said_frames AtServer 0 two_t
  /\ heard_frames AtClient 4 two_t = said_frames AtServer 4 two_t
  /\ exchange unextended no_hop no_extra 0 0 qstream XH3.rs0 get
  /\ exchange unextended no_hop no_extra 4 4 [Headers q2] XH3.rs4 get.
Proof.
  split; [exact two_is_a_run|]. split; [exact two_units|].
  split; [exact requests_differ|]. split; [exact responses_differ|].
  split; [exact request_fields_differ|].
  destruct answered_in_reverse as (_ & _ & F & Z & _ & _).
  split; [exact Z|]. split; [exact F|].
  split; [vm_compute; tauto|].
  destruct read_per_stream as (P0 & P4 & P0' & P4').
  split; [exact P0|]. split; [exact P4|]. split; [exact P0'|]. split; [exact P4'|].
  split; [exact XH3.stream0|exact exch2].
Qed.
