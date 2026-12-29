(** * HS663 (file HSH3Mix): two concurrent requests, answered in the
      opposite order, both ends QPACK-compliant

    HS658 gave a heterogeneous, out-of-order witness at the frame and
    parse layer only; HS660 gave a compliant exchange with a single
    request.  This file puts the two together, which is what the review
    (P0 of HS662's list) asked for: two request streams whose content
    differs, completed in the opposite order, with both ends conforming
    to [HFXBudget.H3Budgeted] - capacity and blocked-stream budget both
    announced in SETTINGS and adopted from them.

    The two streams are of different kinds, in the QPACK sense that
    matters here:
    - stream 0 carries HS660's blocked request: its field section refers
      to two entries the encoder has written but the decoder has not yet
      read, so it waits;
    - stream 4 carries a request whose section refers to nothing dynamic
      (static indices and literals with static names), so it can be
      delivered at once, and its response carries no body at all.
    The server answers stream 4 whole - and the client reads it whole -
    while stream 0's section is still waiting.  So the witness shows that
    a blocked stream does not hold up the other streams. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXConform HFXBudget HFXH3JointEx HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit.
From FvHttp Require XH3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The second request and its answer *)

(** A block with no dynamic reference: two static indices and two
    literals with static names.  It decodes to [HSH3Two.q2], HS658's
    second request, so this stream's content differs from stream 0's. *)
Definition blk4 : bytes := [x00; x00; xd1; xd7; x70; x01; x62; x71; x02; x2f; x78].
Definition rb4 : bytes := [x00; x00; xd9].
Definition q4head : bytes := [x01; x0b] ++ blk4.
Definition r4head : bytes := [x01; x03] ++ rb4.
Definition sec4 : section := SectionData 4 0 0
  [Indexed (Static 17); Indexed (Static 23); Named true (Static 0) (B "b"); Named true (Static 1) (B "/x")].
Definition rsec4 : section := SectionData 4 0 0 [Indexed (Static 25)].
Definition a4 : list field := [(status_name, B "200")].

Theorem second_request_decodes :
  HFQpackWire.parse_section unlimited (start 128) 4 blk4 = Some sec4
  /\ decode_section (start 128) false sec4 = Decoded q2
  /\ ric sec4 = 0.
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|reflexivity]. Qed.

Theorem second_response_decodes :
  HFQpackWire.parse_section unlimited (start 128) 4 rb4 = Some rsec4
  /\ decode_section (start 128) false rsec4 = Decoded a4
  /\ ric rsec4 = 0.
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|reflexivity]. Qed.

(** ** The execution *)

(** The whole execution, as one list.  Events 1 to 31 bring stream 4 to
    completion while stream 0's section still waits; the rest unblock
    stream 0, deliver it and answer it. *)
Definition mix_events : list xev :=
  [ XSay AtClient 10 [x00] (UType 0) None
  ; XSay AtClient 10 s_frame (UFrame (FSettings s_pairs)) None
  ; XSay AtServer 11 [x00] (UType 0) None
  ; XSay AtServer 11 s_frame (UFrame (FSettings s_pairs)) None
  ; XArrive AtClient 10 8
  ; XRead AtServer 10 [x00] (UType 0)
  ; XRead AtServer 10 s_frame (UFrame (FSettings s_pairs))
  ; XArrive AtServer 11 8
  ; XRead AtClient 11 [x00] (UType 0)
  ; XRead AtClient 11 s_frame (UFrame (FSettings s_pairs))
  ; XSay AtClient 2 [x02] (UType 2) None
  ; XSay AtClient 2 b_cap (UIns (SetCapacity 128)) None
  ; XSay AtClient 2 b_auth (UIns i_auth) None
  ; XSay AtClient 2 b_path (UIns i_path) None
  ; XSay AtClient 0 qhead (UFrame (FHeaders qblk)) (Some query)
  ; XFin AtClient 0
  ; XSay AtClient 4 q4head (UFrame (FHeaders blk4)) (Some q2)
  ; XFin AtClient 4
  ; XSay AtClient 6 [x03] (UType 3) None
  ; XArrive AtClient 0 8
  ; XRead AtServer 0 qhead (UFrame (FHeaders qblk))
  ; XArrive AtClient 4 13
  ; XRead AtServer 4 q4head (UFrame (FHeaders blk4))
  ; XDec AtServer (Deliver sec4 q2 None) 0
  ; XSay AtServer 3 [x02] (UType 2) None
  ; XSay AtServer 7 [x03] (UType 3) None
  ; XSay AtServer 4 r4head (UFrame (FHeaders rb4)) (Some a4)
  ; XFin AtServer 4
  ; XArrive AtServer 4 5
  ; XRead AtClient 4 r4head (UFrame (FHeaders rb4))
  ; XDec AtClient (Deliver rsec4 a4 None) 0
  ; XArrive AtClient 2 10
  ; XRead AtServer 2 [x02] (UType 2)
  ; XRead AtServer 2 b_cap (UIns (SetCapacity 128))
  ; XRead AtServer 2 b_auth (UIns i_auth)
  ; XRead AtServer 2 b_path (UIns i_path)
  ; XDec AtServer (Deliver qsec query (Some (Ack 0))) 0
  ; XSay AtServer 7 [x80] (UFeed (Ack 0)) None
  ; XSay AtServer 3 b_cap (UIns (SetCapacity 128)) None
  ; XSay AtServer 3 b_len (UIns i_len) None
  ; XSay AtServer 0 rhead (UFrame (FHeaders rblk)) (Some answer)
  ; XSay AtServer 0 da (UFrame (FData (B "a"))) None
  ; XSay AtServer 0 db (UFrame (FData (B "b"))) None
  ; XFin AtServer 0
  ; XArrive AtServer 7 2
  ; XRead AtClient 7 [x03] (UType 3)
  ; XRead AtClient 7 [x80] (UFeed (Ack 0))
  ; XArrive AtServer 3 6
  ; XRead AtClient 3 [x02] (UType 2)
  ; XRead AtClient 3 b_cap (UIns (SetCapacity 128))
  ; XRead AtClient 3 b_len (UIns i_len)
  ; XArrive AtServer 0 12
  ; XRead AtClient 0 rhead (UFrame (FHeaders rblk))
  ; XRead AtClient 0 da (UFrame (FData (B "a")))
  ; XRead AtClient 0 db (UFrame (FData (B "b")))
  ; XDec AtClient (Deliver rsec answer (Some (Ack 0))) 0
  ; XSay AtClient 6 [x80] (UFeed (Ack 0)) None
  ; XArrive AtClient 6 2
  ; XRead AtServer 6 [x03] (UType 3)
  ; XRead AtServer 6 [x80] (UFeed (Ack 0)) ].
Definition mix_phase1 : nat := 31.

Definition mix_t : list xev := snocs [] mix_events.

Theorem mix_is_a_run : exists s, XRun mix_t s.
Proof. eexists. apply xgo_ok. vm_compute. reflexivity. Qed.

(** ** Each end plays both of its parts *)

Theorem mix_writes_client : exists o, Out unlimited unlimited 128 1 AtClient mix_t o.
Proof. eexists. cbv beta iota fix delta [mix_t snocs mix_events]. fow. Qed.

Theorem mix_reads_server : exists i, In_ unlimited unlimited 128 1 AtServer mix_t i.
Proof. eexists. cbv beta iota fix delta [mix_t snocs mix_events]. fir. Qed.

Theorem mix_writes_server : exists o, Out unlimited unlimited 128 1 AtServer mix_t o.
Proof. eexists. cbv beta iota fix delta [mix_t snocs mix_events]. fow. Qed.

Theorem mix_reads_client : exists i, In_ unlimited unlimited 128 1 AtClient mix_t i.
Proof. eexists. cbv beta iota fix delta [mix_t snocs mix_events]. fir. Qed.
