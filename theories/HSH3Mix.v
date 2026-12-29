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
    a blocked stream does not hold up the other streams.

    - [mix_is_a_run]: it is a run of the connection;
    - [mix_writes_client] and the three like it: both ends write and read
      by HF's rules, with capacity 128 and one blocked stream;
    - [mix_says_both_client], [mix_takes_both_server] and the two like
      them, [mix_early_client], [mix_early_server]: the capacity and the
      budget are the ones SETTINGS carry, and before an end has read the
      peer's SETTINGS it writes under both defaults;
    - [mix_client_conforms], [mix_server_conforms]: so both ends are
      [HFXBudget.H3Budgeted], and [mix_is_a_pair] puts the execution in
      HS660's domain [HSH3Fit.H3Fit] - the domain now has a second,
      heterogeneous member;
    - [mix_blocked_vs_static]: stream 0's section waits
      ([HFQpackSection.Wait]) while stream 4's decodes from the static
      table alone;
    - [mix_requests_differ], [mix_responses_differ]: the content of the
      two streams differs in both directions;
    - [mix_delivery_order], [mix_answers_in_reverse]: stream 0's request
      is read first and delivered last; stream 4 is answered whole and
      read whole, its field section delivered, while the server has
      written *nothing at all* on stream 0;
    - [mix_blocked_does_not_block]: and at that point no section of
      stream 0 has been delivered by either end;
    - [mix_consistent], [mix_second_request_origin],
      [mix_first_request_origin]: the domain's results carry over - both
      directions are interpreted consistently, and each delivery has its
      source in the execution before it. *)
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

(** ** The duties that are not about one lane *)

Lemma mix_ids : forall i, In i (sids mix_t) -> in_range i.
Proof.
  intros i I. vm_compute in I.
  repeat (destruct I as [<-|I]; [apply in_range_small; lia|]). destruct I.
Qed.

Lemma mix_no_abandon : existsb is_abandon mix_t = false.
Proof. vm_compute. reflexivity. Qed.

Theorem mix_final r : Final r mix_t.
Proof.
  intros t1 t2 id f j txt blk E. exfalso.
  assert (I : In (XDec r (Abandon id f) j) mix_t) by (rewrite E; apply in_elt).
  pose proof mix_no_abandon as N.
  rewrite (proj2 (existsb_exists is_abandon mix_t)
    (ex_intro _ (XDec r (Abandon id f) j) (conj I eq_refl))) in N.
  discriminate N.
Qed.

Theorem mix_one_control_client : OneControl AtClient mix_t.
Proof.
  assert (K : forall s x rest, said AtClient s mix_t = (x, UType 0) :: rest -> s = 10).
  { intros s x rest E. do 12 (destruct s as [|s]; [vm_compute in E; first [discriminate E|reflexivity]|]).
    vm_compute in E. discriminate E. }
  intros s1 s2 (x1 & r1 & E1) (x2 & r2 & E2). rewrite (K _ _ _ E1), (K _ _ _ E2). reflexivity.
Qed.

Theorem mix_one_control_server : OneControl AtServer mix_t.
Proof.
  assert (K : forall s x rest, said AtServer s mix_t = (x, UType 0) :: rest -> s = 11).
  { intros s x rest E. do 13 (destruct s as [|s]; [vm_compute in E; first [discriminate E|reflexivity]|]).
    vm_compute in E. discriminate E. }
  intros s1 s2 (x1 & r1 & E1) (x2 & r2 & E2). rewrite (K _ _ _ E1), (K _ _ _ E2). reflexivity.
Qed.

(** ** Capacity and budget, announced and adopted *)

Theorem mix_says_both_client : AnnouncesBoth AtClient 10 mix_t 128 1.
Proof.
  exists s_pairs, True. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_sent|]. split; left; reflexivity.
Qed.

Theorem mix_says_both_server : AnnouncesBoth AtServer 11 mix_t 128 1.
Proof.
  exists s_pairs, True. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_sent|]. split; left; reflexivity.
Qed.

Theorem mix_takes_both_client : AdoptsBoth AtClient 11 mix_t 128 1.
Proof.
  exists s_pairs, (fun _ => False), fit_view. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_applied|]. split; reflexivity.
Qed.

Theorem mix_takes_both_server : AdoptsBoth AtServer 10 mix_t 128 1.
Proof.
  exists s_pairs, (fun _ => False), fit_view. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_applied|]. split; reflexivity.
Qed.

(** ** Nothing dynamic before the peer's SETTINGS *)

Definition mix_early_s : list xev := snocs [] (firstn 6 mix_events).
Definition mix_early_c : list xev := snocs [] (firstn 9 mix_events).
Definition mix_hear_s : xev := XRead AtServer 10 s_frame (UFrame (FSettings s_pairs)).
Definition mix_hear_c : xev := XRead AtClient 11 s_frame (UFrame (FSettings s_pairs)).

Theorem mix_early_writes_server : exists o, Out unlimited unlimited 0 0 AtServer mix_early_s o.
Proof. eexists. cbv beta iota fix delta [mix_early_s snocs mix_events firstn]. fow. Qed.

Theorem mix_early_writes_client : exists o, Out unlimited unlimited 0 0 AtClient mix_early_c o.
Proof. eexists. cbv beta iota fix delta [mix_early_c snocs mix_events firstn]. fow. Qed.

Theorem mix_early_server : EarlyStatic AtServer mix_t.
Proof.
  destruct mix_early_writes_server as (o & O).
  assert (E : mix_t = mix_early_s ++ mix_hear_s :: skipn 7 mix_events) by reflexivity.
  rewrite E. refine (early_until AtServer mix_early_s mix_hear_s _ unlimited unlimited o 10 s_pairs O _).
  exists [x00], s_frame. split; vm_compute; reflexivity.
Qed.

Theorem mix_early_client : EarlyStatic AtClient mix_t.
Proof.
  destruct mix_early_writes_client as (o & O).
  assert (E : mix_t = mix_early_c ++ mix_hear_c :: skipn 10 mix_events) by reflexivity.
  rewrite E. refine (early_until AtClient mix_early_c mix_hear_c _ unlimited unlimited o 11 s_pairs O _).
  exists [x00], s_frame. split; vm_compute; reflexivity.
Qed.

(** ** Each end conforms, and the execution is in HS660's domain *)

Theorem mix_client_conforms : H3Budgeted AtClient mix_t 128 1 128 1.
Proof.
  split; [destruct mix_writes_client as (o & O); exists unlimited, unlimited, o; exact O|].
  split; [destruct mix_reads_client as (i & I); exists unlimited, unlimited, i; exact I|].
  split; [exact (mix_final AtClient)|]. split; [exact mix_one_control_client|].
  split; [exists 10; exact mix_says_both_client|].
  split; [exists 11; exact mix_takes_both_client|exact mix_early_client].
Qed.

Theorem mix_server_conforms : H3Budgeted AtServer mix_t 128 1 128 1.
Proof.
  split; [destruct mix_writes_server as (o & O); exists unlimited, unlimited, o; exact O|].
  split; [destruct mix_reads_server as (i & I); exists unlimited, unlimited, i; exact I|].
  split; [exact (mix_final AtServer)|]. split; [exact mix_one_control_server|].
  split; [exists 11; exact mix_says_both_server|].
  split; [exists 10; exact mix_takes_both_server|exact mix_early_server].
Qed.

Theorem mix_is_a_pair : exists s, H3Fit mix_t s 128 1 128 1.
Proof.
  destruct mix_is_a_run as (s & R). exists s. constructor.
  - constructor; [exact R|exact mix_ids].
  - exact mix_client_conforms.
  - exact mix_server_conforms.
Qed.

(** ** Two kinds of stream, answered in the opposite order *)

Definition mix_upto4 : list xev := snocs [] (firstn mix_phase1 mix_events).

Theorem mix_upto4_prefix : exists u, mix_t = mix_upto4 ++ u.
Proof. exists (skipn mix_phase1 mix_events). reflexivity. Qed.

(** The two streams are of different kinds: stream 0's section waits for
    the dynamic table, stream 4's needs nothing but the static one. *)
Theorem mix_blocked_vs_static :
  decode_section (start 128) false qsec = Wait
  /\ decode_section (start 128) false sec4 = Decoded q2
  /\ ric qsec = 2 /\ ric sec4 = 0.
Proof.
  split; [exact (proj1 (proj2 request_block_decodes))|].
  split; [exact (proj1 (proj2 second_request_decodes))|].
  split; reflexivity.
Qed.

(** Their content differs, in both directions. *)
Theorem mix_requests_differ : query <> q2.
Proof. intros E. vm_compute in E. discriminate E. Qed.

Theorem mix_responses_differ : answer <> a4.
Proof. intros E. vm_compute in E. discriminate E. Qed.

(** Where the deliveries are: stream 4's section is delivered by the
    server before stream 0's, although stream 0's request was read first. *)
Theorem mix_delivery_order :
  nth_error mix_events 20 = Some (XRead AtServer 0 qhead (UFrame (FHeaders qblk)))
  /\ nth_error mix_events 23 = Some (XDec AtServer (Deliver sec4 q2 None) 0)
  /\ nth_error mix_events 36 = Some (XDec AtServer (Deliver qsec query (Some (Ack 0))) 0).
Proof. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.

(** Stream 4 is answered whole and read whole - the client has delivered
    its field section - while the server has written **nothing at all** on
    stream 0.  The responses complete in the opposite order to the
    requests. *)
Theorem mix_answers_in_reverse :
  said AtServer 4 mix_upto4 = [(r4head, UFrame (FHeaders rb4))]
  /\ heard AtClient 4 mix_upto4 = [(r4head, UFrame (FHeaders rb4))]
  /\ nth_error mix_events 30 = Some (XDec AtClient (Deliver rsec4 a4 None) 0)
  /\ said AtServer 0 mix_upto4 = [].
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.

(** And at that point stream 0's section has still not been delivered by
    anyone: a blocked stream does not hold up the other streams. *)
Definition delivers_on (id : nat) (e : xev) : bool :=
  match e with XDec _ (Deliver s _ _) _ => stream s =? id | _ => false end.

Theorem mix_blocked_does_not_block :
  existsb (delivers_on 0) mix_upto4 = false
  /\ existsb (delivers_on 4) mix_upto4 = true.
Proof. split; vm_compute; reflexivity. Qed.

(** ** What HS660's domain gives this witness *)

Theorem mix_consistent : Consistent3 AtClient mix_t /\ Consistent3 AtServer mix_t.
Proof. destruct mix_is_a_pair as (s & H). exact (fit_consistent_both _ _ _ _ _ _ H). Qed.

(** Each delivery has its source in the execution that went before it
    (HS-F329 on this witness), for both requests. *)
Theorem mix_second_request_origin : exists t1 t2 txt blk,
  mix_t = t1 ++ XDec AtServer (Deliver sec4 q2 None) 0 :: t2
  /\ nth_error (sayings AtClient 4 t1) 0 = Some (txt, UFrame (FHeaders blk), Some q2).
Proof.
  destruct mix_is_a_pair as (s & H).
  destruct (nth_error_split mix_t 23 ltac:(vm_compute; reflexivity)) as (t1 & t2 & E & _).
  destruct (fit_origin_server _ _ _ _ _ _ t1 t2 sec4 q2 None 0 H E) as (txt & blk & N).
  exists t1, t2, txt, blk. split; [exact E|exact N].
Qed.

Theorem mix_first_request_origin : exists t1 t2 txt blk,
  mix_t = t1 ++ XDec AtServer (Deliver qsec query (Some (Ack 0))) 0 :: t2
  /\ nth_error (sayings AtClient 0 t1) 0 = Some (txt, UFrame (FHeaders blk), Some query).
Proof.
  destruct mix_is_a_pair as (s & H).
  destruct (nth_error_split mix_t 36 ltac:(vm_compute; reflexivity)) as (t1 & t2 & E & _).
  destruct (fit_origin_server _ _ _ _ _ _ t1 t2 qsec query (Some (Ack 0)) 0 H E) as (txt & blk & N).
  exists t1, t2, txt, blk. split; [exact E|exact N].
Qed.
