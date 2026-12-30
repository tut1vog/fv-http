(** * HS669-C-1b (file HSH3Part): a message being taken, stage by stage
      (F351's witness)

    The review asked for one execution whose prefixes separate

      A  the writer has not ended the lane, the initial field section is
         delivered, the body is not read to the end;
      B  the writer has ended it, the section is delivered, the body is
         still not read to the end;
      C  the writer has ended it, the section is delivered, the body is
         read to the end.

    [par_events] is HS660's execution with two events moved: the client
    delivers the response fields as soon as it has read the HEADERS
    frame, and the server ends the lane between the client's two DATA
    reads.  Nothing else changes, and it is still a run of the transport.

    - [par_stage_a], [par_stage_b], [par_stage_c]: the three states;
    - [par_b_vs_c], [par_old_whole_at_b]: B and C are told apart by
      [HSH3Live.ReadComplete] and **not** by HS669-A's
      [HSH3Read.ReaderWhole], which holds at B already.  That is F351 on
      a concrete execution: the writer's FIN is not the reader's
      consumption. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXH3End HFXConform HFXBudget HFXH3JointEx HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit HSH3Once
  HSH3Mix HSH3Cut HSH3Fin HSH3Blk HSH3Msg HSH3Read HSH3Hold HSH3Live.
From FvHttp Require XH3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition par_events : list xev :=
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
  ; XSay AtClient 6 [x03] (UType 3) None
  ; XArrive AtClient 0 8
  ; XRead AtServer 0 qhead (UFrame (FHeaders qblk))
  ; XArrive AtClient 2 10
  ; XRead AtServer 2 [x02] (UType 2)
  ; XRead AtServer 2 b_cap (UIns (SetCapacity 128))
  ; XRead AtServer 2 b_auth (UIns i_auth)
  ; XRead AtServer 2 b_path (UIns i_path)
  ; XDec AtServer (Deliver qsec query (Some (Ack 0))) 0
  ; XSay AtServer 7 [x03] (UType 3) None
  ; XSay AtServer 7 [x80] (UFeed (Ack 0)) None
  ; XSay AtServer 3 [x02] (UType 2) None
  ; XSay AtServer 3 b_cap (UIns (SetCapacity 128)) None
  ; XSay AtServer 3 b_len (UIns i_len) None
  ; XSay AtServer 0 rhead (UFrame (FHeaders rblk)) (Some answer)
  ; XSay AtServer 0 da (UFrame (FData (B "a"))) None
  ; XSay AtServer 0 db (UFrame (FData (B "b"))) None
  ; XArrive AtServer 7 2
  ; XRead AtClient 7 [x03] (UType 3)
  ; XRead AtClient 7 [x80] (UFeed (Ack 0))
  ; XArrive AtServer 3 6
  ; XRead AtClient 3 [x02] (UType 2)
  ; XRead AtClient 3 b_cap (UIns (SetCapacity 128))
  ; XRead AtClient 3 b_len (UIns i_len)
  ; XArrive AtServer 0 12
  ; XRead AtClient 0 rhead (UFrame (FHeaders rblk))
  ; XDec AtClient (Deliver rsec answer (Some (Ack 0))) 0
  ; XRead AtClient 0 da (UFrame (FData (B "a")))
  ; XFin AtServer 0
  ; XRead AtClient 0 db (UFrame (FData (B "b")))
  ; XSay AtClient 6 [x80] (UFeed (Ack 0)) None
  ; XArrive AtClient 6 2
  ; XRead AtServer 6 [x03] (UType 3)
  ; XRead AtServer 6 [x80] (UFeed (Ack 0)) ].

Definition par_t : list xev := snocs [] par_events.

Theorem par_is_a_run : exists s, XRun par_t s.
Proof. eexists. apply xgo_ok. vm_compute. reflexivity. Qed.

(** ** The three stages

    Positions in [par_events]: 41 the client reads the HEADERS frame, 42
    it delivers the response fields, 43 it reads the first DATA frame, 44
    the server ends the lane, 45 the client reads the second DATA frame.
    So [firstn 44] is A, [firstn 45] is B, [firstn 46] is C. *)

Definition par_a : list xev := firstn 44 par_t.
Definition par_b : list xev := firstn 45 par_t.
Definition par_c : list xev := firstn 46 par_t.

(** A: the lane is open, the fields are delivered, one DATA frame is in. *)
Theorem par_stage_a :
  exists s, XRun par_a s
    /\ ~ WriterEnded AtClient 0 par_a
    /\ ReaderMessage (HFH3Frames.Reply get) AtClient 0 par_a
    /\ ~ ReadComplete AtClient 0 s
    /\ LifePart (HFH3Frames.Reply get) AtClient 0 par_a s.
Proof.
  eexists. split; [apply xgo_ok; vm_compute; reflexivity|].
  split.
  - unfold WriterEnded. intros I. vm_compute in I.
    repeat (destruct I as [E|I]; [discriminate E|]). exact I.
  - split; [apply has_message_is; vm_compute; reflexivity|].
    split; [intros C; apply read_complete_is in C; vm_compute in C; discriminate C|].
    split; [apply has_message_is; vm_compute; reflexivity|].
    intros C. apply read_complete_is in C. vm_compute in C. discriminate C.
Qed.

(** B: the server has ended the lane, and the second DATA frame is still
    unread.  The message is there, the reading is not done. *)
Theorem par_stage_b :
  exists s, XRun par_b s
    /\ WriterEnded AtClient 0 par_b
    /\ ReaderMessage (HFH3Frames.Reply get) AtClient 0 par_b
    /\ ~ ReadComplete AtClient 0 s
    /\ LifePart (HFH3Frames.Reply get) AtClient 0 par_b s.
Proof.
  eexists. split; [apply xgo_ok; vm_compute; reflexivity|].
  split; [unfold WriterEnded; vm_compute; repeat (try (now left); right)|].
  split; [apply has_message_is; vm_compute; reflexivity|].
  split; [intros C; apply read_complete_is in C; vm_compute in C; discriminate C|].
  split; [apply has_message_is; vm_compute; reflexivity|].
  intros C. apply read_complete_is in C. vm_compute in C. discriminate C.
Qed.

(** C: the last frame is read too. *)
Theorem par_stage_c :
  exists s, XRun par_c s
    /\ WriterEnded AtClient 0 par_c
    /\ ReaderMessage (HFH3Frames.Reply get) AtClient 0 par_c
    /\ ReadComplete AtClient 0 s
    /\ LifeWhole (HFH3Frames.Reply get) AtClient 0 par_c s.
Proof.
  eexists. split; [apply xgo_ok; vm_compute; reflexivity|].
  split; [unfold WriterEnded; vm_compute; repeat (try (now left); right)|].
  split; [apply has_message_is; vm_compute; reflexivity|].
  split; [apply read_complete_is; vm_compute; reflexivity|].
  split; [apply has_message_is; vm_compute; reflexivity|].
  apply read_complete_is. vm_compute. reflexivity.
Qed.

(** ** What the old reading cannot see (F351 on this execution)

    At B the server has ended the lane, so HS669-A's [PeerFinished]
    holds, and the structure the reader has is [Content [] answer [B "a"]]
    - so HS669-A calls B *whole*, although the reader has not taken the
      second DATA frame.  Worse, [ReaderPart] is impossible at B, because
    it asks for the lane to be open: the old three-way split has no state
    for "ended by the writer, not yet taken by the reader" at all. *)
Theorem par_old_whole_at_b :
  ReaderWhole (HFH3Frames.Reply get) AtClient 0 par_b [] answer [B "a"]
  /\ forall is_ h bs, ~ ReaderPart (HFH3Frames.Reply get) AtClient 0 par_b is_ h bs.
Proof.
  split.
  - exists [Headers answer; Data (B "a")]. split; [vm_compute; reflexivity|].
    split; [vm_compute; reflexivity|].
    unfold PeerFinished. vm_compute. repeat (try (now left); right).
  - intros is_ h bs (evs & _ & _ & N). apply N.
    unfold PeerFinished. vm_compute. repeat (try (now left); right).
Qed.

(** And the new reading does tell B from C: the same execution, one read
    further, moves from [LifePart] to [LifeWhole].  The writer's FIN is
    not the reader's consumption. *)
Theorem par_b_and_c_differ :
  (exists s, XRun par_b s /\ LifePart (HFH3Frames.Reply get) AtClient 0 par_b s)
  /\ (exists s, XRun par_c s /\ LifeWhole (HFH3Frames.Reply get) AtClient 0 par_c s)
  /\ par_c = par_b ++ [XRead AtClient 0 db (UFrame (FData (B "b")))].
Proof.
  split.
  - destruct par_stage_b as (s & R & _ & _ & _ & L). exists s. split; [exact R|exact L].
  - split.
    + destruct par_stage_c as (s & R & _ & _ & _ & L). exists s. split; [exact R|exact L].
    + vm_compute. reflexivity.
Qed.

(** ** HS666's cancelled stream, under the new reading (regression)

    The server's field section was never delivered there, so on the new
    reading the lane has no instance at all - the [LifeNone] state. *)
Theorem cut_life_none : LifeNone HFH3Frames.Request AtServer 0 cut_t.
Proof.
  apply life_none_iff. intros C. apply has_message_is in C.
  vm_compute in C. discriminate C.
Qed.

(** ** The execution is in the domain

    The same duties HS660 and HS666 discharge, for the reordered
    execution: both ends write and read legally, the lane bookkeeping is
    final, each end has one control lane, capacity and budget are
    announced and adopted, and nothing dynamic happens before the peer's
    SETTINGS. *)

Theorem par_writes_client : exists o, Out unlimited unlimited 128 1 AtClient par_t o.
Proof. eexists. cbv beta iota fix delta [par_t snocs par_events]. fow. Qed.

Theorem par_reads_server : exists i, In_ unlimited unlimited 128 1 AtServer par_t i.
Proof. eexists. cbv beta iota fix delta [par_t snocs par_events]. fir. Qed.

Theorem par_writes_server : exists o, Out unlimited unlimited 128 1 AtServer par_t o.
Proof. eexists. cbv beta iota fix delta [par_t snocs par_events]. fow. Qed.

Theorem par_reads_client : exists i, In_ unlimited unlimited 128 1 AtClient par_t i.
Proof. eexists. cbv beta iota fix delta [par_t snocs par_events]. fir. Qed.

Lemma par_ids : forall i, In i (sids par_t) -> in_range i.
Proof.
  intros i I. vm_compute in I.
  repeat (destruct I as [<-|I]; [apply in_range_small; lia|]). destruct I.
Qed.

Theorem par_final r : Final r par_t.
Proof. apply final_from_check. destruct r; vm_compute; reflexivity. Qed.

Theorem par_one_control_client : OneControl AtClient par_t.
Proof.
  assert (K : forall s x rest, said AtClient s par_t = (x, UType 0) :: rest -> s = 10).
  { intros s x rest E. do 12 (destruct s as [|s]; [vm_compute in E; first [discriminate E|reflexivity]|]).
    vm_compute in E. discriminate E. }
  intros s1 s2 (x1 & r1 & E1) (x2 & r2 & E2). rewrite (K _ _ _ E1), (K _ _ _ E2). reflexivity.
Qed.

Theorem par_one_control_server : OneControl AtServer par_t.
Proof.
  assert (K : forall s x rest, said AtServer s par_t = (x, UType 0) :: rest -> s = 11).
  { intros s x rest E. do 13 (destruct s as [|s]; [vm_compute in E; first [discriminate E|reflexivity]|]).
    vm_compute in E. discriminate E. }
  intros s1 s2 (x1 & r1 & E1) (x2 & r2 & E2). rewrite (K _ _ _ E1), (K _ _ _ E2). reflexivity.
Qed.

Theorem par_says_both_client : AnnouncesBoth AtClient 10 par_t 128 1.
Proof.
  exists s_pairs, True. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_sent|]. split; left; reflexivity.
Qed.

Theorem par_says_both_server : AnnouncesBoth AtServer 11 par_t 128 1.
Proof.
  exists s_pairs, True. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_sent|]. split; left; reflexivity.
Qed.

Theorem par_takes_both_client : AdoptsBoth AtClient 11 par_t 128 1.
Proof.
  exists s_pairs, (fun _ => False), fit_view. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_applied|]. split; reflexivity.
Qed.

Theorem par_takes_both_server : AdoptsBoth AtServer 10 par_t 128 1.
Proof.
  exists s_pairs, (fun _ => False), fit_view. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_applied|]. split; reflexivity.
Qed.

Definition par_early_s : list xev := snocs [] (firstn 6 par_events).
Definition par_early_c : list xev := snocs [] (firstn 9 par_events).
Definition par_hear_s : xev := XRead AtServer 10 s_frame (UFrame (FSettings s_pairs)).
Definition par_hear_c : xev := XRead AtClient 11 s_frame (UFrame (FSettings s_pairs)).

Theorem par_early_writes_server : exists o, Out unlimited unlimited 0 0 AtServer par_early_s o.
Proof. eexists. cbv beta iota fix delta [par_early_s snocs par_events firstn]. fow. Qed.

Theorem par_early_writes_client : exists o, Out unlimited unlimited 0 0 AtClient par_early_c o.
Proof. eexists. cbv beta iota fix delta [par_early_c snocs par_events firstn]. fow. Qed.

Theorem par_early_server : EarlyStatic AtServer par_t.
Proof.
  destruct par_early_writes_server as (o & O).
  assert (E : par_t = par_early_s ++ par_hear_s :: skipn 7 par_events) by reflexivity.
  rewrite E. refine (early_until AtServer par_early_s par_hear_s _ unlimited unlimited o 10 s_pairs O _).
  exists [x00], s_frame. split; vm_compute; reflexivity.
Qed.

Theorem par_early_client : EarlyStatic AtClient par_t.
Proof.
  destruct par_early_writes_client as (o & O).
  assert (E : par_t = par_early_c ++ par_hear_c :: skipn 10 par_events) by reflexivity.
  rewrite E. refine (early_until AtClient par_early_c par_hear_c _ unlimited unlimited o 11 s_pairs O _).
  exists [x00], s_frame. split; vm_compute; reflexivity.
Qed.

Theorem par_client_conforms : H3Budgeted AtClient par_t 128 1 128 1.
Proof.
  split; [destruct par_writes_client as (o & O); exists unlimited, unlimited, o; exact O|].
  split; [destruct par_reads_client as (i & I); exists unlimited, unlimited, i; exact I|].
  split; [exact (par_final AtClient)|]. split; [exact par_one_control_client|].
  split; [exists 10; exact par_says_both_client|].
  split; [exists 11; exact par_takes_both_client|exact par_early_client].
Qed.

Theorem par_server_conforms : H3Budgeted AtServer par_t 128 1 128 1.
Proof.
  split; [destruct par_writes_server as (o & O); exists unlimited, unlimited, o; exact O|].
  split; [destruct par_reads_server as (i & I); exists unlimited, unlimited, i; exact I|].
  split; [exact (par_final AtServer)|]. split; [exact par_one_control_server|].
  split; [exists 11; exact par_says_both_server|].
  split; [exists 10; exact par_takes_both_server|exact par_early_server].
Qed.

(** So the staged execution is a compliant pair: the three stages are
    states of the protocol as the model defines it, not of a relaxation
    of it. *)
Theorem par_is_a_pair : exists s, H3Fit par_t s 128 1 128 1.
Proof.
  destruct par_is_a_run as (s & R). exists s. constructor.
  - constructor; [exact R|exact par_ids].
  - exact par_client_conforms.
  - exact par_server_conforms.
Qed.

(** ** The structure alone cannot tell B from C

    Under the repaired reading of F353 the three stages give the event
    lists below, each a prefix of the next, and never a pending position.
    A and B have the *same* structure: what separates them is the FIN,
    and what separates B from C is the reader's own progress - neither is
    visible in the message's structure. *)
Theorem par_upto_stages :
  reads_upto AtClient 0 par_a = ([Headers answer; Data (B "a")], None)
  /\ reads_upto AtClient 0 par_b = ([Headers answer; Data (B "a")], None)
  /\ reads_upto AtClient 0 par_c = ([Headers answer; Data (B "a"); Data (B "b")], None).
Proof. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.
