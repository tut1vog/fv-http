(** * HS669-C-3 (file HSH3Keep): what is kept and what may still fail
      (F354, F355, F356)

    HS669-C-1 kept the assembled events and the pending position apart,
    and showed the event list only grows.  The review asked for three
    more things, and this file gives them on concrete executions.

    - F354: the old reading really does lose an instance.  [pend_t] is
      the staged execution with one more field section written and read
      and never delivered: [pend_before] has the instance,
      [pend_loses] has none, and [pend_is_a_run] makes it a run of the
      transport;
    - F355: the lifecycle on the new reading.  [ReaderMessageUpto] reads
      the instance off [HSH3Live.reads_upto], and [pend_keeps] shows it
      survives the very extension that kills the old one.  Monotone it is
      not: a DATA frame read after a trailer makes [HFH3Frames.scan]
      fail ([pend2_breaks]).  So what was formed once ([MessageFormed],
      monotone by [formed_mono]) is kept apart from what the current
      event list still is ([ReaderMessageUpto], which may fail later);
    - F356: message structure is not message legality.  [upto_is_shape]
      says [ReaderMessageUpto] is exactly [HFH3Frames.complete_shape] of
      the read list, and [accepted_is_more] that [HFH3Frames.accepted]
      asks for [HFH3Frames.whole] on top of it - the gap the model itself
      calls [HFH3Frames.malformed].  Legality is **not** a premise of any
      instance here. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXH3End HFXConform HFXBudget HFXH3JointEx HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit HSH3Once
  HSH3Mix HSH3Cut HSH3Fin HSH3Blk HSH3Msg HSH3Read HSH3Hold HSH3Live HSH3Part.
From FvHttp Require XH3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** F354: the old reading loses an instance

    [HSH3Part.par_a] is stage A: the response fields are delivered and
    the first DATA frame is read.  Now the server writes one more field
    section - the same octets again, a trailer as far as the transport is
    concerned - the client reads the rest and that section too, and
    nothing delivers it. *)
Definition pend_extra : list xev :=
  [ XSay AtServer 0 rhead (UFrame (FHeaders rblk)) (Some answer)
  ; XArrive AtServer 0 (length rhead)
  ; XRead AtClient 0 db (UFrame (FData (B "b")))
  ; XRead AtClient 0 rhead (UFrame (FHeaders rblk)) ].

Definition pend_t : list xev := par_a ++ pend_extra.

Theorem pend_is_a_run : exists s, XRun pend_t s.
Proof. eexists. apply xgo_ok. vm_compute. reflexivity. Qed.

Theorem pend_before : ReaderMessage (HFH3Frames.Reply get) AtClient 0 par_a.
Proof. apply has_message_is. vm_compute. reflexivity. Qed.

Theorem pend_loses : ~ ReaderMessage (HFH3Frames.Reply get) AtClient 0 pend_t.
Proof.
  intros C. apply has_message_is in C. vm_compute in C. discriminate C.
Qed.

(** So the property the review asked about is false for the old reading,
    on a reachable execution and not only on an abstract event list. *)
Theorem old_reading_not_monotone :
  exists t u, ReaderMessage (HFH3Frames.Reply get) AtClient 0 t
    /\ ~ ReaderMessage (HFH3Frames.Reply get) AtClient 0 (t ++ u)
    /\ exists s, XRun (t ++ u) s.
Proof.
  exists par_a, pend_extra. split; [exact pend_before|].
  split; [exact pend_loses|exact pend_is_a_run].
Qed.

(** ** F355: the lifecycle on the new reading *)

(** The instance read off [HSH3Live.reads_upto]: whatever the reader has
    already assembled, with the pending position left aside. *)
Definition ReaderMessageUpto (d : direction) (w : side) (sid : nat) (t : list xev) : Prop :=
  exists ph, scan d (fst (reads_upto w sid t)) = Some ph /\ carries ph = true.

Definition has_message_upto (d : direction) (w : side) (sid : nat) (t : list xev) : bool :=
  match scan d (fst (reads_upto w sid t)) with Some ph => carries ph | None => false end.

Lemma has_message_upto_is d w sid t :
  has_message_upto d w sid t = true <-> ReaderMessageUpto d w sid t.
Proof.
  unfold has_message_upto, ReaderMessageUpto.
  destruct (scan d (fst (reads_upto w sid t))) as [ph|] eqn:S.
  - split; [intros C; exists ph; auto|].
    intros (ph2 & S2 & C). assert (ph2 = ph) as -> by congruence. exact C.
  - split; [discriminate|intros (ph2 & S2 & _); discriminate S2].
Qed.

Definition Life2None (d : direction) (w : side) (sid : nat) (t : list xev) : Prop :=
  ~ ReaderMessageUpto d w sid t.

Definition Life2Part (d : direction) (w : side) (sid : nat) (t : list xev) (s : ist) : Prop :=
  ReaderMessageUpto d w sid t /\ ~ ReadComplete w sid s.

Definition Life2Whole (d : direction) (w : side) (sid : nat) (t : list xev) (s : ist) : Prop :=
  ReaderMessageUpto d w sid t /\ ReadComplete w sid s.

Theorem life2_cases d w sid t s :
  Life2None d w sid t \/ Life2Part d w sid t s \/ Life2Whole d w sid t s.
Proof.
  destruct (has_message_upto d w sid t) eqn:M.
  - apply has_message_upto_is in M. destruct (read_complete_b w sid s) eqn:R.
    + right. right. split; [exact M|]. now apply read_complete_is.
    + right. left. split; [exact M|]. intros C. apply read_complete_is in C.
      rewrite R in C. discriminate C.
  - left. intros C. apply has_message_upto_is in C. rewrite M in C. discriminate C.
Qed.

Theorem life2_apart d w sid t s :
  ~ (Life2None d w sid t /\ Life2Part d w sid t s)
  /\ ~ (Life2None d w sid t /\ Life2Whole d w sid t s)
  /\ ~ (Life2Part d w sid t s /\ Life2Whole d w sid t s).
Proof.
  split; [intros (N & (M & _)); exact (N M)|].
  split; [intros (N & (M & _)); exact (N M)|].
  intros ((_ & N) & (_ & C)). exact (N C).
Qed.

(** Where nothing waits, the two readings agree, so this is the old
    judgement wherever the old one said anything at all. *)
Theorem upto_agrees d w sid t evs :
  reads_as w sid t = Some evs ->
  (ReaderMessageUpto d w sid t <-> ReaderMessage d w sid t).
Proof.
  intros E. assert (U : reads_upto w sid t = (evs, None)) by now apply upto_is_reads_as.
  unfold ReaderMessageUpto, ReaderMessage. rewrite U. cbn [fst].
  split.
  - intros (ph & S & C). exists evs, ph. auto.
  - intros (evs2 & ph & E2 & S & C). assert (evs2 = evs) as -> by congruence.
    exists ph. auto.
Qed.

(** On the very execution that kills the old instance, the new reading
    keeps it. *)
Theorem pend_keeps : ReaderMessageUpto (HFH3Frames.Reply get) AtClient 0 pend_t.
Proof. apply has_message_upto_is. vm_compute. reflexivity. Qed.

(** What the reader has there, and where it waits. *)
Theorem pend_upto :
  reads_upto AtClient 0 pend_t = ([Headers answer; Data (B "a"); Data (B "b")], Some 3).
Proof. vm_compute. reflexivity. Qed.

(** *** Formed once, and still legal: two different things

    [MessageFormed] says the reader assembled an instance at some point
    of this execution.  That is monotone by construction. *)
Definition MessageFormed (d : direction) (w : side) (sid : nat) (t : list xev) : Prop :=
  exists t1 u, t = t1 ++ u /\ ReaderMessageUpto d w sid t1.

Theorem upto_formed d w sid t : ReaderMessageUpto d w sid t -> MessageFormed d w sid t.
Proof. intros M. exists t, []. split; [now rewrite app_nil_r|exact M]. Qed.

Theorem formed_mono d w sid t u :
  MessageFormed d w sid t -> MessageFormed d w sid (t ++ u).
Proof.
  intros (t1 & v & -> & M). exists t1, (v ++ u). split; [now rewrite app_assoc|exact M].
Qed.

(** The current list, on the other hand, may stop being a message: a
    trailer ends the message, and [HFH3Frames.step] turns a DATA or a
    HEADERS frame after [HFH3Frames.Ended] into [None] (an [Unknown]
    frame it would let pass).  So let the client deliver that pending section -
    it is a trailer - and then read one DATA frame more. *)
Definition pend2_extra : list xev :=
  [ XDec AtClient (Deliver rsec answer (Some (Ack 0))) 3
  ; XSay AtServer 0 db (UFrame (FData (B "b"))) None
  ; XArrive AtServer 0 (length db)
  ; XRead AtClient 0 db (UFrame (FData (B "b"))) ].

Definition pend2_t : list xev := pend_t ++ pend2_extra.

Theorem pend2_is_a_run : exists s, XRun pend2_t s.
Proof. eexists. apply xgo_ok. vm_compute. reflexivity. Qed.

(** The reader's list is now a whole message followed by a DATA frame,
    and [HFH3Frames.scan] fails on it. *)
Theorem pend2_breaks :
  reads_upto AtClient 0 pend2_t
    = ([Headers answer; Data (B "a"); Data (B "b"); Headers answer; Data (B "b")], None)
  /\ scan (HFH3Frames.Reply get) (fst (reads_upto AtClient 0 pend2_t)) = None
  /\ ~ ReaderMessageUpto (HFH3Frames.Reply get) AtClient 0 pend2_t.
Proof.
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  intros C. apply has_message_upto_is in C. vm_compute in C. discriminate C.
Qed.

(** And yet the instance formed earlier is still a fact of this
    execution.  This is the review's own advice, proved: what was formed
    once is monotone, what the list currently is may still turn out
    wrong. *)
Theorem pend2_formed : MessageFormed (HFH3Frames.Reply get) AtClient 0 pend2_t.
Proof. apply formed_mono. apply upto_formed. exact pend_keeps. Qed.

Theorem formed_without_current :
  exists t, MessageFormed (HFH3Frames.Reply get) AtClient 0 t
    /\ Life2None (HFH3Frames.Reply get) AtClient 0 t
    /\ exists s, XRun t s.
Proof.
  exists pend2_t. split; [exact pend2_formed|].
  split; [exact (proj2 (proj2 pend2_breaks))|exact pend2_is_a_run].
Qed.

(** So, on the new reading: an instance already assembled is never lost
    as a fact of the execution ([formed_mono]), the events of the current
    list only grow ([HSH3Live.instance_never_erased]), and a pending
    field section alone never takes the judgement back to [Life2None]
    ([pend_keeps] against [pend_loses]) - but a frame read after the end
    of a message still makes the current list no message at all. *)

(** ** F356: structure formed is not legality

    [ReaderMessageUpto] is exactly [HFH3Frames.complete_shape] of what the
    reader assembled: a shape, not a judgement about the message. *)
Theorem upto_is_shape d w sid t :
  ReaderMessageUpto d w sid t <-> complete_shape d (fst (reads_upto w sid t)).
Proof.
  unfold ReaderMessageUpto, complete_shape. split.
  - intros (ph & S & C). exists ph. split; [exact S|]. destruct ph; [discriminate C|exact I|exact I].
  - intros (ph & S & N). exists ph. split; [exact S|]. destruct ph; [contradiction|reflexivity|reflexivity].
Qed.

(** [HFH3Frames.accepted] asks for the shape **and** [HFH3Frames.whole];
    the shape alone does not give it. *)
Theorem accepted_is_more ext hop other d evs :
  accepted ext hop other d evs -> complete_shape d evs.
Proof.
  intros (is_ & h & bs & [(S & _)|(tr & S & _)]); [exists (Content is_ h bs)|exists (Ended is_ h bs tr)];
    split; [exact S|exact I|exact S|exact I].
Qed.

(** And the gap is inhabited on a read list of a reachable execution.
    Deliver the pending section of [pend_t]: it is a trailer, the shape
    is complete - the reader does have an instance - and yet the message
    is [HFH3Frames.malformed], because that trailer carries [:status]. *)
Definition pend3_t : list xev :=
  pend_t ++ [XDec AtClient (Deliver rsec answer (Some (Ack 0))) 3].

Theorem pend3_is_a_run : exists s, XRun pend3_t s.
Proof. eexists. apply xgo_ok. vm_compute. reflexivity. Qed.

Theorem pend3_upto :
  reads_upto AtClient 0 pend3_t
    = ([Headers answer; Data (B "a"); Data (B "b"); Headers answer], None).
Proof. vm_compute. reflexivity. Qed.

Theorem pend3_has_shape : ReaderMessageUpto (HFH3Frames.Reply get) AtClient 0 pend3_t.
Proof. apply has_message_upto_is. vm_compute. reflexivity. Qed.

Theorem pend3_malformed ext hop other :
  malformed ext hop other (HFH3Frames.Reply get) (fst (reads_upto AtClient 0 pend3_t)).
Proof.
  rewrite pend3_upto. cbn [fst].
  replace [Headers answer; Data (B "a"); Data (B "b"); Headers answer]
    with (Headers answer :: map Data [B "a"; B "b"] ++ [Headers answer]) by reflexivity.
  apply second_response with (code := B "200"); [vm_compute; reflexivity|vm_compute; reflexivity|now left].
Qed.


(** ** What follows from what (F360)

    The four facts are four things to record, not four independent ones.
    Two implications hold already. *)

(** A flag is set only by the act that sets it. *)
Lemma fin_flag_event t s w i : XRun t s -> x_fin s w i = true -> In (XFin w i) t.
Proof.
  induction 1 as [|t s e s' R IH S]; [cbn; discriminate|].
  intros F. inversion S; subst; cbn [x_fin] in F;
    try (apply in_or_app; left; exact (IH F)).
  destruct (lane_cases who w sid i) as [[_ [-> ->]]|[_ N]].
  - apply in_or_app. right. now left.
  - rewrite at_lane_there in F by exact N. apply in_or_app. left. exact (IH F).
Qed.

(** So the reader's consumption already carries the writer's FIN. *)
Theorem read_complete_gives_ended t s w sid :
  XRun t s -> ReadComplete w sid s -> WriterEnded w sid t.
Proof. intros R (F & _). exact (fin_flag_event t s (opposite w) sid R F). Qed.

(** And legality already carries the structure. *)
Theorem legality_gives_shape d w sid t ext hop other :
  accepted ext hop other d (fst (reads_upto w sid t)) -> ReaderMessageUpto d w sid t.
Proof. intros A. apply upto_is_shape. exact (accepted_is_more _ _ _ _ _ A). Qed.

(** What [pend3_t] shows is therefore the one direction that does **not**
    hold: the structure is a message and the message is not legal. *)
Theorem shape_without_legality :
  ReaderMessageUpto (HFH3Frames.Reply get) AtClient 0 pend3_t
  /\ (forall ext hop other,
        ~ accepted ext hop other (HFH3Frames.Reply get) (fst (reads_upto AtClient 0 pend3_t))).
Proof.
  split; [exact pend3_has_shape|].
  intros ext hop other. exact (proj2 (pend3_malformed ext hop other)).
Qed.
