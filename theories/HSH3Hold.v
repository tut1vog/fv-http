(** * HS669-B (file HSH3Hold): the message's end, and what it means for
      the reader to have an instance at all (F349, F350)

    Two gaps were left open by HS668 and HS669-A.

    [HFH3Frames.accepted] allows a direction to end either carrying its
    message ([Content]) or with a trailer ([Ended]), and only the first
    was split.  Here is the second:

    - [ended_pieces]: after the trailer nothing of the message follows -
      no field section, no DATA;
    - [content_to_ended], [await_ended]: a direction that ends with a
      trailer splits as interim sections, the initial section, its DATA,
      the trailer, and then nothing of the message.

    And an instance was only ever said to be absent by one of its parts
    being empty.  Here it is a predicate:

    - [read_heads], [head_positions_rise], [read_heads_are_heads]: the
      field sections the reader delivered, each with the **position it
      was read at** - so two sections with the same fields are still two
      instances, and an interim response keeps an identity of its own;
    - [ReaderMessageExists]: the reader has an instance of a lane when its
      reads, in read order, assemble to a message - whether that message
      ends carrying its body or with a trailer;
    - [cut_zero_writer_whole_reader_none]: on HS666's cancelled stream the
      writer assembled a whole request and ended the lane, the reader read
      the field section and held it pending, and there is no reader
      instance.  That is the constraint for SD 2.0's fact extraction:
      a writer being complete does not make the reader's message exist.
      Whether the cancellation is itself a desync is for SD 2.0 to judge;
      nothing here says it is. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXConform HFXBudget HFXH3JointEx HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit HSH3Once
  HSH3Mix HSH3Cut HSH3Fin HSH3Blk HSH3Msg HSH3Read.
From FvHttp Require XH3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** After the trailer, nothing of the message *)

Lemma ended_quiet d is_ h bs tr evs ph :
  consume d (Ended is_ h bs tr) evs = Some ph -> heads evs = [] /\ datas evs = [].
Proof.
  revert is_ h bs tr ph.
  induction evs as [|e evs IH]; intros is_ h bs tr ph H; [split; reflexivity|].
  destruct e as [h0|b0| | |http tunnel|]; cbn [consume step HFH3Frames.switched] in H.
  - discriminate H.
  - discriminate H.
  - destruct d as [|me|me]; cbn [consume step HFH3Frames.switched] in H;
      [discriminate H| |discriminate H].
    cbn [heads datas]. exact (IH _ _ _ _ _ H).
  - cbn [heads datas]. exact (IH _ _ _ _ _ H).
  - destruct http; [|discriminate H]. cbn [heads datas]. exact (IH _ _ _ _ _ H).
  - discriminate H.
Qed.

Theorem ended_pieces d is_ h bs tr evs is2 h2 bs2 tr2 :
  consume d (Ended is_ h bs tr) evs = Some (Ended is2 h2 bs2 tr2) ->
  is2 = is_ /\ h2 = h /\ bs2 = bs /\ tr2 = tr /\ heads evs = [] /\ datas evs = [].
Proof.
  intros H. destruct (ended_quiet _ _ _ _ _ _ _ H) as (Hh & Hd).
  pose proof (ended_stays _ _ _ _ _ _ _ H) as E. injection E as <- <- <- <-.
  repeat split; assumption.
Qed.

(** ** A direction that ends with a trailer *)

Theorem content_to_ended d is_ h bs evs is2 h2 bs2 tr :
  consume d (Content is_ h bs) evs = Some (Ended is2 h2 bs2 tr) ->
  exists c e, evs = c ++ Headers tr :: e
    /\ is2 = is_ /\ h2 = h /\ bs2 = bs ++ datas c
    /\ heads c = [] /\ heads e = [] /\ datas e = [].
Proof.
  revert is_ h bs. induction evs as [|ev evs IH]; intros is_ h bs H.
  - cbn [consume] in H. discriminate H.
  - destruct ev as [h0|b0| | |http tunnel|]; cbn [consume step HFH3Frames.switched] in H.
    + destruct (HFH3Frames.switches d h); [discriminate H|].
      destruct (ended_pieces _ _ _ _ _ _ _ _ _ _ H) as (<- & <- & <- & <- & Hh & Hd).
      exists [], evs. cbn [heads datas app]. rewrite app_nil_r. repeat split; assumption.
    + destruct (IH _ _ _ H) as (c & e & -> & <- & <- & -> & Hc & He & De).
      exists (Data b0 :: c), e. cbn [heads datas app]. rewrite <- app_assoc. cbn [app].
      repeat split; assumption.
    + destruct d as [|me|me]; cbn [consume step HFH3Frames.switched] in H;
        [discriminate H| |discriminate H].
      destruct (HFH3Frames.switches (Reply me) h); [discriminate H|].
      destruct (IH _ _ _ H) as (c & e & -> & <- & <- & -> & Hc & He & De).
      exists (Promise :: c), e. cbn [heads datas app]. repeat split; assumption.
    + destruct (IH _ _ _ H) as (c & e & -> & <- & <- & -> & Hc & He & De).
      exists (Unknown :: c), e. cbn [heads datas app]. repeat split; assumption.
    + destruct (if HFH3Frames.switches d h then tunnel else http); [|discriminate H].
      destruct (IH _ _ _ H) as (c & e & -> & <- & <- & -> & Hc & He & De).
      exists (Extension http tunnel :: c), e. cbn [heads datas app]. repeat split; assumption.
    + discriminate H.
Qed.

Theorem await_ended d is_ evs is2 h bs tr :
  consume d (Await is_) evs = Some (Ended is2 h bs tr) ->
  exists a c e, evs = a ++ Headers h :: c ++ Headers tr :: e
    /\ is2 = is_ ++ heads a /\ Forall (fun x => next_is_interim d x = true) (heads a)
    /\ datas c = bs /\ heads c = [] /\ heads e = [] /\ datas e = [].
Proof.
  revert is_. induction evs as [|ev evs IH]; intros is_ H;
    [cbn [consume] in H; discriminate H|].
  destruct ev as [h0|b0| | |http tunnel|]; cbn [consume step HFH3Frames.switched] in H.
  - destruct (next_is_interim d h0) eqn:Ni.
    + destruct (IH _ H) as (a & c & e & -> & -> & F & Dc & Hc & He & De).
      exists (Headers h0 :: a), c, e. cbn [heads datas app].
      split; [reflexivity|]. split; [rewrite <- app_assoc; reflexivity|].
      split; [constructor; [exact Ni|exact F]|]. repeat split; assumption.
    + destruct (content_to_ended _ _ _ _ _ _ _ _ _ H) as (c & e & -> & <- & <- & -> & Hc & He & De).
      exists [], c, e. cbn [heads datas app]. rewrite app_nil_r.
      split; [reflexivity|]. split; [reflexivity|]. split; [constructor|].
      repeat split; assumption.
  - discriminate H.
  - destruct d as [|me|me]; cbn [consume step HFH3Frames.switched] in H;
      [discriminate H| |discriminate H].
    destruct (IH _ H) as (a & c & e & -> & -> & F & Dc & Hc & He & De).
    exists (Promise :: a), c, e. cbn [heads datas app]. repeat split; assumption.
  - destruct (IH _ H) as (a & c & e & -> & -> & F & Dc & Hc & He & De).
    exists (Unknown :: a), c, e. cbn [heads datas app]. repeat split; assumption.
  - destruct http; [|discriminate H].
    destruct (IH _ H) as (a & c & e & -> & -> & F & Dc & Hc & He & De).
    exists (Extension true tunnel :: a), c, e. cbn [heads datas app]. repeat split; assumption.
  - discriminate H.
Qed.

(** ** The field sections the reader delivered, each at its own position *)

Fixpoint read_heads (dlv : nat -> option (list field)) (j : nat) (l : list (bytes * unit3))
  : list (nat * list field) :=
  match l with
  | [] => []
  | (_, u) :: r =>
      match u with
      | UFrame (FHeaders _) =>
          match dlv j with
          | Some fs => (j, fs) :: read_heads dlv (S j) r
          | None => read_heads dlv (S j) r
          end
      | _ => read_heads dlv (S j) r
      end
  end.

Definition heads_read (w : side) (sid : nat) (t : list xev) : list (nat * list field) :=
  read_heads (dlv_of w sid t) 0 (heard w sid t).

Lemma read_heads_ge dlv l : forall j p fs, In (p, fs) (read_heads dlv j l) -> j <= p.
Proof.
  induction l as [|[txt u] l IH]; intros j p fs I; [contradiction|].
  destruct u as [ty|[d|blk|ci|ps|pid pb|gi|mi|pt|ut up]|c|f]; cbn [read_heads] in I;
    try (exact (Nat.le_trans _ _ _ (Nat.le_succ_diag_r j) (IH _ _ _ I))).
  destruct (dlv j) as [fs0|] eqn:D;
    [|exact (Nat.le_trans _ _ _ (Nat.le_succ_diag_r j) (IH _ _ _ I))].
  destruct I as [E|I]; [injection E as <- _; apply Nat.le_refl|].
  exact (Nat.le_trans _ _ _ (Nat.le_succ_diag_r j) (IH _ _ _ I)).
Qed.

(** Two sections with the same fields are still two instances: the
    positions they were read at are different. *)
Theorem head_positions_rise dlv l : forall j, NoDup (map fst (read_heads dlv j l)).
Proof.
  induction l as [|[txt u] l IH]; intros j; [constructor|].
  destruct u as [ty|[d|blk|ci|ps|pid pb|gi|mi|pt|ut up]|c|f]; cbn [read_heads]; try apply IH.
  destruct (dlv j) as [fs|] eqn:D; [|apply IH].
  cbn [map]. constructor; [|apply IH].
  intros I. apply in_map_iff in I as ((p & fs2) & E & I2). cbn in E. subst p.
  pose proof (read_heads_ge _ _ _ _ _ I2) as L. lia.
Qed.

Lemma read_evs_heads dlv l : forall j evs,
  read_evs dlv j l = Some evs -> heads evs = map snd (read_heads dlv j l).
Proof.
  induction l as [|[txt u] l IH]; intros j evs H.
  - cbn [read_evs] in H. injection H as <-. reflexivity.
  - destruct u as [ty|[d|blk|ci|ps|pid pb|gi|mi|pt|ut up]|c|f]; cbn [read_evs read_heads] in H |- *;
      try exact (IH _ _ H).
    + destruct (read_evs dlv (S j) l) as [evs0|] eqn:E; cbn in H; [|discriminate H].
      injection H as <-. cbn [heads]. exact (IH _ _ E).
    + destruct (dlv j) as [fs|] eqn:D; [|discriminate H].
      destruct (read_evs dlv (S j) l) as [evs0|] eqn:E; [|discriminate H].
      injection H as <-. cbn [heads map snd]. f_equal. exact (IH _ _ E).
Qed.

(** The instance's field sections are exactly those, in read order. *)
Theorem read_heads_are_heads w sid t evs :
  reads_as w sid t = Some evs -> heads evs = map snd (heads_read w sid t).
Proof. apply read_evs_heads. Qed.

(** ** When the reader has a message at all (F350) *)

Definition ReaderMessageExists (d : direction) (w : side) (sid : nat) (t : list xev) : Prop :=
  exists evs is_ h bs, reads_as w sid t = Some evs
    /\ (scan d evs = Some (Content is_ h bs)
        \/ exists tr, scan d evs = Some (Ended is_ h bs tr)).

Theorem fit_reader_message :
  ReaderMessageExists HFH3Frames.Request AtServer 0 fit_t
  /\ ReaderMessageExists (HFH3Frames.Reply get) AtClient 0 fit_t
  /\ heads_read AtServer 0 fit_t = [(0, query)]
  /\ heads_read AtClient 0 fit_t = [(0, answer)].
Proof.
  split.
  - exists qstream, [], query, []. split; [vm_compute; reflexivity|].
    left. vm_compute. reflexivity.
  - split.
    + exists XH3.rs0, [], answer, [B "a"; B "b"]. split; [vm_compute; reflexivity|].
      left. vm_compute. reflexivity.
    + split; vm_compute; reflexivity.
Qed.

(** HS666's cancelled stream, as the constraint on fact extraction: the
    writer assembled a whole request and ended the lane, the reader read
    the field section - and the reader has no message.  Whether the
    cancellation is itself a desync is not said here. *)
Theorem cut_zero_writer_whole_reader_none :
  scan HFH3Frames.Request (said_events AtClient 0 cut_t) = Some (Content [] query [])
  /\ In (XFin AtClient 0) cut_t
  /\ In (XRead AtServer 0 qhead (UFrame (FHeaders qblk))) cut_t
  /\ heads_read AtServer 0 cut_t = []
  /\ ~ ReaderMessageExists HFH3Frames.Request AtServer 0 cut_t.
Proof.
  split; [vm_compute; reflexivity|].
  split; [vm_compute; repeat (try (now left); right)|].
  split; [vm_compute; repeat (try (now left); right)|].
  split; [vm_compute; reflexivity|].
  intros (evs & is_ & h & bs & E & _).
  assert (N : reads_as AtServer 0 cut_t = None) by (vm_compute; reflexivity).
  rewrite N in E. discriminate E.
Qed.
