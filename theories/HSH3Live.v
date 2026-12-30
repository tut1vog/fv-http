(** * HS669-C-1 (file HSH3Live): the reader's lifecycle, with the three
      things kept apart (F351, F352, F353)

    HS669-A read the reader's instance off the positions it read at, and
    called a lane whole when its writer had ended it.  The review found
    three faults, and this file is the repair.

    - **F351**: the writer's [HFXH3Free.XFin] asks nothing of the reader -
      [fin_not_read] is a run where the writer ended a lane that the
      reader has not read a byte of.  So "the writer ended it", "the
      reader read all of it" and "the reader's message is complete" are
      three facts, not one: [WriterEnded], [ReadComplete] (the
      [HFXH3End.Drained] of that lane, which is a fact of the state) and
      [ReaderMessage] (a fact of the reads).
    - **F352**: [HSH3Read.ReaderNone] ruled out only [HFH3Frames.Content],
      while [HSH3Hold.ReaderMessageExists] accepts a trailer too, so a
      message that ends with a trailer satisfied both - [ended_breaks_old]
      states that inconsistency.  Here one predicate decides it,
      [ReaderMessage], with [has_message] computing it, and the three
      lifecycle states [LifeNone], [LifePart], [LifeWhole] are exactly one
      of three ([life_cases], [life_apart]), each covering a message that
      ends with a trailer as well as one still carrying its body.
    - **F353** is in [HSH3Live]'s second half: a field section that has
      not been delivered yet must not erase the instance that is already
      there.

    Nothing here says a lane is consumed: that an end took the whole
    message is [ReadComplete] **and** [ReaderMessage], and which of them
    SD 2.0 needs of a unit is the next question (HS669-C-2). *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXH3End HFXConform HFXBudget HFXH3JointEx HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit HSH3Once
  HSH3Mix HSH3Cut HSH3Fin HSH3Blk HSH3Msg HSH3Read HSH3Hold.
From FvHttp Require XH3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** Three facts, not one (F351) *)

(** The writer ended the lane this reader reads. *)
Definition WriterEnded (w : side) (sid : nat) (t : list xev) : Prop :=
  In (XFin (opposite w) sid) t.

(** The reader took every octet of it, and it is ended: a fact of the
    state, not of any one event. *)
Definition ReadComplete (w : side) (sid : nat) (s : ist) : Prop :=
  Drained s (opposite w) sid.

Definition read_complete_b (w : side) (sid : nat) (s : ist) : bool :=
  x_fin s (opposite w) sid && (x_took s (opposite w) sid =? length (x_txt s (opposite w) sid)).

Lemma read_complete_is w sid s : read_complete_b w sid s = true <-> ReadComplete w sid s.
Proof.
  unfold read_complete_b, ReadComplete, Drained. rewrite andb_true_iff, Nat.eqb_eq.
  reflexivity.
Qed.

(** The writer's FIN asks nothing of the reader. *)
Definition fin_t : list xev :=
  [XSay AtServer 0 [x01] (UFrame (FData [x01])) None; XFin AtServer 0].

Theorem fin_not_read :
  exists s, XRun fin_t s /\ WriterEnded AtClient 0 fin_t /\ ~ ReadComplete AtClient 0 s.
Proof.
  destruct (xgo ist0 fin_t) as [s|] eqn:G; [|vm_compute in G; discriminate G].
  exists s. split; [exact (xgo_ok _ _ G)|].
  split.
  - unfold WriterEnded, fin_t. cbn [opposite]. right. now left.
  - vm_compute in G. injection G as <-. intros H. apply read_complete_is in H.
    vm_compute in H. discriminate H.
Qed.

(** ** One predicate for "the reader has a message" (F352) *)

Definition carries (ph : phase) : bool :=
  match ph with Await _ => false | _ => true end.

Definition ReaderMessage (d : direction) (w : side) (sid : nat) (t : list xev) : Prop :=
  exists evs ph, reads_as w sid t = Some evs /\ scan d evs = Some ph /\ carries ph = true.

Definition has_message (d : direction) (w : side) (sid : nat) (t : list xev) : bool :=
  match reads_as w sid t with
  | None => false
  | Some evs => match scan d evs with Some ph => carries ph | None => false end
  end.

Lemma has_message_is d w sid t : has_message d w sid t = true <-> ReaderMessage d w sid t.
Proof.
  unfold has_message, ReaderMessage. destruct (reads_as w sid t) as [evs|] eqn:E.
  - destruct (scan d evs) as [ph|] eqn:S.
    + split.
      * intros C. exists evs, ph. auto.
      * intros (evs2 & ph2 & E2 & S2 & C).
        assert (evs2 = evs) as -> by congruence.
        assert (ph2 = ph) as -> by congruence. exact C.
    + split; [discriminate|]. intros (evs2 & ph2 & E2 & S2 & _). congruence.
  - split; [discriminate|]. intros (evs2 & ph2 & E2 & _). congruence.
Qed.

(** The inconsistency the review found: a message that ends with a
    trailer satisfied HS669-A's "no instance" and HS669-B's "an instance
    exists" at once. *)
Theorem ended_breaks_old d w sid t evs is_ h bs tr :
  reads_as w sid t = Some evs -> scan d evs = Some (Ended is_ h bs tr) ->
  HSH3Read.ReaderNone d w sid t /\ HSH3Hold.ReaderMessageExists d w sid t.
Proof.
  intros E S. split.
  - intros evs2 is2 h2 bs2 E2 S2. rewrite E in E2. injection E2 as <-.
    rewrite S in S2. discriminate S2.
  - exists evs, is_, h, bs. split; [exact E|]. right. exists tr. exact S.
Qed.

(** And it is gone here: the trailer case carries a message. *)
Theorem ended_has_message d w sid t evs is_ h bs tr :
  reads_as w sid t = Some evs -> scan d evs = Some (Ended is_ h bs tr) ->
  ReaderMessage d w sid t.
Proof. intros E S. exists evs, (Ended is_ h bs tr). split; [exact E|]. split; [exact S|reflexivity]. Qed.

(** ** The three lifecycle states *)

Definition LifeNone (d : direction) (w : side) (sid : nat) (t : list xev) : Prop :=
  ~ ReaderMessage d w sid t.

Definition LifePart (d : direction) (w : side) (sid : nat) (t : list xev) (s : ist) : Prop :=
  ReaderMessage d w sid t /\ ~ ReadComplete w sid s.

Definition LifeWhole (d : direction) (w : side) (sid : nat) (t : list xev) (s : ist) : Prop :=
  ReaderMessage d w sid t /\ ReadComplete w sid s.

Theorem life_cases d w sid t s :
  LifeNone d w sid t \/ LifePart d w sid t s \/ LifeWhole d w sid t s.
Proof.
  destruct (has_message d w sid t) eqn:M.
  - apply has_message_is in M. destruct (read_complete_b w sid s) eqn:R.
    + right. right. split; [exact M|]. now apply read_complete_is.
    + right. left. split; [exact M|]. intros C. apply read_complete_is in C.
      rewrite R in C. discriminate C.
  - left. intros C. apply has_message_is in C. rewrite M in C. discriminate C.
Qed.

Theorem life_apart d w sid t s :
  ~ (LifeNone d w sid t /\ LifePart d w sid t s)
  /\ ~ (LifeNone d w sid t /\ LifeWhole d w sid t s)
  /\ ~ (LifePart d w sid t s /\ LifeWhole d w sid t s).
Proof.
  split; [intros (N & (M & _)); exact (N M)|].
  split; [intros (N & (M & _)); exact (N M)|].
  intros ((_ & N) & (_ & C)). exact (N C).
Qed.

(** "No instance" is now exactly the negation of "an instance exists". *)
Theorem life_none_iff d w sid t : LifeNone d w sid t <-> ~ ReaderMessage d w sid t.
Proof. reflexivity. Qed.

(** ** A section not yet delivered must not erase what is there (F353) *)

(** First, that it does: one undelivered field section anywhere on the
    lane and the whole event list is gone. *)
Lemma read_evs_pending dlv l1 : forall j txt blk l2,
  dlv (j + length l1) = None ->
  read_evs dlv j (l1 ++ (txt, UFrame (FHeaders blk)) :: l2) = None.
Proof.
  induction l1 as [|[tx u] l1 IH]; intros j txt blk l2 D.
  - cbn [app length read_evs] in *. rewrite Nat.add_0_r in D. now rewrite D.
  - cbn [app read_evs]. replace (j + length ((tx, u) :: l1)) with (S j + length l1) in D
      by (cbn [length]; lia).
    destruct u as [ty|[d|blk0|ci|ps|pid pb|gi|mi|pt|ut up]|c|f];
      try (now rewrite (IH _ _ _ _ D)).
    destruct (dlv j); [now rewrite (IH _ _ _ _ D)|reflexivity].
Qed.

Theorem pending_erases w sid t l1 txt blk l2 :
  heard w sid t = l1 ++ (txt, UFrame (FHeaders blk)) :: l2 ->
  dlv_of w sid t (length l1) = None ->
  reads_as w sid t = None.
Proof.
  intros E D. unfold reads_as. rewrite E. apply read_evs_pending. cbn. exact D.
Qed.

(** So the reader can hold a message and lose it on the next read: if a
    field section arrives that is not delivered, [HSH3Read.reads_as] -
    and with it [ReaderMessage] - is gone, however much was read before.
    That is the fault F353 names. *)
Theorem later_pending_erases d w sid t l txt blk :
  heard w sid t = l ++ [(txt, UFrame (FHeaders blk))] ->
  dlv_of w sid t (length l) = None ->
  reads_as w sid t = None /\ ~ ReaderMessage d w sid t.
Proof.
  intros E D. assert (N : reads_as w sid t = None) by exact (pending_erases _ _ _ _ _ _ _ E D).
  split; [exact N|]. intros (evs & ph & E2 & _). rewrite N in E2. discriminate E2.
Qed.

(** ** The repair: the instance so far, and the position still waiting *)

(** [read_upto] stops at the first field section that has not been
    delivered and says where it stopped.  What was already assembled
    stays assembled. *)
Fixpoint read_upto (dlv : nat -> option (list field)) (j : nat) (l : list (bytes * unit3))
  : list event * option nat :=
  match l with
  | [] => ([], None)
  | (_, u) :: r =>
      match u with
      | UFrame (FHeaders _) =>
          match dlv j with
          | Some fs => let '(evs, p) := read_upto dlv (S j) r in (Headers fs :: evs, p)
          | None => ([], Some j)
          end
      | UFrame (FData d) => let '(evs, p) := read_upto dlv (S j) r in (Data d :: evs, p)
      | _ => read_upto dlv (S j) r
      end
  end.

Definition reads_upto (w : side) (sid : nat) (t : list xev) : list event * option nat :=
  read_upto (dlv_of w sid t) 0 (heard w sid t).

(** With nothing waiting, it is HS669-A's event list. *)
Lemma read_upto_evs dlv l : forall j,
  match read_upto dlv j l with
  | (evs, None) => read_evs dlv j l = Some evs
  | (_, Some _) => read_evs dlv j l = None
  end.
Proof.
  induction l as [|[tx u] l IH]; intros j; [reflexivity|].
  destruct u as [ty|[d|blk|ci|ps|pid pb|gi|mi|pt|ut up]|c|f];
    cbn [read_upto read_evs]; try apply IH.
  - specialize (IH (S j)). destruct (read_upto dlv (S j) l) as (evs0 & [p|]);
      rewrite IH; reflexivity.
  - destruct (dlv j) as [fs|] eqn:D; [|reflexivity].
    specialize (IH (S j)). destruct (read_upto dlv (S j) l) as (evs0 & [p|]);
      rewrite IH; reflexivity.
Qed.

Lemma read_upto_none dlv l j evs :
  read_upto dlv j l = (evs, None) <-> read_evs dlv j l = Some evs.
Proof.
  pose proof (read_upto_evs dlv l j) as H.
  destruct (read_upto dlv j l) as (evs0 & [p|]) eqn:U.
  - rewrite H. split; [discriminate|discriminate].
  - split.
    + intros E. injection E as <-. exact H.
    + intros E. rewrite H in E. injection E as <-. reflexivity.
Qed.

Theorem upto_is_reads_as w sid t evs :
  reads_upto w sid t = (evs, None) <-> reads_as w sid t = Some evs.
Proof. apply read_upto_none. Qed.

(** ** What is assembled stays assembled *)

(** Deliveries only accumulate: a later event cannot unsay one. *)
Lemma dlv_mono w sid t u j fs :
  dlv_of w sid t j = Some fs -> dlv_of w sid (t ++ u) j = Some fs.
Proof.
  induction t as [|e t IH]; [discriminate|].
  destruct e as [| | |v [s0|cmd|sc fs0 f|id nt|n] k| | | | | ]; cbn [dlv_of app];
    try (exact IH).
  destruct (same_side v w && (stream sc =? sid) && (k =? j)); [exact (fun H => H)|exact IH].
Qed.

Lemma read_upto_grows dlv dlv' l :
  (forall k fs, dlv k = Some fs -> dlv' k = Some fs) ->
  forall m j, exists z, fst (read_upto dlv' j (l ++ m)) = fst (read_upto dlv j l) ++ z.
Proof.
  intros Mo. induction l as [|[tx u] l IH]; intros m j.
  - cbn [app read_upto]. exists (fst (read_upto dlv' j m)). reflexivity.
  - destruct u as [ty|[d|blk|ci|ps|pid pb|gi|mi|pt|ut up]|c|f];
      cbn [app read_upto]; try apply IH.
    + destruct (IH m (S j)) as (z & E).
      destruct (read_upto dlv' (S j) (l ++ m)) as (evs' & p') eqn:U'.
      destruct (read_upto dlv (S j) l) as (evs & p) eqn:U.
      cbn [fst] in E |- *. exists z. now rewrite E.
    + destruct (dlv j) as [fs|] eqn:D.
      * rewrite (Mo _ _ D). destruct (IH m (S j)) as (z & E).
        destruct (read_upto dlv' (S j) (l ++ m)) as (evs' & p') eqn:U'.
        destruct (read_upto dlv (S j) l) as (evs & p) eqn:U.
        cbn [fst] in E |- *. exists z. now rewrite E.
      * cbn [fst]. destruct (dlv' j) as [fs'|].
        { destruct (read_upto dlv' (S j) (l ++ m)) as (evs' & p') eqn:U'.
          exists (Headers fs' :: evs'). reflexivity. }
        { exists []. reflexivity. }
Qed.

(** The repair's point: however the execution goes on - more reads, a
    field section still waiting - the instance the reader had already
    assembled is still there, as a prefix of the one it has now. *)
Theorem instance_never_erased w sid t u :
  exists z, fst (reads_upto w sid (t ++ u)) = fst (reads_upto w sid t) ++ z.
Proof.
  unfold reads_upto. rewrite heard_app. apply read_upto_grows.
  intros k fs H. exact (dlv_mono _ _ _ _ _ _ H).
Qed.

(** And the two together answer F353: [HSH3Read.reads_as] is not monotone
    ([later_pending_erases]), [reads_upto] is ([instance_never_erased]),
    and where nothing waits the two agree ([upto_is_reads_as]). *)
