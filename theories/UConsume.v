(** * SD-II-VI, F304 to F306 (file UConsume): SD-TR-III's [Intact] on
      HCC-X's HTTP/1.1 observation

    SD-TR-III ([TRConsume.Intact], #895): every request a reader has begun
    to take starts where a request was written, and at no time does the
    reader take past that request's end.  SD-II adopts it; this file
    states the same condition on HCC-X's observation of one HTTP/1.1 hop
    ([XOneH1B.hobs]): the reader's taken requests are [br] (whole) and
    [bp] (the one in progress), the writer's are [bw], each with its
    octet span (start, end).

    - [HStarts o]: every taken or begun request starts where a written
      one starts;
    - [HWithin o]: none taken or begun goes past the end of the written
      request it starts in;
    - [HIntact o := HStarts o /\ HWithin o] ([TRConsume.intact_two]);
    - [HSealed s]: the termination evidence of F304
      ([TRConsume.rest_sealed]): the reader will take no more from the
      connection, a field of its own ([so_stop]), not [brc];
      [HRest o]: some written request is not taken whole; a rest without
      [HSealed] is a Gap, not a violation ([HRestGap]).

    [hintactb], [hintactb_ok]: decided on a finite observation.
    Regressions: [r_unread] (the request written, none taken: intact;
    a Gap without the seal, not with it), [r_overrun] (SD-TR's [overrun] shape: a request taken past
    its end: not intact), [r_midstart] (a read that starts inside a
    written request: not intact).  That [HIntact] agrees with [Intact] on
    the executions SD-TR observes is SD-TR's to prove. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import XOne XOneH1B.
From FvHttp Require UClose XOneH1Ex.
Import ListNotations.

Set Default Goal Selector "!".
Local Notation span := (nat * nat)%type.

Definition taken (d : bdir) : list (span * option nat * hv) := br d ++ match bp d with Some x => [x] | None => [] end.

Definition HStarts (o : hobs) : Prop :=
  forall x, In x (taken (hq o)) -> exists y, In y (bw (hq o)) /\ fst (bsp y) = fst (bsp x).
Definition HWithin (o : hobs) : Prop :=
  forall x y, In x (taken (hq o)) -> In y (bw (hq o)) -> fst (bsp y) <= fst (bsp x) < snd (bsp y) -> snd (bsp x) <= snd (bsp y).
Definition HIntact (o : hobs) : Prop := HStarts o /\ HWithin o.

Definition HRest (o : hobs) : Prop := exists y, In y (bw (hq o)) /\ ~ exists x, In x (br (hq o)) /\ bsp x = bsp y.
(** The termination evidence is not [brc]: in RT's observation [brc] says
    that the reads so far are all recorded, not that there will be none
    (SD-TR: [brc_always], [brc_no_seal]).  It is a field of its own,
    given by the reader's execution semantics: the reader's connection is
    over and it takes nothing more from it.  That a given system's
    extraction sets it only then is that system's obligation (for RT,
    SD-TR's). *)
Record sealed_obs := Sealed { so_obs : hobs; so_stop : bool }.
Definition HSealed (s : sealed_obs) : Prop := so_stop s = true.
Definition HRestGap (s : sealed_obs) : Prop := HIntact (so_obs s) /\ HRest (so_obs s) /\ ~ HSealed s.

Definition hstartsb (o : hobs) : bool :=
  forallb (fun x => existsb (fun y => fst (bsp y) =? fst (bsp x)) (bw (hq o))) (taken (hq o)).
Definition hwithinb (o : hobs) : bool :=
  forallb (fun x => forallb (fun y => negb ((fst (bsp y) <=? fst (bsp x)) && (fst (bsp x) <? snd (bsp y))) || (snd (bsp x) <=? snd (bsp y))) (bw (hq o))) (taken (hq o)).
Definition hintactb (o : hobs) : bool := hstartsb o && hwithinb o.

Theorem hintactb_ok o : hintactb o = true <-> HIntact o.
Proof.
  unfold hintactb, hstartsb, hwithinb, HIntact, HStarts, HWithin. rewrite andb_true_iff, !forallb_forall. split.
  - intros [S W]. split.
    + intros x X. pose proof (S x X) as Sx. apply existsb_exists in Sx as (y & Y & E). apply Nat.eqb_eq in E. eauto.
    + intros x y X Y B. specialize (W x X). rewrite forallb_forall in W. specialize (W y Y). apply orb_true_iff in W as [N|L].
      * apply negb_true_iff, andb_false_iff in N as [N|N]; [apply Nat.leb_gt in N|apply Nat.ltb_ge in N]; lia.
      * apply Nat.leb_le in L. exact L.
  - intros [S W]. split.
    + intros x X. destruct (S x X) as (y & Y & E). apply existsb_exists. exists y. split; [exact Y|]. apply Nat.eqb_eq. exact E.
    + intros x X. apply forallb_forall. intros y Y. destruct ((fst (bsp y) <=? fst (bsp x)) && (fst (bsp x) <? snd (bsp y))) eqn:B; [|reflexivity].
      apply andb_true_iff in B as [B1 B2]. apply Nat.leb_le in B1. apply Nat.ltb_lt in B2. cbn. apply Nat.leb_le. exact (W x y X Y (conj B1 B2)).
Qed.

(** ** Regressions *)
Theorem r_unread : HIntact UClose.sent_unread /\ HRest UClose.sent_unread /\
  HRestGap (Sealed UClose.sent_unread false) /\ ~ HRestGap (Sealed UClose.sent_unread true).
Proof.
  assert (I : HIntact UClose.sent_unread) by (apply hintactb_ok; vm_compute; reflexivity).
  assert (R : HRest UClose.sent_unread).
  { exists ((0, 10), Some 0, XOneH1Ex.qa). split; [left; reflexivity|]. intros (x & [] & _). }
  split; [exact I|split; [exact R|split; [split; [exact I|split; [exact R|discriminate]]|intros (_ & _ & N); exact (N eq_refl)]]].
Qed.

(** Two requests written, [0, 10) and [10, 20); the reader takes
    [0, 15) as one: past the first one's end (SD-TR's [overrun]). *)
Definition overrun_o : hobs :=
  HObs (BDir [((0, 10), Some 0, XOneH1Ex.qa); ((10, 20), Some 1, XOneH1Ex.qa)] [((0, 15), Some 0, XOneH1Ex.qa)] None true false) (BDir [] [] None false false)
       [] [] [] [] [] External External false.
Theorem r_overrun : ~ HIntact overrun_o /\ HStarts overrun_o /\ ~ HWithin overrun_o.
Proof.
  assert (S : HStarts overrun_o) by (intros x [<-|[]]; exists ((0, 10), Some 0, XOneH1Ex.qa); split; [left; reflexivity|reflexivity]).
  assert (N : ~ HWithin overrun_o).
  { intros W. specialize (W ((0, 15), Some 0, XOneH1Ex.qa) ((0, 10), Some 0, XOneH1Ex.qa) (or_introl eq_refl) (or_introl eq_refl)). cbn in W. lia. }
  split; [intros [_ W]; exact (N W)|split; [exact S|exact N]].
Qed.

(** One request written, [0, 10); the reader begins one at 5. *)
Definition midstart_o : hobs :=
  HObs (BDir [((0, 10), Some 0, XOneH1Ex.qa)] [] (Some ((5, 10), None, XOneH1Ex.qa)) true false) (BDir [] [] None false false)
       [] [] [] [] [] External External false.
Theorem r_midstart : ~ HIntact midstart_o /\ ~ HStarts midstart_o /\ HWithin midstart_o.
Proof.
  assert (N : ~ HStarts midstart_o).
  { intros S. destruct (S ((5, 10), None, XOneH1Ex.qa) (or_introl eq_refl)) as (y & [<-|[]] & E). discriminate E. }
  assert (W : HWithin midstart_o) by (intros x y [<-|[]] [<-|[]] _; cbn; lia).
  split; [intros [S _]; exact (N S)|split; [exact N|exact W]].
Qed.
