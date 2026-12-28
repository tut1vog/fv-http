(** * SD-II-VI (file UBoundOK): SD-TR-IV's [BoundaryOK] on HCC-X's
      HTTP/1.1 observation (candidate)

    SD-TR-IV ([TRBound.BoundaryOK], #896, not yet reviewed):
    [Starts /\ Within /\ EndCorrect]; [TRBound.bound_exactly]: it holds
    exactly when no request is misread.  [UConsume.HIntact] is the first
    two on the observation.  [HEndOK]: a request the reader has taken
    whole ([br]) ends where the written request it starts in ends: an
    announced end is right ([TRBound.EndCorrect]).

    [HBoundOK := HIntact /\ HEndOK]; [hboundb_ok]; regressions
    [r_short_end] (a written [0, 10) taken whole as [0, 5): intact, end
    wrong) and [r_unread_ok] (nothing taken: all three hold).

    Reading of [br]: the end of a request taken whole is its announced
    end, including content the server discarded up to that end after
    answering; it is not the point counted so far.  SD-TR
    ([TRBoundHcc], awaiting #896): on the record [Ended] (announced end
    for [br], counted point for [bp], only unended requests registered)
    [HEndOK] is equivalent to [EndCorrect] ([ends_seen]); [HBoundOK] is
    equivalent to [BoundaryOK] per connection under [Tidy], no content
    counted for a request after its end is announced ([bound_seen]); RT
    satisfies [HBoundOK] on every reachable execution ([rt_bound]).

    Limit: [HBoundOK] does not see a further read after the announced
    end; the interval is fixed by then.  [TRBoundHcc.two_seen] shows a
    misread execution ([late_more]) whose observation passes [hboundb];
    it does not show two executions with the same observation and
    opposite [BoundaryOK] (its two span lists differ): that is TR38.
    That read is outside this condition. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import XOne XOneH1B UConsume.
From FvHttp Require UClose XOneH1Ex.
Import ListNotations.

Set Default Goal Selector "!".

Definition HEndOK (o : hobs) : Prop :=
  forall x y, In x (br (hq o)) -> In y (bw (hq o)) -> fst (bsp y) <= fst (bsp x) < snd (bsp y) -> snd (bsp x) = snd (bsp y).
Definition HBoundOK (o : hobs) : Prop := HIntact o /\ HEndOK o.

Definition hendb (o : hobs) : bool :=
  forallb (fun x => forallb (fun y => negb ((fst (bsp y) <=? fst (bsp x)) && (fst (bsp x) <? snd (bsp y))) || (snd (bsp x) =? snd (bsp y))) (bw (hq o))) (br (hq o)).
Definition hboundb (o : hobs) : bool := hintactb o && hendb o.

Lemma hendb_ok o : hendb o = true <-> HEndOK o.
Proof.
  unfold hendb, HEndOK. rewrite forallb_forall. split.
  - intros W x y X Y B. specialize (W x X). rewrite forallb_forall in W. specialize (W y Y). apply orb_true_iff in W as [N|L].
    + apply negb_true_iff, andb_false_iff in N as [N|N]; [apply Nat.leb_gt in N|apply Nat.ltb_ge in N]; lia.
    + apply Nat.eqb_eq in L. exact L.
  - intros W x X. apply forallb_forall. intros y Y. destruct ((fst (bsp y) <=? fst (bsp x)) && (fst (bsp x) <? snd (bsp y))) eqn:B; [|reflexivity].
    apply andb_true_iff in B as [B1 B2]. apply Nat.leb_le in B1. apply Nat.ltb_lt in B2. cbn. apply Nat.eqb_eq. exact (W x y X Y (conj B1 B2)).
Qed.

Theorem hboundb_ok o : hboundb o = true <-> HBoundOK o.
Proof. unfold hboundb, HBoundOK. rewrite andb_true_iff, hintactb_ok, hendb_ok. reflexivity. Qed.

Definition short_end_o : hobs :=
  HObs (BDir [((0, 10), Some 0, XOneH1Ex.qa)] [((0, 5), Some 0, XOneH1Ex.qa)] None true false) (BDir [] [] None false false)
       [] [] [] [] [] External External false.
Theorem r_short_end : HIntact short_end_o /\ ~ HEndOK short_end_o /\ ~ HBoundOK short_end_o.
Proof.
  assert (I : HIntact short_end_o) by (apply hintactb_ok; vm_compute; reflexivity).
  assert (N : ~ HEndOK short_end_o).
  { intros E. specialize (E ((0, 5), Some 0, XOneH1Ex.qa) ((0, 10), Some 0, XOneH1Ex.qa) (or_introl eq_refl) (or_introl eq_refl)). cbn in E. lia. }
  split; [exact I|split; [exact N|intros [_ E]; exact (N E)]].
Qed.

Theorem r_unread_ok : HBoundOK UClose.sent_unread.
Proof. apply hboundb_ok. vm_compute. reflexivity. Qed.
