(** * SD-2.0-X: what is taken of a message that was in none (SD2-F54)

    The deeds of [TRDesync] set the messages that were put against those
    that were taken.  Where a reader takes for a message what its peer has
    in none, there is nothing to set it against ([TRWay3.ghost_unseen]).
    By the ruling on SD2-F54 that is a desync, of the message, once it is
    so taken; it is one of units, not of what they hold.

    - [Took], [Unsent]: a unit on a line that a reader has as a part of a
      message in an exchange; one that its peer has in no message;
    - [D_unsourced], [Desync_u]: the first is of the second, and all of it
      together with what there was;
    - [With_units]: the facts for it.  They are on lines of their own, one
      for each: a unit in no message is a [Stray] there, and a reader that
      has it in one has given it to an exchange.  So it is [k_stray] that
      sees it, and the core is as it was.  [k_line] can not say it: two
      that say how a message goes do not say that there is none;
    - [units_breach], [units_exact], [units_core]: nothing else is changed;
      if a breach was a desync and back, it is so with this too. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TRGate TRDesync TRBreach TRBreachVia.
Set Default Goal Selector "!".

Section Units.
Context {L : Type}.
Variable P : @fact nat L -> Prop.
Variable E : deed L -> Prop.
Variable Took : L -> nat -> nat -> Prop.
Variable Unsent : L -> nat -> Prop.
Definition D_unsourced : Prop := exists l p n, Took l p n /\ Unsent l p.
Definition Desync_u : Prop := (D_message E \/ D_unsourced) \/ D_consumption E \/ D_attribution E \/ D_state E.
Lemma desync_u_is : Desync_u <-> Desync E \/ D_unsourced.
Proof. unfold Desync_u, Desync. tauto. Qed.
Definition unit_claim (l : L) (p n : nat) : @claim nat (L + L) := Claim (Some n) (inr l) p (S p) Part false.
Inductive With_units : @fact nat (L + L) -> Prop :=
| U_old f : Re inl P f -> With_units f
| U_took l p n : Took l p n -> With_units (Says (unit_claim l p n))
| U_none l p : Unsent l p -> With_units (Stray (inr l, p)).
(** A unit is in one exchange, by one reader. *)
Hypothesis One : forall l p n n', Took l p n -> Took l p n' -> n = n'.
Lemma left_inj (a b : L) : @inl L L a = inl b -> a = b. Proof. now intros [= ->]. Qed.
Lemma wu_says c : With_units (Says c) -> (exists c0, c = re_claim inl c0 /\ P (Says c0)) \/ exists l p n, c = unit_claim l p n /\ Took l p n.
Proof. intros H. inversion H as [f R| |]; subst; [left; now apply re_says_|right; eauto 6]. Qed.
Lemma wu_answers m q : With_units (Answers m q) -> Re inl P (Answers m q). Proof. intros H. now inversion H. Qed.
Lemma wu_relays m r : With_units (Relays m r) -> Re inl P (Relays m r). Proof. intros H. now inversion H. Qed.
Lemma wu_own m : With_units (Own m) -> Re inl P (Own m). Proof. intros H. now inversion H. Qed.
Lemma wu_exits m b : With_units (Exits m b) -> Re inl P (Exits m b). Proof. intros H. now inversion H. Qed.
Lemma wu_stray m : With_units (Stray m) -> Re inl P (Stray m) \/ exists l p, m = (inr l, p) /\ Unsent l p.
Proof. intros H. inversion H; subst; eauto. Qed.
Theorem units_breach : Breach With_units <-> Breach P \/ D_unsourced.
Proof.
  assert (Up : Breach (Re inl P) -> Breach P) by apply (breach_re inl left_inj). split.
  - intros [c d A B M D|c d x y A B D Sc Sd X Y N|m q r A R S|m q r q' A R A' O|m q r q' q0 A R A' R' N|c x S A Sc X|c d x A B X Y Li Sc Sd La F|m b b' A B N].
    + destruct (wu_says _ A) as [(c0 & -> & A0)|(l & p & n & -> & T)], (wu_says _ B) as [(d0 & -> & B0)|(l' & p' & n' & -> & T')]; destruct M as [Li M]; try discriminate Li.
      * left. apply Up. exact (Br_line _ _ _ (R_says inl _ _ A0) (R_says inl _ _ B0) (conj Li M) D).
      * exfalso. cbn in Li, M. injection Li as <-. assert (p' = p) as -> by lia. pose proof (One _ _ _ _ T T') as <-. apply (differ_not _ _ D). repeat split; auto; cbn; discriminate || congruence.
    + left. apply Up. apply wu_answers in A. pose proof A as A0. apply re_answers_ in A0 as (m0 & q0 & Em & Eq & _). destruct (wu_says _ B) as [(c0 & -> & B0)|(l & p & n & -> & _)]; [|discriminate Em]. destruct (wu_says _ D) as [(d0 & -> & D0)|(l & p & n & -> & _)]; [|discriminate Eq].
      exact (Br_answer _ (re_claim inl c0) (re_claim inl d0) _ _ A (R_says inl _ _ B0) (R_says inl _ _ D0) Sc Sd X Y N).
    + left. apply Up. apply wu_answers in A. apply wu_relays in R. destruct (wu_stray _ S) as [S'|(l & p & -> & _)]; [exact (Br_rooted _ _ _ _ A R S')|]. apply re_relays_ in R as (? & ? & _ & Q & _). discriminate Q.
    + left. apply Up. exact (Br_own _ _ _ _ _ (wu_answers _ _ A) (wu_relays _ _ R) (wu_answers _ _ A') (wu_own _ O)).
    + left. apply Up. exact (Br_cross _ _ _ _ _ _ (wu_answers _ _ A) (wu_relays _ _ R) (wu_answers _ _ A') (wu_relays _ _ R') N).
    + destruct (wu_stray _ S) as [S'|(l & p & Em & U)]; destruct (wu_says _ A) as [(c0 & -> & A0)|(l' & p' & n & -> & T)].
      * left. apply Up. exact (Br_stray _ (re_claim inl c0) _ S' (R_says inl _ _ A0) Sc X).
      * apply re_stray_ in S' as (? & Q & _). discriminate Q.
      * discriminate Em.
      * right. injection Em as -> ->. exists l, p, n. auto.
    + destruct (wu_says _ A) as [(c0 & -> & A0)|(l & p & n & -> & T)]; [|discriminate La]. destruct (wu_says _ B) as [(d0 & -> & B0)|(l & p & n & -> & T)]; [|discriminate Li].
      left. apply Up. exact (Br_life _ _ _ _ (R_says inl _ _ A0) (R_says inl _ _ B0) X Y Li Sc Sd La F).
    + left. apply Up. exact (Br_out _ _ _ _ (wu_exits _ _ A) (wu_exits _ _ B) N).
  - intros [B|(l & p & n & T & U)].
    + apply (breach_re inl left_inj) in B. exact (breach_more _ _ U_old B).
    + refine (Br_stray _ (unit_claim l p n) n (U_none _ _ U) (U_took _ _ _ T) _ eq_refl). unfold Some_unit. cbn. lia.
Qed.
Theorem units_exact : (Breach P <-> Desync E) -> (Breach With_units <-> Desync_u).
Proof. intros H. rewrite units_breach, desync_u_is, H. reflexivity. Qed.
Theorem units_core : (Core P <-> ~ Desync E) -> (Core With_units <-> ~ Desync_u).
Proof.
  intros H. rewrite desync_u_is. split.
  - intros C [D|D]; [|exact (breach_out _ (proj2 units_breach (or_intror D)) C)]. apply (proj1 H); [|exact D]. apply (re_core inl left_inj). exact (core_less _ _ U_old C).
  - intros N. assert (C : Core P) by (apply H; tauto). constructor.
    + intros c d A B M. destruct (wu_says _ A) as [(c0 & -> & A0)|(l & p & n & -> & T)], (wu_says _ B) as [(d0 & -> & B0)|(l' & p' & n' & -> & T')]; destruct M as [Li M]; try discriminate Li.
      * exact (k_line _ (proj2 (re_core inl left_inj P) C) _ _ (R_says inl _ _ A0) (R_says inl _ _ B0) (conj Li M)).
      * cbn in Li, M. injection Li as <-. assert (p' = p) as -> by lia. pose proof (One _ _ _ _ T T') as <-. repeat split; auto; cbn; discriminate || congruence.
    + intros m q c d x y A B D Ec Ed Sc Sd X Y. apply wu_answers in A. pose proof A as A0. apply re_answers_ in A0 as (m0 & q0 & Em & Eq & _). destruct (wu_says _ B) as [(c0 & -> & B0)|(l & p & n & -> & _)]; [|rewrite <- Ec in Em; discriminate Em]. destruct (wu_says _ D) as [(d0 & -> & D0)|(l & p & n & -> & _)]; [|rewrite <- Ed in Eq; discriminate Eq].
      exact (k_answer _ (proj2 (re_core inl left_inj P) C) _ _ _ _ _ _ A (R_says inl _ _ B0) (R_says inl _ _ D0) Ec Ed Sc Sd X Y).
    + intros m q r A R. apply wu_answers in A. apply wu_relays in R. destruct (k_cross _ (proj2 (re_core inl left_inj P) C) _ _ _ A R) as [K1 K2]. split.
      * intros S. destruct (wu_stray _ S) as [S'|(l & p & -> & _)]; [exact (K1 S')|]. apply re_relays_ in R as (? & ? & _ & Q & _). discriminate Q.
      * intros q' A'. destruct (K2 _ (wu_answers _ _ A')) as [K3 K4]. split; [intros O; exact (K3 (wu_own _ O))|]. intros q0 R'. exact (K4 _ (wu_relays _ _ R')).
    + intros m c S A Em Sc. destruct (wu_stray _ S) as [S'|(l & p & -> & U)]; destruct (wu_says _ A) as [(c0 & -> & A0)|(l' & p' & n & -> & T)].
      * exact (k_stray _ (proj2 (re_core inl left_inj P) C) _ _ S' (R_says inl _ _ A0) Em Sc).
      * apply re_stray_ in S' as (? & Q & _). rewrite Q in Em. discriminate Em.
      * discriminate Em.
      * exfalso. apply N. right. injection Em as -> ->. exists l, p, n. auto.
    + intros c d x A B X Y Li Sc Sd La. destruct (wu_says _ A) as [(c0 & -> & A0)|(l & p & n & -> & T)]; [|discriminate La]. destruct (wu_says _ B) as [(d0 & -> & B0)|(l & p & n & -> & T)]; [|discriminate Li].
      exact (k_life _ (proj2 (re_core inl left_inj P) C) _ _ _ (R_says inl _ _ A0) (R_says inl _ _ B0) X Y Li Sc Sd La).
    + intros m b b' A B. exact (k_out _ (proj2 (re_core inl left_inj P) C) _ _ _ (wu_exits _ _ A) (wu_exits _ _ B)).
Qed.
End Units.
