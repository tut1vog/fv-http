(** * SD-2.0-X: the core through an intermediary, with nothing set aside

    [TRDesyncPair.sides_exact] asks [Given_labelled] of the execution: that
    each response given on a stream where a request stands was made for
    one.  With [TRBreachVia.Told] a response that was made for none is not
    said to be given for a request, and that is asked no more.

    - [told_whole]: the facts of what was given say no more to the core
      than those of what was told;
    - [whole_told]: of any two sides, the core holds if and only if there
      is no desync;
    - [sides_told_core]: of an execution. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFXProxy HFXBack TRCommon TRHop TROrigin TRGate TRCross TRBack TRDesync TRDesyncVia TRDesyncPair TRBreach TRBreachVia TRBreachPair.
Import ListNotations.
Set Default Goal Selector "!".

Section Via.
Context {Ld Lu : Type}.
Variable Dn : @fact nat Ld -> Prop.
Variable Up : nat -> @fact nat Lu -> Prop.
Variable Asked_ : nat -> @spot Ld -> Prop.
Variable Sent : nat -> @spot Lu -> Origin nat -> Prop.
Variable Given : @spot Ld -> nat -> option (nat * @spot Lu) -> Prop.
Hypothesis Ds : Down_side Dn Asked_ Sent Given.
Hypothesis Us : Up_side Up Sent.
Hypothesis Hd : Held Asked_ Sent.
Local Abbreviation Told_ := (Told Dn Given).
Local Abbreviation Some_ := (Whole_run Dn Up Asked_ Sent Told_).
Local Abbreviation All_ := (Whole_run Dn Up Asked_ Sent Given).
Lemma told_all_ f : Some_ f -> All_ f.
Proof.
  intros [h c H|h m q H|h m H|h m b H|m r H|m H]; [exact (J_says _ _ h _ H)|exact (J_answers _ _ h _ _ H)|exact (J_stray _ _ h _ H)|exact (J_exits _ _ h _ _ H)| |].
  - apply J_relays. inversion H as [m0 i c p [G _]|c q i a S A|]; subst; [exact (M_rsp _ _ _ _ _ _ _ G)|exact (M_req _ _ _ _ _ _ _ S A)].
  - apply J_own. inversion H as [| |c q S]; subst. exact (M_own _ _ _ _ _ S).
Qed.
Lemma all_but f : All_ f -> match f with Relays _ _ => True | _ => Some_ f end.
Proof.
  intros [h c H|h m q H|h m H|h m b H|m r H|m H]; [exact (J_says _ _ h _ H)|exact (J_answers _ _ h _ _ H)|exact (J_stray _ _ h _ H)|exact (J_exits _ _ h _ _ H)|exact I|].
  apply J_own. inversion H as [| |c q S]; subst. exact (M_own _ _ _ _ _ S).
Qed.
Theorem told_whole : Core Some_ <-> Core All_.
Proof.
  split; [|exact (core_less _ _ told_all_)]. intros C. constructor.
  - intros c d A B. exact (k_line _ C _ _ (all_but _ A) (all_but _ B)).
  - intros m q c d x y A B D. exact (k_answer _ C _ _ _ _ _ _ (all_but _ A) (all_but _ B) (all_but _ D)).
  - intros m q r A R.
    assert (H : exists c p, r = up_at c p /\ Some_ (Relays m r)).
    { destruct (run_relays _ _ _ _ _ _ _ R) as [(m0 & i & c & p & G & -> & ->)|(c & q1 & i & a & S & _ & -> & _)]; destruct (run_answers _ _ _ _ _ _ _ A) as [(m1 & q0 & An & Em & _)|(c' & p0 & q0 & An & Em & _)]; try discriminate Em.
      - apply dn_same in Em as <-. exists c, p. split; [reflexivity|]. apply J_relays, (M_rsp _ _ _ _ i). split; [exact G|now exists q0].
      - apply up_same in Em as [<- <-]. destruct (up_way _ _ Us _ _ _ _ S An). }
    destruct H as (c & p & -> & R1). destruct (k_cross _ C _ _ _ (all_but _ A) R1) as [K1 K2]. split; [intros S; exact (K1 (all_but _ S))|]. intros q' A'. destruct (K2 _ (all_but _ A')) as [K3 K4]. split; [intros O; exact (K3 (all_but _ O))|]. intros q0 R'. apply K4.
    destruct (run_answers _ _ _ _ _ _ _ A') as [(m1 & q1 & _ & Em & _)|(c' & p0 & q1 & _ & _ & ->)]; [discriminate Em|].
    destruct (run_relays _ _ _ _ _ _ _ R') as [(? & ? & ? & ? & _ & Em & _)|(c1 & q2 & i & a & S & As & -> & ->)]; [discriminate Em|]. exact (J_relays _ _ _ _ (M_req _ _ _ _ _ _ _ S As)).
  - intros m c A B. exact (k_stray _ C _ _ (all_but _ A) (all_but _ B)).
  - intros c d x A B. exact (k_life _ C _ _ _ (all_but _ A) (all_but _ B)).
  - intros m b b' A B. exact (k_out _ C _ _ _ (all_but _ A) (all_but _ B)).
Qed.
Variable Ed : deed Ld -> Prop.
Variable Eu : nat -> deed Lu -> Prop.
Hypothesis Id : forall d, Ed d -> inner d.
Hypothesis Iu : forall c d, Eu c d -> inner d.
Hypothesis Bd : ~ Desync Ed <-> Core Dn.
Hypothesis Bu : forall c, ~ Desync (Eu c) <-> Core (Up c).
Hypothesis Ma : forall c p q, Up c (Answers p q) <-> Eu c (Made_at p q).
Hypothesis Mn : forall c p, Up c (Stray p) <-> Eu c (Made_unasked p).
Theorem whole_told : Core All_ <-> ~ Desync (Deeds Asked_ Sent Told_ Ed Eu).
Proof.
  rewrite <- told_whole. symmetry. refine (whole_exact _ _ _ _ _ _ Us Hd _ _ Id Iu Bd Bu Ma Mn _); [|intros m i s a [_ G] _; exact G].
  constructor; [exact (dn_plain _ _ _ _ Ds)|intros m i s q C [G _]; exact (dn_for _ _ _ _ Ds _ _ _ _ C G)|exact (dn_place _ _ _ _ Ds)|exact (dn_owner _ _ _ _ Ds)|exact (dn_last _ _ _ _ Ds)].
Qed.
End Via.

Section Sides.
Variables (a : side_down) (b : side_up) (G : plan (dw_F a) (uw_B b)).
Theorem sides_told_core t s : BRun G (dw_0 a) t s -> dw_Good a (downs_b t) -> (forall c, uw_Good b (ups_b c t)) -> (Core (facts_all a b t) <-> ~ Desync (told_all a b t)).
Proof.
  intros R Gd Gu. refine (whole_told _ _ _ _ _ (run_down _ _ G _ _ _ _ _ _ _ (dw_ok a) _ _ R) (run_up _ _ G _ _ _ _ (uw_ok b) _ _ R) (run_held _ _ G _ _ _ _ _ _ (dw_ok a) _ _ R) _ _ (dw_in a _) (fun c => uw_in b _) _ _ _ _).
  - exact (dw_exact a _ _ (down_part _ _ _ _ _ _ R) Gd).
  - intros c. destruct (up_part_all _ _ _ _ _ _ c R) as (u & U). exact (uw_exact b _ _ U (Gu c)).
  - intros c. exact (uw_made b _).
  - intros c. exact (uw_none b _).
Qed.
End Sides.
