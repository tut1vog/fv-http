(** * HS-VI-C: the blind refusal of SD-2.0 against HS's framing conditions

    SD-2.0-VI carried the run of HS291 - [HSIdle.head_desync_run], where
    the server frames a 414 refusal for a method it has not read and the
    client delimits the answer by the HEAD it sent - into its own event
    model and read off which of its facts hold on it
    ([TRBlindEx.blind_ends]: the request boundaries, the attribution of
    each octet, the protocol state and "nothing thrown away" all hold, and
    only the end of the response, and with it the common core, fails).
    The review asked what that theorem is, mathematically, next to HS291,
    [HSRefuse.HeadKnown] and [HSIdle.BodyAgrees].  This file answers in
    Rocq, in both directions.

    - [xrun_jrun]: a run with events is a run of HF's connection pair, so
      HS's conditions can be asked of its state at all.
    - [head_known_ends], [body_agrees_ends]: HS's local framing condition
      is sufficient for [TRHop.Ends_], once the client threw nothing away.
      [head_known_core]: with SD-2.0's own three facts it gives the whole
      common core.  So the direction is HS -> SD-2.0, and it needs no
      configuration level on either end.
    - [blind_without_head_known]: the other direction on that one run -
      from [TRBlindEx.blind_ends] alone, the three negative facts of HS291
      follow at its state.  [blind_at_hs291]: that state is the state of
      HS291's own run after nine of its ten steps
      ([HSIdle.dk5], [HSIdle.ds4]), and [hs291_conditions] reaches the
      state HS291 reports on, so this is the same witness and not a second
      one.
    - [four_facts_not_enough], [head_known_is_enough]: SD-2.0's facts with
      [TRNumber.Straight_] do not give [Ends_], while [HeadKnown] with
      [Straight_] does.  So [HeadKnown] is a sufficient condition that
      works, not the one thing those facts lack: nothing here says that
      [Ends_] needs it (HS-F322).
    - [short_ends]: the sufficient condition is not idle.  A plain
      exchange ([HFXOctetsEx.short]) keeps it and has [Ends_], so
      [head_known_ends] is not vacuously true (HS-F318).

    What this does not say.  [Ends_] is one component of the core:
    [head_known_core] still takes the other three facts as hypotheses, so
    [HeadKnown] restores that component and not the core by itself.  The
    converse of [head_known_ends] is not proved - a run can fail
    [HeadKnown] and still have [Ends_], for all that is shown here - so
    [HeadKnown] is one sufficient condition that works, and whether a
    weakest one exists stays open (HS292, parked by the review).
    [HSIdle.framings_body_rule] is an equivalence between
    [HFMulti.Framings] and [HSIdle.BodyAgrees] alone; [HSRefuse.conn_framings]
    gives [HeadKnown -> Framings] in one direction only, so [HeadKnown] and
    [BodyAgrees] are not shown equivalent.  Nothing here is a statement
    about any software. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFXRun HFXOctetsEx HSRefuse HSIdle QARead QABound TREnds TRBook TRSafe TRCommon TRHop TRNumber TRStandard TRBlindEx.
Import ListNotations.
Set Default Goal Selector "!".

(** ** A run with events is a run of the pair *)

Lemma xrun_jrun c d t b : XRun c d t b -> JRun c d jfresh b.
Proof. intros R. apply run_hf. exists t. exact (run_embeds _ _ _ _ R). Qed.

(** ** HS -> SD-2.0: the framing condition gives the end of the response *)

Theorem head_known_framings c d t b : XRun c d t b -> HeadKnown (fst b) (snd b) -> Framings (fst b) (snd b).
Proof. destruct b as [k s]. cbn [fst snd]. intros R H. exact (conn_framings c d k s (xrun_jrun _ _ _ _ R) H). Qed.

Theorem head_known_ends c d t b : XRun c d t b -> HeadKnown (fst b) (snd b) -> Straight_ t -> Ends_ t.
Proof. intros R H St. exact (ends_standard c d t b R (head_known_framings _ _ _ _ R H) St). Qed.

Theorem body_agrees_ends c d t b : XRun c d t b -> BodyAgrees (fst b) (snd b) -> Straight_ t -> Ends_ t.
Proof. intros R A St. exact (ends_standard c d t b R (proj2 (framings_body_rule _ _) A) St). Qed.

(** With SD-2.0's own three facts, the whole core ([TRNumber.hop_safe]). *)
Theorem head_known_core c d t b : XRun c d t b -> HeadKnown (fst b) (snd b) -> Straight_ t ->
  BoundaryB t -> HopB t -> Level t -> Core (Wire t).
Proof.
  intros R H St B Hp L.
  apply (proj2 (hop_safe (std d) c d (solid_std d) t b (run_embeds _ _ _ _ R) St)).
  split; [split; [exact B|split; [exact Hp|exact L]]|exact (head_known_ends _ _ _ _ R H St)].
Qed.

(** ** SD-2.0 -> HS: what [blind_ends] says of HS's conditions *)

Theorem blind_without_head_known : exists b, XRun cl_should srv_lim blind b /\
  ~ Framings (fst b) (snd b) /\ ~ BodyAgrees (fst b) (snd b) /\ ~ HeadKnown (fst b) (snd b).
Proof.
  destruct blind_ends as (b & R & _ & _ & _ & _ & _ & _ & NF & _ & _).
  exists b. split; [exact R|]. split; [exact NF|].
  split; [intros A; exact (NF (proj2 (framings_body_rule _ _) A))|].
  intros H. exact (NF (head_known_framings _ _ _ _ R H)).
Qed.

(** The state it reaches is HS291's own, after nine of its eleven steps. *)
Theorem blind_at_hs291 : replay blind = (dk5, ds4).
Proof. vm_compute. reflexivity. Qed.

Corollary blind_fails_hs291 : ~ Framings dk5 ds4 /\ ~ BodyAgrees dk5 ds4 /\ ~ HeadKnown dk5 ds4.
Proof.
  destruct blind_without_head_known as (b & R & NF & NA & NH).
  rewrite (xrun_state _ _ _ _ R), blind_at_hs291 in NF, NA, NH. cbn [fst snd] in NF, NA, NH. auto.
Qed.

(** The two last states of HS291's run differ in what the client has
    filed, and these conditions read neither: they read the requests sent
    and the server's log.  So the conditions HS291 reports on are the ones
    [blind_ends] denies. *)
Theorem hs291_conditions : (HeadKnown dk5 ds4 <-> HeadKnown dk6 ds4) /\ (Framings dk5 ds4 <-> Framings dk6 ds4) /\
  (BodyAgrees dk5 ds4 <-> BodyAgrees dk6 ds4).
Proof. split; [apply iff_refl|split; apply iff_refl]. Qed.

Corollary hs291_from_blind : ~ Framings dk6 ds4 /\ ~ BodyAgrees dk6 ds4 /\ ~ HeadKnown dk6 ds4.
Proof.
  destruct blind_fails_hs291 as (NF & NA & NH). destruct hs291_conditions as (H1 & H2 & H3).
  split; [intros X; exact (NF (proj2 H2 X))|]. split; [intros X; exact (NA (proj2 H3 X))|intros X; exact (NH (proj2 H1 X))].
Qed.

(** ** The two sides in one statement

    One sufficient condition that works, and four facts that do not. *)

Theorem four_facts_not_enough :
  ~ (forall c d t b, XRun c d t b -> BoundaryB t -> HopB t -> Out_ t -> Straight_ t -> Ends_ t).
Proof.
  intros H. destruct blind_ends as (b & R & _ & _ & B & Hp & Ou & St & _ & NE & _).
  exact (NE (H _ _ _ _ R B Hp Ou St)).
Qed.

Corollary core_not_from_four :
  ~ (forall c d t b, XRun c d t b -> BoundaryB t -> HopB t -> Out_ t -> Straight_ t -> Core (Wire t)).
Proof.
  intros H. destruct blind_ends as (b & R & _ & _ & B & Hp & Ou & St & _ & _ & NC).
  exact (NC (H _ _ _ _ R B Hp Ou St)).
Qed.

Theorem head_known_is_enough :
  (forall c d t b, XRun c d t b -> HeadKnown (fst b) (snd b) -> Straight_ t -> Ends_ t) /\
  (exists c d t b, XRun c d t b /\ BoundaryB t /\ HopB t /\ Out_ t /\ Straight_ t /\
     ~ HeadKnown (fst b) (snd b) /\ ~ Ends_ t /\ ~ Core (Wire t)).
Proof.
  split; [exact head_known_ends|].
  destruct blind_ends as (b & R & _ & _ & B & Hp & Ou & St & NF & NE & NC).
  exists cl_should, srv_lim, blind, b. split; [exact R|]. split; [exact B|]. split; [exact Hp|].
  split; [exact Ou|]. split; [exact St|]. split; [intros H; exact (NF (head_known_framings _ _ _ _ R H))|].
  split; [exact NE|exact NC].
Qed.

(** ** The condition is not idle (HS-F318) *)

Lemma short_head_known : HeadKnown (fst (replay short)) (snd (replay short)).
Proof.
  intros i a m q N1 _ N2 Hm. vm_compute in N1, N2.
  destruct i as [|[|i]]; [|discriminate N1|discriminate N1].
  injection N2 as <-. vm_compute in Hm. discriminate Hm.
Qed.

Theorem short_ends : exists b, XRun cl2 origin2 short b /\ HeadKnown (fst b) (snd b) /\
  Framings (fst b) (snd b) /\ BodyAgrees (fst b) (snd b) /\ Straight_ short /\ Ends_ short.
Proof.
  destruct short_run as (b & R & _ & _ & _ & _).
  assert (H : HeadKnown (fst b) (snd b)) by (rewrite (xrun_state _ _ _ _ R); exact short_head_known).
  assert (St : Straight_ short) by (vm_compute; reflexivity).
  exists b. split; [exact R|]. split; [exact H|].
  pose proof (head_known_framings _ _ _ _ R H) as F.
  split; [exact F|]. split; [exact (proj1 (framings_body_rule _ _) F)|].
  split; [exact St|exact (head_known_ends _ _ _ _ R H St)].
Qed.
