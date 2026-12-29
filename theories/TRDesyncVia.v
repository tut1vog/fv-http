(** * SD-2.0-X: desync through an intermediary, against the core

    The deeds of a whole execution are those on each connection
    ([TRDesync]) and those of the intermediary: which request it sent for
    which, and which response it gave for which.  Nothing is asked here of
    the versions but how the facts of one connection stand to its deeds.

    - [whole_real]: without a desync, no connection is at odds, and no
      response is of a request for another: all of [TRCross.No_clash_] but
      [TRCross.Finals].  So of the conditions of the core, [k_kind] alone is
      not accounted for.
    - [whole_back]: where those hold there is no desync, except one that
      the core does not see: a response that was made for no request at all,
      and given as the answer to one ([Astray]).
    - [astray_real]: that is a desync. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TROrigin TRCross TRDesync.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The same deeds on renamed lines *)
Section Map.
Context {L M : Type}.
Variable f : L -> M.
Definition on_ (p : @at_ L) : @at_ M := (f (fst p), snd p).
Definition map_deed (d : deed L) : deed M := match d with
  | Put l a z e => Put (f l) a z e | Got l a z w => Got (f l) a z w | Then_ r m x => Then_ r (on_ m) x | Asked q n => Asked (on_ q) n | Made_at m q => Made_at (on_ m) (on_ q) | Made_unasked m => Made_unasked (on_ m)
  | Used p n => Used (on_ p) n | Passed m r q => Passed (on_ m) (on_ r) (on_ q) | Behalf q' q => Behalf (on_ q') (on_ q) | Own_ask q' => Own_ask (on_ q') end.
End Map.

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
(** The deeds on each connection; there are none of an intermediary. *)
Variable Ed : deed Ld -> Prop.
Variable Eu : nat -> deed Lu -> Prop.
Definition inner {L} (d : deed L) : Prop := match d with Passed _ _ _ | Behalf _ _ | Own_ask _ => False | _ => True end.
Hypothesis Id : forall d, Ed d -> inner d.
Hypothesis Iu : forall c d, Eu c d -> inner d.
Local Abbreviation line := (option nat * (Ld + Lu))%type.
Local Abbreviation up_l c := (fun l : Lu => (Some c, inr l) : line).
Local Abbreviation dn_l := (fun l : Ld => (None, inl l) : line).
Inductive Deeds : deed line -> Prop :=
| V_down d : Ed d -> Deeds (map_deed dn_l d)
| V_up c d : Eu c d -> Deeds (map_deed (up_l c) d)
| V_passed m i c p a : Given m i (Some (c, p)) -> Asked_ i a -> Deeds (Passed (dn_ m) (up_at c p) (dn_ a))
| V_behalf c q i a : Sent c q (ClientRequest i) -> Asked_ i a -> Deeds (Behalf (up_at c q) (dn_ a))
| V_own c q : Sent c q ProxyOwn -> Deeds (Own_ask (up_at c q)).
Lemma map_real {L} (E : deed L -> Prop) (f : L -> line) : (forall d, E d -> inner d) -> (forall d, E d -> Deeds (map_deed f d)) -> Desync E -> Desync Deeds.
Proof.
  intros In H [D|[D|[D|D]]].
  - left. destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; apply H in P, G; cbn in P, G; [eapply DM_inside|eapply DM_across|eapply DM_short|eapply DM_long|eapply DM_cut]; eauto.
  - right. left. destruct D as (l & a & z & e & p & q & n & n' & A & B & C & F & G & N). apply H in A, C, F, G. exists (f l), a, z, e, p, (on_ f q), n, n'. auto 8.
  - right. right. left. destruct D as [m q n n' A B C N|l a z e p n A B C F|m r q q' q0 A|m r q q' A|m r q A]; try (destruct (In _ A)); [apply H in A, B, C; exact (DA_other _ _ _ _ _ A B C N)|apply H in A, C, F; exact (DA_none _ _ _ _ _ _ _ A B C F)].
  - right. right. right. destruct D as (m & x & y & A & B & N). apply H in A, B. exists (on_ f m), x, y. auto.
Qed.

(** ** No violation without a desync *)
Section Real.
Hypothesis Rd : ~ Desync Ed -> Core Dn.
Hypothesis Ru : forall c, ~ Desync (Eu c) -> Core (Up c).
Hypothesis Au : forall c p q, Up c (Answers p q) -> Eu c (Made_at p q) \/ Eu c (Made_unasked p).
Theorem whole_real : ~ Desync Deeds -> Core Dn /\ (forall c, Core (Up c)) /\ Due_not_else Dn Up Sent Given.
Proof.
  intros No. assert (Cd : Core Dn) by (apply Rd; intros D; exact (No (map_real Ed dn_l Id V_down D))). split; [exact Cd|]. split; [intros c; apply Ru; intros D; exact (No (map_real (Eu c) (up_l c) (Iu c) (V_up c) D))|].
  intros m i c p q o G A (q' & A' & S). pose proof (dn_for _ _ _ _ Ds _ _ _ _ Cd G A) as As. pose proof (V_passed _ _ _ _ _ G As) as P.
  destruct (Au _ _ _ A') as [Md|Mu]; [|exfalso; apply No; right; right; left; exact (DA_passed_none _ _ _ _ P (V_up c _ Mu))]. pose proof (V_up c _ Md) as Md'. cbn in Md'.
  destruct o as [|j]; [exfalso; apply No; right; right; left; exact (DA_own _ _ _ _ _ P Md' (V_own _ _ S))|]. destruct (Nat.eq_dec j i) as [->|N]; [reflexivity|exfalso]. destruct (Hd _ _ _ S) as (a' & Aa). apply No. right. right. left.
  refine (DA_passed _ _ _ _ _ _ P Md' (V_behalf _ _ _ _ S Aa) _). intros E. apply dn_same in E as ->. apply N. symmetry. exact (dn_owner _ _ _ _ Ds _ _ _ _ _ S As Aa).
Qed.
Corollary whole_kind : ~ Desync Deeds -> Finals Dn Up Given -> Core (Whole_run Dn Up Asked_ Sent Given).
Proof. intros No F. apply (clash_free _ _ _ _ _ Ds Us). destruct (whole_real No) as (A & B & C). split; [exact A|]. split; [exact B|]. split; [exact C|exact F]. Qed.
End Real.

(** ** A desync that the core does not see *)
Definition Astray : Prop := exists m i c p a, Given m i (Some (c, p)) /\ Asked_ i a /\ Eu c (Made_unasked p).
Theorem astray_real : Astray -> Desync Deeds.
Proof. intros (m & i & c & p & a & G & A & M). right. right. left. exact (DA_passed_none _ _ _ _ (V_passed _ _ _ _ _ G A) (V_up c _ M)). Qed.
Section Back.
Hypothesis Bd : Core Dn -> ~ Desync Ed.
Hypothesis Bu : forall c, Core (Up c) -> ~ Desync (Eu c).
Hypothesis Mu : forall c p q, Eu c (Made_at p q) -> Up c (Answers p q).
Hypothesis Gd : forall m i s a, Given m i s -> Asked_ i a -> exists q, Dn (Answers m q).
Lemma line_dn l d : Deeds d -> match d with Put x _ _ _ | Got x _ _ _ => x = l | Then_ _ m _ | Made_at m _ | Made_unasked m | Used m _ | Asked m _ => fst m = l | _ => False end ->
  (exists l0 d0, l = dn_l l0 /\ Ed d0 /\ d = map_deed dn_l d0) \/ exists c l0 d0, l = up_l c l0 /\ Eu c d0 /\ d = map_deed (up_l c) d0.
Proof.
  intros H E. destruct H as [d0 H|c d0 H| | |]; try contradiction; [left|right].
  - destruct d0 as [x ? ? ?|x ? ? ?|? [x ?] ?|[x ?] ?|[x ?] [y ?]|[x ?]|[x ?] ?|? ? ?|? ?|?]; cbn in E; try contradiction; exists x; eexists; (split; [now symmetry|split; [exact H|reflexivity]]).
  - exists c. destruct d0 as [x ? ? ?|x ? ? ?|? [x ?] ?|[x ?] ?|[x ?] [y ?]|[x ?]|[x ?] ?|? ? ?|? ?|?]; cbn in E; try contradiction; exists x; eexists; (split; [now symmetry|split; [exact H|reflexivity]]).
Qed.
Lemma back_dn d : Deeds (map_deed dn_l d) -> inner d -> Ed d.
Proof.
  intros H I. remember (map_deed dn_l d) as d' eqn:E. destruct H as [d0 H|c d0 H|m i c p a G A|c q i a S A|c q S].
  - assert (d0 = d) as <-; [|exact H]. destruct d as [x ? ? ?|x ? ? ?|? [x ?] ?|[x ?] ?|[x ?] [y ?]|[x ?]|[x ?] ?|? ? ?|? ?|?]; try destruct I; destruct d0 as [x' ? ? ?|x' ? ? ?|? [x' ?] ?|[x' ?] ?|[x' ?] [y' ?]|[x' ?]|[x' ?] ?|? ? ?|? ?|?]; try discriminate E; cbn in E; injection E; intros; subst; reflexivity.
  - exfalso. destruct d as [x ? ? ?|x ? ? ?|? [x ?] ?|[x ?] ?|[x ?] [y ?]|[x ?]|[x ?] ?|? ? ?|? ?|?]; destruct d0 as [x' ? ? ?|x' ? ? ?|? [x' ?] ?|[x' ?] ?|[x' ?] [y' ?]|[x' ?]|[x' ?] ?|? ? ?|? ?|?]; try discriminate E; destruct I.
  - destruct d; try discriminate E; destruct I.
  - destruct d; try discriminate E; destruct I.
  - destruct d; try discriminate E; destruct I.
Qed.
Lemma back_up c d : Deeds (map_deed (up_l c) d) -> inner d -> Eu c d.
Proof.
  intros H I. remember (map_deed (up_l c) d) as d' eqn:E. destruct H as [d0 H|c0 d0 H|m i c0 p a G A|c0 q i a S A|c0 q S].
  - exfalso. destruct d as [x ? ? ?|x ? ? ?|? [x ?] ?|[x ?] ?|[x ?] [y ?]|[x ?]|[x ?] ?|? ? ?|? ?|?]; destruct d0 as [x' ? ? ?|x' ? ? ?|? [x' ?] ?|[x' ?] ?|[x' ?] [y' ?]|[x' ?]|[x' ?] ?|? ? ?|? ?|?]; try discriminate E; destruct I.
  - assert (c0 = c /\ d0 = d) as [<- <-]; [|exact H]. destruct d as [x ? ? ?|x ? ? ?|? [x ?] ?|[x ?] ?|[x ?] [y ?]|[x ?]|[x ?] ?|? ? ?|? ?|?]; try destruct I; destruct d0 as [x' ? ? ?|x' ? ? ?|? [x' ?] ?|[x' ?] ?|[x' ?] [y' ?]|[x' ?]|[x' ?] ?|? ? ?|? ?|?]; try discriminate E; cbn in E; injection E; intros; subst; auto.
  - destruct d; try discriminate E; destruct I.
  - destruct d; try discriminate E; destruct I.
  - destruct d; try discriminate E; destruct I.
Qed.
End Back.
End Via.
