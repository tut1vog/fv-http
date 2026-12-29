(** * SD-2.0-X: desync through an intermediary, against the core

    The deeds of a whole execution are those on each connection
    ([TRDesync]) and those of the intermediary: which request it sent for
    which, and which response it gave for which.  Nothing is asked here of
    the versions but how the facts of one connection stand to its deeds.

    - [whole_real]: without a desync the core holds.
    - [whole_back]: where the core holds there is no desync.
    - [whole_exact]: so it is one exactly where the core fails.
    - [astray_real]: a response made for no request at all, and given as
      the answer to one ([Astray]), is a desync.  Until
      [TRCommon.k_cross] was strengthened the core did not see it. *)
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
Hypothesis An : forall c p, Up c (Stray p) -> Eu c (Made_unasked p).
Theorem whole_clear : ~ Desync Deeds -> No_clash_ Dn Up Sent Given.
Proof.
  intros No. assert (Cd : Core Dn) by (apply Rd; intros D; exact (No (map_real Ed dn_l Id V_down D))). split; [exact Cd|]. split; [intros c; apply Ru; intros D; exact (No (map_real (Eu c) (up_l c) (Iu c) (V_up c) D))|]. split.
  2: { intros m i c p q G A S. pose proof (dn_for _ _ _ _ Ds _ _ _ _ Cd G A) as As. apply No. right. right. left. exact (DA_passed_none _ _ _ _ (V_passed _ _ _ _ _ G As) (V_up c _ (An _ _ S))). }
  intros m i c p q o G A (q' & A' & S). pose proof (dn_for _ _ _ _ Ds _ _ _ _ Cd G A) as As. pose proof (V_passed _ _ _ _ _ G As) as P.
  destruct (Au _ _ _ A') as [Md|Mu]; [|exfalso; apply No; right; right; left; exact (DA_passed_none _ _ _ _ P (V_up c _ Mu))]. pose proof (V_up c _ Md) as Md'. cbn in Md'.
  destruct o as [|j]; [exfalso; apply No; right; right; left; exact (DA_own _ _ _ _ _ P Md' (V_own _ _ S))|]. destruct (Nat.eq_dec j i) as [->|N]; [reflexivity|exfalso]. destruct (Hd _ _ _ S) as (a' & Aa). apply No. right. right. left.
  refine (DA_passed _ _ _ _ _ _ P Md' (V_behalf _ _ _ _ S Aa) _). intros E. apply dn_same in E as ->. apply N. symmetry. exact (dn_owner _ _ _ _ Ds _ _ _ _ _ S As Aa).
Qed.
Theorem whole_real : ~ Desync Deeds -> Core (Whole_run Dn Up Asked_ Sent Given).
Proof. intros No. exact (clash_free _ _ _ _ _ Ds Us (whole_clear No)). Qed.
End Real.

(** ** A response made for no request, given as an answer *)
Definition Astray : Prop := exists m i c p a, Given m i (Some (c, p)) /\ Asked_ i a /\ Eu c (Made_unasked p).
Theorem astray_real : Astray -> Desync Deeds.
Proof. intros (m & i & c & p & a & G & A & M). right. right. left. exact (DA_passed_none _ _ _ _ (V_passed _ _ _ _ _ G A) (V_up c _ M)). Qed.
Section Back.
Hypothesis Bd : Core Dn -> ~ Desync Ed.
Hypothesis Bu : forall c, Core (Up c) -> ~ Desync (Eu c).
Hypothesis Mu : forall c p q, Eu c (Made_at p q) -> Up c (Answers p q).
Hypothesis Mn : forall c p, Eu c (Made_unasked p) -> Up c (Stray p).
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
Lemma passed_inv m r q : Deeds (Passed m r q) -> exists m0 i c p a, Given m0 i (Some (c, p)) /\ Asked_ i a /\ m = dn_ m0 /\ r = up_at c p /\ q = dn_ a.
Proof.
  intros H. remember (Passed m r q) as d eqn:E. destruct H as [d0 H|c d0 H|m0 i c p a G A|c q0 i a S A|c q0 S]; try discriminate E.
  - apply Id in H. destruct d0; try discriminate E. destruct H.
  - apply Iu in H. destruct d0; try discriminate E. destruct H.
  - injection E as <- <- <-. exists m0, i, c, p, a. auto.
Qed.
Lemma behalf_inv q' q : Deeds (Behalf q' q) -> exists c q0 i a, Sent c q0 (ClientRequest i) /\ Asked_ i a /\ q' = up_at c q0 /\ q = dn_ a.
Proof.
  intros H. remember (Behalf q' q) as d eqn:E. destruct H as [d0 H|c d0 H|m0 i c p a G A|c q0 i a S A|c q0 S]; try discriminate E.
  - apply Id in H. destruct d0; try discriminate E. destruct H.
  - apply Iu in H. destruct d0; try discriminate E. destruct H.
  - injection E as <- <-. exists c, q0, i, a. auto.
Qed.
Lemma own_inv q' : Deeds (Own_ask q') -> exists c q0, Sent c q0 ProxyOwn /\ q' = up_at c q0.
Proof.
  intros H. remember (Own_ask q') as d eqn:E. destruct H as [d0 H|c d0 H|m0 i c p a G A|c q0 i a S A|c q0 S]; try discriminate E.
  - apply Id in H. destruct d0; try discriminate E. destruct H.
  - apply Iu in H. destruct d0; try discriminate E. destruct H.
  - injection E as <-. exists c, q0. auto.
Qed.
Lemma made_up c p q' : Deeds (Made_at (up_at c p) q') -> exists q, q' = up_at c q /\ Eu c (Made_at p q).
Proof.
  intros H. destruct p as [pl pz]. destruct (line_dn (Some c, inr pl) _ H eq_refl) as [(x & d & El & _)|(c' & x & d & El & Hd' & Ed')]; [discriminate El|]. cbn in El. injection El as <- <-.
  destruct d as [| | | |[? ?] [ql qz]| | | | |]; try discriminate Ed'. cbn in Ed'. injection Ed' as <- <- ->. exists (ql, qz). split; [reflexivity|exact Hd'].
Qed.
Lemma none_up c p : Deeds (Made_unasked (up_at c p)) -> Eu c (Made_unasked p).
Proof. intros H. destruct p as [pl pz]. exact (back_up c (Made_unasked (pl, pz)) H I). Qed.
(** A desync within one connection is one of that connection. *)
Lemma split_ : Desync Deeds -> Desync Ed \/ (exists c, Desync (Eu c)) \/ exists m r q q', Deeds (Passed m r q) /\ ((exists q0, Deeds (Made_at r q') /\ Deeds (Behalf q' q0) /\ q0 <> q) \/ (Deeds (Made_at r q') /\ Deeds (Own_ask q')) \/ Deeds (Made_unasked r)).
Proof.
  (* every deed of one kind of error but [Passed] ones is on one line *)
  assert (One : forall l, (exists l0, l = dn_l l0) \/ (exists c l0, l = up_l c l0) \/ forall d, Deeds d -> match d with Put x _ _ _ | Got x _ _ _ => x <> l | Then_ _ m _ | Made_at m _ | Made_unasked m | Used m _ | Asked m _ => fst m <> l | _ => True end).
  { intros [[c|] [x|x]]; [right; right|right; left; exists c, x; reflexivity|left; exists x; reflexivity|right; right];
      intros d H; destruct d; try exact I; intros Q; destruct (line_dn _ _ H Q) as [(? & ? & E' & _)|(? & ? & ? & E' & _)]; discriminate E'. }
  intros [D|[D|[D|D]]].
  - assert (exists l, (exists a z e, Deeds (Put l a z e)) /\ ((exists l0, l = dn_l l0) -> Desync Ed) /\ (forall c, (exists l0, l = up_l c l0) -> Desync (Eu c))) as (l & (a & z & e & P) & X & Y).
    { destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; exists l; (split; [eauto|]); (split; [intros (l0 & ->); apply (back_dn (Put l0 _ _ _)) in P; [|exact I]; apply (back_dn (Got l0 _ _ _)) in G; [|exact I]; left|intros c (l0 & ->); apply (back_up c (Put l0 _ _ _)) in P; [|exact I]; apply (back_up c (Got l0 _ _ _)) in G; [|exact I]; left]);
        solve [eapply DM_inside; eauto|eapply DM_across; eauto|eapply DM_short; eauto|eapply DM_long; eauto|eapply DM_cut; eauto]. }
    destruct (One l) as [Q|[(c & Q)|Q]]; [left; exact (X Q)|right; left; exists c; exact (Y c Q)|destruct (Q _ P eq_refl)].
  - destruct D as (l & a & z & e & p & q & n & n' & A & B & C & F & G & N). destruct q as [ql qz].
    destruct (One l) as [(l0 & ->)|[(c & l0 & ->)|Q]]; [left|right; left; exists c|destruct (Q _ A eq_refl)].
    + destruct (line_dn _ _ C eq_refl) as [(x & d & El & _ & Q)|(c & x & d & El & _)]; [|discriminate El]. destruct d as [| | | |[? ?] [ql' ?]| | | | |]; try discriminate Q. cbn in Q. injection Q as _ _ -> _.
      right. left. exists l0, a, z, e, p, (ql', qz), n, n'. repeat split; try assumption; try lia; [exact (back_dn (Put l0 a z e) A I)|exact (back_dn (Made_at (l0, a) (ql', qz)) C I)|exact (back_dn (Asked (ql', qz) n) F I)|exact (back_dn (Used (l0, p) n') G I)].
    + destruct (line_dn _ _ C eq_refl) as [(x & d & El & _)|(c' & x & d & El & _ & Q)]; [discriminate El|]. cbn in El. injection El as <- <-. destruct d as [| | | |[? ?] [ql' ?]| | | | |]; try discriminate Q. cbn in Q. injection Q as _ _ -> _.
      right. left. exists l0, a, z, e, p, (ql', qz), n, n'. repeat split; try assumption; try lia; [exact (back_up c (Put l0 a z e) A I)|exact (back_up c (Made_at (l0, a) (ql', qz)) C I)|exact (back_up c (Asked (ql', qz) n) F I)|exact (back_up c (Used (l0, p) n') G I)].
  - destruct D as [m q n n' A B C N|l a z e p n A B C F|m r q q' q0 A B C N|m r q q' A B C|m r q A B].
    + destruct m as [l pz], q as [ql qz]. destruct (One l) as [(l0 & ->)|[(c & l0 & ->)|Q]]; [left|right; left; exists c|destruct (Q _ A eq_refl)].
      * destruct (line_dn _ _ A eq_refl) as [(x & d & El & _ & Q)|(c & x & d & El & _)]; [|discriminate El]. destruct d as [| | | |[? ?] [ql' ?]| | | | |]; try discriminate Q. cbn in Q. injection Q as _ _ -> _.
        right. right. left. exact (DA_other _ (l0, pz) (ql', qz) n n' (back_dn (Made_at (l0, pz) (ql', qz)) A I) (back_dn (Asked (ql', qz) n) B I) (back_dn (Used (l0, pz) n') C I) N).
      * destruct (line_dn _ _ A eq_refl) as [(x & d & El & _)|(c' & x & d & El & _ & Q)]; [discriminate El|]. cbn in El. injection El as <- <-. destruct d as [| | | |[? ?] [ql' ?]| | | | |]; try discriminate Q. cbn in Q. injection Q as _ _ -> _.
        right. right. left. exact (DA_other _ (l0, pz) (ql', qz) n n' (back_up c (Made_at (l0, pz) (ql', qz)) A I) (back_up c (Asked (ql', qz) n) B I) (back_up c (Used (l0, pz) n') C I) N).
    + destruct (One l) as [(l0 & ->)|[(c & l0 & ->)|Q]]; [left|right; left; exists c|destruct (Q _ A eq_refl)]; right; right; left.
      * exact (DA_none _ l0 a z e p n (back_dn (Put l0 a z e) A I) B (back_dn (Made_unasked (l0, a)) C I) (back_dn (Used (l0, p) n) F I)).
      * exact (DA_none _ l0 a z e p n (back_up c (Put l0 a z e) A I) B (back_up c (Made_unasked (l0, a)) C I) (back_up c (Used (l0, p) n) F I)).
    + right. right. exists m, r, q, q'. split; [exact A|]. left. exists q0. auto.
    + right. right. exists m, r, q, q'. split; [exact A|]. right. left. auto.
    + right. right. exists m, r, q, q. split; [exact A|]. right. right. exact B.
  - destruct D as ([l pz] & x & y & A & B & N). destruct (One l) as [(l0 & ->)|[(c & l0 & ->)|Q]]; [left|right; left; exists c|destruct (Q _ A eq_refl)]; right; right; right; exists (l0, pz), x, y; (split; [|split; [|exact N]]);
      solve [exact (back_dn (Then_ false (l0, pz) x) A I)|exact (back_dn (Then_ true (l0, pz) y) B I)|exact (back_up c (Then_ false (l0, pz) x) A I)|exact (back_up c (Then_ true (l0, pz) y) B I)].
Qed.
Theorem clear_back : No_clash_ Dn Up Sent Given -> ~ Desync Deeds.
Proof.
  intros (Cd & Cu & Du & Na) D. destruct (split_ D) as [H|[(c & H)|(m & r & q & q' & P & H)]]; [exact (Bd Cd H)|exact (Bu c (Cu c) H)|].
  destruct (passed_inv _ _ _ P) as (m0 & i & c & p & a & G & A & -> & -> & ->). destruct (Gd _ _ _ _ G A) as (qd & An).
  destruct H as [(q0 & M & B & N)|[(M & O)|M]].
  - destruct (made_up _ _ _ M) as (q1 & -> & M1). destruct (behalf_inv _ _ B) as (c' & q2 & j & a' & S & A' & E & ->). apply up_same in E as [<- <-].
    pose proof (Du _ _ _ _ _ (ClientRequest j) G An (ex_intro _ q1 (conj (Mu _ _ _ M1) S))) as E. injection E as ->. rewrite (dn_place _ _ _ _ Ds _ _ _ A A') in N. now apply N.
  - destruct (made_up _ _ _ M) as (q1 & -> & M1). destruct (own_inv _ O) as (c' & q2 & S & E). apply up_same in E as [<- <-].
    pose proof (Du _ _ _ _ _ ProxyOwn G An (ex_intro _ q1 (conj (Mu _ _ _ M1) S))) as E. discriminate E.
  - exact (Na _ _ _ _ _ G An (Mn _ _ (none_up _ _ M))).
Qed.
Theorem whole_back : Core (Whole_run Dn Up Asked_ Sent Given) -> ~ Desync Deeds.
Proof. intros C. exact (clear_back (proj1 (cross_exact _ _ _ _ _ Ds Us Hd) C)). Qed.
End Back.
Section Exact.
Hypothesis Bd : ~ Desync Ed <-> Core Dn.
Hypothesis Bu : forall c, ~ Desync (Eu c) <-> Core (Up c).
Hypothesis Ma : forall c p q, Up c (Answers p q) <-> Eu c (Made_at p q).
Hypothesis Mn : forall c p, Up c (Stray p) <-> Eu c (Made_unasked p).
Hypothesis Gd : forall m i s a, Given m i s -> Asked_ i a -> exists q, Dn (Answers m q).
Theorem whole_exact : ~ Desync Deeds <-> Core (Whole_run Dn Up Asked_ Sent Given).
Proof.
  split.
  - apply whole_real; [apply Bd|intros c; apply Bu|intros c p q A; left; now apply Ma|intros c p; apply Mn].
  - apply whole_back; [apply Bd|intros c; apply Bu|intros c p q; apply Ma|intros c p; apply Mn|exact Gd].
Qed.
End Exact.
End Via.
