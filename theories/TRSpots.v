(** * SD-2.1-B (file TRSpots): what a response was made for and what it was
      used for, put next to the facts of any connection

    [TRMade3] does this for HTTP/3.  Nothing of it is of HTTP/3 but where
    the facts come from, so here it is once, for lines of any kind.

    Given are the facts [P] and the deeds [E] that a connection has by
    itself, of its messages alone, for which the frozen core and the frozen
    desync are known to be each other's contrary; and, of single octets,
    - [Takes x p n]: the octet was used for request [n];
    - [For_ x p q]: it is of a response that was made for the request at [q];
    - [None_ x p]: it is of one that was made for none.

    - [Parts], [Acts]: the facts and the deeds with these, where every
      octet stands on a line of its own ([inr]);
    - [Strays]: an octet was used for one request and is of a response made
      for another, or for none;
    - [spots_desync]: the frozen desync of all is that of the connection,
      or [Strays]; [spots_core]: and the frozen core of all holds exactly
      where there is none;
    - [strays_facts]: the facts tell whether there is one.

    [TRCommon.Core] and [TRUnits.Desync_u] are as they were frozen. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TRGate TRDesync TRBreach TRUnits.
Set Default Goal Selector "!".

Section Spots.
Context {L X : Type}.
Local Abbreviation line := (L + X)%type.
Definition up_deed (d : deed L) : deed line := let g (m : L * nat) := (@inl L X (fst m), snd m) in match d with
  | Put l a z e => Put (inl l) a z e | Got l a z v => Got (inl l) a z v | Then_ r m x => Then_ r (g m) x | Asked q n => Asked (g q) n
  | Made_at m q => Made_at (g m) (g q) | Made_unasked m => Made_unasked (g m) | Used p n => Used (g p) n
  | Passed m r q => Passed (g m) (g r) (g q) | Behalf q' q => Behalf (g q') (g q) | Own_ask q => Own_ask (g q) end.
(** Deeds that say nothing of what a response was made for. *)
Definition plain (d : deed L) : Prop := match d with Put _ _ _ _ | Got _ _ _ _ | Then_ _ _ _ | Asked _ _ | Used _ _ => True | _ => False end.
Variables (P : @fact nat L -> Prop) (E : deed L -> Prop).
Variables (Takes : X -> nat -> nat -> Prop) (For_ : X -> nat -> L * nat -> Prop) (None_ : X -> nat -> Prop).
Definition Octet_of (x : X) (p : nat) : Prop := (exists q, For_ x p q) \/ None_ x p.
Definition place (q : L * nat) : line * nat := (inl (fst q), snd q).
Inductive Parts : @fact nat line -> Prop :=
| P_wire f : Re inl P f -> Parts f
| P_take x p n : Takes x p n -> Parts (Says (Claim (Some n) (inr x) p (S p) Part false))
| P_for x p q : For_ x p q -> Parts (Answers (inr x, p) (place q))
| P_none x p : None_ x p -> Parts (Stray (inr x, p)).
Inductive Acts : deed line -> Prop :=
| A_wire d : E d -> Acts (up_deed d)
| A_octet x p : Octet_of x p -> Acts (Put (inr x) p (S p) Over)
| A_take x p n : Takes x p n -> Acts (Used (inr x, p) n)
| A_for x p q : For_ x p q -> Acts (Made_at (inr x, p) (place q))
| A_none x p : None_ x p -> Acts (Made_unasked (inr x, p)).

(** What is asked of the connection. *)
Hypothesis Pin : forall f, P f -> match f with Says _ | Exits _ _ => True | _ => False end.
Hypothesis Ein : forall d, E d -> plain d.
Hypothesis Ex : Core P <-> ~ Desync E.
(** A request for which something was made is there, and in one exchange. *)
Hypothesis Qu : forall x p q, For_ x p q -> exists j, E (Asked q j) /\ (forall n, E (Asked q n) -> n = j) /\
  (exists c, P (Says c) /\ c_at c = q /\ Some_unit c /\ c_who c = Some j) /\ forall c n, P (Says c) -> c_at c = q -> c_who c = Some n -> n = j.
Definition Strays : Prop := exists x p n, Takes x p n /\ (None_ x p \/ exists q j, For_ x p q /\ E (Asked q j) /\ j <> n).

Lemma up_put l a z e : Acts (Put l a z e) -> (exists l0, l = inl l0 /\ E (Put l0 a z e)) \/ exists x, l = inr x /\ z = S a.
Proof. intros H. inversion H as [d D Q|x p O| | |]; subst; [destruct d; try discriminate Q; injection Q as <- <- <- <-; eauto|eauto]. Qed.
Lemma up_got l a z v : Acts (Got l a z v) -> exists l0, l = inl l0 /\ E (Got l0 a z v).
Proof. intros H. inversion H as [d D Q| | | |]; subst. destruct d; try discriminate Q. injection Q as <- <- <- <-. eauto. Qed.
Lemma up_then r m x : Acts (Then_ r m x) -> exists m0, m = place m0 /\ E (Then_ r m0 x).
Proof. intros H. inversion H as [d D Q| | | |]; subst. destruct d; try discriminate Q. injection Q as <- <- <-. unfold place. eauto. Qed.
Lemma up_asked q n : Acts (Asked q n) -> exists q0, q = place q0 /\ E (Asked q0 n).
Proof. intros H. inversion H as [d D Q| | | |]; subst. destruct d; try discriminate Q. injection Q as <- <-. unfold place. eauto. Qed.
Lemma up_used m n : Acts (Used m n) -> (exists m0, m = place m0 /\ E (Used m0 n)) \/ exists x p, m = (inr x, p) /\ Takes x p n.
Proof. intros H. inversion H as [d D Q| |x p n0 T| |]; subst; [destruct d; try discriminate Q; injection Q as <- <-; unfold place; eauto|eauto]. Qed.
Lemma up_made m q : Acts (Made_at m q) -> exists x p q0, m = (inr x, p) /\ q = place q0 /\ For_ x p q0.
Proof. intros H. inversion H as [d D Q| | |x p q0 F|]; subst; [destruct d; try discriminate Q; destruct (Ein _ D)|eauto 6]. Qed.
Lemma up_unasked m : Acts (Made_unasked m) -> exists x p, m = (inr x, p) /\ None_ x p.
Proof. intros H. inversion H as [d D Q| | | |x p F]; subst; [destruct d; try discriminate Q; destruct (Ein _ D)|eauto]. Qed.
Lemma up_inner d : Acts d -> match d with Passed _ _ _ | Behalf _ _ | Own_ask _ => False | _ => True end.
Proof. intros H. inversion H as [d0 D Q| | | |]; subst; try exact I. destruct d0; try exact I; destruct (Ein _ D). Qed.
Lemma inl_inj (a b : L) : @inl L X a = inl b -> a = b. Proof. now intros [= ->]. Qed.
Lemma place_one q q' : place q = place q' -> q = q'.
Proof. destruct q, q'. unfold place. cbn. now intros [= -> ->]. Qed.
Lemma message_up : D_message Acts <-> D_message E.
Proof.
  split.
  - intros D. destruct D as [l a z e a' z' v O G M|l a z e a' z' v O G M1 M2|l a z e z' O G M|l a z z' v O G M|l a z z' O G M]; apply up_got in G as (l0 & -> & G); (apply up_put in O as [(l1 & Q & O)|(x & Q & _)]; [injection Q as <-|discriminate Q]).
    + exact (DM_inside _ _ _ _ _ _ _ _ O G M).
    + exact (DM_across _ _ _ _ _ _ _ _ O G M1 M2).
    + exact (DM_short _ _ _ _ _ _ O G M).
    + exact (DM_long _ _ _ _ _ _ O G M).
    + exact (DM_cut _ _ _ _ _ O G M).
  - intros D. destruct D as [l a z e a' z' v O G M|l a z e a' z' v O G M1 M2|l a z e z' O G M|l a z z' v O G M|l a z z' O G M]; apply A_wire in O, G; cbn in O, G.
    + exact (DM_inside _ _ _ _ _ _ _ _ O G M).
    + exact (DM_across _ _ _ _ _ _ _ _ O G M1 M2).
    + exact (DM_short _ _ _ _ _ _ O G M).
    + exact (DM_long _ _ _ _ _ _ O G M).
    + exact (DM_cut _ _ _ _ _ O G M).
Qed.
Lemma state_up : D_state Acts <-> D_state E.
Proof.
  split.
  - intros (m & x & y & A & B & N). apply up_then in A as (m0 & -> & A). apply up_then in B as (m1 & Q & B). apply place_one in Q as <-. now exists m0, x, y.
  - intros (m & x & y & A & B & N). exists (place m), x, y. split; [exact (A_wire _ A)|]. split; [exact (A_wire _ B)|exact N].
Qed.
Lemma wire_only : Desync E <-> D_message E \/ D_state E.
Proof.
  clear P Pin Ex Qu. unfold Desync. split; [|tauto]. intros [D|[D|[D|D]]]; auto; exfalso.
  - destruct D as (l & a & z & e & p & q & n & n' & _ & _ & M & _). exact (Ein _ M).
  - destruct D as [m q n n' M _ _ _|l a z e p n _ _ M _|m r q q' q0 M _ _ _|m r q q' M _ _|m r q M _]; exact (Ein _ M).
Qed.
Lemma strays_out : Strays -> D_attribution Acts.
Proof.
  intros (x & p & n & T & [N|(q & j & F & A & Ne)]).
  - refine (DA_none _ (inr x) p (S p) Over p n (A_octet _ _ (or_intror N)) _ (A_none _ _ N) (A_take _ _ _ T)). lia.
  - exact (DA_other _ _ _ _ _ (A_for _ _ _ F) (A_wire _ A) (A_take _ _ _ T) Ne).
Qed.
Lemma strays_in : D_consumption Acts \/ D_attribution Acts -> Strays.
Proof.
  intros [(l & a & z & e & p & q & n & n' & O & Lp & M & A & U & N)|[m q n n' M A U N|l a z e p n O Lp M U|m r q q' q0 Q|m r q q' Q|m r q Q]]; try (destruct (up_inner _ Q)).
  - apply up_made in M as (x & p0 & q0 & Q & -> & F). injection Q as -> ->. apply up_put in O as [(l0 & Q & _)|(x' & _ & ->)]; [discriminate Q|]. assert (p = p0) as -> by lia.
    apply up_used in U as [(m0 & Q & _)|(x1 & p1 & Q & T)]; [discriminate Q|]. injection Q as <- <-. apply up_asked in A as (q1 & Q & A). apply place_one in Q as <-. exists x, p0, n'. eauto 7.
  - apply up_made in M as (x & p0 & q0 & -> & -> & F). apply up_used in U as [(m0 & Q & _)|(x1 & p1 & Q & T)]; [discriminate Q|]. injection Q as <- <-. apply up_asked in A as (q1 & Q & A). apply place_one in Q as <-. exists x, p0, n'. eauto 7.
  - apply up_unasked in M as (x & p0 & Q & F). injection Q as -> ->. apply up_put in O as [(l0 & Q & _)|(x' & _ & ->)]; [discriminate Q|]. assert (p = p0) as -> by lia.
    apply up_used in U as [(m0 & Q & _)|(x1 & p1 & Q & T)]; [discriminate Q|]. injection Q as <- <-. exists x, p0, n. auto.
Qed.
Theorem acts_desync : Desync Acts <-> Desync E \/ Strays.
Proof.
  rewrite wire_only. unfold Desync. rewrite message_up, state_up. pose proof strays_in. pose proof strays_out. clear P Pin Ex Qu. tauto.
Qed.

Lemma parts_says c : Parts (Says c) -> (exists c0, c = re_claim inl c0 /\ P (Says c0)) \/ exists x p n, c = Claim (Some n) (inr x) p (S p) Part false /\ Takes x p n.
Proof. intros H. inversion H as [f F|x p n T| |]; subst; [left; now apply re_says_ in F|right; eauto 6]. Qed.
Lemma parts_answers m q : Parts (Answers m q) -> exists x p q0, m = (inr x, p) /\ q = place q0 /\ For_ x p q0.
Proof. intros H. inversion H as [f F| |x p q0 F|]; subst; [apply re_answers_ in F as (? & ? & _ & _ & F); destruct (Pin _ F)|eauto 6]. Qed.
Lemma parts_stray m : Parts (Stray m) -> exists x p, m = (inr x, p) /\ None_ x p.
Proof. intros H. inversion H as [f F| | |x p F]; subst; [apply re_stray_ in F as (? & _ & F); destruct (Pin _ F)|eauto]. Qed.
Lemma parts_inner f : Parts f -> match f with Relays _ _ | Own _ => False | _ => True end.
Proof.
  intros H. inversion H as [f0 F| | |]; subst; try exact I. destruct f as [c|m q|m r|m|m|m b]; try exact I.
  - apply re_relays_ in F as (? & ? & _ & _ & F). exact (Pin _ F).
  - apply re_own_ in F as (? & _ & F). exact (Pin _ F).
Qed.
Lemma at_up (c : @claim nat L) (q : L * nat) : c_at (re_claim (@inl L X) c) = place q -> c_at c = q.
Proof. rewrite re_spot. intros H. apply place_one. exact H. Qed.
Lemma parts_out : Core Parts -> ~ Desync Acts.
Proof.
  rewrite acts_desync. intros C [D|(x & p & n & T & [N|(q & j & F & A & Ne)])].
    + apply (proj1 Ex); [|exact D]. apply (re_core (@inl L X) inl_inj). exact (core_less _ _ P_wire C).
    + pose proof (k_stray _ C _ _ (P_none _ _ N) (P_take _ _ _ T) eq_refl ltac:(unfold Some_unit; cbn; lia)) as Q. discriminate Q.
    + destruct (Qu _ _ _ F) as (j0 & _ & One & (c & Pc & At & Su & Wh) & _). apply One in A as ->. apply Ne. symmetry.
      refine (k_answer _ C _ _ _ (re_claim inl c) n j0 (P_for _ _ _ F) (P_take _ _ _ T) (P_wire _ (R_says inl _ _ Pc)) eq_refl _ _ Su eq_refl Wh); [now rewrite re_spot, At|unfold Some_unit; cbn; lia].
Qed.
(** An octet that was used for two requests is a desync of its own. *)
Lemma parts_in : (forall x p n n', Takes x p n -> Takes x p n' -> n = n' \/ Desync E \/ Strays) -> ~ Desync Acts -> Core Parts.
Proof.
  intros Cl. rewrite acts_desync.
  - intros No. assert (Cw : Core (Re (@inl L X) P)) by (apply (re_core (@inl L X) inl_inj), Ex; tauto). constructor.
    + intros c d A B M. destruct (parts_says _ A) as [(c0 & -> & A0)|(x & p & n & -> & T)], (parts_says _ B) as [(d0 & -> & B0)|(x' & p' & n' & -> & T')]; destruct M as [Li M]; try discriminate Li.
      * exact (k_line _ Cw _ _ (R_says inl _ _ A0) (R_says inl _ _ B0) (conj Li M)).
      * cbn in Li, M. injection Li as <-. assert (p' = p) as -> by lia. destruct (Cl _ _ _ _ T T') as [<-|D]; [|now destruct No]. repeat split; auto; cbn; discriminate || congruence.
    + intros m q c d a b A Hc Hd Ec Ed Sc Sd Wc Wd. apply parts_answers in A as (x & p & q0 & -> & -> & F). destruct (parts_says _ Hc) as [(c0 & -> & _)|(x' & p' & n & -> & T)]; [discriminate Ec|]. unfold c_at in Ec. cbn in Ec, Wc. injection Ec as -> ->. injection Wc as ->.
      destruct (parts_says _ Hd) as [(d0 & -> & D0)|(x' & p' & n & -> & _)]; [|discriminate Ed]. destruct (Qu _ _ _ F) as (j & Aj & _ & _ & One). rewrite (One _ _ D0 (at_up _ _ Ed) Wd).
      destruct (Nat.eq_dec j a) as [Q|Q]; [auto|]. destruct No. right. exists x, p, a. eauto 7.
    + intros m q r _ H. destruct (parts_inner _ H).
    + intros m c A Hc Ec Sc. apply parts_stray in A as (x & p & -> & F). destruct (parts_says _ Hc) as [(c0 & -> & _)|(x' & p' & n & -> & T)]; [discriminate Ec|]. unfold c_at in Ec. cbn in Ec. injection Ec as -> ->. destruct No. right. exists x, p, n. auto.
    + intros m b b' H H'. assert (Xi : forall m b, Parts (Exits m b) -> Re (@inl L X) P (Exits m b)) by (intros m0 b0 J; now inversion J). exact (k_out _ Cw _ _ _ (Xi _ _ H) (Xi _ _ H')).
Qed.

(** ** With the units that were in no message *)
Variables (Took : L -> nat -> nat -> Prop) (Unsent : L -> nat -> Prop).
Hypothesis One : forall l p n n', Took l p n -> Took l p n' -> n = n'.
Definition Took_up (l : line) (p n : nat) : Prop := match l with inl l => Took l p n | inr _ => False end.
Definition Unsent_up (l : line) (p : nat) : Prop := match l with inl l => Unsent l p | inr _ => False end.
Definition Spot_facts : @fact nat (line + line) -> Prop := With_units Parts Took_up Unsent_up.
Definition Spot_desync : Prop := Desync_u Acts Took_up Unsent_up.
Lemma took_up_one l p n n' : Took_up l p n -> Took_up l p n' -> n = n'.
Proof. destruct l; cbn; [apply One|intros []]. Qed.
Theorem spots_desync : Spot_desync <-> Desync_u E Took Unsent \/ Strays.
Proof.
  unfold Spot_desync. rewrite !desync_u_is, acts_desync. assert (Q : D_unsourced Took_up Unsent_up <-> D_unsourced Took Unsent); [|clear P Pin Ex Qu; tauto].
  split; [intros ([l|l] & p & n & A & B); [now exists l, p, n|destruct A]|intros (l & p & n & A & B); now exists (inl l), p, n].
Qed.
Theorem spots_core : (~ D_unsourced Took Unsent -> forall x p n n', Takes x p n -> Takes x p n' -> n = n' \/ Desync E \/ Strays) -> (Core Spot_facts <-> ~ Spot_desync).
Proof.
  intros Cl. unfold Spot_desync. split.
  - intros C D. apply desync_u_is in D as [D|D].
    + refine (parts_out _ D). apply (re_core inl left_inj). exact (core_less _ _ (U_old _ _ _) C).
    + exact (breach_out _ (proj2 (units_breach _ _ _ took_up_one) (or_intror D)) C).
  - intros N. assert (Nu : ~ D_unsourced Took Unsent) by (intros (l & p & n & A & B); apply N, desync_u_is; right; now exists (inl l), p, n).
    refine (proj2 (units_core _ _ _ _ took_up_one _) N). split; [exact parts_out|exact (parts_in (Cl Nu))].
Qed.
(** The facts alone tell whether there is a stray. *)
Theorem strays_facts : Strays <-> exists x p n, Spot_facts (Says (re_claim inl (Claim (Some n) (inr x) p (S p) Part false))) /\
  (Spot_facts (Stray (inl (inr x), p)) \/ exists c j, Spot_facts (Answers (inl (inr x), p) (c_at c)) /\ Spot_facts (Says c) /\ Some_unit c /\ c_who c = Some j /\ j <> n).
Proof.
  split.
  - intros (x & p & n & T & H). exists x, p, n. split; [exact (U_old _ _ _ _ (R_says inl _ _ (P_take _ _ _ T)))|]. destruct H as [N|(q & j & F & A & Ne)]; [left; exact (U_old _ _ _ _ (R_stray inl _ _ (P_none _ _ N)))|right].
    destruct (Qu _ _ _ F) as (j0 & _ & Q & (c & Pc & At & Su & Wh) & _). apply Q in A as ->. exists (re_claim inl (re_claim inl c)), j0. rewrite !re_spot, At.
    split; [exact (U_old _ _ _ _ (R_answers inl _ _ _ (P_for _ _ _ F)))|]. split; [exact (U_old _ _ _ _ (R_says inl _ _ (P_wire _ (R_says inl _ _ Pc))))|auto].
  - intros (x & p & n & A & H). exists x, p, n. split.
    { apply wu_says in A as [(c & Q & A)|(l & p' & n' & Q & _)]; [|discriminate Q]. apply parts_says in A as [(c0 & -> & _)|(x' & p' & n' & -> & T)]; [discriminate Q|]. injection Q as -> -> ->. exact T. }
    destruct H as [B|(c & j & B & C & Su & Wh & Ne)]; [left|right].
    + apply wu_stray in B as [B|(l & p' & Q & _)]; [|discriminate Q]. apply re_stray_ in B as ([l p'] & Q & B). apply parts_stray in B as (x' & q & Q' & F). injection Q' as -> ->. cbn in Q. injection Q as -> ->. exact F.
    + apply wu_answers in B. apply re_answers_ in B as ([l p'] & q & Q & Q1 & B). apply parts_answers in B as (x' & p1 & q0 & Q' & -> & F). injection Q' as -> ->. cbn in Q. injection Q as -> ->.
      destruct (Qu _ _ _ F) as (j0 & A0 & _ & _ & K). exists q0, j. split; [exact F|]. split; [|exact Ne].
      apply wu_says in C as [(c1 & -> & C)|(l & p2 & n2 & -> & _)]; [|discriminate Q1]. rewrite re_spot in Q1. apply (re_same inl left_inj) in Q1. apply parts_says in C as [(c0 & -> & C)|(x2 & p2 & n2 & -> & _)]; [|discriminate Q1].
      now rewrite (K _ _ C (at_up _ _ Q1) Wh).
Qed.
End Spots.
