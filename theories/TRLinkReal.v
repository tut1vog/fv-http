(** * SD-2.1 (file TRLinkReal): the real source and the source on record

    SD 2.1 judges the sources that are on record.  Here a program's own are
    set beside them ([real]) and it is said what has to be shown of the two,
    so that what is found of the record holds of the program.  Nothing is
    added to the definitions of SD 2.1.

    - [Registers]: of what was made for which request, what was sent for
      which, and what is used for which, the record is exact, as it is of
      the messages.  Of what an octet was taken from it may say more than
      was so, and never less.  And it says something of each: that an octet
      was taken from nothing is one thing, that it is not known another
      ([On_record]);
    - [registered_safe]: no desync on record, then none in fact;
      [registered_source]: and whatever an octet that is used was really
      taken from was made for a request sent for that very one;
    - [relay_more]: the reason: more of any of these facts, and a desync
      stays.  [no_room]: for a relation with one value for each thing the
      record cannot say more without being wrong, so that only the takings
      leave room;
    - [registered_back]: the other way a desync on record is one in fact, or
      it is a taking that is named; if that one was real, so is the desync;
    - [registers_via]: a model between the program and the record;
      [registers_more]: from step to step;
    - [nine_registers]: for any two versions, on the very same connections,
      each clause is needed or shows: a record that is right; one that says
      too much, with a desync that is not there; one that says of an octet
      that it was taken from nothing, and one that this is not known, where
      it was taken from a wrong one, and no desync is found. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require QABound QARead HFMultiEx HFExpectConnEx.
From FvHttp Require Import TRCommon TROrigin TRGate TRDesync TRDesyncVia TRUnits TRSpots TRRelay TRLink TRLinkEx TRLinks TRLinkNine.
Import ListNotations.
Set Default Goal Selector "!".

(** ** More of the facts *)
Record Within {L X} (r s : side L X) : Prop := {
  wi_facts : forall f, s_facts r f -> s_facts s f; wi_deeds : forall e, s_deeds r e -> s_deeds s e;
  wi_takes : forall x p n, s_takes r x p n -> s_takes s x p n; wi_for : forall x p q, s_for r x p q -> s_for s x p q; wi_none : forall x p, s_none r x p -> s_none s x p;
  wi_took : forall l p n, s_took r l p n -> s_took s l p n; wi_unsent : forall l p, s_unsent r l p -> s_unsent s l p }.
Definition Same_side {L X} (r s : side L X) : Prop := Within r s /\ Within s r.
Lemma within_same {L X} (s : side L X) : Within s s.
Proof. now constructor. Qed.
Lemma within_trans {L X} (r s w : side L X) : Within r s -> Within s w -> Within r w.
Proof. intros [] []. constructor; auto. Qed.
Lemma same_refl {L X} (s : side L X) : Same_side s s.
Proof. split; apply within_same. Qed.
Lemma same_trans {L X} (r s w : side L X) : Same_side r s -> Same_side s w -> Same_side r w.
Proof. intros [A B] [C D]. split; eapply within_trans; eassumption. Qed.
Lemma acts_within {L X} (r s : side L X) : Within r s -> forall e, Acts_of r e -> Acts_of s e.
Proof. intros [F D T Fo N _ _] e H. unfold Acts_of in *. destruct H as [e H|x p H|x p n H|x p q H|x p H]; [apply A_wire|apply A_octet; destruct H as [[q H]|H]; [left; exists q|right]|apply A_take|apply A_for|apply A_none]; auto. Qed.
Section More.
Context {Ld Xd Lu Xu : Type}.
Variables (d d' : side Ld Xd) (u u' : nat -> side Lu Xu) (snt snt' : nat -> nat -> Origin nat -> Prop) (drew drew' : Xd -> nat -> nat -> Xu -> nat -> Prop).
Hypotheses (Wd : Within d d') (Wu : forall c, Within (u c) (u' c)) (Ws : forall c j o, snt c j o -> snt' c j o) (Wt : forall x p c y p', drew x p c y p' -> drew' x p c y p').
Theorem relay_more : Relay_desync d u snt drew -> Relay_desync d' u' snt' drew'.
Proof.
  unfold Relay_desync. rewrite !desync_u_is. intros [D|(l & p & n & T & U)].
  - left. refine (desync_more _ _ _ D). intros e H. destruct H as [e H|c e H|m i c p a (x & p0 & q & c' & y & p' & E & F & A & Dr & S) (q0 & E0 & A0)|c q i a (q0 & j & E & A & S) (q1 & E1 & A1)|c q (q0 & j & E & A & S)].
    + apply V_down. now apply (acts_within _ _ Wd).
    + apply V_up. now apply (acts_within _ _ (Wu _)).
    + apply V_passed with i; [exists x, p0, q, c', y, p'|exists q0]; repeat split; auto; [now apply (wi_for _ _ Wd)|now apply (wi_deeds _ _ Wd)|now apply (wi_deeds _ _ Wd)].
    + apply V_behalf with i; [exists q0, j|exists q1]; repeat split; auto; [now apply (wi_deeds _ _ (Wu _))|now apply (wi_deeds _ _ Wd)].
    + apply V_own. exists q0, j. repeat split; auto. now apply (wi_deeds _ _ (Wu _)).
  - right. exists l, p, n. destruct l as [[c|] [[x|x]|[x|x]]]; cbn in *; try tauto; destruct T as [E T]; (split; [split; [exact E|]|]).
    + now apply (wi_took _ _ (Wu c)).
    + now apply (wi_unsent _ _ (Wu c)).
    + now apply (wi_took _ _ Wd).
    + now apply (wi_unsent _ _ Wd).
Qed.
End More.
(** Where the record has one value for each thing, and there is a real one
    for whatever is on record, to say no less is to say the same. *)
Lemma no_room {A B} (R S : A -> B -> Prop) : (forall a b, R a b -> S a b) -> (forall a b b', S a b -> S a b' -> b = b') -> (forall a b, S a b -> exists b', R a b') -> forall a b, R a b <-> S a b.
Proof. intros I F T a b. split; [apply I|]. intros H. destruct (T _ _ H) as (b' & H'). now rewrite (F _ _ _ H (I _ _ H')). Qed.

(** ** The program beside the record *)
Section Real.
Variables (a b : engine).
Hypothesis La : Lawful a.
Hypothesis Lb : Lawful b.
Local Abbreviation jev := (jev a b).
Local Abbreviation D t := (g_side a (dn a b t)).
Local Abbreviation U t c := (g_side b (ups a b c t)).
(** What is so of a program's execution, in the terms of the sides: to be
    given from its own states, without the record. *)
Record real := Real {
  r_dn : side (g_L a) (g_X a); r_up : nat -> side (g_L b) (g_X b);
  r_sent : nat -> nat -> Origin nat -> Prop;               (* what an upstream request was sent for *)
  r_took : g_X a -> nat -> nat -> g_X b -> nat -> Prop }.   (* what an octet's value was taken from *)
Definition Real_desync (r : real) : Prop := Relay_desync (r_dn r) (r_up r) (r_sent r) (r_took r).
Record Registers (t : list jev) (r : real) : Prop := {
  rg_dn : Same_side (r_dn r) (D t); rg_up : forall c, Same_side (r_up r c) (U t c);
  rg_sent : forall c j o, r_sent r c j o <-> snt_ a b t c j o;
  rg_known : On_record a b t;
  rg_took : forall x p c y p', r_took r x p c y p' -> drew_ a b t x p c y p' }.
Section Of.
Variables (t : list jev) (r : real).
Hypothesis G : Registers t r.
Theorem registered_safe : ~ Link_desync a b t -> ~ Real_desync r.
Proof. intros N H. apply N. refine (relay_more _ _ _ _ _ _ _ _ (proj1 (rg_dn _ _ G)) (fun c => proj1 (rg_up _ _ G c)) (fun c j o => proj1 (rg_sent _ _ G c j o)) (rg_took _ _ G) H). Qed.
(** On record as taken from nothing: then it was taken from nothing. *)
Theorem registered_own x p : JRun a b t -> Rec_of a b t x p (Some []) -> forall c y p', ~ r_took r x p c y p'.
Proof. intros R E c y p' T. destruct (rg_took _ _ G _ _ _ _ _ T) as (l & E' & I). pose proof (rec_one _ _ La _ _ _ _ _ R E E') as [= <-]. exact I. Qed.
Hypothesis R : JRun a b t.
Hypothesis Gd : Goods a b t.
Theorem registered_source x p n : ~ Link_desync a b t -> s_takes (r_dn r) x p n -> (exists l, Rec_of a b t x p (Some l)) /\
  forall c y p', r_took r x p c y p' -> exists q' j, s_for (r_up r c) y p' q' /\ s_deeds (r_up r c) (Asked q' j) /\ r_sent r c j (ClientRequest n).
Proof.
  intros N T. apply (wi_takes _ _ (proj1 (rg_dn _ _ G))) in T. destruct (link_source _ _ La Lb _ R Gd _ _ _ (rg_known _ _ G) N T) as (l & E & H). split; [now exists l|]. intros c y p' Tk.
  destruct (rg_took _ _ G _ _ _ _ _ Tk) as (l' & E' & I). pose proof (rec_one _ _ La _ _ _ _ _ R E E') as [= <-]. destruct (H _ _ _ I) as (q' & j & F & A & S). exists q', j. split; [exact (wi_for _ _ (proj2 (rg_up _ _ G c)) _ _ _ F)|]. split; [exact (wi_deeds _ _ (proj2 (rg_up _ _ G c)) _ A)|now apply (rg_sent _ _ G)].
Qed.
(** ** From the record to the program *)
Theorem registered_back : Link_desync a b t -> Real_desync r \/ exists x p c y p', drew_ a b t x p c y p' /\ (r_took r x p c y p' -> Real_desync r).
Proof.
  intros H. pose proof (relay_is _ _ (snt_ a b t) (fair_dn _ _ La _ R Gd) (fair_up _ _ Lb _ R Gd) (fun c q j i => sent_for_asked _ _ La t c q j i R)) as Is.
  assert (Bk : forall w : g_X a -> nat -> nat -> g_X b -> nat -> Prop, (forall x p c y p', w x p c y p' -> r_took r x p c y p') -> Relay_desync (D t) (fun c => U t c) (snt_ a b t) w -> Real_desync r).
  { intros w W. exact (relay_more _ _ _ _ _ _ _ _ (proj2 (rg_dn _ _ G)) (fun c => proj2 (rg_up _ _ G c)) (fun c j o => proj2 (rg_sent _ _ G c j o)) W). }
  apply Is in H as [H|[H|(x & p & q & i & c & y & p' & F & A & Dr & H)]]; [left; apply (Bk (r_took r)); [auto|apply Is; auto]|left; apply (Bk (r_took r)); [auto|apply Is; auto]|right].
  exists x, p, c, y, p'. split; [exact Dr|]. intros T. apply (Bk (r_took r)); [auto|]. apply Is. right. right. exists x, p, q, i, c, y, p'. auto.
Qed.
End Of.

(** ** A model between the two, and step after step *)
Theorem registers_via t r m : Registers t m -> Same_side (r_dn r) (r_dn m) -> (forall c, Same_side (r_up r c) (r_up m c)) -> (forall c j o, r_sent r c j o <-> r_sent m c j o) -> (forall x p c y p', r_took r x p c y p' -> r_took m x p c y p') -> Registers t r.
Proof.
  intros [A B C K T] A' B' C' T'. constructor; [exact (same_trans _ _ _ A' A)|intros c; exact (same_trans _ _ _ (B' c) (B c))|intros c j o; rewrite C'; apply C|exact K|auto].
Qed.
(** What was covered stays so: at each step only what is new has to be. *)
Theorem registers_more t t' r r' : Registers t r -> Same_side (r_dn r') (D (t ++ t')) -> (forall c, Same_side (r_up r' c) (U (t ++ t') c)) -> (forall c j o, r_sent r' c j o <-> snt_ a b (t ++ t') c j o) -> On_record a b (t ++ t') ->
  (forall x p c y p', r_took r' x p c y p' -> r_took r x p c y p' \/ drew_ a b (t ++ t') x p c y p') -> Registers (t ++ t') r'.
Proof. intros G A B C K T. constructor; auto. intros x p c y p' H. destruct (T _ _ _ _ _ H) as [H'|H']; [apply drew_more; exact (rg_took _ _ G _ _ _ _ _ H')|exact H']. Qed.
End Real.
Arguments Real {a b}. Arguments r_dn {a b}. Arguments r_up {a b}. Arguments r_sent {a b}. Arguments r_took {a b}.

(** ** Each clause *)
Section Wit.
Variables (a b : engine).
Hypothesis La : Lawful a.
Hypothesis Lb : Lawful b.
Variables (A : Sample a) (B : Sample b).
Hypothesis same_dec : forall x : g_X a, {x = z_x A} + {x <> z_x A}.
Local Abbreviation up_ := (whole B (z_use0 B)).
Local Abbreviation u0 := (z_use0 A).
Local Abbreviation tale_ ds := (tale a b A B ds up_ u0).
(** The program with the connections of [t], and takings of its own. *)
Definition with_takings (t : list (jev a b)) (w : g_X a -> nat -> nat -> g_X b -> nat -> Prop) : real a b := Real (g_side a (dn a b t)) (fun c => g_side b (ups a b c t)) (snt_ a b t) w.
Definition ds_both : g_X a -> nat -> option (list (nat * (g_X b * nat))) := fun _ _ => Some [(0, (z_x B, z_p B)); (1, (z_x B, z_p B))].
Definition took_right (x : g_X a) (p c : nat) (y : g_X b) (p' : nat) : Prop := Is_made (g_side a (whole A u0)) x p /\ c = (if z_own A x p then 0 else 1) /\ y = z_x B /\ p' = z_p B.
Definition took_wrong (x : g_X a) (p c : nat) (y : g_X b) (p' : nat) : Prop := x = z_x A /\ p = z_p A /\ c = 1 /\ y = z_x B /\ p' = z_p B.
Lemma well_both : well a b B ds_both.
Proof. intros x p l c y p' [= <-] [[= <- <- <-]|[[= <- <- <-]|[]]]; auto. Qed.
Let Good := whole_good b B.
Let U0 : u0 = z_use0 A \/ u0 = z_use1 A := or_introl eq_refl.
Lemma real_is ds w : well a b B ds -> (Real_desync a b (with_takings (tale_ ds) w) <-> Misdrawn (g_side a (dn a b (tale_ ds))) (fun c => g_side b (ups a b c (tale_ ds))) (snt_ a b (tale_ ds)) w).
Proof.
  intros W. pose proof (tale_run _ _ La Lb A B ds up_ u0 Good U0 W) as R. pose proof (tale_good _ _ Lb A B ds up_ u0 Good U0) as G. unfold Real_desync, with_takings. cbn [r_dn r_up r_sent r_took].
  rewrite (relay_is _ _ _ (fair_dn _ _ La _ R G) (fair_up _ _ Lb _ R G) (fun c q j i => sent_for_asked _ _ La _ c q j i R)). split; [|auto]. intros [H|[(c & H)|H]]; [|destruct (ups_quiet _ _ Lb A B ds up_ u0 Good c H)|exact H]. rewrite tale_dn in H. destruct (z_quiet _ A H).
Qed.
Lemma right_real ds : well a b B ds -> ~ Real_desync a b (with_takings (tale_ ds) took_right).
Proof.
  intros W. rewrite (real_is _ _ W). intros (x & p & q & i & c & y & p' & F & Aq & (_ & -> & -> & ->) & H). rewrite tale_dn in F, Aq. pose proof (proj1 (proj2 (proj2 (z_run _ A _ U0))) _ _ _ _ F Aq) as Ei.
  cbn beta in H. assert (Ew : ups a b (if z_own A x p then 0 else 1) (tale_ ds) = up_) by (rewrite tale_up; now destruct (z_own A x p)). rewrite Ew in H. destruct (z_run _ B _ (or_introl eq_refl)) as (_ & _ & Fb & Nb & _).
  destruct H as [Z|(q' & j & o & F' & A' & S & Ne)]; [exact (Nb _ _ Z)|]. pose proof (Fb _ _ _ _ F' A') as Ej. rewrite (proj1 (proj2 (z_two _ B))) in Ej. subst j. apply Ne. apply (by_sent _ _ _ _ _ _ _ _ (tale_by _ _ _ _ _ _ _)) in S. injection S as ->. subst i. rewrite Nat.eqb_refl. now destruct (z_own A x p).
Qed.
Lemma wrong_real ds : well a b B ds -> Real_desync a b (with_takings (tale_ ds) took_wrong).
Proof.
  intros W. apply (real_is _ _ W). destruct (target _ _ La A B ds up_ u0 U0 _ (or_introl eq_refl)) as (q & F & Aq & _). destruct (source _ _ Lb A B 1) as (q' & F' & A' & O).
  exists (z_x A), (z_p A), q, (z_0 A), 1, (z_x B), (z_p B). split; [exact F|]. split; [exact Aq|]. split; [now repeat split|]. right. exists q', (z_0 B), (ClientRequest (z_1 A)). cbn beta. rewrite tale_up. split; [exact F'|]. split; [exact A'|].
  split; [|intros [= X]; exact (proj2 (proj2 (z_asked _ A)) (eq_sym X))]. apply (tale_sent _ _ La Lb A B _ _ _ Good U0 W); [rewrite tale_up; now exists q'|exact (eq_sym O)].
Qed.
Lemma registers_by ds w : (forall x p, ds x p <> None) -> (forall x p c y p', w x p c y p' -> drew_ a b (tale_ ds) x p c y p') -> Registers a b (tale_ ds) (with_takings (tale_ ds) w).
Proof. intros K H. constructor; [apply same_refl|intros c; apply same_refl|now intros|now apply recorded|exact H]. Qed.
Lemma right_registers : Registers a b (tale_ (ds_right a b A B)) (with_takings (tale_ (ds_right a b A B)) took_right).
Proof. apply registers_by; [discriminate|]. intros x p c y p' (M & -> & -> & ->). exact (tale_draws _ _ La Lb A B _ _ _ Good U0 (proj1 (well_all _ _ A B same_dec)) _ _ _ _ M eq_refl (or_introl eq_refl)). Qed.
Lemma both_registers : Registers a b (tale_ ds_both) (with_takings (tale_ ds_both) took_right).
Proof. apply registers_by; [discriminate|]. intros x p c y p' (M & -> & -> & ->). refine (tale_draws _ _ La Lb A B _ _ _ Good U0 well_both _ _ _ _ M eq_refl _). destruct (z_own A x p); cbn; auto. Qed.
Lemma both_desync : Link_desync a b (tale_ ds_both).
Proof.
  unfold Link_desync. refine (relay_more _ _ _ _ _ _ _ _ (within_same _) (fun c => within_same _) (fun c j o H => H) _ (wrong_real _ well_both)). intros x p c y p' (-> & -> & -> & -> & ->).
  destruct (target _ _ La A B ds_both up_ u0 U0 _ (or_introl eq_refl)) as (_ & _ & _ & M). exact (tale_draws _ _ La Lb A B _ _ _ Good U0 well_both _ _ _ _ M eq_refl (or_intror (or_introl eq_refl))).
Qed.
End Wit.

(** For any two of the versions, and on connections that are the same in
    all four records ([Same_seen], [TRLinkNine]): *)
Import HFMultiEx HFExpectConnEx.
Local Abbreviation E_ := (engine_of (QARead.std px) cl2 px).
Local Abbreviation law := (lawful_of (QARead.std px) cl2 px (QABound.solid_std px)).
Theorem nine_registers vd vu : exists (right_ wide_ none_ unknown_ : list (jev (E_ vd) (E_ vu))) (fine wrong : g_X (E_ vd) -> nat -> nat -> g_X (E_ vu) -> nat -> Prop),
  let real_ t w := with_takings (E_ vd) (E_ vu) t w in
  (Nine _ _ right_ /\ Registers _ _ right_ (real_ right_ fine) /\ ~ Link_desync _ _ right_ /\ ~ Real_desync _ _ (real_ right_ fine) /\ exists x p c y p', fine x p c y p') /\
  (Nine _ _ wide_ /\ Registers _ _ wide_ (real_ wide_ fine) /\ Link_desync _ _ wide_ /\ ~ Real_desync _ _ (real_ wide_ fine)) /\
  (Nine _ _ none_ /\ On_record _ _ none_ /\ ~ Link_desync _ _ none_ /\ Real_desync _ _ (real_ none_ wrong)) /\
  (Nine _ _ unknown_ /\ ~ On_record _ _ unknown_ /\ ~ Link_desync _ _ unknown_ /\ Real_desync _ _ (real_ unknown_ wrong)) /\
  Same_seen _ _ wide_ right_ /\ Same_seen _ _ none_ right_ /\ Same_seen _ _ unknown_ right_.
Proof.
  set (A := sample_of vd). set (B := sample_of vu). pose proof (law vd) as La. pose proof (law vu) as Lb. pose proof (lane_dec vd) as Dec.
  assert (Nn : forall t up0 u, Told _ _ A B t up0 u -> Nine vd vu t) by (intros t up0 u (R & G & _ & _ & D & U); split; [exact R|]; split; [exact G|]; split; [exact D|exact U]).
  assert (Sm : forall t t' up0 u, Told _ _ A B t up0 u -> Told _ _ A B t' up0 u -> Same_seen vd vu t t') by (intros t t' up0 u (_ & _ & E & F & _) (_ & _ & E' & F' & _); split; [now rewrite E, E'|intros c; now rewrite F, F']).
  destruct (right_fine _ _ La Lb A B Dec) as (T1 & _ & N1 & _). pose proof (told _ _ La Lb A B (ds_both _ _ B) _ _ (whole_good _ B) (or_introl eq_refl) (well_both _ _ B)) as T2.
  destruct (own_fine _ _ La Lb A B Dec) as (T3 & O3 & N3 & _). destruct (unknown_quiet _ _ La Lb A B Dec) as (T4 & N4 & _ & R4 & _). pose proof (well_all _ _ A B Dec) as (W1 & _ & _ & W3 & W4).
  exists (tale _ _ A B (ds_right _ _ A B) (whole B (z_use0 B)) (z_use0 A)), (tale _ _ A B (ds_both _ _ B) (whole B (z_use0 B)) (z_use0 A)), (tale _ _ A B (ds_own _ _) (whole B (z_use0 B)) (z_use0 A)), (tale _ _ A B (ds_none _ _) (whole B (z_use0 B)) (z_use0 A)), (took_right _ _ A B), (took_wrong _ _ A B). cbn zeta.
  split; [split; [exact (Nn _ _ _ T1)|]; split; [exact (right_registers _ _ La Lb A B Dec)|]; split; [exact N1|]; split; [exact (right_real _ _ La Lb A B _ W1)|]|].
  { destruct (target _ _ La A B (ds_right _ _ A B) (whole B (z_use0 B)) (z_use0 A) (or_introl eq_refl) _ (or_introl eq_refl)) as (_ & _ & _ & M). exists (z_x A), (z_p A). do 3 eexists. split; [exact M|]. split; [reflexivity|]. split; reflexivity. }
  split; [split; [exact (Nn _ _ _ T2)|]; split; [exact (both_registers _ _ La Lb A B)|]; split; [exact (both_desync _ _ La Lb A B)|exact (right_real _ _ La Lb A B _ (well_both _ _ B))]|].
  split; [split; [exact (Nn _ _ _ T3)|]; split; [exact O3|]; split; [exact N3|exact (wrong_real _ _ La Lb A B _ W3)]|].
  split; [split; [exact (Nn _ _ _ T4)|]; split; [intros [Q _]; exact (Q _ _ R4)|]; split; [exact N4|exact (wrong_real _ _ La Lb A B _ W4)]|].
  split; [exact (Sm _ _ _ _ T2 T1)|]. split; [exact (Sm _ _ _ _ T3 T1)|exact (Sm _ _ _ _ T4 T1)].
Qed.
