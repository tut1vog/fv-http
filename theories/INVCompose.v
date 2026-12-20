(** * INV12-INV18 (file INVCompose): classes, dependencies and composition of invariants and simulations

    INV-II.  On top of [INVCore]; only [Stdlib] and [INVCore] are used.

    INV12 [kind]: the classes structure, identity, provenance, boundary,
    lifecycle, order, authorisation, and (INV21) execution legality and
    semantic agreement; a classified family [cprop] and
    its conjunction [AllK]; [inv_allk], [inv_select]: a family is
    invariant iff each member is, and so is every class of it.
    INV13 relations between properties: [Implies] (on all states),
    [ReachImplies] (on reachable states), [RelImplies] (on reachable
    states where a third property holds), [ReachEquiv]; [DependsOn]: a
    property whose preservation uses others on the pre-state.
    [reach_implies_strict]: implication on reachable states does not
    give implication on all states.
    INV14 [simultaneous_inv]: a family where each member's
    preservation may use every member on the pre-state (cyclic
    dependencies included) is invariant; [post_dep_inv]: using an
    invariant on the post-state is also sound; [post_cycle_unsound]: two
    properties that each assume the other on the post-state need not be
    invariant.
    INV15 [fwdsim_compose]: forward simulations with stuttering compose.
    INV16 [star_lift], [fwdsim_star_compose]: forward simulations with
    several abstract steps per concrete step compose.
    INV17 [joint_transfer], [joint_bridge]: invariants of two
    abstractions of one concrete system hold together on it.
    INV18 [Compatible]: two abstractions give one observation of a
    concrete state; [compatible_via]: it follows from each agreeing with
    a common concrete observation; [common_transfer]: a property of the
    observation proved on one abstraction holds on the other;
    [proj_incompatible]: two simulations of one system can disagree. *)
From Stdlib Require Import List.
From FvHttp Require Import INVCore.
Import ListNotations.

(** ** INV12: classes *)
(** [KExec] (INV21): an execution is legal (a projection is a run of the
    single-connection system); [KSem]: two descriptions of one run agree;
    [KBound] is kept for SD boundary safety. *)
Inductive kind := KStruct | KIdent | KProv | KBound | KLife | KOrder | KAuth | KExec | KSem.

Definition kind_eq_dec (k k' : kind) : {k = k'} + {k <> k'}.
Proof. decide equality. Defined.

Section Classify.
  Variables (S E : Type) (Init : S -> Prop) (Step : S -> E -> S -> Prop).
  Local Abbreviation Inv := (Invariant S E Init Step).
  Local Abbreviation Rch := (Reach S E Init Step).

  Definition cprop : Type := (kind * (S -> Prop))%type.
  Definition AllK (l : list cprop) (s : S) : Prop := Forall (fun p => snd p s) l.
  Definition select (k : kind) (l : list cprop) : list cprop :=
    filter (fun p => if kind_eq_dec (fst p) k then true else false) l.

  Theorem inv_allk l : Inv (AllK l) <-> Forall (fun p => Inv (snd p)) l.
  Proof.
    split.
    - intros H. apply Forall_forall. intros p Ip s Hs. exact (proj1 (Forall_forall _ _) (H s Hs) p Ip).
    - intros H s Hs. apply Forall_forall. intros p Ip. exact (proj1 (Forall_forall _ _) H p Ip s Hs).
  Qed.

  Theorem inv_select k l : Inv (AllK l) -> Inv (AllK (select k l)).
  Proof.
    intros H s Hs. apply Forall_forall. intros p Ip. apply filter_In in Ip.
    exact (proj1 (Forall_forall _ _) (H s Hs) p (proj1 Ip)).
  Qed.

  Theorem allk_app l1 l2 s : AllK (l1 ++ l2) s <-> AllK l1 s /\ AllK l2 s.
  Proof. unfold AllK. rewrite Forall_app. reflexivity. Qed.

  (** ** INV13: implication, equivalence, dependency *)
  Definition Implies (I J : S -> Prop) : Prop := forall s, I s -> J s.
  Definition ReachImplies (I J : S -> Prop) : Prop := forall s, Rch s -> I s -> J s.
  Definition RelImplies (K I J : S -> Prop) : Prop := forall s, Rch s -> K s -> I s -> J s.
  Definition ReachEquiv (I J : S -> Prop) : Prop := forall s, Rch s -> (I s <-> J s).

  (** The members of [Js], all on one state. *)
  Definition AllP (Js : list (S -> Prop)) (s : S) : Prop := Forall (fun J => J s) Js.

  (** [I]'s preservation uses [Js] on the pre-state. *)
  Definition DependsOn (I : S -> Prop) (Js : list (S -> Prop)) : Prop :=
    Initiated S Init I /\ forall s e s', AllP Js s -> I s -> Step s e s' -> I s'.

  Theorem implies_reach I J : Implies I J -> ReachImplies I J.
  Proof. intros H s _. exact (H s). Qed.

  Theorem reach_implies_inv I J : Inv I -> ReachImplies I J -> Inv J.
  Proof. intros Hi H s Hs. exact (H s Hs (Hi s Hs)). Qed.

  Theorem rel_implies_inv K I J : Inv K -> Inv I -> RelImplies K I J -> Inv J.
  Proof. intros Hk Hi H s Hs. exact (H s Hs (Hk s Hs) (Hi s Hs)). Qed.

  Theorem reach_equiv_inv I J : ReachEquiv I J -> (Inv I <-> Inv J).
  Proof. intros H. split; intros Hx s Hs; apply (H s Hs); exact (Hx s Hs). Qed.

  Theorem reach_implies_trans I J K : ReachImplies I J -> ReachImplies J K -> ReachImplies I K.
  Proof. intros H1 H2 s Hs Is. exact (H2 s Hs (H1 s Hs Is)). Qed.

  Theorem depends_inv I Js : Forall Inv Js -> DependsOn I Js -> Inv I.
  Proof.
    intros Hj (Hi & Hp). apply (rel_invariant S E Init Step (AllP Js)); [|exact Hi|exact Hp].
    intros s Hs. apply Forall_forall. intros J Ij. exact (proj1 (Forall_forall _ _) Hj J Ij s Hs).
  Qed.

  (** ** INV14: simultaneous induction *)
  Definition Simultaneous (Is : list (S -> Prop)) : Prop :=
    Forall (fun I => Initiated S Init I) Is /\ Forall (fun I => forall s e s', AllP Is s -> Step s e s' -> I s') Is.

  Theorem simultaneous_ind Is : Simultaneous Is -> IndInv S E Init Step (AllP Is).
  Proof.
    intros (Hi & Hp). split.
    - intros s Is0. apply Forall_forall. intros I II. exact (proj1 (Forall_forall _ _) Hi I II s Is0).
    - intros s e s' H St. apply Forall_forall. intros I II. exact (proj1 (Forall_forall _ _) Hp I II s e s' H St).
  Qed.

  Theorem simultaneous_inv Is : Simultaneous Is -> Forall Inv Is.
  Proof.
    intros H. pose proof (ind_invariant S E Init Step _ (simultaneous_ind Is H)) as Ha.
    apply Forall_forall. intros I II s Hs. exact (proj1 (Forall_forall _ _) (Ha s Hs) I II).
  Qed.

  (** An invariant may be used on the post-state. *)
  Theorem post_dep_inv I J : Inv I -> Initiated S Init J -> (forall s e s', J s -> I s' -> Step s e s' -> J s') -> Inv J.
  Proof.
    intros Hi Hj Hp s Hs. induction Hs as [s Is0|s e s' Hs IH St]; [exact (Hj s Is0)|].
    exact (Hp s e s' IH (Hi s' (RNext S E Init Step s e s' Hs St)) St).
  Qed.

  (** Two properties that assume each other on the post-state. *)
  Definition PostCycle (I J : S -> Prop) : Prop :=
    Initiated S Init I /\ Initiated S Init J /\
    (forall s e s', J s' -> Step s e s' -> I s') /\ (forall s e s', I s' -> Step s e s' -> J s').
End Classify.

(** ** INV15-INV16: composing simulations *)
Section Compose.
  Variables (SA EA SB EB SC EC : Type).
  Variables (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop).
  Variables (InitB : SB -> Prop) (StepB : SB -> EB -> SB -> Prop).
  Variables (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop).
  Variables (RCB : SC -> SB -> Prop) (RBA : SB -> SA -> Prop).

  Local Abbreviation ReachA := (Reach SA EA InitA StepA).
  Local Abbreviation ReachB := (Reach SB EB InitB StepB).

  (** The composite relation keeps the middle state and its reachability. *)
  Definition RComp (c : SC) (a : SA) : Prop := exists b, ReachB b /\ RCB c b /\ RBA b a.

  Theorem fwdsim_compose : FwdSim SB EB SC EC InitB StepB InitC StepC RCB -> FwdSim SA EA SB EB InitA StepA InitB StepB RBA ->
    FwdSim SA EA SC EC InitA StepA InitC StepC RComp.
  Proof.
    intros (Hi1 & Hs1) (Hi2 & Hs2). split.
    - intros c Ic. destruct (Hi1 c Ic) as (b & Ib & Rb). destruct (Hi2 b Ib) as (a & Ia & Ra).
      exists a. split; [exact Ia|]. exists b. split; [apply RInit; exact Ib|split; assumption].
    - intros c a e c' Ha (b & Hb & Rcb & Rba) St.
      destruct (Hs1 c b e c' Hb Rcb St) as (b' & [->|(e' & Sb)] & Rcb').
      + exists a. split; [left; reflexivity|]. exists b. auto.
      + destruct (Hs2 b a e' b' Ha Rba Sb) as (a' & Ha' & Rba'). exists a'. split; [exact Ha'|].
        exists b'. split; [exact (RNext SB EB InitB StepB b e' b' Hb Sb)|split; assumption].
  Qed.

  Lemma star_trans {S E} (Step : S -> E -> S -> Prop) s1 s2 s3 : Star S E Step s1 s2 -> Star S E Step s2 s3 -> Star S E Step s1 s3.
  Proof. induction 1 as [s|s e s' s'' St _ IH]; intros H; [exact H|exact (StarStep S E Step s e s' s3 St (IH H))]. Qed.

  (** A run of the middle system lifts to the top one. *)
  Lemma star_lift : FwdSimStar SA EA SB EB InitA StepA InitB StepB RBA ->
    forall b a b', ReachB b -> ReachA a -> RBA b a -> Star SB EB StepB b b' -> exists a', Star SA EA StepA a a' /\ RBA b' a'.
  Proof.
    intros (_ & Hs) b a b' Hb Ha Rba St. revert a Ha Rba. induction St as [b|b e b1 b' Sb _ IH]; intros a Ha Rba.
    - exists a. split; [apply StarRefl|exact Rba].
    - destruct (Hs b a e b1 Ha Rba Sb) as (a1 & Sa1 & Rba1).
      destruct (IH (RNext SB EB InitB StepB b e b1 Hb Sb) a1 (reach_star SA EA InitA StepA a a1 Ha Sa1) Rba1) as (a' & Sa' & Rba').
      exists a'. split; [exact (star_trans StepA a a1 a' Sa1 Sa')|exact Rba'].
  Qed.

  Theorem fwdsim_star_compose : FwdSimStar SB EB SC EC InitB StepB InitC StepC RCB -> FwdSimStar SA EA SB EB InitA StepA InitB StepB RBA ->
    FwdSimStar SA EA SC EC InitA StepA InitC StepC RComp.
  Proof.
    intros (Hi1 & Hs1) H2. pose proof H2 as (Hi2 & _). split.
    - intros c Ic. destruct (Hi1 c Ic) as (b & Ib & Rb). destruct (Hi2 b Ib) as (a & Ia & Ra).
      exists a. split; [exact Ia|]. exists b. split; [apply RInit; exact Ib|split; assumption].
    - intros c a e c' Ha (b & Hb & Rcb & Rba) St.
      destruct (Hs1 c b e c' Hb Rcb St) as (b' & Sb & Rcb').
      destruct (star_lift H2 b a b' Hb Ha Rba Sb) as (a' & Sa & Rba').
      exists a'. split; [exact Sa|]. exists b'. split; [exact (reach_star SB EB InitB StepB b b' Hb Sb)|split; assumption].
  Qed.

  (** Functional abstractions compose into their composite. *)
  Theorem comp_fun (f : SC -> SB) (g : SB -> SA) c a : (forall c b, RCB c b -> b = f c) -> (forall b a, RBA b a -> a = g b) ->
    RComp c a -> a = g (f c).
  Proof. intros Hf Hg (b & _ & R1 & R2). rewrite (Hg b a R2), (Hf c b R1). reflexivity. Qed.
End Compose.

(** ** INV17-INV18: two abstractions of one system *)
Section Joint.
  Variables (SA EA SB EB SC EC : Type).
  Variables (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop).
  Variables (InitB : SB -> Prop) (StepB : SB -> EB -> SB -> Prop).
  Variables (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop).
  Variables (R1 : SC -> SA -> Prop) (R2 : SC -> SB -> Prop).

  Local Abbreviation ReachA := (Reach SA EA InitA StepA).
  Local Abbreviation ReachB := (Reach SB EB InitB StepB).
  Local Abbreviation ReachC := (Reach SC EC InitC StepC).
  Local Abbreviation Sim1 := (FwdSimStar SA EA SC EC InitA StepA InitC StepC R1).
  Local Abbreviation Sim2 := (FwdSimStar SB EB SC EC InitB StepB InitC StepC R2).

  (** The lifts of an abstract property. *)
  Definition Up1 (IA : SA -> Prop) (c : SC) : Prop := exists a, ReachA a /\ R1 c a /\ IA a.
  Definition Up2 (IB : SB -> Prop) (c : SC) : Prop := exists b, ReachB b /\ R2 c b /\ IB b.

  Theorem joint_transfer IA IB : Sim1 -> Sim2 -> Invariant SA EA InitA StepA IA -> Invariant SB EB InitB StepB IB ->
    Invariant SC EC InitC StepC (fun c => Up1 IA c /\ Up2 IB c).
  Proof.
    intros S1 S2 Ia Ib c Hc. destruct (sim_reach_star _ _ _ _ _ _ _ _ _ S1 c Hc) as (a & Ha & Ra).
    destruct (sim_reach_star _ _ _ _ _ _ _ _ _ S2 c Hc) as (b & Hb & Rb).
    split; [exists a; split; [exact Ha|split; [exact Ra|exact (Ia a Ha)]]|exists b; split; [exact Hb|split; [exact Rb|exact (Ib b Hb)]]].
  Qed.

  Theorem joint_bridge IA IB IC : Sim1 -> Sim2 -> Invariant SA EA InitA StepA IA -> Invariant SB EB InitB StepB IB ->
    (forall c a b, ReachC c -> ReachA a -> ReachB b -> R1 c a -> R2 c b -> IA a -> IB b -> IC c) -> Invariant SC EC InitC StepC IC.
  Proof.
    intros S1 S2 Ia Ib Br c Hc. destruct (joint_transfer IA IB S1 S2 Ia Ib c Hc) as ((a & Ha & Ra & Pa) & (b & Hb & Rb & Pb)).
    exact (Br c a b Hc Ha Hb Ra Rb Pa Pb).
  Qed.

  (** ** INV18 *)
  Variables (O : Type) (obsA : SA -> O) (obsB : SB -> O).

  Definition Compatible : Prop :=
    forall c a b, ReachC c -> ReachA a -> ReachB b -> R1 c a -> R2 c b -> obsA a = obsB b.

  Theorem compatible_via (obsC : SC -> O) :
    (forall c a, ReachC c -> ReachA a -> R1 c a -> obsA a = obsC c) ->
    (forall c b, ReachC c -> ReachB b -> R2 c b -> obsB b = obsC c) -> Compatible.
  Proof. intros H1 H2 c a b Hc Ha Hb Ra Rb. rewrite (H1 c a Hc Ha Ra), (H2 c b Hc Hb Rb). reflexivity. Qed.

  Theorem common_transfer (Phi : O -> Prop) : Sim1 -> Compatible -> Invariant SA EA InitA StepA (fun a => Phi (obsA a)) ->
    forall c b, ReachC c -> ReachB b -> R2 c b -> Phi (obsB b).
  Proof.
    intros S1 Co Ia c b Hc Hb Rb. destruct (sim_reach_star _ _ _ _ _ _ _ _ _ S1 c Hc) as (a & Ha & Ra).
    rewrite <- (Co c a b Hc Ha Hb Ra Rb). exact (Ia a Ha).
  Qed.

  (** Every reachable concrete state has a pair of reachable abstract
      states that give the same observation. *)
  Theorem compatible_pair : Sim1 -> Sim2 -> Compatible ->
    Invariant SC EC InitC StepC (fun c => exists a b, ReachA a /\ ReachB b /\ R1 c a /\ R2 c b /\ obsA a = obsB b).
  Proof.
    intros S1 S2 Co c Hc. destruct (sim_reach_star _ _ _ _ _ _ _ _ _ S1 c Hc) as (a & Ha & Ra).
    destruct (sim_reach_star _ _ _ _ _ _ _ _ _ S2 c Hc) as (b & Hb & Rb).
    exists a, b. repeat split; try assumption. exact (Co c a b Hc Ha Hb Ra Rb).
  Qed.
End Joint.

(** ** INV13, INV14, INV18: the gaps are real *)
Section Counter.
  (** Start at 0, add one at each step. *)
  Definition up_init (n : nat) : Prop := n = 0.
  Definition up_step (n : nat) (_ : unit) (m : nat) : Prop := m = S n.

  Lemma up_one : Reach nat unit up_init up_step 1.
  Proof. apply (RNext _ _ _ _ 0 tt 1); [apply RInit; reflexivity|reflexivity]. Qed.

  Theorem reach_implies_strict :
    ReachImplies nat unit toy_init toy_step (fun _ => True) (fun n => n = 0) /\
    ~ Implies nat (fun _ => True) (fun n => n = 0).
  Proof.
    split; [intros n H _; exact (ind_invariant _ _ _ _ _ toy_zero n H)|].
    intros H. discriminate (H 1 Logic.I).
  Qed.

  Theorem post_cycle_unsound :
    PostCycle nat unit up_init up_step (fun n => n = 0) (fun n => n = 0) /\
    ~ Invariant nat unit up_init up_step (fun n => n = 0).
  Proof.
    split; [split; [intros n H; exact H|split; [intros n H; exact H|split; intros s e s' H _; exact H]]|].
    intros H. discriminate (H 1 up_one).
  Qed.

  (** Two simulations of [up]: the identity, and the constant 0 (all stutters). *)
  Theorem proj_incompatible :
    FwdSimStar nat unit nat unit up_init up_step up_init up_step (fun c a => a = c) /\
    FwdSimStar nat unit nat unit up_init up_step up_init up_step (fun _ b => b = 0) /\
    ~ Compatible nat unit nat unit nat unit up_init up_step up_init up_step up_init up_step
        (fun c a => a = c) (fun _ b => b = 0) nat (fun a => a) (fun b => b).
  Proof.
    split; [|split].
    - apply fwdsim_star. split; [intros c Ic; exists c; split; [exact Ic|reflexivity]|].
      intros c a e c' _ -> St. exists c'. split; [right; exists e; exact St|reflexivity].
    - apply fwdsim_star. split; [intros c _; exists 0; split; reflexivity|].
      intros c a e c' _ -> _. exists 0. split; [left; reflexivity|reflexivity].
    - intros H. discriminate (H 1 1 0 up_one up_one (RInit _ _ _ _ 0 eq_refl) eq_refl eq_refl).
  Qed.
End Counter.
