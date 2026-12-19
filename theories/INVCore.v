(** * INV01-INV08 (file INVCore): a shared invariant framework for labelled transition systems

    INV-I.  The ES models each prove their invariants by their own
    induction ([ESPool.es_pinv], [ESRes.res_refines], [ESRetry],
    [ESClose], ...).  This file states the common pattern once, on an
    arbitrary labelled transition system, so that a model only supplies
    its initial states, its steps and the local proof obligations.

    INV02 [Reach]: the states reachable from [Init] by [Step].
    INV03 [Invariant] (true on every reachable state), [Initiated],
    [Preserved] (on every state, reachable or not), [IndInv] (both).
    INV04 [ind_invariant]: an inductive invariant is an invariant;
    [inv_not_preserved]: an invariant need not be preserved on
    arbitrary states; [reach_strongest]: [Reach] is the strongest
    invariant and is inductive, so every invariant has an inductive
    strengthening ([inv_iff_strengthen]).
    INV05 [inv_and], [inv_weaken], [ind_and]; [ind_not_weaken]:
    weakening keeps invariance but not inductiveness.
    INV06 [ind_aux]: an inductive [P /\ J] makes [P] an invariant;
    [rel_invariant]: preservation relative to an invariant already
    proved; [joint_invariant]: two properties proved together.
    INV07 histories.  [HReach] adds the history of the run; [hreach_reach]
    and [reach_hreach] relate it to [Reach]; history invariants and
    event safety ([EventSafe]) are state invariants of the
    history-augmented system [HStep] ([hist_iff], [event_iff]); a step
    check on reachable states gives event safety ([event_local]).
    INV08 forward simulation with stuttering ([FwdSim]), or with several
    abstract steps per concrete step ([FwdSimStar], [fwdsim_star]); [sim_reach]:
    every concrete reachable state is related to an abstract reachable
    one ([sim_reach_star] for the star form); [inv_transfer],
    [inv_transfer_reach], [inv_transfer_star]: abstract invariants
    transfer through a bridge [R c a -> IA a -> IC c].

    No hypothesis states that a property is invariant or that a relation
    is a simulation: both are proved from local obligations.  Only
    [Stdlib] is used. *)
From Stdlib Require Import List.
Import ListNotations.

Section LTS.
  Variables (S E : Type) (Init : S -> Prop) (Step : S -> E -> S -> Prop).

  (** ** INV02 *)
  Inductive Reach : S -> Prop :=
  | RInit s : Init s -> Reach s
  | RNext s e s' : Reach s -> Step s e s' -> Reach s'.

  (** Zero or more steps. *)
  Inductive Star : S -> S -> Prop :=
  | StarRefl s : Star s s
  | StarStep s e s' s'' : Step s e s' -> Star s' s'' -> Star s s''.

  Theorem reach_star s s' : Reach s -> Star s s' -> Reach s'.
  Proof. intros H St. revert H. induction St as [s|s e s' s'' St _ IH]; intros H; [exact H|exact (IH (RNext s e s' H St))]. Qed.

  (** ** INV03 *)
  Definition Invariant (I : S -> Prop) : Prop := forall s, Reach s -> I s.
  Definition Initiated (I : S -> Prop) : Prop := forall s, Init s -> I s.
  Definition Preserved (I : S -> Prop) : Prop := forall s e s', I s -> Step s e s' -> I s'.
  Definition IndInv (I : S -> Prop) : Prop := Initiated I /\ Preserved I.
  (** Preservation on the states where [J] holds. *)
  Definition RelPreserved (J I : S -> Prop) : Prop := forall s e s', J s -> I s -> Step s e s' -> I s'.

  (** ** INV04 *)
  Theorem ind_invariant I : IndInv I -> Invariant I.
  Proof. intros (Hi & Hp) s H. induction H as [s Is|s e s' _ IH St]; [exact (Hi s Is)|exact (Hp s e s' IH St)]. Qed.

  Theorem reach_strongest : IndInv Reach /\ forall I, Invariant I -> forall s, Reach s -> I s.
  Proof. split; [split; [intros s Is; exact (RInit s Is)|intros s e s' H St; exact (RNext s e s' H St)]|intros I H; exact H]. Qed.

  Theorem inv_iff_strengthen I : Invariant I <-> exists J, IndInv J /\ forall s, J s -> I s.
  Proof.
    split; [intros H; exists Reach; split; [exact (proj1 reach_strongest)|exact H]|].
    intros (J & Hj & Ji) s H. exact (Ji s (ind_invariant J Hj s H)).
  Qed.

  (** ** INV05 *)
  Theorem inv_and I J : Invariant I -> Invariant J -> Invariant (fun s => I s /\ J s).
  Proof. intros Hi Hj s H. split; [exact (Hi s H)|exact (Hj s H)]. Qed.

  Theorem inv_weaken I J : Invariant I -> (forall s, I s -> J s) -> Invariant J.
  Proof. intros Hi Ij s H. exact (Ij s (Hi s H)). Qed.

  Theorem ind_and I J : IndInv I -> IndInv J -> IndInv (fun s => I s /\ J s).
  Proof.
    intros (Ii & Pi) (Ij & Pj). split; [intros s Is; split; [exact (Ii s Is)|exact (Ij s Is)]|].
    intros s e s' (H1 & H2) St. split; [exact (Pi s e s' H1 St)|exact (Pj s e s' H2 St)].
  Qed.

  (** ** INV06 *)
  Theorem ind_aux P J : IndInv (fun s => P s /\ J s) -> Invariant P.
  Proof. intros H. exact (inv_weaken _ P (ind_invariant _ H) (fun s X => proj1 X)). Qed.

  Theorem rel_invariant J I : Invariant J -> Initiated I -> RelPreserved J I -> Invariant I.
  Proof.
    intros Hj Hi Hp s H. induction H as [s Is|s e s' Hs IH St]; [exact (Hi s Is)|exact (Hp s e s' (Hj s Hs) IH St)].
  Qed.

  Theorem joint_invariant P Q : Initiated P -> Initiated Q ->
    (forall s e s', P s -> Q s -> Step s e s' -> P s') -> (forall s e s', P s -> Q s -> Step s e s' -> Q s') ->
    Invariant P /\ Invariant Q.
  Proof.
    intros Ip Iq Pp Pq. assert (H : IndInv (fun s => P s /\ Q s)).
    { split; [intros s Is; split; [exact (Ip s Is)|exact (Iq s Is)]|].
      intros s e s' (H1 & H2) St. split; [exact (Pp s e s' H1 H2 St)|exact (Pq s e s' H1 H2 St)]. }
    split; [exact (ind_aux P Q H)|].
    exact (inv_weaken _ Q (ind_invariant _ H) (fun s X => proj2 X)).
  Qed.

  (** ** INV07: histories and events *)
  Definition tr : Type := (S * E * S)%type.

  Inductive HReach : list tr -> S -> Prop :=
  | HInit s : Init s -> HReach [] s
  | HNext h s e s' : HReach h s -> Step s e s' -> HReach (h ++ [(s, e, s')]) s'.

  Theorem hreach_reach h s : HReach h s -> Reach s.
  Proof. induction 1 as [s Is|h s e s' _ IH St]; [exact (RInit s Is)|exact (RNext s e s' IH St)]. Qed.

  Theorem reach_hreach s : Reach s -> exists h, HReach h s.
  Proof.
    induction 1 as [s Is|s e s' _ (h & IH) St]; [exists []; exact (HInit s Is)|exists (h ++ [(s, e, s')]); exact (HNext h s e s' IH St)].
  Qed.

  Definition HInvariant (HI : list tr -> S -> Prop) : Prop := forall h s, HReach h s -> HI h s.

  (** Every taken step satisfies [Ok]. *)
  Definition EventSafe (Ok : S -> E -> S -> Prop) : Prop :=
    forall h s, HReach h s -> Forall (fun t => match t with (a, e, b) => Ok a e b end) h.

  (** The history-augmented system: the same steps, the history carried in the state. *)
  Definition HInit' (x : list tr * S) : Prop := fst x = [] /\ Init (snd x).
  Definition HStep (x : list tr * S) (e : E) (y : list tr * S) : Prop :=
    Step (snd x) e (snd y) /\ fst y = fst x ++ [(snd x, e, snd y)].

End LTS.

Section Hist.
  Variables (S E : Type) (Init : S -> Prop) (Step : S -> E -> S -> Prop).

  Theorem hist_iff (HI : list (tr S E) -> S -> Prop) : HInvariant S E Init Step HI <-> Invariant (list (tr S E) * S) E (HInit' S E Init) (HStep S E Step) (fun x => HI (fst x) (snd x)).
  Proof.
    split.
    - intros H x Hx. apply H. induction Hx as [[h s] (E1 & Is)|[h s] e [h' s'] _ IH (St & Eh)]; cbn in *.
      + subst h. exact (HInit S E Init Step s Is).
      + subst h'. exact (HNext S E Init Step h s e s' IH St).
    - intros H h s Hh. apply (H (h, s)). induction Hh as [s Is|h s e s' _ IH St].
      + apply (RInit (list (tr S E) * S) E). split; reflexivity || exact Is.
      + apply (RNext _ _ _ _ (h, s) e); [exact IH|split; reflexivity || exact St].
  Qed.

  Theorem state_as_history I : Invariant S E Init Step I <-> HInvariant S E Init Step (fun _ s => I s).
  Proof.
    split; [intros H h s Hh; exact (H s (hreach_reach S E Init Step h s Hh))|].
    intros H s Hs. destruct (reach_hreach S E Init Step s Hs) as (h & Hh). exact (H h s Hh).
  Qed.

  Theorem event_iff Ok : EventSafe S E Init Step Ok <->
    Invariant (list (tr S E) * S) E (HInit' S E Init) (HStep S E Step) (fun x => Forall (fun t => match t with (a, e, b) => Ok a e b end) (fst x)).
  Proof. exact (hist_iff (fun h _ => Forall (fun t => match t with (a, e, b) => Ok a e b end) h)). Qed.

  Theorem event_local Ok : (forall s e s', Reach S E Init Step s -> Step s e s' -> Ok s e s') -> EventSafe S E Init Step Ok.
  Proof.
    intros H h s Hh. induction Hh as [s Is|h s e s' Hh IH St]; [constructor|].
    apply Forall_app. split; [exact IH|]. constructor; [exact (H s e s' (hreach_reach S E Init Step h s Hh) St)|constructor].
  Qed.
End Hist.

(** ** INV04-INV05: the gaps are real *)
Section Toy.
  (** Start at 0; a step adds one, but only from a positive number. *)
  Definition toy_init (n : nat) : Prop := n = 0.
  Definition toy_step (n : nat) (_ : unit) (m : nat) : Prop := m = S n /\ 1 <= n.

  Lemma toy_zero : IndInv nat unit toy_init toy_step (fun n => n = 0).
  Proof. split; [intros n H; exact H|intros n e m -> (_ & Le); inversion Le]. Qed.

  Theorem inv_not_preserved :
    Invariant nat unit toy_init toy_step (fun n => n <> 2) /\ ~ Preserved nat unit toy_step (fun n => n <> 2).
  Proof.
    split; [apply (inv_weaken _ _ _ _ (fun n => n = 0)); [exact (ind_invariant _ _ _ _ _ toy_zero)|intros n -> E; discriminate E]|].
    intros Hp. exact (Hp 1 tt 2 ltac:(discriminate) (conj eq_refl (le_n 1)) eq_refl).
  Qed.

  Theorem ind_not_weaken :
    IndInv nat unit toy_init toy_step (fun n => n = 0) /\ (forall n, n = 0 -> n <> 2) /\
    ~ IndInv nat unit toy_init toy_step (fun n => n <> 2).
  Proof.
    split; [exact toy_zero|]. split; [intros n -> E; discriminate E|].
    intros (_ & Hp). exact (Hp 1 tt 2 ltac:(discriminate) (conj eq_refl (le_n 1)) eq_refl).
  Qed.
End Toy.

(** ** INV08: forward simulation with stuttering *)
Section Sim.
  Variables (SA EA SC EC : Type).
  Variables (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop).
  Variables (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop).
  Variable Rel : SC -> SA -> Prop.

  (** A concrete step is matched by one abstract step or by none; the
      abstract state may be assumed reachable. *)
  Definition FwdSim : Prop :=
    (forall c, InitC c -> exists a, InitA a /\ Rel c a) /\
    (forall c a e c', Reach SA EA InitA StepA a -> Rel c a -> StepC c e c' ->
       exists a', (a' = a \/ exists e', StepA a e' a') /\ Rel c' a').

  Theorem sim_reach : FwdSim -> forall c, Reach SC EC InitC StepC c -> exists a, Reach SA EA InitA StepA a /\ Rel c a.
  Proof.
    intros (Hi & Hs) c H. induction H as [c Ic|c e c' _ (a & Ha & Ra) St].
    - destruct (Hi c Ic) as (a & Ia & Ra). exists a. split; [exact (RInit _ _ _ _ a Ia)|exact Ra].
    - destruct (Hs c a e c' Ha Ra St) as (a' & [->|(e' & Sa)] & Ra').
      + exists a. split; [exact Ha|exact Ra'].
      + exists a'. split; [exact (RNext _ _ _ _ a e' a' Ha Sa)|exact Ra'].
  Qed.

  Theorem inv_transfer IA IC : FwdSim -> Invariant SA EA InitA StepA IA -> (forall c a, Rel c a -> IA a -> IC c) ->
    Invariant SC EC InitC StepC IC.
  Proof.
    intros Hs Ia Br c H. destruct (sim_reach Hs c H) as (a & Ha & Ra). exact (Br c a Ra (Ia a Ha)).
  Qed.

  (** The bridge may also use that the concrete state is reachable. *)
  Theorem inv_transfer_reach IA IC : FwdSim -> Invariant SA EA InitA StepA IA ->
    (forall c a, Reach SC EC InitC StepC c -> Rel c a -> IA a -> IC c) -> Invariant SC EC InitC StepC IC.
  Proof.
    intros Hs Ia Br c H. destruct (sim_reach Hs c H) as (a & Ha & Ra). exact (Br c a H Ra (Ia a Ha)).
  Qed.

  (** A concrete step may also be matched by several abstract steps. *)
  Definition FwdSimStar : Prop :=
    (forall c, InitC c -> exists a, InitA a /\ Rel c a) /\
    (forall c a e c', Reach SA EA InitA StepA a -> Rel c a -> StepC c e c' ->
       exists a', Star SA EA StepA a a' /\ Rel c' a').

  Theorem fwdsim_star : FwdSim -> FwdSimStar.
  Proof.
    intros (Hi & Hs). split; [exact Hi|]. intros c a e c' Ha Ra St. destruct (Hs c a e c' Ha Ra St) as (a' & [->|(e' & Sa)] & Ra').
    - exists a. split; [apply StarRefl|exact Ra'].
    - exists a'. split; [exact (StarStep _ _ _ a e' a' a' Sa (StarRefl _ _ _ a'))|exact Ra'].
  Qed.

  Theorem sim_reach_star : FwdSimStar -> forall c, Reach SC EC InitC StepC c -> exists a, Reach SA EA InitA StepA a /\ Rel c a.
  Proof.
    intros (Hi & Hs) c H. induction H as [c Ic|c e c' _ (a & Ha & Ra) St].
    - destruct (Hi c Ic) as (a & Ia & Ra). exists a. split; [exact (RInit _ _ _ _ a Ia)|exact Ra].
    - destruct (Hs c a e c' Ha Ra St) as (a' & Sa & Ra'). exists a'. split; [exact (reach_star _ _ _ _ a a' Ha Sa)|exact Ra'].
  Qed.

  Theorem inv_transfer_star IA IC : FwdSimStar -> Invariant SA EA InitA StepA IA ->
    (forall c a, Reach SC EC InitC StepC c -> Rel c a -> IA a -> IC c) -> Invariant SC EC InitC StepC IC.
  Proof.
    intros Hs Ia Br c H. destruct (sim_reach_star Hs c H) as (a & Ha & Ra). exact (Br c a H Ra (Ia a Ha)).
  Qed.
End Sim.
