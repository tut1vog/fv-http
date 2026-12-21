(** * P3-III-A (P342-P349): serial composition of P3 objects and state encapsulation

    Two P3 objects in series: [P1] reads the input and emits an
    intermediate message, [P2] reads that message and emits the output.
    Lockstep, one direction, finite executions, an explicit internal
    interface (the intermediate type [Mid]); no network topology.
    Observations are the externally supplied input traces of P3-I
    ([P3Core.SRun], [P3Core.SObs]) and their completed variant ([FObs],
    runs that end in a final state).  Relational composition is IP's
    [IPCompose.comp], reused.

    - P342, P343 [seqv]: the composite with the internal message visible
      (outputs [(m, o)]); [seq]: the same with it hidden.  State: the
      pair of component states; initial states: pairs of initial states.
      [Ready]: the interface condition, every intermediate message that
      [P1] emits from a live state is read by [P2] from every state;
      [seq_total]: with it the composite has a step wherever [P1] has.
    - P344 [seq_project]: a composite run projects to a run of each
      component, the second one on the first one's messages.
    - P345 [seq_rebuild]: two such local runs rebuild a composite run,
      with no condition, because each component reads and writes only its
      own state; [seq_sobs]: so the composite observation is the
      relational composition of the component observations.
      [shared_breaks]: when the two components read and write one shared
      state, local runs do not rebuild composite runs: encapsulation is
      the condition.
    - P346 [hide], [hide_sobs]: hiding a component of the output; [seq] is
      [seqv] with the internal message hidden ([seq_hide]).
      [hide_loses]: two composites that differ in their internal
      messages are equal once those are hidden.
    - P347 [seq_mono]: trace inclusion composes.  [SObsLeBy R]: inclusion up
      to a relation [R] on outputs; [seq_mono_by]: it composes when the
      second reference respects the first relation ([Resp]);
      [resp_needed]: without that it does not.  [StepSim]: lockstep
      simulation that keeps the events; [stepsim_seq]: product relations
      compose; [stepsim_sobs]: it gives trace inclusion.  [fwdsim_product]:
      [INVCore.FwdSim] (abstract stuttering) does not compose with the
      product relation.  [fobs_seq], [fseq_mono]: completed observations
      compose and so does their inclusion.
    - P348 [seq_cong]: trace equivalence is a congruence for [seq], on
      either side.
    - P349 [seq_assoc], [seq_unit_l], [seq_unit_r]: associativity and the
      identity object, up to trace equivalence (the state spaces differ).

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import INVCore IPCompose P3Core.
Import ListNotations.

Section Seq.
  Context {In Mid Out : Type}.

  (** ** P342, P343 *)
  Definition seqv (P1 : @SP In Mid) (P2 : @SP Mid Out) : @SP In (Mid * Out) :=
    mkSP (sp_st P1 * sp_st P2) (fun s => sp_init P1 (fst s) /\ sp_init P2 (snd s))
      (fun s x mo s' => sp_step P1 (fst s) x (fst mo) (fst s') /\ sp_step P2 (snd s) (fst mo) (snd mo) (snd s')).

  Definition seq (P1 : @SP In Mid) (P2 : @SP Mid Out) : @SP In Out :=
    mkSP (sp_st P1 * sp_st P2) (fun s => sp_init P1 (fst s) /\ sp_init P2 (snd s))
      (fun s x o s' => exists m, sp_step P1 (fst s) x m (fst s') /\ sp_step P2 (snd s) m o (snd s')).

  (** Every message [P1] emits from a live state is read by [P2]. *)
  Definition Ready (cont : Mid -> option In) (P1 : @SP In Mid) (P2 : @SP Mid Out) : Prop :=
    forall s1 x m s1', Live cont P1 s1 -> sp_step P1 s1 x m s1' -> forall s2, exists o s2', sp_step P2 s2 m o s2'.

  Theorem seq_total cont P1 P2 s1 s2 x m s1' : Ready cont P1 P2 -> Live cont P1 s1 -> sp_step P1 s1 x m s1' ->
    exists o s', sp_step (seq P1 P2) (s1, s2) x o s'.
  Proof.
    intros R L St. destruct (R _ _ _ _ L St s2) as (o & s2' & St2).
    exists o, (s1', s2'). exists m. split; [exact St|exact St2].
  Qed.

  (** ** P344, P345 *)
  Theorem seq_project P1 P2 s xs os : SRun (seq P1 P2) s xs os ->
    exists ms, SRun P1 (fst s) xs ms /\ SRun P2 (snd s) ms os.
  Proof.
    induction 1 as [s|s x o s' xs os (m & S1 & S2) _ (ms & R1 & R2)].
    - exists []. split; constructor.
    - exists (m :: ms). split; [exact (SCons P1 _ x m _ xs ms S1 R1)|exact (SCons P2 _ m o _ ms os S2 R2)].
  Qed.

  Theorem seq_rebuild P1 P2 s1 s2 xs ms os : SRun P1 s1 xs ms -> SRun P2 s2 ms os -> SRun (seq P1 P2) (s1, s2) xs os.
  Proof.
    intros R1. revert s2 os. induction R1 as [s1|s1 x m s1' xs ms S1 _ IH]; intros s2 os R2.
    - inversion R2; subst. constructor.
    - inversion R2 as [|s2a m1 o s2' ms1 os1 S2 R2' E1 E2 E3]; subst.
      exact (SCons (seq P1 P2) (s1, s2) x o (s1', s2') xs os1 (ex_intro _ m (conj S1 S2)) (IH _ _ R2')).
  Qed.

  Theorem seq_sobs P1 P2 xs os : SObs (seq P1 P2) xs os <-> comp (SObs P1) (SObs P2) xs os.
  Proof.
    split.
    - intros ((s1, s2) & (I1 & I2) & R). destruct (seq_project _ _ _ _ _ R) as (ms & R1 & R2).
      exists ms. split; [exists s1; split; assumption|exists s2; split; assumption].
    - intros (ms & (s1 & I1 & R1) & (s2 & I2 & R2)). exists (s1, s2). split; [split; assumption|].
      exact (seq_rebuild P1 P2 s1 s2 xs ms os R1 R2).
  Qed.

  (** ** P346: hiding *)
  Definition hide {O O'} (f : O -> O') (P : @SP In O) : @SP In O' :=
    mkSP (sp_st P) (sp_init P) (fun s x o' s' => exists o, sp_step P s x o s' /\ f o = o').

  Lemma hide_srun {O O'} (f : O -> O') P s xs os' :
    SRun (hide f P) s xs os' <-> exists os, SRun P s xs os /\ map f os = os'.
  Proof.
    split.
    - induction 1 as [s|s x o' s' xs os' (o & St & E) _ (os & R & Eo)].
      + exists []. split; [constructor|reflexivity].
      + exists (o :: os). split; [exact (SCons P s x o s' xs os St R)|cbn; rewrite E, Eo; reflexivity].
    - intros (os & R & <-). induction R as [s|s x o s' xs os St _ IH]; [constructor|].
      exact (SCons (hide f P) s x (f o) s' xs (map f os) (ex_intro _ o (conj St eq_refl)) IH).
  Qed.

  Theorem hide_sobs {O O'} (f : O -> O') P xs os' :
    SObs (hide f P) xs os' <-> exists os, SObs P xs os /\ map f os = os'.
  Proof.
    split.
    - intros (s & I & R). apply hide_srun in R. destruct R as (os & R & E). exists os. split; [exists s; split; assumption|exact E].
    - intros (os & (s & I & R) & E). exists s. split; [exact I|]. apply hide_srun. exists os. split; assumption.
  Qed.

  Theorem seq_hide P1 P2 xs os : SObs (seq P1 P2) xs os <-> SObs (hide snd (seqv P1 P2)) xs os.
  Proof.
    split.
    - intros (s & I & R). exists s. split; [exact I|]. clear I.
      induction R as [s|s x o s' xs os (m & S1 & S2) _ IH]; [constructor|].
      exact (SCons (hide snd (seqv P1 P2)) s x o s' xs os (ex_intro _ (m, o) (conj (conj S1 S2) eq_refl)) IH).
    - intros (s & I & R). exists s. split; [exact I|]. clear I.
      induction R as [s|s x o s' xs os ((m, o') & (S1 & S2) & E) _ IH]; [constructor|]. cbn in E. subst o'.
      exact (SCons (seq P1 P2) s x o s' xs os (ex_intro _ m (conj S1 S2)) IH).
  Qed.

  (** ** P347: refinement *)
  Definition SObsLe {I O} (P Q : @SP I O) : Prop := forall xs os, SObs P xs os -> SObs Q xs os.
  Definition SObsEq {I O} (P Q : @SP I O) : Prop := SObsLe P Q /\ SObsLe Q P.

  Theorem seq_mono P1 Q1 P2 Q2 : SObsLe P1 Q1 -> SObsLe P2 Q2 -> SObsLe (seq P1 P2) (seq Q1 Q2).
  Proof.
    intros H1 H2 xs os H. apply seq_sobs in H. destruct H as (ms & O1 & O2).
    apply seq_sobs. exists ms. split; [exact (H1 _ _ O1)|exact (H2 _ _ O2)].
  Qed.

  (** Inclusion up to a relation on the outputs. *)
  Definition SObsLeBy {I O} (R : O -> O -> Prop) (P Q : @SP I O) : Prop :=
    forall xs os, SObs P xs os -> exists os', SObs Q xs os' /\ Forall2 R os os'.

  (** The reference second stage answers related messages with related
      outputs. *)
  Definition Resp (R1 : Mid -> Mid -> Prop) (R2 : Out -> Out -> Prop) (Q2 : @SP Mid Out) : Prop :=
    forall ms ms' os, Forall2 R1 ms ms' -> SObs Q2 ms os -> exists os', SObs Q2 ms' os' /\ Forall2 R2 os os'.

  Lemma forall2_trans {A} (R : A -> A -> Prop) : (forall a b c, R a b -> R b c -> R a c) ->
    forall l1 l2 l3, Forall2 R l1 l2 -> Forall2 R l2 l3 -> Forall2 R l1 l3.
  Proof.
    intros T l1 l2 l3 H. revert l3. induction H as [|a b l1 l2 Hab _ IH]; intros l3 H'; inversion H'; subst; constructor.
    - exact (T _ _ _ Hab H1).
    - exact (IH _ H3).
  Qed.

  Theorem seq_mono_by R1 R2 P1 Q1 P2 Q2 : (forall a b c, R2 a b -> R2 b c -> R2 a c) ->
    SObsLeBy R1 P1 Q1 -> SObsLeBy R2 P2 Q2 -> Resp R1 R2 Q2 -> SObsLeBy R2 (seq P1 P2) (seq Q1 Q2).
  Proof.
    intros T H1 H2 Rs xs os H. apply seq_sobs in H. destruct H as (ms & O1 & O2).
    destruct (H1 _ _ O1) as (ms' & O1' & F1). destruct (H2 _ _ O2) as (os1 & O2' & F2).
    destruct (Rs _ _ _ F1 O2') as (os2 & O2'' & F3). exists os2. split.
    - apply seq_sobs. exists ms'. split; assumption.
    - exact (forall2_trans R2 T _ _ _ F2 F3).
  Qed.

  (** ** P348 *)
  Theorem seq_cong P1 Q1 P2 Q2 : SObsEq P1 Q1 -> SObsEq P2 Q2 -> SObsEq (seq P1 P2) (seq Q1 Q2).
  Proof. intros (A & B) (C & D). split; apply seq_mono; assumption. Qed.

  (** Lockstep simulation that keeps the events. *)
  Definition StepSim {I O} (P Q : @SP I O) (Rel : sp_st P -> sp_st Q -> Prop) : Prop :=
    (forall s, sp_init P s -> exists t, sp_init Q t /\ Rel s t) /\
    (forall s t x o s', Rel s t -> sp_step P s x o s' -> exists t', sp_step Q t x o t' /\ Rel s' t').

  Theorem stepsim_sobs {I O} (P Q : @SP I O) Rel : StepSim P Q Rel -> SObsLe P Q.
  Proof.
    intros (Hi & Hs) xs os (s & I0 & R). destruct (Hi s I0) as (t & It & Rt). exists t. split; [exact It|].
    clear It I0. revert t Rt. induction R as [s|s x o s' xs os St _ IH]; intros t Rt; [constructor|].
    destruct (Hs _ _ _ _ _ Rt St) as (t' & St' & Rt'). exact (SCons Q t x o t' xs os St' (IH _ Rt')).
  Qed.

  Theorem stepsim_seq P1 Q1 P2 Q2 R1 R2 : StepSim P1 Q1 R1 -> StepSim P2 Q2 R2 ->
    StepSim (seq P1 P2) (seq Q1 Q2) (fun s t => R1 (fst s) (fst t) /\ R2 (snd s) (snd t)).
  Proof.
    intros (I1 & S1) (I2 & S2). split.
    - intros (s1, s2) (J1 & J2). destruct (I1 s1 J1) as (t1 & K1 & L1), (I2 s2 J2) as (t2 & K2 & L2).
      exists (t1, t2). split; [split; assumption|split; assumption].
    - intros (s1, s2) (t1, t2) x o (s1', s2') (L1 & L2) (m & St1 & St2). cbn in *.
      destruct (S1 _ _ _ _ _ L1 St1) as (t1' & T1 & L1'), (S2 _ _ _ _ _ L2 St2) as (t2' & T2 & L2').
      exists (t1', t2'). split; [exists m; split; assumption|split; assumption].
  Qed.
End Seq.

(** ** P345: shared state breaks reconstruction *)
Section Shared.
  Context {In Mid Out : Type}.

  (** Both components act on one state: [P1] moves it, [P2] moves it on. *)
  Definition shared {S} (init : S -> Prop) (T1 : S -> In -> Mid -> S -> Prop) (T2 : S -> Mid -> Out -> S -> Prop) : @SP In Out :=
    mkSP S init (fun s x o s'' => exists m s', T1 s x m s' /\ T2 s' m o s'').
End Shared.

(** [P1] sets a flag, [P2] outputs it.  Run alone from the initial state,
    [P2] outputs [false]; in the shared composite it outputs [true]. *)
Definition set_flag : bool -> unit -> unit -> bool -> Prop := fun _ _ _ s' => s' = true.
Definition say_flag : bool -> unit -> bool -> bool -> Prop := fun s _ o s' => o = s /\ s' = s.

Definition flag1 : @SP unit unit := mkSP bool (fun s => s = false) set_flag.
Definition flag2 : @SP unit bool := mkSP bool (fun s => s = false) say_flag.

Lemma flag2_run b ms os : SRun flag2 b ms os -> Forall (fun o => o = b) os.
Proof. induction 1 as [s|s x o s' xs os (Eo & Es) _ IH]; constructor; [exact Eo|subst; exact IH]. Qed.

Theorem shared_breaks :
  SObs (shared (fun s => s = false) set_flag say_flag) [tt] [true] /\
  ~ comp (SObs flag1) (SObs flag2) [tt] [true] /\
  SObs (seq flag1 flag2) [tt] [false] /\ ~ SObs (seq flag1 flag2) [tt] [true].
Proof.
  assert (N : ~ comp (SObs flag1) (SObs flag2) [tt] [true]).
  { intros (ms & _ & (s & I & R)). cbn in I. subst s. apply flag2_run in R. inversion R; discriminate. }
  split; [|split; [exact N|split]].
  - exists false. split; [reflexivity|].
    apply (SCons (shared (fun s => s = false) set_flag say_flag) false tt true true); [|constructor]. exists tt, true. split; [reflexivity|split; reflexivity].
  - exists (false, false). split; [split; reflexivity|].
    apply (SCons (seq flag1 flag2) (false, false) tt false (true, false)); [|constructor]. exists tt. split; [reflexivity|split; reflexivity].
  - intros H. apply N. exact (proj1 (seq_sobs flag1 flag2 [tt] [true]) H).
Qed.

(** ** P347: what does not compose *)

(** [Resp] cannot be dropped: [P1] emits [0] where its reference emits
    [1], related by [R1 := True]; the second stage answers [0] with
    [false] and [1] with [true], unrelated by [R2 := eq]. *)
Definition emit (n : nat) : @SP unit nat := of_rel (fun _ m => m = n).
Definition test0 : @SP nat bool := of_rel (fun m o => o = Nat.eqb m 0).

Theorem resp_needed :
  SObsLeBy (fun _ _ => True) (emit 0) (emit 1) /\ SObsLeBy eq test0 test0 /\
  ~ SObsLeBy eq (seq (emit 0) test0) (seq (emit 1) test0).
Proof.
  split; [|split].
  - intros xs os H. apply of_rel_sobs in H. exists (map (fun _ => 1) xs). split.
    + apply of_rel_sobs. clear H. induction xs; constructor; [reflexivity|exact IHxs].
    + induction H; constructor; [exact I|exact IHForall2].
  - intros xs os H. exists os. split; [exact H|]. clear H. induction os; constructor; [reflexivity|exact IHos].
  - intros H. assert (O : SObs (seq (emit 0) test0) [tt] [true]).
    { apply seq_sobs. exists [0]. split; apply of_rel_sobs; repeat constructor. }
    destruct (H _ _ O) as (os' & O' & F). apply seq_sobs in O'. destruct O' as (ms & O1 & O2).
    apply of_rel_sobs in O1, O2. destruct ms as [|m ms]; [inversion O1|].
    inversion O1 as [|a1 b1 l1 l2 Em _]; subst. destruct os' as [|o os']; [inversion F|].
    inversion O2 as [|a2 b2 l3 l4 Eo _]; subst. inversion F as [|a3 b3 l5 l6 Et _]; subst. discriminate Et.
Qed.

(** [INVCore.FwdSim] lets the abstract side stutter.  With the product
    relation, two forward simulations do not give one of the composite:
    the first component's abstraction must move, the second one's cannot,
    and the composite abstraction moves both or neither. *)
Definition counter : @SP unit unit := mkSP nat (fun n => n = 0) (fun n _ _ n' => n' = S n).
Definition halt : @SP unit unit := mkSP unit (fun _ => True) (fun _ _ _ _ => False).
Definition free : @SP unit unit := mkSP unit (fun _ => True) (fun _ _ _ _ => True).

Definition LStep {I O} (P : @SP I O) (s : sp_st P) (e : I * O) (s' : sp_st P) : Prop := sp_step P s (fst e) (snd e) s'.

Theorem fwdsim_product :
  FwdSim nat _ nat _ (sp_init counter) (LStep counter) (sp_init counter) (LStep counter) (fun c a => c = a) /\
  FwdSim unit _ unit _ (sp_init halt) (LStep halt) (sp_init free) (LStep free) (fun _ _ => True) /\
  ~ FwdSim (nat * unit) _ (nat * unit) _ (sp_init (seq counter halt)) (LStep (seq counter halt))
      (sp_init (seq counter free)) (LStep (seq counter free)) (fun c a => fst c = fst a /\ True).
Proof.
  split; [|split].
  - split; [intros c I0; exists c; split; [exact I0|reflexivity]|].
    intros c a e c' _ -> St. exists c'. split; [right; exists (tt, tt); exact St|reflexivity].
  - split; [intros c _; exists tt; split; exact I|]. intros c a e c' _ _ _. exists a. split; [left; reflexivity|exact I].
  - intros (_ & Hs).
    assert (Ra : Reach (nat * unit) (unit * unit) (sp_init (seq counter halt)) (LStep (seq counter halt)) (0, tt))
      by (apply RInit; split; [reflexivity|exact I]).
    assert (St : LStep (seq counter free) (0, tt) (tt, tt) (1, tt)) by (exists tt; split; [reflexivity|exact I]).
    destruct (Hs (0, tt) (0, tt) (tt, tt) (1, tt) Ra (conj eq_refl I) St) as (a' & [->|(e' & (m & _ & H))] & E & _).
    + discriminate E.
    + exact H.
Qed.

(** ** P347: completed observations *)
Section Fin.
  Context {In Mid Out : Type}.

  Inductive SRunTo {I O} (P : @SP I O) : sp_st P -> list I -> list O -> sp_st P -> Prop :=
  | STNil s : SRunTo P s [] [] s
  | STCons s x o s' xs os s'' : sp_step P s x o s' -> SRunTo P s' xs os s'' -> SRunTo P s (x :: xs) (o :: os) s''.

  (** Runs that end in a final state. *)
  Definition FObs {I O} (P : @SP I O) (F : sp_st P -> Prop) (xs : list I) (os : list O) : Prop :=
    exists s s', sp_init P s /\ SRunTo P s xs os s' /\ F s'.

  Lemma seq_runto (P1 : @SP In Mid) (P2 : @SP Mid Out) s xs os s' :
    SRunTo (seq P1 P2) s xs os s' <-> exists ms, SRunTo P1 (fst s) xs ms (fst s') /\ SRunTo P2 (snd s) ms os (snd s').
  Proof.
    split.
    - induction 1 as [s|s x o s' xs os s'' (m & S1 & S2) _ (ms & R1 & R2)].
      + exists []. split; constructor.
      + exists (m :: ms). split; [exact (STCons P1 _ x m _ xs ms _ S1 R1)|exact (STCons P2 _ m o _ ms os _ S2 R2)].
    - intros (ms & R1 & R2). destruct s as (s1, s2), s' as (t1, t2). cbn in *.
      revert s2 os R2. induction R1 as [s1|s1 x m s1' xs ms s1'' S1 _ IH]; intros s2 os R2.
      + inversion R2; subst. constructor.
      + inversion R2 as [|s2a m1 o s2' ms1 os1 s2'' S2 R2' E1 E2 E3]; subst.
        exact (STCons (seq P1 P2) (s1, s2) x o (s1', s2') xs os1 _ (ex_intro _ m (conj S1 S2)) (IH _ _ R2')).
  Qed.

  Theorem fobs_seq (P1 : @SP In Mid) (P2 : @SP Mid Out) F1 F2 xs os :
    FObs (seq P1 P2) (fun s => F1 (fst s) /\ F2 (snd s)) xs os <-> comp (FObs P1 F1) (FObs P2 F2) xs os.
  Proof.
    split.
    - intros ((s1, s2) & (t1, t2) & (I1 & I2) & R & (G1 & G2)). apply seq_runto in R. destruct R as (ms & R1 & R2).
      exists ms. split; [exists s1, t1; split; [|split]; assumption|exists s2, t2; split; [|split]; assumption].
    - intros (ms & (s1 & t1 & I1 & R1 & G1) & (s2 & t2 & I2 & R2 & G2)).
      exists (s1, s2), (t1, t2). split; [split; assumption|split; [apply seq_runto; exists ms; split; assumption|split; assumption]].
  Qed.

  Definition FLe {I O} (P Q : @SP I O) (FP : sp_st P -> Prop) (FQ : sp_st Q -> Prop) : Prop :=
    forall xs os, FObs P FP xs os -> FObs Q FQ xs os.

  Theorem fseq_mono (P1 Q1 : @SP In Mid) (P2 Q2 : @SP Mid Out) F1 G1 F2 G2 :
    FLe P1 Q1 F1 G1 -> FLe P2 Q2 F2 G2 ->
    FLe (seq P1 P2) (seq Q1 Q2) (fun s => F1 (fst s) /\ F2 (snd s)) (fun s => G1 (fst s) /\ G2 (snd s)).
  Proof.
    intros H1 H2 xs os H. apply fobs_seq in H. destruct H as (ms & O1 & O2).
    apply fobs_seq. exists ms. split; [exact (H1 _ _ O1)|exact (H2 _ _ O2)].
  Qed.
End Fin.

(** ** P349: associativity and the identity *)
Definition idP {A} : @SP A A := of_rel (fun x y => x = y).

Lemma sobs_id {A} (xs ys : list A) : SObs idP xs ys <-> xs = ys.
Proof.
  unfold idP. rewrite of_rel_sobs. split.
  - induction 1; [reflexivity|subst; reflexivity].
  - intros <-. induction xs; constructor; [reflexivity|exact IHxs].
Qed.

Theorem seq_unit_l {I O} (P : @SP I O) : SObsEq (seq idP P) P.
Proof.
  split; intros xs os H.
  - apply seq_sobs in H. destruct H as (ms & O1 & O2). apply sobs_id in O1. subst. exact O2.
  - apply seq_sobs. exists xs. split; [apply sobs_id; reflexivity|exact H].
Qed.

Theorem seq_unit_r {I O} (P : @SP I O) : SObsEq (seq P idP) P.
Proof.
  split; intros xs os H.
  - apply seq_sobs in H. destruct H as (ms & O1 & O2). apply sobs_id in O2. subst. exact O1.
  - apply seq_sobs. exists os. split; [exact H|apply sobs_id; reflexivity].
Qed.

Theorem seq_assoc {A B C D} (P1 : @SP A B) (P2 : @SP B C) (P3 : @SP C D) :
  SObsEq (seq (seq P1 P2) P3) (seq P1 (seq P2 P3)).
Proof.
  split; intros xs os H.
  - apply seq_sobs in H. destruct H as (cs & O12 & O3). apply seq_sobs in O12. destruct O12 as (bs & O1 & O2).
    apply seq_sobs. exists bs. split; [exact O1|]. apply seq_sobs. exists cs. split; assumption.
  - apply seq_sobs in H. destruct H as (bs & O1 & O23). apply seq_sobs in O23. destruct O23 as (cs & O2 & O3).
    apply seq_sobs. exists cs. split; [|exact O3]. apply seq_sobs. exists bs. split; assumption.
Qed.

(** ** P346: hiding loses internal distinctions *)
Lemma ftrue (zs ys : list nat) (os : list bool) : Forall2 (fun (_ : nat) (o : bool) => o = true) ys os ->
  length zs = length ys -> Forall2 (fun (_ : nat) (o : bool) => o = true) zs os.
Proof.
  intros F. revert zs. induction F as [|y o ys os E _ IH]; intros zs L; destruct zs as [|z zs]; try discriminate L.
  - constructor.
  - constructor; [exact E|exact (IH _ (f_equal pred L))].
Qed.

Lemma emit_all n (xs : list unit) : Forall2 (fun (_ : unit) (m : nat) => m = n) xs (map (fun _ => n) xs).
Proof. induction xs; constructor; [reflexivity|exact IHxs]. Qed.

Theorem hide_loses :
  SObsEq (seq (emit 0) (of_rel (fun (_ : nat) (o : bool) => o = true))) (seq (emit 1) (of_rel (fun (_ : nat) (o : bool) => o = true))) /\
  ~ SObsLe (seqv (emit 0) (of_rel (fun (_ : nat) (o : bool) => o = true))) (seqv (emit 1) (of_rel (fun (_ : nat) (o : bool) => o = true))).
Proof.
  split.
  - split; intros xs os H; apply seq_sobs in H; destruct H as (ms & O1 & O2); apply of_rel_sobs in O1, O2; apply seq_sobs.
    + exists (map (fun _ => 1) xs). split; apply of_rel_sobs; [apply emit_all|].
      apply (ftrue _ ms); [exact O2|rewrite length_map; exact (Forall2_length O1)].
    + exists (map (fun _ => 0) xs). split; apply of_rel_sobs; [apply emit_all|].
      apply (ftrue _ ms); [exact O2|rewrite length_map; exact (Forall2_length O1)].
  - intros H. assert (O : SObs (seqv (emit 0) (of_rel (fun (_ : nat) (o : bool) => o = true))) [tt] [(0, true)]).
    { exists (tt, tt). split; [split; exact I|]. apply (SCons (seqv (emit 0) (of_rel (fun (_ : nat) (o : bool) => o = true))) (tt, tt) tt (0, true) (tt, tt)); [split; reflexivity|constructor]. }
    destruct (H _ _ O) as (s & _ & R). inversion R as [|s1 x o s' xs os (E & _) _]; subst. discriminate E.
Qed.

(** ** P350: summary *)
Definition P3ComposeBaseline : Prop :=
  (forall (In Mid Out : Type) (P1 : @SP In Mid) (P2 : @SP Mid Out) xs os,
     SObs (seq P1 P2) xs os <-> comp (SObs P1) (SObs P2) xs os) /\
  (SObs (shared (fun s => s = false) set_flag say_flag) [tt] [true] /\
   ~ comp (SObs flag1) (SObs flag2) [tt] [true]) /\
  (forall (In Mid Out : Type) (P1 : @SP In Mid) (P2 : @SP Mid Out) xs os,
     SObs (seq P1 P2) xs os <-> SObs (hide snd (seqv P1 P2)) xs os) /\
  (forall (In Mid Out : Type) (P1 Q1 : @SP In Mid) (P2 Q2 : @SP Mid Out),
     SObsLe P1 Q1 -> SObsLe P2 Q2 -> SObsLe (seq P1 P2) (seq Q1 Q2)) /\
  (forall (In Mid Out : Type) R1 R2 (P1 Q1 : @SP In Mid) (P2 Q2 : @SP Mid Out),
     (forall a b c, R2 a b -> R2 b c -> R2 a c) ->
     SObsLeBy R1 P1 Q1 -> SObsLeBy R2 P2 Q2 -> Resp R1 R2 Q2 -> SObsLeBy R2 (seq P1 P2) (seq Q1 Q2)) /\
  (SObsLeBy (fun _ _ => True) (emit 0) (emit 1) /\ SObsLeBy eq test0 test0 /\
   ~ SObsLeBy eq (seq (emit 0) test0) (seq (emit 1) test0)) /\
  (forall (In Mid Out : Type) (P1 Q1 : @SP In Mid) (P2 Q2 : @SP Mid Out) R1 R2,
     StepSim P1 Q1 R1 -> StepSim P2 Q2 R2 ->
     StepSim (seq P1 P2) (seq Q1 Q2) (fun s t => R1 (fst s) (fst t) /\ R2 (snd s) (snd t))) /\
  (~ FwdSim (nat * unit) _ (nat * unit) _ (sp_init (seq counter halt)) (LStep (seq counter halt))
      (sp_init (seq counter free)) (LStep (seq counter free)) (fun c a => fst c = fst a /\ True)) /\
  (forall (In Mid Out : Type) (P1 Q1 : @SP In Mid) (P2 Q2 : @SP Mid Out) F1 G1 F2 G2,
     FLe P1 Q1 F1 G1 -> FLe P2 Q2 F2 G2 ->
     FLe (seq P1 P2) (seq Q1 Q2) (fun s => F1 (fst s) /\ F2 (snd s)) (fun s => G1 (fst s) /\ G2 (snd s))) /\
  (forall (In Mid Out : Type) (P1 Q1 : @SP In Mid) (P2 Q2 : @SP Mid Out),
     SObsEq P1 Q1 -> SObsEq P2 Q2 -> SObsEq (seq P1 P2) (seq Q1 Q2)) /\
  (forall (A B C D : Type) (P1 : @SP A B) (P2 : @SP B C) (P3 : @SP C D), SObsEq (seq (seq P1 P2) P3) (seq P1 (seq P2 P3))) /\
  (forall (I O : Type) (P : @SP I O), SObsEq (seq idP P) P /\ SObsEq (seq P idP) P).

Theorem p3_compose_baseline : P3ComposeBaseline.
Proof.
  split; [intros; apply seq_sobs|]. split; [destruct shared_breaks as (A & B & _); exact (conj A B)|].
  split; [intros; apply seq_hide|]. split; [intros; apply seq_mono; assumption|].
  split; [intros; eapply seq_mono_by; eassumption|]. split; [exact resp_needed|].
  split; [intros; apply stepsim_seq; assumption|]. split; [exact (proj2 (proj2 fwdsim_product))|].
  split; [intros; apply fseq_mono; assumption|]. split; [intros; apply seq_cong; assumption|].
  split; [intros; apply seq_assoc|]. intros. exact (conj (seq_unit_l P) (seq_unit_r P)).
Qed.
