(** * MT101–MT108 (file MTFinite): finite, bounded and infinite semantics

    A system is a set of executions [M : T -> Prop]; a transition system
    over states [S] and letters [A] has as executions the words it can
    read.

    - MT101, the notions.  [Listed P]: some list contains every object of
      [P] (finiteness as a statement in [Prop]).  [Listing P]: such a list
      as data.  [ExactListing P]: with no extra object.  [BoundedBy] and
      [BoundedLength] for executions.
    - MT102, MT103, separations on small systems: [loop_sys] (one state,
      one letter, unbounded executions), [count_sys] (a counter),
      [stuck_sys] (one execution on an infinite state type).  See
      [fin_states_not_fin_traces], [fin_alpha_not_fin_states],
      [each_finite_not_bounded], [fin_reach_not_fin_type],
      [fin_traces_not_fin_type].  Positive: [bounded_listed] (a bound and
      a listed alphabet give listed executions), [listed_bounded].
    - MT104: [enum_bounded], [enum_cutoff]: from [MTDecision.Enum] and a
      decidable verdict, a bounded decider and a cutoff.
    - MT105: [LogBound], [data_bound] (a decidable bound predicate turns a
      pointwise existence in [Prop] into a bound function, by search);
      [uniform_bound_lpo] (bound functions for every monitor predicate
      give the limited omniscience principle).
    - MT106: [exact_of_listing] (an exact listing needs decidable
      membership), [forallb_same] (verdicts over a listing do not depend
      on repetitions or order).
    - MT107: [listed_image], [obs_not_traces], [obs_not_states],
      [parity_sufficient] (infinitely many executions, a finite
      sufficient abstraction), [verdict_abstraction] (every decidable
      property has a two-valued sufficient abstraction), and
      [image_listing_lpo]: computing which abstract values actually occur
      is where the difficulty stays.
    - MT108: [reach_dec]: for a finite successor function with decidable
      equality and a listing of the states, "every reachable state is good"
      is decided by a closed Boolean procedure; [history_not_state]: a
      property of executions need not be a function of the last state.

    - MT-F34: [ObsRep] (a representation of the property on observations,
      with data), [obs_rep_pointwise], [obs_rep_safety]; without it,
      obtaining one uniformly from sufficiency and an exact listing costs
      excluded middle ([obs_listing_not_decision]).
    - MT-F35: [listed_exact], [listing_of_exact].
    - MT-F36: [one_component_infinite], [finite_obs_insufficient],
      [bounded_infinite_alphabet].

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import PFLogic MTUniverse MTSemantics MTObservation MTContext MTCriterion
  MTDecision MTSufficiency MTEffPres.
Import ListNotations.

(** ** MT101 *)
Definition Listed {X} (P : X -> Prop) : Prop := exists l, forall x, P x -> In x l.
Definition Listing {X} (P : X -> Prop) : Type := { l : list X | forall x, P x -> In x l }.
Definition ExactListing {X} (P : X -> Prop) : Type := { l : list X | forall x, In x l <-> P x }.
Definition allT {X} (_ : X) : Prop := True.
Definition BoundedBy {A} (k : nat) (M : list A -> Prop) : Prop := forall w, M w -> length w <= k.
Definition BoundedLength {A} (M : list A -> Prop) : Prop := exists k, BoundedBy k M.

(** ** Transition systems *)
Record TS (S A : Type) := { init : S -> Prop; step : S -> A -> S -> Prop }.
Arguments init {S A}. Arguments step {S A}.

Inductive run {S A} (m : TS S A) : S -> list A -> S -> Prop :=
  | run_nil s : run m s [] s
  | run_cons s a s' w s'' : step m s a s' -> run m s' w s'' -> run m s (a :: w) s''.

Definition traces {S A} (m : TS S A) (w : list A) : Prop := exists s s', init m s /\ run m s w s'.
Definition reach {S A} (m : TS S A) (s : S) : Prop := exists s0 w, init m s0 /\ run m s0 w s.

(** One state, one letter. *)
Definition loop_sys : TS unit unit := {| init := fun _ => True; step := fun _ _ _ => True |}.
(** A counter. *)
Definition count_sys : TS nat unit := {| init := fun s => s = 0; step := fun s _ s' => s' = S s |}.
(** An infinite state type, one state used, no transition. *)
Definition stuck_sys : TS nat unit := {| init := fun s => s = 0; step := fun _ _ _ => False |}.

Lemma loop_run w : run loop_sys tt w tt.
Proof. induction w as [|[] w IH]; [constructor|]. apply run_cons with (s' := tt); [exact Logic.I|exact IH]. Qed.

Lemma loop_traces w : traces loop_sys w.
Proof. exists tt, tt. split; [exact Logic.I|apply loop_run]. Qed.

Lemma nat_not_listed : ~ Listed (@allT nat).
Proof.
  intros (l & H). pose proof (H (S (list_max l)) Logic.I) as I.
  assert (B : list_max l <= list_max l) by lia. apply list_max_le in B. rewrite Forall_forall in B.
  apply B in I. lia.
Qed.

Lemma unit_listed : Listed (@allT unit).
Proof. exists [tt]. intros [] _. left. reflexivity. Qed.

(** ** MT102, MT103 *)
Theorem listed_bounded {A} (M : list A -> Prop) : Listed M -> BoundedLength M.
Proof.
  intros (l & H). exists (list_max (map (@length A) l)). intros w Mw.
  assert (B : list_max (map (@length A) l) <= list_max (map (@length A) l)) by lia.
  apply list_max_le in B. rewrite Forall_forall in B. apply B. apply in_map. exact (H w Mw).
Qed.

Theorem loop_unbounded : ~ BoundedLength (traces loop_sys).
Proof.
  intros (k & H). pose proof (H (repeat tt (S k)) (loop_traces _)) as L. rewrite repeat_length in L. lia.
Qed.

(** Finitely many states and letters, infinitely many executions. *)
Theorem fin_states_not_fin_traces :
  Listed (@allT unit) /\ Listed (@allT unit) /\ ~ Listed (traces loop_sys).
Proof.
  split; [exact unit_listed|]. split; [exact unit_listed|].
  intros L. exact (loop_unbounded (listed_bounded _ L)).
Qed.

(** Every execution is a finite word, and there is no uniform bound. *)
Theorem each_finite_not_bounded :
  (forall w, traces loop_sys w -> exists k, length w <= k) /\ ~ BoundedLength (traces loop_sys).
Proof. split; [intros w _; exists (length w); lia|exact loop_unbounded]. Qed.

Lemma count_run s w s' : run count_sys s w s' -> s' = s + length w.
Proof.
  induction 1 as [s|s a s1 w s2 H R IH]; [simpl; lia|]. cbn in H. subst s1. simpl. lia.
Qed.

Lemma count_run_to k : forall s, run count_sys s (repeat tt k) (s + k).
Proof.
  induction k as [|k IH]; intros s; simpl.
  - rewrite Nat.add_0_r. constructor.
  - apply run_cons with (s' := S s); [reflexivity|]. rewrite <- Nat.add_succ_comm. apply IH.
Qed.

Theorem fin_alpha_not_fin_states : Listed (@allT unit) /\ ~ Listed (reach count_sys).
Proof.
  split; [exact unit_listed|]. intros (l & H). apply nat_not_listed. exists l. intros n _. apply H.
  exists 0, (repeat tt n). split; [reflexivity|]. exact (count_run_to n 0).
Qed.

Lemma stuck_run s w s' : run stuck_sys s w s' -> w = [] /\ s' = s.
Proof. intros R. destruct R as [s|s a s1 w s2 H R]; [auto|destruct H]. Qed.

Theorem fin_reach_not_fin_type : Listed (reach stuck_sys) /\ ~ Listed (@allT nat).
Proof.
  split; [|exact nat_not_listed]. exists [0]. intros s (s0 & w & I & R).
  destruct (stuck_run _ _ _ R) as (_ & ->). left. symmetry. exact I.
Qed.

Theorem fin_traces_not_fin_type : Listed (traces stuck_sys) /\ ~ Listed (@allT nat).
Proof.
  split; [|exact nat_not_listed]. exists [[]]. intros w (s & s' & _ & R).
  destruct (stuck_run _ _ _ R) as (-> & _). left. reflexivity.
Qed.

(** A length bound and a listed alphabet give listed executions. *)
Fixpoint words {A} (al : list A) (k : nat) : list (list A) :=
  match k with
  | 0 => [[]]
  | S k' => [] :: flat_map (fun a => map (cons a) (words al k')) al
  end.

Lemma words_in {A} (al : list A) k : forall w, (forall a, In a w -> In a al) -> length w <= k -> In w (words al k).
Proof.
  induction k as [|k IH]; intros w H L.
  - destruct w; [left; reflexivity|simpl in L; lia].
  - destruct w as [|a w]; [left; reflexivity|]. right. apply in_flat_map. exists a.
    split; [apply H; left; reflexivity|]. apply in_map. apply IH; [intros b I; apply H; right; exact I|simpl in L; lia].
Qed.

Definition bounded_listing {A} (al : list A) (Hal : forall a, In a al) (k : nat) (M : list A -> Prop)
    (B : BoundedBy k M) : Listing M.
Proof. exists (words al k). intros w Mw. apply words_in; [intros a _; apply Hal|exact (B w Mw)]. Defined.

Theorem bounded_listed {A} (M : list A -> Prop) : Listed (@allT A) -> BoundedLength M -> Listed M.
Proof.
  intros (al & Hal) (k & B). exists (proj1_sig (bounded_listing al (fun a => Hal a Logic.I) k M B)).
  exact (proj2_sig (bounded_listing al (fun a => Hal a Logic.I) k M B)).
Qed.

(** ** MT104: bounded execution semantics *)
Section Bounded.
  Variables (U : Universe) (PS : ProfileSpace U) (SD : SecDef U) (pr : Pres U PS) (size : PTr PS -> nat)
    (en : Code pr -> list (PTr PS)) (vb : PTr PS -> bool).
  Hypotheses (En : Enum U PS pr en) (Vb : VerdictDec U PS SD vb).

  Definition Db (k : nat) (x : Code pr) : bool := forallb (fun t => negb (size t <=? k) || vb t) (en x).

  Theorem enum_bounded : BoundedDec U PS SD pr size Db.
  Proof.
    intros k x V. unfold Db, SafeUpTo. rewrite forallb_forall. split.
    - intros H t T L. apply Vb. specialize (H t (proj1 (En x V t) T)). apply Nat.leb_le in L.
      rewrite L in H. exact H.
    - intros H t I. destruct (size t <=? k) eqn:L; [|reflexivity]. cbn. apply Vb.
      apply H; [apply (En x V), I|apply Nat.leb_le, L].
  Qed.

  Definition cut (x : Code pr) : nat := list_max (map size (en x)).

  Theorem enum_cutoff : Cutoff U PS SD pr size cut.
  Proof.
    intros x V H t T. apply (H t T). unfold cut.
    assert (B : list_max (map size (en x)) <= list_max (map size (en x))) by lia.
    apply list_max_le in B. rewrite Forall_forall in B. apply B, in_map, (En x V), T.
  Qed.

  Theorem enum_cutoff_decides : Decidable SD pr (fun x => Db (cut x) x).
  Proof. exact (bounded_cutoff U PS SD pr size Db cut enum_bounded enum_cutoff). Qed.
End Bounded.

(** ** MT105: logical and effective bounds *)
Definition LogBound {X} (B : X -> nat -> Prop) : Prop := forall x, exists k, B x k.

Definition data_bound {X} (B : X -> nat -> Prop) (b : X -> nat -> bool)
    (Hb : forall x k, b x k = true <-> B x k) (L : LogBound B) : { f : X -> nat | forall x, B x (f x) }.
Proof.
  assert (T : forall x, exists k, b x k = true).
  { intros x. destruct (L x) as (k & H). exists k. apply Hb. exact H. }
  exists (fun x => proj1_sig (search _ (T x))). intros x. apply Hb. exact (proj2_sig (search _ (T x))).
Defined.

(** The bound at which a monitor has fired, if it ever fires. *)
Definition FiredBy (g : nat -> nat -> bool) (n k : nat) : Prop :=
  Halts g n -> exists m, m <= k /\ g n m = true.

Theorem uniform_bound_lpo : (forall g, exists f : nat -> nat, forall n, FiredBy g n (f n)) -> LPO.
Proof.
  intros H g. destruct (H (fun _ => g)) as (f & F).
  destruct (existsb g (seq 0 (S (f 0)))) eqn:E.
  - left. apply existsb_exists in E. destruct E as (m & _ & G). exists m. exact G.
  - right. intros X. destruct (F 0 X) as (m & L & G).
    assert (existsb g (seq 0 (S (f 0))) = true).
    { apply existsb_exists. exists m. split; [apply in_seq; lia|exact G]. }
    congruence.
Qed.

Theorem pointwise_bound_lem : LEM -> forall g, LogBound (FiredBy g).
Proof.
  intros XM g n. destruct (XM (Halts g n)) as [(m & G)|N].
  - exists m. intros _. exists m. split; [lia|exact G].
  - exists 0. intros X. contradiction.
Qed.

(** ** MT106: listings *)
Definition exact_of_listing {X} (P : X -> Prop) (p : X -> bool) (Hp : forall x, p x = true <-> P x)
    (l : Listing P) : ExactListing P.
Proof.
  exists (filter p (proj1_sig l)). intros x. rewrite filter_In, Hp. split; [intros (_ & H); exact H|].
  intros H. split; [exact (proj2_sig l x H)|exact H].
Defined.

Theorem forallb_same {X} (f : X -> bool) l1 l2 : (forall x, In x l1 <-> In x l2) -> forallb f l1 = forallb f l2.
Proof.
  intros E. apply eq_true_iff_eq. rewrite !forallb_forall. split; intros H x I; apply H, E, I.
Qed.

(** ** MT107: finite observation semantics *)
Definition image {T O} (alpha : T -> O) (M : T -> Prop) (o : O) : Prop := exists t, M t /\ alpha t = o.

Theorem listed_image {T O} (alpha : T -> O) M : Listed M -> Listed (image alpha M).
Proof. intros (l & H). exists (map alpha l). intros o (t & Mt & <-). apply in_map, H, Mt. Qed.

Theorem obs_not_traces :
  Listed (image (fun _ : list unit => tt) (traces loop_sys)) /\ ~ Listed (traces loop_sys).
Proof.
  split; [exists [tt]; intros [] _; left; reflexivity|]. exact (proj2 (proj2 fin_states_not_fin_traces)).
Qed.

Theorem obs_not_states :
  Listed (image (fun _ : nat => tt) (reach count_sys)) /\ ~ Listed (reach count_sys).
Proof. split; [exists [tt]; intros [] _; left; reflexivity|exact (proj2 fin_alpha_not_fin_states)]. Qed.

(** Infinitely many executions, two abstract values, and the abstraction
    is sufficient for the property. *)
Theorem parity_sufficient :
  ~ Listed (traces loop_sys) /\
  Listed (image (fun w : list unit => Nat.even (length w)) (traces loop_sys)) /\
  ObsSufficient (list unit) bool (traces loop_sys) (fun w => Nat.even (length w)) (fun w => Nat.even (length w) = true).
Proof.
  split; [exact (proj2 (proj2 fin_states_not_fin_traces))|].
  split; [exists [true; false]; intros [|] _; simpl; auto|].
  exists (fun b => b = true). intros w _. reflexivity.
Qed.

(** Every decidable property has a two-valued sufficient abstraction; its
    finiteness costs nothing.  Safety is the absence of one value from the
    image. *)
Theorem verdict_abstraction {T} (Q : T -> Prop) (d : BoolDec T Q) (W : T -> Prop) :
  ObsSufficient T bool W (proj1_sig d) Q /\ Listed (image (proj1_sig d) W) /\
  ((forall t, W t -> Q t) <-> ~ image (proj1_sig d) W false).
Proof.
  destruct d as (d & H). cbn. split; [exists (fun b => b = true); intros t _; symmetry; apply H|].
  split; [exists [true; false]; intros [|] _; simpl; auto|]. split.
  - intros S (t & Wt & E). apply S, H in Wt. rewrite Wt in E. discriminate E.
  - intros N t Wt. apply H. destruct (d t) eqn:E; [reflexivity|]. exfalso. apply N. exists t. auto.
Qed.

(** Listing exactly the values that occur, for every monitored system,
    gives the limited omniscience principle. *)
Theorem image_listing_lpo :
  (forall g : nat -> bool, exists l : list bool, forall b, In b l <-> image g (fun _ => True) b) -> LPO.
Proof.
  intros H g. destruct (H g) as (l & E). destruct (in_dec bool_dec true l) as [I|N].
  - left. apply E in I. destruct I as (n & _ & G). exists n. exact G.
  - right. intros (n & G). apply N, E. exists n. split; [exact Logic.I|exact G].
Qed.

(** ** MT-F35: from a covering list to an exact one *)
Theorem listed_exact {X} (P : X -> Prop) (d : BoolDec X P) : Listed P -> inhabited (ExactListing P).
Proof.
  intros (l & H). destruct d as (p & Hp). constructor. exact (exact_of_listing P p Hp (exist _ l H)).
Qed.

Definition listing_of_exact {X} (P : X -> Prop) (l : ExactListing P) : Listing P.
Proof. exists (proj1_sig l). intros x Px. apply (proj2_sig l). exact Px. Defined.

(** ** MT-F36: direct witnesses for the separation matrix *)
(** A list of components composed in lockstep. *)
Definition par (cs : list (TS nat unit)) : TS (list nat) unit :=
  {| init := fun s => Forall2 (fun c x => init c x) cs s;
     step := fun s a s' => Forall2 (fun c (x : nat * nat) => step c (fst x) a (snd x)) cs (combine s s')
                           /\ length s = length cs /\ length s' = length cs |}.

Theorem one_component_infinite : length [count_sys] = 1 /\ ~ Listed (reach (par [count_sys])).
Proof.
  split; [reflexivity|]. intros (l & H). apply nat_not_listed. exists (map (hd 0) l). intros n _.
  change n with (hd 0 [n]). apply in_map, H.
  assert (R : forall k m, run (par [count_sys]) [m] (repeat tt k) [m + k]).
  { induction k as [|k IH]; intros m; simpl.
    - rewrite Nat.add_0_r. constructor.
    - apply run_cons with (s' := [S m]).
      + cbn. split; [repeat constructor|split; reflexivity].
      + rewrite <- Nat.add_succ_comm. apply IH. }
  exists [0], (repeat tt n). split; [repeat constructor|]. exact (R n 0).
Qed.

Theorem finite_obs_insufficient :
  Listed (image (fun _ : bool => tt) (fun _ => True)) /\
  ~ ObsSufficient bool unit (fun _ => True) (fun _ => tt) (fun b => b = true).
Proof. split; [exists [tt]; intros [] _; left; reflexivity|exact (proj2 coarsen_breaks)]. Qed.

(** Words of length one over an infinite alphabet. *)
Theorem bounded_infinite_alphabet :
  BoundedLength (fun w : list nat => length w = 1) /\ ~ Listed (fun w : list nat => length w = 1).
Proof.
  split; [exists 1; intros w E; lia|]. intros (l & H). apply nat_not_listed. exists (map (hd 0) l).
  intros n _. change n with (hd 0 [n]). apply in_map, H. reflexivity.
Qed.

(** ** MT-F34: what an observation needs in order to decide *)
(** A representation of the property on observations, with data. *)
Definition ObsRep {T O} (alpha : T -> O) (Q : T -> Prop) : Type :=
  { qo : O -> bool | forall t, Q t <-> qo (alpha t) = true }.

Theorem obs_rep_sufficient {T O} (alpha : T -> O) Q :
  ObsRep alpha Q -> ObsSufficient T O (fun _ => True) alpha Q.
Proof. intros (qo & H). exists (fun o => qo o = true). intros t _. apply H. Qed.

(** Each instance is decided by the representation alone. *)
Definition obs_rep_pointwise {T O} (alpha : T -> O) Q (r : ObsRep alpha Q) : BoolDec T Q.
Proof. destruct r as (qo & H). exists (fun t => qo (alpha t)). intros t. symmetry. apply H. Defined.

(** An exact listing of the image also decides the property everywhere. *)
Definition obs_rep_safety {T O} (alpha : T -> O) Q (r : ObsRep alpha Q)
    (l : ExactListing (image alpha (fun _ => True))) : { b : bool | b = true <-> forall t, Q t }.
Proof.
  destruct r as (qo & H), l as (l & E). exists (forallb qo l). rewrite forallb_forall. split.
  - intros F t. apply H, F, E. exists t. split; [exact Logic.I|reflexivity].
  - intros S o I. apply E in I. destruct I as (t & _ & <-). apply H, S.
Defined.

(** A lower bound of logical strength: deriving decision data uniformly,
    for every property, from sufficiency and an exact listing of the image
    costs excluded middle.  It is not a non-computability result. *)
Theorem obs_listing_not_decision :
  (forall (T O : Type) (alpha : T -> O) (Q : T -> Prop),
     ObsSufficient T O (fun _ => True) alpha Q -> ExactListing (image alpha (fun _ => True)) ->
     inhabited (BoolDec T Q)) -> LEM.
Proof.
  intros H P.
  assert (S : ObsSufficient unit unit (fun _ => True) (fun x => x) (fun _ => P)).
  { exists (fun _ => P). intros t _. reflexivity. }
  assert (E : ExactListing (image (fun x : unit => x) (fun _ => True))).
  { exists [tt]. intros []. split; [intros _; exists tt; auto|intros _; left; reflexivity]. }
  destruct (H _ _ _ _ S E) as [d]. destruct (bool_sum unit (fun _ => P) d tt); [left|right]; assumption.
Qed.

(** ** MT108: invariants of finite successor systems *)
Section Reach.
  Variables (S : Type) (eqd : forall a b : S, {a = b} + {a <> b})
    (ini : list S) (next : S -> list S) (states : list S) (all : forall s, In s states).

  Inductive walk : list S -> S -> Prop :=
    | walk_init s : In s ini -> walk [s] s
    | walk_step p s t : walk p s -> In t (next s) -> walk (t :: p) t.

  Definition Reach (s : S) : Prop := exists p, walk p s.

  Lemma walk_suffix p s t : walk p s -> In t p -> exists q pre, p = pre ++ q /\ walk q t.
  Proof.
    induction 1 as [s I|p s u W IH N]; intros J.
    - destruct J as [<-|[]]. exists [s], []. split; [reflexivity|constructor; exact I].
    - destruct J as [<-|J].
      + exists (u :: p), []. split; [reflexivity|exact (walk_step p s u W N)].
      + destruct (IH J) as (q & pre & E & Wq). exists q, (u :: pre). split; [rewrite E; reflexivity|exact Wq].
  Qed.

  Lemma nodup_suffix (pre q : list S) : NoDup (pre ++ q) -> NoDup q.
  Proof. induction pre as [|a pre IH]; [auto|]. intros N. inversion N; subst. apply IH. assumption. Qed.

  Lemma walk_nodup p s : walk p s -> exists q, walk q s /\ NoDup q.
  Proof.
    induction 1 as [s I|p s t W IH N].
    - exists [s]. split; [constructor; exact I|]. constructor; [intros []|constructor].
    - destruct IH as (q & Wq & Nq). destruct (in_dec eqd t q) as [J|J].
      + destruct (walk_suffix q s t Wq J) as (r & pre & E & Wr). exists r. split; [exact Wr|].
        rewrite E in Nq. exact (nodup_suffix pre r Nq).
      + exists (t :: q). split; [exact (walk_step q s t Wq N)|constructor; assumption].
  Qed.

  Fixpoint layer (n : nat) : list S :=
    match n with
    | 0 => ini
    | Datatypes.S n' => layer n' ++ flat_map next (layer n')
    end.

  Lemma walk_layer p s : walk p s -> In s (layer (pred (length p))).
  Proof.
    induction 1 as [s I|p s t W IH N]; [exact I|].
    assert (L : length p = Datatypes.S (pred (length p))) by (destruct W; reflexivity).
    change (In t (layer (length p))). rewrite L. cbn [layer]. apply in_or_app. right.
    apply in_flat_map. exists s. split; assumption.
  Qed.

  Lemma layer_mono n m : n <= m -> forall s, In s (layer n) -> In s (layer m).
  Proof. induction 1 as [|m L IH]; [auto|]. intros s I. cbn [layer]. apply in_or_app. left. exact (IH s I). Qed.

  Lemma layer_reach n : forall s, In s (layer n) -> Reach s.
  Proof.
    induction n as [|n IH]; intros s I.
    - exists [s]. constructor. exact I.
    - cbn [layer] in I. apply in_app_or in I. destruct I as [I|I]; [exact (IH s I)|].
      apply in_flat_map in I. destruct I as (u & Iu & N). destruct (IH u Iu) as (p & W).
      exists (s :: p). exact (walk_step p u s W N).
  Qed.

  Theorem reach_layer s : Reach s <-> In s (layer (length states)).
  Proof.
    split; [|apply layer_reach]. intros (p & W). destruct (walk_nodup p s W) as (q & Wq & Nq).
    apply (layer_mono (pred (length q))); [|exact (walk_layer q s Wq)].
    pose proof (NoDup_incl_length Nq (fun x _ => all x)). lia.
  Qed.

  Definition reach_dec (good : S -> bool) :
    { b : bool | b = true <-> forall s, Reach s -> good s = true }.
  Proof.
    exists (forallb good (layer (length states))). rewrite forallb_forall.
    split; intros H s I; apply H, reach_layer; exact I.
  Defined.
End Reach.

(** An execution property that is not a function of the last state. *)
Definition flip_sys : TS unit bool := {| init := fun _ => True; step := fun _ _ _ => True |}.

Theorem history_not_state :
  run flip_sys tt [true] tt /\ run flip_sys tt [false] tt /\
  ~ exists f : unit -> bool, forall w, traces flip_sys w -> (f tt = true <-> ~ In true w).
Proof.
  assert (R : forall b, run flip_sys tt [b] tt).
  { intros b. apply run_cons with (s' := tt); [exact Logic.I|constructor]. }
  split; [apply R|]. split; [apply R|]. intros (f & H).
  assert (Tr : forall b, traces flip_sys [b]) by (intros b; exists tt, tt; split; [exact Logic.I|apply R]).
  pose proof (proj2 (H [false] (Tr false))) as A. assert (F : f tt = true) by (apply A; intros [E|[]]; discriminate E).
  apply (H [true] (Tr true)) in F. apply F. left. reflexivity.
Qed.

(** A closed instance: a cycle of two states and a third one apart. *)
Inductive three := T0 | T1 | T2.
Definition three_dec (a b : three) : {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition three_next (n : three) : list three := match n with T0 => [T1] | T1 => [T0] | T2 => [T2] end.
Lemma three_all s : In s [T0; T1; T2].
Proof. destruct s; simpl; auto. Qed.

Definition not_two (s : three) : bool := match s with T2 => false | _ => true end.

Theorem three_safe :
  proj1_sig (reach_dec three three_dec [T0] three_next [T0; T1; T2] three_all not_two) = true /\
  proj1_sig (reach_dec three three_dec [T2] three_next [T0; T1; T2] three_all not_two) = false.
Proof. split; vm_compute; reflexivity. Qed.
