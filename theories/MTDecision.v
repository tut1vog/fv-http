(** * MT08 (file MTDecision): effective presentation and decidability

    A presentation [Pres U PS] is a type of codes [Code], a validity
    predicate [Valid] and three decoding functions to a context, a list of
    profiles and an environment.  It is

    - sound ([PresSound]) when valid codes decode to legal profile
      compositions,
    - complete ([PresComplete]) when every legal profile composition, of
      every arity, has a valid code,
    - effective in validity ([ValidDec]) when validity is decided by a
      boolean function.

    [Decidable D] for [D : Code -> bool]: on every valid code, [D] answers
    [true] exactly when the decoded composition is SD safe ([SafeCode]).
    D is a Rocq function on codes: total by construction; that it is an
    algorithm is the meta-level reading of a closed, axiom-free term on a
    first-order code type (the instances check this with Print
    Assumptions).  A function variable in a hypothesis is not such a term,
    which is why no theorem here takes an arbitrary decider as a premise
    without constructing it.

    Four notions are kept apart:

    | notion | here |
    | logical decidability | [LogicalDec]: each valid code is safe or not ([lem_logical]: excluded middle gives it for free, so it is no evidence of an algorithm) |
    | effective decidability | [Decidable D] ([decidable_logical]: it implies the logical form) |
    | bounded decidability | [BoundedDec] on traces up to a size; [all_bounds_safe]: safety is the conjunction over all bounds, so bounds alone give no decider; [bounded_cutoff]: a computable cutoff does |
    | finite-trace decidability | [Enum]: an enumeration of the traces of each valid code with a decidable verdict gives a decider ([enum_decidable]) |

    [decidable_uniform] is the README's quantifier form: one D for every
    arity, legal context and profile list.  Finitely many profiles do not
    give finitely many traces: [count_not_finite] has one profile in one
    context with a trace of every length.  That profile is a one-state
    loop: the trace set is infinite, the state space is not.  Infinite
    trace sets and infinite state spaces are different measures, and
    neither is the size of the domain (MTToy has an infinite domain and
    one trace per input).  Finite-state presentations and the full
    decidability classification are MT-IV. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import PFLogic MTUniverse MTSemantics MTObservation MTAdequacy.
Import ListNotations.

Record Pres (U : Universe) (PS : ProfileSpace U) := {
  Code : Type;
  Valid : Code -> Prop;
  dctx : Code -> Ctx U;
  dprof : Code -> list (Prof PS);
  denv : Code -> Env U
}.
Arguments Code {U PS}. Arguments Valid {U PS}. Arguments dctx {U PS}. Arguments dprof {U PS}. Arguments denv {U PS}.

Section Decision.
  Variables (U : Universe) (PS : ProfileSpace U) (SD : SecDef U) (pr : Pres U PS).

  Definition PresSound : Prop := forall x, Valid pr x -> LegalP (dctx pr x) (dprof pr x) (denv pr x).
  Definition PresComplete : Prop :=
    forall C ps e, LegalP C ps e -> exists x, Valid pr x /\ dctx pr x = C /\ dprof pr x = ps /\ denv pr x = e.
  Definition ValidDec : Prop := exists vd : Code pr -> bool, forall x, vd x = true <-> Valid pr x.

  Definition SafeCode (x : Code pr) : Prop := SDSafeP SD (dctx pr x) (dprof pr x) (denv pr x).

  Definition Decidable (D : Code pr -> bool) : Prop := forall x, Valid pr x -> (D x = true <-> SafeCode x).
  Definition LogicalDec : Prop := forall x, Valid pr x -> SafeCode x \/ ~ SafeCode x.

  Theorem decidable_logical D : Decidable D -> LogicalDec.
  Proof.
    intros H x V. destruct (D x) eqn:E.
    - left. apply (H x V), E.
    - right. intros S. apply (H x V) in S. congruence.
  Qed.

  Theorem lem_logical (XM : LEM) : LogicalDec.
  Proof. intros x _. apply XM. Qed.

  Theorem decidable_uniform D : Decidable D -> PresComplete ->
    forall n C (ps : list (Prof PS)) e, arity U C = n -> LegalP C ps e ->
      exists x, Valid pr x /\ (D x = true <-> SDSafeP SD C ps e).
  Proof.
    intros H Cp n C ps e _ L. destruct (Cp C ps e L) as (x & V & E1 & E2 & E3).
    exists x. split; [exact V|]. rewrite (H x V). unfold SafeCode. rewrite E1, E2, E3. reflexivity.
  Qed.

  (** A complete and sound presentation with an adequate SD and a decider
      decides the criterion on every legal profile composition. *)
  Theorem decidable_crit D : Adequate PS SD -> Decidable D -> PresComplete ->
    forall C (ps : list (Prof PS)) e, LegalP C ps e -> exists x, Valid pr x /\ (D x = true <-> PSafe C ps e).
  Proof.
    intros A H Cp C ps e L. destruct (decidable_uniform D H Cp _ C ps e eq_refl L) as (x & V & E).
    exists x. split; [exact V|]. rewrite E. symmetry. exact (adequate_system U PS SD C ps e A L).
  Qed.

  (** ** Bounded decidability *)
  Variable size : PTr PS -> nat.

  Definition SafeUpTo (k : nat) (x : Code pr) : Prop :=
    forall t, PExec PS (dctx pr x) (dprof pr x) (denv pr x) t -> size t <= k -> SDverdict SD (obsP PS t).

  Definition BoundedDec (Db : nat -> Code pr -> bool) : Prop :=
    forall k x, Valid pr x -> (Db k x = true <-> SafeUpTo k x).

  Theorem all_bounds_safe x : (forall k, SafeUpTo k x) <-> SafeCode x.
  Proof.
    split.
    - intros H t T. exact (H (size t) t T (le_n _)).
    - intros H k t T _. exact (H t T).
  Qed.

  Definition Cutoff (B : Code pr -> nat) : Prop := forall x, Valid pr x -> SafeUpTo (B x) x -> SafeCode x.

  Theorem bounded_cutoff Db B : BoundedDec Db -> Cutoff B -> Decidable (fun x => Db (B x) x).
  Proof.
    intros H Co x V. rewrite (H (B x) x V). split.
    - exact (Co x V).
    - intros S. apply all_bounds_safe, S.
  Qed.

  (** ** Finitely many traces *)
  Definition Enum (en : Code pr -> list (PTr PS)) : Prop :=
    forall x, Valid pr x -> forall t, PExec PS (dctx pr x) (dprof pr x) (denv pr x) t <-> In t (en x).

  Definition VerdictDec (vb : PTr PS -> bool) : Prop := forall t, vb t = true <-> SDverdict SD (obsP PS t).

  Theorem enum_decidable en vb : Enum en -> VerdictDec vb -> Decidable (fun x => forallb vb (en x)).
  Proof.
    intros En Vb x V. rewrite forallb_forall. split.
    - intros H t T. apply Vb, H, (En x V), T.
    - intros H t I. apply Vb, H, (En x V), I.
  Qed.
End Decision.

Arguments PresSound {U PS}. Arguments PresComplete {U PS}. Arguments ValidDec {U PS}.
Arguments SafeCode {U PS} SD {pr}. Arguments Decidable {U PS} SD pr. Arguments LogicalDec {U PS} SD pr.

(** ** Finite compositions, infinite trace sets *)
Definition ucount : Universe := {|
  Impl := unit; InDom := fun _ => True;
  Env := unit; EnvOK := fun _ => True;
  Ctx := unit; arity := fun _ => 1; LegalCtx := fun _ => True;
  ITr := nat; IExec := fun _ _ _ _ => True;
  Ob := nat; obsI := fun t => t;
  Crit := fun _ => True
|}.

(** One profile whose runs, recorded by their length, have every length
    (a one-state loop). *)
Definition pcount : ProfileSpace ucount :=
  Build_ProfileSpace ucount unit (fun _ => True) nat (fun _ _ _ _ => True) (fun t => t).

Lemma in_le_max (l : list nat) t : In t l -> t <= fold_right max 0 l.
Proof. induction l as [|a l IH]; cbn; [intros []|intros [<-|I]; [lia|specialize (IH I); lia]]. Qed.

Theorem count_not_finite :
  LegalP (PS := pcount) tt [tt] tt /\
  forall l : list nat, ~ (forall t, PExec pcount tt [tt] tt t <-> In t l).
Proof.
  split.
  - refine (conj Logic.I (conj (le_n 1) (conj eq_refl (conj _ Logic.I)))). repeat constructor.
  - intros l H. pose proof (in_le_max l _ (proj1 (H (S (fold_right max 0 l))) Logic.I)). lia.
Qed.
