(** * MT01 (file MTUniverse): the research universe

    The central question of fv-http (README, "Why fv-http?") quantifies a
    Profile space, a smuggling definition and a decision procedure.  Its
    truth is relative to objects that must be fixed first, independently
    of every candidate: the implementations under study, the ways they are
    composed, the environments, what their executions are, the common
    security-relevant observations, and an independent security criterion.
    A [Universe] packs exactly these objects and nothing else:

    - [Impl], [InDom]: the implementation space 𝓘, a carrier with a domain
      predicate, so that a restricted sub-domain is the same universe with
      a smaller [InDom] ([restrict]);
    - [Env], [EnvOK]: environments and deployment conditions 𝓔;
    - [Ctx], [arity], [LegalCtx]: composition contexts; 𝓒_n is the legal
      contexts of arity n.  A context is a shape (how n components are
      wired), not a component: the same context is read by the
      implementation semantics here and by every Profile semantics
      ([MTSemantics]), so the two never mix types;
    - [ITr], [IExec]: concrete execution traces 𝓣 of a composition of
      implementations in an environment;
    - [Ob], [obsI]: the common security-relevant observation space 𝓞 and
      the observation of a concrete trace;
    - [Crit]: the independent security criterion Q on observations.

    No field mentions a Profile, an SD notion or a decision procedure:
    this file requires nothing from FvHttp ([scripts/check-mt.sh]).

    Legal compositions ([LegalI]) are explicit: a legal context, arity at
    least one, as many components as the arity, every component in the
    domain, an admissible environment.  [NonEmpty] lists the non-emptiness
    conditions one by one; MT09 shows what is lost without each. *)
From Stdlib Require Import List.
Import ListNotations.

Record Universe := {
  Impl : Type;
  InDom : Impl -> Prop;
  Env : Type;
  EnvOK : Env -> Prop;
  Ctx : Type;
  arity : Ctx -> nat;
  LegalCtx : Ctx -> Prop;
  ITr : Type;
  IExec : Ctx -> list Impl -> Env -> ITr -> Prop;
  Ob : Type;
  obsI : ITr -> Ob;
  Crit : Ob -> Prop
}.

Section Universe.
  Variable U : Universe.

  (** ** Legal compositions of implementations *)
  Definition LegalI (C : Ctx U) (cs : list (Impl U)) (e : Env U) : Prop :=
    LegalCtx U C /\ 1 <= arity U C /\ length cs = arity U C /\ Forall (InDom U) cs /\ EnvOK U e.

  (** Observations a composition can produce, and its safety under the
      criterion: every trace's observation satisfies [Crit]. *)
  Definition IObs (C : Ctx U) (cs : list (Impl U)) (e : Env U) (o : Ob U) : Prop :=
    exists t, IExec U C cs e t /\ obsI U t = o.

  Definition ISafe (C : Ctx U) (cs : list (Impl U)) (e : Env U) : Prop :=
    forall t, IExec U C cs e t -> Crit U (obsI U t).

  Definition IViol (C : Ctx U) (cs : list (Impl U)) (e : Env U) : Prop :=
    exists t, IExec U C cs e t /\ ~ Crit U (obsI U t).

  (** Observations reachable by some legal composition. *)
  Definition IReach (o : Ob U) : Prop :=
    exists C cs e, LegalI C cs e /\ IObs C cs e o.

  Theorem isafe_iobs C cs e : ISafe C cs e <-> forall o, IObs C cs e o -> Crit U o.
  Proof.
    split.
    - intros S o (t & T & <-). exact (S t T).
    - intros S t T. apply S. exists t. auto.
  Qed.

  Theorem isafe_not_iviol C cs e : ISafe C cs e -> ~ IViol C cs e.
  Proof. intros S (t & T & N). exact (N (S t T)). Qed.

  Theorem legal_member C cs e i : LegalI C cs e -> In i cs -> InDom U i.
  Proof. intros (_ & _ & _ & F & _) I. rewrite Forall_forall in F. exact (F i I). Qed.

  Theorem legal_nonempty C cs e : LegalI C cs e -> exists i, In i cs /\ InDom U i.
  Proof.
    intros L. destruct L as (Lc & A & E & F & Ok). destruct cs as [|i cs'].
    - cbn in E. rewrite <- E in A. inversion A.
    - exists i. split; [left; reflexivity|]. inversion F. assumption.
  Qed.

  (** ** Non-emptiness, condition by condition *)
  Record NonEmpty : Prop := {
    ne_dom : exists i, InDom U i;
    ne_ctx : exists C, LegalCtx U C /\ 1 <= arity U C;
    ne_env : exists e, EnvOK U e;
    ne_trace : exists C cs e t, LegalI C cs e /\ IExec U C cs e t
  }.

  (** The criterion is non-trivial at the level of the universe: some
      legal composition is safe and has a trace, and some legal
      composition has a violating trace.  Nothing requires a single
      system to have both kinds of behaviour. *)
  Definition CritNonTrivial : Prop :=
    (exists C cs e t, LegalI C cs e /\ IExec U C cs e t /\ ISafe C cs e) /\
    (exists C cs e, LegalI C cs e /\ IViol C cs e).

  Theorem nontrivial_nonempty : CritNonTrivial -> NonEmpty.
  Proof.
    intros ((C & cs & e & t & L & T & _) & _).
    destruct (legal_nonempty C cs e L) as (i & _ & D).
    destruct L as (Lc & A & E & F & Ok).
    constructor.
    - exists i. exact D.
    - exists C. auto.
    - exists e. exact Ok.
    - exists C, cs, e, t. split; [exact (conj Lc (conj A (conj E (conj F Ok))))|exact T].
  Qed.

  (** Universe-level non-triviality gives two reachable observations that
      the criterion separates; in particular [obsI] is not constant on
      reachable traces and [Crit] is neither constantly true nor
      constantly false there. *)
  Theorem nontrivial_separates : CritNonTrivial ->
    exists o1 o2, IReach o1 /\ IReach o2 /\ Crit U o1 /\ ~ Crit U o2.
  Proof.
    intros ((C & cs & e & t & L & T & S) & (C' & cs' & e' & L' & t' & T' & N)).
    exists (obsI U t), (obsI U t'). repeat split.
    - exists C, cs, e. split; [exact L|exists t; auto].
    - exists C', cs', e'. split; [exact L'|exists t'; auto].
    - exact (S t T).
    - exact N.
  Qed.

  Theorem nontrivial_obs_not_const : CritNonTrivial ->
    exists o1 o2, IReach o1 /\ IReach o2 /\ o1 <> o2.
  Proof.
    intros H. destruct (nontrivial_separates H) as (o1 & o2 & R1 & R2 & C1 & C2).
    exists o1, o2. repeat split; auto. intros ->. exact (C2 C1).
  Qed.
End Universe.

Arguments LegalI {U}. Arguments IObs {U}. Arguments ISafe {U}. Arguments IViol {U}.
Arguments IReach {U}. Arguments CritNonTrivial {U}.

(** ** Sub-domains

    A restricted domain is the same universe with a smaller [InDom]; the
    contexts, environments, traces, observations and the criterion are
    unchanged.  The restriction is part of the universe, so it is fixed
    before any candidate Profile space. *)
Definition restrict (U : Universe) (W : Impl U -> Prop) : Universe := {|
  Impl := Impl U;
  InDom := fun i => InDom U i /\ W i;
  Env := Env U;
  EnvOK := EnvOK U;
  Ctx := Ctx U;
  arity := arity U;
  LegalCtx := LegalCtx U;
  ITr := ITr U;
  IExec := IExec U;
  Ob := Ob U;
  obsI := obsI U;
  Crit := Crit U
|}.

Theorem legal_restrict U W C cs e : @LegalI (restrict U W) C cs e -> @LegalI U C cs e.
Proof.
  intros (Lc & A & E & F & Ok). refine (conj Lc (conj A (conj E (conj _ Ok)))).
  rewrite Forall_forall in *. intros i I. exact (proj1 (F i I)).
Qed.

Theorem ireach_restrict U W o : @IReach (restrict U W) o -> @IReach U o.
Proof. intros (C & cs & e & L & O). exists C, cs, e. split; [exact (legal_restrict U W C cs e L)|exact O]. Qed.

Theorem restrict_full U C cs e : @LegalI U C cs e <-> @LegalI (restrict U (fun _ => True)) C cs e.
Proof.
  split; intros (Lc & A & E & F & Ok); refine (conj Lc (conj A (conj E (conj _ Ok))));
    rewrite Forall_forall in *; intros i I; [split; [exact (F i I)|exact Logic.I]|exact (proj1 (F i I))].
Qed.

(** The empty restriction has no legal composition at all. *)
Theorem restrict_empty_no_legal U C cs e : ~ @LegalI (restrict U (fun _ => False)) C cs e.
Proof.
  intros L. destruct (legal_nonempty (restrict U (fun _ => False)) C cs e L) as (i & _ & _ & F). exact F.
Qed.
