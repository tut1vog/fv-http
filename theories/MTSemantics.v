(** * MT02 (file MTSemantics): implementation and Profile semantics, two levels

    A [ProfileSpace U] is a candidate 𝓟 for a fixed universe [U]: a
    carrier of profiles with a membership predicate [InP], its own trace
    type [PTr], its own execution relation [PExec] over the contexts and
    environments of [U], and an observation map [obsP] into the common
    observation space [Ob U].  Implementations and profiles never share
    a trace or state type; they meet only in [Ob U].

    The file keeps four things apart:
    1. what implementations allow: [IExec], [IObs] (MTUniverse);
    2. what profiles allow: [PExec], [PObs];
    3. a correspondence of single components: a relation
       [Impl U -> Prof PS -> Prop];
    4. a correspondence of compositions: [Forall2 R] on the component
       lists, read in the same context and environment, compared by
       observation sets ([ObsLeIP], [ObsLePI], [ObsEqv]).

    Exec_I(C, I, e) and Exec_P(C, P, e) of MT02 are [IExec U C cs e] and
    [PExec PS C ps e].  P3, PC and PES semantics enter as instances
    ([MTBridge]); no HTTP execution model is defined here. *)
From Stdlib Require Import List.
From FvHttp Require Import MTUniverse.
Import ListNotations.

Record ProfileSpace (U : Universe) := {
  Prof : Type;
  InP : Prof -> Prop;
  PTr : Type;
  PExec : Ctx U -> list Prof -> Env U -> PTr -> Prop;
  obsP : PTr -> Ob U
}.
Arguments Prof {U}. Arguments InP {U}. Arguments PTr {U}. Arguments PExec {U}. Arguments obsP {U}.

Section Semantics.
  Variables (U : Universe) (PS : ProfileSpace U).

  (** ** Profile compositions *)
  Definition LegalP (C : Ctx U) (ps : list (Prof PS)) (e : Env U) : Prop :=
    LegalCtx U C /\ 1 <= arity U C /\ length ps = arity U C /\ Forall (InP PS) ps /\ EnvOK U e.

  Definition PObs (C : Ctx U) (ps : list (Prof PS)) (e : Env U) (o : Ob U) : Prop :=
    exists t, PExec PS C ps e t /\ obsP PS t = o.

  Definition PSafe (C : Ctx U) (ps : list (Prof PS)) (e : Env U) : Prop :=
    forall t, PExec PS C ps e t -> Crit U (obsP PS t).

  Definition PViol (C : Ctx U) (ps : list (Prof PS)) (e : Env U) : Prop :=
    exists t, PExec PS C ps e t /\ ~ Crit U (obsP PS t).

  (** Observations reachable by some legal profile composition: the
      domain on which adequacy (MT07) is stated. *)
  Definition PReach (o : Ob U) : Prop :=
    exists C ps e, LegalP C ps e /\ PObs C ps e o.

  Theorem psafe_pobs C ps e : PSafe C ps e <-> forall o, PObs C ps e o -> Crit U o.
  Proof.
    split.
    - intros S o (t & T & <-). exact (S t T).
    - intros S t T. apply S. exists t. auto.
  Qed.

  (** ** Correspondences *)
  Definition Corr : Type := Impl U -> Prof PS -> Prop.

  (** Observation inclusion and equivalence of a composition of
      implementations and a composition of profiles in the same context
      and environment. *)
  Definition ObsLeIP C cs ps e : Prop := forall o, IObs C cs e o -> PObs C ps e o.
  Definition ObsLePI C cs ps e : Prop := forall o, PObs C ps e o -> IObs C cs e o.
  Definition ObsEqv C cs ps e : Prop := forall o, IObs C cs e o <-> PObs C ps e o.

  Theorem obseqv_iff C cs ps e : ObsEqv C cs ps e <-> ObsLeIP C cs ps e /\ ObsLePI C cs ps e.
  Proof.
    split.
    - intros H. split; intros o; apply H.
    - intros (A & B) o. split; [apply A|apply B].
  Qed.

  (** A component relation keeps legality when it sends domain members to
      members of the space; the context and environment are shared. *)
  Definition DomPreserving (R : Corr) : Prop := forall i p, R i p -> InDom U i -> InP PS p.

  Theorem legal_lift (R : Corr) C cs ps e :
    DomPreserving R -> Forall2 R cs ps -> LegalI C cs e -> LegalP C ps e.
  Proof.
    intros DP F (Lc & A & E & D & Ok). refine (conj Lc (conj A (conj _ (conj _ Ok)))).
    - rewrite <- (Forall2_length F). exact E.
    - clear Lc A E Ok. induction F as [|i p cs' ps' Rip F IH]; constructor.
      + inversion D. exact (DP i p Rip H1).
      + inversion D. exact (IH H2).
  Qed.

  (** Finite choice: a relation total on the domain lifts to every legal
      composition.  Constructive: the conclusion is a proposition. *)
  Theorem lift_total (R : Corr) cs :
    (forall i, InDom U i -> exists p, R i p) -> Forall (InDom U) cs -> exists ps, Forall2 R cs ps.
  Proof.
    intros T F. induction F as [|i cs' Di F IH].
    - exists []. constructor.
    - destruct (T i Di) as (p & Rp). destruct IH as (ps & Fp). exists (p :: ps). constructor; assumption.
  Qed.

  Theorem lift_fun (f : Impl U -> Prof PS) cs : Forall2 (fun i p => p = f i) cs (map f cs).
  Proof. induction cs as [|i cs IH]; constructor; [reflexivity|exact IH]. Qed.
End Semantics.

Arguments LegalP {U PS}. Arguments PObs {U PS}. Arguments PSafe {U PS}. Arguments PViol {U PS}.
Arguments PReach {U PS}. Arguments ObsLeIP {U PS}. Arguments ObsLePI {U PS}. Arguments ObsEqv {U PS}.
Arguments DomPreserving {U PS}.
