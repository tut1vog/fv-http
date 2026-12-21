(** * MT03 (file MTObservation): security-relevant observations and the abstraction α

    Three layers, three types:
    - execution traces, [ITr U] for implementations and [PTr PS] for
      profiles;
    - the common observation space [Ob U], reached by [obsI] and [obsP];
    - the SD observation space [OSD SD], reached by [alpha SD] from [Ob U]
      only.

    A security definition [SecDef U] is an SD observation type, the map
    [alpha] and a safety predicate [SDsafe] on SD observations.  The
    source of α's information is its type: it reads a common observation,
    never a trace, a component or the criterion's proof.  [alpha_blind]
    states the consequence: compositions with the same observation have
    the same SD verdict, whatever their implementations, profiles or
    internal states.

    What α keeps and drops: a feature [f : Ob U -> B] is retained when it
    factors through α ([Retains]) and discarded when two observations with
    the same SD observation differ on it ([Discards]); the two exclude
    each other ([retains_not_discards]); a retained feature is constant
    on the fibres of α ([retains_fibre_const]), and the converse holds
    when α has a section on its image ([fibre_const_retains]).  The criterion
    itself is a feature: it factors through α on a set [W] of observations
    exactly when it is constant on the fibres of α in [W]
    ([crit_factors_iff]); this is [PSRealize.expressible_iff] with
    [U := Ob U], [B := OSD], [pi := alpha].

    α must not be built from [Crit].  That is a statement about how α is
    written, not about its graph: [oracle] is the security definition
    that reads [Crit] directly, and no predicate of security definitions
    that looks only at the verdicts on reachable observations separates it
    from an honest adequate one ([MTCriterion.ext_cannot_separate]).
    Independence is therefore an audit obligation on the source
    ([scripts/check-mt.sh] checks the instances), recorded in
    docs/mt-v1.md MT03. *)
From Stdlib Require Import List.
From FvHttp Require Import PFTrace PFTransfer PFExpress PSRealize MTUniverse MTSemantics.
Import ListNotations.

Record SecDef (U : Universe) := {
  OSD : Type;
  alpha : Ob U -> OSD;
  SDsafe : OSD -> Prop
}.
Arguments OSD {U}. Arguments alpha {U}. Arguments SDsafe {U}.

Section Observation.
  Variable U : Universe.

  (** S(o) := SDsafe(α(o)), the verdict SD gives a common observation. *)
  Definition SDverdict (SD : SecDef U) (o : Ob U) : Prop := SDsafe SD (alpha SD o).

  Theorem alpha_blind (SD : SecDef U) (o1 o2 : Ob U) :
    o1 = o2 -> (SDverdict SD o1 <-> SDverdict SD o2).
  Proof. intros ->. tauto. Qed.

  (** Implementation and profile traces with the same observation get the
      same SD verdict. *)
  Theorem alpha_blind_traces (PS : ProfileSpace U) (SD : SecDef U) (t : ITr U) (u : PTr PS) :
    obsI U t = obsP PS u -> (SDverdict SD (obsI U t) <-> SDverdict SD (obsP PS u)).
  Proof. intros E. rewrite E. tauto. Qed.

  (** ** Retained and discarded information *)
  Definition Retains {B} (SD : SecDef U) (f : Ob U -> B) : Prop :=
    exists g : OSD SD -> B, forall o, f o = g (alpha SD o).

  Definition Discards {B} (SD : SecDef U) (f : Ob U -> B) : Prop :=
    exists o1 o2, alpha SD o1 = alpha SD o2 /\ f o1 <> f o2.

  Theorem retains_not_discards {B} (SD : SecDef U) (f : Ob U -> B) : Retains SD f -> ~ Discards SD f.
  Proof. intros (g & G) (o1 & o2 & E & N). apply N. rewrite (G o1), (G o2), E. reflexivity. Qed.

  (** A feature is retained when it is constant on the fibres of α and the
      fibres come with a representative (a section of α on its image). *)
  Theorem fibre_const_retains {B} (SD : SecDef U) (f : Ob U -> B) (sec : OSD SD -> Ob U) :
    (forall o, alpha SD (sec (alpha SD o)) = alpha SD o) ->
    (forall o1 o2, alpha SD o1 = alpha SD o2 -> f o1 = f o2) -> Retains SD f.
  Proof.
    intros S Cst. exists (fun x => f (sec x)). intros o. apply Cst. symmetry. apply S.
  Qed.

  Theorem retains_fibre_const {B} (SD : SecDef U) (f : Ob U -> B) :
    Retains SD f -> forall o1 o2, alpha SD o1 = alpha SD o2 -> f o1 = f o2.
  Proof. intros (g & G) o1 o2 E. rewrite (G o1), (G o2), E. reflexivity. Qed.

  (** ** The criterion as a feature of observations (reuses PS) *)
  Definition CritFactors (W : Ob U -> Prop) (SD : SecDef U) : Prop :=
    exists F : OSD SD -> Prop, forall o, W o -> (Crit U o <-> F (alpha SD o)).

  Theorem crit_factors_expressible (W : Ob U -> Prop) (SD : SecDef U) :
    CritFactors W SD <-> Expressible (R := rsys W) (M := osys) (alpha SD) (Crit U).
  Proof. split; intros (F & H); exists F; exact H. Qed.

  Theorem crit_factors_iff (W : Ob U -> Prop) (SD : SecDef U) :
    CritFactors W SD <-> ConstW W (alpha SD) (Crit U).
  Proof. rewrite crit_factors_expressible. apply expressible_iff. Qed.

  (** ** The oracle definition: α is the identity, SDsafe is [Crit] *)
  Definition oracle : SecDef U := {| OSD := Ob U; alpha := fun o => o; SDsafe := Crit U |}.

  Theorem oracle_verdict o : SDverdict oracle o <-> Crit U o.
  Proof. reflexivity. Qed.
End Observation.

Arguments SDverdict {U}. Arguments Retains {U B}. Arguments Discards {U B}.
Arguments CritFactors {U}. Arguments oracle {U}.
