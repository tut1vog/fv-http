(** * SD-II-VI (file UDomain): verdicts relative to an explicit domain of
      compatible executions

    The user's RS-V review (section 二): a safety verdict must name the
    domain of executions it ranges over.  RS's [blind_pair] gives two
    executions of the same domain with the same near observation, one OK
    and one not; no predicate on the observation, computable or not,
    decides OK on that domain, while on a narrower one (Patient) the same
    observation is Safe.

    For an execution set [D], an observation map [obs] and a property
    [OK]:

    - [SafeIn D o]: every execution of [D] with observation [o] is OK, and
      there is one;
    - [ViolIn D o]: every such execution is not OK, and there is one;
    - [GapIn D o]: there are both;
    - [IllIn D o]: there is none.

    Results: [in_verdicts] (at most one of the four holds; that one holds needs
    excluded middle, which the file does not use);
    [narrow_safe] (a verdict of Safe or Viol on [D] stays on any
    [D' ⊆ D] that still has the observation); [gap_undecidable] (on a
    domain with a Gap observation no predicate of the observation equals
    OK on [D]: the abstract form of [blind_pair]); [decidable_no_gap]
    (conversely, if some predicate of the observation equals OK on [D],
    no observation is a Gap on [D]).

    The v0.2 verdicts ([UObsD], [UObsC]) are judgements of a cut; their
    domain is stated with them: the executions whose cut is the given one,
    under the gateway model they are extracted from (docs/sd-ii-vi.md,
    section 二十五). *)

Set Default Goal Selector "!".

Section Domain.
  Context {E O : Type} (obs : E -> O) (OK : E -> Prop).

  Definition SafeIn (D : E -> Prop) (o : O) : Prop :=
    (exists e, D e /\ obs e = o) /\ forall e, D e -> obs e = o -> OK e.
  Definition ViolIn (D : E -> Prop) (o : O) : Prop :=
    (exists e, D e /\ obs e = o) /\ forall e, D e -> obs e = o -> ~ OK e.
  Definition GapIn (D : E -> Prop) (o : O) : Prop :=
    (exists e, D e /\ obs e = o /\ OK e) /\ (exists e, D e /\ obs e = o /\ ~ OK e).
  Definition IllIn (D : E -> Prop) (o : O) : Prop := ~ exists e, D e /\ obs e = o.

  Theorem in_verdicts D o :
    ~ (SafeIn D o /\ ViolIn D o) /\ ~ (SafeIn D o /\ GapIn D o) /\ ~ (ViolIn D o /\ GapIn D o) /\
    (IllIn D o -> ~ SafeIn D o /\ ~ ViolIn D o /\ ~ GapIn D o).
  Proof.
    unfold SafeIn, ViolIn, GapIn, IllIn. split; [|split; [|split]].
    - intros [((e & De & Oe) & S) (_ & V)]. exact (V e De Oe (S e De Oe)).
    - intros [(_ & S) (_ & (e & De & Oe & N))]. exact (N (S e De Oe)).
    - intros [(_ & V) ((e & De & Oe & K) & _)]. exact (V e De Oe K).
    - intros I. split; [intros (X & _)|split; [intros (X & _)|intros ((e & De & Oe & _) & _)]]; try (exact (I X)). apply I. exists e. auto.
  Qed.

  Theorem narrow_safe (D D' : E -> Prop) o : (forall e, D' e -> D e) -> (exists e, D' e /\ obs e = o) ->
    (SafeIn D o -> SafeIn D' o) /\ (ViolIn D o -> ViolIn D' o).
  Proof. intros S X. split; intros (_ & H); split; [exact X| |exact X|]; intros e De Oe; apply H; auto. Qed.

  Theorem gap_undecidable D o : GapIn D o -> ~ exists J : O -> Prop, forall e, D e -> (J (obs e) <-> OK e).
  Proof.
    intros ((e1 & D1 & O1 & K1) & (e2 & D2 & O2 & K2)) (J & H).
    apply K2. apply (H e2 D2). rewrite O2. rewrite <- O1. apply (H e1 D1). exact K1.
  Qed.

  Theorem decidable_no_gap D : (exists J : O -> Prop, forall e, D e -> (J (obs e) <-> OK e)) -> forall o, ~ GapIn D o.
  Proof. intros X o G. exact (gap_undecidable D o G X). Qed.
End Domain.
