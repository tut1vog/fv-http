(** * IP35-IP36 (file IPRelRect): relative rectangular closure; soundness lifting without independence

    Intent Preservation (IP), phase III-A.  Abstract; depends only on IP
    files and Stdlib.  No axiom is used.

    IP35, the relative rectangular closure.  Write [R] for the joint
    observation of [x] and [pi_O R] for its projection on member [O]
    ([Seen S O x]).  The owner's closure [RelRect_V(R) = V ∩ Π_O pi_O R]
    is, with [V] the realisable joint observations, the set of intents
    [c] in [V] that every member observes in [x]; that set is the
    decorrelated message [IPAsym.fdec Os S x] restricted to [V].  In
    this model every intent [c : I] is realisable (dependence between
    the fields is carried by the intent space [I] and the observers
    themselves, e.g. the XOR observer [IPFDep.X3] is determined by the
    two coordinates), so the plain form is
      [FRelRect Os S x := forall c,
         (forall O, In O Os -> Seen S O x c) -> Seen S (obs_meets Os) x c]:
    every intent whose every component is observed in [x] is observed
    jointly in [x].  [relrect_fdec_exact]: it is exactly
    "R = RelRect(R)" -- the joint observation of [x] equals that of its
    decorrelation.  The form with an explicit realisability predicate
    [V : I -> Prop] is [FRelRectV V]: only intents in [V] are
    required; [relrect_v_true] ([V] = everything gives [FRelRect]);
    [relrect_v_mono] (a smaller [V], i.e. more constraints on what can
    be expressed, lets more messages qualify); [relrect_v_all].

    IP36.  [fsound_relrect_iff]: [IPAsym.FSoundLifts Os S x <-> FRelRect
    Os S x], for every family, with no independence, no decidability and
    no non-emptiness.  [fsound_v_iff] is the [V] form: soundness
    lifting towards targets whose intents all lie in [V]
    ([FSoundLiftsV]) is [FRelRectV V].  The owner's conjecture holds as
    stated.  It is close to definitional: sufficiency unfolds, and
    necessity uses one witness target, the decorrelation itself (the
    unit message whose intents are the [c] in [V] that every member
    observes in [x]), whose components are included in [x]'s.  What is
    not definitional is that [FRelRect] mentions only [S x], the
    observers and [V] -- no target space, interpretation, output, [ISub]
    or quantification over formats -- while [FSoundLifts] quantifies
    over all of them; and the comparison with the absolute condition:
    - [relrect_frect_iff]: for a non-empty jointly independent family,
      [FRelRect <-> IPFamily.FRect] (the relative closure is the
      absolute one); one direction ([frect_relrect]) needs only
      [Os <> []], the other ([relrect_frect] = [IPAsym.fdec_frect]) only
      [FIndep];
    - without independence [FRelRect] is strictly weaker than [FRect]
      (IPInstance4: on the XOR family the full message and the diagonal
      are [FRelRect] and not [FRect]; for a duplicated member, [FRect]
      fails while [FRelRect] always holds);
    - [fthin_frect]: [IPFLift.FThin -> FRect] (no hypothesis at all:
      the binary [IPRect.thin_rect] iterated), so [fthin_relrect]
      ([Os <> []]);
    - [flifts_sound]: exact lifting implies sound lifting
      ([IPFLift.FLifts -> FSoundLifts]), with no hypothesis: the witness
      for a sound output [y] is [y] joined with [x], whose member
      observations are exactly [x]'s;
    - degenerate cases: [relrect_nil] (the empty family:
      [FRelRect [] S x <-> (I -> Interpretable S x)], which is exactly
      [IPAsym.fsound_nil]), [relrect_single], [relrect_members] (only
      the set of members matters; so a duplicated member changes
      nothing, [relrect_dup]), [relrect_uninterp], [unamb_relrect]. *)
From Stdlib Require Import List Setoid.
From FvHttp Require Import IPIntent IPPreserve IPRefine IPJoint IPRect IPLift IPFamily IPFLift IPAsym.
Import ListNotations.

Section RelRect.
  Context {I : Type}.

  (** ** IP35 *)
  Definition FRelRect (Os : list (Observer I)) {M} (S : Sem M I) (x : M) : Prop :=
    forall c, (forall O, In O Os -> Seen S O x c) -> Seen S (obs_meets Os) x c.

  Definition FRelRectV (V : I -> Prop) (Os : list (Observer I)) {M} (S : Sem M I) (x : M) : Prop :=
    forall c, V c -> (forall O, In O Os -> Seen S O x c) -> Seen S (obs_meets Os) x c.

  Definition FSoundLiftsV (V : I -> Prop) (Os : list (Observer I)) {M} (S : Sem M I) (x : M) : Prop :=
    forall (M2 : Type) (S2 : Sem M2 I) (y : M2), (forall j, S2 y j -> V j) ->
      (forall O, In O Os -> ISub S2 S O y x) -> ISub S2 S (obs_meets Os) y x.

  Lemma seen_finer (O1 O2 : Observer I) {M} (S : Sem M I) x c : Finer O1 O2 -> Seen S O1 x c -> Seen S O2 x c.
  Proof. intros F (k & Sk & E). exists k. split; [exact Sk|apply F, E]. Qed.

  Theorem relrect_fdec Os {M} (S : Sem M I) x : FRelRect Os S x <-> forall c, fdec Os S x c -> Seen S (obs_meets Os) x c.
  Proof. split; intros H; exact H. Qed.

  (** "R = RelRect(R)": the joint observation of [x] is that of its decorrelation. *)
  Theorem relrect_fdec_exact Os {M} (S : Sem M I) x : FRelRect Os S x <-> IEq S (fdec Os S) (obs_meets Os) x x.
  Proof.
    split.
    - intros R. apply isub_antisym; [apply fdec_complete|]. intros i (c & Dc & E). exact (seen_sat _ _ _ _ _ (R c Dc) E).
    - intros E c Dc. exact (proj2 (E c) (seen_intro (fdec Os S) (obs_meets Os) x c Dc)).
  Qed.

  Theorem relrect_v_true Os {M} (S : Sem M I) x : FRelRectV (fun _ => True) Os S x <-> FRelRect Os S x.
  Proof. split; [intros H c; exact (H c Logic.I)|intros H c _; exact (H c)]. Qed.

  Theorem relrect_v_mono (V V' : I -> Prop) Os {M} (S : Sem M I) x :
    (forall c, V' c -> V c) -> FRelRectV V Os S x -> FRelRectV V' Os S x.
  Proof. intros Sub H c Vc. apply H, Sub, Vc. Qed.

  Theorem relrect_v_all (V : I -> Prop) Os {M} (S : Sem M I) x : FRelRect Os S x -> FRelRectV V Os S x.
  Proof. intros H c _. exact (H c). Qed.

  (** [V] is a constraint fixed in advance; chosen from [x] itself it makes the condition empty. *)
  Theorem relrect_v_self Os {M} (S : Sem M I) x : FRelRectV (Seen S (obs_meets Os) x) Os S x.
  Proof. intros c Vc _. exact Vc. Qed.

  (** ** IP36 *)
  Theorem fsound_relrect_iff Os {M} (S : Sem M I) x : FSoundLifts Os S x <-> FRelRect Os S x.
  Proof.
    split.
    - intros L c Dc. exact (L M (fdec Os S) x (fdec_comp_sub Os S x) c (seen_intro _ _ _ _ Dc)).
    - intros R M2 S2 y H i (k & Sk & E).
      apply (seen_sat _ _ _ _ _ (R k (fun O K => H O K k (seen_intro _ _ _ _ Sk))) E).
  Qed.

  Theorem fsound_v_iff (V : I -> Prop) Os {M} (S : Sem M I) x : FSoundLiftsV V Os S x <-> FRelRectV V Os S x.
  Proof.
    split.
    - intros L c Vc Dc.
      refine (L unit (fun _ c' => V c' /\ fdec Os S x c') tt (fun j H => proj1 H) _ c (seen_intro _ _ _ _ (conj Vc Dc))).
      intros O K i (c' & [_ Dc'] & E). exact (seen_sat _ _ _ _ _ (Dc' O K) E).
    - intros R M2 S2 y HV H i (k & Sk & E).
      apply (seen_sat _ _ _ _ _ (R k (HV k Sk) (fun O K => H O K k (seen_intro _ _ _ _ Sk))) E).
  Qed.

  Theorem fsound_v_true Os {M} (S : Sem M I) x : FSoundLiftsV (fun _ => True) Os S x <-> FSoundLifts Os S x.
  Proof. rewrite fsound_v_iff, relrect_v_true, fsound_relrect_iff. reflexivity. Qed.

  (** Relative and absolute closure. *)
  Theorem frect_relrect Os {M} (S : Sem M I) x : Os <> [] -> FRect S Os x -> FRelRect Os S x.
  Proof.
    intros NE R c H.
    destruct (forall2_choice (fun O k => S x k /\ oeq O k c) Os (fun O K => H O K)) as (ks & F).
    assert (Ix : Interpretable S x).
    { destruct Os as [|O Os']; [contradiction|]. destruct (H O (or_introl eq_refl)) as (k & Sk & _). exists k. exact Sk. }
    destruct (R Ix ks (Forall2_impl _ (fun O k (P : S x k /\ oeq O k c) => proj1 P) F)) as (d & Sd & G).
    exists d. split; [exact Sd|]. apply meets_oeq. intros O K.
    destruct (forall2_in _ _ _ O (forall2_and _ _ _ _ F G) K) as (b & [[_ E1] E2] & _).
    exact (o_trans O _ _ _ E2 E1).
  Qed.

  Theorem relrect_frect Os {M} (S : Sem M I) x : FIndep Os -> FRelRect Os S x -> FRect S Os x.
  Proof. intros FI R. apply fdec_frect; [exact FI|exact R]. Qed.

  Theorem relrect_frect_iff Os {M} (S : Sem M I) x : Os <> [] -> FIndep Os -> (FRelRect Os S x <-> FRect S Os x).
  Proof. intros NE FI. split; [apply relrect_frect, FI|apply frect_relrect, NE]. Qed.

  Theorem fthin_frect Os {M} (S : Sem M I) x : FThin Os S x -> FRect S Os x.
  Proof.
    intros T (k0 & S0). revert T. induction Os as [|O Os IH]; intros T ks F.
    - inversion F; subst. exists k0. split; [exact S0|constructor].
    - apply fthin_cons in T as [A B]. inversion F as [|? k ? ks' Sk F']; subst.
      destruct (IH B ks' F') as (c & Sc & G).
      destruct (thin_meets O Os S x A c k k c Sc Sk Sk Sc) as [E|E].
      + exists c. split; [exact Sc|constructor; [exact E|exact G]].
      + exists k. split; [exact Sk|constructor; [apply o_refl|]].
        apply (forall2_in_impl _ _ _ _ G). intros O' b K E'.
        exact (o_trans O' _ _ _ (proj1 (meets_oeq Os k c) E O' K) E').
  Qed.

  Theorem fthin_relrect Os {M} (S : Sem M I) x : Os <> [] -> FThin Os S x -> FRelRect Os S x.
  Proof. intros NE T. apply frect_relrect; [exact NE|apply fthin_frect, T]. Qed.

  (** Exact lifting implies sound lifting, with no hypothesis. *)
  Theorem flifts_sound Os {M} (S : Sem M I) x : FLifts Os S x -> FSoundLifts Os S x.
  Proof.
    intros L M2 S2 y H i (k & Sk & Ek).
    assert (E : forall O, In O Os -> IEq S (fun y' j => S2 y' j \/ S x j) O x y).
    { intros O K. apply isub_antisym.
      - intros j (k' & Sk' & E). exists k'. split; [right; exact Sk'|exact E].
      - intros j (k' & [Sk'|Sk'] & E).
        + exact (H O K j (ex_intro _ k' (conj Sk' E))).
        + exists k'. split; assumption. }
    exact (proj2 (L M2 _ y E i) (ex_intro _ k (conj (or_introl Sk) Ek))).
  Qed.

  Theorem flifts_relrect Os {M} (S : Sem M I) x : FLifts Os S x -> FRelRect Os S x.
  Proof. intros L. apply fsound_relrect_iff, flifts_sound, L. Qed.

  (** Degenerate cases. *)
  Theorem relrect_nil {M} (S : Sem M I) x : FRelRect [] S x <-> (I -> Interpretable S x).
  Proof. rewrite <- fsound_relrect_iff. apply fsound_nil. Qed.

  Theorem relrect_single (O : Observer I) {M} (S : Sem M I) x : FRelRect [O] S x.
  Proof.
    intros c H. destruct (H O (or_introl eq_refl)) as (k & Sk & E).
    exists k. split; [exact Sk|split; [exact E|exact Logic.I]].
  Qed.

  Theorem relrect_members Os Os' {M} (S : Sem M I) x :
    (forall O, In O Os <-> In O Os') -> FRelRect Os S x -> FRelRect Os' S x.
  Proof.
    intros H R c D. apply (seen_finer (obs_meets Os)); [apply meets_incl; intros O K; apply H, K|].
    apply R. intros O K. apply D, H, K.
  Qed.

  Theorem relrect_dup (O : Observer I) Os {M} (S : Sem M I) x : FRelRect (O :: O :: Os) S x <-> FRelRect (O :: Os) S x.
  Proof.
    split; apply relrect_members; intros O'; cbn; tauto.
  Qed.

  Theorem relrect_uninterp Os {M} (S : Sem M I) x : Os <> [] -> ~ Interpretable S x -> FRelRect Os S x.
  Proof. intros NE N. apply frect_relrect; [exact NE|apply uninterp_frect, N]. Qed.

  Theorem unamb_relrect Os {M} (S : Sem M I) x : Os <> [] -> Unambiguous S x -> FRelRect Os S x.
  Proof. intros NE U. apply frect_relrect; [exact NE|apply unamb_frect, U]. Qed.

  (** Binary form. *)
  Theorem relrect_two (O1 O2 : Observer I) {M} (S : Sem M I) x :
    Indep O1 O2 -> (FRelRect [O1; O2] S x <-> JRect O1 O2 S x).
  Proof. intros H. rewrite <- fsound_relrect_iff. apply fsound_two, H. Qed.
End RelRect.
