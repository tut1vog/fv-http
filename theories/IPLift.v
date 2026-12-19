(** * IP17-IP18 (file IPLift): the hierarchy of lifting conditions; a necessary and sufficient condition

    IP17, sufficient conditions weaker than two-sided unambiguity.
    Single-message conditions, from strongest to weakest:
      [Unambiguous S x]  (at most one intent)
      => [MUnamb S x]    (all intents agree for [O1] and for [O2];
                          [munamb_iff]: = [Unamb1 /\ Unamb2])
      => [JThin S x]     (pointwise: all agree for [O1] or all agree
                          for [O2]; implied by [Unamb1] or by [Unamb2])
      => [JRect S x]     (the fields vary independently).
    Every implication is proved ([unamb_munamb], [munamb_thin],
    [unamb1_thin], [unamb2_thin], [IPRect.thin_rect]) and strict
    ([strict_chain]: [Row] is thin and not [MUnamb]; [Full] is
    rectangular and not thin; and with observers [OA] and [obs_total]
    [Row] is [MUnamb] and ambiguous).
    Pair conditions for [x], [y] with the same component observations:
      both unambiguous ([IPRefine.meet_ieq_unamb])
      => one side unambiguous ([IPRect.unamb_l_lift])
      => one side thin ([IPRect.thin_l_lift])
      => both rectangular ([thin_pair_rect]: thinness of one side and
         equal projections make both sides thin, hence rectangular)
      => joint preservation ([IPRect.rect_lift]);
    one side rectangular gives one inclusion only ([IPRect.rect_in_sound],
    [IPRect.rect_out_complete]).  [jpair_strict]: each step is strict --
    [Row]/[Row] (thin, neither unambiguous), [Full]/[Full] (rectangular,
    neither thin), [Diag]/[Diag] (jointly equal, neither rectangular:
    rectangularity is not necessary for a given pair), [Full]/[Diag]
    (one rectangular, equal projections, not jointly equal).

    IP18, a necessary and sufficient condition.  For a fixed pair
    [(x, y)] the only exact criterion is the equality itself, so the
    question is asked of the input alone: [Lifts S1 x] -- for every
    target space, interpretation and output [y], component-wise
    preservation from [x] to [y] implies joint preservation.
    [lifts_iff]: if the observers are independent ([IPJoint.Indep]) and
    their equivalences are decidable, [Lifts S1 x <-> JThin S1 x].
    The halves and what they need:
    - [thin_lifts]: [JThin -> Lifts], no hypothesis;
    - [lifts_rect]: [Lifts -> JRect], needs [Indep] (through the
      decorrelated message [IPJoint.sdec]);
    - [lifts_nogrid]: [Lifts] excludes a 2x2 grid of distinct classes
      (k1, k2 apart for [O1], k3, k4 apart for [O2]), needs [Indep] (the
      witness is [x] with one corner of the grid removed);
    - [lifts_thin]: from [lifts_nogrid], with decidability, which turns
      "no grid" into the disjunction of [JThin].
    [lifts_needs_indep]: without [Indep] the equivalence fails (two
    copies of the identity observer on [bool]: every message lifts,
    [true]/[false] together are not thin).  [liftsinto_iff]: the same
    condition characterises outputs.  [lift_iff_thin]: the transformation
    form -- on a domain [D], every transformation to every target that
    preserves each component on [D] preserves the joint observation on
    [D] iff every input in [D] is thin.

    Why [JThin] is not a restatement of [Lifts]: it is a first-order
    property of the set [S1 x] and the two equivalences only; it does
    not mention outputs, target spaces, observations [Seen] or [IEq];
    it is checked on four intents of [x] at a time; and it says where
    ambiguity may live (in one field only).  The theorem is the
    non-trivial statement that this local condition is equivalent to a
    property quantified over all transformations and all target
    formats. *)
From Stdlib Require Import Setoid.
From FvHttp Require Import IPIntent IPPreserve IPRefine IPJoint IPRect.

Section Lift.
  Context {I : Type} (O1 O2 : Observer I).

  (** ** IP17 *)
  Definition Unamb1 {M} (S : Sem M I) (x : M) : Prop := forall k k', S x k -> S x k' -> oeq O1 k k'.
  Definition Unamb2 {M} (S : Sem M I) (x : M) : Prop := forall k k', S x k -> S x k' -> oeq O2 k k'.
  Definition MUnamb {M} (S : Sem M I) (x : M) : Prop := forall k k', S x k -> S x k' -> oeq (obs_meet O1 O2) k k'.

  Theorem munamb_iff {M} (S : Sem M I) x : MUnamb S x <-> Unamb1 S x /\ Unamb2 S x.
  Proof.
    split; [intros H; split; intros k k' A B; apply (H k k' A B)|].
    intros [A B] k k' Sk Sk'. split; [apply A|apply B]; assumption.
  Qed.

  Theorem unamb_munamb {M} (S : Sem M I) x : Unambiguous S x -> MUnamb S x.
  Proof. intros U k k' A B. rewrite (U k k' A B). apply o_refl. Qed.

  Theorem unamb1_thin {M} (S : Sem M I) x : Unamb1 S x -> JThin O1 O2 S x.
  Proof. intros U k1 k2 k3 k4 A B _ _. left. apply U; assumption. Qed.

  Theorem unamb2_thin {M} (S : Sem M I) x : Unamb2 S x -> JThin O1 O2 S x.
  Proof. intros U k1 k2 k3 k4 _ _ A B. right. apply U; assumption. Qed.

  Theorem munamb_thin {M} (S : Sem M I) x : MUnamb S x -> JThin O1 O2 S x.
  Proof. intros H. apply unamb1_thin. apply munamb_iff in H. apply H. Qed.

  Theorem thin_pair_rect {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    JThin O1 O2 S1 x -> CompEq O1 O2 S1 S2 x y -> JRect O1 O2 S1 x /\ JRect O1 O2 S2 y.
  Proof. intros T C. split; apply thin_rect; [exact T|exact (thin_transfer O1 O2 S1 S2 x y T C)]. Qed.

  (** ** IP18 *)
  Definition Lifts {M1} (S1 : Sem M1 I) (x : M1) : Prop :=
    forall (M2 : Type) (S2 : Sem M2 I) (y : M2), CompEq O1 O2 S1 S2 x y -> IEq S1 S2 (obs_meet O1 O2) x y.

  Definition LiftsInto {M2} (S2 : Sem M2 I) (y : M2) : Prop :=
    forall (M1 : Type) (S1 : Sem M1 I) (x : M1), CompEq O1 O2 S1 S2 x y -> IEq S1 S2 (obs_meet O1 O2) x y.

  Theorem thin_lifts {M} (S : Sem M I) x : JThin O1 O2 S x -> Lifts S x.
  Proof. intros T M2 S2 y C. apply thin_l_lift; assumption. Qed.

  Theorem lifts_rect {M} (S : Sem M I) x : Indep O1 O2 -> Lifts S x -> JRect O1 O2 S x.
  Proof. intros H L. apply (sdec_exact_iff O1 O2 S x H). apply (L M (sdec O1 O2 S) x (sdec_comp O1 O2 S x)). Qed.

  Theorem lifts_nogrid {M} (S : Sem M I) x : Indep O1 O2 -> Lifts S x ->
    forall k1 k2 k3 k4, S x k1 -> S x k2 -> S x k3 -> S x k4 -> ~ oeq O1 k1 k2 -> ~ oeq O2 k3 k4 -> False.
  Proof.
    intros H L k1 k2 k3 k4 H1 H2 H3 H4 N1 N2.
    pose proof (lifts_rect S x H L) as R.
    pose (S' := fun (_ : unit) k => S x k /\ ~ (oeq O1 k k1 /\ oeq O2 k k4)).
    assert (C : CompEq O1 O2 S S' x tt).
    { split; apply isub_antisym; rewrite isub_lift.
      - intros k Sk. destruct (R k k3 Sk H3) as (c & Sc & C1 & C2).
        exists c. split; [split; [exact Sc|intros [_ D]; apply N2; exact (o_tri' O2 _ _ _ C2 D)]|exact (o_sym O1 _ _ C1)].
      - intros k [Sk _]. exists k. split; [exact Sk|apply o_refl].
      - intros k Sk. destruct (R k2 k H2 Sk) as (c & Sc & C1 & C2).
        exists c. split; [split; [exact Sc|intros [D _]; apply N1; exact (o_tri' O1 _ _ _ D C1)]|exact (o_sym O2 _ _ C2)].
      - intros k [Sk _]. exists k. split; [exact Sk|apply o_refl]. }
    pose proof (L unit S' tt C) as E.
    destruct (R k1 k4 H1 H4) as (c & Sc & C1 & C2).
    destruct (proj1 (E c) (seen_intro _ _ _ _ Sc)) as (d & [Sd N] & D1 & D2).
    apply N. split; [exact (o_trans O1 _ _ _ D1 C1)|exact (o_trans O2 _ _ _ D2 C2)].
  Qed.

  Theorem lifts_thin {M} (S : Sem M I) x : Indep O1 O2 ->
    (forall i j, oeq O1 i j \/ ~ oeq O1 i j) -> (forall i j, oeq O2 i j \/ ~ oeq O2 i j) ->
    Lifts S x -> JThin O1 O2 S x.
  Proof.
    intros H D1 D2 L k1 k2 k3 k4 H1 H2 H3 H4.
    destruct (D1 k1 k2) as [E|N1]; [left; exact E|].
    destruct (D2 k3 k4) as [E|N2]; [right; exact E|].
    exfalso. exact (lifts_nogrid S x H L k1 k2 k3 k4 H1 H2 H3 H4 N1 N2).
  Qed.

  Theorem lifts_iff {M} (S : Sem M I) x : Indep O1 O2 ->
    (forall i j, oeq O1 i j \/ ~ oeq O1 i j) -> (forall i j, oeq O2 i j \/ ~ oeq O2 i j) ->
    (Lifts S x <-> JThin O1 O2 S x).
  Proof. intros H D1 D2. split; [apply lifts_thin; assumption|apply thin_lifts]. Qed.

  Theorem liftsinto_iff {M} (S : Sem M I) y : LiftsInto S y <-> Lifts S y.
  Proof.
    split; intros L M' S' x C; apply ieq_sym, L, compeq_sym, C.
  Qed.

  Theorem lift_iff_thin {M1} (S1 : Sem M1 I) (D : M1 -> Prop) : Indep O1 O2 ->
    (forall i j, oeq O1 i j \/ ~ oeq O1 i j) -> (forall i j, oeq O2 i j \/ ~ oeq O2 i j) ->
    ((forall x, D x -> JThin O1 O2 S1 x) <->
     forall (M2 : Type) (S2 : Sem M2 I) (T : Trans M1 M2),
       IPOn S1 S2 O1 D T -> IPOn S1 S2 O2 D T -> IPOn S1 S2 (obs_meet O1 O2) D T).
  Proof.
    intros H D1 D2. split.
    - intros Th M2 S2 T A B x y Dx Txy. apply thin_l_lift; [apply Th, Dx|split; [apply A|apply B]; assumption].
    - intros K x Dx. apply lifts_thin; try assumption. intros M2 S2 y [A B].
      apply (K M2 S2 (fun x' y' => x' = x /\ y' = y)); [| |exact Dx|split; reflexivity].
      + intros x' y' _ [-> ->]. exact A.
      + intros x' y' _ [-> ->]. exact B.
  Qed.
End Lift.

(** ** Strictness *)
Theorem strict_chain :
  JThin OA OB sshape Row /\ ~ MUnamb OA OB sshape Row /\
  JRect OA OB sshape Full /\ ~ JThin OA OB sshape Full /\
  MUnamb OA (obs_total _) sshape Row /\ ~ Unambiguous sshape Row.
Proof.
  split; [apply unamb1_thin; intros k k' A B; cbn in *; congruence|]. split.
  { intros H. destruct (H (false, false) (false, true) eq_refl eq_refl) as [_ E]. discriminate E. }
  split; [exact full_rect|]. split.
  { intros T. destruct (T (false, false) (true, false) (false, false) (false, true) Logic.I Logic.I Logic.I Logic.I) as [E|E];
      discriminate E. }
  split; [intros k k' A B; split; [cbn in *; congruence|exact Logic.I]|].
  intros U. discriminate (U (false, false) (false, true) eq_refl eq_refl).
Qed.

Theorem jpair_strict :
  (JThin OA OB sshape Row /\ ~ Unambiguous sshape Row) /\
  (JRect OA OB sshape Full /\ ~ JThin OA OB sshape Full) /\
  (IEq sshape sshape (obs_meet OA OB) Diag Diag /\ ~ JRect OA OB sshape Diag) /\
  (JRect OA OB sshape Full /\ CompEq OA OB sshape sshape Full Diag /\ ~ IEq sshape sshape (obs_meet OA OB) Full Diag).
Proof.
  destruct strict_chain as (A & _ & B & C & _ & D).
  destruct one_rect_not_exact as (_ & E & F & _ & G).
  split; [auto|]. split; [auto|]. split; [split; [apply ieq_refl|exact E]|].
  split; [exact B|]. split; [exact F|]. intros H. apply G. apply ieq_isub in H. apply H.
Qed.

(** [Indep] cannot be dropped from [lifts_iff]. *)
Theorem lifts_needs_indep :
  Lifts (obs_eq bool) (obs_eq bool) (fun (_ : unit) (_ : bool) => True) tt /\
  ~ JThin (obs_eq bool) (obs_eq bool) (fun (_ : unit) (_ : bool) => True) tt /\
  ~ Indep (obs_eq bool) (obs_eq bool).
Proof.
  split; [|split].
  - intros M2 S2 y [A _]. refine (ieq_finer (obs_eq bool) _ _ _ _ _ _ A). intros i j E. split; exact E.
  - intros T. destruct (T true false true false Logic.I Logic.I Logic.I Logic.I) as [E|E]; discriminate E.
  - intros H. destruct (H true false) as (c & E1 & E2). cbn in *. congruence.
Qed.

(** IP18 on the running example: [Row] lifts, [Full] does not ([Diag] is the witness). *)
Theorem shape_lifts : Lifts OA OB sshape Row /\ ~ Lifts OA OB sshape Full.
Proof.
  split; [apply thin_lifts, (proj1 strict_chain)|].
  intros L. destruct jpair_strict as (_ & _ & _ & _ & C & N). exact (N (L _ sshape Diag C)).
Qed.
