(** * IP14-IP16 (file IPRect): rectangular closure; component-wise to joint preservation

    IP14, rectangularity.  The rectangular closure of a message's joint
    observation is the product of its projections,
    [JRClo S x i j := Seen S O1 x i /\ Seen S O2 x j]; it always
    contains the joint observation ([jseen_rclo]) and has the same
    projections ([rclo_proj_l], [rclo_proj_r]).  [JRect S x]: for any
    two intents [k], [k'] of [x] some intent of [x] agrees with [k] for
    [O1] and with [k'] for [O2] -- the two fields of [x]'s intents vary
    independently.  It is a condition on [S x] alone, and it is exactly
    "the joint observation equals its rectangular closure" ([jrect_iff]).
    Degenerate and easy cases: an uninterpretable message is rectangular
    ([uninterp_rect]: the empty relation is a product), and so is an
    unambiguous one ([unamb_rect]); deterministic interpretations are
    ([fsem_rect]).  The decorrelation of IP13 is rectangular when the
    observers are independent ([sdec_rect]), and it is exact (invents no
    joint intent) iff the message is rectangular ([sdec_exact_iff]).
    Hence rectangular observations are a maximal class on which the
    projections determine the joint observation ([rect_maximal]: any
    non-rectangular message has a rectangular message with the same
    projections and a different joint observation).

    IP15.  The core inclusion lemma [isub_rect]: if each component
    observation of [x] is included in [y]'s and [y] is rectangular, the
    joint observation of [x] is included in [y]'s.  Hence [rect_lift]:
    both rectangular, component-wise preservation implies joint
    preservation ([rect_lift_iff]: and conversely, by IP12).
    Transformation forms: [ip_exact_rect], [ip_sound_rect] (needs only
    rectangular inputs), [ip_complete_rect] (needs only rectangular
    outputs).

    IP16, one-sided conditions.
    - One-sided rectangularity recovers one direction only:
      [rect_in_sound] (rectangular input: the output invents no joint
      intent, IPSound for the meet observer), [rect_out_complete]
      (rectangular output: no joint intent lost, IPComplete).
      [one_rect_not_exact]: the full square [Full] (rectangular) and the
      diagonal [Diag] have the same projections; the joint inclusion
      holds one way and not the other.
    - One-sided unambiguity does suffice for exact joint preservation
      ([unamb_l_lift], [unamb_r_lift]; IP-I's [meet_ieq_unamb] needed
      both sides), because of a stronger one-sided condition:
      [JThin S x], any two intents of [x] agree for [O1], or any two
      agree for [O2] (pointwise: for all k1 k2 k3 k4 of [x],
      k1 ~1 k2 or k3 ~2 k4).  Thinness passes through equal projections
      ([thin_transfer]) and implies rectangularity ([thin_rect]), so
      [thin_l_lift], [thin_r_lift]: one thin side is enough.

    The running example [sshape] on [bool * bool] with the coordinate
    observers [OA], [OB]: [Pt] (one intent), [Row] (first coordinate
    fixed), [Full] (all four), [Diag], [Anti] (IP-I's correlated pair). *)
From Stdlib Require Import Setoid Bool.
From FvHttp Require Import IPIntent IPPreserve IPRefine IPJoint.

Section Rect.
  Context {I : Type} (O1 O2 : Observer I).

  (** ** IP14 *)
  Definition JRClo {M} (S : Sem M I) (x : M) (i j : I) : Prop := Seen S O1 x i /\ Seen S O2 x j.

  Definition JRect {M} (S : Sem M I) (x : M) : Prop :=
    forall k k', S x k -> S x k' -> exists c, S x c /\ oeq O1 c k /\ oeq O2 c k'.

  Lemma jseen_rclo {M} (S : Sem M I) x i j : JSeen O1 O2 S x i j -> JRClo S x i j.
  Proof. intros (k & Sk & A & B). split; exists k; split; assumption. Qed.

  Lemma rclo_proj_l {M} (S : Sem M I) x i : (exists j, JRClo S x i j) <-> Seen S O1 x i.
  Proof.
    split; [intros (j & H & _); exact H|]. intros H. destruct H as (k & Sk & E).
    exists k. split; [exists k; split; assumption|apply seen_intro, Sk].
  Qed.

  Lemma rclo_proj_r {M} (S : Sem M I) x j : (exists i, JRClo S x i j) <-> Seen S O2 x j.
  Proof.
    split; [intros (i & _ & H); exact H|]. intros H. destruct H as (k & Sk & E).
    exists k. split; [apply seen_intro, Sk|exists k; split; assumption].
  Qed.

  Theorem jrect_iff {M} (S : Sem M I) x : JRect S x <-> forall i j, JRClo S x i j -> JSeen O1 O2 S x i j.
  Proof.
    split.
    - intros R i j [(k & Sk & A) (k' & Sk' & B)]. destruct (R k k' Sk Sk') as (c & Sc & C & D).
      exists c. split; [exact Sc|split; [exact (o_trans O1 _ _ _ C A)|exact (o_trans O2 _ _ _ D B)]].
    - intros H k k' Sk Sk'. destruct (H k k' (conj (seen_intro _ _ _ _ Sk) (seen_intro _ _ _ _ Sk'))) as (c & Sc & A & B).
      exists c. auto.
  Qed.

  Theorem uninterp_rect {M} (S : Sem M I) x : ~ Interpretable S x -> JRect S x.
  Proof. intros N k k' Sk. exfalso. apply N. exists k. exact Sk. Qed.

  Theorem unamb_rect {M} (S : Sem M I) x : Unambiguous S x -> JRect S x.
  Proof. intros U k k' Sk Sk'. rewrite (U k' k Sk' Sk). exists k. split; [exact Sk|split; apply o_refl]. Qed.

  Theorem fsem_rect {M} (f : M -> I) x : JRect (fsem f) x.
  Proof. apply unamb_rect, fsem_unambiguous. Qed.

  Theorem sdec_rect {M} (S : Sem M I) x : Indep O1 O2 -> JRect (sdec O1 O2 S) x.
  Proof.
    intros H c c' (k & _ & Sk & _ & A & _) (_ & k' & _ & Sk' & _ & B).
    destruct (H c c') as (d & D1 & D2). exists d. split; [|split; assumption].
    exists k, k'. split; [exact Sk|split; [exact Sk'|split]].
    - exact (o_trans O1 _ _ _ D1 A).
    - exact (o_trans O2 _ _ _ D2 B).
  Qed.

  Theorem sdec_exact_iff {M} (S : Sem M I) x :
    Indep O1 O2 -> (IEq S (sdec O1 O2 S) (obs_meet O1 O2) x x <-> JRect S x).
  Proof.
    intros H. split.
    - intros E k k' Sk Sk'. destruct (H k k') as (c & C1 & C2).
      assert (Dc : sdec O1 O2 S x c) by (exists k, k'; auto).
      destruct (proj2 (E c) (seen_intro _ _ _ _ Dc)) as (d & Sd & D1 & D2).
      exists d. split; [exact Sd|split; [exact (o_trans O1 _ _ _ D1 C1)|exact (o_trans O2 _ _ _ D2 C2)]].
    - intros R. apply isub_antisym; [apply sdec_complete|].
      intros i (c & (k & k' & Sk & Sk' & A & B) & E1 & E2). destruct (R k k' Sk Sk') as (d & Sd & D1 & D2).
      exists d. split; [exact Sd|split].
      + exact (o_trans O1 _ _ _ D1 (o_trans O1 _ _ _ (o_sym O1 _ _ A) E1)).
      + exact (o_trans O2 _ _ _ D2 (o_trans O2 _ _ _ (o_sym O2 _ _ B) E2)).
  Qed.

  Theorem rect_maximal {M} (S : Sem M I) x : Indep O1 O2 -> ~ JRect S x ->
    JRect (sdec O1 O2 S) x /\ CompEq O1 O2 S (sdec O1 O2 S) x x /\ ~ IEq S (sdec O1 O2 S) (obs_meet O1 O2) x x.
  Proof.
    intros H N. split; [apply sdec_rect, H|]. split; [apply sdec_comp|]. rewrite sdec_exact_iff by exact H. exact N.
  Qed.

  (** ** IP15 *)
  Theorem isub_rect {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    ISub S1 S2 O1 x y -> ISub S1 S2 O2 x y -> JRect S2 y -> ISub S1 S2 (obs_meet O1 O2) x y.
  Proof.
    rewrite !isub_lift. intros A B R i Si.
    destruct (A i Si) as (j1 & S1j & E1). destruct (B i Si) as (j2 & S2j & E2).
    destruct (R j1 j2 S1j S2j) as (c & Sc & C1 & C2). exists c. split; [exact Sc|split].
    - exact (o_trans O1 _ _ _ E1 (o_sym O1 _ _ C1)).
    - exact (o_trans O2 _ _ _ E2 (o_sym O2 _ _ C2)).
  Qed.

  Theorem rect_lift {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    JRect S1 x -> JRect S2 y -> CompEq O1 O2 S1 S2 x y -> IEq S1 S2 (obs_meet O1 O2) x y.
  Proof.
    intros R1 R2 [A B]. apply ieq_isub in A as [A A']. apply ieq_isub in B as [B B'].
    apply isub_antisym; apply isub_rect; assumption.
  Qed.

  Theorem rect_lift_iff {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    JRect S1 x -> JRect S2 y -> (CompEq O1 O2 S1 S2 x y <-> IEq S1 S2 (obs_meet O1 O2) x y).
  Proof. intros R1 R2. split; [apply rect_lift; assumption|apply jeq_comp]. Qed.

  Section Trans.
    Context {M1 M2 : Type} (S1 : Sem M1 I) (S2 : Sem M2 I).

    Theorem ip_exact_rect T : (forall x y, T x y -> JRect S1 x /\ JRect S2 y) ->
      IPExact S1 S2 O1 T -> IPExact S1 S2 O2 T -> IPExact S1 S2 (obs_meet O1 O2) T.
    Proof.
      intros R A B x y Txy. destruct (R x y Txy). apply rect_lift; try assumption. split; [apply A|apply B]; exact Txy.
    Qed.

    Theorem ip_sound_rect T : (forall x y, T x y -> JRect S1 x) ->
      IPSound S1 S2 O1 T -> IPSound S1 S2 O2 T -> IPSound S1 S2 (obs_meet O1 O2) T.
    Proof. intros R A B x y Txy. apply isub_rect; [apply A|apply B|apply (R x y)]; exact Txy. Qed.

    Theorem ip_complete_rect T : (forall x y, T x y -> JRect S2 y) ->
      IPComplete S1 S2 O1 T -> IPComplete S1 S2 O2 T -> IPComplete S1 S2 (obs_meet O1 O2) T.
    Proof. intros R A B x y Txy. apply isub_rect; [apply A|apply B|apply (R x y)]; exact Txy. Qed.
  End Trans.

  (** ** IP16 *)
  Theorem rect_in_sound {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    JRect S1 x -> CompEq O1 O2 S1 S2 x y -> ISub S2 S1 (obs_meet O1 O2) y x.
  Proof. intros R [A B]. apply isub_rect; [apply ieq_isub in A|apply ieq_isub in B|]; tauto. Qed.

  Theorem rect_out_complete {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    JRect S2 y -> CompEq O1 O2 S1 S2 x y -> ISub S1 S2 (obs_meet O1 O2) x y.
  Proof. intros R [A B]. apply isub_rect; [apply ieq_isub in A|apply ieq_isub in B|]; tauto. Qed.

  Definition JThin {M} (S : Sem M I) (x : M) : Prop :=
    forall k1 k2 k3 k4, S x k1 -> S x k2 -> S x k3 -> S x k4 -> oeq O1 k1 k2 \/ oeq O2 k3 k4.

  Theorem thin_rect {M} (S : Sem M I) x : JThin S x -> JRect S x.
  Proof.
    intros T k k' Sk Sk'. destruct (T k k' k k' Sk Sk' Sk Sk') as [E|E].
    - exists k'. split; [exact Sk'|split; [apply o_sym, E|apply o_refl]].
    - exists k. split; [exact Sk|split; [apply o_refl|exact E]].
  Qed.

  Theorem unamb_thin {M} (S : Sem M I) x : Unambiguous S x -> JThin S x.
  Proof. intros U k1 k2 k3 k4 S1 S2 _ _. left. rewrite (U k1 k2 S1 S2). apply o_refl. Qed.

  Theorem uninterp_thin {M} (S : Sem M I) x : ~ Interpretable S x -> JThin S x.
  Proof. intros N k1 k2 k3 k4 Sk. exfalso. apply N. exists k1. exact Sk. Qed.

  Theorem thin_transfer {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    JThin S1 x -> CompEq O1 O2 S1 S2 x y -> JThin S2 y.
  Proof.
    intros T [A B] k1 k2 k3 k4 H1 H2 H3 H4.
    destruct (proj2 (A k1) (seen_intro _ _ _ _ H1)) as (m1 & M1x & E1).
    destruct (proj2 (A k2) (seen_intro _ _ _ _ H2)) as (m2 & M2x & E2).
    destruct (proj2 (B k3) (seen_intro _ _ _ _ H3)) as (m3 & M3x & E3).
    destruct (proj2 (B k4) (seen_intro _ _ _ _ H4)) as (m4 & M4x & E4).
    destruct (T m1 m2 m3 m4 M1x M2x M3x M4x) as [E|E]; [left|right].
    - exact (o_trans O1 _ _ _ (o_tri' O1 _ _ _ E1 E) E2).
    - exact (o_trans O2 _ _ _ (o_tri' O2 _ _ _ E3 E) E4).
  Qed.

  Theorem thin_l_lift {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    JThin S1 x -> CompEq O1 O2 S1 S2 x y -> IEq S1 S2 (obs_meet O1 O2) x y.
  Proof.
    intros T C. apply rect_lift; [apply thin_rect, T|apply thin_rect, (thin_transfer _ _ _ _ T C)|exact C].
  Qed.

  Lemma compeq_sym {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y : CompEq O1 O2 S1 S2 x y -> CompEq O1 O2 S2 S1 y x.
  Proof. intros [A B]. split; apply ieq_sym; assumption. Qed.

  Theorem thin_r_lift {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    JThin S2 y -> CompEq O1 O2 S1 S2 x y -> IEq S1 S2 (obs_meet O1 O2) x y.
  Proof. intros T C. apply ieq_sym, thin_l_lift; [exact T|apply compeq_sym, C]. Qed.

  Theorem unamb_l_lift {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    Unambiguous S1 x -> CompEq O1 O2 S1 S2 x y -> IEq S1 S2 (obs_meet O1 O2) x y.
  Proof. intros U. apply thin_l_lift, unamb_thin, U. Qed.

  Theorem unamb_r_lift {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    Unambiguous S2 y -> CompEq O1 O2 S1 S2 x y -> IEq S1 S2 (obs_meet O1 O2) x y.
  Proof. intros U. apply thin_r_lift, unamb_thin, U. Qed.
End Rect.

(** ** The running example *)
Definition OA : Observer (bool * bool) := obs_ker fst.
Definition OB : Observer (bool * bool) := obs_ker snd.

Inductive shape := Pt | Row | Full | Diag | Anti.

Definition sshape : Sem shape (bool * bool) := fun m p =>
  match m with
  | Pt => p = (false, false)
  | Row => fst p = false
  | Full => True
  | Diag => fst p = snd p
  | Anti => fst p <> snd p
  end.

Lemma full_rect : JRect OA OB sshape Full.
Proof. intros k k' _ _. exists (fst k, snd k'). cbn. auto. Qed.

Lemma diag_not_rect : ~ JRect OA OB sshape Diag.
Proof.
  intros R. destruct (R (false, false) (true, true) eq_refl eq_refl) as ([a b] & H & E1 & E2).
  cbn in *. congruence.
Qed.

Lemma anti_not_rect : ~ JRect OA OB sshape Anti.
Proof.
  intros R. destruct (R (false, true) (true, false) ltac:(cbn; discriminate) ltac:(cbn; discriminate)) as ([a b] & H & E1 & E2).
  cbn in *. subst. exact (H eq_refl).
Qed.

Lemma full_diag_comp : CompEq OA OB sshape sshape Full Diag.
Proof.
  split; apply ieq_lift; cbn; split.
  - intros [a b] _. exists (a, a). cbn. auto.
  - intros [a b] _. exists (a, b). auto.
  - intros [a b] _. exists (b, b). cbn. auto.
  - intros [a b] _. exists (a, b). auto.
Qed.

Lemma diag_anti_comp : CompEq OA OB sshape sshape Diag Anti.
Proof.
  split; apply ieq_lift; cbn; split.
  - intros [a b] _. exists (a, negb a). cbn. split; [destruct a; discriminate|reflexivity].
  - intros [a b] _. exists (a, a). cbn. auto.
  - intros [a b] _. exists (negb b, b). cbn. split; [destruct b; discriminate|reflexivity].
  - intros [a b] _. exists (b, b). cbn. auto.
Qed.

Theorem one_rect_not_exact :
  JRect OA OB sshape Full /\ ~ JRect OA OB sshape Diag /\ CompEq OA OB sshape sshape Full Diag /\
  ISub sshape sshape (obs_meet OA OB) Diag Full /\ ~ ISub sshape sshape (obs_meet OA OB) Full Diag.
Proof.
  split; [exact full_rect|]. split; [exact diag_not_rect|]. split; [exact full_diag_comp|]. split.
  - apply (rect_in_sound OA OB); [exact full_rect|exact full_diag_comp].
  - intros H. pose proof (proj1 (isub_lift sshape sshape (obs_meet OA OB) Full Diag) H) as H0. destruct (H0 (false, true) Logic.I) as ([a b] & D & E1 & E2). cbn in *. congruence.
Qed.

(** IP-I's [meet_not_ieq] in the running example, and its source: neither side is rectangular. *)
Theorem diag_anti_loss :
  CompEq OA OB sshape sshape Diag Anti /\ ~ IEq sshape sshape (obs_meet OA OB) Diag Anti /\
  ~ JRect OA OB sshape Diag /\ ~ JRect OA OB sshape Anti.
Proof.
  split; [exact diag_anti_comp|]. split; [|split; [exact diag_not_rect|exact anti_not_rect]].
  intros H. apply ieq_lift in H as [H _]. destruct (H (true, true) eq_refl) as ([a b] & N & E1 & E2).
  cbn in *. subst. exact (N eq_refl).
Qed.
