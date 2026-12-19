(** * IP11-IP13 (file IPJoint): joint observations, their projections, loss of correlation

    Intent Preservation (IP), phase II (observer composition and semantic
    correlation).  Abstract: nothing here mentions HTTP.  No axiom is
    used.

    IP11, joint observation.  Fix two observers [O1], [O2] on the intent
    space [I] (two "fields" of the intent).  The joint observation of a
    message [x] is the relation
      [JSeen S x i j := exists k, S x k /\ oeq O1 k i /\ oeq O2 k j]:
    the pairs (O1-class, O2-class) that are realised together by one
    intent of [x], represented by intents [i], [j].  Its two projections
    ([JProjL], [JProjR]) are exactly the component observations
    [Seen S O1 x] and [Seen S O2 x] ([jproj_l], [jproj_r]); its diagonal
    is the observation under [obs_meet O1 O2] ([jseen_diag]).  Equality
    of joint observations ([JEq]) is intent equivalence under
    [obs_meet O1 O2] ([jeq_meet], and [jsub_meet] for inclusion), so the
    joint layer is IP-I's [IEq] for the meet observer, not a new notion
    of preservation.  [CompEq]: equivalence for each observer separately
    (component-wise preservation).

    IP12, joint preservation implies each projection's preservation:
    [jeq_proj_l], [jeq_proj_r], [jeq_comp] for a pair of messages, and
    [jsub_proj_l], [jsub_proj_r] for inclusion; [ip_exact_meet_comp],
    [ip_sound_meet_comp], [ip_complete_meet_comp] for transformations.

    IP13, loss of correlation.  IP-I's [meet_not_ieq] is one instance of
    a general fact.
    - [sdec S] (decorrelation) gives a message every intent that agrees
      for [O1] with one intent of the message and for [O2] with a
      possibly different one.  It always has the same component
      observations ([sdec_comp]) and its joint observation always
      contains the original's ([sdec_complete]): decorrelating loses no
      intent and is invisible to each observer separately; whether it
      invents a joint intent is decided by rectangularity (IP14,
      [IPRect.sdec_exact_iff]).
    - [indep_loss]: whenever the two observers are independent ([Indep]:
      every O1-class meets every O2-class, e.g. the two coordinates of a
      product) and neither is trivial (each distinguishes some pair of
      intents), there are two messages with the same component
      observations and different joint observations.  So correlation
      loss is not a feature of one example: it occurs on every intent
      space with two independent non-trivial fields.
    - [total_l_lift], [total_r_lift]: if one observer is trivial (it
      relates all intents) component-wise preservation is joint
      preservation; so the non-triviality hypotheses of [indep_loss]
      cannot be dropped.  [Indep] cannot be dropped either
      ([IPLift.lifts_needs_indep]). *)
From Stdlib Require Import Setoid.
From FvHttp Require Import IPIntent IPPreserve IPRefine.

(** Two equivalence facts used throughout IP-II. *)
Lemma o_tri {I} (O : Observer I) i j k : oeq O i k -> oeq O j k -> oeq O i j.
Proof. intros A B. exact (o_trans O _ _ _ A (o_sym O _ _ B)). Qed.

Lemma o_tri' {I} (O : Observer I) i j k : oeq O k i -> oeq O k j -> oeq O i j.
Proof. intros A B. exact (o_trans O _ _ _ (o_sym O _ _ A) B). Qed.

Section Joint.
  Context {I : Type} (O1 O2 : Observer I).

  (** ** IP11 *)
  Definition JSeen {M} (S : Sem M I) (x : M) (i j : I) : Prop :=
    exists k, S x k /\ oeq O1 k i /\ oeq O2 k j.

  Definition JProjL {M} (S : Sem M I) (x : M) (i : I) : Prop := exists j, JSeen S x i j.
  Definition JProjR {M} (S : Sem M I) (x : M) (j : I) : Prop := exists i, JSeen S x i j.

  Definition JEq {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) (x : M1) (y : M2) : Prop :=
    forall i j, JSeen S1 x i j <-> JSeen S2 y i j.
  Definition JSub {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) (x : M1) (y : M2) : Prop :=
    forall i j, JSeen S1 x i j -> JSeen S2 y i j.

  (** Component-wise preservation. *)
  Definition CompEq {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) (x : M1) (y : M2) : Prop :=
    IEq S1 S2 O1 x y /\ IEq S1 S2 O2 x y.

  Lemma jproj_l {M} (S : Sem M I) x i : JProjL S x i <-> Seen S O1 x i.
  Proof.
    split.
    - intros (j & k & Sk & E1 & _). exists k. split; assumption.
    - intros (k & Sk & E1). exists k, k. split; [exact Sk|split; [exact E1|apply o_refl]].
  Qed.

  Lemma jproj_r {M} (S : Sem M I) x j : JProjR S x j <-> Seen S O2 x j.
  Proof.
    split.
    - intros (i & k & Sk & _ & E2). exists k. split; assumption.
    - intros (k & Sk & E2). exists k, k. split; [exact Sk|split; [apply o_refl|exact E2]].
  Qed.

  Lemma jseen_diag {M} (S : Sem M I) x i : JSeen S x i i <-> Seen S (obs_meet O1 O2) x i.
  Proof. split; intros (k & Sk & A & B); exists k; repeat split; assumption. Qed.

  Lemma jseen_intro {M} (S : Sem M I) x k : S x k -> JSeen S x k k.
  Proof. intros H. exists k. split; [exact H|split; apply o_refl]. Qed.

  Lemma jseen_sat {M} (S : Sem M I) x i j i' j' : JSeen S x i j -> oeq O1 i i' -> oeq O2 j j' -> JSeen S x i' j'.
  Proof.
    intros (k & Sk & A & B) C D. exists k. split; [exact Sk|split; [exact (o_trans O1 _ _ _ A C)|exact (o_trans O2 _ _ _ B D)]].
  Qed.

  Theorem jsub_meet {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    JSub S1 S2 x y <-> ISub S1 S2 (obs_meet O1 O2) x y.
  Proof.
    split.
    - intros H i Hi. apply jseen_diag, H, jseen_diag, Hi.
    - intros H i j (k & Sk & A & B).
      destruct (H k (seen_intro _ _ _ _ Sk)) as (k' & Sk' & C & D).
      exists k'. split; [exact Sk'|split; [exact (o_trans O1 _ _ _ C A)|exact (o_trans O2 _ _ _ D B)]].
  Qed.

  Theorem jeq_meet {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    JEq S1 S2 x y <-> IEq S1 S2 (obs_meet O1 O2) x y.
  Proof.
    rewrite ieq_isub, <- !jsub_meet. unfold JEq, JSub. split.
    - intros H. split; intros i j; apply H.
    - intros [A B] i j. split; [apply A|apply B].
  Qed.

  (** ** IP12 *)
  Theorem jsub_proj_l {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y : JSub S1 S2 x y -> ISub S1 S2 O1 x y.
  Proof. intros H i Hi. apply jproj_l in Hi as (j & Hj). apply jproj_l. exists j. apply H, Hj. Qed.

  Theorem jsub_proj_r {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y : JSub S1 S2 x y -> ISub S1 S2 O2 x y.
  Proof. intros H j Hj. apply jproj_r in Hj as (i & Hi). apply jproj_r. exists i. apply H, Hi. Qed.

  Theorem jeq_proj_l {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y : JEq S1 S2 x y -> IEq S1 S2 O1 x y.
  Proof. intros H. apply isub_antisym; apply jsub_proj_l; intros i j; apply H. Qed.

  Theorem jeq_proj_r {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y : JEq S1 S2 x y -> IEq S1 S2 O2 x y.
  Proof. intros H. apply isub_antisym; apply jsub_proj_r; intros i j; apply H. Qed.

  Theorem jeq_comp {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    IEq S1 S2 (obs_meet O1 O2) x y -> CompEq S1 S2 x y.
  Proof. intros H. apply jeq_meet in H. split; [apply jeq_proj_l, H|apply jeq_proj_r, H]. Qed.

  Section Trans.
    Context {M1 M2 : Type} (S1 : Sem M1 I) (S2 : Sem M2 I).

    Theorem ip_exact_meet_comp T :
      IPExact S1 S2 (obs_meet O1 O2) T -> IPExact S1 S2 O1 T /\ IPExact S1 S2 O2 T.
    Proof. intros H. split; intros x y Txy; apply (jeq_comp _ _ _ _ (H x y Txy)). Qed.

    Theorem ip_sound_meet_comp T :
      IPSound S1 S2 (obs_meet O1 O2) T -> IPSound S1 S2 O1 T /\ IPSound S1 S2 O2 T.
    Proof.
      intros H. split; intros x y Txy; specialize (H x y Txy); apply (proj2 (jsub_meet _ _ _ _)) in H;
        [apply jsub_proj_l|apply jsub_proj_r]; exact H.
    Qed.

    Theorem ip_complete_meet_comp T :
      IPComplete S1 S2 (obs_meet O1 O2) T -> IPComplete S1 S2 O1 T /\ IPComplete S1 S2 O2 T.
    Proof.
      intros H. split; intros x y Txy; specialize (H x y Txy); apply (proj2 (jsub_meet _ _ _ _)) in H;
        [apply jsub_proj_l|apply jsub_proj_r]; exact H.
    Qed.
  End Trans.

  (** ** IP13 *)
  Definition Indep : Prop := forall k k', exists c, oeq O1 c k /\ oeq O2 c k'.

  Definition sdec {M} (S : Sem M I) : Sem M I :=
    fun x c => exists k k', S x k /\ S x k' /\ oeq O1 c k /\ oeq O2 c k'.

  Lemma sdec_incl {M} (S : Sem M I) x k : S x k -> sdec S x k.
  Proof. intros H. exists k, k. repeat split; (exact H || apply o_refl). Qed.

  Theorem sdec_comp {M} (S : Sem M I) x : CompEq S (sdec S) x x.
  Proof.
    split; apply isub_antisym; try (intros i Hi; destruct Hi as (k & Hk & E); exists k; split; [apply sdec_incl, Hk|exact E]).
    - intros i (c & (k & k' & Sk & Sk' & A & B) & E). exists k. split; [exact Sk|exact (o_tri' O1 _ _ _ A E)].
    - intros i (c & (k & k' & Sk & Sk' & A & B) & E). exists k'. split; [exact Sk'|exact (o_tri' O2 _ _ _ B E)].
  Qed.

  Theorem sdec_complete {M} (S : Sem M I) x : ISub S (sdec S) (obs_meet O1 O2) x x.
  Proof. intros i (k & Hk & E). exists k. split; [apply sdec_incl, Hk|exact E]. Qed.

  Theorem indep_loss : Indep -> forall a a' b b', ~ oeq O1 a a' -> ~ oeq O2 b b' ->
    exists S : Sem bool I, CompEq S S true false /\ ~ IEq S S (obs_meet O1 O2) true false.
  Proof.
    intros H a a' b b' Na Nb.
    destruct (H a b) as (p & P1 & P2). destruct (H a' b') as (q & Q1 & Q2).
    destruct (H a b') as (r & R1 & R2). destruct (H a' b) as (s & T1 & T2).
    exists (fun (m : bool) (k : I) => if m then k = p \/ k = q else k = r \/ k = s). split; [split|].
    - apply ieq_lift. cbn. split.
      + intros i [-> | ->]; [exists r|exists s]; split; auto; eapply o_tri; eassumption.
      + intros i [-> | ->]; [exists p|exists q]; split; auto; eapply o_tri; eassumption.
    - apply ieq_lift. cbn. split.
      + intros i [-> | ->]; [exists s|exists r]; split; auto; eapply o_tri; eassumption.
      + intros i [-> | ->]; [exists q|exists p]; split; auto; eapply o_tri; eassumption.
    - intros E. apply ieq_lift in E as [E _]. destruct (E p (or_introl eq_refl)) as (j & [-> | ->] & C1 & C2).
      + apply Nb. apply (o_trans O2 _ _ _ (o_sym O2 _ _ P2)), (o_trans O2 _ _ _ C2), R2.
      + apply Na. apply (o_trans O1 _ _ _ (o_sym O1 _ _ P1)), (o_trans O1 _ _ _ C1), T1.
  Qed.

  Theorem total_l_lift {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    (forall i j, oeq O1 i j) -> IEq S1 S2 O2 x y -> IEq S1 S2 (obs_meet O1 O2) x y.
  Proof.
    intros T H. apply ieq_lift in H as [A B]. apply ieq_lift. split.
    - intros i Hi. destruct (A i Hi) as (j & Hj & E). exists j. split; [exact Hj|split; [apply T|exact E]].
    - intros j Hj. destruct (B j Hj) as (i & Hi & E). exists i. split; [exact Hi|split; [apply T|exact E]].
  Qed.

  Theorem total_r_lift {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    (forall i j, oeq O2 i j) -> IEq S1 S2 O1 x y -> IEq S1 S2 (obs_meet O1 O2) x y.
  Proof.
    intros T H. apply ieq_lift in H as [A B]. apply ieq_lift. split.
    - intros i Hi. destruct (A i Hi) as (j & Hj & E). exists j. split; [exact Hj|split; [exact E|apply T]].
    - intros j Hj. destruct (B j Hj) as (i & Hi & E). exists i. split; [exact Hi|split; [exact E|apply T]].
  Qed.
End Joint.

(** IP-I's counterexample is an instance of [indep_loss]: the two coordinates of [bool * bool] are independent. *)
Theorem jpair_indep {A B : Type} : Indep (obs_ker (@fst A B)) (obs_ker (@snd A B)).
Proof. intros k k'. exists (fst k, snd k'). split; reflexivity. Qed.
