(** * IP02-IP04 (file IPIntent): intents, interpretations, observers, intent equivalence

    Intent Preservation (IP), phase I.  Nothing here mentions HTTP: a
    message space [M] is any type, an intent space [I] is any type, and
    the two are related by an interpretation.  No axiom is used.

    IP02, interpretation.  [Sem M I := M -> I -> Prop]: a message may have
    no intent ([~ Interpretable S x]: it means nothing, e.g. it is
    malformed), exactly one ([Unambiguous]) or several (the sender's
    intent is not determined by the bytes, e.g. two readers may take it
    two ways).  Deterministic interpretations are the graphs of functions
    ([fsem]).

    IP03, observer.  An [Observer I] is an equivalence on intents: [oeq O
    i j] says that [O] cannot tell [i] from [j] (it cares only about the
    part of the intent that [i] and [j] share).  The finest observer
    [obs_eq] sees everything; the coarsest [obs_total] sees nothing; the
    kernel of a projection [obs_ker f] sees exactly [f]; [obs_meet] sees
    what either of two observers sees.  An equivalence, rather than a
    projection [I -> V], is chosen because it needs no function
    extensionality to express "agrees on every selected field" (the
    [Preserve] policy of SD is such an equivalence, see IPBridge), and
    because refinement is then inclusion of relations (IP08).

    The observed meaning of [x], [Seen S O x], is the set of intents
    [O]-equivalent to some intent of [x]: the owner's ⟦x⟧_O, closed under
    what [O] cannot distinguish ([seen_sat]).

    IP04, intent equivalence.  [IEq S1 S2 O x y]: the observed meanings
    of [x : M1] under [S1] and of [y : M2] under [S2] are the same set;
    [ISub] is the inclusion.  Both are stated across two message spaces
    (cross-protocol).  [ieq_refl] needs one space and one interpretation;
    [ieq_sym] swaps the spaces; [ieq_trans] goes through a third.  These
    three hold for any relation [O], since [IEq] is set equality; the
    observer laws are used for the characterisation [ieq_lift] (each
    intent of one side has an [O]-equivalent intent on the other, both
    ways) and in IP08.

    Degenerate cases: all uninterpretable messages are equivalent to one
    another ([uninterp_ieq]) and below everything ([uninterp_isub]); an
    equivalence never relates an interpretable message to an
    uninterpretable one ([ieq_interp]).  IP05 builds the guarded
    definitions on this. *)
From Stdlib Require Import Setoid.

(** ** IP02 *)
Definition Sem (M I : Type) : Type := M -> I -> Prop.

Definition Interpretable {M I} (S : Sem M I) (x : M) : Prop := exists i, S x i.

Definition Unambiguous {M I} (S : Sem M I) (x : M) : Prop := forall i j, S x i -> S x j -> i = j.

(** A deterministic interpretation: the graph of a function. *)
Definition fsem {M I} (f : M -> I) : Sem M I := fun x i => i = f x.

(** A partial deterministic interpretation: [None] means "no intent". *)
Definition psem {M I} (f : M -> option I) : Sem M I := fun x i => f x = Some i.

Lemma fsem_interpretable {M I} (f : M -> I) x : Interpretable (fsem f) x.
Proof. exists (f x). reflexivity. Qed.

Lemma fsem_unambiguous {M I} (f : M -> I) x : Unambiguous (fsem f) x.
Proof. intros i j -> ->. reflexivity. Qed.

Lemma psem_interpretable {M I} (f : M -> option I) x : Interpretable (psem f) x <-> f x <> None.
Proof.
  unfold Interpretable, psem. split; [intros (i & E); congruence|].
  destruct (f x) as [i|]; [intros _; exists i; reflexivity|intros N; contradiction].
Qed.

(** ** IP03 *)
Record Observer (I : Type) := {
  oeq : I -> I -> Prop;
  o_refl : forall i, oeq i i;
  o_sym : forall i j, oeq i j -> oeq j i;
  o_trans : forall i j k, oeq i j -> oeq j k -> oeq i k
}.
Arguments oeq {I} o i j.
Arguments o_refl {I} o i.
Arguments o_sym {I} o i j _.
Arguments o_trans {I} o i j k _ _.

(** The finest observer: intents are compared by identity. *)
Definition obs_eq (I : Type) : Observer I.
Proof.
  refine {| oeq := @eq I |}; [reflexivity|intros; symmetry; assumption|intros; etransitivity; eassumption].
Defined.

(** The coarsest (degenerate) observer: it sees nothing. *)
Definition obs_total (I : Type) : Observer I.
Proof. refine {| oeq := fun _ _ => True |}; auto. Defined.

(** The kernel of a projection: the observer sees [f] and nothing else. *)
Definition obs_ker {I V} (f : I -> V) : Observer I.
Proof.
  refine {| oeq := fun i j => f i = f j |}; [reflexivity|intros; symmetry; assumption|intros; etransitivity; eassumption].
Defined.

(** The observer that sees what [O1] sees and what [O2] sees. *)
Definition obs_meet {I} (O1 O2 : Observer I) : Observer I.
Proof.
  refine {| oeq := fun i j => oeq O1 i j /\ oeq O2 i j |}.
  - intros i. split; apply o_refl.
  - intros i j [A B]. split; apply o_sym; assumption.
  - intros i j k [A B] [C D]. split; eapply o_trans; eassumption.
Defined.

(** The observed meaning ⟦x⟧_O. *)
Definition Seen {M I} (S : Sem M I) (O : Observer I) (x : M) (i : I) : Prop := exists i', S x i' /\ oeq O i' i.

Lemma seen_intro {M I} (S : Sem M I) O x i : S x i -> Seen S O x i.
Proof. intros H. exists i. split; [exact H|apply o_refl]. Qed.

Lemma seen_sat {M I} (S : Sem M I) O x i j : Seen S O x i -> oeq O i j -> Seen S O x j.
Proof. intros (i' & H & E) E'. exists i'. split; [exact H|exact (o_trans O _ _ _ E E')]. Qed.

Lemma seen_eq {M I} (S : Sem M I) x i : Seen S (obs_eq I) x i <-> S x i.
Proof. split; [intros (i' & H & E); cbn in E; subst; exact H|apply seen_intro]. Qed.

Lemma seen_total {M I} (S : Sem M I) x i : Seen S (obs_total I) x i <-> Interpretable S x.
Proof. split; [intros (i' & H & _); exists i'; exact H|intros (i' & H); exists i'; split; [exact H|exact Logic.I]]. Qed.

Lemma seen_interpretable {M I} (S : Sem M I) O x i : Seen S O x i -> Interpretable S x.
Proof. intros (i' & H & _). exists i'. exact H. Qed.

(** ** IP04 *)
Definition ISub {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) (O : Observer I) (x : M1) (y : M2) : Prop :=
  forall i, Seen S1 O x i -> Seen S2 O y i.

Definition IEq {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) (O : Observer I) (x : M1) (y : M2) : Prop :=
  forall i, Seen S1 O x i <-> Seen S2 O y i.

Theorem ieq_isub {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) O x y :
  IEq S1 S2 O x y <-> ISub S1 S2 O x y /\ ISub S2 S1 O y x.
Proof. unfold IEq, ISub. split; [intros H; split; intros i; apply H|intros [A B] i; split; [apply A|apply B]]. Qed.

Theorem ieq_refl {M I} (S : Sem M I) O x : IEq S S O x x.
Proof. intros i. reflexivity. Qed.

Theorem ieq_sym {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) O x y : IEq S1 S2 O x y -> IEq S2 S1 O y x.
Proof. intros H i. symmetry. apply H. Qed.

Theorem ieq_trans {M1 M2 M3 I} (S1 : Sem M1 I) (S2 : Sem M2 I) (S3 : Sem M3 I) O x y z :
  IEq S1 S2 O x y -> IEq S2 S3 O y z -> IEq S1 S3 O x z.
Proof. intros H K i. rewrite (H i). apply K. Qed.

Theorem isub_refl {M I} (S : Sem M I) O x : ISub S S O x x.
Proof. intros i H. exact H. Qed.

Theorem isub_trans {M1 M2 M3 I} (S1 : Sem M1 I) (S2 : Sem M2 I) (S3 : Sem M3 I) O x y z :
  ISub S1 S2 O x y -> ISub S2 S3 O y z -> ISub S1 S3 O x z.
Proof. intros H K i Hi. apply K, H, Hi. Qed.

Theorem isub_antisym {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) O x y :
  ISub S1 S2 O x y -> ISub S2 S1 O y x -> IEq S1 S2 O x y.
Proof. intros A B. apply ieq_isub. auto. Qed.

(** Inclusion of observed meanings, stated on the intents themselves (half of an Egli-Milner lifting). *)
Theorem isub_lift {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) O x y :
  ISub S1 S2 O x y <-> forall i, S1 x i -> exists j, S2 y j /\ oeq O i j.
Proof.
  split.
  - intros H i Hi. destruct (H i (seen_intro S1 O x i Hi)) as (j & Hj & E). exists j. split; [exact Hj|apply o_sym, E].
  - intros H k (i & Hi & E). destruct (H i Hi) as (j & Hj & E'). exists j. split; [exact Hj|].
    exact (o_trans O _ _ _ (o_sym O _ _ E') E).
Qed.

Theorem ieq_lift {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) O x y :
  IEq S1 S2 O x y <->
  (forall i, S1 x i -> exists j, S2 y j /\ oeq O i j) /\ (forall j, S2 y j -> exists i, S1 x i /\ oeq O j i).
Proof. rewrite ieq_isub, !isub_lift. reflexivity. Qed.

(** Under the finest observer, intent equivalence is equality of the interpretations. *)
Theorem ieq_eq {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
  IEq S1 S2 (obs_eq I) x y <-> forall i, S1 x i <-> S2 y i.
Proof. unfold IEq. split; intros H i; specialize (H i); rewrite ?seen_eq in *; exact H. Qed.

(** For deterministic interpretations it is equality of the intents up to [O]. *)
Theorem ieq_fsem {M1 M2 I} (f : M1 -> I) (g : M2 -> I) O x y : IEq (fsem f) (fsem g) O x y <-> oeq O (f x) (g y).
Proof.
  rewrite ieq_lift. unfold fsem. split.
  - intros [A _]. destruct (A (f x) eq_refl) as (j & -> & E). exact E.
  - intros E. split; [intros i ->; exists (g y); auto|intros j ->; exists (f x); split; [reflexivity|apply o_sym, E]].
Qed.

(** Degenerate cases. *)
Theorem uninterp_isub {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) O x y : ~ Interpretable S1 x -> ISub S1 S2 O x y.
Proof. intros N i H. exfalso. exact (N (seen_interpretable _ _ _ _ H)). Qed.

Theorem uninterp_ieq {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) O x y :
  ~ Interpretable S1 x -> ~ Interpretable S2 y -> IEq S1 S2 O x y.
Proof. intros N1 N2. apply isub_antisym; apply uninterp_isub; assumption. Qed.

Theorem isub_interp {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) O x y :
  ISub S1 S2 O x y -> Interpretable S1 x -> Interpretable S2 y.
Proof. intros H (i & Hi). exact (seen_interpretable _ _ _ _ (H i (seen_intro _ _ _ _ Hi))). Qed.

Theorem ieq_interp {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) O x y :
  IEq S1 S2 O x y -> (Interpretable S1 x <-> Interpretable S2 y).
Proof. intros H. apply ieq_isub in H as [A B]. split; [apply (isub_interp _ _ _ _ _ A)|apply (isub_interp _ _ _ _ _ B)]. Qed.

(** IP04 is not trivial: under the finest observer two messages with different intents are not equivalent. *)
Example ieq_nonvacuous : IEq (fsem (fun b : bool => b)) (fsem negb) (obs_eq bool) true false /\
  ~ IEq (fsem (fun b : bool => b)) (fsem (fun b : bool => b)) (obs_eq bool) true false.
Proof. rewrite !ieq_fsem. cbn. split; [reflexivity|discriminate]. Qed.
