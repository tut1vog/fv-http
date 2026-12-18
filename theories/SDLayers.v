(** * SD10-SD12: layers of the first-round definition

    Review SD-R1: [ProvFree] (SD03) is a conjunction of seven clauses of
    different kinds, so a scheduling error that commits a request twice,
    or swaps two requests, falls under it although no message boundary
    moved and every request has its correct source.  This file does not
    change [ProvFree]; it adds definitions that separate the clauses and
    proves how they relate.

    - SD10, decomposition ([provfree_decompose]): on traces whose
      provenance lists have no repeated entry ([StructWF]),
        ProvFree = SourceIntegrity /\ StructIntegrity /\ PolicyCompliance
      where [SourceIntegrity] is totality, acceptance and causal
      authorization; [StructIntegrity] is purity (no commitment uses
      another request's data as message structure); [PolicyCompliance]
      is the multiplicity and order clauses *restricted to message
      sources* ([KMsg]).  Content integrity ([SemConsistent]) and label
      consistency ([OriginConsistent]) stay apart, as in SD03.  The
      restriction matters: the unrestricted [Injectivity] of SD03 counts
      a [KData] source as a second use, so a structural violation also
      shows up as a policy violation; restricted to [KMsg], the three
      layers are independent ([layers_independent]).
    - SD11, classification: [StructViolation] (some commitment has a
      [KData] source) is the candidate for the vulnerability class.  It
      takes no policy ([struct_policy_free]), so it escapes
      [SDRelations.no_policy_independent_definition], which is about
      [ProvFree] only; it is still not decided by contents
      ([no_content_struct]).  The benign and faulty scenarios of
      [SDSanity] are classified: an unauthorized duplicate
      ([classify_duplicate]) and an unauthorized reordering
      ([classify_reorder]) violate policy compliance, not structure; an
      internal request nobody declared ([classify_internal]) and a
      commit of a request that was never authorized
      ([classify_unauthorized]) violate source integrity, not structure;
      refusal and early close violate nothing ([classify_benign]); the
      smuggled commitment violates structure and nothing else
      ([classify_smuggle]).
    - SD12, well-formedness layers: [StructWF] (identities, accept before
      forward, no repeated provenance entry), [LifecycleWF] (no accept
      after the upstream close, no commitment after the downstream
      close, a refused request is never forwarded, a request is
      authorized at most once) and [PolicyCompliance] (above) are three
      definitions.  Neither well-formedness layer excludes smuggling
      ([wf_not_circular]); a smuggling-free run can break the lifecycle
      ([provfree_not_lifecycle]); the benign scenarios meet both
      ([benign_lifecycle]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec SDExecution SDCorrespondence SDSanity SDRelations.
Import ListNotations.

Section Layers.
  Context {I O S K T : Type}.
  Variable P : policy S T.
  Local Abbreviation Tr := (trace I O S K T).
  Local Abbreviation com tr j d := (nth_error (commits tr) j = Some d).

  (** ** SD12: structural well-formedness *)
  Definition StructWF (tr : Tr) : Prop := WF tr /\ forall j d, com tr j d -> NoDup (d_src d).

  (** ** SD10: the layers *)
  Definition SourceIntegrity (tr : Tr) : Prop := Totality P tr /\ SourceAccepted tr /\ Causality tr.

  Definition StructIntegrity (tr : Tr) : Prop := Purity tr.

  Definition FunctionalityMsg (tr : Tr) : Prop :=
    p_fanin P = false -> forall j d i i', com tr j d -> In (i, KMsg) (d_src d) -> In (i', KMsg) (d_src d) -> i = i'.

  Definition InjectivityMsg (tr : Tr) : Prop :=
    p_fanout P = false -> forall j j' d d' i,
      com tr j d -> com tr j' d' -> In (i, KMsg) (d_src d) -> In (i, KMsg) (d_src d') -> j = j'.

  Definition OrderMsg (tr : Tr) : Prop :=
    p_order P = true -> forall j j' d d' i i' a a',
      j < j' -> com tr j d -> com tr j' d' -> In (i, KMsg) (d_src d) -> In (i', KMsg) (d_src d') ->
      accepted_at tr a i -> accepted_at tr a' i' -> a <= a'.

  Definition PolicyCompliance (tr : Tr) : Prop := FunctionalityMsg tr /\ InjectivityMsg tr /\ OrderMsg tr.

  Definition ContentIntegrity (tr : Tr) : Prop := SemConsistent P tr.
  Definition LabelConsistency (tr : Tr) : Prop := OriginConsistent tr.

  Lemma length_le1_eq {X} (l : list X) x y : length l <= 1 -> In x l -> In y l -> x = y.
  Proof. destruct l as [|z [|w l]]; cbn; intros L Hx Hy; [destruct Hx| |lia]. destruct Hx as [<-|[]], Hy as [<-|[]]. reflexivity. Qed.

  Lemma nodup_all_eq_le1 {X} (l : list X) : NoDup l -> (forall x y, In x l -> In y l -> x = y) -> length l <= 1.
  Proof.
    destruct l as [|x [|y l]]; cbn; intros Nd H; try lia.
    inversion Nd as [|? ? Hn _]; subst. exfalso. apply Hn. rewrite (H x y (or_introl eq_refl) (or_intror (or_introl eq_refl))).
    left. reflexivity.
  Qed.

  Theorem provfree_decompose (tr : Tr) :
    StructWF tr -> (ProvFree P tr <-> SourceIntegrity tr /\ StructIntegrity tr /\ PolicyCompliance tr).
  Proof.
    intros (_ & Nd). split.
    - intros (Tt & Pu & Fu & Inj & Sa & Op & Ca). split; [repeat split; assumption|]. split; [exact Pu|].
      split; [|split].
      + intros F j d i i' E Hi Hi'. specialize (Fu F j d E).
        pose proof (length_le1_eq _ _ _ Fu Hi Hi'). congruence.
      + intros F j j' d d' i E E' Hi Hi'. exact (Inj F j j' d d' i KMsg KMsg E E' Hi Hi').
      + intros F j j' d d' i i' a a' L E E' Hi Hi' A A'. exact (Op F j j' d d' i i' KMsg KMsg a a' L E E' Hi Hi' A A').
    - intros ((Tt & Sa & Ca) & Pu & Fm & Im & Om). repeat split; try assumption.
      + intros F j d E. apply nodup_all_eq_le1; [exact (Nd j d E)|].
        intros [i k] [i' k'] Hx Hy.
        pose proof (Pu j d i k E Hx) as ->. pose proof (Pu j d i' k' E Hy) as ->.
        rewrite (Fm F j d i i' E Hx Hy). reflexivity.
      + intros F j j' d d' i k k' E E' Hi Hi'.
        pose proof (Pu j d i k E Hi) as ->. pose proof (Pu j' d' i k' E' Hi') as ->.
        exact (Im F j j' d d' i E E' Hi Hi').
      + intros F j j' d d' i i' k k' a a' L E E' Hi Hi' A A'.
        pose proof (Pu j d i k E Hi) as ->. pose proof (Pu j' d' i' k' E' Hi') as ->.
        exact (Om F j j' d d' i i' a a' L E E' Hi Hi' A A').
  Qed.

  (** The full correspondence of SD03 is all five layers. *)
  Theorem corrlegal_decompose (tr : Tr) :
    StructWF tr -> (CorrLegal P tr <->
      SourceIntegrity tr /\ StructIntegrity tr /\ PolicyCompliance tr /\ ContentIntegrity tr /\ LabelConsistency tr).
  Proof.
    intros Hw. unfold CorrLegal, Integrity. rewrite (provfree_decompose tr Hw). tauto.
  Qed.

  (** ** SD11: the structural candidate for the vulnerability class *)
  Definition StructViolation (tr : Tr) : Prop := exists j d i, com tr j d /\ In (i, KData) (d_src d).

  Theorem struct_iff (tr : Tr) : StructIntegrity tr <-> ~ StructViolation tr.
  Proof.
    split.
    - intros Pu (j & d & i & E & Hi). discriminate (Pu j d i KData E Hi).
    - intros N j d i [|] E Hi; [reflexivity|]. exfalso. exact (N (ex_intro _ j (ex_intro _ d (ex_intro _ i (conj E Hi))))).
  Qed.
End Layers.

(** [StructIntegrity] takes no policy (its type has no policy argument),
    and a structural violation is a violation of [ProvFree] under every
    policy. *)
Theorem struct_policy_free {I O S K T} (tr : trace I O S K T) :
  StructViolation tr -> forall P : policy S T, ~ ProvFree P tr.
Proof. intros V P (_ & Pu & _). exact (proj1 (struct_iff tr) Pu V). Qed.

(** It still needs provenance: what an observer of order, origins and
    contents sees does not decide it. *)
Theorem no_content_struct :
  ~ exists Dfn : list cview -> Prop, forall tr, WF tr -> (Dfn (map view tr) <-> StructViolation tr).
Proof.
  intros (Dfn & H).
  destruct s_twins_ok as (Hw & Hp & _). destruct prefix_not_provfree as (Hw' & _ & _).
  assert (V : StructViolation s_twins_bad) by (exists 1, (D 2 100 [(1, KData)]), 1; split; [reflexivity|left; reflexivity]).
  apply (H s_twins_bad Hw') in V. replace (map view s_twins_bad) with (map view s_twins) in V by reflexivity.
  apply (H s_twins Hw) in V. destruct V as (j & d & i & E & Hi). enum E; cbn in Hi; destruct Hi as [Hi|[]]; discriminate Hi.
Qed.

(** ** Concrete layer proofs *)
Ltac srcint := split; [|split];
  [ intros ? ? E; enum E; first [left; discriminate | right; cbn; auto]
  | intros ? ? ? ? E Hi; enum E; src Hi; (eexists; cbn; inpick)
  | intros ? ? ? E Hi; enum E; src Hi; apply authb_sound; reflexivity ].

Ltac structint := intros ? ? ? ? E Hi; enum E; src Hi; reflexivity.

Ltac policyc := split; [|split];
  [ intros F ? ? ? ? E Hi Hi'; enum E; src Hi; src Hi'; reflexivity
  | intros F ? ? ? ? ? E E' Hi Hi'; enum E; enum E'; src Hi; src Hi'; first [reflexivity | discriminate F]
  | intros F ? ? ? ? ? ? ? ? L E E' Hi Hi' A A'; enum E; enum E'; try lia; src Hi; src Hi';
      acc A; acc A'; first [lia | discriminate F] ].

Ltac swf := split; [wf|intros ? ? E; enum E; repeat constructor; cbn; intros H; repeat destruct H as [H|H]; first [discriminate | contradiction]].

(** A commitment of a request that was accepted and never authorized. *)
Definition s_unauth : Tr := [EAccept a; ECommit (D 1 100 [(1, KMsg)])].

Definition P_ord : policy (nat * nat) nat := Pol (fun s t => snd s = t) false false true (fun _ => False).

Theorem classify_duplicate :
  StructWF s_retry /\ SourceIntegrity P_eq s_retry /\ StructIntegrity s_retry /\ ~ PolicyCompliance P_eq s_retry.
Proof.
  split; [swf|]. split; [srcint|]. split; [structint|].
  intros (_ & Im & _). enough (0 = 1) by discriminate.
  exact (Im eq_refl 0 1 _ _ 1 eq_refl eq_refl (or_introl eq_refl) (or_introl eq_refl)).
Qed.

Theorem classify_reorder :
  StructWF s_h2 /\ SourceIntegrity P_ord s_h2 /\ StructIntegrity s_h2 /\ ~ PolicyCompliance P_ord s_h2.
Proof.
  split; [swf|]. split; [srcint|]. split; [structint|].
  intros (_ & _ & Om). enough (1 <= 0) by lia.
  refine (Om eq_refl 0 1 _ _ 3 1 1 0 _ eq_refl eq_refl (or_introl eq_refl) (or_introl eq_refl) _ _).
  - lia.
  - exists h2b. split; reflexivity.
  - exists h2a. split; reflexivity.
Qed.

Theorem classify_internal :
  StructWF s_health /\ ~ SourceIntegrity P_eq s_health /\ StructIntegrity s_health /\ PolicyCompliance P_eq s_health.
Proof.
  split; [swf|]. split; [|split; [structint|policyc]].
  intros (Tt & _). destruct (Tt 0 _ eq_refl) as [N|N]; [exact (N eq_refl)|exact N].
Qed.

Theorem classify_unauthorized :
  StructWF s_unauth /\ ~ SourceIntegrity P_eq s_unauth /\ StructIntegrity s_unauth /\ PolicyCompliance P_eq s_unauth.
Proof.
  split; [swf|]. split; [|split; [structint|policyc]].
  intros (_ & _ & Ca). destruct (Ca 1 _ 1 eq_refl (or_introl eq_refl)) as (u & Hu & _).
  cbn in Hu. repeat destruct Hu as [Hu|Hu]; try contradiction; discriminate Hu.
Qed.

Theorem classify_smuggle :
  StructWF s_smuggle /\ SourceIntegrity P_eq s_smuggle /\ StructViolation s_smuggle /\ PolicyCompliance P_eq s_smuggle.
Proof.
  split; [swf|]. split; [srcint|]. split; [exists 1, (D 2 999 [(1, KData)]), 1; split; [reflexivity|left; reflexivity]|].
  policyc.
Qed.

Theorem classify_benign :
  (SourceIntegrity P_eq s_refuse /\ StructIntegrity s_refuse /\ PolicyCompliance P_eq s_refuse) /\
  (SourceIntegrity P_eq s_close /\ StructIntegrity s_close /\ PolicyCompliance P_eq s_close).
Proof.
  split; split; try (split; [structint|policyc]); try srcint.
Qed.

(** The three layers are independent: each can fail with the other two
    holding. *)
Theorem layers_independent :
  (exists tr : Tr, StructWF tr /\ ~ SourceIntegrity P_eq tr /\ StructIntegrity tr /\ PolicyCompliance P_eq tr) /\
  (exists tr : Tr, StructWF tr /\ SourceIntegrity P_eq tr /\ ~ StructIntegrity tr /\ PolicyCompliance P_eq tr) /\
  (exists tr : Tr, StructWF tr /\ SourceIntegrity P_eq tr /\ StructIntegrity tr /\ ~ PolicyCompliance P_eq tr).
Proof.
  split; [exists s_unauth; exact classify_unauthorized|]. split; [|exists s_retry; exact classify_duplicate].
  exists s_smuggle. destruct classify_smuggle as (A & B & C & E). split; [exact A|]. split; [exact B|]. split; [|exact E].
  rewrite struct_iff. intros N. exact (N C).
Qed.

(** ** SD12: lifecycle well-formedness *)
Section Lifecycle.
  Context {I O S K T : Type}.
  Local Abbreviation Tr := (trace I O S K T).

  Definition LifecycleWF (tr : Tr) : Prop :=
    (forall k k' u, k < k' -> nth_error tr k = Some EUClose -> nth_error tr k' <> Some (EAccept u)) /\
    (forall k k' d, k < k' -> nth_error tr k = Some EDClose -> nth_error tr k' <> Some (ECommit d)) /\
    (forall i, In (ERefuse i) tr -> ~ authorized tr i) /\
    (forall k k' u u', nth_error tr k = Some (EForward u) -> nth_error tr k' = Some (EForward u') -> u_id u = u_id u' -> k = k').
End Lifecycle.

Ltac lwf := split; [|split; [|split]];
  [ intros ? ? ? L E E'; enum E; enum E'; first [lia | discriminate]
  | intros ? ? ? L E E'; enum E; enum E'; first [lia | discriminate]
  | intros ? Hr (? & Hf & Ei); cbn in Hr; repeat destruct Hr as [Hr|Hr]; try contradiction; try discriminate Hr;
      injection Hr; intros; subst; cbn in Hf; repeat destruct Hf as [Hf|Hf]; try contradiction; try discriminate Hf;
      injection Hf; intros; subst; discriminate
  | intros ? ? ? ? E E' Ei; enum E; enum E'; first [reflexivity | discriminate Ei] ].

(** Well-formedness does not exclude smuggling: the definitions are not
    circular. *)
Theorem wf_not_circular : StructWF s_smuggle /\ LifecycleWF s_smuggle /\ StructViolation s_smuggle.
Proof.
  destruct classify_smuggle as (A & _ & C & _). split; [exact A|]. split; [lwf|exact C].
Qed.

(** And the lifecycle is not part of [ProvFree]: a commitment after the
    downstream connection closed. *)
Definition s_late : Tr := [EAccept a; EForward a; EDClose; ECommit (D 1 100 [(1, KMsg)])].

Theorem provfree_not_lifecycle : StructWF s_late /\ ProvFree P_eq s_late /\ ~ LifecycleWF s_late.
Proof.
  split; [swf|]. split; [provfree|].
  intros (_ & L2 & _). exact (L2 2 3 _ ltac:(lia) eq_refl eq_refl).
Qed.

Theorem benign_lifecycle :
  LifecycleWF s_single /\ LifecycleWF s_multi /\ LifecycleWF s_twins /\ LifecycleWF s_close /\
  LifecycleWF s_refuse /\ LifecycleWF s_unread /\ LifecycleWF s_retry.
Proof. repeat (split; [lwf|]); lwf. Qed.
