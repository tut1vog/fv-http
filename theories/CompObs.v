(** * Observation equivalence, allowed rewrites, and sequence relations

    Three notions that [CompSpec] had folded into one:

    - [ObsEq K a b]: two requests mean the same in the observation
      dimensions [K] -- their projections on [K] are equal.  It is an
      equivalence relation ([obs_refl], [obs_sym], [obs_trans],
      [obs_equivalence]) and weakens with the dimensions
      ([obs_weaken]: K1 ⊆ K2 and ObsEq K2 give ObsEq K1).
    - [CompSpec.rewrites]: the transformations a policy allows a sender to
      apply.  These are directed and need not be reflexive, symmetric or
      transitive ([rewrite_directed], [rewrite_not_refl],
      [rewrite_not_trans]); [CompSpec.same_meaning] is "b may be
      rewritten into a", not an equivalence.
    - [prefix_by R]: how a receiver's sequence is related to a sender's.

    They meet in two places.  With no rewrites allowed, [CompSpec.Full]
    is exactly [ObsBy] on every dimension ([full_none_obs]) and
    [CompSpec.Semantic] [ObsBy] on every dimension but the boundary
    ([semantic_none_obs]).  And [ObsBy K] composes along a chain
    ([obsby_trans]) and weakens ([obsby_weaken], by
    [CompSpec.prefix_by_impl]). *)

From Stdlib Require Import List Arith Lia RelationClasses.
From FvHttp Require Import CompSpec CompRefine.
Import ListNotations.

Section Obs.
  Variables (TId TOrg TCont TAuth TName TVal : Type).

  Inductive dim := DId | DOrg | DEnd | DContent | DAuth | DField (n : TName).

  (** [π_K(a) = π_K(b)], one dimension at a time. *)
  Definition ObsEq (K : dim -> Prop) (a b : lreq TId TOrg TCont TAuth TName TVal) : Prop :=
    (K DId -> lr_id a = lr_id b) /\ (K DOrg -> lr_org a = lr_org b) /\
    (K DEnd -> lr_end a = lr_end b) /\ (K DContent -> lr_content a = lr_content b) /\
    (K DAuth -> lr_auth a = lr_auth b) /\ (forall n, K (DField n) -> lr_fields a n = lr_fields b n).

  Theorem obs_refl K a : ObsEq K a a.
  Proof. repeat split; intros; reflexivity. Qed.

  Theorem obs_sym K a b : ObsEq K a b -> ObsEq K b a.
  Proof. intros (H1 & H2 & H3 & H4 & H5 & H6). repeat split; intros; symmetry; auto. Qed.

  Theorem obs_trans K a b c : ObsEq K a b -> ObsEq K b c -> ObsEq K a c.
  Proof.
    intros (H1 & H2 & H3 & H4 & H5 & H6) (G1 & G2 & G3 & G4 & G5 & G6).
    repeat split; intros.
    - rewrite H1, G1 by assumption; reflexivity.
    - rewrite H2, G2 by assumption; reflexivity.
    - rewrite H3, G3 by assumption; reflexivity.
    - rewrite H4, G4 by assumption; reflexivity.
    - rewrite H5, G5 by assumption; reflexivity.
    - rewrite H6, G6 by assumption; reflexivity.
  Qed.

  Global Instance obs_equivalence K : Equivalence (ObsEq K).
  Proof. split; [intros a; apply obs_refl|intros a b; apply obs_sym|intros a b c; apply obs_trans]. Qed.

  Theorem obs_weaken (K1 K2 : dim -> Prop) a b :
    (forall d, K1 d -> K2 d) -> ObsEq K2 a b -> ObsEq K1 a b.
  Proof. intros S (H1 & H2 & H3 & H4 & H5 & H6). repeat split; intros; auto. Qed.

  (** The receiver's list is a prefix of the sender's up to [ObsEq K]. *)
  Definition ObsBy (K : dim -> Prop) (r s : list (lreq TId TOrg TCont TAuth TName TVal)) : Prop :=
    prefix_by (ObsEq K) r s.

  Theorem obsby_weaken K1 K2 r s : (forall d, K1 d -> K2 d) -> ObsBy K2 r s -> ObsBy K1 r s.
  Proof. intros S. apply prefix_by_impl. intros a b. apply obs_weaken, S. Qed.

  Theorem obsby_trans K r s t : ObsBy K r s -> ObsBy K s t -> ObsBy K r t.
  Proof.
    intros H1 H2. apply (prefix_by_impl (fun a c => exists b, ObsEq K a b /\ ObsEq K b c)).
    - intros a c (b & Hab & Hbc). exact (obs_trans K a b c Hab Hbc).
    - exact (prefix_by_trans _ _ _ _ _ H1 H2).
  Qed.

  Definition all_but_end (N : TName -> Prop) (d : dim) : Prop :=
    match d with DEnd => False | DField n => N n | _ => True end.

  Definition all_dims (N : TName -> Prop) (d : dim) : Prop :=
    match d with DField n => N n | _ => True end.

  Lemma same_meaning_none_obs N a b :
    same_meaning _ _ _ _ _ _ rw_none N a b <-> ObsEq (all_but_end N) a b.
  Proof.
    unfold same_meaning, ObsEq. cbn. split.
    - intros (Hc & Ha & Hf & Hi & Ho).
      refine (conj (fun _ => Hi) (conj (fun _ => Ho) (conj (fun F => False_ind _ F)
                (conj (fun _ => eq_sym Hc) (conj (fun _ => eq_sym Ha) _))))).
      intros n Hn. symmetry. exact (Hf n Hn).
    - intros (Hi & Ho & _ & Hc & Ha & Hf).
      refine (conj (eq_sym (Hc I)) (conj (eq_sym (Ha I)) (conj _ (conj (Hi I) (Ho I))))).
      intros n Hn. symmetry. exact (Hf n Hn).
  Qed.

  Theorem semantic_none_obs N r s :
    Semantic _ _ _ _ _ _ rw_none N r s <-> ObsBy (all_but_end N) r s.
  Proof.
    unfold Semantic, ObsBy. split; apply prefix_by_impl; intros a b; apply same_meaning_none_obs.
  Qed.

  Theorem full_none_obs N r s :
    Full _ _ _ _ _ _ rw_none N r s <-> ObsBy (all_dims N) r s.
  Proof.
    unfold Full, ObsBy. split; apply prefix_by_impl; intros a b.
    - intros [He Hm]. apply same_meaning_none_obs in Hm as (H1 & H2 & _ & H4 & H5 & H6).
      exact (conj H1 (conj H2 (conj (fun _ => He) (conj H4 (conj H5 H6))))).
    - intros (H1 & H2 & H3 & H4 & H5 & H6). split; [exact (H3 I)|].
      apply same_meaning_none_obs. exact (conj H1 (conj H2 (conj (fun F => False_ind _ F) (conj H4 (conj H5 H6))))).
  Qed.
End Obs.

(** ** Allowed rewrites are directed

    A policy that lets a proxy add a [Via] value: the sender's field list
    [b] may become [a] when [a] is [b] with one more value.  That is not
    reflexive, not symmetric and not transitive, so [same_meaning] under
    it is not an equivalence: it must not be read as "the two requests
    mean the same", only as "the receiver's request is an allowed
    rewrite of the sender's". *)
Definition add_one : rewrites nat nat nat nat :=
  Rw nat nat nat nat eq eq (fun _ b a => a = b ++ [0]).

Definition req_with (vs : list nat) : lreq nat nat nat nat nat nat :=
  LReq 0 0 0 0 0 (fun _ => vs).

Theorem rewrite_directed :
  same_meaning _ _ _ _ _ _ add_one (fun _ => True) (req_with [0]) (req_with [])
  /\ ~ same_meaning _ _ _ _ _ _ add_one (fun _ => True) (req_with []) (req_with [0]).
Proof.
  split.
  - repeat split; intros; reflexivity.
  - intros (_ & _ & H & _). specialize (H 0 I). cbn in H. discriminate H.
Qed.

Theorem rewrite_not_refl :
  ~ same_meaning _ _ _ _ _ _ add_one (fun _ => True) (req_with []) (req_with []).
Proof. intros (_ & _ & H & _). specialize (H 0 I). cbn in H. discriminate H. Qed.

Theorem rewrite_not_trans :
  same_meaning _ _ _ _ _ _ add_one (fun _ => True) (req_with [0; 0]) (req_with [0])
  /\ same_meaning _ _ _ _ _ _ add_one (fun _ => True) (req_with [0]) (req_with [])
  /\ ~ same_meaning _ _ _ _ _ _ add_one (fun _ => True) (req_with [0; 0]) (req_with []).
Proof.
  split; [repeat split; intros; reflexivity|]. split; [repeat split; intros; reflexivity|].
  intros (_ & _ & H & _). specialize (H 0 I). cbn in H. discriminate H.
Qed.
