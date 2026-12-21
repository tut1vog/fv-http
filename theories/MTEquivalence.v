(** * MT11–MT13 (file MTEquivalence): contextual equivalences and quotient semantics

    - MT11 [ICE i j]: implementation contextual equivalence.  Both are in
      the domain and, in every legal composition, putting [j] in place of
      [i] in one slot ([l ++ i :: r] against [l ++ j :: r]) leaves the
      observation set unchanged.  It is an equivalence on the domain
      ([ice_refl], [ice_sym], [ice_trans]), and the single-slot
      definition lifts to any number of slots at once ([ice_lift]).
    - MT12 [PCE p q]: the same for profiles ([pce_refl], [pce_sym],
      [pce_trans], [pce_lift]).
    - MT13 quotient semantics: a security relation can be saturated on
      both sides by the two equivalences and stays a security relation
      ([saturate_secrel]); [SecEq] is invariant under both
      ([seceq_ice], [seceq_pce]).  The abstraction question is therefore
      a question about the quotients [I/ICE] and [P/PCE]. *)
From Stdlib Require Import List.
From FvHttp Require Import MTUniverse MTSemantics MTContext.
Import ListNotations.

Section Equivalence.
  Variables (U : Universe) (PS : ProfileSpace U).

  (** ** MT11: implementations *)
  Definition ICE (i j : Impl U) : Prop :=
    InDom U i /\ InDom U j /\
    forall C l r e, LegalI C (l ++ i :: r) e -> forall o, IObs C (l ++ i :: r) e o <-> IObs C (l ++ j :: r) e o.

  Lemma legal_swap C l i j r e : InDom U j -> LegalI C (l ++ i :: r) e -> LegalI C (l ++ j :: r) e.
  Proof.
    intros Dj (Lc & A & E & D & Ok). refine (conj Lc (conj A (conj _ (conj _ Ok)))).
    - rewrite length_app in *. exact E.
    - apply Forall_app in D as (Dl & Dr). inversion Dr. apply Forall_app. split; [exact Dl|constructor; assumption].
  Qed.

  Theorem ice_refl i : InDom U i -> ICE i i.
  Proof. intros D. split; [exact D|split; [exact D|]]. intros. reflexivity. Qed.

  Theorem ice_sym i j : ICE i j -> ICE j i.
  Proof.
    intros (Di & Dj & H). split; [exact Dj|split; [exact Di|]]. intros C l r e L o.
    symmetry. apply H, (legal_swap C l j i r e Di L).
  Qed.

  Theorem ice_trans i j k : ICE i j -> ICE j k -> ICE i k.
  Proof.
    intros (Di & Dj & H1) (_ & Dk & H2). split; [exact Di|split; [exact Dk|]]. intros C l r e L o.
    rewrite (H1 C l r e L o). apply H2, (legal_swap C l i j r e Dj L).
  Qed.

  Lemma ice_lift_aux C e cs ds : Forall2 ICE cs ds ->
    forall l, LegalI C (l ++ cs) e -> forall o, IObs C (l ++ cs) e o <-> IObs C (l ++ ds) e o.
  Proof.
    induction 1 as [|i j cs ds Hij F IH]; intros l L o; [reflexivity|].
    destruct Hij as (Di & Dj & H). rewrite (H C l cs e L o).
    replace (l ++ j :: cs) with ((l ++ [j]) ++ cs) by (rewrite <- app_assoc; reflexivity).
    replace (l ++ j :: ds) with ((l ++ [j]) ++ ds) by (rewrite <- app_assoc; reflexivity).
    apply IH. rewrite <- app_assoc. exact (legal_swap C l i j cs e Dj L).
  Qed.

  Theorem ice_lift C cs ds e : Forall2 ICE cs ds -> LegalI C cs e -> forall o, IObs C cs e o <-> IObs C ds e o.
  Proof. intros F L. exact (ice_lift_aux C e cs ds F [] L). Qed.

  Theorem ice_legal C cs ds e : Forall2 ICE cs ds -> LegalI C cs e -> LegalI C ds e.
  Proof.
    intros F (Lc & A & E & D & Ok). refine (conj Lc (conj A (conj _ (conj _ Ok)))).
    - rewrite <- (Forall2_length F). exact E.
    - clear Lc A E Ok D. induction F as [|i j cs ds (_ & Dj & _) F IH]; constructor; assumption.
  Qed.

  (** ** MT12: profiles *)
  Definition PCE (p q : Prof PS) : Prop :=
    InP PS p /\ InP PS q /\
    forall C l r e, LegalP C (l ++ p :: r) e -> forall o, PObs C (l ++ p :: r) e o <-> PObs C (l ++ q :: r) e o.

  Lemma plegal_swap C l p q r e : InP PS q -> LegalP C (l ++ p :: r) e -> LegalP C (l ++ q :: r) e.
  Proof.
    intros Dq (Lc & A & E & D & Ok). refine (conj Lc (conj A (conj _ (conj _ Ok)))).
    - rewrite length_app in *. exact E.
    - apply Forall_app in D as (Dl & Dr). inversion Dr. apply Forall_app. split; [exact Dl|constructor; assumption].
  Qed.

  Theorem pce_refl p : InP PS p -> PCE p p.
  Proof. intros D. split; [exact D|split; [exact D|]]. intros. reflexivity. Qed.

  Theorem pce_sym p q : PCE p q -> PCE q p.
  Proof.
    intros (Dp & Dq & H). split; [exact Dq|split; [exact Dp|]]. intros C l r e L o.
    symmetry. apply H, (plegal_swap C l q p r e Dp L).
  Qed.

  Theorem pce_trans p q s : PCE p q -> PCE q s -> PCE p s.
  Proof.
    intros (Dp & Dq & H1) (_ & Ds & H2). split; [exact Dp|split; [exact Ds|]]. intros C l r e L o.
    rewrite (H1 C l r e L o). apply H2, (plegal_swap C l p q r e Dq L).
  Qed.

  Lemma pce_lift_aux C e ps qs : Forall2 PCE ps qs ->
    forall l, LegalP C (l ++ ps) e -> forall o, PObs C (l ++ ps) e o <-> PObs C (l ++ qs) e o.
  Proof.
    induction 1 as [|p q ps qs Hpq F IH]; intros l L o; [reflexivity|].
    destruct Hpq as (Dp & Dq & H). rewrite (H C l ps e L o).
    replace (l ++ q :: ps) with ((l ++ [q]) ++ ps) by (rewrite <- app_assoc; reflexivity).
    replace (l ++ q :: qs) with ((l ++ [q]) ++ qs) by (rewrite <- app_assoc; reflexivity).
    apply IH. rewrite <- app_assoc. exact (plegal_swap C l p q ps e Dq L).
  Qed.

  Theorem pce_lift C ps qs e : Forall2 PCE ps qs -> LegalP C ps e -> forall o, PObs C ps e o <-> PObs C qs e o.
  Proof. intros F L. exact (pce_lift_aux C e ps qs F [] L). Qed.

  (** ** MT13: quotient semantics *)
  Definition saturate (R : Corr U PS) : Corr U PS :=
    fun i p => exists i' p', ICE i i' /\ R i' p' /\ PCE p' p.

  Lemma forall2_saturate R cs ps : Forall2 (saturate R) cs ps ->
    exists cs' ps', Forall2 ICE cs cs' /\ Forall2 R cs' ps' /\ Forall2 PCE ps' ps.
  Proof.
    induction 1 as [|i p cs ps (i' & p' & A & B & C) F (cs' & ps' & F1 & F2 & F3)].
    - exists [], []. repeat constructor.
    - exists (i' :: cs'), (p' :: ps'). repeat (constructor; auto).
  Qed.

  Theorem saturate_incl (R : Corr U PS) : DomPreserving R -> forall i p, InDom U i -> R i p -> saturate R i p.
  Proof. intros DP i p Di Rp. exists i, p. split; [apply ice_refl, Di|split; [exact Rp|apply pce_refl, (DP i p Rp Di)]]. Qed.

  Theorem saturate_secrel (R : Corr U PS) : SecRel R -> SecRel (saturate R).
  Proof.
    intros (DP & X). split.
    - intros i p (i' & p' & _ & _ & (_ & Dp & _)) _. exact Dp.
    - intros C cs ps e L F o. destruct (forall2_saturate R cs ps F) as (cs' & ps' & F1 & F2 & F3).
      pose proof (ice_legal C cs cs' e F1 L) as L'.
      rewrite (ice_lift C cs cs' e F1 L o), (X C cs' ps' e L' F2 o).
      apply (pce_lift C ps' ps e F3 (legal_lift U PS R C cs' ps' e DP F2 L') o).
  Qed.

  Theorem seceq_ice i j (p : Prof PS) : ICE i j -> SecEq j p -> SecEq i p.
  Proof.
    intros Hij (R & S & Rp). exists (saturate R). split; [apply saturate_secrel, S|].
    exists j, p. split; [exact Hij|split; [exact Rp|apply pce_refl, (proj1 S j p Rp (proj1 (proj2 Hij)))]].
  Qed.

  Theorem seceq_pce i (p q : Prof PS) : InDom U i -> SecEq i p -> PCE p q -> SecEq i q.
  Proof.
    intros Di (R & S & Rp) Hpq. exists (saturate R). split; [apply saturate_secrel, S|].
    exists i, p. split; [apply ice_refl, Di|split; [exact Rp|exact Hpq]].
  Qed.
End Equivalence.

Arguments ICE {U}. Arguments PCE {U PS}. Arguments saturate {U PS}.
