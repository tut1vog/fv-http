(** * IP48 (file IPAuthComp): sequential composition of authorised rewrites

    Intent Preservation (IP), phase III-B.  Abstract; depends only on IP
    files and Stdlib.  No axiom is used.

    Two stages, the first authorised by [A1], the second by [A2].  The
    composite is authorised by the relational composite
    [rcomp A1 A2 i k := exists j, A1 i j /\ A2 j k]:
    - [asound_comp], [acomplete_comp], [aexact_comp] for messages, when
      both stages read the intermediate message the same way;
      [tasound_comp], [tacomplete_comp], [taexact_comp] for
      transformations ([IPCompose.comp]).  No hypothesis.
    - [rcomp_oeq]: for [A1 = A2 = oeq O] the composite is [oeq O] again,
      so IP-I's [IPCompose.ip_sound_comp] is the case of an observer
      ([tasound_comp_oeq]).

    Relational composition against transitivity of one policy.  When the
    same policy [A] governs every hop, the composite is authorised by
    [A] itself only if [rcomp A A ⊆ A], i.e. [A] is transitive:
    - [asound_trans], [tasound_iter]: a transitive policy is closed
      under composition and under iteration of a stage (for iteration
      one also needs [A] reflexive on the intents present, since zero
      stages is the identity: [tasound_iter] assumes [ARefl A]);
    - [atrans_iff]: "[ASound A] of two stages implies [ASound A] of the
      composite for every interpretation and message" iff [A] is
      transitive -- so transitivity is exactly what one policy needs;
    - [IPInstance5.step_not_closed]: the non-transitive policy "the
      counter may grow by one" authorises each of two stages and not
      their composite (which needs "may grow by two" = [rcomp A A]).

    Intermediate readings (as in [IPCompose.ip_exact_comp_agree]).  If the
    first stage is judged with the reading [S2] of the intermediate
    message and the second with [S2'], the composite is sound for
    [rcomp A1 (rcomp B A2)] when the second reading is authorised from
    the first by [B] ([asound_comp_agree]); [B = eq] is "the second
    reader sees nothing the first did not" ([asound_comp_sub]).
    [asound_comp_needs_agree]: without such a condition both stages are
    authorised by [eq] against their own reading and the composite is
    not. *)
From Stdlib Require Import List Setoid Arith.
From FvHttp Require Import IPIntent IPPreserve IPCompose IPRefine IPAuth.
Import ListNotations.

Section AuthComp.
  Context {I : Type}.

  Definition rcomp (A1 A2 : Auth I) : Auth I := fun i k => exists j, A1 i j /\ A2 j k.

  Definition ATrans (A : Auth I) : Prop := forall i j k, A i j -> A j k -> A i k.
  Definition ARefl (A : Auth I) : Prop := forall i, A i i.

  Theorem asound_comp {M1 M2 M3} A1 A2 (S1 : Sem M1 I) (S2 : Sem M2 I) (S3 : Sem M3 I) x y z :
    ASound A1 S1 S2 x y -> ASound A2 S2 S3 y z -> ASound (rcomp A1 A2) S1 S3 x z.
  Proof.
    intros H K k Sk. destruct (K k Sk) as (j & Sj & Ajk). destruct (H j Sj) as (i & Si & Aij).
    exists i. split; [exact Si|exists j; auto].
  Qed.

  Theorem acomplete_comp {M1 M2 M3} A1 A2 (S1 : Sem M1 I) (S2 : Sem M2 I) (S3 : Sem M3 I) x y z :
    AComplete A1 S1 S2 x y -> AComplete A2 S2 S3 y z -> AComplete (rcomp A1 A2) S1 S3 x z.
  Proof.
    intros H K i Si. destruct (H i Si) as (j & Sj & Aij). destruct (K j Sj) as (k & Sk & Ajk).
    exists k. split; [exact Sk|exists j; auto].
  Qed.

  Theorem aexact_comp {M1 M2 M3} A1 A2 (S1 : Sem M1 I) (S2 : Sem M2 I) (S3 : Sem M3 I) x y z :
    AExact A1 S1 S2 x y -> AExact A2 S2 S3 y z -> AExact (rcomp A1 A2) S1 S3 x z.
  Proof.
    intros [H H'] [K K']. split; [exact (asound_comp _ _ _ _ _ _ _ _ H K)|exact (acomplete_comp _ _ _ _ _ _ _ _ H' K')].
  Qed.

  Theorem tasound_comp {M1 M2 M3} A1 A2 (S1 : Sem M1 I) (S2 : Sem M2 I) (S3 : Sem M3 I) T U :
    TASound A1 S1 S2 T -> TASound A2 S2 S3 U -> TASound (rcomp A1 A2) S1 S3 (comp T U).
  Proof. intros H K x z (y & Txy & Uyz). exact (asound_comp _ _ _ _ _ _ _ _ (H x y Txy) (K y z Uyz)). Qed.

  Theorem tacomplete_comp {M1 M2 M3} A1 A2 (S1 : Sem M1 I) (S2 : Sem M2 I) (S3 : Sem M3 I) T U :
    TAComplete A1 S1 S2 T -> TAComplete A2 S2 S3 U -> TAComplete (rcomp A1 A2) S1 S3 (comp T U).
  Proof. intros H K x z (y & Txy & Uyz). exact (acomplete_comp _ _ _ _ _ _ _ _ (H x y Txy) (K y z Uyz)). Qed.

  Theorem taexact_comp {M1 M2 M3} A1 A2 (S1 : Sem M1 I) (S2 : Sem M2 I) (S3 : Sem M3 I) T U :
    TAExact A1 S1 S2 T -> TAExact A2 S2 S3 U -> TAExact (rcomp A1 A2) S1 S3 (comp T U).
  Proof. intros H K x z (y & Txy & Uyz). exact (aexact_comp _ _ _ _ _ _ _ _ (H x y Txy) (K y z Uyz)). Qed.

  (** The observer case: IP-I's composition. *)
  Lemma rcomp_oeq (O : Observer I) i k : rcomp (oeq O) (oeq O) i k <-> oeq O i k.
  Proof. split; [intros (j & A & B); exact (o_trans O _ _ _ A B)|intros E; exists k; split; [exact E|apply o_refl]]. Qed.

  Theorem tasound_comp_oeq {M1 M2 M3} (O : Observer I) (S1 : Sem M1 I) (S2 : Sem M2 I) (S3 : Sem M3 I) T U :
    IPSound S1 S2 O T -> IPSound S2 S3 O U -> IPSound S1 S3 O (comp T U).
  Proof.
    rewrite <- !tasound_oeq. intros H K x z C. apply (asound_mono (rcomp (oeq O) (oeq O))); [intros i k; apply rcomp_oeq|].
    exact (tasound_comp _ _ _ _ _ _ _ H K x z C).
  Qed.

  (** ** One policy: transitivity *)
  Theorem asound_trans {M1 M2 M3} A (S1 : Sem M1 I) (S2 : Sem M2 I) (S3 : Sem M3 I) x y z :
    ATrans A -> ASound A S1 S2 x y -> ASound A S2 S3 y z -> ASound A S1 S3 x z.
  Proof.
    intros Tr H K. apply (asound_mono (rcomp A A)); [intros i k (j & P & Q); exact (Tr i j k P Q)|].
    exact (asound_comp _ _ _ _ _ _ _ _ H K).
  Qed.

  Theorem aexact_trans {M1 M2 M3} A (S1 : Sem M1 I) (S2 : Sem M2 I) (S3 : Sem M3 I) x y z :
    ATrans A -> AExact A S1 S2 x y -> AExact A S2 S3 y z -> AExact A S1 S3 x z.
  Proof.
    intros Tr H K. apply (aexact_mono (rcomp A A)); [intros i k (j & P & Q); exact (Tr i j k P Q)|].
    exact (aexact_comp _ _ _ _ _ _ _ _ H K).
  Qed.

  Theorem tasound_iter {M} A (S : Sem M I) (T : Trans M M) :
    ARefl A -> ATrans A -> TASound A S S T -> forall n, TASound A S S (Nat.iter n (fun R => comp R T) eq).
  Proof.
    intros Rf Tr H n. induction n as [|n IH]; cbn.
    - intros x y <- j Sj. exists j. split; [exact Sj|apply Rf].
    - intros x z (y & Rxy & Tyz). exact (asound_trans A S S S x y z Tr (IH x y Rxy) (H y z Tyz)).
  Qed.

  Theorem atrans_iff (A : Auth I) :
    (forall (M1 M2 M3 : Type) (S1 : Sem M1 I) (S2 : Sem M2 I) (S3 : Sem M3 I) x y z,
        ASound A S1 S2 x y -> ASound A S2 S3 y z -> ASound A S1 S3 x z) <-> ATrans A.
  Proof.
    split; [|intros Tr M1 M2 M3 S1 S2 S3 x y z; apply asound_trans, Tr].
    intros H i j k Aij Ajk. apply (asound_one A i k).
    apply (H unit unit unit (sone i) (sone j) (sone k) tt tt tt); apply asound_one; assumption.
  Qed.

  (** ** Two readings of the intermediate message *)
  Theorem asound_comp_agree {M1 M2 M3} A1 B A2 (S1 : Sem M1 I) (S2 S2' : Sem M2 I) (S3 : Sem M3 I) x y z :
    ASound A1 S1 S2 x y -> ASound B S2 S2' y y -> ASound A2 S2' S3 y z -> ASound (rcomp A1 (rcomp B A2)) S1 S3 x z.
  Proof. intros H E K. exact (asound_comp _ _ _ _ _ _ _ _ H (asound_comp _ _ _ _ _ _ _ _ E K)). Qed.

  Theorem asound_comp_sub {M1 M2 M3} A1 A2 (S1 : Sem M1 I) (S2 S2' : Sem M2 I) (S3 : Sem M3 I) x y z :
    ASound A1 S1 S2 x y -> (forall j, S2' y j -> S2 y j) -> ASound A2 S2' S3 y z -> ASound (rcomp A1 A2) S1 S3 x z.
  Proof.
    intros H E K. apply (asound_mono (rcomp A1 (rcomp eq A2))).
    - intros i k (j & P & (j' & <- & Q)). exists j. auto.
    - apply (asound_comp_agree _ _ _ S1 S2 S2' S3 x y z H); [|exact K]. intros j Sj. exists j. auto.
  Qed.

  Theorem acomplete_comp_sub {M1 M2 M3} A1 A2 (S1 : Sem M1 I) (S2 S2' : Sem M2 I) (S3 : Sem M3 I) x y z :
    AComplete A1 S1 S2 x y -> (forall j, S2 y j -> S2' y j) -> AComplete A2 S2' S3 y z -> AComplete (rcomp A1 A2) S1 S3 x z.
  Proof.
    intros H E K i Si. destruct (H i Si) as (j & Sj & P). destruct (K j (E j Sj)) as (k & Sk & Q).
    exists k. split; [exact Sk|exists j; auto].
  Qed.
End AuthComp.

(** Both stages authorised by [eq] against their own reading; the composite is not. *)
Theorem asound_comp_needs_agree :
  ASound eq sid sid true true /\ ASound eq sneg sid true false /\ ~ ASound (rcomp eq eq) sid sid true false.
Proof.
  unfold sid, sneg, fsem. split; [intros j E; exists j; auto|]. split.
  - intros j E. cbn in E. subst j. exists false. split; reflexivity.
  - intros H. destruct (H false eq_refl) as (i & E & (j & E1 & E2)). cbn in *. congruence.
Qed.
