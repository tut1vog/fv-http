(** * IP42-IP46 (file IPAuth): authorised rewrites; protected and rewritable dimensions

    Intent Preservation (IP), phase III-B (authorised rewrites and
    semantic correlation).  Abstract; depends only on IP files and
    Stdlib.  No axiom is used.

    IP42, decomposition.  The observers of an intent space are split into
    a protected family [P] (dimensions that must be preserved) and a
    rewritable family [W] (dimensions a hop may change); the whole family
    is [P ++ W].  [meets_app]: the joint observer of [P ++ W] relates two
    intents iff both [obs_meets P] and [obs_meets W] do; [meets_app_finer_l],
    [meets_app_finer_r].  [P = []] protects nothing ([obs_meets []] is
    [obs_total]); [W = []] makes every dimension of the family protected.

    IP43, authorisation.  [Auth I := I -> I -> Prop]: [A i j] says that
    the hop may turn the intent [i] into [j].  It is not required to be
    reflexive, symmetric or transitive (an equivalence would be an
    observer; a rewrite such as "add a [Via] entry" or "lower the
    version" is not symmetric).  Two properties relate it to an observer:
    - [AFixes O A]: [A] changes nothing [O] sees ([A ⊆ oeq O]);
    - [AResp O A]: [A] is compatible with [oeq O] on both sides (it is a
      relation between [O]-classes).  [asat O A], the closure of [A]
      under [oeq O] on both sides, is the least [O]-compatible relation
      containing [A] ([asat_resp], [asat_incl], [asat_least]).

    IP44, authorised soundness, completeness, exactness (the owner's
    definitions, on the intents of [x : M1] under [S1] and of [y : M2]
    under [S2]):
    - [ASound A S1 S2 x y]: every intent of [y] is authorised from some
      intent of [x];
    - [AComplete A S1 S2 x y]: every intent of [x] has an authorised
      image among the intents of [y];
    - [AExact] = both ([aexact_iff] is definitional).
    Transformation versions [TASound], [TAComplete], [TAExact] (every
    pair of the relation [T]).  Protection: [APres P A S1 S2 x y :=
    IEq S1 S2 (obs_meets P) x y /\ ASound A S1 S2 x y] (the protected
    dimensions are preserved exactly, every change is authorised; this
    is the shape of SD's [Conforms], see IPAuthBridge), and
    [ASoundP P A := ASound (fun i j => A i j /\ oeq (obs_meets P) i j)]
    (one witness both authorises and protects).

    IP45, degenerate authorisations reduce to IP-I.
    - [asound_oeq], [acomplete_oeq], [aexact_oeq]: for [A := oeq O],
      [ASound] is [ISub S2 S1 O y x] (output below input: the direction
      of [IPPreserve.IPSound]), [AComplete] is [ISub S1 S2 O x y],
      [AExact] is [IEq S1 S2 O x y].  No hypothesis beyond [O] being an
      observer (symmetry of [oeq] is used).  [asound_eq]: [A := eq] is
      the case [O := obs_eq].
    - [asound_isub_char]: [ASound A] coincides with [ISub] under [O] for
      every interpretation and message iff [A] and [oeq O] are the same
      relation; so the observer condition is exactly "A is an observer's
      equivalence".  The halves: [asound_of_isub] ([oeq O ⊆ A] gives
      ISub => ASound) and [isub_of_asound] (= IP46).
    - [asound_total], [acomplete_total], [aexact_total]: [A] relating
      everything only says "if one side means something, so does the
      other"; [aexact_total] is IEq under [obs_total].  [asound_empty]:
      the empty authorisation holds only for a meaningless output.
    - Vacuity: [asound_uninterp] (a meaningless output is sound for
      every [A]), [acomplete_uninterp]; [asound_mono], [acomplete_mono].

    IP46, protected-dimension preservation.
    - [isub_of_asound]: if [A] fixes [O] (in particular [O = obs_meets
      P]), [ASound A] gives [ISub S2 S1 O y x] (soundness on the
      protected dimensions); [ieq_of_aexact]: [AExact A] gives [IEq] on
      them.  Soundness gives only the inclusion: [IPInstance5.fixes_sound_not_exact].
    - [afixes_iff]: "[ASound A] implies [ISub] under [O] for every
      interpretation and message" iff [AFixes O A]; so the hypothesis
      cannot be weakened uniformly.  It can be weakened pointwise:
      [isub_of_asound_on] needs [A] to fix [O] only on pairs of intents
      that [x] and [y] actually carry.
    - Converses fail ([IPInstance5.isub_not_asound]: protection holds,
      the change is not authorised).
    - [asoundp_apres]: the single-witness form implies [ISub] on [P] and
      [ASound A]; [apres_asoundp]: for an unambiguous input the converse
      holds; [IPInstance5.apres_not_asoundp]: for an ambiguous input it
      does not (the authorising and the protecting witness are different
      intents: the input may mean either; the output is authorised from
      one reading and agrees on [P] with the other). *)
From Stdlib Require Import List Setoid.
From FvHttp Require Import IPIntent IPPreserve IPRefine IPFamily.
Import ListNotations.

(** ** IP42 *)
Section Split.
  Context {I : Type}.

  Lemma meets_app (P W : list (Observer I)) i j :
    oeq (obs_meets (P ++ W)) i j <-> oeq (obs_meets P) i j /\ oeq (obs_meets W) i j.
  Proof.
    rewrite !meets_oeq. split.
    - intros H. split; intros O K; apply H, in_or_app; [left|right]; exact K.
    - intros [A B] O K. apply in_app_or in K as [K|K]; [apply A|apply B]; exact K.
  Qed.

  Lemma meets_app_finer_l (P W : list (Observer I)) : Finer (obs_meets (P ++ W)) (obs_meets P).
  Proof. intros i j E. apply (proj1 (meets_app P W i j) E). Qed.

  Lemma meets_app_finer_r (P W : list (Observer I)) : Finer (obs_meets (P ++ W)) (obs_meets W).
  Proof. intros i j E. apply (proj1 (meets_app P W i j) E). Qed.

  Lemma meets_nil_total i j : oeq (obs_meets (@nil (Observer I))) i j.
  Proof. exact Logic.I. Qed.

  Lemma meets_single (O : Observer I) i j : oeq (obs_meets [O]) i j <-> oeq O i j.
  Proof. cbn. split; [intros [A _]; exact A|intros A; split; [exact A|exact Logic.I]]. Qed.
End Split.

(** ** IP43 *)
Definition Auth (I : Type) : Type := I -> I -> Prop.

Section Auth.
  Context {I : Type}.

  Definition AFixes (O : Observer I) (A : Auth I) : Prop := forall i j, A i j -> oeq O i j.

  Definition AResp (O : Observer I) (A : Auth I) : Prop :=
    forall i i' j j', oeq O i i' -> oeq O j j' -> A i j -> A i' j'.

  Definition asat (O : Observer I) (A : Auth I) : Auth I :=
    fun i j => exists i' j', oeq O i i' /\ oeq O j j' /\ A i' j'.

  Lemma asat_incl O A i j : A i j -> asat O A i j.
  Proof. intros H. exists i, j. repeat split; [apply o_refl|apply o_refl|exact H]. Qed.

  Lemma asat_resp O A : AResp O (asat O A).
  Proof.
    intros i i' j j' Ei Ej (i0 & j0 & Ei0 & Ej0 & H). exists i0, j0.
    split; [exact (o_trans O _ _ _ (o_sym O _ _ Ei) Ei0)|]. split; [exact (o_trans O _ _ _ (o_sym O _ _ Ej) Ej0)|exact H].
  Qed.

  Lemma asat_least O (A B : Auth I) : AResp O B -> (forall i j, A i j -> B i j) -> forall i j, asat O A i j -> B i j.
  Proof. intros R Sub i j (i' & j' & Ei & Ej & H). exact (R i' i j' j (o_sym O _ _ Ei) (o_sym O _ _ Ej) (Sub _ _ H)). Qed.

  Lemma oeq_resp (O : Observer I) : AResp O (oeq O).
  Proof. intros i i' j j' Ei Ej H. exact (o_trans O _ _ _ (o_sym O _ _ Ei) (o_trans O _ _ _ H Ej)). Qed.

  Lemma oeq_fixes (O : Observer I) : AFixes O (oeq O).
  Proof. intros i j H. exact H. Qed.

  Lemma afixes_finer (O O' : Observer I) A : Finer O O' -> AFixes O A -> AFixes O' A.
  Proof. intros F H i j E. apply F, H, E. Qed.

  (** [A] fixes the protected family iff it fixes each of its members. *)
  Lemma afixes_meets (P : list (Observer I)) A : AFixes (obs_meets P) A <-> forall O, In O P -> AFixes O A.
  Proof.
    unfold AFixes. split.
    - intros H O K i j E. exact (proj1 (meets_oeq P i j) (H i j E) O K).
    - intros H i j E. apply meets_oeq. intros O K. exact (H O K i j E).
  Qed.

  (** ** IP44 *)
  Definition ASound {M1 M2} (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) (x : M1) (y : M2) : Prop :=
    forall j, S2 y j -> exists i, S1 x i /\ A i j.

  Definition AComplete {M1 M2} (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) (x : M1) (y : M2) : Prop :=
    forall i, S1 x i -> exists j, S2 y j /\ A i j.

  Definition AExact {M1 M2} (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) (x : M1) (y : M2) : Prop :=
    ASound A S1 S2 x y /\ AComplete A S1 S2 x y.

  Definition TASound {M1 M2} (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) (T : Trans M1 M2) : Prop :=
    forall x y, T x y -> ASound A S1 S2 x y.
  Definition TAComplete {M1 M2} (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) (T : Trans M1 M2) : Prop :=
    forall x y, T x y -> AComplete A S1 S2 x y.
  Definition TAExact {M1 M2} (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) (T : Trans M1 M2) : Prop :=
    forall x y, T x y -> AExact A S1 S2 x y.

  (** Protected dimensions preserved exactly, every change authorised (separate witnesses). *)
  Definition APres {M1 M2} (P : list (Observer I)) (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) (x : M1) (y : M2) : Prop :=
    IEq S1 S2 (obs_meets P) x y /\ ASound A S1 S2 x y.

  (** One witness authorises the change and agrees on the protected dimensions. *)
  Definition ASoundP {M1 M2} (P : list (Observer I)) (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) (x : M1) (y : M2) : Prop :=
    ASound (fun i j => A i j /\ oeq (obs_meets P) i j) S1 S2 x y.

  Definition TAPres {M1 M2} (P : list (Observer I)) (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) (T : Trans M1 M2) : Prop :=
    forall x y, T x y -> APres P A S1 S2 x y.

  Theorem aexact_iff {M1 M2} A (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    AExact A S1 S2 x y <-> ASound A S1 S2 x y /\ AComplete A S1 S2 x y.
  Proof. reflexivity. Qed.

  Theorem taexact_iff {M1 M2} A (S1 : Sem M1 I) (S2 : Sem M2 I) T :
    TAExact A S1 S2 T <-> TASound A S1 S2 T /\ TAComplete A S1 S2 T.
  Proof.
    split; [intros H; split; intros x y Txy; apply (H x y Txy)|intros [B C] x y Txy; split; [apply B|apply C]; exact Txy].
  Qed.

  Theorem asound_mono {M1 M2} (A A' : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    (forall i j, A i j -> A' i j) -> ASound A S1 S2 x y -> ASound A' S1 S2 x y.
  Proof. intros Sub H j Sj. destruct (H j Sj) as (i & Si & Aij). exists i. split; [exact Si|apply Sub, Aij]. Qed.

  Theorem acomplete_mono {M1 M2} (A A' : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    (forall i j, A i j -> A' i j) -> AComplete A S1 S2 x y -> AComplete A' S1 S2 x y.
  Proof. intros Sub H i Si. destruct (H i Si) as (j & Sj & Aij). exists j. split; [exact Sj|apply Sub, Aij]. Qed.

  Theorem aexact_mono {M1 M2} (A A' : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    (forall i j, A i j -> A' i j) -> AExact A S1 S2 x y -> AExact A' S1 S2 x y.
  Proof. intros Sub [B C]. split; [exact (asound_mono A A' _ _ _ _ Sub B)|exact (acomplete_mono A A' _ _ _ _ Sub C)]. Qed.

  (** Restricting a transformation keeps the guarantees. *)
  Theorem tasound_sub {M1 M2} A (S1 : Sem M1 I) (S2 : Sem M2 I) (T T' : Trans M1 M2) :
    (forall x y, T' x y -> T x y) -> TASound A S1 S2 T -> TASound A S1 S2 T'.
  Proof. intros Sub H x y Txy. apply H, Sub, Txy. Qed.

  (** Vacuity. *)
  Theorem asound_uninterp {M1 M2} A (S1 : Sem M1 I) (S2 : Sem M2 I) x y : ~ Interpretable S2 y -> ASound A S1 S2 x y.
  Proof. intros N j Sj. exfalso. apply N. exists j. exact Sj. Qed.

  Theorem acomplete_uninterp {M1 M2} A (S1 : Sem M1 I) (S2 : Sem M2 I) x y : ~ Interpretable S1 x -> AComplete A S1 S2 x y.
  Proof. intros N i Si. exfalso. apply N. exists i. exact Si. Qed.

  Theorem asound_interp {M1 M2} A (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    ASound A S1 S2 x y -> Interpretable S2 y -> Interpretable S1 x.
  Proof. intros H (j & Sj). destruct (H j Sj) as (i & Si & _). exists i. exact Si. Qed.

  Theorem acomplete_interp {M1 M2} A (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    AComplete A S1 S2 x y -> Interpretable S1 x -> Interpretable S2 y.
  Proof. intros H (i & Si). destruct (H i Si) as (j & Sj & _). exists j. exact Sj. Qed.

  (** ** IP45 *)
  Theorem asound_oeq {M1 M2} (O : Observer I) (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    ASound (oeq O) S1 S2 x y <-> ISub S2 S1 O y x.
  Proof.
    rewrite isub_lift. unfold ASound. split.
    - intros H j Sj. destruct (H j Sj) as (i & Si & E). exists i. split; [exact Si|apply o_sym, E].
    - intros H j Sj. destruct (H j Sj) as (i & Si & E). exists i. split; [exact Si|apply o_sym, E].
  Qed.

  Theorem acomplete_oeq {M1 M2} (O : Observer I) (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    AComplete (oeq O) S1 S2 x y <-> ISub S1 S2 O x y.
  Proof. rewrite isub_lift. reflexivity. Qed.

  Theorem aexact_oeq {M1 M2} (O : Observer I) (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    AExact (oeq O) S1 S2 x y <-> IEq S1 S2 O x y.
  Proof. unfold AExact. rewrite asound_oeq, acomplete_oeq, ieq_isub. tauto. Qed.

  Theorem asound_eq {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    ASound eq S1 S2 x y <-> ISub S2 S1 (obs_eq I) y x.
  Proof. exact (asound_oeq (obs_eq I) S1 S2 x y). Qed.

  Theorem aexact_eq {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    AExact eq S1 S2 x y <-> forall i, S1 x i <-> S2 y i.
  Proof. rewrite <- ieq_eq. exact (aexact_oeq (obs_eq I) S1 S2 x y). Qed.

  Theorem taexact_oeq {M1 M2} (O : Observer I) (S1 : Sem M1 I) (S2 : Sem M2 I) T :
    TAExact (oeq O) S1 S2 T <-> IPExact S1 S2 O T.
  Proof. unfold TAExact, IPExact. split; intros H x y Txy; specialize (H x y Txy); rewrite aexact_oeq in *; exact H. Qed.

  Theorem tasound_oeq {M1 M2} (O : Observer I) (S1 : Sem M1 I) (S2 : Sem M2 I) T :
    TASound (oeq O) S1 S2 T <-> IPSound S1 S2 O T.
  Proof. unfold TASound, IPSound. split; intros H x y Txy; specialize (H x y Txy); rewrite asound_oeq in *; exact H. Qed.

  Theorem tacomplete_oeq {M1 M2} (O : Observer I) (S1 : Sem M1 I) (S2 : Sem M2 I) T :
    TAComplete (oeq O) S1 S2 T <-> IPComplete S1 S2 O T.
  Proof. unfold TAComplete, IPComplete. split; intros H x y Txy; specialize (H x y Txy); rewrite acomplete_oeq in *; exact H. Qed.

  Theorem asound_of_isub {M1 M2} (O : Observer I) (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    (forall i j, oeq O i j -> A i j) -> ISub S2 S1 O y x -> ASound A S1 S2 x y.
  Proof. intros Sub H. apply (asound_mono (oeq O)); [exact Sub|apply (proj2 (asound_oeq O S1 S2 x y)), H]. Qed.

  (** Singleton messages on [unit] used as witnesses. *)
  Definition sone (i : I) : Sem unit I := fun _ k => k = i.

  Lemma asound_one (A : Auth I) i j : ASound A (sone i) (sone j) tt tt <-> A i j.
  Proof.
    unfold ASound, sone. split; [intros H; destruct (H j eq_refl) as (i' & -> & H'); exact H'|].
    intros H j' ->. exists i. auto.
  Qed.

  Lemma acomplete_one (A : Auth I) i j : AComplete A (sone i) (sone j) tt tt <-> A i j.
  Proof.
    unfold AComplete, sone. split; [intros H; destruct (H i eq_refl) as (j' & -> & H'); exact H'|].
    intros H i' ->. exists j. auto.
  Qed.

  Lemma isub_one (O : Observer I) i j : ISub (sone j) (sone i) O tt tt <-> oeq O i j.
  Proof.
    rewrite isub_lift. unfold sone. split.
    - intros H. destruct (H j eq_refl) as (i' & -> & E). apply o_sym, E.
    - intros E j' ->. exists i. split; [reflexivity|apply o_sym, E].
  Qed.

  (** [ASound A] is [ISub] under [O] everywhere exactly when [A] is [O]'s equivalence. *)
  Theorem asound_isub_char (O : Observer I) (A : Auth I) :
    (forall (M1 M2 : Type) (S1 : Sem M1 I) (S2 : Sem M2 I) x y, ASound A S1 S2 x y <-> ISub S2 S1 O y x) <->
    (forall i j, A i j <-> oeq O i j).
  Proof.
    split.
    - intros H i j. rewrite <- asound_one, <- isub_one. apply H.
    - intros E M1 M2 S1 S2 x y. rewrite <- asound_oeq. split; apply asound_mono; intros i j; apply E.
  Qed.

  (** The total and the empty authorisation. *)
  Theorem asound_total {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    ASound (fun _ _ => True) S1 S2 x y <-> (Interpretable S2 y -> Interpretable S1 x).
  Proof.
    split; [apply asound_interp|]. intros H j Sj. destruct (H (ex_intro _ j Sj)) as (i & Si). exists i. auto.
  Qed.

  Theorem acomplete_total {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    AComplete (fun _ _ => True) S1 S2 x y <-> (Interpretable S1 x -> Interpretable S2 y).
  Proof.
    split; [apply acomplete_interp|]. intros H i Si. destruct (H (ex_intro _ i Si)) as (j & Sj). exists j. auto.
  Qed.

  Theorem aexact_total {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    AExact (fun _ _ => True) S1 S2 x y <-> IEq S1 S2 (obs_total I) x y.
  Proof. exact (aexact_oeq (obs_total I) S1 S2 x y). Qed.

  Theorem asound_empty {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    ASound (fun _ _ => False) S1 S2 x y <-> ~ Interpretable S2 y.
  Proof.
    split; [intros H (j & Sj); destruct (H j Sj) as (_ & _ & [])|apply asound_uninterp].
  Qed.

  Theorem aexact_empty {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    AExact (fun _ _ => False) S1 S2 x y <-> ~ Interpretable S1 x /\ ~ Interpretable S2 y.
  Proof.
    unfold AExact. rewrite asound_empty. split.
    - intros [N C]. split; [intros (i & Si); destruct (C i Si) as (_ & _ & [])|exact N].
    - intros [N1 N2]. split; [exact N2|apply acomplete_uninterp, N1].
  Qed.

  (** With no protected dimension, [APres] is [ASound] plus "both or neither mean something". *)
  Theorem apres_nil {M1 M2} A (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    APres [] A S1 S2 x y <-> (Interpretable S1 x <-> Interpretable S2 y) /\ ASound A S1 S2 x y.
  Proof.
    unfold APres. cbn [obs_meets]. rewrite <- aexact_total. unfold AExact. rewrite asound_total, acomplete_total. tauto.
  Qed.

  (** With the maximal authorisation that fixes [P], [APres] is exact preservation of [P]. *)
  Theorem apres_max {M1 M2} P (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    APres P (oeq (obs_meets P)) S1 S2 x y <-> IEq S1 S2 (obs_meets P) x y.
  Proof.
    unfold APres. rewrite asound_oeq. split; [intros [E _]; exact E|].
    intros E. split; [exact E|exact (proj2 (proj1 (ieq_isub _ _ _ _ _) E))].
  Qed.

  (** ** IP46 *)
  Theorem isub_of_asound {M1 M2} (O : Observer I) (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    AFixes O A -> ASound A S1 S2 x y -> ISub S2 S1 O y x.
  Proof. intros F H. apply (proj1 (asound_oeq O S1 S2 x y)). apply (asound_mono A); [exact F|exact H]. Qed.

  Theorem isub_of_acomplete {M1 M2} (O : Observer I) (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    AFixes O A -> AComplete A S1 S2 x y -> ISub S1 S2 O x y.
  Proof. intros F H. apply (proj1 (acomplete_oeq O S1 S2 x y)). apply (acomplete_mono A); [exact F|exact H]. Qed.

  Theorem ieq_of_aexact {M1 M2} (O : Observer I) (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    AFixes O A -> AExact A S1 S2 x y -> IEq S1 S2 O x y.
  Proof. intros F H. apply (proj1 (aexact_oeq O S1 S2 x y)). apply (aexact_mono A); [exact F|exact H]. Qed.

  (** The protected-family form. *)
  Theorem protected_sound {M1 M2} (P : list (Observer I)) (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    (forall O, In O P -> AFixes O A) -> ASound A S1 S2 x y -> ISub S2 S1 (obs_meets P) y x.
  Proof. intros F. apply isub_of_asound, afixes_meets, F. Qed.

  Theorem protected_exact {M1 M2} (P : list (Observer I)) (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    (forall O, In O P -> AFixes O A) -> AExact A S1 S2 x y -> APres P A S1 S2 x y.
  Proof. intros F H. split; [apply (ieq_of_aexact _ A); [apply afixes_meets, F|exact H]|exact (proj1 H)]. Qed.

  Theorem tprotected_exact {M1 M2} (P : list (Observer I)) (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) T :
    (forall O, In O P -> AFixes O A) -> TAExact A S1 S2 T -> IPExact S1 S2 (obs_meets P) T /\ TAPres P A S1 S2 T.
  Proof.
    intros F H. split; [intros x y Txy; exact (proj1 (protected_exact P A S1 S2 x y F (H x y Txy)))|].
    intros x y Txy. exact (protected_exact P A S1 S2 x y F (H x y Txy)).
  Qed.

  (** The hypothesis cannot be weakened uniformly. *)
  Theorem afixes_iff (O : Observer I) (A : Auth I) :
    (forall (M1 M2 : Type) (S1 : Sem M1 I) (S2 : Sem M2 I) x y, ASound A S1 S2 x y -> ISub S2 S1 O y x) <-> AFixes O A.
  Proof.
    split.
    - intros H i j Aij. apply isub_one, (H unit unit (sone i) (sone j) tt tt), asound_one, Aij.
    - intros F M1 M2 S1 S2 x y. apply isub_of_asound, F.
  Qed.

  (** Pointwise: [A] need fix [O] only on the intents [x] and [y] carry. *)
  Theorem isub_of_asound_on {M1 M2} (O : Observer I) (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    (forall i j, S1 x i -> S2 y j -> A i j -> oeq O i j) -> ASound A S1 S2 x y -> ISub S2 S1 O y x.
  Proof.
    intros F H. apply isub_lift. intros j Sj. destruct (H j Sj) as (i & Si & Aij).
    exists i. split; [exact Si|apply o_sym, (F i j Si Sj Aij)].
  Qed.

  Theorem ieq_of_aexact_on {M1 M2} (O : Observer I) (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    (forall i j, S1 x i -> S2 y j -> A i j -> oeq O i j) -> AExact A S1 S2 x y -> IEq S1 S2 O x y.
  Proof.
    intros F [B C]. apply isub_antisym; [|exact (isub_of_asound_on O A S1 S2 x y F B)].
    apply isub_lift. intros i Si. destruct (C i Si) as (j & Sj & Aij). exists j. split; [exact Sj|exact (F i j Si Sj Aij)].
  Qed.

  (** Single witness against separate witnesses. *)
  Theorem asoundp_apres {M1 M2} P A (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    ASoundP P A S1 S2 x y -> ISub S2 S1 (obs_meets P) y x /\ ASound A S1 S2 x y.
  Proof.
    intros H. split.
    - apply (isub_of_asound _ (fun i j => A i j /\ oeq (obs_meets P) i j)); [intros i j [_ E]; exact E|exact H].
    - apply (asound_mono _ A _ _ _ _ (fun i j H' => proj1 H') H).
  Qed.

  Theorem apres_asoundp {M1 M2} P A (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    Unambiguous S1 x -> ISub S2 S1 (obs_meets P) y x -> ASound A S1 S2 x y -> ASoundP P A S1 S2 x y.
  Proof.
    intros U Hs Ha j Sj. destruct (Ha j Sj) as (i & Si & Aij).
    destruct (proj1 (isub_lift _ _ _ _ _) Hs j Sj) as (i' & Si' & E). rewrite <- (U i' i Si' Si) in Aij.
    exists i'. split; [exact Si'|split; [exact Aij|apply o_sym, E]].
  Qed.
End Auth.
