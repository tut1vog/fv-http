(** * IP47 (file IPAuthJoint): per-field against joint authorisation; loss of correlation

    Intent Preservation (IP), phase III-B.  Abstract; depends only on IP
    files and Stdlib.  No axiom is used.

    A per-field authorisation is a list [As] of authorisations aligned
    with a family [Os] (position [f] says which rewrites of field [O_f]
    are allowed); [FieldResp Os As]: each [A_f] is a relation between
    [O_f]-classes ([IPAuth.AResp], compatible on both sides).  The joint
    authorisation they define is the product [AProd As i j := every
    A_f i j].  Per-field soundness [PerField As S1 S2 x y]: each [A_f]
    separately is sound ([IPAuth.ASound]); joint soundness: [ASound
    (AProd As)].

    - [aprod_perfield]: joint => per-field, with no hypothesis (the same
      witness serves every field); [aprod_perfield_c] for completeness.
    - [field_corr_loss] (the abstract counterexample): with
      [As = [oeq OA; oeq OB]] on [bool * bool] ("each field of the output
      takes a value the field has in the input"), the diagonal message
      {(0,0),(1,1)} rewritten to the anti-diagonal {(0,1),(1,0)} is
      authorised field by field and not jointly: the correlation
      "the two fields are equal" is lost although every field change is
      authorised.
    - [frect_fauth] (structural sufficient condition): if the input is
      rectangular for the family ([IPFamily.FRect]) and the family is
      non-empty, per-field soundness implies joint soundness, for every
      [O]-compatible per-field authorisation and every output.
      [frect_fauth_c]: completeness, with the output rectangular.
    - [fauth_lifts_iff] (necessary and sufficient): for a non-empty
      family, "per-field soundness implies joint soundness for every
      compatible per-field authorisation and every output"
      ([FAuthLifts]) is exactly [FRect] of the input.  No independence
      and no decidability.  The condition is not circular: [FRect]
      mentions only [S x] and the observers.  [fauth_nil]: for the
      empty family the property says "a meaningful output needs a
      meaningful input", which [FRect] (guarded by interpretability)
      does not see.
    - Comparison with IP-III-A.  [fauth_sound]: [FAuthLifts] implies
      [IPAsym.FSoundLifts] (take [A_f := oeq O_f]); [fauth_sound_iff]:
      under joint independence the two coincide (with
      [IPRelRect.FRelRect]).  Without independence [FAuthLifts] is
      strictly stronger ([IPInstance5.xor_auth]: on the XOR family the
      full message lifts soundness and not authorisation; and for a
      duplicated field [[OA; OA]] two different policies on the same
      field need not have a common witness, [IPInstance5.dup_auth]).  The
      reason is that an authorisation of field [f] is a relation between
      [O_f]-classes of input and output, not an equivalence: the
      per-field witnesses need not be [O_f]-equivalent to the output
      intent, so the relative closure (which builds the common witness
      from the output intent itself) does not apply, and the absolute
      rectangle is what is needed. *)
From Stdlib Require Import List Setoid.
From FvHttp Require Import IPIntent IPPreserve IPRefine IPJoint IPRect IPLift IPFamily IPFLift IPAsym IPRelRect IPAuth.
Import ListNotations.

Section AuthJoint.
  Context {I : Type}.

  Definition AProd (As : list (Auth I)) : Auth I := fun i j => Forall (fun A => A i j) As.

  Definition FieldResp (Os : list (Observer I)) (As : list (Auth I)) : Prop := Forall2 AResp Os As.

  Definition PerField {M1 M2} (As : list (Auth I)) (S1 : Sem M1 I) (S2 : Sem M2 I) (x : M1) (y : M2) : Prop :=
    Forall (fun A => ASound A S1 S2 x y) As.

  Definition PerFieldC {M1 M2} (As : list (Auth I)) (S1 : Sem M1 I) (S2 : Sem M2 I) (x : M1) (y : M2) : Prop :=
    Forall (fun A => AComplete A S1 S2 x y) As.

  Definition FAuthLifts (Os : list (Observer I)) {M} (S : Sem M I) (x : M) : Prop :=
    forall As, FieldResp Os As -> forall (M2 : Type) (S2 : Sem M2 I) (y : M2), PerField As S S2 x y -> ASound (AProd As) S S2 x y.

  (** Joint implies per-field. *)
  Theorem aprod_perfield {M1 M2} As (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    ASound (AProd As) S1 S2 x y -> PerField As S1 S2 x y.
  Proof.
    intros H. apply Forall_forall. intros A K j Sj. destruct (H j Sj) as (i & Si & P).
    exists i. split; [exact Si|exact (proj1 (Forall_forall _ _) P A K)].
  Qed.

  Theorem aprod_perfield_c {M1 M2} As (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    AComplete (AProd As) S1 S2 x y -> PerFieldC As S1 S2 x y.
  Proof.
    intros H. apply Forall_forall. intros A K i Si. destruct (H i Si) as (j & Sj & P).
    exists j. split; [exact Sj|exact (proj1 (Forall_forall _ _) P A K)].
  Qed.

  (** The common-witness lemma: rectangularity combines per-field witnesses. *)
  Lemma choose_fields {M} (S : Sem M I) (x : M) (Q : Auth I -> I -> Prop) Os As :
    Forall2 (fun O A => (forall k k', oeq O k k' -> Q A k -> Q A k') /\ exists k, S x k /\ Q A k) Os As ->
    exists ks, Forall2 (fun _ k => S x k) Os ks /\
      (forall c, Forall2 (fun O k => oeq O c k) Os ks -> Forall (fun A => Q A c) As).
  Proof.
    intros F. induction F as [|O A Os' As' [R (k & Sk & Qk)] F IH].
    - exists []. split; [apply Forall2_nil|intros c _; apply Forall_nil].
    - destruct IH as (ks & G & H). exists (k :: ks). split; [constructor; assumption|].
      intros c G'. inversion G' as [|? ? ? ? E G'']; subst. constructor.
      + exact (R k c (o_sym O _ _ E) Qk).
      + exact (H c G'').
  Qed.

  Lemma frect_fields {M} (S : Sem M I) (x : M) (Q : Auth I -> I -> Prop) Os As :
    Os <> [] -> FRect S Os x ->
    Forall2 (fun O A => (forall k k', oeq O k k' -> Q A k -> Q A k') /\ exists k, S x k /\ Q A k) Os As ->
    exists c, S x c /\ Forall (fun A => Q A c) As.
  Proof.
    intros NE R F. destruct (choose_fields S x Q Os As F) as (ks & G & H).
    assert (Ix : Interpretable S x).
    { destruct F as [|O A Os' As' (_ & k & Sk & _) _]; [contradiction|]. exists k. exact Sk. }
    destruct (R Ix ks G) as (c & Sc & E). exists c. split; [exact Sc|exact (H c E)].
  Qed.

  (** ** Sufficiency *)
  Theorem frect_fauth Os {M} (S : Sem M I) x : Os <> [] -> FRect S Os x -> FAuthLifts Os S x.
  Proof.
    intros NE R As FR M2 S2 y PF j Sj.
    apply (frect_fields S x (fun A k => A k j) Os As NE R). clear NE R.
    induction FR as [|O A Os' As' RA FR IH]; constructor.
    - split; [intros k k' E H; exact (RA k k' j j E (o_refl O j) H)|].
      inversion PF as [|? ? PA _]; subst. exact (PA j Sj).
    - inversion PF as [|? ? _ PF']; subst. exact (IH PF').
  Qed.

  Theorem frect_fauth_c Os As {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    Os <> [] -> FRect S2 Os y -> FieldResp Os As -> PerFieldC As S1 S2 x y -> AComplete (AProd As) S1 S2 x y.
  Proof.
    intros NE R FR PF i Si.
    apply (frect_fields S2 y (fun A k => A i k) Os As NE R). clear NE R.
    induction FR as [|O A Os' As' RA FR IH]; constructor.
    - split; [intros k k' E H; exact (RA i i k k' (o_refl O i) E H)|].
      inversion PF as [|? ? PA _]; subst. exact (PA i Si).
    - inversion PF as [|? ? _ PF']; subst. exact (IH PF').
  Qed.

  (** ** Necessity *)
  Lemma fields_of_choice {M} (S : Sem M I) (x : M) Os ks :
    Forall2 (fun _ k => S x k) Os ks ->
    exists As, FieldResp Os As /\ (forall c j, AProd As c j <-> Forall2 (fun O k => oeq O c k) Os ks) /\
      Forall (fun A => exists i, S x i /\ forall j, A i j) As.
  Proof.
    intros F. induction F as [|O k Os' ks' Sk F IH].
    - exists []. split; [constructor|]. split; [intros c j; split; constructor|constructor].
    - destruct IH as (As & FR & E & W). exists ((fun c (_ : I) => oeq O c k) :: As). split.
      + constructor; [|exact FR]. intros i i' j j' Ei _ H. exact (o_trans O _ _ _ (o_sym O _ _ Ei) H).
      + split.
        * intros c j. unfold AProd. rewrite Forall_cons_iff. fold (AProd As c j). rewrite (E c j).
          split; [intros [A B]; constructor; assumption|intros G; inversion G; subst; split; assumption].
        * constructor; [|exact W]. exists k. split; [exact Sk|intros _; apply o_refl].
  Qed.

  Theorem fauth_frect Os {M} (S : Sem M I) x : FAuthLifts Os S x -> FRect S Os x.
  Proof.
    intros L (k0 & S0) ks F. destruct (fields_of_choice S x Os ks F) as (As & FR & E & W).
    assert (PF : PerField As S (sone k0) x tt).
    { apply Forall_forall. intros A K j _. destruct (proj1 (Forall_forall _ _) W A K) as (i & Si & H).
      exists i. split; [exact Si|apply H]. }
    destruct (L As FR unit (sone k0) tt PF k0 eq_refl) as (c & Sc & P).
    exists c. split; [exact Sc|exact (proj1 (E c k0) P)].
  Qed.

  Theorem fauth_lifts_iff Os {M} (S : Sem M I) x : Os <> [] -> (FAuthLifts Os S x <-> FRect S Os x).
  Proof. intros NE. split; [apply fauth_frect|apply frect_fauth, NE]. Qed.

  Theorem fauth_nil {M} (S : Sem M I) x :
    FAuthLifts [] S x <-> forall (M2 : Type) (S2 : Sem M2 I) (y : M2), Interpretable S2 y -> Interpretable S x.
  Proof.
    split.
    - intros L M2 S2 y (j & Sj). destruct (L [] (Forall2_nil _) M2 S2 y (Forall_nil _) j Sj) as (i & Si & _).
      exists i. exact Si.
    - intros H As FR M2 S2 y _ j Sj. inversion FR; subst. destruct (H M2 S2 y (ex_intro _ j Sj)) as (i & Si).
      exists i. split; [exact Si|constructor].
  Qed.

  (** ** Comparison with soundness lifting *)
  Lemma fieldresp_oeq Os : FieldResp Os (map (fun O => oeq O) Os).
  Proof. induction Os as [|O Os IH]; constructor; [apply oeq_resp|exact IH]. Qed.

  Lemma aprod_oeq Os i j : AProd (map (fun O => oeq O) Os) i j <-> oeq (obs_meets Os) i j.
  Proof.
    unfold AProd. rewrite Forall_map, Forall_forall, meets_oeq. reflexivity.
  Qed.

  Theorem fauth_sound Os {M} (S : Sem M I) x : FAuthLifts Os S x -> FSoundLifts Os S x.
  Proof.
    intros L M2 S2 y H. apply (proj1 (asound_oeq (obs_meets Os) S S2 x y)).
    apply (asound_mono (AProd (map (fun O => oeq O) Os))); [intros i j; apply aprod_oeq|].
    apply (L _ (fieldresp_oeq Os)). apply Forall_map, Forall_forall. intros O K.
    apply (proj2 (asound_oeq O S S2 x y)), H, K.
  Qed.

  Theorem fauth_sound_iff Os {M} (S : Sem M I) x :
    Os <> [] -> FIndep Os -> (FAuthLifts Os S x <-> FSoundLifts Os S x).
  Proof. intros NE FI. rewrite (fauth_lifts_iff Os S x NE). symmetry. apply fsound_lifts_iff; assumption. Qed.

  Theorem fauth_relrect_iff Os {M} (S : Sem M I) x :
    Os <> [] -> FIndep Os -> (FAuthLifts Os S x <-> FRelRect Os S x).
  Proof. intros NE FI. rewrite (fauth_sound_iff Os S x NE FI). apply fsound_relrect_iff. Qed.

  (** Transformation form: on [D], per-field soundness of every output lifts to joint soundness. *)
  Theorem tfauth {M1 M2} Os As (S1 : Sem M1 I) (S2 : Sem M2 I) (D : M1 -> Prop) (T : Trans M1 M2) :
    Os <> [] -> (forall x, D x -> FRect S1 Os x) -> FieldResp Os As ->
    (forall x y, D x -> T x y -> PerField As S1 S2 x y) -> forall x y, D x -> T x y -> ASound (AProd As) S1 S2 x y.
  Proof. intros NE R FR H x y Dx Txy. exact (frect_fauth Os S1 x NE (R x Dx) As FR M2 S2 y (H x y Dx Txy)). Qed.
End AuthJoint.

(** ** Loss of correlation *)
Theorem field_corr_loss :
  FieldResp [OA; OB] [oeq OA; oeq OB] /\ PerField [oeq OA; oeq OB] sshape sshape Diag Anti /\
  ~ ASound (AProd [oeq OA; oeq OB]) sshape sshape Diag Anti /\ ~ FAuthLifts [OA; OB] sshape Diag.
Proof.
  split; [repeat constructor; apply oeq_resp|]. split.
  - repeat constructor; intros [a b] H; cbn in H.
    + exists (a, a). cbn. auto.
    + exists (b, b). cbn. auto.
  - split.
    + intros H. destruct (H (false, true) ltac:(cbn; discriminate)) as ([a b] & D & P).
      inversion P as [|? ? E1 P1]; subst. inversion P1 as [|? ? E2 _]; subst. cbn in *. congruence.
    + intros L. apply diag_not_rect, frect_pair, fauth_frect, L.
Qed.
