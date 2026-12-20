(** * IP31-IP34 (file IPAsym): asymmetric lifting for finite families; soundness and rectangularity

    Intent Preservation (IP), phase III-A (asymmetric preservation).
    Abstract: nothing here mentions HTTP; the file depends only on IP
    files and Stdlib.  No axiom is used.  A family is a list [Os] of
    observers; its joint observer is [IPFamily.obs_meets Os].

    IP31, the four asymmetric lifting properties.  [IPFLift.FLifts]
    asks, for a fixed input [x] and every target space, interpretation
    and output [y], that component-wise equivalence imply joint
    equivalence.  The asymmetric versions keep this quantification
    and replace [IEq] by one inclusion [ISub]:
    - [FSoundLifts Os S x] (source side, soundness): for every output
      [y], if no member observes in [y] anything it does not observe in
      [x], then neither does the joint observer -- the output invents
      no joint intent;
    - [FCompleteLifts Os S x] (source side, completeness): for every
      output [y], if every member's observation of [x] is kept in [y],
      the joint observation of [x] is kept;
    - [FCompleteInto Os S y] (target side, completeness): for a fixed
      output [y], for every input [x] whose member observations are
      kept in [y], the joint observation of [x] is kept;
    - [FSoundFrom Os S y] (target side, soundness): for a fixed output
      [y], for every input [x] that covers [y] member-wise, [x] covers
      [y] jointly.
    The four are only two properties of the fixed message [w]: "every
    [z] below [w] member-wise is below it jointly" ([FSoundLifts w],
    [FCompleteInto w]) and "every [z] above [w] member-wise is above
    it jointly" ([FCompleteLifts w], [FSoundFrom w]);
    [fcomplete_into_sound] and [fsound_from_complete] are these
    identities (definitional, by renaming bound variables).  What
    differs between soundness and completeness is on which side of the
    inclusion the fixed message stands.  IPDual studies the second
    property; this file and IPRelRect the first.

    The family decorrelation [fdec Os S] gives [x] every intent that
    each member observes in [x] (one witness per member, possibly
    different ones): the family form of [IPJoint.sdec]
    ([sdec_fdec]).  Its member observations are those of [x]
    ([fdec_comp]) and its joint observation contains [x]'s
    ([fdec_complete]).

    IP32, sufficiency.  [frect_sound]: for a non-empty family, an input
    that is rectangular for the family ([IPFamily.FRect]) lifts
    member-wise soundness to joint soundness, for every output.  No
    independence, no decidability.  [Os <> []] is needed: [fsound_nil]
    (the empty family lifts soundness iff the message is interpretable
    whenever the intent space is inhabited) against [FRect]'s guard
    [Interpretable S x ->], which makes every uninterpretable message
    rectangular ([frect_sound_nil_fails]).

    IP33, necessity.  [fsound_frect]: under joint independence
    ([IPFLift.FIndep]) an input that lifts soundness is rectangular.  No
    decidability: the witness output is [x] under [fdec Os S] (the
    decorrelated product of [x]'s projections), whose components are
    included in [x]'s; [FIndep] produces, for any choice of one intent
    of [x] per member, an intent of the decorrelated message realising
    the choice; joint soundness puts it (up to the joint observer) in
    [x].  [fdec_frect] isolates the step "the decorrelated message adds
    no joint intent => rectangular" under [FIndep].

    IP34.  [fsound_lifts_iff]: for a non-empty, jointly independent
    family, [FSoundLifts S x <-> FRect S x].  Binary agreement:
    [fsound_two] ([FSoundLifts [O1;O2] <-> IPRect.JRect O1 O2] under
    [IPJoint.Indep], no decidability, where IP18's exact version needed
    it), and [rect_in_sound_via_family] re-derives
    [IPRect.rect_in_sound] from [frect_sound].  [ip_sound_lift_frect]
    is the transformation form (as [IPLift.lift_iff_thin]). *)
From Stdlib Require Import List Setoid.
From FvHttp Require Import IPIntent IPPreserve IPRefine IPJoint IPRect IPLift IPFamily IPFLift.
Import ListNotations.

(** List facts used in IP-III-A. *)
Lemma forall2_and {A B} (P Q : A -> B -> Prop) l l' :
  Forall2 P l l' -> Forall2 Q l l' -> Forall2 (fun a b => P a b /\ Q a b) l l'.
Proof.
  intros F. induction F as [|a b l0 l0' Hp F IH]; intros G; [constructor|].
  inversion G as [|? ? ? ? Hq G']; subst. constructor; [split; assumption|exact (IH G')].
Qed.

Lemma forall2_in_impl {A B} (P Q : A -> B -> Prop) l l' :
  Forall2 P l l' -> (forall a b, In a l -> P a b -> Q a b) -> Forall2 Q l l'.
Proof.
  intros F. induction F as [|a b l0 l0' Hp F IH]; intros H; constructor.
  - apply H; [left; reflexivity|exact Hp].
  - apply IH. intros a' b' K. apply H. right. exact K.
Qed.

Lemma forall2_nth {A B} (P : A -> B -> Prop) l l' :
  Forall2 P l l' -> forall m a, nth_error l m = Some a -> exists b, nth_error l' m = Some b /\ P a b.
Proof.
  intros F. induction F as [|a b l0 l0' Hp F IH]; intros [|m] a' E; cbn in E; try discriminate E.
  - injection E as <-. exists b. split; [reflexivity|exact Hp].
  - exact (IH m a' E).
Qed.

Lemma forall2_pos_impl {A B} (P Q : A -> B -> Prop) l l' :
  Forall2 P l l' -> (forall m a b, nth_error l m = Some a -> nth_error l' m = Some b -> P a b -> Q a b) ->
  Forall2 Q l l'.
Proof.
  intros F. induction F as [|a b l0 l0' Hp F IH]; intros H; constructor.
  - exact (H 0 a b eq_refl eq_refl Hp).
  - apply IH. intros m a' b' E E'. exact (H (S m) a' b' E E').
Qed.

Section Asym.
  Context {I : Type}.

  (** ** IP31 *)
  Definition FSoundLifts (Os : list (Observer I)) {M} (S : Sem M I) (x : M) : Prop :=
    forall (M2 : Type) (S2 : Sem M2 I) (y : M2),
      (forall O, In O Os -> ISub S2 S O y x) -> ISub S2 S (obs_meets Os) y x.

  Definition FCompleteLifts (Os : list (Observer I)) {M} (S : Sem M I) (x : M) : Prop :=
    forall (M2 : Type) (S2 : Sem M2 I) (y : M2),
      (forall O, In O Os -> ISub S S2 O x y) -> ISub S S2 (obs_meets Os) x y.

  Definition FCompleteInto (Os : list (Observer I)) {M} (S : Sem M I) (y : M) : Prop :=
    forall (M1 : Type) (S1 : Sem M1 I) (x : M1),
      (forall O, In O Os -> ISub S1 S O x y) -> ISub S1 S (obs_meets Os) x y.

  Definition FSoundFrom (Os : list (Observer I)) {M} (S : Sem M I) (y : M) : Prop :=
    forall (M1 : Type) (S1 : Sem M1 I) (x : M1),
      (forall O, In O Os -> ISub S S1 O y x) -> ISub S S1 (obs_meets Os) y x.

  (** Target-side completeness is source-side soundness of the same message, and conversely (renaming). *)
  Theorem fcomplete_into_sound Os {M} (S : Sem M I) w : FCompleteInto Os S w <-> FSoundLifts Os S w.
  Proof. split; intros H; exact H. Qed.

  Theorem fsound_from_complete Os {M} (S : Sem M I) w : FSoundFrom Os S w <-> FCompleteLifts Os S w.
  Proof. split; intros H; exact H. Qed.

  (** Exact lifting from the two inclusions (the converse fails: IPDual). *)
  Theorem fsound_complete_flifts Os {M} (S : Sem M I) x :
    FSoundLifts Os S x -> FCompleteLifts Os S x -> FLifts Os S x.
  Proof.
    intros A B M2 S2 y E. apply isub_antisym.
    - apply B. intros O K. exact (proj1 (proj1 (ieq_isub _ _ _ _ _) (E O K))).
    - apply A. intros O K. exact (proj2 (proj1 (ieq_isub _ _ _ _ _) (E O K))).
  Qed.

  (** The family decorrelation. *)
  Definition fdec (Os : list (Observer I)) {M} (S : Sem M I) : Sem M I :=
    fun x c => forall O, In O Os -> Seen S O x c.

  Lemma fdec_incl Os {M} (S : Sem M I) x k : S x k -> fdec Os S x k.
  Proof. intros H O _. apply seen_intro, H. Qed.

  Lemma fdec_comp_sub Os {M} (S : Sem M I) x : forall O, In O Os -> ISub (fdec Os S) S O x x.
  Proof. intros O K i (c & Dc & E). exact (seen_sat _ _ _ _ _ (Dc O K) E). Qed.

  Theorem fdec_comp Os {M} (S : Sem M I) x : forall O, In O Os -> IEq S (fdec Os S) O x x.
  Proof.
    intros O K. apply isub_antisym; [|apply fdec_comp_sub, K].
    intros i (k & Sk & E). exists k. split; [apply fdec_incl, Sk|exact E].
  Qed.

  Theorem fdec_complete Os {M} (S : Sem M I) x : ISub S (fdec Os S) (obs_meets Os) x x.
  Proof. intros i (k & Sk & E). exists k. split; [apply fdec_incl, Sk|exact E]. Qed.

  Theorem sdec_fdec (O1 O2 : Observer I) {M} (S : Sem M I) x c : sdec O1 O2 S x c <-> fdec [O1; O2] S x c.
  Proof.
    split.
    - intros (k & k' & Sk & Sk' & A & B) O [<-|[<-|[]]]; [exists k|exists k']; split; [exact Sk|apply o_sym, A|exact Sk'|apply o_sym, B].
    - intros D. destruct (D O1 (or_introl eq_refl)) as (k & Sk & A). destruct (D O2 (or_intror (or_introl eq_refl))) as (k' & Sk' & B).
      exists k, k'. repeat split; [exact Sk|exact Sk'|apply o_sym, A|apply o_sym, B].
  Qed.

  (** ** IP32 *)
  Theorem frect_sound Os {M} (S : Sem M I) x : Os <> [] -> FRect S Os x -> FSoundLifts Os S x.
  Proof. intros NE R M2 S2 y H. exact (isub_frect S2 S Os y x NE H R). Qed.

  Theorem fsound_nil {M} (S : Sem M I) x : FSoundLifts [] S x <-> (I -> Interpretable S x).
  Proof.
    split.
    - intros L i. apply (seen_interpretable S (obs_total I) x i).
      apply (L unit (fun _ _ => True) tt (fun O K => match K with end)). exists i. split; exact Logic.I.
    - intros H M2 S2 y _ i _. apply seen_total, H, i.
  Qed.

  (** ** IP33 *)
  Theorem fdec_frect Os {M} (S : Sem M I) x : FIndep Os ->
    (forall c, fdec Os S x c -> Seen S (obs_meets Os) x c) -> FRect S Os x.
  Proof.
    intros FI H (k0 & S0) ks F.
    destruct (FI (fun m => nth m ks k0)) as (c & C).
    assert (Dc : fdec Os S x c).
    { intros O K. apply In_nth_error in K as (m & Hm). destruct (forall2_nth _ _ _ F m O Hm) as (b & Hb & Sb).
      exists b. split; [exact Sb|]. pose proof (C m O Hm) as E. rewrite (nth_error_nth ks m k0 Hb) in E. apply o_sym, E. }
    destruct (H c Dc) as (d & Sd & E). exists d. split; [exact Sd|].
    apply (forall2_pos_impl _ _ _ _ F). intros m O b Hm Hb _.
    pose proof (C m O Hm) as E'. rewrite (nth_error_nth ks m k0 Hb) in E'.
    exact (o_trans O _ _ _ (proj1 (meets_oeq Os d c) E O (nth_error_In _ _ Hm)) E').
  Qed.

  Theorem fsound_frect Os {M} (S : Sem M I) x : FIndep Os -> FSoundLifts Os S x -> FRect S Os x.
  Proof.
    intros FI L. apply fdec_frect; [exact FI|]. intros c Dc.
    exact (L M (fdec Os S) x (fdec_comp_sub Os S x) c (seen_intro _ _ _ _ Dc)).
  Qed.

  (** ** IP34 *)
  Theorem fsound_lifts_iff Os {M} (S : Sem M I) x :
    Os <> [] -> FIndep Os -> (FSoundLifts Os S x <-> FRect S Os x).
  Proof. intros NE FI. split; [apply fsound_frect, FI|apply frect_sound, NE]. Qed.

  Theorem fsound_two (O1 O2 : Observer I) {M} (S : Sem M I) x :
    Indep O1 O2 -> (FSoundLifts [O1; O2] S x <-> JRect O1 O2 S x).
  Proof.
    intros H. rewrite <- frect_pair. apply fsound_lifts_iff; [discriminate|apply findep_two, H].
  Qed.

  Theorem rect_in_sound_via_family (O1 O2 : Observer I) {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
    JRect O1 O2 S1 x -> CompEq O1 O2 S1 S2 x y -> ISub S2 S1 (obs_meet O1 O2) y x.
  Proof.
    intros R [A B]. apply (isub_finer (obs_meets [O1; O2]) _ (fun i j E => proj1 (meets_pair O1 O2 i j) E)).
    apply (frect_sound [O1; O2] S1 x ltac:(discriminate) (proj2 (frect_pair S1 O1 O2 x) R)).
    intros O [<-|[<-|[]]]; [exact (proj2 (proj1 (ieq_isub _ _ _ _ _) A))|exact (proj2 (proj1 (ieq_isub _ _ _ _ _) B))].
  Qed.

  (** The transformation form: on a domain [D], member-wise soundness implies joint soundness for every target and
      every transformation iff the inputs in [D] lift soundness. *)
  Theorem ip_sound_lift_iff Os {M1} (S1 : Sem M1 I) (D : M1 -> Prop) :
    (forall x, D x -> FSoundLifts Os S1 x) <->
    forall (M2 : Type) (S2 : Sem M2 I) (T : Trans M1 M2),
      (forall x y, D x -> T x y -> forall O, In O Os -> ISub S2 S1 O y x) ->
      forall x y, D x -> T x y -> ISub S2 S1 (obs_meets Os) y x.
  Proof.
    split.
    - intros L M2 S2 T H x y Dx Txy. apply (L x Dx). exact (H x y Dx Txy).
    - intros K x Dx M2 S2 y H. apply (K M2 S2 (fun x' y' => x' = x /\ y' = y)); [|exact Dx|split; reflexivity].
      intros x' y' _ [-> ->]. exact H.
  Qed.

  Theorem ip_sound_lift_frect Os {M1} (S1 : Sem M1 I) (D : M1 -> Prop) : Os <> [] -> FIndep Os ->
    (forall x, D x -> FRect S1 Os x) <->
    forall (M2 : Type) (S2 : Sem M2 I) (T : Trans M1 M2),
      (forall x y, D x -> T x y -> forall O, In O Os -> ISub S2 S1 O y x) ->
      forall x y, D x -> T x y -> ISub S2 S1 (obs_meets Os) y x.
  Proof.
    intros NE FI. rewrite <- ip_sound_lift_iff. split; intros H x Dx; apply (fsound_lifts_iff Os S1 x NE FI), H, Dx.
  Qed.
End Asym.
