(** * Profile v2: selecting optimal references in a fixed finite class (BW01–BW10)

    BV defines the structured order [SLe] and least and minimal references
    relative to a class [H].  BW fixes [H] to a finite list and asks
    whether the set of optimal candidates can be computed and certified.

    - BW01 [FinExt]: a finite class of extended references, given as a
      list of (residual domain set, residual reader) pairs, each with its
      legality and compatibility; [finext_extclass], [finext_wfp].
    - BW02 the instances below are non-degenerate: the implementation has
      a non-empty language, is well formed, and is not a member of the
      class up to [SEq] ([inst_a_nondegenerate], [inst_b_nondegenerate]).
    - BW03 [HCls g Hs]: the class of [g a] for [a] in the list [Hs]; the
      candidates are the members [M] with [SLe I M].
    - BW04 [minimals_cover] (any finite list with a boolean preorder) and
      [fin_cover]: every candidate is above a minimal candidate, under
      the explicit premise that [SLe] is decided by boolean functions on
      the class.
    - BW05 [fin_minimal_iff]: the minimal references of the class are
      exactly the computed front.
    - BW06 [fin_least_iff]: a least reference exists iff the front is
      non-empty and is a single [SEq] class; [fin_none]: no candidate iff
      the candidate list is empty.
    - BW07 [rinter_not_glb]: the plain intersection of relations is not
      a greatest lower bound for [RLe]; [rmeet] (one request similar to
      both, close if either closes) is ([rmeet_lower], [rmeet_greatest]).
    - BW08 [verdict]: from optional certificates for [SLe] the algorithm
      returns no candidate, a unique optimum, several incomparable minimal
      candidates, or "unknown".  [verdict_none], [verdict_unique],
      [verdict_many] hold for correct certificates ([CertOK]); the answer
      is "unknown" exactly when a needed certificate is missing
      ([verdict_unknown_iff]), which is not a proof that no candidate
      exists ([inst_d_unknown]).
    - BW09 in bridge/theories/ExtSelect.v: every certified optimum gives
      BU's lifecycle guarantee.
    - BW10 instances: a unique optimum above a non-minimal candidate
      ([inst_a_unique]); two incomparable minimal references inside an
      [ExtClass] with a common well-formed lower bound that has a
      non-empty language ([inst_b_many]); no candidate ([inst_c_none]);
      missing evidence ([inst_d_unknown]); and, for the whole [ExtClass]
      over [rd_nul] with any residual set [S], two candidates and no
      least reference ([extat_no_least]).

    Not claimed: that [SLe] is decidable in general (certificates are
    inputs), or a least reference for [ExtClass] with a free profile. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main SpRun CloseExec H1Infer Coverage Mono BehaviourOrder Approximation
  ImplContract Expressiveness CoreResidual ResidualDomain ParserSpace PrefixSufficient StreamRealize ExtContract
  StructOrder.
Import ListNotations.

(** ** Counting in filtered lists *)

Lemma forallb_ex {B} (f : B -> bool) l : forallb f l = false -> exists x, In x l /\ f x = false.
Proof.
  induction l as [|a l IH]; cbn; [discriminate|]. destruct (f a) eqn:Fa; cbn; intros H.
  - destruct (IH H) as (x & ? & ?). exists x. auto.
  - exists a. auto.
Qed.

Lemma filter_len_le {B} (f g : B -> bool) l : (forall x, In x l -> f x = true -> g x = true) ->
  length (filter f l) <= length (filter g l).
Proof.
  induction l as [|a l IH]; intros H; cbn; [lia|].
  assert (IH' := IH (fun x Hx => H x (or_intror Hx))).
  destruct (f a) eqn:Fa; [rewrite (H a (or_introl eq_refl) Fa); cbn; lia|]. destruct (g a); cbn; lia.
Qed.

Lemma filter_len_lt {B} (f g : B -> bool) l y : (forall x, In x l -> f x = true -> g x = true) ->
  In y l -> g y = true -> f y = false -> length (filter f l) < length (filter g l).
Proof.
  induction l as [|a l IH]; intros H Hy Gy Fy; [destruct Hy|]. cbn.
  assert (H' : forall x, In x l -> f x = true -> g x = true) by (intros; apply H; [right|]; assumption).
  destruct Hy as [<-|Hy].
  - rewrite Fy, Gy. cbn. pose proof (filter_len_le f g l H'). lia.
  - specialize (IH H' Hy Gy Fy). destruct (f a) eqn:Fa; [rewrite (H a (or_introl eq_refl) Fa); cbn; lia|].
    destruct (g a); cbn; lia.
Qed.

(** ** BW04–BW06 for a boolean preorder on a finite list *)

Section Order.
Variable A : Type.
Variable le : A -> A -> bool.

Definition blt (a b : A) : bool := le a b && negb (le b a).

Definition minimals (l : list A) : list A := filter (fun a => forallb (fun b => negb (blt b a)) l) l.

Definition allrel (l : list A) : bool := forallb (fun a => forallb (fun b => le a b) l) l.

Definition Leastb (l : list A) (m : A) : Prop := In m l /\ forall a, In a l -> le m a = true.

Lemma blt_iff a b : blt a b = true <-> le a b = true /\ le b a = false.
Proof. unfold blt. rewrite andb_true_iff, negb_true_iff. reflexivity. Qed.

Lemma minimals_spec l a : In a (minimals l) <-> In a l /\ forall b, In b l -> le b a = true -> le a b = true.
Proof.
  unfold minimals. rewrite filter_In, forallb_forall. split.
  - intros [H F]. split; [exact H|]. intros b Hb L. specialize (F b Hb). unfold blt in F. rewrite L in F.
    destruct (le a b); cbn in F; [reflexivity|discriminate].
  - intros [H F]. split; [exact H|]. intros b Hb. unfold blt. destruct (le b a) eqn:L; [|reflexivity].
    rewrite (F b Hb L). reflexivity.
Qed.

Lemma allrel_spec l : allrel l = true <-> forall a b, In a l -> In b l -> le a b = true.
Proof.
  unfold allrel. rewrite forallb_forall. split.
  - intros H a b Ha Hb. specialize (H a Ha). rewrite forallb_forall in H. exact (H b Hb).
  - intros H a Ha. apply forallb_forall. intros b Hb. exact (H a b Ha Hb).
Qed.

Section OnList.
Variable l : list A.
Hypothesis refl : forall a, In a l -> le a a = true.
Hypothesis trans : forall a b c, In a l -> In b l -> In c l -> le a b = true -> le b c = true -> le a c = true.

Theorem minimals_cover : forall a, In a l -> exists m, In m (minimals l) /\ le m a = true.
Proof.
  intros a. remember (length (filter (fun b => blt b a) l)) as n eqn:En. revert a En.
  induction n as [n IH] using lt_wf_ind. intros a En Ha.
  destruct (forallb (fun b => negb (blt b a)) l) eqn:Fa.
  - exists a. split; [unfold minimals; apply filter_In; split; assumption|apply refl; exact Ha].
  - destruct (forallb_ex _ _ Fa) as (b & Hb & Nb). apply negb_false_iff, blt_iff in Nb as [Lba Nab].
    assert (Lt : length (filter (fun c => blt c b) l) < n).
    { subst n. apply (filter_len_lt _ _ l b); [|exact Hb| |].
      - intros c Hc Cb. apply blt_iff in Cb as [Lcb Nbc]. apply blt_iff. split; [exact (trans c b a Hc Hb Ha Lcb Lba)|].
        destruct (le a c) eqn:Lac; [|reflexivity]. rewrite (trans b a c Hb Ha Hc Lba Lac) in Nbc. discriminate.
      - apply blt_iff. split; assumption.
      - unfold blt. rewrite (refl b Hb). reflexivity. }
    destruct (IH _ Lt b eq_refl Hb) as (m & Hm & Lmb). exists m. split; [exact Hm|].
    apply minimals_spec in Hm as [Hm _]. exact (trans m b a Hm Hb Ha Lmb Lba).
Qed.

Lemma minimals_nil : minimals l = [] -> l = [].
Proof.
  intros E. case_eq l; [reflexivity|]. intros a l' El. exfalso.
  assert (Ha : In a l) by (rewrite El; left; reflexivity).
  destruct (minimals_cover a Ha) as (m & Hm & _). rewrite E in Hm. destruct Hm.
Qed.

Theorem least_iff : (exists m, Leastb l m) <-> minimals l <> [] /\ allrel (minimals l) = true.
Proof.
  split.
  - intros (m & Hm & B).
    assert (Mm : In m (minimals l)) by (apply minimals_spec; split; [exact Hm|intros b Hb _; exact (B b Hb)]).
    split; [intros E; rewrite E in Mm; destruct Mm|]. apply allrel_spec. intros a b Ha Hb.
    apply minimals_spec in Ha as [Ha Fa]. apply minimals_spec in Hb as [Hb _].
    exact (trans a m b Ha Hm Hb (Fa m Hm (B a Ha)) (B b Hb)).
  - intros [Ne Al]. destruct (minimals l) as [|m ms] eqn:E; [contradiction|]. exists m.
    assert (Hm : In m (minimals l)) by (rewrite E; left; reflexivity).
    apply minimals_spec in Hm as [Hm _]. split; [exact Hm|]. intros a Ha.
    destruct (minimals_cover a Ha) as (m' & Hm' & L). rewrite allrel_spec in Al.
    assert (Lm : le m m' = true) by (apply Al; [left; reflexivity|rewrite <- E; exact Hm']).
    apply minimals_spec in Hm' as [Hm' _]. exact (trans m m' a Hm Hm' Ha Lm L).
Qed.

End OnList.
End Order.

Arguments minimals {A} le l.
Arguments allrel {A} le l.
Arguments blt {A} le a b.

(** ** BW03–BW06: a finite class of structured references *)

Section Select.
Variable A : Type.
Variable g : A -> parser.
Variable Hs : list A.
Variable I : parser.

Definition HCls (M : parser) : Prop := exists a, In a Hs /\ M = g a.

Variable dI : A -> bool.
Variable d : A -> A -> bool.

Definition cands : list A := filter dI Hs.
Definition front : list A := minimals d cands.

Hypothesis DI : forall a, In a Hs -> (dI a = true <-> SLe I (g a)).
Hypothesis D : forall a b, In a cands -> In b cands -> (d a b = true <-> SLe (g a) (g b)).

Lemma in_cands a : In a cands <-> In a Hs /\ SLe I (g a).
Proof.
  unfold cands. rewrite filter_In. split; intros [H X]; split; try exact H; apply (DI a H); exact X.
Qed.

Lemma d_refl a : In a cands -> d a a = true.
Proof. intros H. apply (D a a H H). apply sle_refl. Qed.

Lemma d_trans a b c : In a cands -> In b cands -> In c cands -> d a b = true -> d b c = true -> d a c = true.
Proof.
  intros Ha Hb Hc L1 L2. apply (D a c Ha Hc). exact (sle_trans _ _ _ (proj1 (D a b Ha Hb) L1) (proj1 (D b c Hb Hc) L2)).
Qed.

Lemma front_cands a : In a front -> In a cands.
Proof. intros H. apply minimals_spec in H. exact (proj1 H). Qed.

(** ∀M ∈ C(I), ∃M' ∈ F(I), M' ⪯ M. *)
Theorem fin_cover : forall M, HCls M -> SLe I M -> exists a, In a front /\ SLe (g a) M.
Proof.
  intros M (a0 & H0 & ->) L. assert (C0 : In a0 cands) by (apply in_cands; split; assumption).
  destruct (minimals_cover _ d cands d_refl d_trans a0 C0) as (m & Hm & Lm). exists m. split; [exact Hm|].
  exact (proj1 (D m a0 (front_cands m Hm) C0) Lm).
Qed.

Theorem fin_minimal_iff : forall M, SMinimal HCls I M <-> exists a, In a front /\ M = g a.
Proof.
  intros M. split.
  - intros ((a & Ha & ->) & L & B). exists a. split; [|reflexivity].
    assert (Ca : In a cands) by (apply in_cands; split; assumption).
    apply minimals_spec. split; [exact Ca|]. intros b Cb Lba.
    pose proof Cb as Cb'. apply in_cands in Cb' as [Hb Lb].
    apply (D a b Ca Cb). apply B; [exists b; split; [exact Hb|reflexivity]|exact Lb|exact (proj1 (D b a Cb Ca) Lba)].
  - intros (a & Fa & ->). pose proof (front_cands a Fa) as Ca. apply minimals_spec in Fa as [_ Fa].
    pose proof Ca as Ca'. apply in_cands in Ca' as [Ha La].
    split; [exists a; split; [exact Ha|reflexivity]|split; [exact La|]].
    intros M' (b & Hb & ->) Lb Lba. assert (Cb : In b cands) by (apply in_cands; split; assumption).
    apply (D a b Ca Cb). apply (Fa b Cb). exact (proj2 (D b a Cb Ca) Lba).
Qed.

Lemma least_sle_iff : (exists m, Leastb A d cands m) <->
  front <> [] /\ forall a b, In a front -> In b front -> SEq (g a) (g b).
Proof.
  rewrite (least_iff A d cands d_refl d_trans). fold front. rewrite allrel_spec.
  split; intros [Ne H]; split; try exact Ne.
  - intros a b Ha Hb. pose proof (front_cands a Ha) as Ca. pose proof (front_cands b Hb) as Cb.
    split; [apply (D a b Ca Cb)|apply (D b a Cb Ca)]; apply H; assumption.
  - intros a b Ha Hb. apply (D a b (front_cands a Ha) (front_cands b Hb)). exact (proj1 (H a b Ha Hb)).
Qed.

(** ∃M*, SLeast ⟺ the front is one non-empty [SEq] class. *)
Theorem fin_least_iff : (exists M, SLeast HCls I M) <->
  front <> [] /\ forall a b, In a front -> In b front -> SEq (g a) (g b).
Proof.
  rewrite <- least_sle_iff. split.
  - intros (M & (m & Hm & ->) & L & B). exists m. assert (Cm : In m cands) by (apply in_cands; split; assumption).
    split; [exact Cm|]. intros c Cc. pose proof Cc as Cc'. apply in_cands in Cc' as [Hc Lc].
    apply (D m c Cm Cc). apply B; [exists c; split; [exact Hc|reflexivity]|exact Lc].
  - intros (m & Cm & B). pose proof Cm as Cm'. apply in_cands in Cm' as [Hm Lm]. exists (g m).
    split; [exists m; split; [exact Hm|reflexivity]|split; [exact Lm|]].
    intros M' (c & Hc & ->) Lc. assert (Cc : In c cands) by (apply in_cands; split; assumption).
    exact (proj1 (D m c Cm Cc) (B c Cc)).
Qed.

Theorem fin_none : cands = [] <-> forall M, HCls M -> ~ SLe I M.
Proof.
  split.
  - intros E M (a & Ha & ->) L. assert (Ca : In a cands) by (apply in_cands; split; assumption).
    rewrite E in Ca. destruct Ca.
  - intros N. destruct cands as [|a l] eqn:E; [reflexivity|]. exfalso.
    assert (Ca : In a cands) by (rewrite E; left; reflexivity). apply in_cands in Ca as [Ha La].
    exact (N (g a) (ex_intro _ a (conj Ha eq_refl)) La).
Qed.

Lemma front_nil : front = [] -> cands = [].
Proof. exact (minimals_nil A d cands d_refl d_trans). Qed.

End Select.

Arguments HCls {A} g Hs M.
Arguments cands {A} Hs dI.
Arguments front {A} Hs dI d.

(** ** BW08: selection from certificates *)

Definition otrue (o : option bool) : bool := match o with Some true => true | _ => false end.
Definition osome (o : option bool) : bool := match o with Some _ => true | None => false end.

Inductive Verdict (A : Type) : Type :=
| VNone
| VUnique (a : A)
| VMany (l : list A)
| VUnknown.
Arguments VNone {A}.
Arguments VUnique {A} a.
Arguments VMany {A} l.
Arguments VUnknown {A}.

Section Cert.
Variable A : Type.
Variable g : A -> parser.
Variable Hs : list A.
Variable I : parser.
Variable ci : A -> option bool.
Variable cc : A -> A -> option bool.

Definition cdI (a : A) : bool := otrue (ci a).
Definition cd (a b : A) : bool := otrue (cc a b).

Definition complete : bool :=
  forallb (fun a => osome (ci a)) Hs &&
  forallb (fun a => forallb (fun b => osome (cc a b)) (cands Hs cdI)) (cands Hs cdI).

Definition verdict : Verdict A :=
  if complete then
    match front Hs cdI cd with
    | [] => VNone
    | m :: ms => if allrel cd (m :: ms) then VUnique m else VMany (m :: ms)
    end
  else VUnknown.

(** A certificate, when present, is correct. *)
Definition CertOK : Prop :=
  (forall a b, In a Hs -> ci a = Some b -> (b = true <-> SLe I (g a))) /\
  (forall a a' b, In a Hs -> In a' Hs -> cc a a' = Some b -> (b = true <-> SLe (g a) (g a'))).

Theorem verdict_unknown_iff : verdict = VUnknown <-> complete = false.
Proof.
  unfold verdict. destruct complete; [|split; reflexivity]. split; [|discriminate].
  destruct (front Hs cdI cd) as [|m ms]; [discriminate|]. destruct (allrel cd (m :: ms)); discriminate.
Qed.

Hypothesis OK : CertOK.

Section Complete.
Hypothesis Cp : complete = true.

Lemma cert_DI : forall a, In a Hs -> (cdI a = true <-> SLe I (g a)).
Proof.
  intros a Ha. unfold complete in Cp. apply andb_true_iff in Cp as [C1 _]. rewrite forallb_forall in C1.
  specialize (C1 a Ha). unfold cdI. destruct (ci a) as [b|] eqn:E; [|discriminate].
  rewrite <- ((proj1 OK) a b Ha E). destruct b; reflexivity.
Qed.

Lemma cert_D : forall a b, In a (cands Hs cdI) -> In b (cands Hs cdI) -> (cd a b = true <-> SLe (g a) (g b)).
Proof.
  intros a b Ca Cb. unfold complete in Cp. apply andb_true_iff in Cp as [_ C2]. rewrite forallb_forall in C2.
  specialize (C2 a Ca). rewrite forallb_forall in C2. specialize (C2 b Cb).
  unfold cd. destruct (cc a b) as [v|] eqn:E; [|discriminate].
  pose proof (proj1 (proj1 (filter_In _ _ _) Ca)) as Ha. pose proof (proj1 (proj1 (filter_In _ _ _) Cb)) as Hb.
  rewrite <- ((proj2 OK) a b v Ha Hb E). destruct v; reflexivity.
Qed.

End Complete.

Theorem verdict_none : verdict = VNone -> forall M, HCls g Hs M -> ~ SLe I M.
Proof.
  unfold verdict. destruct complete eqn:Cp; [|discriminate].
  destruct (front Hs cdI cd) as [|m ms] eqn:F; [|destruct (allrel cd (m :: ms)); discriminate]. intros _.
  apply (fin_none A g Hs I cdI cd (cert_DI Cp) (cert_D Cp)). exact (front_nil A g Hs cdI cd (cert_D Cp) F).
Qed.

Theorem verdict_unique m : verdict = VUnique m -> SLeast (HCls g Hs) I (g m) /\
  forall M, SMinimal (HCls g Hs) I M -> SEq M (g m).
Proof.
  unfold verdict. destruct complete eqn:Cp; [|discriminate].
  destruct (front Hs cdI cd) as [|m0 ms] eqn:F; [discriminate|]. destruct (allrel cd (m0 :: ms)) eqn:Al; [|discriminate].
  intros E. injection E as <-.
  pose proof (cert_DI Cp) as DI. pose proof (cert_D Cp) as D.
  assert (Fm : In m0 (front Hs cdI cd)) by (rewrite F; left; reflexivity).
  assert (Eq : forall a b, In a (front Hs cdI cd) -> In b (front Hs cdI cd) -> SEq (g a) (g b)).
  { intros a b Ha Hb. rewrite allrel_spec in Al. rewrite F in Ha, Hb.
    pose proof (front_cands A Hs cdI cd a ltac:(rewrite F; exact Ha)) as Ca.
    pose proof (front_cands A Hs cdI cd b ltac:(rewrite F; exact Hb)) as Cb.
    split; [apply (D a b Ca Cb)|apply (D b a Cb Ca)]; apply Al; assumption. }
  pose proof (front_cands A Hs cdI cd m0 Fm) as Cm. apply (in_cands A g Hs I cdI DI) in Cm as [Hm Lm].
  split.
  - split; [exists m0; split; [exact Hm|reflexivity]|split; [exact Lm|]]. intros M' HM' L'.
    destruct (fin_cover A g Hs I cdI cd DI D M' HM' L') as (a & Fa & La).
    exact (sle_trans _ _ _ (proj1 (Eq m0 a Fm Fa)) La).
  - intros M Mi. apply (fin_minimal_iff A g Hs I cdI cd DI D) in Mi as (a & Fa & ->). exact (Eq a m0 Fa Fm).
Qed.

Theorem verdict_many F : verdict = VMany F ->
  (forall M, SMinimal (HCls g Hs) I M <-> exists a, In a F /\ M = g a) /\
  (forall M, HCls g Hs M -> SLe I M -> exists a, In a F /\ SLe (g a) M) /\
  (exists a b, In a F /\ In b F /\ ~ SLe (g a) (g b)) /\
  ~ exists M, SLeast (HCls g Hs) I M.
Proof.
  unfold verdict. destruct complete eqn:Cp; [|discriminate].
  destruct (front Hs cdI cd) as [|m0 ms] eqn:Fr; [discriminate|]. destruct (allrel cd (m0 :: ms)) eqn:Al; [discriminate|].
  intros E. injection E as <-. rewrite <- Fr.
  pose proof (cert_DI Cp) as DI. pose proof (cert_D Cp) as D.
  assert (Inc : exists a b, In a (front Hs cdI cd) /\ In b (front Hs cdI cd) /\ ~ SLe (g a) (g b)).
  { rewrite <- Fr in Al. unfold allrel in Al. destruct (forallb_ex _ _ Al) as (a & Ha & Na).
    destruct (forallb_ex _ _ Na) as (b & Hb & Nb). exists a, b. split; [exact Ha|split; [exact Hb|]].
    intros L. rewrite (proj2 (D a b (front_cands A Hs cdI cd a Ha) (front_cands A Hs cdI cd b Hb)) L) in Nb.
    discriminate. }
  split; [exact (fin_minimal_iff A g Hs I cdI cd DI D)|].
  split; [exact (fin_cover A g Hs I cdI cd DI D)|]. split; [exact Inc|].
  intros Ex. apply (fin_least_iff A g Hs I cdI cd DI D) in Ex as [_ Eq].
  destruct Inc as (a & b & Ha & Hb & N). exact (N (proj1 (Eq a b Ha Hb))).
Qed.

End Cert.

Arguments verdict {A} Hs ci cc.
Arguments complete {A} Hs ci cc.
Arguments CertOK {A} g Hs I ci cc.

(** ** BW07: meets of structured relations *)

(** The plain intersection is a lower bound ([rinter_lower]) but not the
    greatest one: two well-formed parsers that differ only in the close
    decision have the closing one below both, and an empty intersection. *)
Theorem rinter_not_glb :
  RLe (rel_of (take_one req_a true)) (rel_of (take_one req_a false)) /\
  RLe (rel_of (take_one req_a true)) (rel_of (take_one req_a true)) /\
  ~ RLe (rel_of (take_one req_a true)) (rinter (rel_of (take_one req_a false)) (rel_of (take_one req_a true))).
Proof.
  split; [|split; [apply rle_self|]].
  - intros [|b x] r rest c E; [discriminate|]. injection E as <- <- <-. exists req_a, false.
    split; [reflexivity|split; [apply req_sim_refl|discriminate]].
  - intros L. destruct (L [x41] req_a [] true eq_refl) as (r' & c' & [E1 E2] & _).
    unfold rel_of in E1, E2. cbn in E1, E2. injection E1 as _ <-. injection E2 as _ E2. discriminate.
Qed.

Definition rmeet (R1 R2 : SRel) : SRel := fun x r rest c =>
  exists r1 c1 r2 c2, R1 x r1 rest c1 /\ R2 x r2 rest c2 /\ req_sim r r1 /\ req_sim r r2 /\ c = c1 || c2.

Theorem rmeet_lower R1 R2 : RLe (rmeet R1 R2) R1 /\ RLe (rmeet R1 R2) R2.
Proof.
  split; intros x r rest c (r1 & c1 & r2 & c2 & H1 & H2 & S1 & S2 & ->).
  - exists r1, c1. split; [exact H1|split; [exact S1|intros ->; reflexivity]].
  - exists r2, c2. split; [exact H2|split; [exact S2|intros ->; apply orb_true_r]].
Qed.

Theorem rmeet_greatest R R1 R2 : RLe R R1 -> RLe R R2 -> RLe R (rmeet R1 R2).
Proof.
  intros L1 L2 x r rest c H. destruct (L1 _ _ _ _ H) as (r1 & c1 & H1 & S1 & C1).
  destruct (L2 _ _ _ _ H) as (r2 & c2 & H2 & S2 & C2). exists r, (c1 || c2).
  split; [exists r1, c1, r2, c2; split; [exact H1|split; [exact H2|split; [exact S1|split; [exact S2|reflexivity]]]]|split; [apply req_sim_refl|]].
  intros E. apply orb_true_iff in E as [E|E]; auto.
Qed.

(** On the counterexample the meet is not empty: it is the closing parser. *)
Theorem rmeet_close :
  forall x r rest c, rmeet (rel_of (take_one req_a false)) (rel_of (take_one req_a true)) x r rest c <->
    (exists r', rel_of (take_one req_a true) x r' rest c /\ req_sim r r').
Proof.
  intros x r rest c. split.
  - intros (r1 & c1 & r2 & c2 & H1 & H2 & S1 & S2 & ->). destruct x as [|b x]; [discriminate|].
    unfold rel_of in H1, H2. cbn in H1, H2. injection H1 as <- -> <-. injection H2 as <- <-.
    exists req_a. split; [reflexivity|exact S1].
  - intros (r' & H & S). destruct x as [|b x]; [discriminate|]. unfold rel_of in H. cbn in H.
    injection H as <- -> <-. exists req_a, false, req_a, true. unfold rel_of. cbn.
    split; [reflexivity|split; [reflexivity|split; [exact S|split; [exact S|reflexivity]]]].
Qed.

(** ** BW01: a finite class of extended references *)

Definition FinExt (b : Profile) (D : RDom) (ps : list ((nat -> bool) * parser)) (M : parser) : Prop :=
  exists p, In p ps /\ ResLegal (gamma D (fst p)) (snd p) /\ Compatible (gamma D (fst p)) (spec b) (snd p) /\
    forall x, M x = ext_model b (gamma D (fst p)) (snd p) x.

Theorem finext_extclass b D ps M : FinExt b D ps M -> ExtClass D (fun Mr => exists S, In (S, Mr) ps) M.
Proof.
  intros ((S & Mr) & Hp & [W _] & C & E). exists b, S, Mr. cbn in *.
  split; [exists S; exact Hp|split; [exact W|split; [exact C|exact E]]].
Qed.

Theorem finext_wfp b D ps M : FinExt b D ps M -> WellFormedPlus M.
Proof. intros H. exact (extclass_wfp _ _ _ (finext_extclass b D ps M H)). Qed.

(** ** BW10: parsers for the instances *)

Definition getp (Ps : list parser) (i : nat) : parser := nth i Ps wait_all.

(** Read one byte from the set [bs]; refuse any other first byte. *)
Definition heads (bs : list byte) (r0 : request) : parser := fun x =>
  match x with b :: rest => if existsb (byte_eqb b) bs then OAccept r0 rest false else OReject 400 | [] => ONeedMore end.

Lemma heads_wfp bs r0 : WellFormedPlus (heads bs r0).
Proof.
  unfold heads. split; [split; [|split; [|split]]|].
  - intros [|b x] r rest c E; [discriminate|]. destruct (existsb (byte_eqb b) bs); [|discriminate].
    injection E as _ <- _. exists [b]. reflexivity.
  - intros [|b x] r rest c E; [discriminate|]. destruct (existsb (byte_eqb b) bs); [|discriminate].
    injection E as _ <- _. cbn. lia.
  - intros [|b x] y r rest c E; [discriminate|]. cbn. destruct (existsb (byte_eqb b) bs); [|discriminate].
    injection E as <- <- <-. reflexivity.
  - intros [|b x] y s E; [discriminate|]. cbn. destruct (existsb (byte_eqb b) bs); [discriminate|exact E].
  - intros [|b x] r rest c u E Hx; [discriminate|]. destruct (existsb (byte_eqb b) bs) eqn:B; [|discriminate].
    injection E as <- <- <-. destruct u as [|d u]; [cbn in Hx; apply (f_equal (@length byte)) in Hx; cbn in Hx; lia|].
    injection Hx as <- Hx. destruct u; [|apply (f_equal (@length byte)) in Hx; cbn in Hx; rewrite length_app in Hx; lia].
    rewrite B. reflexivity.
Qed.

Lemma heads_in b bs : In b bs -> existsb (byte_eqb b) bs = true.
Proof. intros H. apply existsb_exists. exists b. split; [exact H|apply byte_eqb_eq; reflexivity]. Qed.

Lemma heads_out b bs : ~ In b bs -> existsb (byte_eqb b) bs = false.
Proof.
  intros N. destruct (existsb (byte_eqb b) bs) eqn:E; [|reflexivity]. exfalso.
  apply existsb_exists in E as (y & Hy & Ey). apply byte_eqb_eq in Ey. subst y. exact (N Hy).
Qed.

Lemma sle_heads bs bs' r : incl bs bs' -> SLe (heads bs r) (heads bs' r).
Proof.
  intros Inc [|b x] r0 rest c E; [discriminate|]. cbn in E. destruct (existsb (byte_eqb b) bs) eqn:B; [|discriminate].
  injection E as <- <- <-. exists r, false. split; [|split; [apply req_sim_refl|auto]].
  unfold rel_of. cbn. apply existsb_exists in B as (y & Hy & Ey). apply byte_eqb_eq in Ey. subst y.
  rewrite (heads_in b bs' (Inc b Hy)). reflexivity.
Qed.

Lemma sle_heads_take bs r : SLe (heads bs r) (take_one r false).
Proof.
  intros [|b x] r0 rest c E; [discriminate|]. cbn in E. destruct (existsb (byte_eqb b) bs); [|discriminate].
  injection E as <- <- <-. exists r, false. split; [reflexivity|split; [apply req_sim_refl|auto]].
Qed.

Lemma sle_refute P Q x r rest c : P x = OAccept r rest c ->
  (forall r' c', Q x = OAccept r' rest c' -> ~ req_sim r r') -> ~ SLe P Q.
Proof. intros E N L. destruct (L _ _ _ _ E) as (r' & c' & E' & S & _). exact (N _ _ E' S). Qed.

Lemma req_b_a : ~ req_sim req_b req_a.
Proof. intros S. exact (req_a_b (req_sim_sym _ _ S)). Qed.

(** ** BW10 (a): a unique optimum above a non-minimal candidate *)

Definition ia : parser := heads [x41] req_a.
Definition psa : list parser := [take_one req_a false; heads [x41; x42] req_a; take_one req_b false].

Definition cia (i : nat) : option bool :=
  match i with 0 => Some true | 1 => Some true | 2 => Some false | _ => None end.
Definition cca (i j : nat) : option bool :=
  match i, j with 0, 0 => Some true | 0, 1 => Some false | 1, 0 => Some true | 1, 1 => Some true | _, _ => None end.

Lemma not_take_heads2 : ~ SLe (take_one req_a false) (heads [x41; x42] req_a).
Proof. apply (sle_refute _ _ [x43] req_a [] false eq_refl). intros r' c' E. discriminate. Qed.

Lemma not_ia_b : ~ SLe ia (take_one req_b false).
Proof. apply (sle_refute _ _ [x41] req_a [] false eq_refl). intros r' c' E. injection E as <- _. exact req_a_b. Qed.

Lemma cert_a : CertOK (getp psa) [0; 1; 2] ia cia cca.
Proof.
  split.
  - intros a b Ha E. destruct Ha as [<-|[<-|[<-|[]]]]; injection E as <-; cbn.
    + split; [intros _; apply sle_heads_take|reflexivity].
    + split; [intros _; apply sle_heads; intros y [<-|[]]; left; reflexivity|reflexivity].
    + split; [discriminate|intros L; exfalso; exact (not_ia_b L)].
  - intros a a' b Ha Ha' E. destruct Ha as [<-|[<-|[<-|[]]]]; destruct Ha' as [<-|[<-|[<-|[]]]];
      try discriminate; injection E as <-; cbn.
    + split; [intros _; apply sle_refl|reflexivity].
    + split; [discriminate|intros L; exfalso; exact (not_take_heads2 L)].
    + split; [intros _; apply sle_heads_take|reflexivity].
    + split; [intros _; apply sle_refl|reflexivity].
Qed.

Theorem inst_a_unique : verdict [0; 1; 2] cia cca = VUnique 1 /\
  SLeast (HCls (getp psa) [0; 1; 2]) ia (heads [x41; x42] req_a) /\
  SLe ia (take_one req_a false) /\ ~ SMinimal (HCls (getp psa) [0; 1; 2]) ia (take_one req_a false).
Proof.
  assert (V : verdict [0; 1; 2] cia cca = VUnique 1) by reflexivity.
  destruct (verdict_unique nat (getp psa) [0; 1; 2] ia cia cca cert_a 1 V) as [L _].
  split; [exact V|split; [exact L|split; [apply sle_heads_take|]]].
  intros (_ & _ & B). apply not_take_heads2. apply B; [exists 1; split; [right; left; reflexivity|reflexivity]|
    apply sle_heads; intros y [<-|[]]; left; reflexivity|apply sle_heads_take].
Qed.

Theorem inst_a_nondegenerate :
  WellFormedPlus ia /\ acc (ia [x41]) = true /\
  forall M, HCls (getp psa) [0; 1; 2] M -> ~ SLe M ia.
Proof.
  split; [apply heads_wfp|split; [reflexivity|]]. intros M (i & Hi & ->). destruct Hi as [<-|[<-|[<-|[]]]]; cbn.
  - apply (sle_refute _ _ [x42] req_a [] false eq_refl). intros r' c' E. discriminate.
  - apply (sle_refute _ _ [x42] req_a [] false eq_refl). intros r' c' E. discriminate.
  - apply (sle_refute _ _ [x41] req_b [] false eq_refl). intros r' c' E. injection E as <- _. exact req_b_a.
Qed.

(** ** BW10 (b): two incomparable minimal references in [ExtClass] *)

(** A residual reader over the NUL class: it reads two bytes [x00 c]
    and closes, with the request [f c], or refuses when [f c] is [None]. *)
Definition rd2 (f : byte -> option request) : parser := fun x =>
  match x with
  | b :: c :: rest => if byte_eqb b x00 then match f c with Some r => OAccept r rest true | None => OReject 400 end
                      else ONeedMore
  | _ => ONeedMore
  end.

Lemma len_two (b c : byte) rest u : b :: c :: rest = u ++ rest -> u = [b; c].
Proof.
  intros Hx. destruct u as [|d u]; [cbn in Hx; apply (f_equal (@length byte)) in Hx; cbn in Hx; lia|].
  injection Hx as <- Hx. destruct u as [|e u]; [cbn in Hx; apply (f_equal (@length byte)) in Hx; cbn in Hx; lia|].
  injection Hx as <- Hx. destruct u; [reflexivity|]. apply (f_equal (@length byte)) in Hx. cbn in Hx.
  rewrite length_app in Hx. lia.
Qed.

Lemma rd2_wfp f : WellFormedPlus (rd2 f).
Proof.
  unfold rd2. split; [split; [|split; [|split]]|].
  - intros [|b [|c x]] r rest k E; try discriminate. destruct (byte_eqb b x00); [|discriminate].
    destruct (f c); [|discriminate]. injection E as _ <- _. exists [b; c]. reflexivity.
  - intros [|b [|c x]] r rest k E; try discriminate. destruct (byte_eqb b x00); [|discriminate].
    destruct (f c); [|discriminate]. injection E as _ <- _. cbn. lia.
  - intros [|b [|c x]] y r rest k E; try discriminate. cbn. destruct (byte_eqb b x00); [|discriminate].
    destruct (f c); [|discriminate]. injection E as <- <- <-. reflexivity.
  - intros [|b [|c x]] y s E; try discriminate. cbn. destruct (byte_eqb b x00); [|discriminate].
    destruct (f c); [discriminate|exact E].
  - intros [|b [|c x]] r rest k u E Hx; try discriminate. destruct (byte_eqb b x00) eqn:B; [|discriminate].
    destruct (f c) eqn:F; [|discriminate]. injection E as <- <- <-. rewrite (len_two _ _ _ _ Hx). cbn.
    rewrite B, F. reflexivity.
Qed.

Lemma rd2_reslegal f : ResLegal (gamma rd_nul s0) (rd2 f).
Proof.
  split; [apply rd2_wfp|]. intros [|b [|c x]] A; try discriminate. rewrite gamma_nul_cons.
  cbn in A. destruct (byte_eqb b x00); [reflexivity|discriminate].
Qed.

Lemma rd2_compatible f : Compatible (gamma rd_nul s0) (spec lenient) (rd2 f).
Proof.
  destruct nul_compatible as (_ & C2 & _ & C4). split; [|split; [exact C2|split; [|exact C4]]].
  - intros [|b x] y G _; [rewrite gamma_nul_nil in G; discriminate|]. cbn. rewrite gamma_nul_cons in *. exact G.
  - intros [|b [|c x]] r rest k u G E Hx; try discriminate. cbn in E. destruct (byte_eqb b x00); [|discriminate].
    destruct (f c); [|discriminate]. injection E as _ <- _. rewrite (len_two _ _ _ _ Hx).
    rewrite gamma_nul_cons in *. exact G.
Qed.

Definition en (f : byte -> option request) : parser := ext_model lenient (gamma rd_nul s0) (rd2 f).

Lemma en_wfp f : WellFormedPlus (en f).
Proof. exact (ext_model_wfp _ _ _ (rd2_wfp f) (rd2_compatible f)). Qed.

Lemma en_nul f c x : en f (x00 :: c :: x) = match f c with Some r => OAccept r x true | None => OReject 400 end.
Proof. unfold en, ext_model, compose. rewrite gamma_nul_cons. reflexivity. Qed.

Lemma sle_en f f' : (forall c r, f c = Some r -> exists r', f' c = Some r' /\ req_sim r r') -> SLe (en f) (en f').
Proof.
  intros H x r rest k E. unfold en, ext_model, compose in E. unfold rel_of, en, ext_model, compose.
  destruct (gamma rd_nul s0 x) eqn:G; [|exists r, k; split; [exact E|split; [apply req_sim_refl|auto]]].
  destruct x as [|b [|c x]]; try discriminate. cbn in E |- *. destruct (byte_eqb b x00); [|discriminate].
  destruct (f c) as [r1|] eqn:F; [|discriminate]. injection E as <- <- <-. destruct (H c r1 F) as (r' & F' & S).
  exists r', true. rewrite F'. split; [reflexivity|split; [exact S|auto]].
Qed.

Definition fa (c : byte) : option request := Some (if byte_eqb c x41 then req_b else req_a).
Definition fb (c : byte) : option request := Some req_b.
Definition fi (c : byte) : option request := if byte_eqb c x41 then Some req_b else None.

Definition ib : parser := en fi.
Definition psb : list parser := [en fa; en fb].
Definition ps_ext : list ((nat -> bool) * parser) := [(s0, rd2 fa); (s0, rd2 fb)].

Lemma ib_fa : SLe ib (en fa).
Proof.
  apply sle_en. intros c r F. unfold fi in F. unfold fa. destruct (byte_eqb c x41); [|discriminate].
  injection F as <-. exists req_b. split; [reflexivity|apply req_sim_refl].
Qed.

Lemma ib_fb : SLe ib (en fb).
Proof.
  apply sle_en. intros c r F. unfold fi in F. destruct (byte_eqb c x41); [|discriminate].
  injection F as <-. exists req_b. split; [reflexivity|apply req_sim_refl].
Qed.

Lemma not_fa_fb : ~ SLe (en fa) (en fb).
Proof.
  apply (sle_refute _ _ [x00; x42] req_a [] true); [rewrite en_nul; reflexivity|].
  intros r' c' E. rewrite en_nul in E. injection E as <- _. exact req_a_b.
Qed.

Lemma not_fb_fa : ~ SLe (en fb) (en fa).
Proof.
  apply (sle_refute _ _ [x00; x42] req_b [] true); [rewrite en_nul; reflexivity|].
  intros r' c' E. rewrite en_nul in E. injection E as <- _. exact req_b_a.
Qed.

Definition cib (i : nat) : option bool := match i with 0 => Some true | 1 => Some true | _ => None end.
Definition ccb (i j : nat) : option bool :=
  match i, j with 0, 0 => Some true | 0, 1 => Some false | 1, 0 => Some false | 1, 1 => Some true | _, _ => None end.

Lemma cert_b : CertOK (getp psb) [0; 1] ib cib ccb.
Proof.
  split.
  - intros a b Ha E. destruct Ha as [<-|[<-|[]]]; injection E as <-; cbn.
    + split; [intros _; exact ib_fa|reflexivity].
    + split; [intros _; exact ib_fb|reflexivity].
  - intros a a' b Ha Ha' E. destruct Ha as [<-|[<-|[]]]; destruct Ha' as [<-|[<-|[]]]; injection E as <-; cbn.
    + split; [intros _; apply sle_refl|reflexivity].
    + split; [discriminate|intros L; exfalso; exact (not_fa_fb L)].
    + split; [discriminate|intros L; exfalso; exact (not_fb_fa L)].
    + split; [intros _; apply sle_refl|reflexivity].
Qed.

Theorem inst_b_class : forall M, HCls (getp psb) [0; 1] M -> FinExt lenient rd_nul ps_ext M /\
  ExtClass rd_nul (fun Mr => exists S, In (S, Mr) ps_ext) M.
Proof.
  intros M (i & Hi & ->).
  assert (F : FinExt lenient rd_nul ps_ext (getp psb i)).
  { destruct Hi as [<-|[<-|[]]]; [exists (s0, rd2 fa)|exists (s0, rd2 fb)]; cbn;
      (split; [auto|split; [apply rd2_reslegal|split; [apply rd2_compatible|reflexivity]]]). }
  split; [exact F|exact (finext_extclass _ _ _ _ F)].
Qed.

Theorem inst_b_many : verdict [0; 1] cib ccb = VMany [0; 1] /\
  SMinimal (HCls (getp psb) [0; 1]) ib (en fa) /\ SMinimal (HCls (getp psb) [0; 1]) ib (en fb) /\
  ~ SLe (en fa) (en fb) /\ ~ SLe (en fb) (en fa) /\
  ~ exists M, SLeast (HCls (getp psb) [0; 1]) ib M.
Proof.
  assert (V : verdict [0; 1] cib ccb = VMany [0; 1]) by reflexivity.
  destruct (verdict_many nat (getp psb) [0; 1] ib cib ccb cert_b [0; 1] V) as (Mi & _ & _ & N).
  split; [exact V|split; [apply Mi; exists 0; split; [left|]; reflexivity|split; [apply Mi; exists 1; split; [right; left|]; reflexivity|]]].
  split; [exact not_fa_fb|split; [exact not_fb_fa|exact N]].
Qed.

Theorem inst_b_nondegenerate :
  WellFormedPlus ib /\ acc (ib [x00; x41]) = true /\ RFunctional (rel_of ib) /\
  (exists x, acc (ib x) = true /\ facc lenient x = true) /\
  forall M, HCls (getp psb) [0; 1] M -> ~ SLe M ib.
Proof.
  split; [apply en_wfp|split; [unfold ib; rewrite en_nul; reflexivity|split; [exact (proj1 (rel_of_properties _ (en_wfp fi)))|]]].
  split.
  - exists (probe_at 0). assert (F : facc lenient (probe_at 0) = true) by (vm_compute; reflexivity).
    split; [|exact F]. unfold ib, en, ext_model, compose, gamma. rewrite F. exact F.
  - intros M (i & Hi & ->). destruct Hi as [<-|[<-|[]]]; cbn.
    + apply (sle_refute _ _ [x00; x42] req_a [] true); [rewrite en_nul; reflexivity|].
      intros r' c' E. unfold ib in E. rewrite en_nul in E. discriminate.
    + apply (sle_refute _ _ [x00; x42] req_b [] true); [rewrite en_nul; reflexivity|].
      intros r' c' E. unfold ib in E. rewrite en_nul in E. discriminate.
Qed.

(** The whole [ExtClass] over [rd_nul] and the profile [lenient], with
    either reader and any residual set [S]: two candidates, no least. *)
Definition ExtAt (D : RDom) (b : Profile) (Rs : parser -> Prop) (M : parser) : Prop :=
  exists S Mr, Rs Mr /\ WellFormedPlus Mr /\ Compatible (gamma D S) (spec b) Mr /\
    forall x, M x = ext_model b (gamma D S) Mr x.

Definition rs_ab (Mr : parser) : Prop := Mr = rd2 fa \/ Mr = rd2 fb.

Lemma extat_extclass D b Rs M : ExtAt D b Rs M -> ExtClass D Rs M.
Proof. intros (S & Mr & R & W & C & E). exists b, S, Mr. auto. Qed.

Lemma gamma_nul_any S y : gamma rd_nul S (x00 :: y) = S 0.
Proof.
  unfold gamma. rewrite facc_nul. change (rc rd_nul (x00 :: y)) with (if byte_eqb x00 x00 then 0 else 1).
  reflexivity.
Qed.

Theorem extat_no_least :
  ExtAt rd_nul lenient rs_ab (en fa) /\ ExtAt rd_nul lenient rs_ab (en fb) /\
  SLe ib (en fa) /\ SLe ib (en fb) /\
  ~ exists M, SLeast (ExtAt rd_nul lenient rs_ab) ib M.
Proof.
  assert (Ia : ExtAt rd_nul lenient rs_ab (en fa))
    by (exists s0, (rd2 fa); split; [left; reflexivity|split; [apply rd2_wfp|split; [apply rd2_compatible|reflexivity]]]).
  assert (Ib : ExtAt rd_nul lenient rs_ab (en fb))
    by (exists s0, (rd2 fb); split; [right; reflexivity|split; [apply rd2_wfp|split; [apply rd2_compatible|reflexivity]]]).
  split; [exact Ia|split; [exact Ib|split; [exact ib_fa|split; [exact ib_fb|]]]].
  intros (M & (S & Mr & R & _ & _ & E) & L & B).
  (* [M] reads [x00 x41] like [ib]: so the NUL class is residual for [S]. *)
  assert (S0 : S 0 = true).
  { destruct (L [x00; x41] req_b [] true) as (r' & c' & E' & _).
    - unfold ib. rewrite en_nul. reflexivity.
    - unfold rel_of in E'. rewrite E in E'. unfold ext_model, compose in E'. rewrite gamma_nul_any in E'.
      destruct (S 0); [reflexivity|]. rewrite lenient_nul in E'. discriminate. }
  assert (Mx : exists r0, M [x00; x42] = OAccept r0 [] true).
  { rewrite E. unfold ext_model, compose. rewrite gamma_nul_any, S0.
    destruct R as [->| ->]; eexists; reflexivity. }
  destruct Mx as (r0 & Mx).
  destruct (B _ Ia ib_fa _ _ _ _ Mx) as (r1 & c1 & E1 & S1 & _).
  destruct (B _ Ib ib_fb _ _ _ _ Mx) as (r2 & c2 & E2 & S2 & _).
  unfold rel_of in E1, E2. rewrite en_nul in E1, E2. injection E1 as <- _. injection E2 as <- _.
  exact (req_a_b (req_sim_trans _ _ _ (req_sim_sym _ _ S1) S2)).
Qed.

(** ** BW10 (c): no candidate *)

Definition psc : list parser := [take_one req_b false; heads [x42] req_a].
Definition cic (i : nat) : option bool := match i with 0 => Some false | 1 => Some false | _ => None end.
Definition ccc (i j : nat) : option bool := None.

Lemma cert_c : CertOK (getp psc) [0; 1] ia cic ccc.
Proof.
  split; [|intros a a' b _ _ E; discriminate].
  intros a b Ha E. destruct Ha as [<-|[<-|[]]]; injection E as <-; cbn.
  - split; [discriminate|intros L; exfalso; exact (not_ia_b L)].
  - split; [discriminate|]. intros L. exfalso. revert L.
    apply (sle_refute _ _ [x41] req_a [] false eq_refl). intros r' c' E. discriminate.
Qed.

Theorem inst_c_none : verdict [0; 1] cic ccc = VNone /\ forall M, HCls (getp psc) [0; 1] M -> ~ SLe ia M.
Proof.
  assert (V : verdict [0; 1] cic ccc = VNone) by reflexivity.
  split; [exact V|exact (verdict_none nat (getp psc) [0; 1] ia cic ccc cert_c V)].
Qed.

(** ** BW10 (d): missing evidence is not absence *)

Definition cid (i : nat) : option bool := match i with 1 => Some true | 2 => Some false | _ => None end.

Theorem inst_d_unknown :
  CertOK (getp psa) [0; 1; 2] ia cid cca /\ verdict [0; 1; 2] cid cca = VUnknown /\
  exists M, HCls (getp psa) [0; 1; 2] M /\ SLe ia M.
Proof.
  split; [split; [|exact (proj2 cert_a)]|split; [reflexivity|]].
  - intros a b Ha E. apply (proj1 cert_a a b Ha). destruct Ha as [<-|[<-|[<-|[]]]]; [discriminate|exact E|exact E].
  - exists (take_one req_a false). split; [exists 0; split; [left|]; reflexivity|apply sle_heads_take].
Qed.

(** ** Summary *)

Theorem struct_select_matrix :
  verdict [0; 1; 2] cia cca = VUnique 1 /\ verdict [0; 1] cib ccb = VMany [0; 1] /\
  verdict [0; 1] cic ccc = VNone /\ verdict [0; 1; 2] cid cca = VUnknown.
Proof. repeat split; reflexivity. Qed.
