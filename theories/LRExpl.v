(** * LR-IV-A: abstractions that keep explanations

    An explanation of a case is an interpretation that its facts allow, with
    the verdict it gives; [MTJoint.Weak] and [MTJoint.Strong] are the two
    readings of JD.  No candidate is proposed, and nothing here says that an
    interpretation is what happened.

    - LR61, LR63.  [Some_], [Every_]: Weak and Strong without the recorded
      conclusion ([jd_weak], [jd_strong]).  [some_abduction],
      [every_abduction]: Weak is an explanation with some assumption, Strong
      one with none.
    - LR62.  [some_down], [some_up], [every_down], [every_up]: which half of
      "the explanations of the abstract theory are the images of those of
      the concrete one" each direction needs.  [same_explanations]: with both
      halves Weak and Strong agree.  [some_exact], [every_exact]: let the
      concrete verdict be the abstract one read back along [f]; then for all
      abstract verdicts at once both halves are also needed.
      [one_verdict_inexact]: for one given verdict they are not.
      [fake_strong], [lost_strong]: dropping explanations can make Strong
      true, adding them false.
    - LR62, Q3.  [levels_free]: verdict, mechanism and a third question about
      an explanation are lost and kept independently, unless one determines
      the other ([LRHet.keeps_trans]).
    - LR64, evidence provenance: which facts support a conclusion.  It
      belongs to a theory, not to one explanation, and nothing here relates
      it to the origin of a message (LR69).  [min_inside], [why_iff]: two theories have the same minimal sets
      of facts exactly when they agree on every set of facts;
      [verdict_not_why]: on the facts at hand is not enough.
      [why_not_how]: the same sets, another number of derivations.  They need
      verdicts that more facts do not undo: [weak_not_mono], [strong_not_mono],
      [strong_mono]: Weak is not so, Strong only while the facts are
      consistent.
    - LR66, LR67.  [forget_exact], [forget_unique]: dropping hidden vocabulary
      keeps exactly what is said without it.  [forget_fact], [forget_late]:
      facts in the vocabulary that is kept can still be added afterwards,
      others cannot.  [insep_iff]: two theories cannot be told apart by facts
      and questions of the kept vocabulary exactly when they forget to the
      same.
    - LR65, LR68.  [drop_iff]: a theory of a family can go exactly when each
      of its explanations has another with the same kind and no more
      assumptions.  [same_cases_more_assumed]: the same cases and verdicts are
      not enough.  [drop_iff] says nothing of verdicts: [drop_fake_strong]:
      such a theory can be the one rival, and Strong becomes true.
      [drop_safe], [drop_by_mech]: Weak and Strong stay when the other
      explanation has the same verdict, or when mechanism determines it.
      [no_rival]: Strong is an explanation without a rival.
    - LR66, Q5.  [compress]: the check for a common theory of a family.
      [core_with_local]: when a core with local parts answers a question.
    - LR69.  [http_joint_explains], [http_joint_source]: the joint observation
      keeps Weak and Strong for both targets under any facts, and not the
      message origin, the message whose bytes a read takes; [http_late_fact]: a fact about that cannot be used
      after it. *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import PSRealize JDDomain JDLift TDJoint TDBeta LRAbs LRHet LRComp.
From FvHttp Require MTJoint.
Import ListNotations.

(** ** LR61, LR63: explanations and verdicts *)
Section Readings.
  Context {A : Type}.
  Implicit Types (E V : A -> Prop).
  Definition Some_ E V : Prop := exists a, E a /\ V a.
  Definition Every_ E V : Prop := (exists a, E a) /\ forall a, E a -> V a.
  Theorem every_some E V : Every_ E V -> Some_ E V.
  Proof. intros ((a & e) & H). exists a. auto. Qed.
  (** A hypothesis explains: it is consistent with the facts, and with them
      gives the verdict. *)
  Definition Explains E V (H : A -> Prop) : Prop := (exists a, E a /\ H a) /\ forall a, E a -> H a -> V a.
  Theorem some_abduction E V : Some_ E V <-> exists H, Explains E V H.
  Proof.
    split; [intros (a & e & v); exists V; split; [eauto|auto]|]. intros (H & (a & e & h) & K). exists a. auto.
  Qed.
  Theorem every_abduction E V : Every_ E V <-> Explains E V (fun _ => True).
  Proof. split; intros ((a & e) & K); (split; [exists a; tauto|auto]). Qed.
  (** Two alternatives are in conflict when they give opposite verdicts. *)
  Theorem no_rival E V : (forall a, V a \/ ~ V a) -> (exists a, E a) -> (Every_ E V <-> ~ Some_ E (fun a => ~ V a)).
  Proof.
    intros D N. split; [intros (_ & H) (a & e & n); exact (n (H a e))|]. intros H. split; [exact N|]. intros a e.
    destruct (D a) as [v|n]; [exact v|]. destruct H. exists a. auto.
  Qed.
End Readings.
Theorem jd_weak X (c : MTJoint.Candidate X) h : MTJoint.Weak c h <->
  MTJoint.Known X h /\ Some_ (MTJoint.read c (MTJoint.facts X h)) (fun a => MTJoint.Verdict c a (MTJoint.answer X h)).
Proof. reflexivity. Qed.
Theorem jd_strong X (c : MTJoint.Candidate X) h : MTJoint.Strong c h <->
  MTJoint.Known X h /\ Every_ (MTJoint.read c (MTJoint.facts X h)) (fun a => MTJoint.Verdict c a (MTJoint.answer X h)).
Proof. reflexivity. Qed.

(** ** LR62: an abstraction of explanations *)
Section Abstraction.
  Variables (A B : Type) (f : A -> B) (E : A -> Prop) (E' : B -> Prop).
  (** Every explanation is kept; none is added. *)
  Definition All_kept : Prop := forall a, E a -> E' (f a).
  Definition None_new : Prop := forall b, E' b -> exists a, E a /\ f a = b.
  (** The verdict is that of the image. *)
  Definition Same_verdict (V : A -> Prop) (V' : B -> Prop) : Prop := forall a, E a -> (V a <-> V' (f a)).

  Theorem some_down V V' : Same_verdict V V' -> All_kept -> Some_ E V -> Some_ E' V'.
  Proof. intros S K (a & e & v). exists (f a). split; [exact (K a e)|exact (proj1 (S a e) v)]. Qed.
  Theorem some_up V V' : Same_verdict V V' -> None_new -> Some_ E' V' -> Some_ E V.
  Proof. intros S N (b & e & v). destruct (N b e) as (a & e' & <-). exists a. split; [exact e'|exact (proj2 (S a e') v)]. Qed.
  Theorem every_down V V' : Same_verdict V V' -> All_kept -> None_new -> Every_ E V -> Every_ E' V'.
  Proof.
    intros S K N ((a & e) & H). split; [exists (f a); exact (K a e)|]. intros b e'. destruct (N b e') as (a' & e'' & <-). exact (proj1 (S a' e'') (H a' e'')).
  Qed.
  Theorem every_up V V' : Same_verdict V V' -> All_kept -> (exists a, E a) -> Every_ E' V' -> Every_ E V.
  Proof. intros S K X (_ & H). split; [exact X|]. intros a e. exact (proj2 (S a e) (H (f a) (K a e))). Qed.
  Theorem same_explanations V V' : Same_verdict V V' -> All_kept -> None_new -> (Some_ E V <-> Some_ E' V') /\ (Every_ E V <-> Every_ E' V').
  Proof.
    intros S K N. split; split; [apply some_down|apply some_up|apply every_down|]; auto. intros H. apply (every_up V V' S K); [|exact H].
    destruct H as ((b & e) & _). destruct (N b e) as (a & e' & _). exists a. exact e'.
  Qed.
  (** The concrete verdict is fixed here as [fun a => V' (f a)].  For all
      [V'] at once, both halves are needed. *)
  Theorem some_exact : (forall V' : B -> Prop, Some_ E (fun a => V' (f a)) <-> Some_ E' V') <-> All_kept /\ None_new.
  Proof.
    split.
    - intros H. split.
      + intros a e. destruct (proj1 (H (eq (f a)))) as (b & e' & X); [exists a; auto|rewrite X; exact e'].
      + intros b e. destruct (proj2 (H (eq b))) as (a & e' & X); [exists b; auto|exists a; auto].
    - intros (K & N) V'. apply (same_explanations (fun a => V' (f a)) V'); auto. intros a _. reflexivity.
  Qed.
  Theorem every_exact : (forall V' : B -> Prop, Every_ E (fun a => V' (f a)) <-> Every_ E' V') <-> All_kept /\ None_new.
  Proof.
    split.
    - intros H. split.
      + intros a e. destruct (proj1 (H (fun _ => True))) as (X & _); [split; [exists a; exact e|auto]|].
        exact (proj2 (proj2 (H E') (conj X (fun b e' => e'))) a e).
      + intros b e. destruct (proj2 (H (fun _ => True))) as (X & _); [split; [exists b; exact e|auto]|].
        exact (proj2 (proj1 (H (fun b => exists a, E a /\ f a = b)) (conj X (fun a e' => ex_intro _ a (conj e' eq_refl)))) b e).
    - intros (K & N) V'. apply (same_explanations (fun a => V' (f a)) V'); auto. intros a _. reflexivity.
  Qed.
End Abstraction.

(** For one verdict given in advance they are not: here an explanation is
    added, and Weak and Strong agree. *)
Theorem one_verdict_inexact : exists (E E' : bool -> Prop) (V : bool -> Prop), ~ None_new bool bool (fun a => a) E E' /\ (Some_ E V <-> Some_ E' V) /\ (Every_ E V <-> Every_ E' V).
Proof.
  exists (fun b => b = true), (fun _ => True), (fun _ => True). split; [intros N; destruct (N false Logic.I) as (a & -> & H); discriminate H|].
  split; split; intros _; [exists true| exists true|split; [exists true|]|split; [exists true|]]; auto.
Qed.

(** The verdict of every explanation is kept.  Dropping a rival makes Strong
    true; one that nothing concrete has makes it false. *)
Theorem fake_strong : exists (E E' : bool -> Prop) (V : bool -> Prop), None_new bool bool (fun a => a) E E' /\ ~ Every_ E V /\ Every_ E' V.
Proof.
  exists (fun _ => True), (fun b => b = true), (fun b => b = true). split; [intros b _; exists b; auto|]. split; [intros (_ & H); discriminate (H false Logic.I)|].
  split; [exists true; reflexivity|auto].
Qed.
Theorem lost_strong : exists (E E' : bool -> Prop) (V : bool -> Prop), All_kept bool bool (fun a => a) E E' /\ Every_ E V /\ ~ Every_ E' V.
Proof.
  exists (fun b => b = true), (fun _ => True), (fun b => b = true). split; [intros b _; exact Logic.I|]. split; [split; [exists true; reflexivity|auto]|].
  intros (_ & H). discriminate (H false Logic.I).
Qed.

(** ** Q3: verdict, mechanism, a third question *)
Theorem levels_free : let A := (bool * bool * bool)%type in let v := fun a : A => fst (fst a) in let m := fun a : A => snd (fst a) in let s := fun a : A => snd a in
  (exists f : A -> bool * bool, ~ Keeps f v /\ Keeps f m /\ Keeps f s) /\ (exists f : A -> bool * bool, Keeps f v /\ ~ Keeps f m /\ Keeps f s) /\
  (exists f : A -> bool * bool, Keeps f v /\ Keeps f m /\ ~ Keeps f s).
Proof.
  cbn zeta. split; [|split].
  - exists (fun a => (snd (fst a), snd a)). split; [intros H; discriminate (H (true, true, true) (false, true, true) eq_refl)|].
    split; intros ((a, b), c) ((a', b'), c') E; cbn in *; congruence.
  - exists (fun a => (fst (fst a), snd a)). split; [intros ((a, b), c) ((a', b'), c') E; cbn in *; congruence|].
    split; [intros H; discriminate (H (true, true, true) (true, false, true) eq_refl)|intros ((a, b), c) ((a', b'), c') E; cbn in *; congruence].
  - exists (fun a => fst a). split; [intros ((a, b), c) ((a', b'), c') E; cbn in *; congruence|].
    split; [intros ((a, b), c) ((a', b'), c') E; cbn in *; congruence|intros H; discriminate (H (true, true, true) (true, true, false) eq_refl)].
Qed.
(** A core with local parts answers [q] exactly when the parts tell apart
    what the core does not. *)
Theorem core_with_local {A B L C : Type} (dec : forall c c' : C, {c = c'} + {c <> c'}) (f : A -> B) (l : A -> L) (q : A -> C) :
  Keeps (fun a => (f a, l a)) q <-> forall a a', f a = f a' -> q a <> q a' -> l a <> l a'.
Proof.
  split; intros H a a'; [intros E N E'; apply N, H; congruence|]. intros E. injection E as E E'. destruct (dec (q a) (q a')) as [Y|N]; [exact Y|destruct (H a a' E N E')].
Qed.

(** ** LR64: evidence provenance, the facts that a conclusion rests on *)
Section Why.
  Variables (F : Type) (F_dec : forall x y : F, {x = y} + {x <> y}).
  Definition Mono (D : list F -> bool) : Prop := forall S T, incl S T -> D S = true -> D T = true.
  Definition MinWit (D : list F -> bool) (S : list F) : Prop := D S = true /\ forall T, incl T S -> D T = true -> incl S T.
  Theorem min_inside D : Mono D -> forall S, D S = true -> exists T, incl T S /\ MinWit D T.
  Proof.
    intros Mo S. remember (length S) as n eqn:L. revert S L. induction n as [n IH] using lt_wf_ind. intros S -> H.
    destruct (Exists_dec (fun x => D (remove F_dec x S) = true) S (fun x => bool_dec _ true)) as [E|N].
    - apply Exists_exists in E as (x & J & K). destruct (IH _ (remove_length_lt F_dec S x J) _ eq_refl K) as (T & I & M).
      exists T. split; [|exact M]. intros y Y. exact (proj1 (in_remove _ _ _ _ (I y Y))).
    - exists S. split; [apply incl_refl|]. split; [exact H|]. intros T I K x J. destruct (in_dec F_dec x T) as [Y|Y]; [exact Y|]. destruct N.
      apply Exists_exists. exists x. split; [exact J|]. apply (Mo T); [|exact K]. intros y Z. apply in_in_remove; [intros ->; contradiction|exact (I y Z)].
  Qed.
  Theorem why_iff D D' : Mono D -> Mono D' -> ((forall S, D S = D' S) <-> forall S, MinWit D S <-> MinWit D' S).
  Proof.
    intros M M'. split.
    - intros H S. unfold MinWit. rewrite H. split; intros (A & B); (split; [exact A|]); intros T I K; apply (B T I); rewrite ?H in *; auto; rewrite <- H; exact K.
    - intros H S. assert (P : forall G G', Mono G -> Mono G' -> (forall S, MinWit G S -> MinWit G' S) -> G S = true -> G' S = true).
      { intros G G' Mg Mg' I K. destruct (min_inside G Mg S K) as (T & J & W). exact (Mg' T S J (proj1 (I T W))). }
      apply eq_true_iff_eq. split; apply P; auto; intros T; apply H.
  Qed.
End Why.
(** The same conclusion from the facts at hand, resting on others. *)
Theorem verdict_not_why : exists D D' : list bool -> bool, Mono bool D /\ Mono bool D' /\ D [true; false] = D' [true; false] /\ MinWit bool D [true] /\ ~ MinWit bool D' [true].
Proof.
  assert (M : forall b, Mono bool (fun S => existsb (Bool.eqb b) S)).
  { intros b S T I H. apply existsb_exists in H as (x & J & E). apply existsb_exists. exists x. auto. }
  exists (fun S => existsb (Bool.eqb true) S), (fun S => existsb (Bool.eqb false) S). split; [apply M|]. split; [apply M|]. split; [reflexivity|]. split; [|intros (H & _); discriminate H].
  split; [reflexivity|]. intros T _ H x [<-|[]]. apply existsb_exists in H as (y & J & E). destruct y; [exact J|discriminate E].
Qed.
(** A derivation is the list of facts it uses, once a use. *)
Definition derives (ds : list (list nat)) (S : list nat) : bool := existsb (fun d => forallb (fun x => existsb (Nat.eqb x) S) d) ds.
Theorem why_not_how : exists ds ds' : list (list nat), (forall S, derives ds S = derives ds' S) /\ length ds <> length ds'.
Proof. exists [[0]], [[0]; [0]]. split; [|discriminate]. intros S. unfold derives. cbn [existsb]. destruct (forallb _ [0]); reflexivity. Qed.

(** Explanations are what all facts of a list allow. *)
Section Added.
  Variables (F A : Type) (holds : F -> A -> Prop).
  Definition allowed (S : list F) (a : A) : Prop := forall x, In x S -> holds x a.
  Theorem strong_mono V S T : incl S T -> (exists a, allowed T a) -> Every_ (allowed S) V -> Every_ (allowed T) V.
  Proof. intros I X (_ & H). split; [exact X|]. intros a K. apply H. intros x J. exact (K x (I x J)). Qed.
End Added.
Theorem weak_not_mono : exists (holds V : bool -> bool -> Prop) S T, incl S T /\ (exists a, allowed bool bool holds T a) /\
  Some_ (allowed bool bool holds S) (V true) /\ ~ Some_ (allowed bool bool holds T) (V true).
Proof.
  exists (fun x a => a = x), (fun x a => a = x), [], [false]. split; [intros x []|]. split; [exists false; intros x [<-|[]]; reflexivity|].
  split; [exists true; split; [intros x []|reflexivity]|]. intros (a & K & E). specialize (K false (or_introl eq_refl)). congruence.
Qed.
Theorem strong_not_mono : exists (holds V : bool -> bool -> Prop) S T, incl S T /\
  Every_ (allowed bool bool holds S) (V true) /\ ~ Every_ (allowed bool bool holds T) (V true).
Proof.
  exists (fun x a => a = x), (fun x a => a = x), [true], [true; false]. split; [intros x [<-|[]]; left; reflexivity|]. split.
  - split; [exists true; intros x [<-|[]]; reflexivity|]. intros a K. exact (K true (or_introl eq_refl)).
  - intros ((a & K) & _). assert (a = true) by (apply K; left; reflexivity). assert (a = false) by (apply K; right; left; reflexivity). congruence.
Qed.

(** ** LR66, LR67: vocabulary that is dropped *)
Section Forget.
  Variables (K H : Type). (* what is kept, what is hidden *)
  Implicit Types (T : K * H -> Prop) (q : K -> Prop).
  Definition Forget T (k : K) : Prop := exists h, T (k, h).
  Definition Entails {M : Type} (T q : M -> Prop) : Prop := forall m, T m -> q m.
  Theorem forget_exact T q : Entails T (fun m => q (fst m)) <-> Entails (Forget T) q.
  Proof. split; [intros E k (h & t); exact (E (k, h) t)|intros E (k, h) t; exact (E k (ex_intro _ h t))]. Qed.
  Theorem forget_unique T (U : K -> Prop) : (forall q, Entails T (fun m => q (fst m)) <-> Entails U q) <-> forall k, U k <-> Forget T k.
  Proof.
    split.
    - intros E k. split; [exact (proj1 (E (Forget T)) (fun m t => ex_intro _ (snd m) (eq_ind _ T t _ (surjective_pairing m))) k)|].
      exact (proj1 (forget_exact T U) (proj2 (E U) (fun _ u => u)) k).
    - intros E q. rewrite forget_exact. split; intros X k u; apply X, E, u.
  Qed.
  (** Facts in what is kept may come before or after. *)
  Theorem forget_fact T (F : K -> Prop) k : Forget (fun m => T m /\ F (fst m)) k <-> Forget T k /\ F k.
  Proof. split; [intros (h & t & x); split; [exists h; exact t|exact x]|intros ((h & t) & x); exists h; auto]. Qed.
  (** No fact and no question in what is kept tells the two theories apart. *)
  Definition Insep T T' : Prop := forall F q : K -> Prop, Entails (fun m => T m /\ F (fst m)) (fun m => q (fst m)) <-> Entails (fun m => T' m /\ F (fst m)) (fun m => q (fst m)).
  Theorem insep_iff T T' : Insep T T' <-> forall k, Forget T k <-> Forget T' k.
  Proof.
    split.
    - intros I k. assert (P : forall T1 T2, Insep T1 T2 -> Forget T2 k -> Forget T1 k).
      { intros T1 T2 J (h & t). apply (proj1 (J (fun _ => True) (Forget T1))) with (m := (k, h)); [|auto].
        intros (k', h') (t' & _). exists h'. exact t'. }
      split; apply P; [intros F q; symmetry; apply I|exact I].
    - assert (P : forall T1 T2, (forall k, Forget T2 k -> Forget T1 k) -> forall F q : K -> Prop,
        Entails (fun m => T1 m /\ F (fst m)) (fun m => q (fst m)) -> Entails (fun m => T2 m /\ F (fst m)) (fun m => q (fst m))).
      { intros T1 T2 J F q X (k, h) (t & y). destruct (J k (ex_intro _ h t)) as (h' & t'). exact (X (k, h') (conj t' y)). }
      intros E F q. split; apply P; intros k; apply E.
  Qed.
End Forget.
(** The two theories forget to the same, and a fact about what was hidden
    tells them apart. *)
Theorem forget_late : exists (T T' : bool * bool -> Prop) (F : bool -> Prop), (forall k, Forget bool bool T k <-> Forget bool bool T' k) /\
  Entails (fun m => T m /\ F (snd m)) (fun m => fst m = true) /\ ~ Entails (fun m => T' m /\ F (snd m)) (fun m => fst m = true).
Proof.
  exists (fun m => fst m = snd m), (fun _ => True), (fun h => h = true). split; [|split].
  - intros k. split; [intros _; exists k; exact Logic.I|intros _; exists k; reflexivity].
  - intros (k, h) (E & X). cbn in *. congruence.
  - intros H. discriminate (H (false, true) (conj Logic.I eq_refl)).
Qed.

(** ** LR65, LR68: a family of explaining theories *)
Section Family.
  Variables (I Case X Mech Asm : Type) (gives : I -> Case -> X -> Prop) (mech : X -> Mech) (asm : X -> list Asm).
  Hypothesis (I_dec : forall i j : I, {i = j} + {i <> j}).
  (** What a theory can do: explain a case by a mechanism within a list of
      assumptions. *)
  Definition can_explain (i : I) (d : Case * Mech * list Asm) : Prop := exists x, gives i (fst (fst d)) x /\ mech x = snd (fst d) /\ incl (asm x) (snd d).
  Theorem drop_iff i js : Redundant (Case * Mech * list Asm) I can_explain I_dec i js <->
    forall c x, gives i c x -> exists j y, In j js /\ j <> i /\ gives j c y /\ mech y = mech x /\ incl (asm y) (asm x).
  Proof.
    split.
    - intros R c x G. destruct (R (c, mech x, asm x)) as (j & J & y & G' & E & L); [exists x; cbn; auto using incl_refl|].
      apply in_remove_iff in J as (J & N). exists j, y. auto.
    - intros H ((c, m), S) (x & G & E & L). cbn in *. destruct (H c x G) as (j & y & J & N & G' & E' & L').
      exists j. split; [apply in_remove_iff; auto|]. exists y. cbn. split; [exact G'|]. split; [congruence|]. intros a Ia. exact (L a (L' a Ia)).
  Qed.
  (** What a list of theories tells about a case. *)
  Variable V : Case -> X -> Prop.
  Definition told (js : list I) (c : Case) (x : X) : Prop := exists j, In j js /\ gives j c x.
  Definition same_told (i : I) (js : list I) : Prop := forall c,
    (Some_ (told js c) (V c) <-> Some_ (told (remove I_dec i js) c) (V c)) /\ (Every_ (told js c) (V c) <-> Every_ (told (remove I_dec i js) c) (V c)).
  Theorem drop_safe i js : (forall c x, gives i c x -> exists j y, In j js /\ j <> i /\ gives j c y /\ (V c x <-> V c y)) -> same_told i js.
  Proof.
    intros H c. assert (D : forall x, told (remove I_dec i js) c x -> told js c x).
    { intros x (j & J & G). exists j. split; [exact (proj1 (proj1 (in_remove_iff _ I_dec i j js) J))|exact G]. }
    assert (U : forall x, told js c x -> exists y, told (remove I_dec i js) c y /\ (V c x <-> V c y)).
    { intros x (j & J & G). destruct (I_dec j i) as [->|N].
      - destruct (H c x G) as (k & y & Jk & N & G' & S). exists y. split; [exists k; split; [apply in_remove_iff; auto|exact G']|exact S].
      - exists x. split; [exists j; split; [apply in_remove_iff; auto|exact G]|reflexivity]. }
    split; split.
    - intros (x & T & v). destruct (U x T) as (y & T' & S). exists y. split; [exact T'|apply S; exact v].
    - intros (x & T & v). exists x. auto.
    - intros ((x & T) & A). split; [destruct (U x T) as (y & T' & _); exists y; exact T'|auto].
    - intros ((x & T) & A). split; [exists x; auto|]. intros z Tz. destruct (U z Tz) as (y & T' & S). apply S, A, T'.
  Qed.
  Theorem drop_by_mech i js : In i js -> (forall c x y, told js c x -> told js c y -> mech x = mech y -> (V c x <-> V c y)) ->
    Redundant (Case * Mech * list Asm) I can_explain I_dec i js -> same_told i js.
  Proof.
    intros Ii M R. apply drop_safe. intros c x G. destruct (proj1 (drop_iff i js) R c x G) as (j & y & J & N & G' & E & _).
    exists j, y. split; [exact J|]. split; [exact N|]. split; [exact G'|]. apply M; [exists i; auto|exists j; auto|congruence].
  Qed.
End Family.
(** Two theories explain the same case by the same mechanism; one assumes
    more, and only that one can go. *)
Theorem same_cases_more_assumed : let gives := fun (i : bool) (_ : unit) (x : bool) => x = i in let asm := fun x : bool => if x then [tt] else [] in
  Redundant _ bool (can_explain bool unit bool unit unit gives (fun _ => tt) asm) bool_dec true [true; false] /\
  ~ Redundant _ bool (can_explain bool unit bool unit unit gives (fun _ => tt) asm) bool_dec false [true; false].
Proof.
  cbn zeta. split.
  - apply drop_iff. intros c x ->. exists false, false. split; [cbn; auto|]. split; [discriminate|]. split; [reflexivity|]. split; [reflexivity|]. intros a [].
  - intros R. destruct (proj1 (drop_iff _ _ _ _ _ _ _ _ _ _ _) R tt false eq_refl) as (j & y & _ & N & E & _ & L). subst y. destruct j; [|congruence]. destruct (L tt). left. reflexivity.
Qed.

(** One case, one mechanism, no assumptions, opposite verdicts: [true] can go
    by [drop_iff], and Strong becomes true. *)
Theorem drop_fake_strong : let gives := fun (i : bool) (_ : unit) (x : bool) => x = i in let V := fun x : bool => x = false in
  Redundant _ bool (can_explain bool unit bool unit unit gives (fun _ => tt) (fun _ => [])) bool_dec true [true; false] /\
  let before := told bool unit bool gives [true; false] tt in let after := told bool unit bool gives (remove bool_dec true [true; false]) tt in
  Some_ before V /\ ~ Every_ before V /\ Some_ after V /\ Every_ after V.
Proof.
  cbn zeta. split; [apply drop_iff; intros c x ->; exists false, false; repeat split; [cbn; auto|discriminate|intros a []]|].
  split; [exists false; split; [exists false; cbn; auto|reflexivity]|]. split; [intros (_ & H); discriminate (H true); exists true; cbn; auto|].
  assert (N : told bool unit bool (fun i _ x => x = i) (remove bool_dec true [true; false]) tt false) by (exists false; cbn; auto).
  split; [exists false; auto|]. split; [exists false; exact N|]. intros a (j & [<-|[]] & ->). reflexivity.
Qed.

(** ** Q5: one theory for a family *)
Section Compress.
  Variables (I : Type) (A : I -> Type) (B : Type) (f : forall i, A i -> B) (E : forall i, A i -> Prop) (E' : B -> Prop) (V : forall i, A i -> Prop) (V' : B -> Prop).
  Definition Fam_E (x : {i : I & A i}) : Prop := E (projT1 x) (projT2 x).
  Definition Fam_V (x : {i : I & A i}) : Prop := V (projT1 x) (projT2 x).
  (** Three checks, each on one theory at a time but the second. *)
  Theorem compress : (forall i a, E i a -> E' (f i a)) -> (forall b, E' b -> exists i a, E i a /\ f i a = b) -> (forall i a, E i a -> (V i a <-> V' (f i a))) ->
    (Some_ Fam_E Fam_V <-> Some_ E' V') /\ (Every_ Fam_E Fam_V <-> Every_ E' V').
  Proof.
    intros K N S. apply (same_explanations _ _ (fun x => f (projT1 x) (projT2 x)) Fam_E E').
    - intros (i, a) e. exact (S i a e).
    - intros (i, a) e. exact (K i a e).
    - intros b e. destruct (N b e) as (i & a & e' & H). exists (existT _ i a). auto.
  Qed.
End Compress.

(** ** LR69: executions of D1 *)
Definition image_of {A B : Type} (f : A -> B) (E : A -> Prop) (b : B) : Prop := exists a, E a /\ f a = b.
Theorem http_joint_explains (E : exec -> Prop) : (forall e, E e -> Legal e) ->
  let C := fun s : jst => fst (fst s) = true in let D := fun s : jst => snd (fst s) = true in
  ((Some_ E QCross <-> Some_ (image_of joint E) C) /\ (Every_ E QCross <-> Every_ (image_of joint E) C)) /\
  ((Some_ E QEnd <-> Some_ (image_of joint E) D) /\ (Every_ E QEnd <-> Every_ (image_of joint E) D)).
Proof.
  intros L C D. assert (K : All_kept _ _ joint E (image_of joint E)) by (intros e x; exists e; auto).
  assert (N : None_new _ _ joint E (image_of joint E)) by (intros b x; exact x).
  split; apply (same_explanations _ _ joint E _); auto; intros e x; unfold C, D; rewrite (flags_spec e (L e x)); cbn [fst snd]; symmetry; [apply qcrossb_spec|apply qendb_spec].
Qed.
Theorem http_joint_source : exists e e', Legal e /\ Legal e' /\ joint e = joint e' /\ origin e <> origin e'.
Proof. exact (proj1 (proj2 (proj2 (proj2 http_redundancy)))). Qed.
(** No condition on the joint observation says the same as this fact. *)
Theorem http_late_fact : exists e, Legal e /\ ~ exists F : jst -> Prop, forall e', Legal e' -> (origin e' = origin e <-> F (joint e')).
Proof.
  destruct http_joint_source as (e & e' & L & L' & E & N). exists e. split; [exact L|]. intros (F & H). apply N. symmetry. apply (H e' L'). rewrite <- E. apply (H e L). reflexivity.
Qed.
