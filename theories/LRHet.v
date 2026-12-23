(** * LR-III-B: families of theories, unions, products and quotients

    A family is [T_i = (D_i, P_i, O_i, al_i, Q_i, E_i)] with an applicability
    relation, as TD-Sigma-I registers it (evidence/td-sigma/charter.json).
    Here [D] is the common concrete domain, [App d i] says that theory [i]
    applies to [d], [al i] is its observation.  No candidate is proposed.

    - Union (organisation).  [emb_inj], [union_universal]: the tagged union
      is the coproduct.  [union_sound]: it is sound exactly when each part is.
      [sound_compatible]: sound parts do not contradict each other.
      [ask_sound], [ask_some]: asking every applicable part is sound and
      answers when one does.  LR-F21: [covered_decides]: it decides when at
      each object some part answers, applicability is decidable and the
      labels are listed; no part need be complete ([parts_complete]).
      [ask_order], [ask_more]: the order does not matter, and more sound
      parts keep every answer.  [domain_not_answer]: to apply is not to answer.
    - Labels.  [oracle_family]: for every question there is a family of two
      sound and complete parts with constant answers, whose label is the
      answer.  [encodes_iff], [not_encoded]: when one label alone answers.
      LR-F22: [pattern_iff], [single_pattern], [pattern_not_single]: when the
      set of the labels that apply does, which is weaker.  That labels tell
      the answer does not say that they were made from it.
      [switch_breaks]: parts that go on step by step, with a union that does
      not, because the label of the next object is not determined.
    - Quotient (common abstraction).  [keeps_split]: a common abstraction
      keeps an answer exactly when it does within each part and across them.
      [lost_forever], [keeps_trans]: what a stage loses stays lost, and what
      it keeps can be extracted later.  LR-F23: [stage_finer]: stages can end
      finer than extraction at once; [stages_coarsest]: they end the same
      exactly when the last one is the coarsest on what is left.  [common_nerode]: with operations, the
      coarsest one is the Nerode relation of the union.  [no_common]: if "no
      answer" agrees with everything, there may be no coarsest one;
      [na_common]: as a value of its own, there is.
    - Product (joint evaluation).  [each_joint_iff]: separate explanations
      give a common one exactly for rectangular systems.  [all_splits]:
      "for all runs" splits.  [red_same], [red_least], [red_empty]: the
      reduced product finds out whether one object fits both descriptions.
      [red_images]: the images of a system are reduced already, so
      [http_correlation]: reduction does not bring back which answers occur
      together, and the image of the pair does ([tuple_exact]).
      [power_is_tuple]: the same as a function of one side; the order and the
      operations of the reduced cardinal power are not treated.
    - Two concrete domains.  [glue_iff], [glue_not_each]: descriptions that
      agree on an interface.  LR-F25: [realizable_iff], [coarse_interface]:
      when that gives an object with both, and when it does not.
    - LR-F24.  [joint_search]: separate explanations exist and membership is
      computed, and the common one is an unbounded search;
      [joint_not_computable], [oracle_not_computable]: so not computable in
      a model where the search, or the question, is not. *)
From Stdlib Require Import List Arith Lia Bool Eqdep_dec.
From FvHttp Require Import JDDomain JDLift TDJoint TDBeta LRCorr LRAbs MTComput.
Import ListNotations.

Section Family.
  Variables (D I : Type) (O : I -> Type) (App : D -> I -> Prop) (al : forall i, D -> O i).

  (** ** The tagged union *)
  Definition OS : Type := {i : I & O i}.
  Definition emb (i : I) (o : O i) : OS := existT O i o.
  Definition pres (d : D) (p : OS) : Prop := exists i, App d i /\ p = emb i (al i d).

  Theorem emb_inj : (forall i j : I, {i = j} + {i <> j}) -> forall i o o', emb i o = emb i o' -> o = o'.
  Proof. intros E i o o' H. exact (inj_pair2_eq_dec I E O i o o' H). Qed.
  Theorem emb_apart i j o o' : i <> j -> emb i o <> emb j o'.
  Proof. intros N H. apply N. exact (f_equal (@projT1 I O) H). Qed.
  Theorem union_universal (X : Type) (f : forall i, O i -> X) :
    exists g : OS -> X, (forall i o, g (emb i o) = f i o) /\ forall g', (forall i o, g' (emb i o) = f i o) -> forall p, g' p = g p.
  Proof. exists (fun p => f (projT1 p) (projT2 p)). split; [reflexivity|]. intros g' H (i, o). apply H. Qed.

  (** ** Answers: yes, no, or none *)
  Variables (Q : D -> Prop) (V : forall i, O i -> option bool).
  Definition says (v : option bool) (P : Prop) : Prop := match v with Some true => P | Some false => ~ P | None => True end.
  Definition Sound (i : I) : Prop := forall d, App d i -> says (V i (al i d)) (Q d).
  Definition Complete (i : I) : Prop := forall d, App d i -> V i (al i d) <> None.
  Definition VU (p : OS) : option bool := V (projT1 p) (projT2 p).

  Theorem union_sound : (forall i, Sound i) <-> forall d p, pres d p -> says (VU p) (Q d).
  Proof.
    split; [intros H d p (i & A & ->); exact (H i d A)|]. intros H i d A. apply (H d (emb i (al i d))). exists i. auto.
  Qed.
  Theorem sound_compatible i j d : Sound i -> Sound j -> App d i -> App d j -> V i (al i d) = Some true -> V j (al j d) <> Some false.
  Proof. intros A B Ai Aj E F. specialize (A d Ai). specialize (B d Aj). rewrite E in A. rewrite F in B. exact (B A). Qed.

  (** Ask every applicable part, take the first answer. *)
  Variable (app_dec : forall d i, {App d i} + {~ App d i}).
  Fixpoint ask (js : list I) (d : D) : option bool :=
    match js with
    | [] => None
    | i :: r => if app_dec d i then match V i (al i d) with Some b => Some b | None => ask r d end else ask r d
    end.
  Theorem ask_sound js d : (forall i, In i js -> Sound i) -> says (ask js d) (Q d).
  Proof.
    induction js as [|i r IH]; intros H; [exact Logic.I|]. cbn. destruct (app_dec d i) as [A|_]; [|apply IH; intros j J; apply H; right; exact J].
    pose proof (H i (or_introl eq_refl) d A) as S. destruct (V i (al i d)); [exact S|]. apply IH. intros j J. apply H. right. exact J.
  Qed.
  Theorem ask_some js d : ask js d <> None <-> exists i, In i js /\ App d i /\ V i (al i d) <> None.
  Proof.
    induction js as [|i r IH]; cbn; [split; [congruence|intros (i & [] & _)]|]. destruct (app_dec d i) as [A|N].
    - destruct (V i (al i d)) as [b|] eqn:E.
      + split; [|discriminate]. intros _. exists i. rewrite E. split; [auto|]. split; [exact A|discriminate].
      + rewrite IH. split; intros (j & J & B & C); [exists j; auto|]. destruct J as [<-|J]; [congruence|]. exists j. auto.
    - rewrite IH. split; intros (j & J & B & C); [exists j; auto|]. destruct J as [<-|J]; [contradiction|]. exists j. auto.
  Qed.
  (** LR-F21.  Where a part applies, and where one answers. *)
  Definition Answers (i : I) (d : D) : Prop := App d i /\ V i (al i d) <> None.
  Definition CoveredDomain (js : list I) (d : D) : Prop := exists i, In i js /\ App d i.
  Definition CoveredAnswer (js : list I) (d : D) : Prop := exists i, In i js /\ Answers i d.
  Theorem covered_answer_domain js d : CoveredAnswer js d -> CoveredDomain js d.
  Proof. intros (i & J & A & _). exists i. auto. Qed.
  Theorem covered_decides js : (forall i, In i js -> Sound i) -> (forall d, CoveredAnswer js d) -> forall d, {Q d} + {~ Q d}.
  Proof.
    intros S C d. pose proof (ask_sound js d S) as H. assert (N : ask js d <> None) by (apply ask_some; exact (C d)).
    destruct (ask js d) as [[|]|]; [left; exact H|right; exact H|congruence].
  Qed.
  (** The premise of LR42, one complete part at each object, is stronger. *)
  Theorem union_decides js : (forall i, In i js -> Sound i) -> (forall d, exists i, In i js /\ App d i /\ Complete i) -> forall d, {Q d} + {~ Q d}.
  Proof. intros S C. apply (covered_decides js S). intros d. destruct (C d) as (i & J & A & K). exists i. split; [exact J|]. split; [exact A|exact (K d A)]. Qed.
  Theorem says_same u v P : says u P -> says v P -> u <> None -> v <> None -> u = v.
  Proof. destruct u as [[|]|], v as [[|]|]; cbn; intros; congruence || contradiction. Qed.
  (** A larger list of sound parts keeps every answer. *)
  Theorem ask_more js js' d b : incl js js' -> (forall i, In i js' -> Sound i) -> ask js d = Some b -> ask js' d = Some b.
  Proof.
    intros L S E. rewrite <- E. apply (says_same _ _ (Q d)).
    - exact (ask_sound js' d S).
    - apply ask_sound. intros i J. exact (S i (L i J)).
    - apply ask_some. destruct (proj1 (ask_some js d)) as (i & J & H); [congruence|]. exists i. split; [exact (L i J)|exact H].
    - congruence.
  Qed.
  (** The order does not matter. *)
  Theorem ask_order js js' d : (forall i, In i js <-> In i js') -> (forall i, In i js -> Sound i) -> ask js d = ask js' d.
  Proof.
    intros L S. assert (S' : forall i, In i js' -> Sound i) by (intros i J; apply S, L, J).
    destruct (ask js d) as [b|] eqn:E.
    - symmetry. exact (ask_more js js' d b (fun i => proj1 (L i)) S' E).
    - destruct (ask js' d) as [b|] eqn:E'; [|reflexivity]. rewrite (ask_more js' js d b (fun i => proj2 (L i)) S E') in E. discriminate E.
  Qed.

  (** The label alone answers the question. *)
  Definition Encodes : Prop := exists f : I -> bool, forall d i, App d i -> (Q d <-> f i = true).
  Definition Constant : Prop := exists f : I -> bool, forall d i, App d i -> V i (al i d) = Some (f i).
  Theorem encodes_iff : (forall i, Sound i) -> (forall i, Complete i) -> Encodes <-> Constant.
  Proof.
    intros S C. split; intros (f & F); exists f; intros d i A; specialize (S i d A); specialize (C i d A).
    - specialize (F d i A). destruct (V i (al i d)) as [[|]|]; [| |congruence]; cbn in S; f_equal; destruct (f i); intuition congruence.
    - rewrite (F d i A) in S. destruct (f i); cbn in S; intuition congruence.
  Qed.
  Theorem not_encoded i d d' : App d i -> App d' i -> Q d -> ~ Q d' -> ~ Encodes.
  Proof. intros A A' Y N (f & F). apply N. apply (F d' i A'). apply (F d i A). exact Y. Qed.

  (** LR-F22: the set of the labels that apply answers. *)
  Definition EncodesPattern : Prop := exists g : (I -> Prop) -> Prop,
    (forall A B, (forall i, A i <-> B i) -> (g A <-> g B)) /\ forall d, Q d <-> g (App d).
  Theorem pattern_iff : EncodesPattern <-> forall d d', (forall i, App d i <-> App d' i) -> (Q d <-> Q d').
  Proof.
    split.
    - intros (g & G & H) d d' E. rewrite (H d), (H d'). apply G, E.
    - intros H. exists (fun A => exists d, (forall i, App d i <-> A i) /\ Q d). split.
      + intros A B E. split; intros (d & P & Y); exists d; (split; [|exact Y]); intros i; rewrite (P i), (E i); reflexivity.
      + intros d. split; [intros Y; exists d; split; [reflexivity|exact Y]|]. intros (d' & P & Y). exact (proj1 (H d' d P) Y).
  Qed.
  Theorem single_pattern : (forall d, exists i, App d i) -> Encodes -> EncodesPattern.
  Proof.
    intros C (f & F). apply pattern_iff. intros d d' E. destruct (C d) as (i & A). rewrite (F d i A), (F d' i (proj1 (E i) A)). reflexivity.
  Qed.
End Family.

(** Two parts, neither complete, and an answer for every object. *)
Theorem parts_complete : let App := fun (_ _ : bool) => True in let V := fun (i : bool) (o : bool) => if eqb i o then Some o else None in
  let Q := fun d : bool => d = true in let al := fun (_ : bool) (d : bool) => d in let O := fun _ : bool => bool in
  (forall i, Sound bool bool O App al Q V i /\ ~ Complete bool bool O App al V i) /\ forall d, CoveredAnswer bool bool O App al V [true; false] d.
Proof.
  cbn zeta. split.
  - intros i. split; [intros d _; destruct i, d; cbn; auto; discriminate|]. intros C. apply (C (negb i) Logic.I). destruct i; reflexivity.
  - intros d. exists d. split; [destruct d; cbn; auto|]. split; [exact Logic.I|]. destruct d; discriminate.
Qed.
(** To apply is not to answer. *)
Theorem domain_not_answer : let App := fun (_ _ : unit) => True in let V := fun (_ : unit) (_ : unit) => @None bool in let al := fun (_ _ : unit) => tt in
  (forall Q : unit -> Prop, Sound unit unit (fun _ => unit) App al Q V tt) /\ (forall d, CoveredDomain unit unit App [tt] d) /\
  forall d, ~ CoveredAnswer unit unit (fun _ => unit) App al V [tt] d.
Proof. cbn zeta. split; [intros Q d _; exact Logic.I|]. split; [intros d; exists tt; cbn; auto|]. intros d (i & _ & _ & N). exact (N eq_refl). Qed.

(** Four labels in a ring, two at each object: each label has an object of
    either kind, and the two together tell the kind. *)
Inductive ring : Type := R1 | R2 | R3 | R4.
Definition on_ring (d i : ring) : Prop := match d with R1 => i = R1 \/ i = R4 | R2 => i = R1 \/ i = R2 | R3 => i = R2 \/ i = R3 | R4 => i = R3 \/ i = R4 end.
Definition even_ring (d : ring) : Prop := d = R2 \/ d = R4.
Theorem pattern_not_single : (forall i, exists d d', on_ring d i /\ on_ring d' i /\ even_ring d /\ ~ even_ring d') /\
  ~ Encodes ring ring on_ring even_ring /\ EncodesPattern ring ring on_ring even_ring.
Proof.
  assert (N1 : ~ even_ring R1) by (intros [H|H]; discriminate H). assert (N3 : ~ even_ring R3) by (intros [H|H]; discriminate H).
  assert (Y2 : even_ring R2) by (left; reflexivity). assert (Y4 : even_ring R4) by (right; reflexivity).
  split; [|split].
  - intros []; [exists R2, R1|exists R2, R3|exists R4, R3|exists R4, R1]; cbn; auto 6.
  - apply (not_encoded ring ring on_ring even_ring R1 R2 R1); cbn; auto.
  - apply pattern_iff. intros d d' E. pose proof (E R1) as E1. pose proof (E R2) as E2. pose proof (E R3) as E3. pose proof (E R4) as E4. clear E.
    destruct d, d'; cbn in E1, E2, E3, E4; try reflexivity; exfalso; intuition discriminate.
Qed.

(** Two parts, each with a constant answer, for any question: all the work is
    in the label. *)
Theorem oracle_family (D : Type) (Q : D -> Prop) : let App := fun d (b : bool) => Q d <-> b = true in let O := fun _ : bool => unit in
  let al := fun (_ : bool) (_ : D) => tt in let V := fun (b : bool) (_ : unit) => Some b in
  (forall b, Sound D bool O App al Q V b /\ Complete D bool O App al V b) /\ Encodes D bool App Q /\
  (forall d, Q d \/ ~ Q d -> exists b, App d b) /\
  (forall sel : D -> bool, (forall d, App d (sel d)) -> forall d, sel d = true <-> Q d).
Proof.
  cbn zeta. repeat split.
  - intros d A. destruct b; cbn; intuition congruence.
  - intros d A. discriminate.
  - exists (fun b => b). intros d b A. exact A.
  - intros d [Y|N]; [exists true; tauto|]. exists false. split; [contradiction|discriminate].
  - apply H.
  - apply H.
Qed.

(** Observations that go on by themselves. *)
Definition Continues {X Y : Type} (op : X -> X) (o : X -> Y) : Prop := forall x y, o x = o y -> o (op x) = o (op y).
(** Each part goes on, on all objects; the union, which observes the label and
    what that part sees, does not: the next label is not determined. *)
Theorem switch_breaks : let sel := fun d : bool * bool => fst d in let op := fun d : bool * bool => (snd d, snd d) in
  let al := fun (_ : bool) (_ : bool * bool) => tt in
  (forall i, Continues op (al i)) /\ ~ Continues op (fun d => (sel d, al (sel d) d)).
Proof. cbn zeta. split; [intros i x y _; reflexivity|]. intros C. discriminate (C (true, true) (true, false) eq_refl). Qed.

(** ** Quotients *)
Definition Keeps {X A B : Type} (f : X -> A) (r : X -> B) : Prop := forall x y, f x = f y -> r x = r y.

Theorem keeps_split (I : Type) (dec : forall i j : I, {i = j} + {i <> j}) (O : I -> Type) (A B : Type) (f : forall i, O i -> A) (r : OS I O -> B) :
  Keeps (fun p : OS I O => f (projT1 p) (projT2 p)) r <->
  (forall i o o', f i o = f i o' -> r (emb I O i o) = r (emb I O i o')) /\
  (forall i j o o', i <> j -> f i o = f j o' -> r (emb I O i o) = r (emb I O j o')).
Proof.
  split.
  - intros H. split; intros; apply H; assumption.
  - intros (W & C) (i, o) (j, o') E. cbn in E. destruct (dec i j) as [<-|N]; [exact (W i o o' E)|exact (C i j o o' N E)].
Qed.
Theorem lost_forever {X A B C} (f : X -> A) (r : X -> B) : ~ Keeps f r -> forall h : A -> C, ~ Keeps (fun x => h (f x)) r.
Proof. intros N h H. apply N. intros x y E. apply H. rewrite E. reflexivity. Qed.
(** LR-F23.  Keeping is transitive.  This says nothing of how fine [f] is. *)
Theorem keeps_trans {X A B1 B2} (f : X -> A) (r1 : X -> B1) (r2 : X -> B2) : Keeps f r1 -> Keeps r1 r2 -> Keeps f r2.
Proof. intros F G x y E. apply G, F, E. Qed.
(** The coarsest that keeps [r]: it separates what [r] separates and no more. *)
Definition Coarsest {X A B} (f : X -> A) (r : X -> B) : Prop := forall x y, f x = f y <-> r x = r y.
Theorem coarsest_keeps {X A B C} (f : X -> A) (r : X -> B) (g : X -> C) : Coarsest f r -> Keeps f r /\ (Keeps g r -> Keeps g f).
Proof. intros H. split; [intros x y E; apply H, E|]. intros K x y E. apply H, K, E. Qed.
Theorem stage_finer : let f := fun n : nat => Nat.min n 3 in let r := fun n : nat => Nat.even (Nat.min n 3) in
  Keeps f f /\ Keeps f r /\ ~ Coarsest f r /\ Coarsest r r.
Proof.
  cbn zeta. split; [intros x y E; exact E|]. split; [intros x y E; rewrite E; reflexivity|]. split; [|intros x y; reflexivity].
  intros C. discriminate (proj2 (C 0 2) eq_refl).
Qed.
(** Extraction in two stages gives what extraction at once gives, exactly when
    the last stage is the coarsest one on what the first has left. *)
Theorem stages_coarsest {X A B C} (f : X -> A) (g : A -> C) (r : X -> B) (r' : A -> B) : (forall x, r' (f x) = r x) ->
  (Coarsest (fun x => g (f x)) r <-> forall x y, g (f x) = g (f y) <-> r' (f x) = r' (f y)).
Proof. intros F. unfold Coarsest. split; intros H x y; [rewrite !F; apply H|rewrite <- !F; apply H]. Qed.
Corollary stages_same {X A B C} (f : X -> A) (g : A -> C) (r : X -> B) (r' : A -> B) : (forall x, r' (f x) = r x) -> Coarsest g r' -> Coarsest (fun x => g (f x)) r.
Proof. intros F G. apply (stages_coarsest f g r r' F). intros x y. apply G. Qed.

Theorem common_nerode (I : Type) (O : I -> Type) (K J : Type) (op : K -> OS I O -> OS I O) (Qf : J -> OS I O -> Prop) :
  let N := Nerode (OS I O) K op J Qf in
  Stable (OS I O) (fun _ => True) K op N /\ (forall p q, N p q -> forall j, Qf j p <-> Qf j q) /\
  (forall R, Stable (OS I O) (fun _ => True) K op R -> (forall p q, R p q -> forall j, Qf j p <-> Qf j q) -> forall p q, R p q -> N p q).
Proof.
  destruct (nerode_coarsest (OS I O) (fun _ => True) K op J Qf (fun _ _ _ => Logic.I)) as (A & B & C). split; [exact A|]. split; [exact B|].
  intros R S H p q. apply (C R S); auto.
Qed.

(** Questions that some parts do not answer. *)
Definition Equiv {X} (R : X -> X -> Prop) : Prop := (forall x, R x x) /\ (forall x y, R x y -> R y x) /\ (forall x y z, R x y -> R y z -> R x z).
Definition agrees {X B} (r : X -> option B) (x y : X) : Prop := forall b c, r x = Some b -> r y = Some c -> b = c.
Inductive three : Type := Silent | Yes | No.
Definition r3 (t : three) : option bool := match t with Silent => None | Yes => Some true | No => Some false end.
Definition with_silent (t : three) (x y : three) : Prop := x = y \/ (x = Silent /\ y = t) \/ (x = t /\ y = Silent).
Theorem no_common : ~ exists R, Equiv R /\ (forall x y, R x y -> agrees r3 x y) /\
  forall S, Equiv S -> (forall x y, S x y -> agrees r3 x y) -> forall x y, S x y -> R x y.
Proof.
  intros (R & (_ & Sy & Tr) & A & M).
  assert (W : forall t, t = Yes \/ t = No -> R Silent t).
  { intros t T. apply (M (with_silent t)); [| |right; left; auto].
    - split; [intros x; left; reflexivity|]. split.
      + intros x y [->|[(-> & ->)|(-> & ->)]]; unfold with_silent; auto.
      + intros x y z [->|[(-> & ->)|(-> & ->)]] [E|[(E & F)|(E & F)]]; unfold with_silent; subst; auto.
    - intros x y [->|[(-> & ->)|(-> & ->)]] b c E F; [congruence|discriminate|discriminate]. }
  discriminate (A Yes No (Tr _ _ _ (Sy _ _ (W Yes (or_introl eq_refl))) (W No (or_intror eq_refl))) true false eq_refl eq_refl).
Qed.
Theorem na_common {X B} (r : X -> option B) : Equiv (fun x y => r x = r y) /\ (forall x y, r x = r y -> agrees r x y) /\
  forall A (f : X -> A), Keeps f r -> forall x y, f x = f y -> r x = r y.
Proof.
  split; [split; [reflexivity|]; split; [intros; congruence|intros; congruence]|]. split; [|intros A f K; exact K].
  intros x y E b c F G. congruence.
Qed.

(** ** Several descriptions of one object, and of one system *)
Section Joint.
  Variables (D O1 O2 : Type) (W : D -> Prop) (o1 : D -> O1) (o2 : D -> O2).
  Definition im1 (U : D -> Prop) (a : O1) : Prop := exists d, U d /\ o1 d = a.
  Definition im2 (U : D -> Prop) (b : O2) : Prop := exists d, U d /\ o2 d = b.
  Definition im (U : D -> Prop) (a : O1) (b : O2) : Prop := exists d, U d /\ o1 d = a /\ o2 d = b.
  Definition some1 (U : D -> Prop) (P : O1 -> Prop) : Prop := exists d, U d /\ P (o1 d).
  Definition some2 (U : D -> Prop) (P : O2 -> Prop) : Prop := exists d, U d /\ P (o2 d).
  Definition some (U : D -> Prop) (R : O1 -> O2 -> Prop) : Prop := exists d, U d /\ R (o1 d) (o2 d).
  Definition Rect (U : D -> Prop) : Prop := forall a b, im1 U a -> im2 U b -> im U a b.

  Theorem joint_each U P1 P2 : some U (fun a b => P1 a /\ P2 b) -> some1 U P1 /\ some2 U P2.
  Proof. intros (d & Ud & A & B). split; exists d; auto. Qed.
  Theorem each_joint_iff U : Rect U <-> forall P1 P2, some1 U P1 -> some2 U P2 -> some U (fun a b => P1 a /\ P2 b).
  Proof.
    split.
    - intros R P1 P2 (d & Ud & A) (d' & Ud' & B). destruct (R (o1 d) (o2 d')) as (e & Ue & E1 & E2); [exists d; auto|exists d'; auto|].
      exists e. rewrite E1, E2. auto.
    - intros H a b (d & Ud & A) (d' & Ud' & B).
      destruct (H (fun x => x = a) (fun y => y = b)) as (e & Ue & E1 & E2); [exists d; auto|exists d'; auto|]. exists e. auto.
  Qed.
  Theorem all_splits U P1 P2 : (forall d, U d -> P1 (o1 d) /\ P2 (o2 d)) <-> (forall d, U d -> P1 (o1 d)) /\ (forall d, U d -> P2 (o2 d)).
  Proof. split; [intros H; split; intros d Ud; apply H, Ud|]. intros (A & B) d Ud. auto. Qed.

  (** The image of the pair knows every question about pairs, and no more. *)
  Theorem tuple_exact U U' : (forall a b, im U a b <-> im U' a b) <-> forall R, some U R <-> some U' R.
  Proof.
    split.
    - intros H R. split; intros (d & Ud & r).
      + destruct (proj1 (H (o1 d) (o2 d))) as (e & Ue & E1 & E2); [exists d; auto|]. exists e. rewrite E1, E2. auto.
      + destruct (proj2 (H (o1 d) (o2 d))) as (e & Ue & E1 & E2); [exists d; auto|]. exists e. rewrite E1, E2. auto.
    - intros H a b. specialize (H (fun x y => x = a /\ y = b)). exact H.
  Qed.
  (** The power: for each value on one side, what occurs with it. *)
  Definition power (U : D -> Prop) (a : O1) : O2 -> Prop := fun b => exists d, (U d /\ o1 d = a) /\ o2 d = b.
  Theorem power_is_tuple U a b : power U a b <-> im U a b.
  Proof. unfold power, im. split; intros (d & H); exists d; tauto. Qed.

  (** Reduced product of a description by [A] and one by [B]. *)
  Definition gam (A : O1 -> Prop) (B : O2 -> Prop) (d : D) : Prop := W d /\ A (o1 d) /\ B (o2 d).
  Definition red1 A B : O1 -> Prop := im1 (gam A B).
  Definition red2 A B : O2 -> Prop := im2 (gam A B).
  Theorem red_same A B d : gam (red1 A B) (red2 A B) d <-> gam A B d.
  Proof.
    split.
    - intros (w & (e & (_ & Ae & _) & E) & (e' & (_ & _ & Be) & E')). split; [exact w|]. rewrite <- E, <- E'. auto.
    - intros H. split; [exact (proj1 H)|]. split; exists d; auto.
  Qed.
  Theorem red_least A B A' B' : (forall d, gam A B d -> gam A' B' d) -> (forall a, red1 A B a -> A' a) /\ (forall b, red2 A B b -> B' b).
  Proof. intros H. split; intros x (d & G & <-); apply (H d G). Qed.
  Theorem red_empty A B : ((exists d, gam A B d) <-> exists a, red1 A B a) /\ ((exists d, gam A B d) <-> exists b, red2 A B b).
  Proof. split; (split; [intros (d & G); eexists; exists d; split; [exact G|reflexivity]|intros (x & d & G & _); exists d; exact G]). Qed.
  (** What a system shows on each side cannot be reduced. *)
  Theorem red_images U : (forall d, U d -> W d) -> (forall a, red1 (im1 U) (im2 U) a <-> im1 U a) /\ (forall b, red2 (im1 U) (im2 U) b <-> im2 U b).
  Proof.
    intros UW. split; intros x; (split; [intros (d & (_ & A & B) & <-); assumption|]); intros (d & Ud & <-); exists d; (split; [|reflexivity]); (split; [exact (UW d Ud)|]); split; exists d; auto.
  Qed.
End Joint.

(** Two systems of legal executions.  Each target is violated in some run and
    not in another, in both systems, so that the two images and their reduced
    product are the same.  Only one has a run that violates both. *)
Definition x_safe : exec := Ex [] [].
Definition apart (e : exec) : Prop := e = x_cross \/ e = x_end.
Definition together (e : exec) : Prop := e = x_both \/ e = x_safe.
Lemma apart_together_cross b : im1 exec bool qcrossb apart b <-> im1 exec bool qcrossb together b.
Proof.
  split; intros (e & [-> | ->] & <-).
  - exists x_both. split; [left; reflexivity|reflexivity].
  - exists x_safe. split; [right; reflexivity|reflexivity].
  - exists x_cross. split; [left; reflexivity|reflexivity].
  - exists x_end. split; [right; reflexivity|reflexivity].
Qed.
Lemma apart_together_end b : im2 exec bool qendb apart b <-> im2 exec bool qendb together b.
Proof.
  split; intros (e & [-> | ->] & <-).
  - exists x_safe. split; [right; reflexivity|reflexivity].
  - exists x_both. split; [left; reflexivity|reflexivity].
  - exists x_end. split; [right; reflexivity|reflexivity].
  - exists x_cross. split; [left; reflexivity|reflexivity].
Qed.
Theorem http_correlation :
  (forall e, apart e \/ together e -> Legal e) /\
  (forall b, im1 exec bool qcrossb apart b <-> im1 exec bool qcrossb together b) /\
  (forall b, im2 exec bool qendb apart b <-> im2 exec bool qendb together b) /\
  ~ im exec bool bool qcrossb qendb apart true true /\ im exec bool bool qcrossb qendb together true true.
Proof.
  split; [|split; [exact apart_together_cross|split; [exact apart_together_end|split]]].
  - assert (L : forall e, (apart e \/ e = x_both) \/ e = x_safe -> Legal e).
    { intros e [H | ->]; [|legal]. apply (proj1 both_not_from_each). destruct H as [H|H]; [left; exact H|right; symmetry; exact H]. }
    intros e [H|[H|H]]; apply L; auto.
  - intros (e & [-> | ->] & A & B); discriminate.
  - exists x_both. split; [left; reflexivity|split; reflexivity].
Qed.

(** [joint] answers both targets and does not keep where the bytes came from:
    no later stage brings it back. *)
Theorem http_origin_lost (C : Type) (h : _ -> C) : ~ Keeps (fun e : {e | Legal e} => h (joint (proj1_sig e))) (fun e => origin (proj1_sig e)).
Proof.
  apply (lost_forever (fun e : {e | Legal e} => joint (proj1_sig e))). destruct joint_no_origin as (L1 & L2 & _ & E & N). intros K.
  apply N. exact (K (exist _ eo1 L1) (exist _ eo2 L2) E).
Qed.

(** ** Two concrete domains with a shared part *)
Section Glue.
  Variables (D1 D2 S : Type) (s1 : D1 -> S) (s2 : D2 -> S).
  Definition glued (P1 : D1 -> Prop) (P2 : D2 -> Prop) : Prop := exists d1 d2, s1 d1 = s2 d2 /\ P1 d1 /\ P2 d2.
  Theorem glue_iff P1 P2 : glued P1 P2 <-> exists x, (exists d1, s1 d1 = x /\ P1 d1) /\ (exists d2, s2 d2 = x /\ P2 d2).
  Proof.
    split; [intros (d1 & d2 & E & A & B); exists (s1 d1); split; [exists d1; auto|exists d2; auto]|].
    intros (x & (d1 & <- & A) & (d2 & E & B)). exists d1, d2. auto.
  Qed.
  Theorem glue_free P1 P2 : (forall x y : S, x = y) -> (exists d1, P1 d1) -> (exists d2, P2 d2) -> glued P1 P2.
  Proof. intros U (d1 & A) (d2 & B). exists d1, d2. auto. Qed.

  (** LR-F25.  Descriptions that agree on the interface, and an object that has
      both: [D] is given on its own, with what each side sees of it. *)
  Variables (D : Type) (p1 : D -> D1) (p2 : D -> D2).
  Definition realized (P1 : D1 -> Prop) (P2 : D2 -> Prop) : Prop := exists d, P1 (p1 d) /\ P2 (p2 d).
  Definition Realizable : Prop := forall d1 d2, s1 d1 = s2 d2 -> exists d, p1 d = d1 /\ p2 d = d2.
  Theorem realized_glued P1 P2 : (forall d, s1 (p1 d) = s2 (p2 d)) -> realized P1 P2 -> glued P1 P2.
  Proof. intros C (d & A & B). exists (p1 d), (p2 d). auto. Qed.
  Theorem realizable_iff : Realizable <-> forall P1 P2, glued P1 P2 -> realized P1 P2.
  Proof.
    split.
    - intros R P1 P2 (d1 & d2 & E & A & B). destruct (R d1 d2 E) as (d & <- & <-). exists d. auto.
    - intros H d1 d2 E. destruct (H (fun x => x = d1) (fun x => x = d2)) as (d & A & B); [exists d1, d2; auto|]. exists d. auto.
  Qed.
End Glue.
(** Too coarse an interface: it says nothing, and the two sides see the same
    bit of the object. *)
Theorem coarse_interface : let s := fun _ : bool => tt in let p := fun d : bool => d in let P1 := fun b => b = true in let P2 := fun b => b = false in
  (forall d, s (p d) = s (p d)) /\ glued bool bool unit s s P1 P2 /\ ~ realized bool bool bool p p P1 P2 /\ ~ Realizable bool bool unit s s bool p p.
Proof.
  cbn zeta. assert (N : ~ realized bool bool bool (fun d => d) (fun d => d) (fun b => b = true) (fun b => b = false)) by (intros (d & A & B); congruence).
  assert (G : glued bool bool unit (fun _ => tt) (fun _ => tt) (fun b => b = true) (fun b => b = false)) by (exists true, false; auto).
  split; [reflexivity|]. split; [exact G|]. split; [exact N|]. intros R. apply N. exact (proj1 (realizable_iff _ _ _ _ _ _ _ _) R _ _ G).
Qed.
Theorem glue_not_each : let P1 := fun d : bool => d = true in let P2 := fun d : bool => d = false in
  (exists d, P1 d) /\ (exists d, P2 d) /\ ~ glued bool bool bool (fun d => d) (fun d => d) P1 P2.
Proof. cbn zeta. split; [exists true; reflexivity|]. split; [exists false; reflexivity|]. intros (a & b & E & -> & ->). discriminate E. Qed.

(** ** LR-F24: separate explanations always exist, membership is computed, and
    whether there is a common one is an unbounded search.  This is a
    reduction.  That a search problem is not computable is a premise, on a
    computation model of [MTComput]. *)
Definition side (c : nat) (t : nat -> bool) (n : nat) : bool := match n with 0 => c =? 0 | 1 => c =? 1 | S (S m) => t m end.
Theorem joint_search (t : nat -> bool) : (exists n, side 0 t n = true) /\ (exists n, side 1 t n = true) /\
  ((exists n, side 0 t n = true /\ side 1 t n = true) <-> exists m, t m = true).
Proof.
  split; [exists 0; reflexivity|]. split; [exists 1; reflexivity|]. split; [|intros (m & H); exists (S (S m)); auto].
  intros ([|[|m]] & A & B); [discriminate B|discriminate A|]. exists m. exact A.
Qed.
Lemma computable_ext (M : Model) (P P' : nat -> Prop) : (forall n, P n <-> P' n) -> Computable M P -> Computable M P'.
Proof. intros E (p & H). exists p. intros n. destruct (H n) as (b & O & B). exists b. split; [exact O|]. rewrite B. apply E. Qed.
Theorem joint_not_computable (M : Model) (t : nat -> nat -> bool) : ~ Computable M (fun x => exists m, t x m = true) ->
  ~ Computable M (fun x => exists n, side 0 (t x) n = true /\ side 1 (t x) n = true).
Proof. intros N C. apply N. refine (computable_ext M _ _ _ C). intros x. apply joint_search. Qed.
Theorem oracle_not_computable (M : Model) (Q : nat -> Prop) : ~ Computable M Q ->
  ~ exists sel : nat -> bool, (forall d, Q d <-> sel d = true) /\ Computable M (fun d => sel d = true).
Proof. intros N (sel & S & C). apply N. refine (computable_ext M _ _ _ C). intros d. symmetry. apply S. Qed.
