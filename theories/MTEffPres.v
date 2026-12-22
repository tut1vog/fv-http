(** * MT92–MT97, MT99 (file MTEffPres): effective presentations

    What makes a mathematical function an algorithm cannot be stated
    inside the logic.  This file separates what can be stated.

    - MT92, three levels for a predicate [P]: [LogDec] (a disjunction in
      [Prop]), [SumDec] and [BoolDec] (data in [Type]).  [sum_bool],
      [bool_sum]: the last two convert.  [bool_log]; [log_pointwise]:
      [LogDec] is exactly one Boolean per point.  [log_uniform_uc]: a
      single function needs unique choice, taken as a premise.
      [post_dec]: with semi-deciders of [P] and of its negation, [LogDec]
      does give [BoolDec], by search; no axiom.
    - MT93, a presentation of [X] on a domain [Dom] by codes [list nat]:
      validity is a Boolean function, decoding a function, coverage a
      statement in [Prop].  [Encoder] is coverage as data.
    - MT94: [enc_decides], [dom_decides_code], [code_log].  When [X] has
      decidable equality, coverage already yields an encoder
      ([cover_encoder]), by search.
    - MT95: a [Translation] is data; [transport_code];
      [prop_translation] (the statement "some code denotes the same
      object" holds between any two presentations, so it carries nothing);
      [search_translation] (with decidable equality every two
      presentations translate).
    - MT96, MT97: [uniform_all_lem] (a decider for every predicate gives
      excluded middle), [uniform_halt_lpo] (for every semi-decidable
      predicate, the limited omniscience principle), [instance_not_decider].
    - Bridges: [rawrep_pres] (an [MTEffective.RawRep] is a presentation of
      legal compositions), [decidable_booldec] ([MTDecision.Decidable]
      with a given [D] is a [BoolDec] on valid codes).
    - MT99, abstract instances: [even_dec] (effective), [halt_sem] (a
      semantic presentation without a decider), [unary], [repeated] (two
      presentations with translations both ways).

    Every [BoolDec] built here is a closed term or a term in its
    hypotheses; nothing is claimed about functions given as arguments.
    No axiom; unique choice and excluded middle appear only as premises or
    conclusions. *)
From Stdlib Require Import List Bool Arith Lia Cantor.
From FvHttp Require Import PFLogic MTUniverse MTSemantics MTObservation MTContext MTCriterion
  MTDecision MTEffective.
Import ListNotations.

(** ** Search over [nat] *)
Section Search.
  Variable p : nat -> bool.

  Definition next (m n : nat) : Prop := m = S n /\ p n = false.

  Lemma acc_hit n : p n = true -> Acc next n.
  Proof. intros H. constructor. intros m (_ & F). rewrite H in F. discriminate F. Qed.

  Lemma acc_down n : Acc next n -> Acc next 0.
  Proof.
    induction n as [|n IH]; [exact (fun a => a)|]. intros a. apply IH. constructor. intros m (-> & _). exact a.
  Qed.

  Fixpoint find (m : nat) (a : Acc next m) {struct a} : { n | p n = true } :=
    (if p m as b return (p m = b -> { n | p n = true })
     then fun H => exist _ m H
     else fun H => find (S m) (Acc_inv a (conj eq_refl H))) eq_refl.

  Definition search (H : exists n, p n = true) : { n | p n = true } :=
    find 0 (match H with ex_intro _ n E => acc_down n (acc_hit n E) end).
End Search.

(** A surjection from [nat] onto codes. *)
Fixpoint unpack (len k : nat) : list nat :=
  match len with
  | 0 => []
  | S l => fst (of_nat k) :: unpack l (snd (of_nat k))
  end.

Fixpoint pack (c : list nat) : nat :=
  match c with
  | [] => 0
  | a :: c' => to_nat (a, pack c')
  end.

Definition code_of (n : nat) : list nat := unpack (fst (of_nat n)) (snd (of_nat n)).

Lemma unpack_pack c : unpack (length c) (pack c) = c.
Proof.
  induction c as [|a c IH]; [reflexivity|]. cbn [length pack unpack]. rewrite cancel_of_to. cbn [fst snd].
  f_equal. exact IH.
Qed.

Lemma code_surj c : exists n, code_of n = c.
Proof.
  exists (to_nat (length c, pack c)). unfold code_of. rewrite cancel_of_to. apply unpack_pack.
Qed.

(** ** MT92 *)
Section Levels.
  Variables (X : Type) (P : X -> Prop).

  Definition LogDec : Prop := forall x, P x \/ ~ P x.
  Definition SumDec : Type := forall x, {P x} + {~ P x}.
  Definition BoolDec : Type := { d : X -> bool | forall x, d x = true <-> P x }.

  Definition sum_bool (s : SumDec) : BoolDec.
  Proof.
    exists (fun x => if s x then true else false). intros x. destruct (s x) as [H|N].
    - split; [intros _; exact H|reflexivity].
    - split; [discriminate|intros H; contradiction].
  Defined.

  Definition bool_sum (b : BoolDec) : SumDec.
  Proof.
    destruct b as (d & H). intros x. destruct (d x) eqn:E.
    - left. apply H. exact E.
    - right. intros Px. apply H in Px. rewrite E in Px. discriminate Px.
  Defined.

  Theorem bool_log : inhabited BoolDec -> LogDec.
  Proof. intros [b] x. destruct (bool_sum b x); [left|right]; assumption. Qed.

  Theorem log_pointwise : LogDec <-> forall x, exists b : bool, b = true <-> P x.
  Proof.
    split.
    - intros L x. destruct (L x) as [H|N].
      + exists true. split; [intros _; exact H|reflexivity].
      + exists false. split; [discriminate|intros H; contradiction].
    - intros H x. destruct (H x) as ([|] & E).
      + left. apply E. reflexivity.
      + right. intros Px. apply E in Px. discriminate Px.
  Qed.

  Definition UniqueChoice : Prop :=
    forall (A : Type) (R : A -> bool -> Prop),
      (forall a, exists b, R a b /\ forall b', R a b' -> b = b') -> exists f, forall a, R a (f a).

  Theorem log_uniform_uc : UniqueChoice -> LogDec -> exists d : X -> bool, forall x, d x = true <-> P x.
  Proof.
    intros UC L. apply (UC X (fun x b => b = true <-> P x)). intros x.
    destruct (proj1 log_pointwise L x) as (b & E). exists b. split; [exact E|].
    intros b' E'. destruct b, b'; try reflexivity.
    - symmetry. apply E'. apply E. reflexivity.
    - apply E. apply E'. reflexivity.
  Qed.

  (** With both sides semi-decidable, the disjunction is enough. *)
  Theorem post_dec (yes no : nat -> X -> bool) :
    (forall x, P x <-> exists n, yes n x = true) ->
    (forall x, ~ P x <-> exists n, no n x = true) ->
    LogDec -> inhabited BoolDec.
  Proof.
    intros Hy Hn L.
    assert (T : forall x, exists n, yes n x || no n x = true).
    { intros x. destruct (L x) as [H|N].
      - apply Hy in H. destruct H as (n & H). exists n. rewrite H. reflexivity.
      - apply Hn in N. destruct N as (n & H). exists n. rewrite H. apply orb_true_r. }
    constructor. exists (fun x => yes (proj1_sig (search _ (T x))) x). intros x.
    destruct (search _ (T x)) as (n & E). cbn [proj1_sig]. split.
    - intros H. apply Hy. exists n. exact H.
    - intros H. destruct (yes n x) eqn:Y; [reflexivity|]. cbn in E.
      exfalso. exact (proj2 (Hn x) (ex_intro _ n E) H).
  Qed.
End Levels.

(** ** MT93 *)
Record EPres (X : Type) (Dom : X -> Prop) : Type := {
  pv : list nat -> bool;
  pd : list nat -> X;
  psound : forall c, pv c = true -> Dom (pd c);
  pcover : forall x, Dom x -> exists c, pv c = true /\ pd c = x
}.
Arguments pv {X Dom}. Arguments pd {X Dom}. Arguments psound {X Dom}. Arguments pcover {X Dom}.

Definition Canonical {X Dom} (p : EPres X Dom) : Prop :=
  forall c c', pv p c = true -> pv p c' = true -> pd p c = pd p c' -> c = c'.

Section Presented.
  Variables (X : Type) (Dom : X -> Prop) (p : EPres X Dom) (P : X -> Prop).

  Definition Encoder : Type := forall x, Dom x -> { c | pv p c = true /\ pd p c = x }.
  Definition CodeDec : Type := { d : list nat -> bool | forall c, pv p c = true -> (d c = true <-> P (pd p c)) }.
  Definition DomDec : Type := { d : X -> bool | forall x, Dom x -> (d x = true <-> P x) }.

  (** ** MT94 *)
  Definition enc_decides (e : Encoder) (k : CodeDec) : forall x, Dom x -> {P x} + {~ P x}.
  Proof.
    destruct k as (d & H). intros x Dx. destruct (e x Dx) as (c & V & E). destruct (d c) eqn:B.
    - left. rewrite <- E. apply (H c V). exact B.
    - right. intros Px. rewrite <- E in Px. apply (H c V) in Px. rewrite B in Px. discriminate Px.
  Defined.

  Definition dom_decides_code (k : DomDec) : CodeDec.
  Proof.
    destruct k as (d & H). exists (fun c => d (pd p c)). intros c V. apply H. exact (psound p c V).
  Defined.

  Theorem code_log : inhabited CodeDec -> forall x, Dom x -> P x \/ ~ P x.
  Proof.
    intros [(d & H)] x Dx. destruct (pcover p x Dx) as (c & V & <-). destruct (d c) eqn:B.
    - left. apply (H c V). exact B.
    - right. intros Px. apply (H c V) in Px. rewrite B in Px. discriminate Px.
  Qed.

  Variables (eqx : X -> X -> bool) (Heq : forall a b, eqx a b = true <-> a = b).

  Definition cover_encoder : Encoder.
  Proof.
    intros x Dx.
    assert (T : exists n, pv p (code_of n) && eqx (pd p (code_of n)) x = true).
    { destruct (pcover p x Dx) as (c & V & E). destruct (code_surj c) as (n & Hn). exists n.
      rewrite Hn, V. apply Heq. exact E. }
    destruct (search _ T) as (n & H). apply andb_true_iff in H. destruct H as (V & E).
    exists (code_of n). split; [exact V|apply Heq; exact E].
  Defined.
End Presented.
Arguments CodeDec {X Dom}. Arguments Encoder {X Dom}.

(** ** MT95 *)
Section Translate.
  Variables (X : Type) (Dom : X -> Prop) (p1 p2 : EPres X Dom) (P : X -> Prop).

  Definition Translation : Type :=
    { t : list nat -> list nat | forall c, pv p1 c = true -> pv p2 (t c) = true /\ pd p2 (t c) = pd p1 c }.

  Definition transport_code (t : Translation) (k : CodeDec p2 P) : CodeDec p1 P.
  Proof.
    destruct t as (t & Ht), k as (d & H). exists (fun c => d (t c)). intros c V.
    destruct (Ht c V) as (V' & E). rewrite <- E. apply H. exact V'.
  Defined.

  Theorem prop_translation : forall c, pv p1 c = true -> exists c', pv p2 c' = true /\ pd p2 c' = pd p1 c.
  Proof. intros c V. exact (pcover p2 _ (psound p1 c V)). Qed.

  Variables (eqx : X -> X -> bool) (Heq : forall a b, eqx a b = true <-> a = b).

  Definition search_translation : Translation.
  Proof.
    exists (fun c => match bool_dec (pv p1 c) true with
                     | left V => proj1_sig (cover_encoder X Dom p2 eqx Heq _ (psound p1 c V))
                     | right _ => []
                     end).
    intros c V. destruct (bool_dec (pv p1 c) true) as [V'|N]; [|contradiction].
    destruct (cover_encoder X Dom p2 eqx Heq (pd p1 c) (psound p1 c V')) as (c' & H). exact H.
  Defined.
End Translate.

(** ** MT96, MT97 *)
Theorem uniform_all_lem : (forall Q : nat -> Prop, inhabited (BoolDec nat Q)) -> LEM.
Proof. intros H P. destruct (bool_log nat (fun _ => P) (H (fun _ => P)) 0); [left|right]; assumption. Qed.

Definition Halts (f : nat -> nat -> bool) (n : nat) : Prop := exists k, f n k = true.

Definition LPO : Prop := forall g : nat -> bool, (exists k, g k = true) \/ ~ exists k, g k = true.

Theorem uniform_halt_lpo : (forall f, inhabited (BoolDec nat (Halts f))) -> LPO.
Proof. intros H g. exact (bool_log nat _ (H (fun _ => g)) 0). Qed.

(** A function that answers correctly at one point is not a decider. *)
Theorem instance_not_decider :
  exists (d : nat -> bool) (P : nat -> Prop),
    (d 0 = true <-> P 0) /\ ~ forall n, d n = true <-> P n.
Proof.
  exists (fun _ => true), (fun n => n = 0). split; [split; reflexivity|].
  intros H. discriminate (proj1 (H 1) eq_refl).
Qed.

(** ** Bridges *)
Definition LegalT (U : Universe) (t : Ctx U * list (Impl U) * Env U) : Prop :=
  LegalI (fst (fst t)) (snd (fst t)) (snd t).

Definition rawrep_pres (U : Universe) (R : RawRep U) : EPres _ (LegalT U).
Proof.
  refine (Build_EPres _ (LegalT U) (rvalid R) (fun c => (rctx R c, rimpl R c, renv R c)) _ _).
  - intros c V. exact (r_sound R c V).
  - intros [[C cs] e] L. destruct (r_complete R C cs e L) as (r & V & E1 & E2 & E3).
    exists r. split; [exact V|]. rewrite E1, E2, E3. reflexivity.
Defined.

Definition decidable_booldec (U : Universe) (PS : ProfileSpace U) (SD : SecDef U) (pr : Pres U PS)
    (D : Code pr -> bool) (H : MTDecision.Decidable SD pr D) :
  BoolDec { x : Code pr | Valid pr x } (fun x => SafeCode SD (proj1_sig x)).
Proof. exists (fun x => D (proj1_sig x)). intros (x & V). exact (H x V). Defined.

(** ** MT99: abstract instances *)
Definition anyn (_ : nat) : Prop := True.

(** Unary and repeated-zero presentations of [nat]. *)
Definition unary : EPres nat anyn.
Proof.
  refine (Build_EPres nat anyn (fun c => Nat.eqb (length c) 1) (fun c => hd 0 c) (fun _ _ => Logic.I) _).
  intros x _. exists [x]. split; reflexivity.
Defined.

Definition repeated : EPres nat anyn.
Proof.
  refine (Build_EPres nat anyn (fun _ => true) (fun c => length c) (fun _ _ => Logic.I) _).
  intros x _. exists (repeat 0 x). split; [reflexivity|apply repeat_length].
Defined.

Definition unary_to_repeated : Translation nat anyn unary repeated.
Proof. exists (fun c => repeat 0 (hd 0 c)). intros c _. split; [reflexivity|apply repeat_length]. Defined.

Definition repeated_to_unary : Translation nat anyn repeated unary.
Proof. exists (fun c => [length c]). intros c _. split; reflexivity. Defined.

Theorem repeated_not_canonical : Canonical unary /\ ~ Canonical repeated.
Proof.
  split.
  - intros [|a [|]] [|b [|]] V V' E; cbn in *; try discriminate. subst. reflexivity.
  - intros H. discriminate (H [0] [1] eq_refl eq_refl eq_refl).
Qed.

Definition even_dec : BoolDec nat (fun n => exists k, n = 2 * k).
Proof.
  exists Nat.even. intros n. split.
  - intros H. apply Nat.even_spec in H. exact H.
  - intros H. apply Nat.even_spec. exact H.
Defined.

Definition even_repeated : CodeDec repeated (fun n => exists k, n = 2 * k).
Proof. apply dom_decides_code. destruct even_dec as (d & H). exists d. intros x _. apply H. Defined.

Definition even_unary : CodeDec unary (fun n => exists k, n = 2 * k) :=
  transport_code nat anyn unary repeated _ unary_to_repeated even_repeated.

Theorem even_unary_runs : proj1_sig even_unary [8] = true /\ proj1_sig even_unary [7] = false.
Proof. split; vm_compute; reflexivity. Qed.

(** A semantic presentation whose predicate has no decider uniformly in
    [f]: the codes are effective, the predicate is only semi-decidable. *)
Theorem halt_sem (f : nat -> nat -> bool) :
  (forall c, pv unary c = true -> (Halts f (pd unary c) <-> exists k, f (hd 0 c) k = true)) /\
  ((forall g, inhabited (BoolDec nat (Halts g))) -> LPO).
Proof. split; [intros c _; reflexivity|exact uniform_halt_lpo]. Qed.
