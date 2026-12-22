(** * JD21–JD28 (file JDLift): from execution-level to system-level sufficiency

    A system is a set [U] of executions; its abstract counterpart is a set
    [S] of observations.  The question is existential ([JDSystem.Can]):
    does some execution of the system violate the target?  MT84
    ([MTSystem.transfer_all_iff], [exact_all_iff]) states the universal
    (safety) form for every abstract predicate at once; here one target,
    one predicate [QO] that agrees with [Q] on [W] ([HQ]).

    - JD22, the levels.  [BehEq] (the abstract system is the image),
      [PropEq] (the existential answers agree), and the two one-way
      guarantees: [Catches] (every real violation shows up, so "no
      abstract violation" is right) and [Grounded] (every abstract
      violation is backed by a real one, so "violation" is right).
      [beheq_propeq], [propeq_iff]: [PropEq] is exactly both; [levels_strict]:
      on D1, none of the converses holds.
    - JD23 [weakest]: for an over-approximation the necessary and
      sufficient condition is [Grounded]; [JDSystem.bad_real]'s pointwise
      condition is sufficient ([pointwise_grounded]) and not necessary
      ([pointwise_not_needed]).
    - JD24, JD25: [over_catches] (an over-approximation catches),
      [under_grounded] (an under-approximation realizes); the converses
      fail ([levels_strict]).
    - JD26 [two_sided]: with a lower bound [L] and an upper bound [H] of the
      image, a violation in [L] is real, no violation in [H] means none, and
      when [L] and [H] agree on the question both answers are exact.
    - JD27, finite and effectively finite.  [Listed]: a list of exactly
      the executions exists.  [covered_dec]: a decidable system with a
      covering list has a decidable answer.  [listed_iff_lem]: the system
      [dup P] (agree, and split4 if [P]) has a listing exactly when [P] is
      decided; [nn_listed]: it is never not listed; [can_dup]: its answer
      is [P] for either target ([can_dup_end]).  So [finite_not_decidable]:
      deciding either answer on every system that is not unlisted decides
      every proposition.  JD-F12: [explicit_dec] (an explicit list gives an
      algorithm) and [listed_decides] (a proof that a list exists gives the
      answer as a proposition, not an algorithm).
    - JD28 [can_search]: on an enumerated system a violation, once known
      to exist, is found by search; the negative answer is what needs LPO
      ([JDSystem.can_lpo]).

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia ConstructiveEpsilon.
From FvHttp Require Import MTSufficiency MTSystem JDDomain JDSystem.
Import ListNotations.

Section Levels.
  Variables (T O : Type) (W : T -> Prop) (alpha : T -> O) (Q : T -> Prop) (QO : O -> Prop).
  Hypothesis HQ : forall x, W x -> (Q x <-> QO (alpha x)).
  Variable U : T -> Prop.
  Hypothesis HU : forall x, U x -> W x.

  Definition BehEq (S : O -> Prop) : Prop := forall o, S o <-> image alpha U o.
  Definition PropEq (S : O -> Prop) : Prop := Can Q U <-> Can QO S.
  Definition Catches (S : O -> Prop) : Prop := Can Q U -> Can QO S.
  Definition Grounded (S : O -> Prop) : Prop := Can QO S -> Can Q U.

  Theorem propeq_iff S : PropEq S <-> Catches S /\ Grounded S.
  Proof. unfold PropEq, Catches, Grounded. tauto. Qed.

  Theorem catches_safe S : Catches S -> ~ Can QO S -> ~ Can Q U.
  Proof. intros C N X. exact (N (C X)). Qed.

  Theorem over_catches S : (forall x, U x -> S (alpha x)) -> Catches S.
  Proof. intros H (x & Ux & Qx). exists (alpha x). split; [exact (H x Ux)|apply HQ; auto]. Qed.

  Theorem under_grounded S : (forall o, S o -> image alpha U o) -> Grounded S.
  Proof. intros H (o & So & Qo). destruct (H o So) as (x & Ux & <-). exists x. split; [exact Ux|apply HQ; auto]. Qed.

  Theorem beheq_propeq S : BehEq S -> PropEq S.
  Proof.
    intros E. apply propeq_iff. split; [apply over_catches; intros x Ux; apply E; exists x; auto|].
    apply under_grounded. intros o So. apply E, So.
  Qed.

  (** JD23: for an over-approximation, [Grounded] is the condition. *)
  Theorem weakest S : (forall x, U x -> S (alpha x)) -> (PropEq S <-> Grounded S).
  Proof. intros H. rewrite propeq_iff. pose proof (over_catches S H). tauto. Qed.

  Theorem pointwise_grounded S : (forall o, S o -> QO o -> image alpha U o) -> Grounded S.
  Proof. intros H (o & So & Qo). destruct (H o So Qo) as (x & Ux & <-). exists x. split; [exact Ux|apply HQ; auto]. Qed.

  (** JD26 *)
  Theorem two_sided (L H : O -> Prop) :
    (forall o, L o -> image alpha U o) -> (forall x, U x -> H (alpha x)) ->
    (Can QO L -> Can Q U) /\ (~ Can QO H -> ~ Can Q U) /\
    ((Can QO L <-> Can QO H) -> PropEq L /\ PropEq H).
  Proof.
    intros Hl Hh. pose proof (under_grounded L Hl) as RL. pose proof (over_catches H Hh) as CH.
    split; [exact RL|]. split; [exact (catches_safe H CH)|]. intros E. unfold PropEq. split; split; intros X.
    - apply E, CH, X.
    - exact (RL X).
    - exact (CH X).
    - apply RL, E, X.
  Qed.
End Levels.


(** ** On D1: the levels are strict *)
Definition idx (e : exec) : exec := e.
Definition s_of (l : list exec) : exec -> Prop := fun e => In e l.

Lemma img_id (U : exec -> Prop) o : image idx U o <-> U o.
Proof. split; [intros (x & Ux & <-); exact Ux|intros Uo; exists o; auto]. Qed.

Theorem levels_strict :
  (* an over-approximation that catches and does not realize *)
  (Catches exec exec QCross QCross (s_of [agree]) (s_of [agree; split4]) /\
   ~ Grounded exec exec QCross QCross (s_of [agree]) (s_of [agree; split4])) /\
  (* an under-approximation that realizes and does not catch *)
  (Grounded exec exec QCross QCross (s_of [agree; split4]) (s_of [agree]) /\
   ~ Catches exec exec QCross QCross (s_of [agree; split4]) (s_of [agree])) /\
  (* the answers agree, the systems differ *)
  (PropEq exec exec QCross QCross (s_of [split4]) (s_of [split4; skip2]) /\
   ~ BehEq exec exec idx (s_of [split4]) (s_of [split4; skip2])).
Proof.
  destruct agree_free as (Na & _). destruct split_both as (Ys & _). destruct cross_not_end as (_ & Yk & _).
  assert (Can QCross (s_of [agree; split4])) by (exists split4; split; [right; left; reflexivity|exact Ys]).
  assert (~ Can QCross (s_of [agree])) by (intros (e & [<-|[]] & X); exact (Na X)).
  split; [split|split; [split|split]].
  - intros C. contradiction.
  - intros R. exact (H0 (R H)).
  - intros _. exact H.
  - intros C. exact (H0 (C H)).
  - split; intros _; exists split4; split; first [left; reflexivity|exact Ys].
  - intros E. destruct (proj1 (E skip2) (or_intror (or_introl eq_refl))) as (x & [<-|[]] & X). discriminate X.
Qed.

(** JD-F08: [JDSystem.bad_real]'s condition is not needed. *)
Theorem pointwise_not_needed :
  (forall x, s_of [split4] x -> s_of [split4; skip2] (idx x)) /\
  PropEq exec exec QCross QCross (s_of [split4]) (s_of [split4; skip2]) /\
  ~ (forall o, s_of [split4; skip2] o -> QCross o -> image idx (s_of [split4]) o).
Proof.
  destruct (levels_strict) as (_ & _ & P & _). destruct cross_not_end as (_ & Yk & _).
  split; [intros x [<-|[]]; left; reflexivity|]. split; [exact P|].
  intros H. destruct (H skip2 (or_intror (or_introl eq_refl)) Yk) as (x & [<-|[]] & X). discriminate X.
Qed.

(** ** JD27: finite and effectively finite *)
Definition Listed {T} (U : T -> Prop) : Prop := exists l, forall x, U x <-> In x l.

Theorem covered_dec {T} (U Q : T -> Prop) (l : list T) :
  (forall x, U x -> In x l) -> (forall x, {U x} + {~ U x}) -> (forall x, {Q x} + {~ Q x}) -> {Can Q U} + {~ Can Q U}.
Proof.
  intros Cv DU DQ. destruct (existsb (fun x => if DU x then if DQ x then true else false else false) l) eqn:E.
  - left. apply existsb_exists in E as (x & _ & X). exists x. destruct (DU x), (DQ x); try discriminate; auto.
  - right. intros (x & Ux & Qx). enough (existsb (fun x => if DU x then if DQ x then true else false else false) l = true) by congruence.
    apply existsb_exists. exists x. split; [exact (Cv x Ux)|]. destruct (DU x), (DQ x); tauto.
Qed.

Definition dup (P : Prop) : exec -> Prop := fun e => e = agree \/ (e = split4 /\ P).

Lemma nat2_eq_dec : forall x y : nat * nat, {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Qed.
Lemma triple_eq_dec : forall x y : nat * nat * nat, {x = y} + {x <> y}.
Proof. decide equality; [apply Nat.eq_dec|apply nat2_eq_dec]. Qed.
Lemma exec_eq_dec : forall x y : exec, {x = y} + {x <> y}.
Proof. intros [w r] [w' r']. destruct (list_eq_dec nat2_eq_dec w w'), (list_eq_dec triple_eq_dec r r'); subst; [left; reflexivity|right; congruence ..]. Qed.

Theorem can_dup P : Can QCross (dup P) <-> P.
Proof.
  destruct agree_free as (Na & _). destruct split_both as (Ys & _). split.
  - intros (e & [->|(-> & p)] & X); [contradiction|exact p].
  - intros p. exists split4. split; [right; split; [reflexivity|exact p]|exact Ys].
Qed.

Theorem listed_iff_lem P : Listed (dup P) <-> P \/ ~ P.
Proof.
  split.
  - intros (l & E). destruct (in_dec exec_eq_dec split4 l) as [I|N].
    + left. destruct (proj2 (E split4) I) as [X|(_ & p)]; [discriminate X|exact p].
    + right. intros p. apply N, E. right. split; [reflexivity|exact p].
  - intros [p|n].
    + exists [agree; split4]. intros e. split; [intros [->|(-> & _)]; cbn; auto|intros [<-|[<-|[]]]; [left; reflexivity|right; split; [reflexivity|exact p]]].
    + exists [agree]. intros e. split; [intros [->|(-> & p)]; [left; reflexivity|contradiction]|intros [<-|[]]; left; reflexivity].
Qed.

Theorem nn_listed P : ~ ~ Listed (dup P).
Proof. intros N. apply N, listed_iff_lem. right. intros p. apply N, listed_iff_lem. left. exact p. Qed.

Theorem dup_legal P e : dup P e -> Legal e.
Proof. destruct ex_legal as (La & _ & Ls & _). intros [->|(-> & _)]; assumption. Qed.

Theorem can_dup_end P : Can QEnd (dup P) <-> P.
Proof.
  destruct agree_free as (_ & Na). destruct split_both as (_ & Ys). split.
  - intros (e & [->|(-> & p)] & X); [contradiction|exact p].
  - intros p. exists split4. split; [right; split; [reflexivity|exact p]|exact Ys].
Qed.

(** JD-F12: four readings of "finite".  (1) an explicit list ([ExactL], a
    value), (2) a proof that a list exists ([Listed]), (3) the double
    negation of (2), (4) a covering list with decidable membership
    ([covered_dec]).  (1) gives an algorithm ([explicit_dec]); (2) gives
    the answer as a proposition, [Can \/ ~ Can] ([listed_decides]), without
    an algorithm; (3) gives nothing uniform, for either target
    ([finite_not_decidable]). *)
Definition ExactL {T} (U : T -> Prop) : Type := { l : list T | forall x, U x <-> In x l }.

Theorem explicit_dec {T} (U Q : T -> Prop) : ExactL U -> (forall x, {Q x} + {~ Q x}) -> {Can Q U} + {~ Can Q U}.
Proof.
  intros (l & E) DQ. destruct (existsb (fun x => if DQ x then true else false) l) eqn:B.
  - left. apply existsb_exists in B as (x & I & X). exists x. split; [apply E, I|destruct (DQ x); [assumption|discriminate]].
  - right. intros (x & Ux & Qx). enough (existsb (fun x => if DQ x then true else false) l = true) by congruence.
    apply existsb_exists. exists x. split; [apply E, Ux|destruct (DQ x); tauto].
Qed.

Theorem listed_decides {T} (U Q : T -> Prop) : Listed U -> (forall x, {Q x} + {~ Q x}) -> Can Q U \/ ~ Can Q U.
Proof. intros (l & E) DQ. destruct (explicit_dec U Q (exist _ l E) DQ); tauto. Qed.

Theorem finite_not_decidable (Q : exec -> Prop) : Q = QCross \/ Q = QEnd ->
  (forall U : exec -> Prop, (forall e, U e -> Legal e) -> ~ ~ Listed U -> Can Q U \/ ~ Can Q U) -> forall P : Prop, P \/ ~ P.
Proof.
  intros HQ D P. assert (C : Can Q (dup P) <-> P) by (destruct HQ as [-> | ->]; [apply can_dup|apply can_dup_end]).
  destruct (D (dup P) (dup_legal P) (nn_listed P)) as [Y|N]; [left; apply C, Y|right; intros p; apply N, C, p].
Qed.

(** ** JD28: search on an enumerated system *)
Theorem can_search (Q : exec -> Prop) (U : nat -> exec) :
  (forall e, {Q e} + {~ Q e}) -> (exists n, Q (U n)) -> {n | Q (U n)}.
Proof. intros D E. apply constructive_indefinite_ground_description_nat; [intros n; apply D|exact E]. Qed.

Corollary cross_search (U : nat -> exec) : (exists n, QCross (U n)) -> {n | QCross (U n)}.
Proof. apply can_search, qcross_dec. Qed.
Corollary end_search (U : nat -> exec) : (exists n, QEnd (U n)) -> {n | QEnd (U n)}.
Proof. apply can_search, qend_dec. Qed.
