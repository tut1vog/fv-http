(** * Observational equivalence and identifiability (AA05, AA06).

    For a deterministic reference semantics [f p x] (the observation of
    profile [p] on input [x]), two profiles are observationally equivalent
    when no input separates them.  This file proves:

    - [equiv_indistinguishable]: equivalent profiles are kept or removed
      together by every evidence list, so inference can at best identify
      the equivalence class of the true profile (AA05);
    - [not_invariant_undetermined]: a property that differs between two
      equivalent profiles is never decided by any evidence; hence a
      property is decidable from behaviour only if it is invariant under
      equivalence;
    - [identification_complete] (Theorem B, AA06): over a finite space, a
      separating probe set identifies the true profile up to equivalence,
      and [separating_exists] builds one whenever each pair of profiles is
      either equivalent or separated by some input (the distinguishability
      condition).  [Limits.v] has the matching negative result for
      unrestricted implementations (Theorem A). *)

From Stdlib Require Import List Bool.
From FvHttp Require Import Candidates.
Import ListNotations.

Section Equiv.

Variables P X O : Type.
Variable f : P -> X -> O.

(** The deterministic semantics as a relation. *)
Definition semf (p : P) (x : X) (o : O) : Prop := f p x = o.

Definition obs_equiv (p q : P) : Prop := forall x, f p x = f q x.

Lemma obs_equiv_refl p : obs_equiv p p.
Proof. intros x. reflexivity. Qed.

Lemma obs_equiv_sym p q : obs_equiv p q -> obs_equiv q p.
Proof. intros H x. symmetry. apply H. Qed.

Lemma obs_equiv_trans p q r : obs_equiv p q -> obs_equiv q r -> obs_equiv p r.
Proof. intros H1 H2 x. rewrite H1. apply H2. Qed.

(** ** AA05: indistinguishability *)

Theorem equiv_indistinguishable p q E :
  obs_equiv p q -> (Compatible semf E p <-> Compatible semf E q).
Proof.
  intros He. unfold Compatible, semf. rewrite !Forall_forall.
  split; intros Hc e Hin; specialize (Hc e Hin); rewrite <- Hc; [symmetry|]; apply He.
Qed.

Definition Invariant (S : P -> Prop) : Prop :=
  forall p q, obs_equiv p q -> (S p <-> S q).

(** A property that separates two equivalent profiles of the space is not
    decided by any evidence that either of them could have produced. *)
Theorem not_invariant_undetermined (H : P -> Prop) (S : P -> Prop) p q E :
  H p -> H q -> obs_equiv p q -> S p -> ~ S q ->
  Compatible semf E p -> ~ PropertyDetermined semf H E S.
Proof.
  intros Hp Hq He Sp Sq Hc Hd.
  apply Sq, (Hd p q); [split; auto|split; [exact Hq|apply (equiv_indistinguishable p q E He), Hc]|exact Sp].
Qed.

(** The evidence a probe set produces on a profile [t]. *)
Definition probe (t : P) (xs : list X) : evidence X O := map (fun x => (x, f t x)) xs.

Lemma probe_compatible t q xs :
  Compatible semf (probe t xs) q <-> forall x, In x xs -> f q x = f t x.
Proof.
  unfold Compatible, probe, semf. rewrite Forall_map, Forall_forall. tauto.
Qed.

(** The true profile always survives its own probes. *)
Lemma probe_self (H : P -> Prop) t xs : H t -> Cand semf H (probe t xs) t.
Proof. intros Ht. split; [exact Ht|]. apply probe_compatible. reflexivity. Qed.

(** ** AA06: identification over a finite space *)

(** [xs] separates the space [Hl]: profiles that agree on [xs] agree on
    every input. *)
Definition Separating (Hl : list P) (xs : list X) : Prop :=
  forall p q, In p Hl -> In q Hl -> (forall x, In x xs -> f p x = f q x) -> obs_equiv p q.

(** Theorem B, first half: probing the true profile with a separating set
    leaves exactly its equivalence class. *)
Theorem identification_complete Hl xs t :
  Separating Hl xs -> In t Hl ->
  forall q, Cand semf (fun r => In r Hl) (probe t xs) q <-> In q Hl /\ obs_equiv q t.
Proof.
  intros Hs Ht q. split.
  - intros [Hq Hc]. split; [exact Hq|]. apply (Hs q t Hq Ht). apply probe_compatible, Hc.
  - intros [Hq He]. split; [exact Hq|]. apply probe_compatible. intros x _. apply He.
Qed.

(** The distinguishability condition: each pair is equivalent or
    separated by a witness input. *)
Definition Distinguishable (Hl : list P) : Prop :=
  forall p q, In p Hl -> In q Hl -> obs_equiv p q \/ exists x, f p x <> f q x.

Lemma separating_one (a : P) (l : list P) :
  (forall q, In q l -> obs_equiv a q \/ exists x, f a x <> f q x) ->
  exists xs, forall q, In q l -> (forall x, In x xs -> f a x = f q x) -> obs_equiv a q.
Proof.
  induction l as [|b l IH]; intros Hd.
  - exists []. intros q [].
  - destruct IH as [xs Hxs]; [intros q Hq; apply Hd; right; exact Hq|].
    destruct (Hd b (or_introl eq_refl)) as [Hab|[x Hx]].
    + exists xs. intros q [<-|Hq] Hag; [exact Hab|apply Hxs; auto].
    + exists (x :: xs). intros q [<-|Hq] Hag.
      * exfalso. apply Hx, Hag. left. reflexivity.
      * apply Hxs; [exact Hq|]. intros y Hy. apply Hag. right. exact Hy.
Qed.

(** Theorem B, second half: a finite separating probe set exists. *)
Theorem separating_exists Hl : Distinguishable Hl -> exists xs, Separating Hl xs.
Proof.
  induction Hl as [|a l IH]; intros Hd.
  - exists []. intros p q [].
  - destruct IH as [xs0 H0].
    { intros p q Hp Hq. apply Hd; right; assumption. }
    destruct (separating_one a l) as [xs1 H1].
    { intros q Hq. apply Hd; [left; reflexivity|right; exact Hq]. }
    exists (xs1 ++ xs0). intros p q Hp Hq Hag.
    assert (Hag1 : forall x, In x xs1 -> f p x = f q x) by (intros x Hx; apply Hag, in_or_app; left; exact Hx).
    assert (Hag0 : forall x, In x xs0 -> f p x = f q x) by (intros x Hx; apply Hag, in_or_app; right; exact Hx).
    destruct Hp as [<-|Hp], Hq as [<-|Hq].
    + apply obs_equiv_refl.
    + apply H1; assumption.
    + apply obs_equiv_sym, H1; [exact Hp|]. intros x Hx. symmetry. apply Hag1, Hx.
    + apply H0; assumption.
Qed.

(** Theorem B in one statement: under distinguishability, finite evidence
    identifies every profile of the space up to equivalence. *)
Corollary finite_identification Hl :
  Distinguishable Hl ->
  exists xs, forall t, In t Hl ->
    forall q, Cand semf (fun r => In r Hl) (probe t xs) q <-> In q Hl /\ obs_equiv q t.
Proof.
  intros Hd. destruct (separating_exists Hl Hd) as [xs Hs].
  exists xs. intros t Ht. apply identification_complete; assumption.
Qed.

(** An invariant property is decided once the class is identified. *)
Theorem invariant_determined Hl xs t S :
  Separating Hl xs -> In t Hl -> Invariant S ->
  PropertyDetermined semf (fun r => In r Hl) (probe t xs) S.
Proof.
  intros Hs Ht Hi p q Hp Hq.
  apply (identification_complete Hl xs t Hs Ht) in Hp, Hq.
  apply Hi. apply (obs_equiv_trans p t q); [apply Hp|apply obs_equiv_sym, Hq].
Qed.

(** ** Parameters versus behaviour (AB07)

    A profile is a list of parameters; what can be inferred from outside
    is its behaviour.  [BehaviourDetermined]: every remaining candidate
    behaves the same on every input.  A parameter left open
    ([PropertyDetermined] failing for a parameter predicate) does not
    mean the behaviour is open: two profiles that differ in a parameter
    the semantics never reads are equivalent ([param_not_behaviour]).
    Every behavioural (equivalence-invariant) property is decided once the
    behaviour is ([behaviour_determined_invariant]). *)

Definition BehaviourDetermined (H : P -> Prop) (E : evidence X O) : Prop :=
  forall p q, Cand semf H E p -> Cand semf H E q -> obs_equiv p q.

Theorem behaviour_determined_invariant H E S :
  BehaviourDetermined H E -> Invariant S -> PropertyDetermined semf H E S.
Proof. intros Hb Hi p q Hp Hq. apply Hi, Hb; assumption. Qed.

(** ** Coarser observation, fewer distinctions *)

(** Observing through [g] after [f] can only merge classes. *)
Theorem coarser_equiv (O' : Type) (g : O -> O') p q :
  obs_equiv p q -> forall x, g (f p x) = g (f q x).
Proof. intros He x. rewrite He. reflexivity. Qed.

End Equiv.

Arguments semf {P X O} f p x o.
Arguments obs_equiv {P X O} f p q.
Arguments Invariant {P X O} f S.
Arguments probe {P X O} f t xs.
Arguments Separating {P X O} f Hl xs.
Arguments Distinguishable {P X O} f Hl.

(** Evidence seen through a finer observation is also evidence for a
    coarser one ([g] maps the finer observation to the coarser). *)
Lemma compat_coarsen {P X O O'} (f : P -> X -> O) (f' : P -> X -> O') (g : O -> O') :
  (forall p x, f' p x = g (f p x)) ->
  forall t q xs, Compatible (semf f) (probe f t xs) q -> Compatible (semf f') (probe f' t xs) q.
Proof.
  intros Hg t q xs Hc. apply probe_compatible. intros x Hx. rewrite !Hg. f_equal.
  exact (proj1 (probe_compatible _ _ _ f t q xs) Hc x Hx).
Qed.

Arguments BehaviourDetermined {P X O} f H E.

(** The two notions differ: a parameter the semantics ignores is never
    determined, while the behaviour is. *)
Theorem param_not_behaviour :
  let f := fun (_ : bool) (_ : unit) => tt in
  BehaviourDetermined f (fun _ => True) [] /\
  ~ PropertyDetermined (semf f) (fun _ => True) [] (fun p => p = true).
Proof.
  intros f. split.
  - intros p q _ _ x. reflexivity.
  - intros Hd. assert (Hp : Cand (semf f) (fun _ => True) [] true) by (split; [exact I|constructor]).
    assert (Hq : Cand (semf f) (fun _ => True) [] false) by (split; [exact I|constructor]).
    destruct (Hd true false Hp Hq) as [H1 _]. discriminate (H1 eq_refl).
Qed.
