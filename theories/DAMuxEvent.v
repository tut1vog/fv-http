(** * DA33-DA35 (file DAMuxEvent): an event representation for multiplexed hops

    DA14's [hist] identifies a receive with its send by position: a
    receive must begin with the first unit of that send.  In a
    multiplexed protocol a request is identified by a stream, and the
    stream is not a unit: nothing makes the first frame or byte of the
    stream part of what the reader consumed.  This file represents that
    directly, with no FvHttp definition (checked by
    [scripts/da-indep.py]).

    - Units are of an arbitrary type [T]; nothing orders them, compares
      them with a global order, or decides their equality.
    - [mhist]: [msends] the send tokens (stream ids) that were issued;
      [mprod t] the send that produced unit [t] (if any); [mrecvs] the
      receives, each a claimed token and the set of units it consumed
      (a set: no order inside a receive, none across receives).
    - [MSafe] (token principles): every receive claims an issued token,
      consumes only units produced under it, and no token is claimed by
      two receives.
    - [MSafeUnit] (unit principles, no tokens): every receive consumes
      units of one issued send, and no unit is consumed twice.

    DA33, identity vs units.
    - [id_not_from_units]: the claimed token is not recoverable from
      the consumed units: same production, same consumption, different
      claims, different verdict.
    - [claim_from_unit]: under [MSafe] the claim is recoverable from any
      consumed unit (it is that unit's producer); this is the condition
      under which the two coincide.

    DA35, token vs unit principles.
    - [msafe_unit]: [MSafe] gives [MSafeUnit] when receives are nonempty;
    - [unit_misclaim]: not conversely, a receive may claim the wrong
      stream (the shape of SD71's misrouting reader);
    - [unit_split]: not even with honest claims: one stream delivered as
      two requests on disjoint units;
    - [msafe_decompose]: on nonempty receives, [MSafe] is exactly
      [MSafeUnit] + [Honest] (each receive's units come from the send it
      claims) + [TokLinear] (no token claimed twice).
    - [msafe_rename]: [MSafe] is invariant under any bijective renaming
      of units, so no global order of units is presupposed. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.

Section Mux.
  Variable T : Type.

  Record mhist := MHist { msends : list nat; mprod : T -> option nat; mrecvs : list (nat * (T -> Prop)) }.

  Definition MSent (E : mhist) (s : nat) (t : T) : Prop := mprod E t = Some s.
  Definition Claims (E : mhist) (j s : nat) (c : T -> Prop) : Prop := nth_error (mrecvs E) j = Some (s, c).

  Definition MSafe (E : mhist) : Prop :=
    forall j s c, Claims E j s c -> In s (msends E) /\ (forall t, c t -> MSent E s t) /\
      forall k c', Claims E k s c' -> k = j.

  Definition MSafeUnit (E : mhist) : Prop :=
    (forall j s c, Claims E j s c -> exists s0, In s0 (msends E) /\ forall t, c t -> MSent E s0 t) /\
    (forall j k s s' c c' t, Claims E j s c -> Claims E k s' c' -> c t -> c' t -> j = k).

  Definition MNonEmpty (E : mhist) : Prop := forall j s c, Claims E j s c -> exists t, c t.
  Definition Honest (E : mhist) : Prop := forall j s c t, Claims E j s c -> c t -> MSent E s t.
  Definition TokLinear (E : mhist) : Prop := forall j k s c c', Claims E j s c -> Claims E k s c' -> j = k.

  Definition Rename (g : T -> T) (E : mhist) : mhist :=
    MHist (msends E) (fun t => mprod E (g t)) (map (fun x => (fst x, fun t => snd x (g t))) (mrecvs E)).

  (** ** DA33 *)
  Theorem claim_from_unit E j s c t s' : MSafe E -> Claims E j s c -> c t -> MSent E s' t -> s' = s.
  Proof. intros S C Ct M. destruct (S j s c C) as (_ & U & _). unfold MSent in *. rewrite (U t Ct) in M. congruence. Qed.

  (** ** DA35 *)
  Theorem msafe_unit E : MNonEmpty E -> MSafe E -> MSafeUnit E.
  Proof.
    intros N S. split.
    - intros j s c C. destruct (S j s c C) as (I & U & _). exists s. auto.
    - intros j k s s' c c' t C C' Ct Ct'. destruct (S j s c C) as (_ & U & L). destruct (S k s' c' C') as (_ & U' & _).
      pose proof (U t Ct) as A. pose proof (U' t Ct') as B. unfold MSent in A, B. rewrite A in B. injection B as ->.
      symmetry. exact (L k c' C').
  Qed.

  Theorem msafe_decompose E : MNonEmpty E -> (MSafe E <-> MSafeUnit E /\ Honest E /\ TokLinear E).
  Proof.
    intros N. split.
    - intros S. split; [exact (msafe_unit E N S)|]. split.
      + intros j s c t C Ct. destruct (S j s c C) as (_ & U & _). exact (U t Ct).
      + intros j k s c c' C C'. destruct (S j s c C) as (_ & _ & L). symmetry. exact (L k c' C').
    - intros ((A & _) & H & L) j s c C. destruct (A j s c C) as (s0 & I & U). destruct (N j s c C) as (t & Ct).
      pose proof (U t Ct) as X. pose proof (H j s c t C Ct) as Y. unfold MSent in X, Y. rewrite X in Y. injection Y as ->.
      split; [exact I|]. split; [intros t' Ct'; exact (H j s c t' C Ct')|]. intros k c' C'. exact (L k j s c' c C' C).
  Qed.

  Lemma claims_rename g E j s c : Claims (Rename g E) j s c <-> exists c0, Claims E j s c0 /\ c = fun t => c0 (g t).
  Proof.
    unfold Claims, Rename. cbn. rewrite nth_error_map. destruct (nth_error (mrecvs E) j) as [[s0 c0]|]; cbn.
    - split; [intros X; injection X as <- <-; eauto|intros (c1 & X & ->); injection X as <- <-; reflexivity].
    - split; [discriminate|intros (c1 & X & _); discriminate].
  Qed.

  Theorem msafe_rename (f g : T -> T) E : (forall t, g (f t) = t) -> MSafe E -> MSafe (Rename g E).
  Proof.
    intros B S j s c C. apply claims_rename in C as (c0 & C & ->). destruct (S j s c0 C) as (I & U & L).
    split; [exact I|]. split.
    - intros t Ct. exact (U (g t) Ct).
    - intros k c' C'. apply claims_rename in C' as (c1 & C' & _). exact (L k c1 C').
  Qed.

End Mux.

Arguments MHist {T}. Arguments msends {T}. Arguments mprod {T}. Arguments mrecvs {T}.
Arguments MSent {T}. Arguments Claims {T}. Arguments MSafe {T}. Arguments MSafeUnit {T}.
Arguments MNonEmpty {T}. Arguments Honest {T}. Arguments TokLinear {T}. Arguments Rename {T}.

(** ** Witnesses, units are numbers.  Unit 0 and 1 are produced by sends 0 and 1. *)
Definition prod2 (t : nat) : option nat := match t with 0 => Some 0 | 1 => Some 1 | _ => None end.
Definition prod00 (t : nat) : option nat := match t with 0 | 1 => Some 0 | _ => None end.

Ltac claims_inv C := unfold Claims in C; cbn in C;
  repeat (match type of C with nth_error _ ?j = _ => destruct j as [|j]; cbn in C end);
  try discriminate C; injection C as <- <-.

Theorem id_not_from_units :
  MSafe (MHist [0; 1] prod2 [(0, fun t => t = 0)]) /\ ~ MSafe (MHist [0; 1] prod2 [(1, fun t => t = 0)]).
Proof.
  split.
  - intros j s c C. claims_inv C. split; [left; reflexivity|]. split; [intros t ->; reflexivity|].
    intros k c' C'. destruct k as [|[|k]]; [reflexivity|discriminate C'|destruct k; discriminate C'].
  - intros S. destruct (S 0 1 (fun t => t = 0) eq_refl) as (_ & U & _). specialize (U 0 eq_refl). discriminate U.
Qed.

Theorem unit_misclaim : exists E : mhist nat, MSafeUnit E /\ MNonEmpty E /\ ~ MSafe E.
Proof.
  exists (MHist [0; 1] prod2 [(1, fun t => t = 0)]). split; [|split].
  - split.
    + intros j s c C. claims_inv C. exists 0. split; [left; reflexivity|]. intros t ->. reflexivity.
    + intros j k s s' c c' t C C' _ _. destruct j as [|[|j]], k as [|[|k]]; try reflexivity;
        unfold Claims in C, C'; cbn in C, C'; try discriminate; destruct j; destruct k; discriminate.
  - intros j s c C. claims_inv C. exists 0. reflexivity.
  - exact (proj2 id_not_from_units).
Qed.

Theorem unit_split : exists E : mhist nat, MSafeUnit E /\ Honest E /\ MNonEmpty E /\ ~ MSafe E.
Proof.
  exists (MHist [0] prod00 [(0, fun t => t = 0); (0, fun t => t = 1)]). split; [|split; [|split]].
  - split.
    + intros j s c C. destruct j as [|[|j]]; unfold Claims in C; cbn in C; [injection C as <- <-|injection C as <- <-|destruct j; discriminate];
        exists 0; (split; [left; reflexivity|intros t ->; reflexivity]).
    + intros j k s s' c c' t C C' Ct Ct'.
      destruct j as [|[|j]], k as [|[|k]]; unfold Claims in C, C'; cbn in C, C'; try reflexivity;
        try (destruct j; discriminate); try (destruct k; discriminate);
        injection C as <- <-; injection C' as <- <-; congruence.
  - intros j s c t C Ct. destruct j as [|[|j]]; unfold Claims in C; cbn in C; [injection C as <- <-|injection C as <- <-|destruct j; discriminate];
      subst; reflexivity.
  - intros j s c C. destruct j as [|[|j]]; unfold Claims in C; cbn in C; [injection C as <- <-|injection C as <- <-|destruct j; discriminate];
      eexists; reflexivity.
  - intros S. destruct (S 0 0 (fun t => t = 0) eq_refl) as (_ & _ & L). specialize (L 1 (fun t => t = 1) eq_refl). discriminate L.
Qed.
