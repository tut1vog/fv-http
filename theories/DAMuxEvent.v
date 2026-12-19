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
    - [msafe_unit]: [MSafe] gives [MSafeUnit] (no premise);
    - [unit_misclaim]: not conversely, a receive may claim the wrong
      stream (the shape of SD71's misrouting reader);
    - [unit_split]: not even with honest claims: one stream delivered as
      two requests on disjoint units;
    - [msafe_decompose]: on nonempty receives, [MSafe] is exactly
      [MSafeUnit] + [Honest] (each receive's units come from the send it
      claims) + [TokLinear] (no token claimed twice); nonemptiness is used
      only from right to left, to tie the send of [MSafeUnit] to the claim.
    - [msafe_three]: with no premise, [MSafe] is [Issued] + [Honest] +
      [TokLinear].
    - [msafe_rename]: [MSafe] is preserved by renaming units through any
      map with a left inverse.  This shows that the definition uses no
      order or naming of units; it does not by itself show that every
      interleaving an execution may produce leaves the verdict unchanged
      (that is a statement about executions, ES).

    DA46-DA47 (observation): two histories with the same skeleton
    ([SameClaims]: same sends, same production, same list of claimed
    tokens) differ only in what is observed as consumed.
    - [same_issued], [same_toklinear]: the skeleton decides [Issued] and
      [TokLinear];
    - [obs_exact]: so [MSafe E <-> MSafe E' /\ Honest E] whenever [E'] is
      honest: an observation gives the verdict of an honest reference
      observation exactly when it is itself honest;
    - [obs_honest_iff]: two honest observations give the same verdict,
      whatever their footprints;
    - [obs_shrink]: a smaller observation of an honest one is honest
      (preservation, one direction); [obs_grow]: a larger observation of
      a safe one is safe exactly when it is honest (reflection needs an
      ownership guarantee); [obs_shrink_not_reflect]: it can fail;
    - [obs_agree_iff] (DA50 correction): the verdicts agree exactly when
      [MSafe E' -> Honest E]; [Honest E] is sufficient, not necessary.

    DA54 (issued tokens).  [WithSends l E] replaces the issued tokens.
    - [sends_mono]: more issued tokens preserve [MSafe];
    - [sends_exact]: fewer tokens keep it exactly when every claimed token
      is still issued;
    - [sends_reflect]: if every producing token is issued ([Productive])
      and no receive is empty, the issued set does not matter: [Issued]
      follows from [Honest] ([productive_issued]). *)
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

  Definition Issued (E : mhist) : Prop := forall j s c, Claims E j s c -> In s (msends E).
  Definition SameClaims (E E' : mhist) : Prop :=
    msends E = msends E' /\ (forall t, mprod E t = mprod E' t) /\ map fst (mrecvs E) = map fst (mrecvs E').

  Definition Rename (g : T -> T) (E : mhist) : mhist :=
    MHist (msends E) (fun t => mprod E (g t)) (map (fun x => (fst x, fun t => snd x (g t))) (mrecvs E)).

  (** ** DA33 *)
  Theorem claim_from_unit E j s c t s' : MSafe E -> Claims E j s c -> c t -> MSent E s' t -> s' = s.
  Proof. intros S C Ct M. destruct (S j s c C) as (_ & U & _). unfold MSent in *. rewrite (U t Ct) in M. congruence. Qed.

  (** ** DA35 *)
  Theorem msafe_unit E : MSafe E -> MSafeUnit E.
  Proof.
    intros S. split.
    - intros j s c C. destruct (S j s c C) as (I & U & _). exists s. auto.
    - intros j k s s' c c' t C C' Ct Ct'. destruct (S j s c C) as (_ & U & L). destruct (S k s' c' C') as (_ & U' & _).
      pose proof (U t Ct) as A. pose proof (U' t Ct') as B. unfold MSent in A, B. rewrite A in B. injection B as ->.
      symmetry. exact (L k c' C').
  Qed.

  Theorem msafe_decompose E : MNonEmpty E -> (MSafe E <-> MSafeUnit E /\ Honest E /\ TokLinear E).
  Proof.
    intros N. split.
    - intros S. split; [exact (msafe_unit E S)|]. split.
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

  Theorem msafe_three E : MSafe E <-> Issued E /\ Honest E /\ TokLinear E.
  Proof.
    split.
    - intros S. split; [intros j s c C; exact (proj1 (S j s c C))|]. split.
      + intros j s c t C Ct. exact (proj1 (proj2 (S j s c C)) t Ct).
      + intros j k s c c' C C'. symmetry. exact (proj2 (proj2 (S j s c C)) k c' C').
    - intros (I & H & L) j s c C. split; [exact (I j s c C)|]. split; [intros t Ct; exact (H j s c t C Ct)|].
      intros k c' C'. exact (L k j s c' c C' C).
  Qed.

  Lemma same_claims E E' j s c : SameClaims E E' -> Claims E j s c -> exists c', Claims E' j s c'.
  Proof.
    intros (_ & _ & M) C. unfold Claims in *. assert (X : nth_error (map fst (mrecvs E)) j = Some s) by (rewrite nth_error_map, C; reflexivity).
    rewrite M, nth_error_map in X. destruct (nth_error (mrecvs E') j) as [[s' c']|]; cbn in X; [injection X as ->; eauto|discriminate].
  Qed.

  Lemma same_sym E E' : SameClaims E E' -> SameClaims E' E.
  Proof. intros (A & B & C). split; [auto|split; [intros t; symmetry; apply B|auto]]. Qed.

  Theorem same_issued E E' : SameClaims E E' -> Issued E -> Issued E'.
  Proof.
    intros Q I j s c C. destruct (same_claims E' E j s c (same_sym E E' Q) C) as (c0 & C0).
    destruct Q as (A & _). rewrite <- A. exact (I j s c0 C0).
  Qed.

  Theorem same_toklinear E E' : SameClaims E E' -> TokLinear E -> TokLinear E'.
  Proof.
    intros Q L j k s c c' C C'. destruct (same_claims E' E j s c (same_sym E E' Q) C) as (c0 & C0).
    destruct (same_claims E' E k s c' (same_sym E E' Q) C') as (c1 & C1). exact (L j k s c0 c1 C0 C1).
  Qed.

  Theorem obs_exact E E' : SameClaims E E' -> Honest E' -> (MSafe E <-> MSafe E' /\ Honest E).
  Proof.
    intros Q H'. rewrite !msafe_three. split.
    - intros (I & H & L). split; [split; [exact (same_issued E E' Q I)|split; [exact H'|exact (same_toklinear E E' Q L)]]|exact H].
    - intros ((I & _ & L) & H). split; [exact (same_issued E' E (same_sym E E' Q) I)|].
      split; [exact H|exact (same_toklinear E' E (same_sym E E' Q) L)].
  Qed.

  Theorem obs_honest_iff E E' : SameClaims E E' -> Honest E -> Honest E' -> (MSafe E <-> MSafe E').
  Proof. intros Q H H'. rewrite (obs_exact E E' Q H'). tauto. Qed.

  Theorem obs_shrink E E' : SameClaims E E' ->
    (forall j s c c' t, Claims E j s c -> Claims E' j s c' -> c t -> c' t) -> Honest E' -> Honest E.
  Proof.
    intros Q Sub H' j s c t C Ct. destruct (same_claims E E' j s c Q C) as (c' & C').
    destruct Q as (_ & P & _). unfold MSent. rewrite P. exact (H' j s c' t C' (Sub j s c c' t C C' Ct)).
  Qed.

  (** DA50 correction: [obs_exact] gives agreement of the two verdicts
      exactly when the reference verdict implies honesty; [Honest E] is
      sufficient, and necessary only where [E'] is safe. *)
  Theorem obs_agree_iff E E' : SameClaims E E' -> Honest E' -> ((MSafe E <-> MSafe E') <-> (MSafe E' -> Honest E)).
  Proof. intros Q H'. rewrite (obs_exact E E' Q H'). tauto. Qed.

  (** Reflection along a larger observation needs the larger one honest. *)
  Theorem obs_grow E E' : SameClaims E E' -> MSafe E -> (MSafe E' <-> Honest E').
  Proof.
    intros Q S. rewrite (obs_exact E' E (same_sym E E' Q) (proj1 (proj2 (proj1 (msafe_three E) S)))). tauto.
  Qed.

  (** ** DA54 (generic): the set of issued tokens *)
  Definition WithSends (l : list nat) (E : mhist) : mhist := MHist l (mprod E) (mrecvs E).
  Definition Productive (l : list nat) (E : mhist) : Prop := forall s t, mprod E t = Some s -> In s l.

  Theorem sends_mono l l' E : incl l l' -> MSafe (WithSends l E) -> MSafe (WithSends l' E).
  Proof. intros Il S j s c C. destruct (S j s c C) as (I & R). split; [exact (Il s I)|exact R]. Qed.

  Theorem sends_exact l l' E : incl l l' ->
    (MSafe (WithSends l E) <-> MSafe (WithSends l' E) /\ forall j s c, Claims E j s c -> In s l).
  Proof.
    intros Il. split.
    - intros S. split; [exact (sends_mono l l' E Il S)|]. intros j s c C. exact (proj1 (S j s c C)).
    - intros (S & I) j s c C. destruct (S j s c C) as (_ & R). split; [exact (I j s c C)|exact R].
  Qed.

  Theorem productive_issued l E : Productive l E -> Honest E -> MNonEmpty E -> Issued (WithSends l E).
  Proof. intros P H N j s c C. destruct (N j s c C) as (t & Ct). exact (P s t (H j s c t C Ct)). Qed.

  Theorem sends_reflect l l' E : incl l l' -> Productive l E -> MNonEmpty E ->
    (MSafe (WithSends l E) <-> MSafe (WithSends l' E)).
  Proof.
    intros Il P N. rewrite (sends_exact l l' E Il). split; [tauto|]. intros S. split; [exact S|].
    apply (productive_issued l E P); [|exact N]. intros j s c t C Ct. exact (proj1 (proj2 (S j s c C)) t Ct).
  Qed.
End Mux.

Arguments MHist {T}. Arguments msends {T}. Arguments mprod {T}. Arguments mrecvs {T}.
Arguments MSent {T}. Arguments Claims {T}. Arguments MSafe {T}. Arguments MSafeUnit {T}.
Arguments MNonEmpty {T}. Arguments Honest {T}. Arguments TokLinear {T}. Arguments Rename {T}.
Arguments Issued {T}. Arguments SameClaims {T}. Arguments WithSends {T}. Arguments Productive {T}.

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

(** Shrinking an observation does not reflect safety. *)
Theorem obs_shrink_not_reflect :
  exists E E' : mhist nat, SameClaims E E' /\ (forall j s c c' t, Claims E j s c -> Claims E' j s c' -> c t -> c' t) /\
    MSafe E /\ ~ MSafe E'.
Proof.
  exists (MHist [0; 1] prod2 [(0, fun _ => False)]), (MHist [0; 1] prod2 [(0, fun t => t = 1)]).
  split; [split; [reflexivity|split; [reflexivity|reflexivity]]|]. split; [intros j s c c' t C _ Ct; claims_inv C; destruct Ct|]. split.
  - intros j s c C. claims_inv C. split; [left; reflexivity|]. split; [intros t Ct; destruct Ct|].
    intros k c' C'. destruct k as [|[|k]]; [reflexivity|discriminate C'|destruct k; discriminate C'].
  - intros S. destruct (S 0 0 (fun t => t = 1) eq_refl) as (_ & U & _). specialize (U 1 eq_refl). discriminate U.
Qed.
