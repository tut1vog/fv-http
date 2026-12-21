(** * P3-I core (P302-P305): stateful behavioural profiles

    Profile 3.0 (P3) describes an implementation by an abstract state
    machine instead of a single reader.  This file is protocol
    independent: an input event is an [In], an output event an [Out], and
    [cont : Out -> option In] says whether an output lets the
    implementation go on reading and, if so, from which input.  The HTTP
    instance (inputs are the bytes left on the connection, outputs the
    [Spec.outcome] of one read) is in [P3Embed].

    - P303 [SP]: the minimal stateful interface, a state type, a set of
      initial states and a transition relation [S x In x Out x S].  No
      field exposes the state to an observer.
    - P304 [CStep], [Live]: the labelled transition system of a profile,
      as an instance of [INVCore] (no new LTS is defined); a state is
      live when a run that keeps reading reaches it.
    - P305 [Run], [Obs]: the finite trace semantics.  A run reads from the
      input, emits an output and, while [cont] allows, reads again from
      the input [cont] gives; it ends at the first output [cont] refuses.
      [Obs P x os] is the observation of [P] on [x]: the outputs of one
      run from an initial state.  [Obs1] is the first output only.
      [obs_nonempty], [run_live_step]: no empty observation; every state
      a run reads in is live.  [SRun], [SObs]: the observation of a
      component whose inputs its environment supplies (an encoder, a
      writer), one output per input; [of_rel_sobs]: for a stateless
      profile it is [Forall2] of the relation.
    - P302 [of_rel]: the stateless profile of a reader relation (one
      state).  [HistIndep]: all live states read the same relation;
      [histindep_obs]: a history-independent profile is observationally
      the stateless profile of that relation (a sufficient condition).
      [ResidualClosed]: what follows a continuing output is an
      observation on its own; [of_rel_residual], [residual_obseq]: every
      stateless profile, and everything observationally equal to one, is
      residual closed (a necessary condition).  [Decomp]: an observation
      set is the free iteration of its own first outputs;
      [stateless_iff]: a profile is observationally stateless if and only
      if it satisfies [Decomp] (the exact characterisation, with the
      relation read off the observations).  [histindep_not_necessary]: a
      profile whose live states read different relations and that is
      still observationally stateless, so [HistIndep] is sufficient and
      not necessary.
    - P309 (abstract part) [phase]: the two-state profile that reads with
      [R0] until its first continuing output and with [R1] afterwards;
      [phase_strict]: if [R1] can end a run on an input where [R0]
      cannot, no stateless profile has its observations.
      [first_obs_collapse]: on the first-output domain every profile is
      equal to a stateless one, so strictness is a property of the trace
      domain, not of single reads.  [table], [table_strict]: on supplied
      inputs, an encoder with a one-entry dynamic table is not
      stateless.

    Only [Stdlib] and [INVCore] are used.  No axiom. *)
From Stdlib Require Import List.
From FvHttp Require Import INVCore.
Import ListNotations.

Section P3.
  Context {In Out : Type}.
  Variable cont : Out -> option In.

  (** ** P303: the interface *)
  Record SP := mkSP {
    sp_st : Type;
    sp_init : sp_st -> Prop;
    sp_step : sp_st -> In -> Out -> sp_st -> Prop
  }.

  (** ** P304: the transition system, as an [INVCore] LTS *)
  Definition Step (P : SP) (s : sp_st P) (e : In * Out) (s' : sp_st P) : Prop :=
    sp_step P s (fst e) (snd e) s'.

  (** A step after which the profile reads again. *)
  Definition CStep (P : SP) (s : sp_st P) (e : In * Out) (s' : sp_st P) : Prop :=
    Step P s e s' /\ cont (snd e) <> None.

  Definition Live (P : SP) : sp_st P -> Prop := Reach (sp_st P) (In * Out) (sp_init P) (CStep P).

  (** ** P305: finite traces *)
  Inductive Run (P : SP) : sp_st P -> In -> list Out -> Prop :=
  | RunEnd s x o s' : sp_step P s x o s' -> cont o = None -> Run P s x [o]
  | RunCont s x o y s' os : sp_step P s x o s' -> cont o = Some y -> Run P s' y os -> Run P s x (o :: os).

  Definition Obs (P : SP) (x : In) (os : list Out) : Prop := exists s, sp_init P s /\ Run P s x os.

  Definition Obs1 (P : SP) (x : In) (o : Out) : Prop := exists s s', sp_init P s /\ sp_step P s x o s'.

  Definition ObsEq (P Q : SP) : Prop := forall x os, Obs P x os <-> Obs Q x os.

  Theorem obs_nonempty P x : ~ Obs P x [].
  Proof. intros (s & _ & R). inversion R. Qed.

  Theorem obs_first P x o os : Obs P x (o :: os) -> Obs1 P x o.
  Proof. intros (s & I & R). inversion R; subst; exists s, s'; split; assumption. Qed.

  (** Every state a run reads in is live: stated as an induction
      principle the later proofs use. *)
  Lemma run_live_step P s x o os : Live P s -> Run P s x (o :: os) ->
    exists s', sp_step P s x o s' /\
      ((cont o = None /\ os = []) \/ (exists y, cont o = Some y /\ Live P s' /\ Run P s' y os)).
  Proof.
    intros L R. inversion R as [s1 x1 o1 s' St C|s1 x1 o1 y s' os1 St C R']; subst.
    - exists s'. split; [exact St|left; split; [exact C|reflexivity]].
    - exists s'. split; [exact St|right; exists y; split; [exact C|split; [|exact R']]].
      apply (RNext _ _ _ _ s (x, o) s' L). split; [exact St|cbn; rewrite C; discriminate].
  Qed.

  Theorem obsEq_refl P : ObsEq P P.
  Proof. intros x os. reflexivity. Qed.

  Theorem obsEq_sym P Q : ObsEq P Q -> ObsEq Q P.
  Proof. intros H x os. symmetry. apply H. Qed.

  Theorem obsEq_trans P Q U : ObsEq P Q -> ObsEq Q U -> ObsEq P U.
  Proof. intros H1 H2 x os. rewrite (H1 x os). apply H2. Qed.

  (** ** P302: stateless profiles *)
  Definition of_rel (R : In -> Out -> Prop) : SP := mkSP unit (fun _ => True) (fun _ x o _ => R x o).

  (** ** P305: externally supplied inputs

      A component that does not choose its next input itself (an encoder,
      a writer, a translator) is observed on a sequence of inputs given by
      its environment: one output per input.  The state is still hidden. *)
  Inductive SRun (P : SP) : sp_st P -> list In -> list Out -> Prop :=
  | SNil s : SRun P s [] []
  | SCons s x o s' xs os : sp_step P s x o s' -> SRun P s' xs os -> SRun P s (x :: xs) (o :: os).

  Definition SObs (P : SP) (xs : list In) (os : list Out) : Prop := exists s, sp_init P s /\ SRun P s xs os.

  Theorem of_rel_sobs R xs os : SObs (of_rel R) xs os <-> Forall2 R xs os.
  Proof.
    split.
    - intros (u & _ & H). induction H as [s|s x o s' xs os St _ IH]; constructor; assumption.
    - intros H. exists tt. split; [exact I|]. induction H as [|x o xs os Ro _ IH]; [constructor|].
      exact (SCons (of_rel R) tt x o tt xs os Ro IH).
  Qed.

  Definition SStateless (P : SP) : Prop := exists R, forall xs os, SObs P xs os <-> Forall2 R xs os.

  Lemma of_rel_run R s x os : Run (of_rel R) s x os <->
    match os with
    | [] => False
    | o :: os' => R x o /\ ((cont o = None /\ os' = []) \/ (exists y, cont o = Some y /\ Run (of_rel R) tt y os'))
    end.
  Proof.
    split.
    - intros H. inversion H as [s1 x1 o1 s' St C|s1 x1 o1 y s' os1 St C R']; subst.
      + split; [exact St|left; split; [exact C|reflexivity]].
      + split; [exact St|right; exists y; split; [exact C|destruct s'; exact R']].
    - destruct os as [|o os']; [intros []|]. intros (Ro & [(C & ->)|(y & C & R')]).
      + exact (RunEnd (of_rel R) s x o tt Ro C).
      + exact (RunCont (of_rel R) s x o y tt os' Ro C R').
  Qed.

  Lemma of_rel_obs R x os : Obs (of_rel R) x os <-> Run (of_rel R) tt x os.
  Proof.
    split; [intros ([] & _ & H); exact H|intros H; exists tt; split; [exact I|exact H]].
  Qed.

  (** All live states read the relation [R]. *)
  Definition HistIndep (P : SP) (R : In -> Out -> Prop) : Prop :=
    forall s, Live P s -> forall x o, (exists s', sp_step P s x o s') <-> R x o.

  Theorem histindep_obs P R : HistIndep P R -> (exists s, sp_init P s) -> ObsEq P (of_rel R).
  Proof.
    intros H (s0 & I0) x os. rewrite of_rel_obs. split.
    - intros (s & Is & Rn). assert (L : Live P s) by exact (RInit _ _ _ _ s Is). clear Is.
      revert L. induction Rn as [s x o s' St C|s x o y s' os St C Rn IH]; intros L.
      + exact (RunEnd (of_rel R) tt x o tt (proj1 (H s L x o) (ex_intro _ s' St)) C).
      + apply (RunCont (of_rel R) tt x o y tt os (proj1 (H s L x o) (ex_intro _ s' St)) C).
        apply IH. apply (RNext _ _ _ _ s (x, o) s' L). split; [exact St|cbn; rewrite C; discriminate].
    - intros Rn. exists s0. split; [exact I0|]. assert (L : Live P s0) by exact (RInit _ _ _ _ s0 I0).
      clear I0. revert s0 L. remember tt as u eqn:Eu. clear Eu.
      induction Rn as [u x o u' St C|u x o y u' os St C Rn IH]; intros s L.
      + destruct (proj2 (H s L x o) St) as (s' & St'). exact (RunEnd P s x o s' St' C).
      + destruct (proj2 (H s L x o) St) as (s' & St'). apply (RunCont P s x o y s' os St' C).
        apply IH. apply (RNext _ _ _ _ s (x, o) s' L). split; [exact St'|cbn; rewrite C; discriminate].
  Qed.

  (** What follows a continuing output is an observation by itself. *)
  Definition ResidualClosed (P : SP) : Prop :=
    forall x o y os, cont o = Some y -> Obs P x (o :: os) -> Obs P y os.

  Theorem of_rel_residual R : ResidualClosed (of_rel R).
  Proof.
    intros x o y os C H. apply of_rel_obs in H. apply of_rel_run in H as (_ & [(C' & _)|(y' & C' & R')]).
    - rewrite C in C'. discriminate.
    - rewrite C in C'. injection C' as <-. apply of_rel_obs. exact R'.
  Qed.

  Theorem residual_obseq P Q : ObsEq P Q -> ResidualClosed P -> ResidualClosed Q.
  Proof. intros E H x o y os C O. apply E. apply (H x o y os C). apply E. exact O. Qed.

  (** The first outputs that some observation starts with. *)
  Definition First (P : SP) (x : In) (o : Out) : Prop := exists os, Obs P x (o :: os).

  (** The observations are generated by their own first outputs. *)
  Definition Decomp (P : SP) : Prop :=
    forall x o os, Obs P x (o :: os) <->
      First P x o /\ ((cont o = None /\ os = []) \/ (exists y, cont o = Some y /\ Obs P y os)).

  Definition Stateless (P : SP) : Prop := exists R, ObsEq P (of_rel R).

  Theorem stateless_iff P : Stateless P <-> Decomp P.
  Proof.
    split.
    - intros (R & E) x o os. split.
      + intros O. split; [exists os; exact O|].
        apply E, of_rel_obs, of_rel_run in O as (_ & [(C & ->)|(y & C & R')]).
        * left. split; [exact C|reflexivity].
        * right. exists y. split; [exact C|apply E, of_rel_obs; exact R'].
      + intros ((os1 & O1) & K). apply E. apply of_rel_obs, of_rel_run. split.
        * apply E, of_rel_obs, of_rel_run in O1 as (Ro & _). exact Ro.
        * destruct K as [(C & ->)|(y & C & O)]; [left; split; [exact C|reflexivity]|].
          right. exists y. split; [exact C|apply of_rel_obs, E; exact O].
    - intros D. exists (First P). intros x os. rewrite of_rel_obs. split.
      + revert x. induction os as [|o os IH]; intros x O; [destruct (obs_nonempty P x O)|].
        apply D in O as (F & K). apply of_rel_run. split; [exact F|].
        destruct K as [(C & ->)|(y & C & O)]; [left; split; [exact C|reflexivity]|].
        right. exists y. split; [exact C|exact (IH y O)].
      + revert x. induction os as [|o os IH]; intros x Rn; [inversion Rn|].
        apply of_rel_run in Rn as (F & K). apply D. split; [exact F|].
        destruct K as [(C & ->)|(y & C & Rn)]; [left; split; [exact C|reflexivity]|].
        right. exists y. split; [exact C|exact (IH y Rn)].
  Qed.

  Theorem stateless_residual P : Stateless P -> ResidualClosed P.
  Proof.
    intros (R & E). apply (residual_obseq (of_rel R) P (obsEq_sym _ _ E)). apply of_rel_residual.
  Qed.

  Theorem histindep_stateless P R : HistIndep P R -> (exists s, sp_init P s) -> Stateless P.
  Proof. intros H I0. exists R. exact (histindep_obs P R H I0). Qed.

  (** ** P309, abstract part: two phases *)
  (** Whether an output lets the profile read again. *)
  Definition goes_on (o : Out) : bool := match cont o with Some _ => true | None => false end.

  Definition phase (R0 R1 : In -> Out -> Prop) : SP :=
    mkSP bool (fun b => b = false)
      (fun b x o b' => (if b then R1 x o else R0 x o) /\ b' = (if b then true else goes_on o)).

  Theorem phase_strict R0 R1 x o y o' :
    R0 x o -> cont o = Some y -> R1 y o' -> cont o' = None -> ~ R0 y o' ->
    Obs (phase R0 R1) x [o; o'] /\ ~ Obs (phase R0 R1) y [o'] /\ ~ Stateless (phase R0 R1).
  Proof.
    intros H0 C H1 C' N.
    assert (O : Obs (phase R0 R1) x [o; o']).
    { exists false. split; [reflexivity|]. apply (RunCont (phase R0 R1) false x o y true [o']); [split; [exact H0|unfold goes_on; rewrite C; reflexivity]|exact C|].
      exact (RunEnd (phase R0 R1) true y o' true (conj H1 eq_refl) C'). }
    assert (NO : ~ Obs (phase R0 R1) y [o']).
    { intros (s & Is & Rn). cbn in Is. subst s. inversion Rn as [s1 x1 o1 s' (St & _) _|s1 x1 o1 y1 s' os1 _ _ R']; subst.
      - exact (N St).
      - inversion R'. }
    split; [exact O|split; [exact NO|]].
    intros S. exact (NO (stateless_residual _ S x o y [o'] C O)).
  Qed.

  (** The first-output domain sees no state. *)
  Theorem first_obs_collapse P : exists R, forall x o, Obs1 P x o <-> Obs1 (of_rel R) x o.
  Proof.
    exists (Obs1 P). intros x o. split.
    - intros H. exists tt, tt. split; [exact I|exact H].
    - intros (? & ? & ? & H). exact H.
  Qed.

  (** ** P302: history independence is not necessary *)

  (** Two states: [false] reads [R], [true] reads [R'], and the
      profile passes to [true] after a continuing output.  When no
      continuing output of [R] leads to an input where [R] and [R']
      differ, the profile is observationally the stateless [of_rel R]. *)
  Theorem histindep_not_necessary R R' :
    (forall x o y, R x o -> cont o = Some y -> forall o', R y o' <-> R' y o') ->
    Stateless (phase R R') /\
    ((exists x o y, R x o /\ cont o = Some y) -> (exists z o, R z o /\ ~ R' z o) ->
     Live (phase R R') true /\ forall Q, ~ HistIndep (phase R R') Q).
  Proof.
    intros Hs. split.
    - exists R. intros x os. rewrite of_rel_obs. split.
      + intros (s & Is & Rn). cbn in Is. subst s.
        assert (K : forall b z os, Run (phase R R') b z os -> (b = false \/ forall o', R z o' <-> R' z o') -> Run (of_rel R) tt z os).
        { clear Rn. intros b z os0 Rn0. induction Rn0 as [b z o b' (St & _) C|b z o y b' os0 (St & Eb) C Rn0 IH]; intros Hb.
          - apply (RunEnd (of_rel R) tt z o tt); [|exact C]. destruct b; [|exact St].
            destruct Hb as [Hb|Hb]; [discriminate|]. apply Hb. exact St.
          - assert (Rz : R z o) by (destruct b; [destruct Hb as [Hb|Hb]; [discriminate|apply Hb; exact St]|exact St]).
            apply (RunCont (of_rel R) tt z o y tt os0 Rz C). apply IH. right. exact (Hs z o y Rz C). }
        exact (K false x os Rn (or_introl eq_refl)).
      + intros Rn. exists false. split; [reflexivity|].
        assert (K : forall z os, Run (of_rel R) tt z os -> forall b, (b = false \/ forall o', R z o' <-> R' z o') -> Run (phase R R') b z os).
        { clear Rn. intros z os0 Rn0. remember tt as u eqn:Eu. clear Eu.
          induction Rn0 as [u z o u' St C|u z o y u' os0 St C Rn0 IH]; intros b Hb.
          - apply (RunEnd (phase R R') b z o (if b then true else goes_on o)); [|exact C].
            split; [|reflexivity]. destruct b; [destruct Hb as [Hb|Hb]; [discriminate|apply Hb; exact St]|exact St].
          - apply (RunCont (phase R R') b z o y true os0); [|exact C|].
            + split; [destruct b; [destruct Hb as [Hb|Hb]; [discriminate|apply Hb; exact St]|exact St]|].
              destruct b; [reflexivity|unfold goes_on; rewrite C; reflexivity].
            + apply IH. right. exact (Hs z o y St C). }
        exact (K x os Rn false (or_introl eq_refl)).
    - intros (x & o & y & Ro & C) (z & o' & Rz & Nz).
      assert (L : Live (phase R R') true).
      { apply (RNext (sp_st (phase R R')) (In * Out) (sp_init (phase R R')) (CStep (phase R R')) false (x, o) true).
        - apply RInit. reflexivity.
        - split; [split; [exact Ro|cbn; unfold goes_on; rewrite C; reflexivity]|cbn; rewrite C; discriminate]. }
      split; [exact L|]. intros Q H. apply Nz.
      assert (Q1 : Q z o').
      { apply (proj1 (H false (RInit _ _ _ _ false eq_refl) z o')). exists (goes_on o'). split; [exact Rz|reflexivity]. }
      destruct (proj2 (H true L z o') Q1) as (b' & St & _). exact St.
  Qed.
End P3.

(** ** P309, abstract part: a one-entry table

    An encoder with a one-entry dynamic table, observed on externally
    supplied inputs: it emits [Some x] (a literal) and remembers [x], or
    [None] (an index) when [x] is the remembered value.  Its state is an
    [option nat].  No stateless profile has its observations. *)
Definition table : @SP nat (option nat) :=
  mkSP (option nat) (fun s => s = None)
    (fun s x o s' => s' = Some x /\ o = (match s with Some y => if Nat.eqb x y then None else Some x | None => Some x end)).

Theorem table_obs : SObs table [1; 1] [Some 1; None] /\ ~ SObs table [1] [None].
Proof.
  split.
  - exists None. split; [reflexivity|].
    apply (SCons table None 1 (Some 1) (Some 1)); [split; reflexivity|].
    apply (SCons table (Some 1) 1 None (Some 1)); [split; reflexivity|constructor].
  - intros (s & Is & H). cbn in Is. subst s. inversion H as [|s x o s' xs os (_ & E) _]; subst. discriminate.
Qed.

Theorem table_strict : ~ SStateless table.
Proof.
  intros (R & E). destruct table_obs as (O & N). apply E in O.
  inversion O as [|x o xs os _ O']; subst. inversion O' as [|x' o' xs' os' R1 _]; subst.
  apply N. apply E. constructor; [exact R1|constructor].
Qed.
