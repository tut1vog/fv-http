(** * PC114: one interface for an implementation case

    Each implementation brought to a connection model so far gives the
    same things: an implementation-side state and event type, its initial
    states and steps, an event label ([None] for an internal step, [Some
    None] for a step the model hides, [Some (Some v)] for an observed
    one), a projection to the model state, an invariant, an environment,
    and [PCEvid.Evidence] for them.  [Case] packs them, for a fixed
    connection model ([InitM], [StepM]).  Nothing new is proved about
    conformance: [case_conforms] is [PCEvid.evidence_sufficient],
    [case_reach] is [PCEvid.evidence_reach], [case_profile] is
    [PCEvid.evidence_to_profile].

    - the projection is [c_pi], the observation is [c_lab], the internal
      steps are the events [c_lab] sends to [None];
    - [case_internal_pi]: an internal step inside the environment leaves
      the projection unchanged (InternalPres, read off the case);
    - [case_env_weaken]: a case stays a case on a stronger environment
      that is closed backwards ([PCEvid.evidence_weaken]).

    The instances are [PCHapImpl.hap_case] and [PCHapImpl.hap_case_gave]
    (HAProxy's staged connection against [HBStep]) and
    [PCCases.ngx_case] (nginx's against [CNStep]).

    No axiom. *)
From Stdlib Require Import List.
From FvHttp Require Import INVCore INVEvent PCCore PCEvid.
Import ListNotations.

Section Kit.
  Variables (SM EM : Type) (InitM : SM -> Prop) (StepM : SM -> EM -> SM -> Prop).

  Record Case := {
    c_SI : Type;
    c_EI : Type;
    c_init : c_SI -> Prop;
    c_step : c_SI -> c_EI -> c_SI -> Prop;
    c_lab : c_EI -> option EM;
    c_pi : c_SI -> SM;
    c_inv : c_SI -> Prop;
    c_env : c_SI -> Prop;
    c_ev : Evidence c_SI c_EI SM EM c_init c_step c_lab InitM StepM c_pi c_inv c_env }.

  Theorem case_conforms (c : Case) :
    ConformsOn (c_SI c) (c_EI c) SM EM EM (c_init c) (c_step c) (c_lab c) InitM StepM (@Some EM)
      (fun _ i => c_env c i).
  Proof. exact (evidence_sufficient _ _ _ _ _ _ _ _ _ _ _ _ (c_ev c)). Qed.

  Theorem case_reach (c : Case) h i : HReach (c_SI c) (c_EI c) (c_init c) (c_step c) h i -> c_env c i ->
    c_inv c i /\ exists h', HReach SM EM InitM StepM h' (c_pi c i) /\
      proj EM (@Some EM) (evs h') = proj EM (c_lab c) (evs h).
  Proof. exact (evidence_reach _ _ _ _ _ _ _ _ _ _ _ _ (c_ev c) h i). Qed.

  Theorem case_internal_pi (c : Case) i e i' : c_inv c i -> c_step c i e i' -> c_env c i' -> c_lab c e = None ->
    c_pi c i' = c_pi c i.
  Proof. intros Iv St Ev L. exact (proj1 (ev_int _ _ _ _ _ _ _ _ _ _ _ _ (c_ev c) i e i' Iv St Ev L)). Qed.

  Definition case_env_weaken (c : Case) (E' : c_SI c -> Prop) (W : forall i, E' i -> c_env c i)
    (B : EnvBack (c_SI c) (c_EI c) (c_step c) E') : Case :=
    {| c_SI := c_SI c; c_EI := c_EI c; c_init := c_init c; c_step := c_step c; c_lab := c_lab c;
       c_pi := c_pi c; c_inv := c_inv c; c_env := E';
       c_ev := evidence_weaken _ _ _ _ _ _ _ _ _ _ _ _ E' W B (c_ev c) |}.

  Section Profile.
    Variables (SP EP O : Type) (InitP : SP -> Prop) (StepP : SP -> EP -> SP -> Prop).
    Variables (oM : EM -> option O) (oP : EP -> option O) (DM : SM -> Prop).

    Theorem case_profile (c : Case) : (forall i, c_env c i -> DM (c_pi c i)) ->
      ConformsOn SM EM SP EP O InitM StepM oM InitP StepP oP (fun _ m => DM m) ->
      ConformsOn (c_SI c) (c_EI c) SP EP O (c_init c) (c_step c) (obind (c_EI c) EM O (c_lab c) oM)
        InitP StepP oP (fun _ i => c_env c i).
    Proof.
      intros D M. exact (evidence_to_profile _ _ _ _ _ _ _ _ _ _ _ _ SP EP O InitP StepP oM oP DM (c_ev c) D M).
    Qed.
  End Profile.
End Kit.
