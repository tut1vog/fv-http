(** * P3-II-A (P3-F01, P311-P317, P319): behavioural refinement of stateful profiles

    Protocol independent, on the interface of [P3Core].  The
    simulations are those of [INVCore] and [INVEvent]; no new simulation
    theory is defined.

    - P311-P313 [ObsLe]: inclusion of complete observations; a preorder
      ([obsLe_refl], [obsLe_trans]); both directions are [ObsEq]
      ([obsLe_antisym]).
    - P317 [PRun], [PObs]: finite prefix observations, the outputs of a
      run that may stop before it ends; [obs_pobs], [pobs_prefix]: every
      complete observation, and every prefix of one, is a prefix
      observation.  [pobsLe_obsLe]: prefix inclusion implies complete
      inclusion (whether a run ends is decided by its last output);
      [obsLe_not_pobsLe]: the converse fails, because a run that never
      ends has no complete observation; [Extendable],
      [obsLe_pobsLe]: it holds when every prefix of the concrete profile
      extends to a complete run.
    - P314 [RunLTS]: the transition system of runs, a state paired with
      the input it reads next ([None] once the run has ended); its events
      are the observable [(input, output)] pairs.  [VisSim]: an
      [INVEvent.ObsFwdSim] between run systems in which every event is
      visible; it matches each concrete step by abstract steps with the
      same event.
    - P315 [vissim_pobsLe], [vissim_obsLe]: an event-preserving
      simulation gives prefix and complete inclusion.  Termination needs
      no separate condition: a run ends exactly when its last output
      allows no continuation, and the output is preserved.
    - P3-F01 [fwdsim_not_obsLe]: an [INVCore.FwdSim] between the same
      run systems (one abstract step or a stutter, events not compared)
      holds between two one-state profiles whose observations are
      disjoint, so a plain forward simulation does not give [ObsLe];
      [fwdsim_event_not_obsLe]: neither does one that never stutters.
    - P316 [ISim]: an implementation with internal steps (event [None])
      simulated by a profile: internal concrete steps are matched by no
      abstract step, visible ones by abstract steps with the same event
      ([INVEvent.ObsFwdSim] with the observation [id]); [isim_pobs]:
      the visible trace of every concrete history is a prefix
      observation of the profile.  Stutter on visible steps is what
      [fwdsim_not_obsLe] refutes; internal divergence is not observed
      ([internal_diverge]).
    - P319 [obsLe_not_vissim]: trace inclusion does not give an
      event-preserving simulation (a profile that branches after its
      first output against one that branches before);
      [pobsLe_vissim_det], [vissim_iff_det]: it does when the abstract
      profile is deterministic (one initial state, a transition function
      of the state, input and output).

    No axiom. *)
From Stdlib Require Import List.
From FvHttp Require Import INVCore INVEvent P3Core.
Import ListNotations.

Section Refine.
  Context {In Out : Type}.
  Variable cont : Out -> option In.


  (** ** P311-P313 *)
  Definition ObsLe (P Q : @SP In Out) : Prop := forall x os, Obs cont P x os -> Obs cont Q x os.

  Theorem obsLe_refl P : ObsLe P P.
  Proof. intros x os H. exact H. Qed.

  Theorem obsLe_trans P Q U : ObsLe P Q -> ObsLe Q U -> ObsLe P U.
  Proof. intros H1 H2 x os H. exact (H2 x os (H1 x os H)). Qed.

  Theorem obsLe_antisym P Q : ObsLe P Q /\ ObsLe Q P <-> ObsEq cont P Q.
  Proof.
    split; [intros (H1 & H2) x os; split; [apply H1|apply H2]|].
    intros E. split; intros x os H; apply E; exact H.
  Qed.

  (** ** P317: prefix observations *)
  Inductive PRun (P : @SP In Out) : sp_st P -> In -> list Out -> Prop :=
  | PNil s x : PRun P s x []
  | PEnd s x o s' : sp_step P s x o s' -> cont o = None -> PRun P s x [o]
  | PCont s x o y s' os : sp_step P s x o s' -> cont o = Some y -> PRun P s' y os -> PRun P s x (o :: os).

  Definition PObs (P : @SP In Out) (x : In) (os : list Out) : Prop := exists s, sp_init P s /\ PRun P s x os.

  Definition PObsLe (P Q : @SP In Out) : Prop := forall x os, PObs P x os -> PObs Q x os.

  Lemma run_prun P s x os : Run cont P s x os -> PRun P s x os.
  Proof.
    induction 1 as [s x o s' St C|s x o y s' os St C _ IH];
      [exact (PEnd P s x o s' St C)|exact (PCont P s x o y s' os St C IH)].
  Qed.

  Theorem obs_pobs P x os : Obs cont P x os -> PObs P x os.
  Proof. intros (s & I & R). exists s. split; [exact I|exact (run_prun P s x os R)]. Qed.

  Lemma prun_prefix P s x os os' : PRun P s x (os ++ os') -> PRun P s x os.
  Proof.
    revert s x. induction os as [|o os IH]; intros s x H; [apply PNil|].
    inversion H as [|s1 x1 o1 s' St C|s1 x1 o1 y s' os1 St C R']; subst.
    - destruct os; [|discriminate]. exact (PEnd P s x o s' St C).
    - exact (PCont P s x o y s' os St C (IH s' y R')).
  Qed.

  Theorem pobs_prefix P x os os' : PObs P x (os ++ os') -> PObs P x os.
  Proof. intros (s & I & R). exists s. split; [exact I|exact (prun_prefix P s x os os' R)]. Qed.

  Theorem obs_prefix_pobs P x os os' : Obs cont P x (os ++ os') -> PObs P x os.
  Proof. intros H. exact (pobs_prefix P x os os' (obs_pobs P x _ H)). Qed.

  (** A prefix run is complete when the run it is a prefix of is. *)
  Lemma prun_run P Q s s' x os : Run cont P s x os -> PRun Q s' x os -> Run cont Q s' x os.
  Proof.
    intros R. revert s'. induction R as [s x o s1 St C|s x o y s1 os St C _ IH]; intros s' H.
    - inversion H as [|s2 x2 o2 s'' St' C'|s2 x2 o2 y s'' os2 St' C' R']; subst.
      + exact (RunEnd cont Q s' x o s'' St' C').
      + rewrite C in C'. discriminate.
    - inversion H as [|s2 x2 o2 s'' St' C'|s2 x2 o2 y' s'' os2 St' C' R']; subst.
      + rewrite C in C'. discriminate.
      + rewrite C in C'. injection C' as <-. exact (RunCont cont Q s' x o y s'' os St' C (IH s'' R')).
  Qed.

  Theorem pobsLe_obsLe P Q : PObsLe P Q -> ObsLe P Q.
  Proof.
    intros H x os O. destruct O as (s & I & R) eqn:EO.
    destruct (H x os (obs_pobs P x os O)) as (s' & I' & R'). exists s'. split; [exact I'|exact (prun_run P Q s s' x os R R')].
  Qed.

  (** Every prefix extends to a complete run. *)
  Definition Extendable (P : @SP In Out) : Prop := forall x os, PObs P x os -> exists os', Obs cont P x (os ++ os').

  Theorem obsLe_pobsLe P Q : Extendable P -> ObsLe P Q -> PObsLe P Q.
  Proof. intros E H x os O. destruct (E x os O) as (os' & O'). exact (obs_prefix_pobs Q x os os' (H x _ O')). Qed.

  Theorem pobsLe_iff P Q : Extendable P -> PObsLe P Q <-> ObsLe P Q.
  Proof. intros E. split; [apply pobsLe_obsLe|apply obsLe_pobsLe; exact E]. Qed.

  (** ** P314: the run system *)
  Definition RunInit (P : @SP In Out) (c : sp_st P * option In) : Prop := sp_init P (fst c) /\ snd c <> None.

  Definition RunStep (P : @SP In Out) (c : sp_st P * option In) (e : In * Out) (c' : sp_st P * option In) : Prop :=
    snd c = Some (fst e) /\ sp_step P (fst c) (fst e) (snd e) (fst c') /\ snd c' = cont (snd e).

  Definition VisSim (P Q : @SP In Out) (Rel : sp_st P * option In -> sp_st Q * option In -> Prop) : Prop :=
    ObsFwdSim (sp_st Q * option In) (In * Out) (sp_st P * option In) (In * Out) (In * Out)
      (RunInit Q) (RunStep Q) (RunInit P) (RunStep P) Some Some Rel.

  Lemma proj_some (es : list (In * Out)) : proj (In * Out) Some es = es.
  Proof. induction es as [|e es IH]; [reflexivity|cbn; f_equal; exact IH]. Qed.

  (** A prefix run is a path of the run system. *)
  Lemma prun_path P s x os : PRun P s x os ->
    exists es c, StarT _ _ (RunStep P) (s, Some x) es c /\ map snd es = os /\
      forall e es', es = e :: es' -> fst e = x.
  Proof.
    induction 1 as [s x|s x o s' St C|s x o y s' os St C _ (es & c & Pa & Em & Ef)].
    - exists [], (s, Some x). split; [apply STRefl|split; [reflexivity|intros e es' E; discriminate]].
    - exists [(x, o)], (s', None). split; [|split; [reflexivity|intros e es' E; injection E as <- _; reflexivity]].
      apply (STStep _ _ _ (s, Some x) (x, o) (s', None)); [split; [reflexivity|split; [exact St|cbn; rewrite C; reflexivity]]|apply STRefl].
    - exists ((x, o) :: es), c. split; [|split; [cbn; rewrite Em; reflexivity|intros e es' E; injection E as <- _; reflexivity]].
      apply (STStep _ _ _ (s, Some x) (x, o) (s', Some y)); [split; [reflexivity|split; [exact St|cbn; rewrite C; reflexivity]]|exact Pa].
  Qed.

  (** A path of the run system from a pending input is a prefix run. *)
  Lemma path_prun P s x es c : StarT _ _ (RunStep P) (s, Some x) es c -> PRun P s x (map snd es).
  Proof.
    remember (s, Some x) as c0 eqn:E0. intros Pa. revert s x E0.
    induction Pa as [c0|c0 e c1 es c2 St Pa1 IH]; intros s x E0; [apply PNil|].
    subst c0. destruct St as (Ex & St & Ec). cbn in Ex, St, Ec. injection Ex as Ex. subst x.
    destruct c1 as (s1 & [y|]); cbn in St, Ec.
    - apply (PCont P s (fst e) (snd e) y s1 (map snd es) St (eq_sym Ec)). exact (IH s1 y eq_refl).
    - inversion Pa1 as [|c3 e3 c4 es3 c5 (Ex3 & _) _]; subst; [|discriminate].
      exact (PEnd P s (fst e) (snd e) s1 St (eq_sym Ec)).
  Qed.

  (** A history of the run system starts at an initial configuration. *)
  Lemma hreach_path P h c : HReach _ _ (RunInit P) (RunStep P) h c ->
    exists c0, RunInit P c0 /\ StarT _ _ (RunStep P) c0 (evs h) c.
  Proof.
    induction 1 as [c Ic|h c e c' _ (c0 & I0 & Pa) St].
    - exists c. split; [exact Ic|apply STRefl].
    - exists c0. split; [exact I0|]. rewrite evs_app. cbn.
      clear -Pa St. induction Pa as [a|a e1 a1 es a2 S1 _ IH]; cbn.
      + exact (STStep _ _ _ a e c' [] c' St (STRefl _ _ _ c')).
      + exact (STStep _ _ _ a e1 a1 (es ++ [e]) c' S1 (IH St)).
  Qed.

  (** ** P315 *)
  Theorem vissim_pobsLe P Q Rel : VisSim P Q Rel -> PObsLe P Q.
  Proof.
    intros Hs x os (s & I & R). destruct (prun_path P s x os R) as (es & c & Pa & Em & Ef).
    assert (Ic : RunInit P (s, Some x)) by (split; [exact I|discriminate]).
    destruct (startr_hreach _ _ (RunInit P) (RunStep P) [] (s, Some x) es c (HInit _ _ _ _ _ Ic) Pa) as (h & H & Eh).
    destruct (obs_trace_sim _ _ _ _ _ _ _ _ _ _ _ Rel Hs h c H) as (h' & a & Ha & _ & Eo).
    rewrite !proj_some, Eh in Eo.
    destruct (hreach_path Q h' a Ha) as ((a0 & p0) & (I0 & Np) & Pa'). rewrite Eo in Pa'.
    exists a0. split; [exact I0|]. rewrite <- Em.
    destruct es as [|e es']; [apply PNil|].
    destruct p0 as [x0|]; [|contradiction].
    inversion Pa' as [|c1 e1 c2 es2 c3 (Ex & _) _]; subst. cbn in Ex. injection Ex as Ex.
    rewrite (Ef e es' eq_refl) in Ex. subst x0. exact (path_prun Q a0 x _ a Pa').
  Qed.

  Theorem vissim_obsLe P Q Rel : VisSim P Q Rel -> ObsLe P Q.
  Proof. intros H. exact (pobsLe_obsLe P Q (vissim_pobsLe P Q Rel H)). Qed.

  (** ** P319, positive part: a deterministic abstract profile *)
  Definition Det (Q : @SP In Out) : Prop :=
    (forall a a', sp_init Q a -> sp_init Q a' -> a = a') /\
    (forall a x o a1 a2, sp_step Q a x o a1 -> sp_step Q a x o a2 -> a1 = a2).

  (** Prefix runs from a configuration. *)
  Definition CRun (P : @SP In Out) (c : sp_st P * option In) (os : list Out) : Prop :=
    match snd c with Some x => PRun P (fst c) x os | None => os = [] end.

  Definition TrLe (P Q : @SP In Out) (c : sp_st P * option In) (a : sp_st Q * option In) : Prop :=
    snd c = snd a /\ forall os, CRun P c os -> CRun Q a os.

  Theorem pobsLe_vissim_det P Q : Det Q -> PObsLe P Q -> VisSim P Q (TrLe P Q).
  Proof.
    intros (Di & Ds) H. split.
    - intros (c & p) (Ic & Np). destruct p as [x|]; [|contradiction].
      destruct (H x [] (ex_intro _ c (conj Ic (PNil P c x)))) as (a & Ia & _).
      exists (a, Some x). split; [split; [exact Ia|discriminate]|split; [reflexivity|]].
      intros os R. cbn in R |- *. destruct (H x os (ex_intro _ c (conj Ic R))) as (a' & Ia' & R').
      rewrite (Di a a' Ia Ia'). exact R'.
    - intros (c & p) (a & q) e (c' & p') _ (Eq & T) (Ex & St & Ec). cbn in Eq, Ex, St, Ec. subst q p.
      assert (K : forall os, CRun P (c', p') os -> exists a', sp_step Q a (fst e) (snd e) a' /\ CRun Q (a', p') os).
      { intros os R. assert (R0 : CRun P (c, Some (fst e)) (snd e :: os)).
        { cbn. destruct p' as [y|]; cbn in R.
          - exact (PCont P c (fst e) (snd e) y c' os St (eq_sym Ec) R).
          - subst os. exact (PEnd P c (fst e) (snd e) c' St (eq_sym Ec)). }
        apply T in R0. cbn in R0.
        inversion R0 as [|s1 x1 o1 a1 St1 C1|s1 x1 o1 y a1 os1 St1 C1 R1]; subst.
        - exists a1. split; [exact St1|]. cbn; first [rewrite Ec, C1|rewrite C1]; reflexivity.
        - exists a1. split; [exact St1|]. cbn; first [rewrite Ec, C1|rewrite C1]; exact R1. }
      destruct (K [] ltac:(cbn; destruct p'; [apply PNil|reflexivity])) as (a' & Sa & _).
      exists [e], (a', p'). split; [|split].
      + apply (STStep _ _ _ (a, Some (fst e)) e (a', p')); [split; [reflexivity|split; [exact Sa|exact Ec]]|apply STRefl].
      + split; [reflexivity|]. intros os R. destruct (K os R) as (a'' & Sa' & R').
        rewrite (Ds a (fst e) (snd e) a' a'' Sa Sa'). exact R'.
      + reflexivity.
  Qed.

  Theorem vissim_iff_det P Q : Det Q -> (exists Rel, VisSim P Q Rel) <-> PObsLe P Q.
  Proof.
    intros D. split; [intros (Rel & H); exact (vissim_pobsLe P Q Rel H)|].
    intros H. exists (TrLe P Q). exact (pobsLe_vissim_det P Q D H).
  Qed.

  (** ** P316: internal steps *)
  Section Internal.
    Variables (SC : Type) (InitC : SC -> Prop) (StepC : SC -> option (In * Out) -> SC -> Prop).

    (** Internal steps ([None]) observe nothing; visible ones observe
        their event. *)
    Definition ISim (Q : @SP In Out) (Rel : SC -> sp_st Q * option In -> Prop) : Prop :=
      ObsFwdSim (sp_st Q * option In) (In * Out) SC (option (In * Out)) (In * Out)
        (RunInit Q) (RunStep Q) InitC StepC Some (fun e => e) Rel.

    Definition vis (h : list (tr SC (option (In * Out)))) : list (In * Out) :=
      proj (In * Out) (fun e => e) (evs h).

    Theorem isim_pobs Q Rel : ISim Q Rel -> forall h c, HReach SC (option (In * Out)) InitC StepC h c ->
      match vis h with
      | [] => exists a, sp_init Q a
      | e :: _ => PObs Q (fst e) (map snd (vis h))
      end.
    Proof.
      intros Hs h c H. destruct (obs_trace_sim _ _ _ _ _ _ _ _ _ _ _ Rel Hs h c H) as (h' & a & Ha & _ & Eo).
      rewrite proj_some in Eo. unfold vis. rewrite <- Eo.
      destruct (hreach_path Q h' a Ha) as ((a0 & p0) & (I0 & Np) & Pa).
      destruct (evs h') as [|e es] eqn:Ee; [exists a0; exact I0|].
      destruct p0 as [x0|]; [|contradiction].
      inversion Pa as [|c1 e1 c2 es2 c3 (Ex & _) _]; subst. cbn in Ex. injection Ex as Ex. subst x0.
      exists a0. split; [exact I0|]. exact (path_prun Q a0 (fst e) _ a Pa).
    Qed.
  End Internal.
End Refine.

(** ** P3-F01: a plain forward simulation does not give [ObsLe] *)
Section F01.
  Definition end_all (_ : bool) : option unit := None.

  Definition says (b : bool) : @SP unit bool := of_rel (fun _ o => o = b).

  Theorem fwdsim_not_obsLe :
    FwdSim (unit * option unit) (unit * bool) (unit * option unit) (unit * bool)
      (RunInit (says false)) (RunStep end_all (says false))
      (RunInit (says true)) (RunStep end_all (says true)) (fun _ _ => True) /\
    Obs end_all (says true) tt [true] /\ ~ Obs end_all (says false) tt [true] /\
    ~ ObsLe end_all (says true) (says false).
  Proof.
    assert (O : Obs end_all (says true) tt [true]) by (exists tt; split; [exact I|exact (RunEnd end_all (says true) tt tt true tt eq_refl eq_refl)]).
    assert (N : ~ Obs end_all (says false) tt [true]).
    { intros (s & _ & R). inversion R as [s1 x1 o1 s' St _|s1 x1 o1 y s' os St C _]; [discriminate St|discriminate C]. }
    split; [|split; [exact O|split; [exact N|intros H; exact (N (H tt [true] O))]]].
    split; [intros c (Ic & Np); exists (tt, Some tt); split; [split; [exact I|discriminate]|exact I]|].
    intros c a e c' _ _ _. exists a. split; [left; reflexivity|exact I].
  Qed.

  (** Without stutter: every concrete step is matched by one abstract
      step, but with another event. *)
  Theorem fwdsim_event_not_obsLe :
    (forall c a e c', RunInit (says false) a -> RunStep end_all (says true) c e c' ->
       exists e' a', RunStep end_all (says false) a e' a') /\
    ~ ObsLe end_all (says true) (says false).
  Proof.
    split; [|exact (proj2 (proj2 (proj2 fwdsim_not_obsLe)))].
    intros c ((), p) e c' (_ & Np) _. destruct p as [()|]; [|contradiction].
    exists (tt, false), (tt, None). split; [reflexivity|split; reflexivity].
  Qed.
End F01.

(** ** P317: a run that never ends *)
Section Diverge.
  (** [true] continues, [false] ends. *)
  Definition go (b : bool) : option unit := if b then Some tt else None.

  Theorem obsLe_not_pobsLe :
    ObsLe go (says true) (says false) /\ PObs go (says true) tt [true] /\ ~ PObs go (says false) tt [true] /\
    ~ PObsLe go (says true) (says false).
  Proof.
    assert (Nr : forall s x os, ~ Run go (says true) s x os).
    { intros s x os R. induction R as [s x o s' St C|s x o y s' os St C _ IH]; [cbn in St; subst o; discriminate C|exact IH]. }
    assert (O : PObs go (says true) tt [true]).
    { exists tt. split; [exact I|]. apply (PCont go (says true) tt tt true tt tt []); [reflexivity|reflexivity|apply PNil]. }
    assert (N : ~ PObs go (says false) tt [true]).
    { intros (s & _ & R). inversion R as [|s1 x1 o1 s' St _|s1 x1 o1 y s' os St _ _]; discriminate St. }
    split; [intros x os (s & _ & R); destruct (Nr s x os R)|].
    split; [exact O|split; [exact N|intros H; exact (N (H tt [true] O))]].
  Qed.

  (** An implementation that only takes internal steps satisfies every
      simulation obligation and observes nothing. *)
  Theorem internal_diverge (Q : @SP unit bool) : (exists a, sp_init Q a) ->
    ISim go unit (fun _ => True) (fun _ e _ => e = None) Q (fun _ a => RunInit Q a /\ snd a = Some tt) /\
    forall h c, HReach unit (option (unit * bool)) (fun _ => True) (fun _ e _ => e = None) h c -> vis unit h = [].
  Proof.
    intros (a0 & I0). split.
    - split; [intros c _; exists (a0, Some tt); split; [split; [exact I0|discriminate]|split; [split; [exact I0|discriminate]|reflexivity]]|].
      intros c a e c' _ Ra ->. exists [], a. split; [apply STRefl|split; [exact Ra|reflexivity]].
    - intros h c H. induction H as [c _|h c e c' _ IH ->]; [reflexivity|].
      unfold vis in *. rewrite evs_app, proj_app, IH. reflexivity.
  Qed.
End Diverge.

(** ** P319: inclusion without simulation *)
Section Branch.
  (** [0] continues, any other output ends.  The concrete profile reads
      [0] and then chooses [1] or [2]; the abstract one chooses first. *)
  Definition zcont (n : nat) : option unit := match n with 0 => Some tt | _ => None end.

  Definition late : @SP unit nat :=
    mkSP nat (fun s => s = 0) (fun s _ o s' => (s = 0 /\ o = 0 /\ s' = 1) \/ (s = 1 /\ (o = 1 \/ o = 2) /\ s' = 3)).

  Definition early : @SP unit nat :=
    mkSP nat (fun s => s = 0)
      (fun s _ o s' => (s = 0 /\ o = 0 /\ (s' = 1 \/ s' = 2)) \/ (s = 1 /\ o = 1 /\ s' = 3) \/ (s = 2 /\ o = 2 /\ s' = 3)).

  Lemma late_obs x os : Obs zcont late x os -> os = [0; 1] \/ os = [0; 2].
  Proof.
    intros (s & Is & R). cbn in Is. subst s.
    inversion R as [s1 x1 o1 s' St C|s1 x1 o1 y s' os1 St C R']; subst.
    - destruct St as [(_ & -> & _)|(E & _)]; [discriminate C|discriminate E].
    - destruct St as [(_ & -> & ->)|(E & _)]; [|discriminate E].
      inversion R' as [s2 x2 o2 s'' St2 C2|s2 x2 o2 y2 s'' os2 St2 C2 _]; subst.
      + destruct St2 as [(E & _)|(_ & [->| ->] & _)]; [discriminate E|left|right]; reflexivity.
      + destruct St2 as [(E & _)|(_ & [->| ->] & _)]; [discriminate E|discriminate C2|discriminate C2].
  Qed.

  Theorem obsLe_late_early : ObsLe zcont late early.
  Proof.
    intros [] os O. apply late_obs in O. exists 0. split; [reflexivity|].
    destruct O as [->| ->].
    - apply (RunCont zcont early 0 tt 0 tt 1 [1]); [left; split; [reflexivity|split; [reflexivity|left; reflexivity]]|reflexivity|].
      apply (RunEnd zcont early 1 tt 1 3); [right; left; repeat split|reflexivity].
    - apply (RunCont zcont early 0 tt 0 tt 2 [2]); [left; split; [reflexivity|split; [reflexivity|right; reflexivity]]|reflexivity|].
      apply (RunEnd zcont early 2 tt 2 3); [right; right; repeat split|reflexivity].
  Qed.

  Theorem obsLe_not_vissim : ObsLe zcont late early /\ forall Rel, ~ VisSim zcont late early Rel.
  Proof.
    split; [exact obsLe_late_early|]. intros Rel (Hi & Hs).
    assert (I0 : RunInit late (0, Some tt)) by (split; [reflexivity|discriminate]).
    destruct (Hi _ I0) as ((a & q) & (Ia & Nq) & R0). cbn in Ia. subst a.
    assert (Reach0 : Reach _ _ (RunInit early) (RunStep zcont early) (0, q)) by (apply RInit; split; [reflexivity|exact Nq]).
    destruct (Hs (0, Some tt) (0, q) (tt, 0) (1, Some tt) Reach0 R0
                (conj eq_refl (conj (or_introl (conj eq_refl (conj eq_refl eq_refl))) eq_refl)))
      as (es & (a1 & q1) & Pa & R1 & Eo).
    rewrite !proj_some in Eo. subst es.
    inversion Pa as [|c0 e0 c1 es0 c2 St0 Pa0]; subst. inversion Pa0; subst.
    destruct St0 as (Eq & St0 & Eq1). cbn in Eq, St0, Eq1.
    destruct St0 as [(_ & _ & [-> | ->])|[(E & _)|(E & _)]]; try discriminate.
    - (* matched by [1]: the concrete [2] has no partner *)
      assert (Reach1 : Reach _ _ (RunInit early) (RunStep zcont early) (1, q1)).
      { apply (RNext _ _ _ _ (0, q) (tt, 0) (1, q1) Reach0). split; [exact Eq|split; [left; repeat split; left; reflexivity|exact Eq1]]. }
      destruct (Hs (1, Some tt) (1, q1) (tt, 2) (3, None) Reach1 R1
                  (conj eq_refl (conj (or_intror (conj eq_refl (conj (or_intror eq_refl) eq_refl))) eq_refl)))
        as (es & a2 & Pa2 & _ & Eo2).
      rewrite !proj_some in Eo2. subst es.
      inversion Pa2 as [|c0 e0 c1 es0 c2 St2 _]; subst.
      destruct St2 as (_ & St2 & _). cbn in St2.
      destruct St2 as [(E & _)|[(_ & E & _)|(E & _)]]; discriminate.
    - (* matched by [2]: the concrete [1] has no partner *)
      assert (Reach2 : Reach _ _ (RunInit early) (RunStep zcont early) (2, q1)).
      { apply (RNext _ _ _ _ (0, q) (tt, 0) (2, q1) Reach0). split; [exact Eq|split; [left; repeat split; right; reflexivity|exact Eq1]]. }
      destruct (Hs (1, Some tt) (2, q1) (tt, 1) (3, None) Reach2 R1
                  (conj eq_refl (conj (or_intror (conj eq_refl (conj (or_introl eq_refl) eq_refl))) eq_refl)))
        as (es & a2 & Pa2 & _ & Eo2).
      rewrite !proj_some in Eo2. subst es.
      inversion Pa2 as [|c0 e0 c1 es0 c2 St2 _]; subst.
      destruct St2 as (_ & St2 & _). cbn in St2.
      destruct St2 as [(E & _)|[(E & _)|(_ & E & _)]]; discriminate.
  Qed.
End Branch.
