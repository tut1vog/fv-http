(** * PC01-PC07: profile conformance as finite trace refinement

    An implementation [I] conforms to a profile [P] when every finite
    run of [I], seen through an observation map, is the observation of
    a finite run of [P]:

        Traces_fin(obs o I) ⊆ Traces_fin(obs o' P).

    The relation is protocol independent.  It is stated on the
    transition systems of [INVCore] (an initial predicate and a labelled
    step relation) and reuses, rather than redefines, the existing
    simulation theory:
    - [INVEvent.ObsFwdSim] is the proof rule (PC03): a forward
      simulation in which each concrete step is matched by abstract
      steps with the same observations; [INVEvent.obs_trace_sim] gives
      the trace inclusion.
    - [INVEvent.state_sim_not_trace] is why a state simulation is not
      enough: it relates reachable states but not the order of events.
    - [PFTransfer.safe_transfer] is the safety transfer (PC06):
      conformance is exactly PF's coverage [Covers] for the observation
      map from histories to observed traces ([conforms_covers]).

    - PC01 [FinTrace], [Conforms], [ConformsOn]: the definition.  The
      domain form restricts the concrete runs by a predicate on the
      history and the final state, as the nginx instance needs
      ([Fwdable] for every committed request).
    - PC02 [Keeps], [conforms_hide], [keeps_visible]: an observation
      map that hides every event makes any implementation conform to any
      profile with an initial state, so conformance is only meaningful
      together with a statement of which events are kept.
    - PC03 [conforms_sim], [conforms_on_sim]: the simulation rule; the
      concrete system may have internal steps (observation [None]) and
      may diverge on them.
    - PC04 [conforms_refl], [conforms_trans], [conforms_trans_vis]: a
      preorder; across two observation maps when the middle system's
      events are all visible.
    - PC05 [Par], [par_sim_l], [par_sim_r], [conforms_par]: synchronous
      parallel composition.  A conforming component may be replaced by
      its profile on either side, when the profile's events are all
      visible and the synchronisation is stated on the profile's events.
      The rule is a simulation rule: [P3]'s [fwdsim_product] shows that a
      stuttering simulation that does not compare events does not
      compose; [ObsFwdSim] compares them.
    - PC06 [conforms_safe], [conforms_covers], [conforms_safe_pf],
      [fintrace_prefix]: every property of the profile's finite traces
      holds of the implementation's; observed traces are prefix closed,
      so the properties that transfer are the safety properties.
    - PC07 [conforms_stop], [conforms_not_live], [conforms_diverge]:
      termination, blocking and divergence are not observed.  A system
      that stops at once conforms to every profile, so a property that
      demands progress does not transfer; a silent loop added to a
      conforming system keeps it conforming.  Connection close is an
      event like any other: an instance that needs it must keep it in
      the observation ([TraceRefine.close_matters] shows what is lost
      otherwise).

    No axiom. *)
From Stdlib Require Import List.
From FvHttp Require Import INVCore INVEvent.
From FvHttp Require PFTrace PFTransfer.
Import ListNotations.

(** ** PC01 *)
Section Def.
  Variables (S E O : Type) (Init : S -> Prop) (Step : S -> E -> S -> Prop) (o : E -> option O).

  (** The observed finite traces of a system. *)
  Definition FinTrace (t : list O) : Prop :=
    exists h s, HReach S E Init Step h s /\ proj O o (evs h) = t.

  Theorem fintrace_nil : (exists s, Init s) -> FinTrace [].
  Proof. intros (s & Is). exists [], s. split; [apply HInit; exact Is|reflexivity]. Qed.
End Def.

Section Conf.
  Variables (SC EC SA EA O : Type).
  Variables (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop) (oC : EC -> option O).
  Variables (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop) (oA : EA -> option O).

  Definition Conforms : Prop :=
    forall t, FinTrace SC EC O InitC StepC oC t -> FinTrace SA EA O InitA StepA oA t.

  (** On a domain of concrete runs. *)
  Definition ConformsOn (D : list (tr SC EC) -> SC -> Prop) : Prop :=
    forall h c, HReach SC EC InitC StepC h c -> D h c -> FinTrace SA EA O InitA StepA oA (proj O oC (evs h)).

  Theorem conforms_on_all : Conforms <-> ConformsOn (fun _ _ => True).
  Proof.
    split.
    - intros H h c Hh _. apply H. exists h, c. split; [exact Hh|reflexivity].
    - intros H t (h & c & Hh & <-). exact (H h c Hh I).
  Qed.

  (** ** PC03 *)
  Theorem conforms_sim Rel : ObsFwdSim SA EA SC EC O InitA StepA InitC StepC oA oC Rel -> Conforms.
  Proof.
    intros Hs t (h & c & Hh & <-). destruct (obs_trace_sim _ _ _ _ _ _ _ _ _ _ _ _ Hs h c Hh) as (h' & a & Ha & _ & E).
    exists h', a. split; [exact Ha|exact E].
  Qed.

  (** The domain form: a simulation of the concrete steps that stay in a
      step-closed domain.  [DS c] is read on the final state; [ds_back]
      says the domain only grows back towards the initial state. *)
  Theorem conforms_on_sim (DS : SC -> Prop) Rel :
    (forall c e c', StepC c e c' -> DS c' -> DS c) ->
    ObsFwdSim SA EA SC EC O InitA StepA InitC (fun c e c' => StepC c e c' /\ DS c') oA oC Rel ->
    ConformsOn (fun _ c => DS c).
  Proof.
    intros Back Hs h c Hh Dc.
    assert (Hh' : HReach SC EC InitC (fun c e c' => StepC c e c' /\ DS c') h c).
    { clear Hs. induction Hh as [c Ic|h c e c' Hh IH St]; [apply HInit; exact Ic|].
      apply HNext; [exact (IH (Back c e c' St Dc))|split; [exact St|exact Dc]]. }
    destruct (obs_trace_sim _ _ _ _ _ _ _ _ _ _ _ _ Hs h c Hh') as (h' & a & Ha & _ & E).
    exists h', a. split; [exact Ha|exact E].
  Qed.

  (** ** PC06 *)
  Theorem conforms_safe (Phi : list O -> Prop) : Conforms ->
    (forall t, FinTrace SA EA O InitA StepA oA t -> Phi t) ->
    forall t, FinTrace SC EC O InitC StepC oC t -> Phi t.
  Proof. intros H Ha t Ht. exact (Ha t (H t Ht)). Qed.

  Theorem conforms_on_safe D (Phi : list O -> Prop) : ConformsOn D ->
    (forall t, FinTrace SA EA O InitA StepA oA t -> Phi t) ->
    forall h c, HReach SC EC InitC StepC h c -> D h c -> Phi (proj O oC (evs h)).
  Proof. intros H Ha h c Hh Dc. exact (Ha _ (H h c Hh Dc)). Qed.

  (** Conformance is PF's coverage for the map from concrete histories to
      observed traces. *)
  Definition hist_sys : PFTrace.Sys :=
    PFTransfer.sys_of (list (tr SC EC)) (fun h => exists c, HReach SC EC InitC StepC h c).
  Definition obs_sys : PFTrace.Sys := PFTransfer.sys_of (list O) (FinTrace SA EA O InitA StepA oA).
  Definition obs_map : PFTrace.Tr hist_sys -> PFTrace.Tr obs_sys := fun h => proj O oC (evs h).

  Theorem conforms_covers : Conforms <-> @PFTransfer.Covers hist_sys obs_sys obs_map.
  Proof.
    split.
    - intros H h (c & Hh). apply H. exists h, c. split; [exact Hh|reflexivity].
    - intros H t (h & c & Hh & <-). apply (H h). exists c. exact Hh.
  Qed.

  Theorem conforms_safe_pf (PR : PFTrace.Prop_on hist_sys) (PM : PFTrace.Prop_on obs_sys) :
    Conforms -> PFTransfer.Preserves obs_map PR PM -> PFTrace.Safe obs_sys PM -> PFTrace.Safe hist_sys PR.
  Proof.
    intros H Hp Hs. apply (PFTransfer.safe_transfer hist_sys obs_sys obs_map PR PM); [|exact Hp|exact Hs].
    apply conforms_covers. exact H.
  Qed.
End Conf.

(** ** PC06: observed traces are prefix closed *)
Section Prefix.
  Lemma rev_case_list {X} (l : list X) : l = [] \/ exists l' x, l = l' ++ [x].
  Proof. destruct l as [|x l] using rev_ind; [left; reflexivity|right; eauto]. Qed.

  Variables (S E O : Type) (Init : S -> Prop) (Step : S -> E -> S -> Prop) (o : E -> option O).

  Lemma hreach_prefix h1 h2 s : HReach S E Init Step (h1 ++ h2) s -> exists s1, HReach S E Init Step h1 s1.
  Proof.
    revert s. induction h2 as [|x h2 IH] using rev_ind; intros s H.
    - rewrite app_nil_r in H. exists s. exact H.
    - rewrite app_assoc in H. remember ((h1 ++ h2) ++ [x]) as hx eqn:Ex.
      destruct H as [s0 I0|h s0 e s' H0 St].
      + exfalso. symmetry in Ex. apply app_eq_nil in Ex as [_ Ex]. discriminate Ex.
      + apply app_inj_tail in Ex as [-> _]. exact (IH s0 H0).
  Qed.

  Lemma proj_one (x : tr S E) : proj O o (evs [x]) = match x with (_, e, _) => match o e with Some v => [v] | None => [] end end.
  Proof. destruct x as [[s0 e] s1]. unfold proj, evs. cbn. destruct (o e); reflexivity. Qed.

  Theorem fintrace_prefix t u : FinTrace S E O Init Step o (t ++ u) -> FinTrace S E O Init Step o t.
  Proof.
    intros (h & s & Hh & Ht). revert t u s Hh Ht.
    induction h as [|x h IH] using rev_ind; intros t u s Hh Ht.
    - destruct t; [|discriminate Ht]. exists [], s. split; [exact Hh|reflexivity].
    - pose proof Ht as Ht0. rewrite evs_app, proj_app, proj_one in Ht. destruct x as [[s0 e] s1].
      destruct (hreach_prefix h [(s0, e, s1)] s Hh) as (s2 & H2).
      destruct (o e) as [v|] eqn:Eo.
      + destruct (rev_case_list u) as [-> | (u' & w & ->)]. 
        * rewrite app_nil_r in Ht0. exists (h ++ [(s0, e, s1)]), s. split; [exact Hh|exact Ht0].
        * rewrite app_assoc in Ht. apply app_inj_tail in Ht as [Ht _]. exact (IH t u' s2 H2 Ht).
      + rewrite app_nil_r in Ht. exact (IH t u s2 H2 Ht).
  Qed.
End Prefix.

(** ** PC02: what is kept *)
Section Keep.
  Variables (SC EC SA EA O : Type).
  Variables (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop).
  Variables (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop) (oA : EA -> option O).

  (** Hiding everything makes conformance trivial. *)
  Theorem conforms_hide : (exists a, InitA a) ->
    Conforms SC EC SA EA O InitC StepC (fun _ => None) InitA StepA oA.
  Proof.
    intros Ia t (h & c & _ & <-). assert (E : proj O (fun _ : EC => None) (evs h) = []).
    { unfold proj. induction (evs h) as [|e l IH]; [reflexivity|exact IH]. }
    rewrite E. apply fintrace_nil. exact Ia.
  Qed.

  (** The events a property depends on must be kept. *)
  Definition Keeps (oC : EC -> option O) (K : EC -> Prop) : Prop := forall e, K e -> oC e <> None.

  Theorem keeps_visible oC K (h : list (tr SC EC)) e : Keeps oC K -> In e (evs h) -> K e -> proj O oC (evs h) <> [].
  Proof.
    intros Hk Hi Ke. specialize (Hk e Ke). induction (evs h) as [|e' l IH]; [destruct Hi|].
    destruct Hi as [Ee|Hi]; unfold proj; cbn.
    - rewrite Ee. destruct (oC e); [discriminate|contradiction].
    - destruct (oC e'); [discriminate|exact (IH Hi)].
  Qed.
End Keep.

(** ** PC04 *)
Section Pre.
  Variables (S E O : Type) (Init : S -> Prop) (Step : S -> E -> S -> Prop) (o : E -> option O).

  Theorem conforms_refl : Conforms S E S E O Init Step o Init Step o.
  Proof. intros t H. exact H. Qed.

  Variables (S1 E1 S2 E2 : Type).
  Variables (Init1 : S1 -> Prop) (Step1 : S1 -> E1 -> S1 -> Prop) (o1 : E1 -> option O).
  Variables (Init2 : S2 -> Prop) (Step2 : S2 -> E2 -> S2 -> Prop) (o2 : E2 -> option O).

  Theorem conforms_trans :
    Conforms S1 E1 S E O Init1 Step1 o1 Init Step o -> Conforms S E S2 E2 O Init Step o Init2 Step2 o2 ->
    Conforms S1 E1 S2 E2 O Init1 Step1 o1 Init2 Step2 o2.
  Proof. intros H1 H2 t H. exact (H2 t (H1 t H)). Qed.
End Pre.

Section PreVis.
  (** Across two observation maps: the middle system's events are its
      own observations (all visible), and the second map reads them. *)
  Variables (S1 E1 S E S2 E2 O : Type).
  Variables (Init1 : S1 -> Prop) (Step1 : S1 -> E1 -> S1 -> Prop) (o1 : E1 -> option E).
  Variables (Init : S -> Prop) (Step : S -> E -> S -> Prop) (o : E -> option O).
  Variables (Init2 : S2 -> Prop) (Step2 : S2 -> E2 -> S2 -> Prop) (o2 : E2 -> option O).

  Definition obind (e : E1) : option O := match o1 e with Some v => o v | None => None end.

  Lemma proj_proj (l : list E1) : proj O o (proj E o1 l) = proj O obind l.
  Proof.
    induction l as [|e l IH]; [reflexivity|]. unfold proj in *. cbn. unfold obind at 1.
    destruct (o1 e) as [v|]; cbn; [destruct (o v); cbn; rewrite IH; reflexivity|exact IH].
  Qed.

  Lemma proj_some {X} (l : list X) : proj X (@Some X) l = l.
  Proof. induction l as [|x l IH]; [reflexivity|unfold proj in *; cbn; rewrite IH; reflexivity]. Qed.

  Theorem conforms_trans_vis :
    Conforms S1 E1 S E E Init1 Step1 o1 Init Step (@Some E) -> Conforms S E S2 E2 O Init Step o Init2 Step2 o2 ->
    Conforms S1 E1 S2 E2 O Init1 Step1 obind Init2 Step2 o2.
  Proof.
    intros H1 H2 t (h & c & Hh & <-). rewrite <- proj_proj. apply H2.
    destruct (H1 (proj E o1 (evs h))) as (h' & a & Ha & Ea); [exists h, c; split; [exact Hh|reflexivity]|].
    exists h', a. split; [exact Ha|]. rewrite <- Ea, proj_some. reflexivity.
  Qed.
End PreVis.

(** ** PC05: synchronous parallel composition *)
Section Par.
  Variables (S1 E1 S2 E2 : Type).
  Variables (Init1 : S1 -> Prop) (Step1 : S1 -> E1 -> S1 -> Prop).
  Variables (Init2 : S2 -> Prop) (Step2 : S2 -> E2 -> S2 -> Prop).
  (** Which events a component may take alone, and which pairs move
      together. *)
  Variables (Alone1 : E1 -> Prop) (Alone2 : E2 -> Prop) (Sync : E1 -> E2 -> Prop).

  Inductive pev := PL (e : E1) | PR (e : E2) | PS (e1 : E1) (e2 : E2).

  Inductive Par : S1 * S2 -> pev -> S1 * S2 -> Prop :=
  | ParL s1 s1' s2 e : Alone1 e -> Step1 s1 e s1' -> Par (s1, s2) (PL e) (s1', s2)
  | ParR s1 s2 s2' e : Alone2 e -> Step2 s2 e s2' -> Par (s1, s2) (PR e) (s1, s2')
  | ParS s1 s1' s2 s2' e1 e2 : Sync e1 e2 -> Step1 s1 e1 s1' -> Step2 s2 e2 s2' -> Par (s1, s2) (PS e1 e2) (s1', s2').

  Definition ParInit (s : S1 * S2) : Prop := Init1 (fst s) /\ Init2 (snd s).
End Par.

Arguments PL {E1 E2}. Arguments PR {E1 E2}. Arguments PS {E1 E2}.

Section ParSim.
  (** Left side: an implementation [C] of the profile [A], next to [Q].
      The profile's events are all visible; the implementation's alone
      and sync conditions are those of its observations. *)
  Variables (SC EC SA EA SQ EQ : Type).
  Variables (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop) (oC : EC -> option EA).
  Variables (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop).
  Variables (InitQ : SQ -> Prop) (StepQ : SQ -> EQ -> SQ -> Prop).
  Variables (AloneA : EA -> Prop) (AloneQ : EQ -> Prop) (SyncA : EA -> EQ -> Prop).

  Definition AloneC (e : EC) : Prop := match oC e with Some v => AloneA v | None => True end.
  Definition SyncC (e : EC) (q : EQ) : Prop := match oC e with Some v => SyncA v q | None => False end.

  Definition par_oC (p : pev EC EQ) : option (pev EA EQ) :=
    match p with
    | PL e => match oC e with Some v => Some (PL v) | None => None end
    | PR q => Some (PR q)
    | PS e q => match oC e with Some v => Some (PS v q) | None => None end
    end.

  Lemma star_visible a es a' v : StarT SA EA StepA a es a' -> proj EA (@Some EA) es = [v] ->
    StepA a v a'.
  Proof.
    rewrite proj_some. intros St ->. inversion St as [|a0 e a1 es0 a2 S1 St1]; subst.
    inversion St1; subst. exact S1.
  Qed.

  Lemma star_silent a es a' : StarT SA EA StepA a es a' -> proj EA (@Some EA) es = [] -> a' = a.
  Proof. rewrite proj_some. intros St ->. inversion St; reflexivity. Qed.

  Lemma par_reach_l a q : Reach (SA * SQ) (pev EA EQ) (ParInit SA SQ InitA InitQ)
      (Par SA EA SQ EQ StepA StepQ AloneA AloneQ SyncA) (a, q) -> Reach SA EA InitA StepA a.
  Proof.
    intros H. remember (a, q) as x eqn:Ex. revert a q Ex. induction H as [x Ix|x e x' H IH St]; intros a q ->.
    - apply RInit. exact (proj1 Ix).
    - inversion St; subst; [eapply RNext; [exact (IH _ _ eq_refl)|eassumption]|exact (IH _ _ eq_refl)|].
      eapply RNext; [exact (IH _ _ eq_refl)|eassumption].
  Qed.

  Theorem par_sim_l Rel : ObsFwdSim SA EA SC EC EA InitA StepA InitC StepC (@Some EA) oC Rel ->
    ObsFwdSim (SA * SQ) (pev EA EQ) (SC * SQ) (pev EC EQ) (pev EA EQ)
      (ParInit SA SQ InitA InitQ) (Par SA EA SQ EQ StepA StepQ AloneA AloneQ SyncA)
      (ParInit SC SQ InitC InitQ) (Par SC EC SQ EQ StepC StepQ AloneC AloneQ SyncC)
      (@Some (pev EA EQ)) par_oC (fun c a => Rel (fst c) (fst a) /\ snd c = snd a).
  Proof.
    intros (Hi & Hs). split.
    - intros [c q] (Ic & Iq). destruct (Hi c Ic) as (a & Ia & Ra). exists (a, q). split; [split; assumption|split; [exact Ra|reflexivity]].
    - intros [c q] [a q0] p [c' q'] Hr (Ra & Eq) St. cbn [fst snd] in Ra, Eq. subst q0.
      pose proof (par_reach_l a q Hr) as Ha.
      inversion St as [? ? ? e Al Sc|? ? ? e Al Sq|? ? ? ? e eq Sy Sc Sq]; subst.
      + destruct (Hs c a e c' Ha Ra Sc) as (es & a' & Sa & Ra' & Eo). unfold AloneC in Al. cbn in Eo.
        destruct (oC e) as [v|] eqn:Ev.
        * exists [PL v], (a', q'). split; [|split; [split; [exact Ra'|reflexivity]|cbn; rewrite Ev; reflexivity]].
          eapply STStep; [apply ParL; [exact Al|exact (star_visible a es a' v Sa Eo)]|apply STRefl].
        * exists [], (a, q'). pose proof (star_silent a es a' Sa Eo) as ->.
          split; [apply STRefl|split; [split; [exact Ra'|reflexivity]|cbn; rewrite Ev; reflexivity]].
      + exists [PR e], (a, q'). split; [eapply STStep; [apply ParR; [exact Al|exact Sq]|apply STRefl]|].
        split; [split; [exact Ra|reflexivity]|reflexivity].
      + destruct (Hs c a e c' Ha Ra Sc) as (es & a' & Sa & Ra' & Eo). unfold SyncC in Sy. cbn in Eo.
        destruct (oC e) as [v|] eqn:Ev; [|destruct Sy].
        exists [PS v eq], (a', q'). split; [|split; [split; [exact Ra'|reflexivity]|cbn; rewrite Ev; reflexivity]].
        eapply STStep; [apply ParS; [exact Sy|exact (star_visible a es a' v Sa Eo)|exact Sq]|apply STRefl].
  Qed.

  Theorem conforms_par_l : (exists Rel, ObsFwdSim SA EA SC EC EA InitA StepA InitC StepC (@Some EA) oC Rel) ->
    Conforms (SC * SQ) (pev EC EQ) (SA * SQ) (pev EA EQ) (pev EA EQ)
      (ParInit SC SQ InitC InitQ) (Par SC EC SQ EQ StepC StepQ AloneC AloneQ SyncC) par_oC
      (ParInit SA SQ InitA InitQ) (Par SA EA SQ EQ StepA StepQ AloneA AloneQ SyncA) (@Some (pev EA EQ)).
  Proof. intros (Rel & H). eapply conforms_sim. apply par_sim_l. exact H. Qed.
End ParSim.

Section ParSimR.
  (** Right side, symmetric. *)
  Variables (SP EP SC EC SA EA : Type).
  Variables (InitP : SP -> Prop) (StepP : SP -> EP -> SP -> Prop).
  Variables (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop) (oC : EC -> option EA).
  Variables (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop).
  Variables (AloneP : EP -> Prop) (AloneA : EA -> Prop) (SyncA : EP -> EA -> Prop).

  Definition AloneCR (e : EC) : Prop := match oC e with Some v => AloneA v | None => True end.
  Definition SyncCR (p : EP) (e : EC) : Prop := match oC e with Some v => SyncA p v | None => False end.

  Definition par_oCR (x : pev EP EC) : option (pev EP EA) :=
    match x with
    | PL p => Some (PL p)
    | PR e => match oC e with Some v => Some (PR v) | None => None end
    | PS p e => match oC e with Some v => Some (PS p v) | None => None end
    end.

  Lemma par_reach_r p a : Reach (SP * SA) (pev EP EA) (ParInit SP SA InitP InitA)
      (Par SP EP SA EA StepP StepA AloneP AloneA SyncA) (p, a) -> Reach SA EA InitA StepA a.
  Proof.
    intros H. remember (p, a) as x eqn:Ex. revert p a Ex. induction H as [x Ix|x e x' H IH St]; intros p a ->.
    - apply RInit. exact (proj2 Ix).
    - inversion St; subst; [exact (IH _ _ eq_refl)| |]; eapply RNext; (exact (IH _ _ eq_refl) || eassumption).
  Qed.

  Theorem par_sim_r Rel : ObsFwdSim SA EA SC EC EA InitA StepA InitC StepC (@Some EA) oC Rel ->
    ObsFwdSim (SP * SA) (pev EP EA) (SP * SC) (pev EP EC) (pev EP EA)
      (ParInit SP SA InitP InitA) (Par SP EP SA EA StepP StepA AloneP AloneA SyncA)
      (ParInit SP SC InitP InitC) (Par SP EP SC EC StepP StepC AloneP AloneCR SyncCR)
      (@Some (pev EP EA)) par_oCR (fun c a => fst c = fst a /\ Rel (snd c) (snd a)).
  Proof.
    intros (Hi & Hs). split.
    - intros [p c] (Ip & Ic). destruct (Hi c Ic) as (a & Ia & Ra). exists (p, a). split; [split; assumption|split; [reflexivity|exact Ra]].
    - intros [p c] [p0 a] x [p' c'] Hr (Ep & Ra) St. cbn [fst snd] in Ra, Ep. subst p0.
      pose proof (par_reach_r p a Hr) as Ha.
      inversion St as [? ? ? e Al Sp|? ? ? e Al Sc|? ? ? ? e1 e Sy Sp Sc]; subst.
      + exists [PL e], (p', a). split; [eapply STStep; [apply ParL; [exact Al|exact Sp]|apply STRefl]|].
        split; [split; [reflexivity|exact Ra]|reflexivity].
      + destruct (Hs c a e c' Ha Ra Sc) as (es & a' & Sa & Ra' & Eo). unfold AloneCR in Al. cbn in Eo.
        destruct (oC e) as [v|] eqn:Ev.
        * exists [PR v], (p', a'). split; [|split; [split; [reflexivity|exact Ra']|cbn; rewrite Ev; reflexivity]].
          eapply STStep; [apply ParR; [exact Al|exact (star_visible SA EA StepA a es a' v Sa Eo)]|apply STRefl].
        * exists [], (p', a). pose proof (star_silent SA EA StepA a es a' Sa Eo) as ->.
          split; [apply STRefl|split; [split; [reflexivity|exact Ra']|cbn; rewrite Ev; reflexivity]].
      + destruct (Hs c a e c' Ha Ra Sc) as (es & a' & Sa & Ra' & Eo). unfold SyncCR in Sy. cbn in Eo.
        destruct (oC e) as [v|] eqn:Ev; [|destruct Sy].
        exists [PS e1 v], (p', a'). split; [|split; [split; [reflexivity|exact Ra']|cbn; rewrite Ev; reflexivity]].
        eapply STStep; [apply ParS; [exact Sy|exact Sp|exact (star_visible SA EA StepA a es a' v Sa Eo)]|apply STRefl].
  Qed.
End ParSimR.

(** ** PC07: what conformance does not see *)
Section Live.
  (** A system that never moves. *)
  Definition idle_step (u : unit) (e : unit) (u' : unit) : Prop := False.

  Theorem conforms_stop (SA EA O : Type) (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop) (oA : EA -> option O) :
    (exists a, InitA a) -> forall (o : unit -> option O),
    Conforms unit unit SA EA O (fun _ => True) idle_step o InitA StepA oA.
  Proof.
    intros Ia o t (h & c & Hh & <-). destruct Hh as [c Ic|h c e c' _ St]; [|destruct St].
    apply fintrace_nil. exact Ia.
  Qed.

  (** The profile always can move and its every run is observed to
      move; the stopped system conforms and never moves. *)
  Definition tick (n : nat) (e : unit) (m : nat) : Prop := m = S n.

  Theorem conforms_not_live :
    Conforms unit unit nat unit unit (fun _ => True) idle_step (fun _ => Some tt) (fun n => n = 0) tick (fun _ => Some tt) /\
    (forall n, Reach nat unit (fun n => n = 0) tick n -> exists m, tick n tt m) /\
    ~ (forall c, Reach unit unit (fun _ => True) idle_step c -> exists c', idle_step c tt c').
  Proof.
    split; [apply conforms_stop; exists 0; reflexivity|split].
    - intros n _. exists (S n). reflexivity.
    - intros H. destruct (H tt (RInit _ _ _ _ tt I)) as (c' & []).
  Qed.

  (** A silent self-loop added to a conforming system keeps it
      conforming: divergence on internal steps is not observed. *)
  Variables (SC EC SA EA O : Type).
  Variables (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop) (oC : EC -> option O).
  Variables (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop) (oA : EA -> option O).

  Definition loop_step (c : SC) (e : option EC) (c' : SC) : Prop :=
    match e with Some e => StepC c e c' | None => c' = c end.
  Definition loop_o (e : option EC) : option O := match e with Some e => oC e | None => None end.

  Theorem conforms_diverge Rel : ObsFwdSim SA EA SC EC O InitA StepA InitC StepC oA oC Rel ->
    ObsFwdSim SA EA SC (option EC) O InitA StepA InitC loop_step oA loop_o Rel.
  Proof.
    intros (Hi & Hs). split; [exact Hi|]. intros c a [e|] c' Ha Ra St; cbn in St.
    - exact (Hs c a e c' Ha Ra St).
    - subst c'. exists [], a. split; [apply STRefl|split; [exact Ra|reflexivity]].
  Qed.
End Live.

(** ** PC08: from a function contract to conformance

    A caller's step relation is written over the results a callee can
    return: [StepF g] uses the relation [g] between the callee's input
    and output.  The profile uses the model function [f].  A partial
    correctness contract says that every result the callee returns is
    the model's ([g x y -> y = f x]); with steps monotone in [g], the
    caller with the real callee conforms to the caller with the model,
    with every event kept ([contract_conforms]).

    What the contract does not give: a callee that crashes or does not
    return contributes no [g] pair, so the caller with the real callee
    has fewer steps there; that is conformance (finite traces), not
    progress.  A caller that has a step for a crash needs the callee's
    safety to rule it out ([contract_crash]: with a crash step the rule
    fails as soon as the callee can crash).  For the request-line parser
    the two halves are [ExRefine.parser_rc] (every return is the model's
    return code) and [ExParseLine.ex_safe] (no crash). *)
Section Contract.
  Variables (S E In Out : Type) (Init : S -> Prop).
  Variable StepF : (In -> Out -> Prop) -> S -> E -> S -> Prop.
  Hypothesis Mono : forall (g g' : In -> Out -> Prop), (forall x y, g x y -> g' x y) ->
    forall s e s', StepF g s e s' -> StepF g' s e s'.

  Definition graph (f : In -> Out) : In -> Out -> Prop := fun x y => y = f x.

  Theorem contract_sim (g : In -> Out -> Prop) (f : In -> Out) : (forall x y, g x y -> y = f x) ->
    ObsFwdSim S E S E E Init (StepF (graph f)) Init (StepF g) (@Some E) (@Some E) eq.
  Proof.
    intros Hg. split; [intros c Ic; exists c; split; [exact Ic|reflexivity]|].
    intros c a e c' _ <- St. exists [e], c'. split; [eapply STStep; [|apply STRefl]|split; reflexivity].
    apply (Mono g (graph f)); [exact Hg|exact St].
  Qed.

  Theorem contract_conforms (g : In -> Out -> Prop) (f : In -> Out) : (forall x y, g x y -> y = f x) ->
    Conforms S E S E E Init (StepF g) (@Some E) Init (StepF (graph f)) (@Some E).
  Proof. intros Hg. eapply conforms_sim. exact (contract_sim g f Hg). Qed.
End Contract.

Section Crash.
  (** A caller with one call and a crash step: [true] means the callee
      returned its model value, [false] that it crashed. *)
  Inductive cstep (g : unit -> bool -> Prop) : bool -> bool -> bool -> Prop :=
  | CallRet b : g tt b -> cstep g false b true.

  Theorem contract_crash :
    ~ Conforms bool bool bool bool bool (fun s => s = false) (cstep (fun _ b => True)) (@Some bool)
        (fun s => s = false) (cstep (graph unit bool (fun _ => true))) (@Some bool).
  Proof.
    intros H. destruct (H [false]) as (h & s & Hh & E).
    - exists [(false, false, true)], true. split; [|reflexivity].
      apply (HNext _ _ _ _ [] false false true); [apply HInit; reflexivity|constructor; exact I].
    - destruct Hh as [s Is|h s e s' Hh St].
      + discriminate E.
      + rewrite evs_app, proj_app in E. inversion St as [b Gb]; subst.
        unfold graph in Gb. subst. unfold proj in E. cbn in E.
        destruct (flat_map _ (evs h)) as [|x l]; cbn in E; [discriminate E|].
        injection E as _ E. destruct l; discriminate E.
  Qed.
End Crash.
