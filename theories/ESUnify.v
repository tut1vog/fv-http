(** * ES121-ES130 (file ESUnify): shared clients on a finite resource pool

    ES-V-D.  [ESShare] (clients, per-client FIFO dispatch onto logical
    connections) and [ESRes] (finite slots, generations, runtime log)
    both refine [ESPool]; that does not make a model with both safe.
    This file builds that model and obtains its properties from the two
    existing ones.

    ES122 the state [ust]: submissions and dispatches as in [ESShare],
    slots and the runtime log as in [ESRes]; retired connections are not
    kept.  ES123 [UStep]: the front end ([USubmit], [UDispatch]) reads
    submissions, dispatches and the chosen slot's connection; resource
    management ([UOpen], [UClose], [UReclaim], [UWipe]) and the back end
    read the slots only.
    ES125 [unify_res]: [aR] is an [INVCore.FwdSimStar] into [ESRes] (a
    dispatch is a front step and an assignment; a submission stutters).
    ES124 [unify_share]: [RS] is an [INVCore.FwdSimStar] into [ESShare];
    it carries an [ESRes.Sim] between [aR] and [ESShare.alpha], and each
    step is matched by lifting [ESRes.res_sim_step]'s pool step to
    [ESShare] ([pother_lift], [share_dispatch]); nothing of
    [ESRes.res_sim_step] is re-proved.
    ES126 [unify_paths]: through [ESShare] and through [ESRes], two
    composite simulations into [ESPool] ([INVCompose.fwdsim_star_compose]);
    [unify_obs], [unify_obs_full]: they are [INVCompose.Compatible] on the
    pool observation (requests, counter, the back-end requests committed
    in the log; with the reader contract, also the dispatch source each
    commit is attributed to).  This is back-end request commit
    attribution, not the attribution of HTTP responses to clients, which
    this model does not have (see [ESResp]).
    ES127-ES128 [unify_safe]: by [INVCompose.joint_bridge], from
    [ESShare.share_inv] on one side and [INVPool.res_prov_inv],
    [INVPool.res_amo_inv], [INVPool.res_ids_inv] on the other: every
    commit has a dispatched source and a client ([UProv]), no submission
    is the source of two commits ([UAMOSub]), (slot, generation, index) names a
    commit ([ESRes.RIds]); [unify_ids] the whole identity chain;
    [unify_sd], [unify_gen_isolation], [unify_lifecycle] from [ESRes].
    ES129 [unify_client_order]: one client's two requests on one
    (slot, generation) commit in the client's order;
    [ESUnifyWitness.unify_cross_slot]: on two slots they need not.

    No response, retry, multiplexing or migration.  Model only. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSpec ESRetry ESPool ESRes INVCore INVPool INVCompose ESShare.
Import ListNotations.

Lemma forall2_map_if {X Y Z} (Rl : X -> Y -> Prop) (Pr : X -> Prop) (f : X -> Z) (g : Y -> Z) l1 l2 :
  Forall2 Rl l1 l2 -> Forall Pr l1 -> (forall x y, Pr x -> Rl x y -> f x = g y) -> map f l1 = map g l2.
Proof.
  intros F. induction F as [|x y l1 l2 Hxy _ IH]; intros Fp H; [reflexivity|].
  inversion Fp as [|? ? Px Fp']; subst. cbn. rewrite (H x y Px Hxy), (IH Fp' H). reflexivity.
Qed.

Section Unify.
  Variables (A W Q Q' L : Type).
  Variables (wb : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop) (mr : mreader Q' A).
  Variable fwd : L -> W.
  Variable N : nat.

  Local Abbreviation Stp := (CompTrace.Step A W Q' wb P mr).
  Local Abbreviation got s := (s_got A W Q' s).
  Local Abbreviation rconn := (rconn A W Q').
  Local Abbreviation slot := (slot A W Q').
  Local Abbreviation lent := (lent Q').
  Local Abbreviation rst := (rst A W Q' L).
  Local Abbreviation pst := (pst A W Q' L).
  Local Abbreviation xst := (xst A W Q' L).
  Local Abbreviation SL := (SL A W Q').
  Local Abbreviation LE := (LE Q').
  Local Abbreviation ropen := (r_open A W Q').
  Local Abbreviation rbusy := (r_busy A W Q').
  Local Abbreviation rheld := (r_held A W Q').
  Local Abbreviation rgen := (r_gen A W Q').
  Local Abbreviation rreqs := (r_reqs A W Q').
  Local Abbreviation rs_ := (r_s A W Q').
  Local Abbreviation QSt := (QStep A W Q' L wb P mr fwd).
  Local Abbreviation QInit := (fun r : rst => r = rinit A W Q' L N).
  Local Abbreviation XSt := (XStep A W Q' L wb P mr fwd N).
  Local Abbreviation XInit := (fun x : xst => x = xinit A W Q' L).
  Local Abbreviation PSt := (PStep A W Q' L wb P mr fwd N).
  Local Abbreviation PInit := (fun z : pst => z = pinit A W Q' L).
  Local Abbreviation alpha := (alpha A W Q' L).

  (** ** ES122: the state *)
  Record ust := US { u_sub : list (nat * L); u_disp : list (nat * L); u_slots : list slot; u_log : list lent }.
  Definition uinit : ust := US [] [] (repeat (SL 0 None) N) [].

  Inductive uev := UESubmit (cl : nat) (r : L) | UEOpen (k : nat) | UEDispatch (k g : nat) | UERelease (k : nat)
                 | UEBack (k : nat) (e : CompTrace.ev W) | UEClose (k : nat) | UEReclaim (k : nat) | UEWipe (k : nat).

  (** ** ES123: the steps.  Front end: submit, dispatch.  Resources: open,
      close, reclaim, wipe.  Back end: release, back, commit. *)
  Inductive UStep : ust -> uev -> ust -> Prop :=
  | USubmit sb ds sl lg cl r : UStep (US sb ds sl lg) (UESubmit cl r) (US (sb ++ [(cl, r)]) ds sl lg)
  | UOpen sb ds sl lg k g : nth_error sl k = Some (SL g None) ->
      UStep (US sb ds sl lg) (UEOpen k) (US sb ds (upd sl k (SL (S g) (Some (rfresh A W Q' g)))) lg)
  | UDispatch sb ds sl lg k gn c g cl r s' : nth_error sl k = Some (SL gn (Some c)) -> ropen c = true -> rbusy c = false ->
      nth_error sb g = Some (cl, r) -> ~ In g (map fst ds) ->
      (forall g' r', g' < g -> nth_error sb g' = Some (cl, r') -> In g' (map fst ds)) ->
      Stp (rs_ c) (EWrite W (fwd r)) s' ->
      UStep (US sb ds sl lg) (UEDispatch k g) (US sb (ds ++ [(g, r)]) (upd sl k (SL gn (Some (rassign A W Q' c (length ds) s')))) lg)
  | URelease sb ds sl lg k g c : nth_error sl k = Some (SL g (Some c)) -> rbusy c = true ->
      UStep (US sb ds sl lg) (UERelease k) (US sb ds (upd sl k (SL g (Some (rrelease A W Q' c)))) lg)
  | UBack sb ds sl lg k g c e s' : nth_error sl k = Some (SL g (Some c)) -> bev W e -> Stp (rs_ c) e s' -> got s' = got (rs_ c) ->
      UStep (US sb ds sl lg) (UEBack k e) (US sb ds (upd sl k (SL g (Some (rmove A W Q' c s')))) lg)
  | UCommit sb ds sl lg k g c q s' : nth_error sl k = Some (SL g (Some c)) -> Stp (rs_ c) (ERead W) s' -> got s' = got (rs_ c) ++ [q] ->
      UStep (US sb ds sl lg) (UEBack k (ERead W)) (US sb ds (upd sl k (SL g (Some (rmove A W Q' c s'))))
        (lg ++ [LE k (rgen c) (length (got (rs_ c))) (nth_error (rreqs c) (length (got (rs_ c)))) q]))
  | UClose sb ds sl lg k g c : nth_error sl k = Some (SL g (Some c)) -> ropen c = true -> rbusy c = false ->
      UStep (US sb ds sl lg) (UEClose k) (US sb ds (upd sl k (SL g (Some (rclose A W Q' c)))) lg)
  | UReclaim sb ds sl lg k g c : nth_error sl k = Some (SL g (Some c)) -> ropen c = false -> rheld c = true ->
      UStep (US sb ds sl lg) (UEReclaim k) (US sb ds (upd sl k (SL g (Some (rreclaim A W Q' c)))) lg)
  | UWipe sb ds sl lg k g c : nth_error sl k = Some (SL g (Some c)) -> rheld c = false ->
      UStep (US sb ds sl lg) (UEWipe k) (US sb ds (upd sl k (SL g None)) lg).

  Local Abbreviation UInit := (fun u : ust => u = uinit).
  Local Abbreviation UReach := (Reach ust uev UInit UStep).

  (** ** ES125: into the resource pool *)
  Definition aR (u : ust) : rst := QS A W Q' L (map snd (u_disp u)) (length (u_disp u)) (u_slots u) (u_log u).

  Lemma ustep_res u e u' : UStep u e u' -> Star rst (rev W L) QSt (aR u) (aR u').
  Proof.
    destruct 1 as [sb ds sl lg cl r|sb ds sl lg k g Ek|sb ds sl lg k gn c g cl r s' Ek Ho Hb Eg Ng Hc Sw|sb ds sl lg k g c Ek Hb
                  |sb ds sl lg k g c e s' Ek Be Sb Gb|sb ds sl lg k g c q s' Ek Sr Gr|sb ds sl lg k g c Ek Ho Hb
                  |sb ds sl lg k g c Ek Ho Hh|sb ds sl lg k g c Ek Hh]; unfold aR; cbn [u_sub u_disp u_slots u_log].
    - apply StarRefl.
    - eapply StarStep; [eapply QOpen; exact Ek|apply StarRefl].
    - rewrite map_app, length_app. cbn [map length snd]. rewrite Nat.add_1_r.
      eapply StarStep; [apply QFront|]. eapply StarStep; [|apply StarRefl].
      eapply QAssign; [exact Ek|exact Ho|exact Hb| |exact Sw].
      rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map, Nat.sub_diag. reflexivity.
    - eapply StarStep; [eapply QRelease; [exact Ek|exact Hb]|apply StarRefl].
    - eapply StarStep; [eapply QBack; [exact Ek|exact Be|exact Sb|exact Gb]|apply StarRefl].
    - eapply StarStep; [eapply QCommit; [exact Ek|exact Sr|exact Gr]|apply StarRefl].
    - eapply StarStep; [eapply QClose; [exact Ek|exact Ho|exact Hb]|apply StarRefl].
    - eapply StarStep; [eapply QReclaim; [exact Ek|exact Ho|exact Hh]|apply StarRefl].
    - eapply StarStep; [eapply QWipe; [exact Ek|exact Hh]|apply StarRefl].
  Qed.

  Theorem unify_res : FwdSimStar rst (rev W L) ust uev QInit QSt UInit UStep (fun u r => r = aR u).
  Proof.
    split; [intros u ->; exists (rinit A W Q' L N); split; reflexivity|].
    intros u r e u' _ -> St. exists (aR u'). split; [exact (ustep_res u e u' St)|reflexivity].
  Qed.

  Theorem unify_qreach u : UReach u -> QReach A W Q' L wb P mr fwd N (aR u).
  Proof.
    intros H. destruct (sim_reach_star _ _ _ _ _ _ _ _ _ unify_res u H) as (r & Hr & ->).
    exact (proj2 (qreach_iff A W Q' L wb P mr fwd N _) Hr).
  Qed.

  (** ** ES124: into the shared pool *)
  Definition RS (u : ust) (x : xst) : Prop :=
    x_sub A W Q' L x = u_sub u /\ x_disp A W Q' L x = u_disp u /\ Sim A W Q' L N (aR u) (alpha x).

  Lemma pfront_inv z r z' : PSt z (PEFront W L r) z' ->
    z' = PS A W Q' L (p_reqs A W Q' L z ++ [r]) (p_next A W Q' L z) (p_conns A W Q' L z) (p_log A W Q' L z).
  Proof. intros H. inversion H; subst. reflexivity. Qed.

  Lemma passign_inv z i z' : PSt z (PEAssign W L i) z' ->
    exists c r s', nth_error (p_conns A W Q' L z) i = Some c /\ c_open A W Q' c = true /\ c_busy A W Q' c = false /\
      nth_error (p_reqs A W Q' L z) (p_next A W Q' L z) = Some r /\ Stp (c_s A W Q' c) (EWrite W (fwd r)) s' /\
      z' = PS A W Q' L (p_reqs A W Q' L z) (S (p_next A W Q' L z))
             (upd (p_conns A W Q' L z) i (cassign A W Q' c (p_next A W Q' L z) s')) (p_log A W Q' L z).
  Proof. intros H. inversion H; subst. cbn. do 3 eexists. repeat split; eassumption. Qed.

  (** A pool step other than a front step or an assignment is a step of [ESShare]. *)
  Lemma pother_lift x ev z' : PSt (alpha x) ev z' -> (forall r, ev <> PEFront W L r) -> (forall i, ev <> PEAssign W L i) ->
    exists e' x', XSt x e' x' /\ alpha x' = z' /\ x_sub A W Q' L x' = x_sub A W Q' L x /\ x_disp A W Q' L x' = x_disp A W Q' L x.
  Proof.
    destruct x as [sb ds cs lg]. intros H Nf Na. remember (alpha (XS A W Q' L sb ds cs lg)) as z0 eqn:Ez.
    destruct H as [rs n cs0 lg0 r0|rs n cs0 lg0 k Lk Fr|rs n cs0 lg0 i c r0 s' Ei Ho Hb Er Sw|rs n cs0 lg0 i c Ei Hb
                  |rs n cs0 lg0 i c e s' Ei Be Sb Gb|rs n cs0 lg0 i c q s' Ei Sr Gr|rs n cs0 lg0 i c Ei Ho Hb|rs n cs0 lg0 i c Ei Ho Hh];
      unfold ESShare.alpha in Ez; cbn in Ez; injection Ez as E1 E2 E3 E4; subst.
    - exfalso. exact (Nf r0 eq_refl).
    - do 2 eexists. split; [eapply XOpen; [exact Lk|exact Fr]|]. repeat split; reflexivity.
    - exfalso. exact (Na i eq_refl).
    - do 2 eexists. split; [eapply XRelease; [exact Ei|exact Hb]|]. repeat split; reflexivity.
    - do 2 eexists. split; [eapply XBack; [exact Ei|exact Be|exact Sb|exact Gb]|]. repeat split; reflexivity.
    - do 2 eexists. split; [eapply XCommit; [exact Ei|exact Sr|exact Gr]|]. repeat split; reflexivity.
    - do 2 eexists. split; [eapply XClose; [exact Ei|exact Ho|exact Hb]|]. repeat split; reflexivity.
    - do 2 eexists. split; [eapply XReclaim; [exact Ei|exact Ho|exact Hh]|]. repeat split; reflexivity.
  Qed.

  Lemma match_nfa r z er e' : Match A W Q' L r z er e' -> (forall a, er <> REFront W L a) -> (forall k, er <> REAssign W L k) ->
    (forall r0, e' <> PEFront W L r0) /\ (forall i, e' <> PEAssign W L i).
  Proof.
    intros Mt Hf Ha. split; intros ? ->; destruct er; cbn in Mt;
      first [contradiction|exact (Hf _ eq_refl)|exact (Ha _ eq_refl)].
  Qed.

  (** A resource step that is not a front step or an assignment. *)
  Lemma share_lift u x u' er : RS u x -> QSt (aR u) er (aR u') -> u_sub u' = u_sub u -> u_disp u' = u_disp u ->
    (forall a, er <> REFront W L a) -> (forall k, er <> REAssign W L k) -> exists x', Star xst (xev W L) XSt x x' /\ RS u' x'.
  Proof.
    intros (E1 & E2 & Sx) Sq Es Ed Hf Ha.
    destruct (res_sim_step A W Q' L wb P mr fwd N _ _ _ _ Sx Sq) as (z' & [(_ & ->)|(e' & Pz & Mt)] & Sz' & _).
    - exists x. split; [apply StarRefl|]. split; [congruence|]. split; [congruence|exact Sz'].
    - destruct (match_nfa _ _ _ _ Mt Hf Ha) as (Nf & Na). destruct (pother_lift x e' z' Pz Nf Na) as (e0 & x' & Sx' & Ea & F1 & F2).
      exists x'. split; [exact (StarStep _ _ _ x e0 x' x' Sx' (StarRefl _ _ _ x'))|].
      split; [congruence|]. split; [congruence|rewrite Ea; exact Sz'].
  Qed.

  (** A dispatch: [ESRes] matches it by a front step and an assignment,
      [ESRes.res_sim_step] maps both to the pool, the pool assignment
      gives the [ESShare] dispatch. *)
  Lemma share_dispatch sb ds sl lg k gn c g cl r s' x :
    RS (US sb ds sl lg) x -> nth_error sl k = Some (SL gn (Some c)) -> ropen c = true -> rbusy c = false ->
    nth_error sb g = Some (cl, r) -> ~ In g (map fst ds) -> (forall g' r', g' < g -> nth_error sb g' = Some (cl, r') -> In g' (map fst ds)) ->
    Stp (rs_ c) (EWrite W (fwd r)) s' ->
    exists x', Star xst (xev W L) XSt x x' /\ RS (US sb (ds ++ [(g, r)]) (upd sl k (SL gn (Some (rassign A W Q' c (length ds) s')))) lg) x'.
  Proof.
    intros (E1 & E2 & Sx) Ek Ho Hb Eg Ng Hc Sw. destruct x as [sb0 ds0 cs lg0]. cbn in E1, E2. subst sb0 ds0.
    assert (S1 : QSt (aR (US sb ds sl lg)) (REFront W L r) (QS A W Q' L (map snd ds ++ [r]) (length ds) sl lg)) by apply QFront.
    destruct (res_sim_step A W Q' L wb P mr fwd N _ _ _ _ Sx S1) as (z1 & [((k0 & Ew) & _)|(e1 & Pz1 & Mt1)] & Sz1 & _);
      [discriminate Ew|].
    destruct e1 as [r1|k1|i1|i1|i1 e1|i1|i1]; cbn in Mt1; try contradiction. subst r1. apply pfront_inv in Pz1. subst z1. cbn in Sz1.
    assert (S2 : QSt (QS A W Q' L (map snd ds ++ [r]) (length ds) sl lg) (REAssign W L k)
                     (aR (US sb (ds ++ [(g, r)]) (upd sl k (SL gn (Some (rassign A W Q' c (length ds) s')))) lg))).
    { unfold aR; cbn [u_disp u_slots u_log]. rewrite map_app, length_app. cbn [map length snd]. rewrite Nat.add_1_r.
      eapply QAssign; [exact Ek|exact Ho|exact Hb| |exact Sw].
      rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map, Nat.sub_diag. reflexivity. }
    destruct (res_sim_step A W Q' L wb P mr fwd N _ _ _ _ Sz1 S2) as (z2 & [((k0 & Ew) & _)|(e2 & Pz2 & Mt2)] & Sz2 & _);
      [discriminate Ew|].
    destruct e2 as [r2|k2|i|i|i e2|i|i]; cbn in Mt2; try contradiction. apply passign_inv in Pz2.
    destruct Pz2 as (c0 & r0 & s0 & Ei & Ho0 & Hb0 & Er & Sw0 & ->). cbn [p_reqs p_next p_conns p_log] in *.
    rewrite nth_error_app2 in Er by (rewrite length_map; lia). rewrite length_map, Nat.sub_diag in Er. cbn in Er.
    injection Er as <-.
    exists (XS A W Q' L sb (ds ++ [(g, r)]) (upd cs i (cassign A W Q' c0 (length ds) s0)) lg0).
    split; [eapply StarStep; [eapply XDispatch; eassumption|apply StarRefl]|].
    split; [reflexivity|]. split; [reflexivity|]. unfold ESShare.alpha; cbn [x_disp x_conns x_log].
    rewrite map_app, length_app. cbn [map length snd]. rewrite Nat.add_1_r. exact Sz2.
  Qed.

  Theorem unify_share : FwdSimStar xst (xev W L) ust uev XInit XSt UInit UStep RS.
  Proof.
    split.
    - intros u ->. exists (xinit A W Q' L). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|exact (sim_init A W Q' L N)].
    - intros u x e u' _ Rx St.
      destruct St as [sb ds sl lg cl r|sb ds sl lg k g Ek|sb ds sl lg k gn c g cl r s' Ek Ho Hb Eg Ng Hc Sw|sb ds sl lg k g c Ek Hb
                     |sb ds sl lg k g c e s' Ek Be Sb Gb|sb ds sl lg k g c q s' Ek Sr Gr|sb ds sl lg k g c Ek Ho Hb
                     |sb ds sl lg k g c Ek Ho Hh|sb ds sl lg k g c Ek Hh].
      + destruct x as [sb0 ds0 cs lg0]. destruct Rx as (E1 & E2 & Sx). cbn in E1, E2. subst sb0 ds0.
        exists (XS A W Q' L (sb ++ [(cl, r)]) ds cs lg0). split; [eapply StarStep; [apply XSubmit|apply StarRefl]|].
        split; [reflexivity|]. split; [reflexivity|exact Sx].
      + eapply share_lift; [exact Rx|eapply QOpen; exact Ek|reflexivity|reflexivity|intros ? E0; discriminate E0|intros ? E0; discriminate E0].
      + exact (share_dispatch sb ds sl lg k gn c g cl r s' x Rx Ek Ho Hb Eg Ng Hc Sw).
      + eapply share_lift; [exact Rx|eapply QRelease; [exact Ek|exact Hb]|reflexivity|reflexivity|intros ? E0; discriminate E0|intros ? E0; discriminate E0].
      + eapply share_lift; [exact Rx|eapply QBack; [exact Ek|exact Be|exact Sb|exact Gb]|reflexivity|reflexivity|intros ? E0; discriminate E0|intros ? E0; discriminate E0].
      + eapply share_lift; [exact Rx|eapply QCommit; [exact Ek|exact Sr|exact Gr]|reflexivity|reflexivity|intros ? E0; discriminate E0|intros ? E0; discriminate E0].
      + eapply share_lift; [exact Rx|eapply QClose; [exact Ek|exact Ho|exact Hb]|reflexivity|reflexivity|intros ? E0; discriminate E0|intros ? E0; discriminate E0].
      + eapply share_lift; [exact Rx|eapply QReclaim; [exact Ek|exact Ho|exact Hh]|reflexivity|reflexivity|intros ? E0; discriminate E0|intros ? E0; discriminate E0].
      + eapply share_lift; [exact Rx|eapply QWipe; [exact Ek|exact Hh]|reflexivity|reflexivity|intros ? E0; discriminate E0|intros ? E0; discriminate E0].
  Qed.

  Theorem unify_xreach u : UReach u -> exists x, Reach xst (xev W L) XInit XSt x /\ RS u x.
  Proof. intros H. exact (sim_reach_star _ _ _ _ _ _ _ _ _ unify_share u H). Qed.

  (** ** ES126: two paths into the pool, one observation *)
  Definition PathS : ust -> pst -> Prop := RComp pst xst (xev W L) ust XInit XSt RS (fun x z => z = alpha x).
  Definition PathR : ust -> pst -> Prop := RComp pst rst (rev W L) ust QInit QSt (fun u r => r = aR u) (Sim A W Q' L N).

  Theorem unify_paths :
    FwdSimStar pst (pev W L) ust uev PInit PSt UInit UStep PathS /\ FwdSimStar pst (pev W L) ust uev PInit PSt UInit UStep PathR.
  Proof.
    split; [exact (fwdsim_star_compose _ _ _ _ _ _ _ _ _ _ _ _ _ _ unify_share (share_fwdsim A W Q' L wb P mr fwd N))|].
    exact (fwdsim_star_compose _ _ _ _ _ _ _ _ _ _ _ _ _ _ unify_res (fwdsim_star _ _ _ _ _ _ _ _ _ (res_fwdsim A W Q' L wb P mr fwd N))).
  Qed.

  Lemma paths_sim u z : PathS u z \/ PathR u z -> Sim A W Q' L N (aR u) z.
  Proof. intros [(x & _ & (_ & _ & Sx) & ->)|(r & _ & -> & Sz)]; assumption. Qed.

  (** The pool observation: requests in order, the counter, the requests
      the back end read and committed ([Q'], not responses); [pobs_full]
      adds the dispatch source each commit is attributed to. *)
  Definition pobs (z : pst) : list L * nat * list Q' := (p_reqs A W Q' L z, p_next A W Q' L z, map snd (p_log A W Q' L z)).
  Definition uobs (u : ust) : list L * nat * list Q' := (map snd (u_disp u), length (u_disp u), map (l_q Q') (u_log u)).

  Definition psrc (z : pst) (a : nat * nat * Q') : option nat * Q' :=
    let '(i, k, q) := a in
    (match nth_error (p_conns A W Q' L z) i with Some c => nth_error (c_reqs A W Q' c) k | None => None end, q).
  Definition pobs_full (z : pst) : list L * nat * list (option nat * Q') :=
    (p_reqs A W Q' L z, p_next A W Q' L z, map (psrc z) (p_log A W Q' L z)).
  Definition uobs_full (u : ust) : list L * nat * list (option nat * Q') :=
    (map snd (u_disp u), length (u_disp u), map (fun e => (l_src Q' e, l_q Q' e)) (u_log u)).

  Lemma sim_obs u z : Sim A W Q' L N (aR u) z -> pobs z = uobs u.
  Proof.
    intros (Eq & En & _ & _ & Lg). unfold pobs, uobs. cbn in Eq, En, Lg. rewrite <- Eq, <- En. f_equal. symmetry.
    apply (forall2_map_if _ (fun _ => True) _ _ _ _ Lg); [apply Forall_forall; intros; exact Logic.I|].
    intros e [[i j] q] _ (c & _ & _ & _ & _ & Eq' & _). exact Eq'.
  Qed.

  Lemma sim_obs_full u z : Forall (fun e => l_src Q' e <> None) (u_log u) -> Sim A W Q' L N (aR u) z -> pobs_full z = uobs_full u.
  Proof.
    intros Fs (Eq & En & _ & _ & Lg). unfold pobs_full, uobs_full. cbn in Eq, En, Lg. rewrite <- Eq, <- En. f_equal. symmetry.
    apply (forall2_map_if _ _ _ _ _ _ Lg Fs). intros e [[i j] q] Hn (c & Ec & _ & _ & _ & Eq' & Hs). cbn. rewrite Ec, Eq'.
    destruct (l_src Q' e) as [g|] eqn:Eg; [rewrite (Hs g eq_refl); reflexivity|exfalso; exact (Hn eq_refl)].
  Qed.

  Theorem unify_obs : Compatible pst (pev W L) pst (pev W L) ust uev PInit PSt PInit PSt UInit UStep PathS PathR _ pobs pobs.
  Proof.
    apply (compatible_via _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pobs pobs uobs).
    - intros u z _ _ H. exact (sim_obs u z (paths_sim u z (or_introl H))).
    - intros u z _ _ H. exact (sim_obs u z (paths_sim u z (or_intror H))).
  Qed.

  Section Contract.
    Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).

    Theorem unify_obs_full : Compatible pst (pev W L) pst (pev W L) ust uev PInit PSt PInit PSt UInit UStep PathS PathR _ pobs_full pobs_full.
    Proof.
      apply (compatible_via _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pobs_full pobs_full uobs_full).
      - intros u z Hu _ H. exact (sim_obs_full u z (res_src A W Q Q' L wb view R P mr fwd N Hf Hs _ (unify_qreach u Hu)) (paths_sim u z (or_introl H))).
      - intros u z Hu _ H. exact (sim_obs_full u z (res_src A W Q Q' L wb view R P mr fwd N Hf Hs _ (unify_qreach u Hu)) (paths_sim u z (or_intror H))).
    Qed.

    (** ** ES127-ES128: safety from both abstractions *)
    Definition UProv (u : ust) : Prop :=
      forall m e, nth_error (u_log u) m = Some e ->
        exists p g cl r, l_src Q' e = Some p /\ nth_error (u_disp u) p = Some (g, r) /\ nth_error (u_sub u) g = Some (cl, r) /\
          R (l_q Q' e) (view (fwd r)).

    (** No submission is the source of two commits. *)
    Definition UAMOSub (u : ust) : Prop :=
      forall m m' e e' p p' g r r', nth_error (u_log u) m = Some e -> nth_error (u_log u) m' = Some e' ->
        l_src Q' e = Some p -> l_src Q' e' = Some p' -> nth_error (u_disp u) p = Some (g, r) -> nth_error (u_disp u) p' = Some (g, r') -> m = m'.

    Definition USafe (u : ust) : Prop := UProv u /\ UAMOSub u /\ RIds A W Q' L (aR u).

    Theorem unify_safe : Invariant ust uev UInit UStep USafe.
    Proof.
      apply (joint_bridge _ _ _ _ _ _ _ _ _ _ _ _ RS (fun u r => r = aR u) (SInv A W Q' L)
               (fun r => RProv A W Q Q' L view R fwd r /\ RAMO A W Q' L r /\ RIds A W Q' L r) _ unify_share unify_res
               (share_inv A W Q' L wb P mr fwd N)).
      - exact (inv_and _ _ _ _ _ _ (res_prov_inv A W Q Q' L wb view R P mr fwd N Hf Hs)
                 (inv_and _ _ _ _ _ _ (res_amo_inv A W Q Q' L wb view R P mr fwd N Hf Hs) (res_ids_inv A W Q' L wb P mr fwd N))).
      - intros u x r _ _ _ (E1 & E2 & _) -> (Ds & Du & _) (Pr & Am & Id). split; [|split; [|exact Id]].
        + intros m e Em. destruct (Pr m e Em) as (p & r & Ep & _ & Er & Rq). cbn in Er.
          destruct (nth_map_snd_inv _ _ _ Er) as (g & Eg). rewrite <- E2 in Eg.
          destruct (Ds p g r Eg) as (cl & Es). rewrite E1 in Es. rewrite E2 in Eg.
          exists p, g, cl, r. auto.
        + intros m m' e e' p p' g r0 r' Em Em' Ep Ep' Eg Eg'. rewrite <- E2 in Eg, Eg'.
          assert (p' = p) by exact (nth_error_in_nodup _ p' p g Du (nth_map_fst _ _ _ _ Eg') (nth_map_fst _ _ _ _ Eg)). subst p'.
          exact (Am m m' e e' p Em Em' Ep Ep').
    Qed.

    (** The identity chain of a commit: (slot, generation, index) and the
        dispatch position each name it; the dispatch names a submission,
        which (client, client-local index) names. *)
    Theorem unify_ids u m e : UReach u -> nth_error (u_log u) m = Some e ->
      exists p g cl r, l_src Q' e = Some p /\ nth_error (u_disp u) p = Some (g, r) /\ nth_error (u_sub u) g = Some (cl, r) /\
        R (l_q Q' e) (view (fwd r)) /\
        (forall m' e', nth_error (u_log u) m' = Some e' -> l_slot Q' e' = l_slot Q' e -> l_gen Q' e' = l_gen Q' e ->
           l_idx Q' e' = l_idx Q' e -> m' = m) /\
        (forall m' e' p' r', nth_error (u_log u) m' = Some e' -> l_src Q' e' = Some p' -> nth_error (u_disp u) p' = Some (g, r') -> m' = m) /\
        (forall g' r', nth_error (u_sub u) g' = Some (cl, r') -> cidx L (u_sub u) g' = cidx L (u_sub u) g -> g' = g).
    Proof.
      intros H Em. destruct (unify_safe u H) as (Pr & Am & Id). destruct (Pr m e Em) as (p & g & cl & r & Ep & Eg & Es & Rq).
      exists p, g, cl, r. split; [exact Ep|]. split; [exact Eg|]. split; [exact Es|]. split; [exact Rq|].
      split; [intros m' e' Em' E1 E2 E3; exact (Id m' m e' e Em' Em E1 E2 E3)|].
      split; [intros m' e' p' r' Em' Ep' Eg'; exact (Am m' m e' e p' p g r' r Em' Em Ep' Ep Eg' Eg)|].
      intros g' r' Es' Ec. exact (cidx_inj L _ g' g cl r' r Es' Es Ec).
    Qed.

    Theorem unify_sd (me : list A -> nat) (Hmf : MsgFaithful A W Q' wb P mr me) (Hne : forall w, P w -> wb w <> [])
      u k s x : UReach u -> nth_error (u_slots u) k = Some s -> s_conn A W Q' s = Some x ->
      exists t, SDMsg.Exec A W Q' wb P mr (rs_ x :: t) /\
        SmugglingFree (SDH1.ends A W wb (s_fwd A W Q' (rs_ x))) (recf A W Q' (rs_ x :: t)) (recm A W Q' wb me (rs_ x :: t)).
    Proof. intros H Ek Ex. exact (res_sd A W Q Q' L wb view R P mr fwd N Hf Hs me Hmf Hne _ k s x (unify_qreach u H) Ek Ex). Qed.
  End Contract.

  Theorem unify_gen_isolation u k s x : UReach u -> nth_error (u_slots u) k = Some s -> s_conn A W Q' s = Some x ->
    exists t, SDMsg.Exec A W Q' wb P mr (rs_ x :: t).
  Proof. intros H Ek Ex. exact (res_gen_isolation A W Q' L wb P mr fwd N _ k s x (unify_qreach u H) Ek Ex). Qed.

  Theorem unify_lifecycle u k s x : UReach u -> nth_error (u_slots u) k = Some s -> s_conn A W Q' s = Some x ->
    (rbusy x = true -> ropen x = true) /\ (ropen x = true -> rheld x = true) /\ rgen x < s_gen A W Q' s /\ k < N.
  Proof. intros H Ek Ex. exact (res_lifecycle A W Q' L wb P mr fwd N _ k s x (unify_qreach u H) Ek Ex). Qed.

  (** Dispatch is per-client FIFO and no submission is dispatched twice. *)
  Theorem unify_dispatch u : UReach u -> NoDup (map fst (u_disp u)) /\
    (forall p p' g g' r r' cl r1 r2, nth_error (u_disp u) p = Some (g, r) -> nth_error (u_disp u) p' = Some (g', r') ->
       nth_error (u_sub u) g = Some (cl, r1) -> nth_error (u_sub u) g' = Some (cl, r2) -> g < g' -> p < p').
  Proof.
    intros H. destruct (unify_xreach u H) as (x & Hx & (E1 & E2 & _)). destruct (share_inv A W Q' L wb P mr fwd N x Hx) as (_ & Du & _ & Cf & _).
    rewrite <- E1, <- E2. split; [exact Du|exact Cf].
  Qed.

  (** ** ES129: per-client order on one (slot, generation) *)
  Theorem unify_client_order u m m' e e' p p' g g' r r' cl r1 r2 : UReach u ->
    nth_error (u_log u) m = Some e -> nth_error (u_log u) m' = Some e' -> l_slot Q' e = l_slot Q' e' -> l_gen Q' e = l_gen Q' e' ->
    l_src Q' e = Some p -> l_src Q' e' = Some p' -> nth_error (u_disp u) p = Some (g, r) -> nth_error (u_disp u) p' = Some (g', r') ->
    nth_error (u_sub u) g = Some (cl, r1) -> nth_error (u_sub u) g' = Some (cl, r2) -> g < g' -> m < m'.
  Proof.
    intros H Em Em' Esl Egn Ep Ep' Eg Eg' Es Es' Lt. destruct (unify_xreach u H) as (x & Hx & (E1 & E2 & (_ & _ & _ & _ & Lg))).
    cbn in Lg. destruct (forall2_nth_l _ _ _ m e Lg Em) as ([[i j] q] & Ea & (c & Ec & H1 & H2 & H3 & H4 & H5)).
    destruct (forall2_nth_l _ _ _ m' e' Lg Em') as ([[i' j'] q'] & Ea' & (c' & Ec' & H1' & H2' & H3' & H4' & H5')).
    cbn in Ec, Ec', H2, H2'.
    assert (i' = i) by exact (gen_inj A W Q' _ i' i c' c Ec' Ec ltac:(congruence) ltac:(congruence)). subst i'.
    rewrite Ec in Ec'. injection Ec' as <-.
    rewrite <- E1 in Es, Es'. rewrite <- E2 in Eg, Eg'.
    exact (share_client_order A W Q' L wb P mr fwd N x m m' i j j' q q' c p p' g g' r r' cl r1 r2 Hx Ea Ea' Ec (H5 p Ep) (H5' p' Ep') Eg Eg' Es Es' Lt).
  Qed.
  (** ** INV12, INV19: the unified model's invariants, classified *)
  Definition UFifo (u : ust) : Prop := NoDup (map fst (u_disp u)) /\
    (forall p p' g g' r r' cl r1 r2, nth_error (u_disp u) p = Some (g, r) -> nth_error (u_disp u) p' = Some (g', r') ->
       nth_error (u_sub u) g = Some (cl, r1) -> nth_error (u_sub u) g' = Some (cl, r2) -> g < g' -> p < p').
  Definition ULife (u : ust) : Prop := forall k s x, nth_error (u_slots u) k = Some s -> s_conn A W Q' s = Some x ->
    (rbusy x = true -> ropen x = true) /\ (ropen x = true -> rheld x = true) /\ rgen x < s_gen A W Q' s /\ k < N.
  Definition ULocal (u : ust) : Prop := forall k s x, nth_error (u_slots u) k = Some s -> s_conn A W Q' s = Some x ->
    exists t, SDMsg.Exec A W Q' wb P mr (rs_ x :: t).

  (** INV21: execution legality ([ULocal]: each live connection runs a
      legal connection execution) is not SD boundary safety; the latter is
      [USD] ([unify_sd]) and needs the message contract. *)
  Definition USD (me : list A -> nat) (u : ust) : Prop :=
    forall k s x, nth_error (u_slots u) k = Some s -> s_conn A W Q' s = Some x ->
      exists t, SDMsg.Exec A W Q' wb P mr (rs_ x :: t) /\
        SmugglingFree (SDH1.ends A W wb (s_fwd A W Q' (rs_ x))) (recf A W Q' (rs_ x :: t)) (recm A W Q' wb me (rs_ x :: t)).
  (** Semantic consistency: the request the back end read and committed
      agrees ([R]) with the request forwarded for its source. *)
  Definition USem (u : ust) : Prop :=
    forall m e, nth_error (u_log u) m = Some e -> exists p g r, l_src Q' e = Some p /\ nth_error (u_disp u) p = Some (g, r) /\
      R (l_q Q' e) (view (fwd r)).

  Section Classes.
    Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).
    Variable me : list A -> nat.
    Hypotheses (Hmf : MsgFaithful A W Q' wb P mr me) (Hne : forall w, P w -> wb w <> []).

    (** No authorisation property is modelled: [select KAuth] is empty.
        INV21: [ULocal] is execution legality ([KExec]), [USD] is SD
        boundary safety ([KBound]), [USem] is semantic consistency
        ([KSem]). *)
    Definition UClasses : list (cprop ust) :=
      [(KProv, UProv); (KIdent, UAMOSub); (KIdent, fun u => RIds A W Q' L (aR u)); (KOrder, UFifo); (KLife, ULife);
       (KExec, ULocal); (KSem, USem); (KBound, USD me)].

    Theorem unify_classes : Invariant ust uev UInit UStep (AllK ust UClasses).
    Proof.
      apply (proj2 (inv_allk _ _ _ _ _)). apply Forall_forall. intros pr Ip.
      destruct Ip as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]; cbn [snd]; intros u H.
      - exact (proj1 (unify_safe Hf Hs u H)).
      - exact (proj1 (proj2 (unify_safe Hf Hs u H))).
      - exact (proj2 (proj2 (unify_safe Hf Hs u H))).
      - exact (unify_dispatch u H).
      - intros k s x Ek Ex. exact (unify_lifecycle u k s x H Ek Ex).
      - intros k s x Ek Ex. exact (unify_gen_isolation u k s x H Ek Ex).
      - intros m e Em. destruct (proj1 (unify_safe Hf Hs u H) m e Em) as (p & g & cl & r & Ep & Eg & _ & Rq). exists p, g, r. auto.
      - intros k s x Ek Ex. exact (unify_sd Hf Hs me Hmf Hne u k s x H Ek Ex).
    Qed.

    Theorem unify_no_auth : select ust KAuth UClasses = [].
    Proof. reflexivity. Qed.

    (** The three classes are kept apart. *)
    Theorem unify_kinds_apart : map fst UClasses = [KProv; KIdent; KIdent; KOrder; KLife; KExec; KSem; KBound]%list /\
      length (select ust KExec UClasses) = 1 /\ length (select ust KBound UClasses) = 1 /\ length (select ust KSem UClasses) = 1.
    Proof. repeat split; reflexivity. Qed.
  End Classes.
End Unify.
