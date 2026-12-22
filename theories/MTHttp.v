(** * MT21–MT29 (file MTHttp): the HTTP/1.1 back-end research universe and the Profile v3 back-end space

    MT21, the universe [H1 Q].  The research domain is HTTP/1.1
    connection components in the back-end role: anything that reads the
    byte stream a front end forwards on one port.
    - An implementation [HComp] is a concrete labelled transition system
      of its own: state and event types, initial states, steps, a label
      map [hlab] into the back-end port events [PCComp.bev] (receive a
      forwarded write, deliver bytes, read and commit requests, close),
      and a deployment environment [henv] on its own states.  It is not a
      Profile: nothing in [HComp] mentions [PCComp.BStep], a reader or
      P3.  The domain [HDom] asks the environment to be closed backwards
      along steps (as [PCEvid.EnvBack]); it says nothing about safety.
    - Contexts [hctx]: [CAlone] (the component alone at its port) and
      [CFront f] (a fixed front end, the nginx reference component
      [PCComp.NStep] with parameters [f], composed with the component on
      the forwarding port by [PCCore.Par]).  Both have one slot: the
      front end is part of the context, not a second slot (MT22).
    - Executions are finite runs that stay in the environment
      ([hstepE]); the common observation [hobs] is the port-level event
      sequence [list (pev nev bev)]: in [CAlone] the component's labels
      ([PR]), in [CFront f] the front end's events, the component's
      labels and the synchronised forwards ([PS]) (MT23).
    - The criterion [Q] on [hobs] is a parameter fixed with the universe.

    MT24, the candidate space [P3B].  A profile is a reader
    [mr : mreader request byte]; its behaviour is the back-end component
    [PCComp.BStep mr] (the RFC-style back end of the joint profile
    [PCChain.JStepL]); [ptrace] is its finite observed trace in each
    context, with the same composition.  This is a subspace of Profile
    v3: [p3_alone] reads the [CAlone] traces as the ordered observations
    [P3Ord.OObs] of [P3PC.lsp].  Readers are functions on bytes, so a
    profile is first-order data when its reader is a closed term (the
    HAProxy reader [HapFull.hap_full_mr] is).

    MT25–MT26, over-approximation.  [SimTo c mr]: an observational
    forward simulation ([INVEvent.ObsFwdSim]) of the component's
    environment-restricted steps by [BStep mr].  [simto_over]: [SimTo]
    is a [CompOver] relation in both contexts; the [CFront] case is the
    substitution theorem [PCComp.subst_r].  [evidence_then_sim] composes
    a [PCEvid.Evidence] with a simulation of the intermediate model.
    MTHttpHap instantiates it with the staged HAProxy connection.

    MT27, contextual equivalence.  [ice_alone]: [ICE] components have
    the same [CAlone] traces (the alone context already separates trace
    classes).  [stutter_alone] and [stutter_front]: adding silent
    self-loops (a new silent event whose step leaves the state
    unchanged, [None => s' = s]) changes no observation in any context,
    so a component and its self-loop variant are [ICE] ([stutter_ice]).
    This is invariance under silent self-loops only.  A silent step that
    changes the state (HAProxy's stage calls change the stage and the
    buffer) can change what is observed later: [silent_move_visible].
    Whether a component with state-changing internal steps is [ICE] to
    another is answered by port-trace equality ([MTHttpCompose.ice_iff_traceeq]).

    MT28, obligations.  [simto_dom] (DomPreserving), [simto_over]
    (CompOver); [h1_simto_not_total]: no profile simulates [cdlv], a
    component whose first observed event delivers bytes that were never
    sent.  That is a statement about the relation [SimTo] only.  MT-F08:
    [cdlv_witness]: [cdlv] has an alone observation that no profile of
    [P3B] produces, so by [MTExpressiveness.witness_not_over] no relation
    at all over-approximates on the full domain ([h1_not_overapprox])
    and the full domain is not expressive ([h1_not_expressive]).  [HComp]
    admits arbitrary state machines over the port labels, more than
    HTTP back ends: [cdlv] reports a delivery on an empty connection.  The
    result does not say that Profile v3 fails to express real HTTP
    implementations.

    MT-F09, non-emptiness.  [HDom] is a condition on the environment
    only.  [HasInit] (an initial state) and [HasExec] (a non-empty alone
    port trace) are separate obligations: [cnone] is in the domain with
    no initial state, every profile simulates it and it has no trace in
    any context ([dom_not_init]); [cidle] has an initial state and no
    step ([init_not_exec]); [exec_init]: [HasExec] implies [HasInit].

    MT29, reverse direction.  [rev_alone_under]: a reverse inclusion of
    finite traces gives [CompUnder] in [CAlone]; [exact_alone]: in
    [CAlone] exactness is equality of trace sets.  For [CFront] the
    reverse direction needs a simulation of the profile by the
    component's visible steps; that is recorded as an open obligation in
    docs/mt-v3.md.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace INVCore INVEvent
  PCCore PCChain PCComp PCEvid P3Core P3Ord P3PC MTUniverse MTSemantics MTContext MTExpressiveness MTEquivalence MTPortTrace.
Import ListNotations.

Definition pst : Type := CompTrace.st byte qwrite request.
Definition hobs : Type := list (pev nev bev).

(** ** MT21: implementations *)
Record HComp := HC {
  hs : Type;
  he : Type;
  hinit : hs -> Prop;
  hstep : hs -> he -> hs -> Prop;
  hlab : he -> option bev;
  henv : hs -> Prop }.

Definition hstepE (c : HComp) : hs c -> he c -> hs c -> Prop := fun s e s' => hstep c s e s' /\ henv c s'.

Definition HDom (c : HComp) : Prop := forall s e s', hstep c s e s' -> henv c s' -> henv c s.

(** The fixed front end of a context. *)
Record FrontPar := FP { f_lim : nat; f_early : bytes -> bytes -> bool; f_hostv : bytes; f_buf : bool; f_part : bytes -> list bytes }.
Inductive hctx := CAlone | CFront (f : FrontPar).

Definition fstep (f : FrontPar) := NStep (f_lim f) (f_early f) (f_hostv f).
Definition fout (f : FrontPar) := nout (f_hostv f) (f_buf f) (f_part f).
Definition AlP (f : FrontPar) := PAlone1 nev qwrite (fout f).
Definition AlB := PAlone2 bev qwrite bin.
Definition SyB (f : FrontPar) := PSync nev bev qwrite (fout f) bin.

Definition cpar (c : HComp) (f : FrontPar) :=
  Par pst nev (hs c) (he c) (fstep f) (hstepE c) (AlP f) (AloneCR (he c) bev (hlab c) AlB) (SyncCR nev (he c) bev (hlab c) (SyB f)).

Definition ctrace (c : HComp) (C : hctx) (t : hobs) : Prop :=
  match C with
  | CAlone => exists t0, FinTrace (hs c) (he c) bev (hinit c) (hstepE c) (hlab c) t0 /\ t = map PR t0
  | CFront f => FinTrace (pst * hs c) (pev nev (he c)) (pev nev bev) (ParInit pst (hs c) SInit (hinit c))
                  (cpar c f) (par_oCR nev (he c) bev (hlab c)) t
  end.

Definition H1 (Q : hobs -> Prop) : Universe := {|
  Impl := HComp; InDom := HDom; Env := unit; EnvOK := fun _ => True;
  Ctx := hctx; arity := fun _ => 1; LegalCtx := fun _ => True;
  ITr := hobs; IExec := fun C cs _ t => match cs with [c] => ctrace c C t | _ => False end;
  Ob := hobs; obsI := fun t => t; Crit := Q |}.

(** ** MT24: the back-end Profile space *)
Definition rdr : Type := mreader request byte.

Definition ppar (mr : rdr) (f : FrontPar) :=
  Par pst nev pst bev (fstep f) (BStep mr) (AlP f) AlB (SyB f).

Definition ptrace (mr : rdr) (C : hctx) (t : hobs) : Prop :=
  match C with
  | CAlone => exists t0, FinTrace pst bev bev SInit (BStep mr) (@Some bev) t0 /\ t = map PR t0
  | CFront f => FinTrace (pst * pst) (pev nev bev) (pev nev bev) (ParInit pst pst SInit SInit) (ppar mr f) (@Some (pev nev bev)) t
  end.

Definition P3B (Q : hobs -> Prop) : ProfileSpace (H1 Q) :=
  Build_ProfileSpace (H1 Q) rdr (fun _ => True) hobs
    (fun C ps _ t => match ps with [p] => ptrace p C t | _ => False end) (fun t => t).

(** The [CFront] profile composition is the PC split of the joint profile
    [JStepL]: same finite traces ([PCComp.chain_par_traces]). *)
Theorem ppar_is_parchain mr f :
  ppar mr f = ParChain (f_lim f) (f_early f) (f_hostv f) (f_buf f) (f_part f) mr.
Proof. reflexivity. Qed.

(** P3 reading of the alone traces. *)
Definition bio (b : bev) : qwrite + bev := match b with BRecv w => inl w | _ => inr b end.

Theorem p3_alone mr t :
  (exists t0, FinTrace pst bev bev SInit (BStep mr) (@Some bev) t0 /\ t = map bio t0) <->
  OObs (lsp SInit (BStep mr) (@Some bev) bio) t.
Proof.
  rewrite (oobs_fintrace pst bev bev qwrite bev SInit (BStep mr) (@Some bev) bio t).
  split; intros (t0 & F & E); exists t0; auto.
Qed.

(** ** MT22: legal compositions *)
Section Legal.
  Variable Q : hobs -> Prop.

  Theorem h1_legal C cs : @LegalI (H1 Q) C cs tt <-> exists c, cs = [c] /\ HDom c.
  Proof.
    split.
    - intros (_ & _ & L & D & _). destruct cs as [|c [|c' cs]]; try discriminate L.
      inversion D. exists c. auto.
    - intros (c & -> & D). refine (conj Logic.I (conj (le_n _) (conj eq_refl (conj _ Logic.I)))). constructor; [exact D|constructor].
  Qed.

  Theorem p3b_legal C ps : @LegalP (H1 Q) (P3B Q) C ps tt <-> exists p, ps = [p].
  Proof.
    split.
    - intros (_ & _ & L & _ & _). destruct ps as [|p [|p' ps]]; try discriminate L. exists p. reflexivity.
    - intros (p & ->). refine (conj Logic.I (conj (le_n _) (conj eq_refl (conj _ Logic.I)))). repeat constructor.
  Qed.
End Legal.

(** ** MT25–MT26: simulation and over-approximation *)
Definition SimTo (c : HComp) (mr : rdr) : Prop :=
  exists Rel, ObsFwdSim pst bev (hs c) (he c) bev SInit (BStep mr) (hinit c) (hstepE c) (@Some bev) (hlab c) Rel.

Section Over.
  Variable Q : hobs -> Prop.

  Theorem simto_dom : DomPreserving (U := H1 Q) (PS := P3B Q) SimTo.
  Proof. intros c p _ _. exact Logic.I. Qed.

  Theorem simto_ctx c mr C t : SimTo c mr -> ctrace c C t -> ptrace mr C t.
  Proof.
    intros (Rel & S). destruct C as [|f].
    - intros (t0 & F & ->). exists t0. split; [|reflexivity].
      exact (conforms_sim (hs c) (he c) pst bev bev (hinit c) (hstepE c) (hlab c) SInit (BStep mr) (@Some bev) Rel S t0 F).
    - intros F. exact (subst_r pst nev (hs c) (he c) pst bev SInit (fstep f) (hinit c) (hstepE c) (hlab c)
        SInit (BStep mr) (AlP f) AlB (SyB f) Rel S t F).
  Qed.

  Theorem simto_over : CompOver (U := H1 Q) (PS := P3B Q) SimTo.
  Proof.
    intros C cs ps e L F o (t & T & <-). destruct cs as [|c [|c' cs]]; try destruct T.
    inversion F as [|? p ? ps' Sp Fr]; subst. inversion Fr; subst.
    exists t. split; [exact (simto_ctx c p C t Sp T)|reflexivity].
  Qed.

  (** Model safety transfers to the implementation in every context. *)
  Theorem simto_safe C c p : SimTo c p -> @LegalI (H1 Q) C [c] tt ->
    PSafe (U := H1 Q) (PS := P3B Q) C [p] tt -> ISafe (U := H1 Q) C [c] tt.
  Proof.
    intros S L P t T. apply (P t). exact (simto_ctx c p C t S T).
  Qed.
End Over.

(** An [Evidence] against an intermediate model, followed by a simulation
    of that model's steps in its domain [DM] by [BStep mr]. *)
Section Then.
  Variables (SI EI SM EM : Type) (InitI : SI -> Prop) (StepI : SI -> EI -> SI -> Prop) (lab : EI -> option EM).
  Variables (InitM : SM -> Prop) (StepM : SM -> EM -> SM -> Prop) (pi : SI -> SM) (Inv Env : SI -> Prop).
  Variables (DM : SM -> Prop) (lab2 : EM -> option bev) (mr : rdr) (Rel2 : SM -> pst -> Prop).

  Theorem evidence_then_sim :
    Evidence SI EI SM EM InitI StepI lab InitM StepM pi Inv Env -> (forall i, Env i -> DM (pi i)) ->
    ObsFwdSim pst bev SM EM bev SInit (BStep mr) InitM (fun m l m' => StepM m l m' /\ DM m') (@Some bev) lab2 Rel2 ->
    ObsFwdSim pst bev SI EI bev SInit (BStep mr) InitI (fun i e i' => StepI i e i' /\ Env i') (@Some bev)
      (obind EI EM bev lab lab2) (fun i a => Inv i /\ Rel2 (pi i) a).
  Proof.
    intros [Hi Hn Ho _] Hd (S2i & S2s). split.
    - intros i Ii. destruct (Hi i Ii) as (Im & Vi). destruct (S2i (pi i) Im) as (a & Ia & Ra). exists a. auto.
    - intros i a e i' Ra' (Vi & R2) (St & Ei). destruct (lab e) as [v|] eqn:L.
      + destruct (Ho i e i' v Vi St Ei L) as (Sm & Vi').
        destruct (S2s (pi i) a v (pi i') Ra' R2 (conj Sm (Hd i' Ei))) as (es & a' & Sa & R2' & E).
        exists es, a'. split; [exact Sa|split; [split; [exact Vi'|exact R2']|]].
        rewrite E. unfold proj, obind. cbn. rewrite L. reflexivity.
      + destruct (Hn i e i' Vi St Ei L) as (Ep & Vi'). exists [], a. split; [apply STRefl|].
        split; [split; [exact Vi'|rewrite Ep; exact R2]|]. unfold proj, obind. cbn. rewrite L. reflexivity.
  Qed.
End Then.

(** ** MT27: contextual equivalence *)
Section Equiv.
  Variable Q : hobs -> Prop.

  Theorem ice_alone c d : ICE (U := H1 Q) c d -> forall t, ctrace c CAlone t <-> ctrace d CAlone t.
  Proof.
    intros (Dc & Dd & H) t. assert (L : @LegalI (H1 Q) CAlone ([] ++ c :: []) tt) by (apply h1_legal; exists c; auto).
    specialize (H CAlone [] [] tt L t). cbn in H. split.
    - intros T. destruct (proj1 H (ex_intro _ t (conj T eq_refl))) as (u & U & <-). exact U.
    - intros T. destruct (proj2 H (ex_intro _ t (conj T eq_refl))) as (u & U & <-). exact U.
  Qed.

  (** Silent stuttering. *)
  Definition stutter (c : HComp) : HComp :=
    HC (hs c) (option (he c)) (hinit c)
      (fun s e s' => match e with Some e0 => hstep c s e0 s' | None => s' = s end)
      (fun e => match e with Some e0 => hlab c e0 | None => None end) (henv c).

  Lemma stutter_dom c : HDom c -> HDom (stutter c).
  Proof. intros D s [e|] s' St E; [exact (D s e s' St E)|cbn in St; subst; exact E]. Qed.

  (** Runs of [c] are runs of the stutter with the same labels. *)
  Lemma run_up (S E S' E' O : Type) (Init : S -> Prop) (Step : S -> E -> S -> Prop) (Step' : S -> E' -> S -> Prop)
      (o : E -> option O) (o' : E' -> option O) (f : E -> E') :
    (forall s e s', Step s e s' -> Step' s (f e) s') -> (forall e, o' (f e) = o e) ->
    forall h s, HReach S E Init Step h s -> exists h', HReach S E' Init Step' h' s /\ proj O o' (evs h') = proj O o (evs h).
  Proof.
    intros Hs Ho h s R. induction R as [s Is|h s e s' R IH St].
    - exists []. split; [apply HInit; exact Is|reflexivity].
    - destruct IH as (h' & R' & Eh). exists (h' ++ [(s, f e, s')]). split; [apply HNext; [exact R'|exact (Hs _ _ _ St)]|].
      rewrite !evs_app, !proj_app, Eh. f_equal. unfold proj. cbn. rewrite Ho. reflexivity.
  Qed.

  (** Runs of the stutter drop to runs of [c]. *)
  Lemma run_down (S E E' O : Type) (Init : S -> Prop) (Step : S -> E -> S -> Prop) (Step' : S -> E' -> S -> Prop)
      (o : E -> option O) (o' : E' -> option O) :
    (forall s e' s', Step' s e' s' -> (s' = s /\ o' e' = None) \/ exists e, Step s e s' /\ o e = o' e') ->
    forall h' s, HReach S E' Init Step' h' s -> exists h, HReach S E Init Step h s /\ proj O o (evs h) = proj O o' (evs h').
  Proof.
    intros Hs h' s R. induction R as [s Is|h' s e' s' R IH St].
    - exists []. split; [apply HInit; exact Is|reflexivity].
    - destruct IH as (h & Rh & Eh). rewrite evs_app, proj_app, <- Eh.
      destruct (Hs _ _ _ St) as [(-> & On)|(e & Se & Oe)].
      + exists h. split; [exact Rh|]. replace (proj O o' (evs [(s, e', s)])) with (@nil O) by (unfold proj; cbn; rewrite On; reflexivity).
        rewrite app_nil_r. reflexivity.
      + exists (h ++ [(s, e, s')]). split; [apply HNext; [exact Rh|exact Se]|].
        rewrite evs_app, proj_app. f_equal. unfold proj. cbn. rewrite Oe. reflexivity.
  Qed.

  Theorem stutter_alone c t : ctrace c CAlone t <-> ctrace (stutter c) CAlone t.
  Proof.
    split; intros (t0 & (h & s & R & E) & ->); exists t0; split; try reflexivity.
    - destruct (run_up (hs c) (he c) (hs c) (option (he c)) bev (hinit c) (hstepE c) (hstepE (stutter c))
        (hlab c) (hlab (stutter c)) Some (fun s e s' St => St) (fun e => eq_refl) h s R) as (h' & R' & E').
      exists h', s. split; [exact R'|etransitivity; [exact E'|exact E]].
    - destruct (run_down (hs c) (he c) (option (he c)) bev (hinit c) (hstepE c) (hstepE (stutter c))
        (hlab c) (hlab (stutter c))) with (h' := h) (s := s) as (h0 & R0 & E0); [|exact R|].
      + intros x [e|] x' (St & Ex); [right; exists e; split; [split; assumption|reflexivity]|left; cbn in St; split; [exact St|reflexivity]].
      + exists h0, s. split; [exact R0|etransitivity; [exact E0|exact E]].
  Qed.

  Definition pmap (c : HComp) (x : pev nev (he c)) : pev nev (he (stutter c)) :=
    match x with PL p => PL p | PR e => PR (Some e) | PS p e => PS p (Some e) end.

  Theorem stutter_front c f t : ctrace c (CFront f) t <-> ctrace (stutter c) (CFront f) t.
  Proof.
    split; intros (h & s & R & <-).
    - destruct (run_up (pst * hs c) (pev nev (he c)) (pst * hs c) (pev nev (he (stutter c))) (pev nev bev)
        (ParInit pst (hs c) SInit (hinit c)) (cpar c f) (cpar (stutter c) f)
        (par_oCR nev (he c) bev (hlab c)) (par_oCR nev (he (stutter c)) bev (hlab (stutter c))) (pmap c)) with (h := h) (s := s)
        as (h' & R' & E'); [| |exact R|exists h', s; split; [exact R'|exact E']].
      + intros x p x' St. destruct St as [s1 s1' s2 e Al Sc|s1 s2 s2' e Al Sc|s1 s1' s2 s2' e1 e2 Sy S1 S2].
        * apply ParL; assumption.
        * apply ParR; [exact Al|exact Sc].
        * apply ParS; [exact Sy|exact S1|exact S2].
      + intros [p|e|p e]; reflexivity.
    - destruct (run_down (pst * hs c) (pev nev (he c)) (pev nev (he (stutter c))) (pev nev bev)
        (ParInit pst (hs c) SInit (hinit c)) (cpar c f) (cpar (stutter c) f)
        (par_oCR nev (he c) bev (hlab c)) (par_oCR nev (he (stutter c)) bev (hlab (stutter c)))) with (h' := h) (s := s)
        as (h0 & R0 & E0); [|exact R|exists h0, s; split; [exact R0|exact E0]].
      intros x p x' St. destruct St as [s1 s1' s2 e Al Sc|s1 s2 s2' [e|] Al (Sc & Ex)|s1 s1' s2 s2' e1 [e2|] Sy S1 (S2 & Ex)].
      + right. exists (PL e). split; [apply ParL; assumption|reflexivity].
      + right. exists (PR e). split; [apply ParR; [exact Al|split; assumption]|reflexivity].
      + left. cbn in Sc. subst. split; reflexivity.
      + right. exists (PS e1 e2). split; [apply ParS; [exact Sy|exact S1|split; assumption]|reflexivity].
      + destruct Sy.
  Qed.

  Theorem stutter_ice c : HDom c -> ICE (U := H1 Q) c (stutter c).
  Proof.
    intros D. split; [exact D|split; [exact (stutter_dom c D)|]]. intros C l r e L o.
    apply h1_legal in L as (c0 & E & _). destruct l as [|x [|y l]]; [|discriminate E|discriminate E].
    cbn in E. injection E as E1 E2. subst r c0. cbn. split; intros (t & T & <-); exists t; (split; [|reflexivity]).
    - destruct C as [|f]; [exact (proj1 (stutter_alone c t) T)|exact (proj1 (stutter_front c f t) T)].
    - destruct C as [|f]; [exact (proj2 (stutter_alone c t) T)|exact (proj2 (stutter_front c f t) T)].
  Qed.
End Equiv.

(** ** MT28: Total fails on the full domain *)
Section NotTotal.
  Variable Q : hobs -> Prop.

  (** One step: deliver five bytes, nothing sent before. *)
  Definition cdlv : HComp := HC bool unit (fun b => b = false) (fun b _ b' => b = false /\ b' = true)
    (fun _ => Some (BDlv 5)) (fun _ => True).

  Lemma cdlv_dom : HDom cdlv.
  Proof. intros s e s' _ _. exact Logic.I. Qed.

  Theorem h1_not_total : forall mr, ~ SimTo cdlv mr.
  Proof.
    intros mr (Rel & Hi & Hs). destruct (Hi false eq_refl) as (a & Ia & Ra).
    assert (Re : Reach pst bev SInit (BStep mr) a) by (apply RInit; exact Ia).
    destruct (Hs false a tt true Re Ra (conj (conj eq_refl eq_refl) Logic.I)) as (es & a' & Sa & _ & E).
    unfold proj in E. cbn in E. destruct es as [|e es]; [discriminate E|].
    inversion Sa as [|? ? a1 ? ? S1 _]; subst. cbn in E. injection E as -> _.
    unfold SInit in Ia. subst a. inversion S1; subst. match goal with H : CompTrace.Step _ _ _ _ _ _ _ _ _ |- _ => inversion H; subst end.
    match goal with H : _ <= length _ |- _ => cbn in H; inversion H end.
  Qed.

  (** The relation [SimTo] is not total.  This alone says nothing about
      other relations. *)
  Theorem h1_simto_not_total : ~ Total (U := H1 Q) (PS := P3B Q) SimTo.
  Proof. intros T. destruct (T cdlv cdlv_dom) as (mr & S). exact (h1_not_total mr S). Qed.

  (** MT-F08: no profile has the observation of [cdlv]. *)
  Lemma bstep_init_dlv mr d b : 0 < d -> BStep mr (CompTrace.init byte qwrite request) (BDlv d) b -> False.
  Proof.
    intros Hd S. inversion S; subst. match goal with H : CompTrace.Step _ _ _ _ _ _ _ _ _ |- _ => inversion H; subst end.
    match goal with H : d <= length _ |- _ => cbn in H end. lia.
  Qed.

  Lemma cdlv_alone : ctrace cdlv CAlone [PR (BDlv 5)].
  Proof.
    exists [BDlv 5]. split; [|reflexivity]. exists [(false, tt, true)], true. split; [|reflexivity].
    apply (HNext _ _ _ _ [] false tt true); [apply HInit; reflexivity|split; [split; reflexivity|exact Logic.I]].
  Qed.

  Lemma no_profile_dlv mr : ~ ptrace mr CAlone [PR (BDlv 5)].
  Proof.
    intros (t0 & F & E). destruct t0 as [|b [|b' t0]]; try discriminate E. injection E as Eb. subst b.
    apply fintrace_vrun in F as (s0 & s & I0 & R). unfold SInit in I0. subst s0.
    destruct (vis_cons pst bev (BStep mr) _ (BDlv 5) [] s R) as (b & Sb & _). exact (bstep_init_dlv mr 5 b ltac:(lia) Sb).
  Qed.

  Theorem cdlv_witness : ObsWitness (U := H1 Q) (PS := P3B Q) cdlv.
  Proof.
    split; [exact cdlv_dom|]. intros mr _. exists CAlone, tt, [PR (BDlv 5)]. split; [|split].
    - apply h1_legal. exists cdlv. split; [reflexivity|exact cdlv_dom].
    - exists [PR (BDlv 5)]. split; [exact cdlv_alone|reflexivity].
    - intros (t & T & E). cbn in T, E. subst t. exact (no_profile_dlv mr T).
  Qed.

  Theorem h1_not_overapprox : ~ Overapprox (U := H1 Q) (PS := P3B Q).
  Proof. exact (witness_not_over (H1 Q) (P3B Q) cdlv cdlv_witness). Qed.

  Theorem h1_not_expressive : ~ Expressive (U := H1 Q) (PS := P3B Q).
  Proof. exact (witness_not_expressive (H1 Q) (P3B Q) cdlv cdlv_witness). Qed.
End NotTotal.

(** Alone observations are port traces under [PR]. *)
Lemma map_pr_inj (t0 t1 : list bev) : map (@PR nev bev) t0 = map PR t1 -> t0 = t1.
Proof.
  revert t1. induction t0 as [|x t0 IH]; intros [|y t1] E; try discriminate E; [reflexivity|].
  injection E as -> E. f_equal. exact (IH t1 E).
Qed.

Theorem alone_iff c t0 : ctrace c CAlone (map PR t0) <-> FinTrace (hs c) (he c) bev (hinit c) (hstepE c) (hlab c) t0.
Proof.
  split; [intros (t1 & F & E); apply map_pr_inj in E; subst t1; exact F|intros F; exists t0; auto].
Qed.

Theorem palone_iff mr t0 : ptrace mr CAlone (map PR t0) <-> FinTrace pst bev bev SInit (BStep mr) (@Some bev) t0.
Proof.
  split; [intros (t1 & F & E); apply map_pr_inj in E; subst t1; exact F|intros F; exists t0; auto].
Qed.

(** ** MT-F09: non-emptiness is a separate obligation *)
Definition HasInit (c : HComp) : Prop := exists s, hinit c s.
Definition HasExec (c : HComp) : Prop :=
  exists t0, t0 <> [] /\ FinTrace (hs c) (he c) bev (hinit c) (hstepE c) (hlab c) t0.

Theorem exec_init c : HasExec c -> HasInit c.
Proof. intros (t0 & _ & F). apply fintrace_vrun in F as (s0 & _ & I0 & _). exists s0. exact I0. Qed.

Definition cnone : HComp := HC unit unit (fun _ => False) (fun _ _ _ => False) (fun _ => None) (fun _ => True).
Definition cidle : HComp := HC unit unit (fun _ => True) (fun _ _ _ => False) (fun _ => None) (fun _ => True).

Theorem dom_not_init : HDom cnone /\ ~ HasInit cnone /\ (forall mr, SimTo cnone mr) /\ forall C t, ~ ctrace cnone C t.
Proof.
  split; [intros s e s' St; destruct St|split; [intros (s & []) |split]].
  - intros mr. exists (fun _ _ => True). split; [intros c []|intros c a e c' _ _ (St & _); destruct St].
  - intros [|f] t T.
    + destruct T as (t0 & F & _). apply fintrace_vrun in F as (s0 & _ & [] & _).
    + apply fintrace_vrun in T as (s0 & _ & (_ & []) & _).
Qed.

Theorem init_not_exec : HDom cidle /\ HasInit cidle /\ ~ HasExec cidle.
Proof.
  split; [intros s e s' St; destruct St|split; [exists tt; exact Logic.I|]].
  intros (t0 & N & F). apply fintrace_vrun in F as (s0 & s & _ & R).
  destruct R as [|? ? ? ? ? (St & _)|? ? ? ? ? ? (St & _)]; [exact (N eq_refl)|destruct St|destruct St].
Qed.

(** A silent step that changes the state is not a self-loop: [cmv true]
    moves silently from 0 to 1, where it can close; [cmv false] cannot
    leave 0. *)
Definition cmv (sil : bool) : HComp :=
  HC nat bool (fun n => n = 0)
    (fun n e m => (e = true /\ n = 1 /\ m = 2) \/ (e = false /\ sil = true /\ n = 0 /\ m = 1))
    (fun e => if e then Some BClose else None) (fun _ => True).

Theorem silent_move_visible (Q : hobs -> Prop) :
  HDom (cmv false) /\ HDom (cmv true) /\ ctrace (cmv true) CAlone [PR BClose] /\
  (~ ctrace (cmv false) CAlone [PR BClose]) /\ (~ ICE (U := H1 Q) (cmv false) (cmv true)).
Proof.
  assert (Df : HDom (cmv false)) by (intros s e s' _ _; exact Logic.I).
  assert (Dt : HDom (cmv true)) by (intros s e s' _ _; exact Logic.I).
  assert (T : ctrace (cmv true) CAlone [PR BClose]).
  { exists [BClose]. split; [|reflexivity]. apply fintrace_vrun. exists 0, 2. split; [reflexivity|].
    refine (VSil 0 false 1 _ _ (conj (or_intror (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))) Logic.I) eq_refl _).
    exact (VVis 1 true BClose 2 [] 2 (conj (or_introl (conj eq_refl (conj eq_refl eq_refl))) Logic.I) eq_refl (VNil 2)). }
  assert (N : ~ ctrace (cmv false) CAlone [PR BClose]).
  { intros (t0 & F & E). apply fintrace_vrun in F as (s0 & s & I0 & R). cbn in I0. subst s0.
    inversion R as [|? e ? ? ? (St & _) _ _|? e ? ? ? ? (St & _) _ _]; subst.
    - discriminate E.
    - destruct St as [(_ & D & _)|(_ & D & _)]; discriminate D.
    - destruct St as [(_ & D & _)|(_ & D & _)]; discriminate D. }
  split; [exact Df|split; [exact Dt|split; [exact T|split; [exact N|]]]].
  intros I. apply N. exact (proj2 (ice_alone Q _ _ I [PR BClose]) T).
Qed.

(** ** MT29: the reverse direction in the alone context *)
Section Reverse.
  Variable Q : hobs -> Prop.

  Definition RevAlone (c : HComp) (mr : rdr) : Prop :=
    forall t0, FinTrace pst bev bev SInit (BStep mr) (@Some bev) t0 -> FinTrace (hs c) (he c) bev (hinit c) (hstepE c) (hlab c) t0.

  Theorem rev_alone_under c mr o : RevAlone c mr ->
    PObs (U := H1 Q) (PS := P3B Q) CAlone [mr] tt o -> IObs (U := H1 Q) CAlone [c] tt o.
  Proof.
    intros Rv (t & (t0 & F & ->) & <-). exists (map PR t0). split; [exists t0; split; [exact (Rv t0 F)|reflexivity]|reflexivity].
  Qed.

  Theorem exact_alone c mr : SimTo c mr -> RevAlone c mr ->
    forall o, IObs (U := H1 Q) CAlone [c] tt o <-> PObs (U := H1 Q) (PS := P3B Q) CAlone [mr] tt o.
  Proof.
    intros S Rv o. split.
    - intros (t & T & <-). exists t. split; [exact (simto_ctx c mr CAlone t S T)|reflexivity].
    - apply rev_alone_under, Rv.
  Qed.
End Reverse.

(** ** MT26: over-approximation on the simulable subdomain *)
Definition Simulable (c : HComp) : Prop := exists mr, SimTo c mr.
Definition H1S (Q : hobs -> Prop) : Universe := restrict (H1 Q) Simulable.
Definition P3BS (Q : hobs -> Prop) : ProfileSpace (H1S Q) :=
  Build_ProfileSpace (H1S Q) rdr (fun _ => True) hobs
    (fun C ps _ t => match ps with [p] => ptrace p C t | _ => False end) (fun t => t).

Theorem h1s_overapprox Q : Overapprox (U := H1S Q) (PS := P3BS Q).
Proof.
  exists SimTo. split; [intros c p _ _; exact Logic.I|split].
  - intros c (_ & S). exact S.
  - intros C cs ps e L F o (t & T & <-). destruct cs as [|c [|c' cs]]; try destruct T.
    inversion F as [|? p ? ps' Sp Fr]; subst. inversion Fr; subst.
    exists t. split; [exact (simto_ctx c p C t Sp T)|reflexivity].
Qed.
