(** * P3-IV-A (P3-121 to P3-130): PC implementation evidence into Profile 3.0

    The main line (PC) proves that implementation-level transition systems
    conform to connection models and, through them, to the front-end
    profile: [PCEvid.Evidence] (four local obligations) gives
    [PCCore.ConformsOn] on an environment [Env].  This file reads those
    results as Profile 3.0 statements.  It does not re-prove any PC
    obligation and does not re-implement any PC state machine: every
    theorem takes the PC object and the PC result as parameters.

    - P3-122 [evio], [lsp]: a labelled transition system with an
      observation [o : E -> option O] and a classification
      [io : O -> In + Out] of observations into inputs and outputs is a
      P3 object over [option In * option Out]; an unobserved event is
      the step [(None, None)].
    - P3-123 [star_runto], [runto_star_l], [hreach_star], [lsp_reach]:
      initial and reachable states correspond.
    - P3-124 [lsp_internal], [oev_evio], [oobs_fintrace]: internal steps
      are silent; the ordered observations of [lsp] are exactly the PC
      finite traces mapped through [io].
    - P3-125 [OObsOn], [OObsLeOn]: ordered observation restricted to runs
      ending in a domain [D] (PC's environment on the final state);
      [oobsleon_mono], [oobsleon_trans], [oobsleon_all]: the domain can be
      shrunk, composed with P3 refinement of the target, and discharged
      when it holds on every reachable state.
    - P3-126 [conforms_oobs]: [ConformsOn] on [D] gives [OObsLeOn] on [D];
      [oobs_conforms], [conforms_iff_oobs]: for an injective [io] the two
      are equivalent.  This is observation inclusion, not step
      simulation ([P3Ord.oobs_not_sobs], [P3Audit.sobsle_not_stepsim]).
    - P3-127 [oobson_prefix]: with [PCEvid.EnvBack] every step-boundary
      prefix of a run on [D] is again on [D], so [OObsLeOn] is a
      finite-prefix (safety) refinement; completed observations and
      termination are not concluded.
    - P3-126, P3-130 [evidence_oobs]: [Evidence] for an implementation
      against a model, the model's conformance to a profile on a model
      domain, and the environment implying that domain, give ordered
      inclusion of the implementation in the profile on the
      environment; [evidence_vobs], [evidence_safe]: its visible
      projection and the transfer of ordered safety properties.
    - P3-128 (generic part) [qimpl], [qmod], [q_evidence], [q_inst]: a
      two-list queue with an internal flip step, with [Evidence] against
      a FIFO model, read as [OObsLeOn]; a non-empty ordered observation;
      FIFO delivery transfers from the model to the implementation.  The
      nginx instance is in [implementations/nginx/bridge/P3PCNgx.v].
    - P3-130 [P3PCBaseline], [p3_pc_baseline].

    Scope: finite runs, safety; the PC environment is kept as the domain;
    nothing is said about the edge from C code to the implementation
    model, about termination, memory safety or concurrency.

    Model only.  No axiom. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import INVCore INVEvent P3Core P3Compose P3System P3ADec P3Ord PCCore PCEvid.
Import ListNotations.

Lemma star_app {S E} (Step : S -> E -> S -> Prop) a es b fs c :
  StarT S E Step a es b -> StarT S E Step b fs c -> StarT S E Step a (es ++ fs) c.
Proof. induction 1; cbn; intros Hs; [exact Hs|econstructor; eauto]. Qed.

Lemma map_inj {A B} (f : A -> B) : (forall x y, f x = f y -> x = y) -> forall l1 l2, map f l1 = map f l2 -> l1 = l2.
Proof.
  intros Hf l1. induction l1 as [|a l1 IH]; intros [|b l2] E; cbn in E; try discriminate; [reflexivity|].
  injection E as E1 E2. rewrite (Hf _ _ E1), (IH l2 E2). reflexivity.
Qed.

(** ** P3-122 to P3-125: the adapter *)
Section Adapter.
  Variables (S E O In Out : Type) (Init : S -> Prop) (Step : S -> E -> S -> Prop) (o : E -> option O) (io : O -> In + Out).

  Definition evio (e : E) : option In * option Out :=
    match o e with
    | Some v => match io v with inl a => (Some a, None) | inr b => (None, Some b) end
    | None => (None, None)
    end.

  Definition lsp : @SP (option In) (option Out) := mkSP S Init (fun s x y s' => exists e, Step s e s' /\ evio e = (x, y)).

  Lemma ev1_evio e : ev1 (evio e) = map io (olist (o e)).
  Proof. unfold evio. destruct (o e) as [v|]; [destruct (io v) eqn:Ev; cbn; rewrite Ev; reflexivity|reflexivity]. Qed.

  Lemma proj_olist l : proj O o l = flat_map (fun e => olist (o e)) l.
  Proof. induction l as [|e l IH]; [reflexivity|unfold proj in *; cbn; rewrite IH; destruct (o e); reflexivity]. Qed.

  (** ** P3-124 *)
  Lemma oev_evio es : oev (map evio es) = map io (proj O o es).
  Proof.
    rewrite proj_olist. induction es as [|e es IH]; [reflexivity|].
    change (oev (map evio (e :: es))) with (ev1 (evio e) ++ oev (map evio es)).
    rewrite ev1_evio, IH. cbn. rewrite map_app. reflexivity.
  Qed.

  Lemma lsp_internal s e s' : Step s e s' -> o e = None -> sp_step lsp s None None s'.
  Proof. intros St Eo. exists e. split; [exact St|unfold evio; rewrite Eo; reflexivity]. Qed.

  (** ** P3-123 *)
  Lemma star_runto s es s' : StarT S E Step s es s' -> SRunTo lsp s (map fst (map evio es)) (map snd (map evio es)) s'.
  Proof.
    induction 1 as [s|s e s1 es s2 St _ IH]; [constructor|].
    cbn. econstructor; [exists e; split; [exact St|destruct (evio e); reflexivity]|exact IH].
  Qed.

  Lemma runto_star_l s xs ys s' : SRunTo lsp s xs ys s' -> exists es, StarT S E Step s es s' /\ map evio es = combine xs ys.
  Proof.
    induction 1 as [s|s x y s1 xs ys s2 (e & St & Ee) _ (es & T & Es)]; [exists []; split; [constructor|reflexivity]|].
    exists (e :: es). split; [econstructor; eassumption|cbn; rewrite Ee, Es; reflexivity].
  Qed.

  Lemma hreach_star h s : HReach S E Init Step h s -> exists s0, Init s0 /\ StarT S E Step s0 (evs h) s.
  Proof.
    induction 1 as [s Is|h s e s' _ (s0 & I0 & T) St]; [exists s; split; [exact Is|constructor]|].
    exists s0. split; [exact I0|]. rewrite evs_app. apply (star_app Step _ _ _ _ _ T). econstructor; [exact St|constructor].
  Qed.

  Theorem lsp_reach s : Reach S E Init Step s <-> exists s0 xs ys, Init s0 /\ SRunTo lsp s0 xs ys s.
  Proof.
    split.
    - intros R. destruct (reach_hreach _ _ _ _ s R) as (h & H). destruct (hreach_star h s H) as (s0 & I0 & T).
      exists s0, (map fst (map evio (evs h))), (map snd (map evio (evs h))). split; [exact I0|exact (star_runto _ _ _ T)].
    - intros (s0 & xs & ys & I0 & T). destruct (runto_star_l s0 xs ys s T) as (es & St & _).
      destruct (startr_hreach S E Init Step [] s0 es s
        (HInit _ _ _ _ s0 I0) St) as (h & H & _).
      exact (hreach_reach _ _ _ _ _ _ H).
  Qed.

  (** ** P3-125: ordered observation on a domain of final states *)
  Definition OObsOn (P : @SP (option In) (option Out)) (D : sp_st P -> Prop) (h : list (In + Out)) : Prop :=
    exists s xs ys s', sp_init P s /\ SRunTo P s xs ys s' /\ D s' /\ oev (combine xs ys) = h.

  Theorem oobs_fintrace h : OObs lsp h <-> exists t, FinTrace S E O Init Step o t /\ h = map io t.
  Proof.
    split.
    - intros (xs & ys & (s0 & I0 & R) & <-). destruct (srun_runto lsp s0 xs ys R) as (s & T).
      destruct (runto_star_l s0 xs ys s T) as (es & St & Es).
      destruct (startr_hreach S E Init Step [] s0 es s
        (HInit _ _ _ _ s0 I0) St) as (hh & H & Eh).
      exists (proj O o es). split; [exists hh, s; split; [exact H|rewrite Eh; reflexivity]|].
      rewrite <- Es. apply oev_evio.
    - intros (t & (hh & s & H & <-) & ->). destruct (hreach_star hh s H) as (s0 & I0 & T).
      exists (map fst (map evio (evs hh))), (map snd (map evio (evs hh))). split.
      + exists s0. split; [exact I0|exact (runto_srun lsp _ _ _ _ (star_runto _ _ _ T))].
      + rewrite combine_fs. apply oev_evio.
  Qed.

  Theorem oobson_fintrace (D : S -> Prop) h :
    OObsOn lsp D h <-> exists hh s, HReach S E Init Step hh s /\ D s /\ h = map io (proj O o (evs hh)).
  Proof.
    split.
    - intros (s0 & xs & ys & s & I0 & T & Ds & <-). destruct (runto_star_l s0 xs ys s T) as (es & St & Es).
      destruct (startr_hreach S E Init Step [] s0 es s
        (HInit _ _ _ _ s0 I0) St) as (hh & H & Eh).
      exists hh, s. split; [exact H|split; [exact Ds|]]. rewrite <- Es, Eh. apply oev_evio.
    - intros (hh & s & H & Ds & ->). destruct (hreach_star hh s H) as (s0 & I0 & T).
      exists s0, (map fst (map evio (evs hh))), (map snd (map evio (evs hh))), s.
      split; [exact I0|split; [exact (star_runto _ _ _ T)|split; [exact Ds|]]]. rewrite combine_fs. apply oev_evio.
  Qed.

  (** ** P3-127: a backward-closed environment is closed under prefixes *)
  Lemma runto_prefix_env (Env : S -> Prop) : EnvBack S E Step Env ->
    forall s xs ys s', SRunTo lsp s xs ys s' -> Env s' ->
    forall k, exists s'', SRunTo lsp s (firstn k xs) (firstn k ys) s'' /\ Env s''.
  Proof.
    intros Hb s xs ys s' T. induction T as [s|s x y s1 xs ys s2 St T IH]; intros E2 k.
    - exists s. rewrite !firstn_nil. split; [constructor|exact E2].
    - assert (E1 : forall s3 xs3 ys3, SRunTo lsp s1 xs3 ys3 s3 -> Env s3 -> Env s1).
      { clear -Hb. intros s3 xs3 ys3 T3. induction T3 as [|s4 x4 y4 s5 xs4 ys4 s6 (e & St4 & _) _ IH4]; intros Hz; [exact Hz|].
        exact (Hb s4 e s5 St4 (IH4 Hz)). }
      destruct k as [|k].
      + exists s. split; [constructor|]. destruct St as (e & St & _). exact (Hb s e s1 St (E1 _ _ _ T E2)).
      + destruct (IH E2 k) as (s'' & T' & E'). exists s''. split; [cbn; econstructor; eassumption|exact E'].
  Qed.

  Theorem oobson_prefix (Env : S -> Prop) : EnvBack S E Step Env ->
    forall s xs ys s', sp_init lsp s -> SRunTo lsp s xs ys s' -> Env s' ->
    forall k, OObsOn lsp Env (oev (combine (firstn k xs) (firstn k ys))).
  Proof.
    intros Hb s xs ys s' Is T Es k. destruct (runto_prefix_env Env Hb s xs ys s' T Es k) as (s'' & T' & E').
    exists s, (firstn k xs), (firstn k ys), s''. split; [exact Is|split; [exact T'|split; [exact E'|reflexivity]]].
  Qed.
End Adapter.

Arguments lsp {S E O In Out} Init Step o io.
Arguments OObsOn {In Out} P D h.

Section Le.
  Context {In Out : Type}.

  Definition OObsLeOn (P Q : @SP (option In) (option Out)) (D : sp_st P -> Prop) : Prop :=
    forall h, OObsOn P D h -> OObs Q h.

  Theorem oobsleon_mono P Q (D D' : sp_st P -> Prop) : (forall s, D' s -> D s) -> OObsLeOn P Q D -> OObsLeOn P Q D'.
  Proof. intros W H h (s & xs & ys & s' & Is & T & Ds & E). apply H. exists s, xs, ys, s'. auto. Qed.

  Theorem oobsleon_trans P Q R D : OObsLeOn P Q D -> OObsLe Q R -> OObsLeOn P R D.
  Proof. intros A B h O. exact (B h (A h O)). Qed.

  Theorem oobsleon_all P Q D : (forall s xs ys s', sp_init P s -> SRunTo P s xs ys s' -> D s') -> OObsLeOn P Q D -> OObsLe P Q.
  Proof.
    intros Hd H h (xs & ys & (s & Is & R) & <-). destruct (srun_runto P s xs ys R) as (s' & T).
    apply H. exists s, xs, ys, s'. split; [exact Is|split; [exact T|split; [exact (Hd _ _ _ _ Is T)|reflexivity]]].
  Qed.

  Theorem oobsleon_true P Q : OObsLeOn P Q (fun _ => True) <-> OObsLe P Q.
  Proof.
    split; [apply oobsleon_all; intros; exact I|].
    intros H h (s & xs & ys & s' & Is & T & _ & <-). apply H. exists xs, ys. split; [|reflexivity].
    exists s. split; [exact Is|exact (runto_srun P _ _ _ _ T)].
  Qed.
End Le.

(** ** P3-126: PC conformance as P3 ordered inclusion *)
Section Conf.
  Variables (SC EC SA EA O In Out : Type).
  Variables (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop) (oC : EC -> option O).
  Variables (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop) (oA : EA -> option O).
  Variable io : O -> In + Out.

  Theorem conforms_oobs (D : SC -> Prop) :
    ConformsOn SC EC SA EA O InitC StepC oC InitA StepA oA (fun _ c => D c) ->
    OObsLeOn (lsp InitC StepC oC io) (lsp InitA StepA oA io) D.
  Proof.
    intros H h Oh. apply (oobson_fintrace SC EC O In Out InitC StepC oC io D h) in Oh.
    destruct Oh as (hh & c & Hc & Dc & ->). apply (proj2 (oobs_fintrace SA EA O In Out InitA StepA oA io _)).
    exists (proj O oC (evs hh)). split; [exact (H hh c Hc Dc)|reflexivity].
  Qed.

  Theorem oobs_conforms (D : SC -> Prop) : (forall x y, io x = io y -> x = y) ->
    OObsLeOn (lsp InitC StepC oC io) (lsp InitA StepA oA io) D ->
    ConformsOn SC EC SA EA O InitC StepC oC InitA StepA oA (fun _ c => D c).
  Proof.
    intros Inj H hh c Hc Dc.
    assert (Oh : OObsOn (lsp InitC StepC oC io) D (map io (proj O oC (evs hh))))
      by (apply (oobson_fintrace SC EC O In Out InitC StepC oC io D); exists hh, c; auto).
    destruct (proj1 (oobs_fintrace SA EA O In Out InitA StepA oA io _) (H _ Oh)) as (t & Ft & Et).
    rewrite (map_inj io Inj _ _ Et). exact Ft.
  Qed.

  Theorem conforms_iff_oobs (D : SC -> Prop) : (forall x y, io x = io y -> x = y) ->
    ConformsOn SC EC SA EA O InitC StepC oC InitA StepA oA (fun _ c => D c) <->
    OObsLeOn (lsp InitC StepC oC io) (lsp InitA StepA oA io) D.
  Proof. intros Inj. split; [apply conforms_oobs|apply oobs_conforms, Inj]. Qed.
End Conf.

(** ** P3-126, P3-130: from [Evidence] *)
Section Entry.
  Variables (SI EI SM EM SA EA O In Out : Type).
  Variables (InitI : SI -> Prop) (StepI : SI -> EI -> SI -> Prop) (lab : EI -> option EM).
  Variables (InitM : SM -> Prop) (StepM : SM -> EM -> SM -> Prop) (oM : EM -> option O).
  Variables (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop) (oA : EA -> option O).
  Variables (pi : SI -> SM) (Inv Env : SI -> Prop) (DM : SM -> Prop) (io : O -> In + Out).

  Abbreviation PI := (lsp InitI StepI (obind EI EM O lab oM) io).
  Abbreviation PA := (lsp InitA StepA oA io).

  Theorem evidence_oobs :
    Evidence SI EI SM EM InitI StepI lab InitM StepM pi Inv Env -> (forall i, Env i -> DM (pi i)) ->
    ConformsOn SM EM SA EA O InitM StepM oM InitA StepA oA (fun _ m => DM m) ->
    OObsLeOn PI PA Env.
  Proof.
    intros Ev Hd Hm. apply conforms_oobs.
    exact (evidence_to_profile SI EI SM EM InitI StepI lab InitM StepM pi Inv Env SA EA O InitA StepA oM oA DM Ev Hd Hm).
  Qed.

  Theorem evidence_vobs :
    Evidence SI EI SM EM InitI StepI lab InitM StepM pi Inv Env -> (forall i, Env i -> DM (pi i)) ->
    ConformsOn SM EM SA EA O InitM StepM oM InitA StepA oA (fun _ m => DM m) ->
    forall s xs ys s', InitI s -> SRunTo PI s xs ys s' -> Env s' -> VObs PA (flat xs) (flat ys).
  Proof.
    intros Ev Hd Hm s xs ys s' Is T Es. pose proof (runto_len PI s xs ys s' T) as L.
    assert (O1 : OObs PA (oev (combine xs ys))) by (apply (evidence_oobs Ev Hd Hm); exists s, xs, ys, s'; auto).
    pose proof (oobs_vobs PA _ O1) as V. rewrite (ins_oev xs ys L), (outs_oev xs ys L) in V. exact V.
  Qed.

  Theorem evidence_safe (Sf : list (In + Out) -> Prop) :
    Evidence SI EI SM EM InitI StepI lab InitM StepM pi Inv Env -> (forall i, Env i -> DM (pi i)) ->
    ConformsOn SM EM SA EA O InitM StepM oM InitA StepA oA (fun _ m => DM m) -> SafeO Sf PA ->
    forall h, OObsOn PI Env h -> Sf h.
  Proof. intros Ev Hd Hm Sa h O1. exact (Sa h (evidence_oobs Ev Hd Hm h O1)). Qed.
End Entry.

(** ** P3-128 (generic part): a two-list queue with an internal flip *)
Inductive qev := QIn (a : nat) | QFlip | QOut (a : nat).
Inductive mev := MIn (a : nat) | MOut (a : nat).

Definition qstep (s : list nat * list nat) (e : qev) (s' : list nat * list nat) : Prop :=
  match e with
  | QIn a => s' = (fst s, a :: snd s)
  | QFlip => fst s = [] /\ s' = (rev (snd s), [])
  | QOut a => fst s = a :: fst s' /\ snd s' = snd s
  end.
Definition qlab (e : qev) : option mev := match e with QIn a => Some (MIn a) | QFlip => None | QOut a => Some (MOut a) end.
Definition mstep (q : list nat) (e : mev) (q' : list nat) : Prop :=
  match e with MIn a => q' = q ++ [a] | MOut a => q = a :: q' end.
Definition qpi (s : list nat * list nat) : list nat := fst s ++ rev (snd s).
Definition mio (e : mev) : nat + nat := match e with MIn a => inl a | MOut a => inr a end.

Definition qimpl := lsp (fun s : list nat * list nat => s = ([], [])) qstep (obind qev mev mev qlab (@Some mev)) mio.
Definition qmod := lsp (fun q : list nat => q = []) mstep (@Some mev) mio.

Theorem q_evidence : Evidence (list nat * list nat) qev (list nat) mev (fun s => s = ([], [])) qstep qlab
  (fun q => q = []) mstep qpi (fun _ => True) (fun _ => True).
Proof.
  split.
  - intros i ->. split; reflexivity.
  - intros (f, b) [a| |a] (f', b') _ St _ L; try discriminate L. destruct St as (Ef & Es). cbn in Ef. subst f.
    injection Es as -> ->. unfold qpi. cbn. rewrite app_nil_r. split; reflexivity.
  - intros (f, b) [a| |a] (f', b') v _ St _ L; try discriminate L; injection L as <-; cbn in St |- *.
    + injection St as -> ->. unfold qpi. cbn. rewrite app_assoc. split; reflexivity.
    + destruct St as (Ef & Eb). subst f. cbn in Eb. subst b'. unfold qpi. split; reflexivity.
  - intros i e i' _ _. exact I.
Qed.

Lemma mio_inj x y : mio x = mio y -> x = y.
Proof. destruct x, y; cbn; intros E; congruence. Qed.

Lemma qmod_ff q xs ys : SRun qmod q xs ys -> FF q (oev (combine xs ys)).
Proof.
  induction 1 as [q|q x y q' xs ys (e & St & Ee) _ IH]; [constructor|].
  destruct e as [a|a]; cbn in St, Ee; injection Ee as <- <-.
  - subst q'. constructor. exact IH.
  - subst q. constructor. exact IH.
Qed.

Theorem q_inst :
  OObsLeOn qimpl qmod (fun _ => True) /\ OObs qimpl [inl 1; inr 1] /\ SafeO (FF []) qmod /\
  (forall h, OObsOn qimpl (fun _ => True) h -> FF [] h).
Proof.
  assert (H : OObsLeOn qimpl qmod (fun _ => True)).
  { exact (evidence_oobs (list nat * list nat) qev (list nat) mev (list nat) mev mev nat nat (fun s => s = ([], [])) qstep qlab
      (fun q => q = []) mstep (@Some mev) (fun q => q = []) mstep (@Some mev) qpi (fun _ => True) (fun _ => True) (fun _ => True) mio
      q_evidence (fun _ _ => I) (proj1 (conforms_on_all _ _ _ _ _ _ _ _ _ _ _) (conforms_refl _ _ _ _ _ _))). }
  assert (Sm : SafeO (FF []) qmod).
  { intros h (xs & ys & (q & Iq & R) & <-). cbn in Iq. subst q. exact (qmod_ff [] xs ys R). }
  split; [exact H|split; [|split; [exact Sm|intros h O1; exact (Sm h (H h O1))]]].
  exists [Some 1; None; None], [None; None; Some 1]. split; [|reflexivity]. exists ([], []). split; [reflexivity|].
  apply (SCons qimpl ([], []) (Some 1) None ([], [1])); [exists (QIn 1); split; reflexivity|].
  apply (SCons qimpl ([], [1]) None None ([1], [])); [exists QFlip; split; [split; reflexivity|reflexivity]|].
  apply (SCons qimpl ([1], []) None (Some 1) ([], [])); [exists (QOut 1); split; [split; reflexivity|reflexivity]|].
  constructor.
Qed.

(** ** P3-130 *)
Definition P3PCBaseline : Prop :=
  (forall (SC EC SA EA O In Out : Type) InitC StepC oC InitA StepA oA (io : O -> In + Out) (D : SC -> Prop),
     ConformsOn SC EC SA EA O InitC StepC oC InitA StepA oA (fun _ c => D c) ->
     OObsLeOn (lsp InitC StepC oC io) (lsp InitA StepA oA io) D) /\
  (forall (SC EC SA EA O In Out : Type) InitC StepC oC InitA StepA oA (io : O -> In + Out) (D : SC -> Prop),
     (forall x y, io x = io y -> x = y) ->
     (ConformsOn SC EC SA EA O InitC StepC oC InitA StepA oA (fun _ c => D c) <->
      OObsLeOn (lsp InitC StepC oC io) (lsp InitA StepA oA io) D)) /\
  (forall (SI EI SM EM SA EA O In Out : Type) InitI StepI lab InitM StepM oM InitA StepA oA pi Inv Env DM (io : O -> In + Out),
     Evidence SI EI SM EM InitI StepI lab InitM StepM pi Inv Env -> (forall i, Env i -> DM (pi i)) ->
     ConformsOn SM EM SA EA O InitM StepM oM InitA StepA oA (fun _ m => DM m) ->
     OObsLeOn (lsp InitI StepI (obind EI EM O lab oM) io) (lsp InitA StepA oA io) Env) /\
  (forall (S E O In Out : Type) Init Step o (io : O -> In + Out) h,
     OObs (lsp Init Step o io) h <-> exists t, FinTrace S E O Init Step o t /\ h = map io t) /\
  OObsLeOn qimpl qmod (fun _ => True) /\ OObs qimpl [inl 1; inr 1] /\
  (forall h, OObsOn qimpl (fun _ => True) h -> FF [] h).

Theorem p3_pc_baseline : P3PCBaseline.
Proof.
  split; [intros; apply conforms_oobs; assumption|].
  split; [intros; apply conforms_iff_oobs; assumption|].
  split; [intros; eapply evidence_oobs; eassumption|].
  split; [intros; apply oobs_fintrace|].
  destruct q_inst as (A & B & _ & C). split; [exact A|split; [exact B|exact C]].
Qed.
