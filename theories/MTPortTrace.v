(** * MT31–MT35 (file MTPortTrace): port traces and their compositionality under [PCCore.Par]

    Protocol independent.  A component is a labelled transition system
    [Init], [Step] with a port labelling [o : E -> option O]: [None] is
    an internal (silent) step, [Some v] a step visible on the port as [v].

    - MT31 [VRun s t s']: from [s], a run whose visible port trace is [t],
      ending in [s'].  [fintrace_vrun]: the port traces of a component
      ([PCCore.FinTrace]) are exactly the [VRun] traces from an initial
      state.  A port trace is defined from the component alone: no
      context, no profile.
    - MT32 silent closure [Silent] (runs with empty port trace) and the
      weak visible step [WStep] (silent steps, one visible step, silent
      steps); [vrun_cons_iff]: a [VRun] is a sequence of weak visible
      steps.  Silent steps may change the state: [Silent] is not a
      self-loop.
    - MT33 [par_project]: a run of [Par] (left component all visible, its
      events [E1] are its own port events; right component with port
      labelling [lab], alone and synchronisation conditions read on the
      label as [PCCore.AloneCR], [PCCore.SyncCR]) projects to a run of the
      left component on [fproj t], a run of the right component on
      [cproj t], and every observed event satisfies [PortOK].
    - MT34 [par_reconstruct]: conversely, runs of the two components on
      [fproj t] and [cproj t], with [PortOK] on [t], interleave into a run
      of [Par] observed as [t].  The right component's silent steps are
      scheduled just before its next visible step; trailing silent steps
      at the end.
    - [par_fintrace]: the observed traces of [Par] are exactly the traces
      [t] with [PortOK], a left trace [fproj t] and a right port trace
      [cproj t].
    - MT35 [par_trace_mono], [par_trace_eq]: inclusion (equality) of the
      right component's port traces lifts to inclusion (equality) of the
      composition's observed traces, for every left component.  The
      target inclusion is not a premise.

    What the proof uses, and what it needs:
    - the synchronisation and alone conditions are functions of the port
      label (AloneCR / SyncCR form).  [raw_sync_breaks]: with a
      synchronisation condition read on the raw internal event, two
      components with the same port traces have different composed
      traces;
    - silent steps of the right component never synchronise (SyncCR is
      [False] on [None]) and may always be taken alone (AloneCR is [True]
      on [None]); the scheduler of [Par] is free (any interleaving), so no
      scheduling decision reads an invisible state;
    - the observation is the finite trace: deadlock, refusals and
      divergence are not observed (PC07), so no refusal information is
      needed.  A semantics that observes refusals would need failures,
      not traces.
    No axiom. *)
From Stdlib Require Import List.
From FvHttp Require Import INVCore INVEvent PCCore.
Import ListNotations.

(** ** MT31–MT32: port runs and the silent closure *)
Section Port.
  Variables (S E O : Type) (Init : S -> Prop) (Step : S -> E -> S -> Prop) (o : E -> option O).

  Inductive VRun : S -> list O -> S -> Prop :=
  | VNil s : VRun s [] s
  | VSil s e s' t s'' : Step s e s' -> o e = None -> VRun s' t s'' -> VRun s t s''
  | VVis s e v s' t s'' : Step s e s' -> o e = Some v -> VRun s' t s'' -> VRun s (v :: t) s''.

  Definition Silent (s s' : S) : Prop := VRun s [] s'.

  Definition WStep (s : S) (v : O) (s' : S) : Prop :=
    exists a e b, Silent s a /\ Step a e b /\ o e = Some v /\ Silent b s'.

  Lemma proj1_ev (x : S) (e : E) (y : S) : proj O o (evs [(x, e, y)]) = match o e with Some v => [v] | None => [] end.
  Proof. unfold proj, evs. cbn. destruct (o e); reflexivity. Qed.

  Lemma vrun_app s t s1 u s2 : VRun s t s1 -> VRun s1 u s2 -> VRun s (t ++ u) s2.
  Proof.
    induction 1 as [s|s e s' t s'' St N R IH|s e v s' t s'' St Ov R IH]; intros R2.
    - exact R2.
    - exact (VSil s e s' _ _ St N (IH R2)).
    - exact (VVis s e v s' _ _ St Ov (IH R2)).
  Qed.

  Lemma vrun_snoc s t s' e s'' : VRun s t s' -> Step s' e s'' ->
    VRun s (t ++ match o e with Some v => [v] | None => [] end) s''.
  Proof.
    intros R St. apply (vrun_app s t s' _ s'' R). destruct (o e) as [v|] eqn:Ev.
    - exact (VVis s' e v s'' [] s'' St Ev (VNil s'')).
    - exact (VSil s' e s'' [] s'' St Ev (VNil s'')).
  Qed.

  Lemma hreach_vrun h s : HReach S E Init Step h s -> exists s0, Init s0 /\ VRun s0 (proj O o (evs h)) s.
  Proof.
    induction 1 as [s Is|h s e s' H (s0 & I0 & R) St].
    - exists s. split; [exact Is|apply VNil].
    - exists s0. split; [exact I0|]. rewrite evs_app, proj_app, proj1_ev. exact (vrun_snoc _ _ _ _ _ R St).
  Qed.

  Lemma vrun_hreach s0 t s : VRun s0 t s -> forall h, HReach S E Init Step h s0 ->
    exists h', HReach S E Init Step h' s /\ proj O o (evs h') = proj O o (evs h) ++ t.
  Proof.
    induction 1 as [s|s e s' t s'' St N R IH|s e v s' t s'' St Ov R IH]; intros h H.
    - exists h. split; [exact H|rewrite app_nil_r; reflexivity].
    - destruct (IH (h ++ [(s, e, s')]) (HNext _ _ _ _ h s e s' H St)) as (h' & H' & E').
      exists h'. split; [exact H'|]. rewrite E', evs_app, proj_app, proj1_ev, N, app_nil_r. reflexivity.
    - destruct (IH (h ++ [(s, e, s')]) (HNext _ _ _ _ h s e s' H St)) as (h' & H' & E').
      exists h'. split; [exact H'|]. rewrite E', evs_app, proj_app, proj1_ev, Ov, <- app_assoc. reflexivity.
  Qed.

  Theorem fintrace_vrun t : FinTrace S E O Init Step o t <-> exists s0 s, Init s0 /\ VRun s0 t s.
  Proof.
    split.
    - intros (h & s & H & <-). destruct (hreach_vrun h s H) as (s0 & I0 & R). exists s0, s. auto.
    - intros (s0 & s & I0 & R). destruct (vrun_hreach s0 t s R [] (HInit _ _ _ _ s0 I0)) as (h' & H' & E').
      exists h', s. split; [exact H'|exact E'].
  Qed.

  Theorem silent_refl s : Silent s s.
  Proof. apply VNil. Qed.

  Theorem silent_trans s1 s2 s3 : Silent s1 s2 -> Silent s2 s3 -> Silent s1 s3.
  Proof. intros A B. exact (vrun_app s1 [] s2 [] s3 A B). Qed.

  Lemma vrun_cons_inv s v t s' : VRun s (v :: t) s' ->
    exists a e b, Silent s a /\ Step a e b /\ o e = Some v /\ VRun b t s'.
  Proof.
    intros R. remember (v :: t) as l eqn:El. revert v t El.
    induction R as [s|s e s1 l s2 St N R IH|s e w s1 l s2 St Ow R IH]; intros v t El.
    - discriminate El.
    - destruct (IH v t El) as (a & e' & b & Sa & Sb & Ob & Rb). exists a, e', b.
      split; [exact (VSil s e s1 [] a St N Sa)|auto].
    - injection El as -> ->. exists s, e, s1. split; [apply VNil|auto].
  Qed.

  Theorem vrun_cons_iff s v t s' : VRun s (v :: t) s' <-> exists m, WStep s v m /\ VRun m t s'.
  Proof.
    split.
    - intros R. destruct (vrun_cons_inv s v t s' R) as (a & e & b & Sa & St & Ov & Rb).
      exists b. split; [exists a, e, b; repeat split; auto; apply VNil|exact Rb].
    - intros (m & (a & e & b & Sa & St & Ov & Sb) & Rm).
      exact (vrun_app s [] a (v :: t) s' Sa (VVis a e v b t s' St Ov (vrun_app b [] m t s' Sb Rm))).
  Qed.
End Port.

Arguments VNil {S E O Step o}. Arguments VSil {S E O Step o}. Arguments VVis {S E O Step o}.

(** All events visible: no silent steps. *)
Section Vis.
  Variables (S E : Type) (Step : S -> E -> S -> Prop).

  Lemma vis_nil s s' : VRun S E E Step (@Some E) s [] s' -> s' = s.
  Proof. intros R. inversion R; [reflexivity|discriminate]. Qed.

  Lemma vis_cons s p t s' : VRun S E E Step (@Some E) s (p :: t) s' -> exists b, Step s p b /\ VRun S E E Step (@Some E) b t s'.
  Proof.
    intros R. destruct (vrun_cons_inv S E E Step (@Some E) s p t s' R) as (a & e & b & Sa & St & Ov & Rb).
    apply vis_nil in Sa. subst a. injection Ov as ->. exists b. auto.
  Qed.
End Vis.

(** ** MT33–MT34: projection and reconstruction *)
Section ParTrace.
  Variables (S1 E1 S2 E2 V : Type).
  Variables (Init1 : S1 -> Prop) (Step1 : S1 -> E1 -> S1 -> Prop).
  Variables (Init2 : S2 -> Prop) (Step2 : S2 -> E2 -> S2 -> Prop) (lab : E2 -> option V).
  Variables (Alone1 : E1 -> Prop) (AloneV : V -> Prop) (SyncV : E1 -> V -> Prop).

  Definition PStep : S1 * S2 -> pev E1 E2 -> S1 * S2 -> Prop :=
    Par S1 E1 S2 E2 Step1 Step2 Alone1 (AloneCR E2 V lab AloneV) (SyncCR E1 E2 V lab SyncV).
  Definition pobs : pev E1 E2 -> option (pev E1 V) := par_oCR E1 E2 V lab.

  Definition fpart (x : pev E1 V) : list E1 := match x with PL p => [p] | PR _ => [] | PS p _ => [p] end.
  Definition cpart (x : pev E1 V) : list V := match x with PL _ => [] | PR v => [v] | PS _ v => [v] end.
  Definition fproj (t : list (pev E1 V)) : list E1 := flat_map fpart t.
  Definition cproj (t : list (pev E1 V)) : list V := flat_map cpart t.
  Definition PortOK (x : pev E1 V) : Prop :=
    match x with PL p => Alone1 p | PR v => AloneV v | PS p v => SyncV p v end.

  Abbreviation FRun := (VRun S1 E1 E1 Step1 (@Some E1)).
  Abbreviation CRun := (VRun S2 E2 V Step2 lab).
  Abbreviation PRun := (VRun (S1 * S2) (pev E1 E2) (pev E1 V) PStep pobs).

  Theorem par_project s1 s2 t x : PRun (s1, s2) t x ->
    FRun s1 (fproj t) (fst x) /\ CRun s2 (cproj t) (snd x) /\ Forall PortOK t.
  Proof.
    intros R. remember (s1, s2) as y eqn:Ey. revert s1 s2 Ey.
    induction R as [y|y e y' t y'' St N R IH|y e w y' t y'' St Ow R IH]; intros s1 s2 ->.
    - split; [apply VNil|split; [apply VNil|constructor]].
    - inversion St as [a1 a1' a2 p Al S|a1 a2 a2' e2 Al S|a1 a1' a2 a2' p e2 Sy S S']; subst.
      + unfold pobs, par_oCR in N. discriminate N.
      + unfold pobs, par_oCR in N. destruct (lab e2) eqn:L; [discriminate N|].
        destruct (IH s1 a2' eq_refl) as (F & C & P). split; [exact F|split; [exact (VSil s2 e2 a2' _ _ S L C)|exact P]].
      + unfold pobs, par_oCR in N. unfold SyncCR in Sy. destruct (lab e2); [discriminate N|destruct Sy].
    - inversion St as [a1 a1' a2 p Al S|a1 a2 a2' e2 Al S|a1 a1' a2 a2' p e2 Sy S S']; subst.
      + cbn in Ow. injection Ow as <-. destruct (IH a1' s2 eq_refl) as (F & C & P).
        split; [exact (VVis s1 p p a1' _ _ S eq_refl F)|split; [exact C|constructor; [exact Al|exact P]]].
      + unfold pobs, par_oCR in Ow. unfold AloneCR in Al. destruct (lab e2) as [v|] eqn:L; [|discriminate Ow].
        injection Ow as <-. destruct (IH s1 a2' eq_refl) as (F & C & P).
        split; [exact F|split; [exact (VVis s2 e2 v a2' _ _ S L C)|constructor; [exact Al|exact P]]].
      + unfold pobs, par_oCR in Ow. unfold SyncCR in Sy. destruct (lab e2) as [v|] eqn:L; [|discriminate Ow].
        injection Ow as <-. destruct (IH a1' a2' eq_refl) as (F & C & P).
        split; [exact (VVis s1 p p a1' _ _ S eq_refl F)|split; [exact (VVis s2 e2 v a2' _ _ S' L C)|constructor; [exact Sy|exact P]]].
  Qed.

  (** The right component's silent steps lift to [Par]. *)
  Lemma lift_silent s1 s2 a : CRun s2 [] a -> forall t y, PRun (s1, a) t y -> PRun (s1, s2) t y.
  Proof.
    intros R. remember (@nil V) as l eqn:El. revert El.
    induction R as [s|s e s' l s'' St N R IH|s e v s' l s'' St Ov R IH]; intros El t y P.
    - exact P.
    - refine (VSil (s1, s) (PR e) (s1, s') t y _ _ (IH El t y P)).
      + apply ParR; [unfold AloneCR; rewrite N; exact Logic.I|exact St].
      + unfold pobs, par_oCR. rewrite N. reflexivity.
    - discriminate El.
  Qed.

  Theorem par_reconstruct t : forall s1 s2 x1 x2, Forall PortOK t ->
    FRun s1 (fproj t) x1 -> CRun s2 (cproj t) x2 -> PRun (s1, s2) t (x1, x2).
  Proof.
    induction t as [|x t IH]; intros s1 s2 x1 x2 P F C.
    - cbn in F, C. apply vis_nil in F. subst x1. exact (lift_silent s1 s2 x2 C [] (s1, x2) (VNil _)).
    - inversion P as [|? ? Px Pt]; subst. destruct x as [p|v|p v]; cbn in F, C, Px.
      + destruct (vis_cons S1 E1 Step1 s1 p (fproj t) x1 F) as (b & Sb & Fb).
        refine (VVis (s1, s2) (PL p) (PL p) (b, s2) t _ _ eq_refl (IH b s2 x1 x2 Pt Fb C)).
        apply ParL; [exact Px|exact Sb].
      + destruct (vrun_cons_inv S2 E2 V Step2 lab s2 v (cproj t) x2 C) as (a & e & b & Sa & St & L & Cb).
        apply (lift_silent s1 s2 a Sa).
        refine (VVis (s1, a) (PR e) (PR v) (s1, b) t _ _ _ (IH s1 b x1 x2 Pt F Cb)).
        * apply ParR; [unfold AloneCR; rewrite L; exact Px|exact St].
        * unfold pobs, par_oCR. rewrite L. reflexivity.
      + destruct (vis_cons S1 E1 Step1 s1 p (fproj t) x1 F) as (b1 & Sb1 & Fb).
        destruct (vrun_cons_inv S2 E2 V Step2 lab s2 v (cproj t) x2 C) as (a & e & b & Sa & St & L & Cb).
        apply (lift_silent s1 s2 a Sa).
        refine (VVis (s1, a) (PS p e) (PS p v) (b1, b) t _ _ _ (IH b1 b x1 x2 Pt Fb Cb)).
        * apply ParS; [unfold SyncCR; rewrite L; exact Px|exact Sb1|exact St].
        * unfold pobs, par_oCR. rewrite L. reflexivity.
  Qed.

  Theorem par_fintrace t :
    FinTrace (S1 * S2) (pev E1 E2) (pev E1 V) (ParInit S1 S2 Init1 Init2) PStep pobs t <->
    Forall PortOK t /\ FinTrace S1 E1 E1 Init1 Step1 (@Some E1) (fproj t) /\ FinTrace S2 E2 V Init2 Step2 lab (cproj t).
  Proof.
    rewrite !fintrace_vrun. split.
    - intros ([s1 s2] & x & (I1 & I2) & R). destruct (par_project s1 s2 t x R) as (F & C & P).
      split; [exact P|split; [exists s1, (fst x); auto|exists s2, (snd x); auto]].
    - intros (P & (s1 & x1 & I1 & F) & (s2 & x2 & I2 & C)).
      exists (s1, s2), (x1, x2). split; [split; assumption|exact (par_reconstruct t s1 s2 x1 x2 P F C)].
  Qed.
End ParTrace.

(** ** MT35: trace compositionality *)
Section Compose.
  Variables (S1 E1 V : Type) (Init1 : S1 -> Prop) (Step1 : S1 -> E1 -> S1 -> Prop).
  Variables (Alone1 : E1 -> Prop) (AloneV : V -> Prop) (SyncV : E1 -> V -> Prop).
  Variables (S2 E2 : Type) (Init2 : S2 -> Prop) (Step2 : S2 -> E2 -> S2 -> Prop) (lab2 : E2 -> option V).
  Variables (S3 E3 : Type) (Init3 : S3 -> Prop) (Step3 : S3 -> E3 -> S3 -> Prop) (lab3 : E3 -> option V).

  Abbreviation Tr2 := (FinTrace (S1 * S2) (pev E1 E2) (pev E1 V) (ParInit S1 S2 Init1 Init2)
    (PStep S1 E1 S2 E2 V Step1 Step2 lab2 Alone1 AloneV SyncV) (pobs E1 E2 V lab2)).
  Abbreviation Tr3 := (FinTrace (S1 * S3) (pev E1 E3) (pev E1 V) (ParInit S1 S3 Init1 Init3)
    (PStep S1 E1 S3 E3 V Step1 Step3 lab3 Alone1 AloneV SyncV) (pobs E1 E3 V lab3)).

  Theorem par_trace_mono :
    (forall u, FinTrace S2 E2 V Init2 Step2 lab2 u -> FinTrace S3 E3 V Init3 Step3 lab3 u) ->
    forall t, Tr2 t -> Tr3 t.
  Proof.
    intros H t T. apply (par_fintrace S1 E1 S2 E2 V Init1 Step1 Init2 Step2 lab2 Alone1 AloneV SyncV t) in T as (P & F & C).
    apply (par_fintrace S1 E1 S3 E3 V Init1 Step1 Init3 Step3 lab3 Alone1 AloneV SyncV t). auto.
  Qed.

  Theorem par_trace_eq :
    (forall u, FinTrace S2 E2 V Init2 Step2 lab2 u <-> FinTrace S3 E3 V Init3 Step3 lab3 u) ->
    forall t, Tr2 t <-> Tr3 t.
  Proof.
    intros H t. split.
    - apply par_trace_mono. intros u. apply H.
    - intros T. apply (par_fintrace S1 E1 S3 E3 V Init1 Step1 Init3 Step3 lab3 Alone1 AloneV SyncV t) in T as (P & F & C).
      apply (par_fintrace S1 E1 S2 E2 V Init1 Step1 Init2 Step2 lab2 Alone1 AloneV SyncV t). split; [exact P|split; [exact F|apply H; exact C]].
  Qed.
End Compose.

(** ** Necessity: synchronisation read on the port label *)
Section RawSync.
  (** Two components with the same port traces: one step, labelled [tt];
      the first takes it with the internal event [true], the second with
      [false].  A synchronisation condition on the raw event ([e = true])
      separates them; one on the label cannot. *)
  Definition rs_step (b : bool) (n : nat) (e : bool) (m : nat) : Prop := n = 0 /\ m = 1 /\ e = b.
  Definition rs_lab (_ : bool) : option unit := Some tt.
  Definition rs_front (n : nat) (_ : unit) (m : nat) : Prop := n = 0 /\ m = 1.
  Definition zero_st (n : nat) : Prop := n = 0.
  Definition raw_sync (_ : unit) (e : bool) : Prop := e = true.

  Definition RawPar (b : bool) :=
    Par nat unit nat bool rs_front (rs_step b) (fun _ => False) (fun _ => False) raw_sync.

  Lemma rs_traces b u : FinTrace nat bool unit zero_st (rs_step b) rs_lab u <-> u = [] \/ u = [tt].
  Proof.
    rewrite fintrace_vrun. split.
    - intros (s0 & s & -> & R). inversion R as [|? e s' ? ? St N|? e v s' ? ? St Ov R']; subst.
      + left. reflexivity.
      + discriminate N.
      + right. destruct v. destruct St as (_ & -> & _). inversion R' as [|? e' ? ? ? (D & _)|? e' ? ? ? ? (D & _)]; subst;
          [reflexivity|discriminate D|discriminate D].
    - intros [->| ->]; exists 0.
      + exists 0. split; [reflexivity|apply VNil].
      + exists 1. split; [reflexivity|]. exact (VVis 0 b tt 1 [] 1 (conj eq_refl (conj eq_refl eq_refl)) eq_refl (VNil 1)).
  Qed.

  Abbreviation RTr b := (FinTrace (nat * nat) (pev unit bool) (pev unit unit) (ParInit nat nat zero_st zero_st) (RawPar b)
    (par_oCR unit bool unit rs_lab)).

  Theorem raw_sync_breaks :
    (forall u, FinTrace nat bool unit zero_st (rs_step true) rs_lab u <-> FinTrace nat bool unit zero_st (rs_step false) rs_lab u) /\
    RTr true [PS tt tt] /\ ~ RTr false [PS tt tt].
  Proof.
    split; [intros u; rewrite !rs_traces; reflexivity|split].
    - rewrite fintrace_vrun. exists (0, 0), (1, 1). split; [split; reflexivity|].
      refine (VVis (0, 0) (PS tt true) (PS tt tt) (1, 1) [] (1, 1) _ eq_refl (VNil _)).
      apply ParS; [reflexivity|split; reflexivity|split; [reflexivity|split; reflexivity]].
    - intros T. rewrite fintrace_vrun in T. destruct T as ([a b] & x & (Ea & Eb) & R).
      unfold zero_st in Ea, Eb. cbn in Ea, Eb. subst a b. inversion R as [|? e' ? ? ? St N|? e' v ? ? ? St Ov R']; subst.
      + destruct St; discriminate N.
      + inversion St as [? ? ? ? Al|? ? ? ? Al|? ? ? ? p e2 Sy S1 (_ & _ & E2)]; subst; [destruct Al|destruct Al|].
        unfold raw_sync in Sy. discriminate Sy.
  Qed.
End RawSync.
