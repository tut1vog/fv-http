(** * P3-F08, P3-III-D3 (P3-111 to P3-120): ordered observations

    [P3ADec.VObs] keeps the visible input sequence and the visible output
    sequence of a run separately; it forgets how they interleave.  This
    file adds an observation that keeps the joint order.

    - P3-F08 [vobs_loses_order]: two finite script models with the same
      visible observations up to inclusion but different interleavings;
      a prefix-closed order property ([NoOutAfter2]) holds on one and
      fails on the other.
    - P3-112 [ev1], [oev], [OObs], [OObsLe]: the ordered history of a run
      over [In + Out] ([inl] input, [inr] output).  Within one step the
      input comes before the output: the order is fixed by [ev1], for
      every object alike, and not chosen per run.
    - P3-113 [oobs_vobs], [oobsle_vobsle]: an ordered observation projects
      to a visible one ([ins], [outs]).
    - P3-114 [OClosed], [vobs_oclosed]: visible inclusion gives ordered
      inclusion when the reference accepts every interleaving of its
      visible observations; [vobs_loses_order] shows that this cannot be
      dropped in general.
    - P3-115 [oobsle_refl], [oobsle_trans]; [sobs_oobs], [stepsim_oobs]:
      trace inclusion and lockstep simulation give ordered inclusion;
      [oobs_not_sobs]: the converse fails.
    - P3-116 [obsfwd_oobs]: an [INVEvent.ObsFwdSim] with the observation
      [P3ADec.vis] between two systems with at most one visible event per
      step ([P3ADec.OneVis]) gives ordered inclusion; [onevis_orddec].
    - P3-117 [OHStep], [ohide]: the order contract for a system step that
      stands for several reference steps: the visible events of the
      underlying run, in order, are [ev1 (x, o)]; [ohide_oobs]: then
      hiding keeps ordered observations; [hide_not_ordered]: plain
      [P3ADec.hide] does not.
    - P3-118 [OrdDec], [orddec_stepsim], [async_system_oobs],
      [async_system_otrace]: an asynchronous decomposition whose steps
      meet the order contract carries the system theorems to ordered
      inclusion; [sync_orddec], [cut_orddec], [onevis_orddec].
    - P3-119 [SafeO], [safeo_transfer], [safeo_prefix]: observation safety
      properties transfer along ordered inclusion; [FF], [aseq_fifo],
      [cut_fifo]: the FIFO delivery property of [aseq idP idP] transfers
      to the cut-through FIFO.
    - P3-120 [P3OrdBaseline], [p3_ord_baseline].

    Scope: finite runs, safety only, two-sided observations over
    [option In * option Out]; the generic theory does not use any PES
    module.  [VObs] and its theorems are kept unchanged.

    Model only.  No axiom. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import INVCore INVEvent P3Core P3Compose P3System P3Joint P3Async P3ADec.
Import ListNotations.

Lemma combine_app {A B} (a : list A) (b : list B) c d : length a = length b ->
  combine (a ++ c) (b ++ d) = combine a b ++ combine c d.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b] L; cbn in L |- *; try discriminate; [reflexivity|].
  injection L as L. rewrite (IH b L). reflexivity.
Qed.

Lemma combine_fs {A B} (l : list (A * B)) : combine (map fst l) (map snd l) = l.
Proof. induction l as [|(a, b) l IH]; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.

Lemma srun_len {I O} (P : @SP I O) s xs os : SRun P s xs os -> length xs = length os.
Proof. induction 1; cbn; [reflexivity|f_equal; assumption]. Qed.

Lemma srun_runto {I O} (P : @SP I O) s xs os : SRun P s xs os -> exists s', SRunTo P s xs os s'.
Proof.
  induction 1 as [s|s x o s1 xs os St _ (s2 & T)]; [exists s; constructor|exists s2; econstructor; eassumption].
Qed.

Lemma runto_snoc {I O} (P : @SP I O) s xs os s1 x o s2 :
  SRunTo P s xs os s1 -> sp_step P s1 x o s2 -> SRunTo P s (xs ++ [x]) (os ++ [o]) s2.
Proof. intros T St. apply (runto_app P s xs os s1 [x] [o] s2 T). econstructor; [exact St|constructor]. Qed.

(** ** P3-112: ordered histories *)
Section Ord.
  Context {In Out : Type}.

  (** One step: its input, then its output. *)
  Definition ev1 (e : option In * option Out) : list (In + Out) :=
    let '(x, o) := e in map inl (olist x) ++ map inr (olist o).
  Definition oev (es : list (option In * option Out)) : list (In + Out) := flat_map ev1 es.

  Definition ins (h : list (In + Out)) : list In := flat_map (fun e => match e with inl a => [a] | inr _ => [] end) h.
  Definition outs (h : list (In + Out)) : list Out := flat_map (fun e => match e with inr b => [b] | inl _ => [] end) h.

  Lemma oev_app l1 l2 : oev (l1 ++ l2) = oev l1 ++ oev l2.
  Proof. unfold oev. apply flat_map_app. Qed.
  Lemma ins_app h1 h2 : ins (h1 ++ h2) = ins h1 ++ ins h2.
  Proof. unfold ins. apply flat_map_app. Qed.
  Lemma outs_app h1 h2 : outs (h1 ++ h2) = outs h1 ++ outs h2.
  Proof. unfold outs. apply flat_map_app. Qed.

  Lemma ins_ev1 e : ins (ev1 e) = olist (fst e).
  Proof. destruct e as ([a|], [b|]); reflexivity. Qed.
  Lemma outs_ev1 e : outs (ev1 e) = olist (snd e).
  Proof. destruct e as ([a|], [b|]); reflexivity. Qed.

  Lemma ins_oev xs os : length xs = length os -> ins (oev (combine xs os)) = flat xs.
  Proof.
    revert os. induction xs as [|x xs IH]; intros [|o os] L; cbn in L; try discriminate; [reflexivity|].
    injection L as L. change (oev (combine (x :: xs) (o :: os))) with (ev1 (x, o) ++ oev (combine xs os)).
    rewrite ins_app, ins_ev1, (IH os L). reflexivity.
  Qed.

  Lemma outs_oev xs os : length xs = length os -> outs (oev (combine xs os)) = flat os.
  Proof.
    revert os. induction xs as [|x xs IH]; intros [|o os] L; cbn in L; try discriminate; [reflexivity|].
    injection L as L. change (oev (combine (x :: xs) (o :: os))) with (ev1 (x, o) ++ oev (combine xs os)).
    rewrite outs_app, outs_ev1, (IH os L). reflexivity.
  Qed.

  Definition OObs (P : @SP (option In) (option Out)) (h : list (In + Out)) : Prop :=
    exists xs os, SObs P xs os /\ oev (combine xs os) = h.
  Definition OObsLe (P Q : @SP (option In) (option Out)) : Prop := forall h, OObs P h -> OObs Q h.

  (** ** P3-115 *)
  Theorem oobsle_refl P : OObsLe P P.
  Proof. intros h H. exact H. Qed.

  Theorem oobsle_trans P Q T : OObsLe P Q -> OObsLe Q T -> OObsLe P T.
  Proof. intros A B h H. exact (B h (A h H)). Qed.

  Theorem sobs_oobs P Q : SObsLe P Q -> OObsLe P Q.
  Proof. intros H h (xs & os & O & E). exists xs, os. split; [exact (H _ _ O)|exact E]. Qed.

  Theorem stepsim_oobs P Q R : StepSim P Q R -> OObsLe P Q.
  Proof. intros S. exact (sobs_oobs P Q (stepsim_sobs P Q R S)). Qed.

  (** ** P3-113 *)
  Theorem oobs_vobs P h : OObs P h -> VObs P (ins h) (outs h).
  Proof.
    intros (xs & os & (s & Is & R) & <-). pose proof (srun_len P s xs os R) as L.
    exists xs, os. split; [exists s; split; assumption|]. split; [exact (eq_sym (ins_oev xs os L))|exact (eq_sym (outs_oev xs os L))].
  Qed.

  Theorem oobsle_vobsle P Q : OObsLe P Q -> VObsLe P Q.
  Proof.
    intros H vi vo (xs & os & (s & Is & R) & <- & <-). pose proof (srun_len P s xs os R) as L.
    assert (O : OObs P (oev (combine xs os))) by (exists xs, os; split; [exists s; split; assumption|reflexivity]).
    pose proof (oobs_vobs Q _ (H _ O)) as V. rewrite (ins_oev xs os L), (outs_oev xs os L) in V. exact V.
  Qed.

  (** ** P3-114 *)
  Definition OClosed (Q : @SP (option In) (option Out)) : Prop := forall h, VObs Q (ins h) (outs h) -> OObs Q h.

  Theorem vobs_oclosed P Q : VObsLe P Q -> OClosed Q -> OObsLe P Q.
  Proof. intros H C h O. apply C, H, oobs_vobs, O. Qed.

  (** ** P3-117: the order contract for one hidden step *)
  Definition OHStep (P : @SP (option In) (option Out)) (s : sp_st P) (x : option In) (o : option Out) (s' : sp_st P) : Prop :=
    exists xs os, SRunTo P s xs os s' /\ oev (combine xs os) = ev1 (x, o).

  Definition ohide (P : @SP (option In) (option Out)) : @SP (option In) (option Out) :=
    mkSP (sp_st P) (sp_init P) (OHStep P).

  Theorem ohstep_hstep P s x o s' : OHStep P s x o s' -> HStep P s x o s'.
  Proof.
    intros (xs & os & T & E). pose proof (runto_len P s xs os s' T) as L. exists xs, os. split; [exact T|].
    split; [rewrite <- (ins_oev xs os L), E; apply ins_ev1|rewrite <- (outs_oev xs os L), E; apply outs_ev1].
  Qed.

  Lemma ohs_one P s x o s' : sp_step P s x o s' -> OHStep P s x o s'.
  Proof.
    intros St. exists [x], [o]. split; [econstructor; [exact St|constructor]|].
    unfold oev; cbn. apply app_nil_r.
  Qed.

  Lemma ohs_stutter P s : OHStep P s None None s.
  Proof. exists [], []. split; [constructor|reflexivity]. Qed.

  Lemma ohide_flat P s X O : SRun (ohide P) s X O -> exists ys ps, SRun P s ys ps /\ oev (combine ys ps) = oev (combine X O).
  Proof.
    induction 1 as [s|s x o s' X O St _ IH]; [exists [], []; split; [constructor|reflexivity]|].
    destruct St as (a & b & T & E). destruct IH as (ys & ps & R & E').
    exists (a ++ ys), (b ++ ps). split; [exact (runto_srun_app P _ _ _ _ _ _ T R)|].
    rewrite (combine_app a b ys ps (runto_len P _ _ _ _ T)), oev_app, E, E'. reflexivity.
  Qed.

  Lemma run_ohide P s xs os : SRun P s xs os -> SRun (ohide P) s xs os.
  Proof. induction 1; [constructor|econstructor; [apply ohs_one; eassumption|assumption]]. Qed.

  Theorem ohide_oobs P h : OObs (ohide P) h <-> OObs P h.
  Proof.
    split.
    - intros (X & O & (s & Is & R) & <-). destruct (ohide_flat P s X O R) as (ys & ps & R' & E).
      exists ys, ps. split; [exists s; split; assumption|exact E].
    - intros (xs & os & (s & Is & R) & <-). exists xs, os. split; [exists s; split; [exact Is|exact (run_ohide P s xs os R)]|reflexivity].
  Qed.

  Theorem ohide_stepsim P Q R : StepSim P Q R -> StepSim (ohide P) (ohide Q) R.
  Proof.
    intros S. pose proof S as (Hi & _). split; [exact Hi|].
    intros s u x o s' Ru (xs & os & T & E). destruct (runto_sim P Q R S s xs os s' T u Ru) as (u' & T' & R').
    exists u'. split; [exists xs, os; split; [exact T'|exact E]|exact R'].
  Qed.

  Theorem oobs_hide P : OObsLe P (hide P).
  Proof.
    intros h (xs & os & (s & Is & R) & <-). exists xs, os. split; [|reflexivity].
    exists s. split; [exact Is|exact (run_hide P s xs os R)].
  Qed.

  (** ** P3-119: observation safety *)
  Definition SafeO (S : list (In + Out) -> Prop) (P : @SP (option In) (option Out)) : Prop := forall h, OObs P h -> S h.
  Definition PClosed (S : list (In + Out) -> Prop) : Prop := forall h k, S h -> S (firstn k h).

  Theorem safeo_transfer S P Q : OObsLe P Q -> SafeO S Q -> SafeO S P.
  Proof. intros H Sq h O. exact (Sq h (H h O)). Qed.

  Theorem safeo_prefix S P Q : PClosed S -> OObsLe P Q -> SafeO S Q -> forall h k, OObs P h -> S (firstn k h).
  Proof. intros C H Sq h k O. exact (C h k (Sq h (H h O))). Qed.
End Ord.

(** ** P3-116: from INV's event simulation *)
Section Vis.
  Context {In Out : Type}.

  Lemma onevis_ev1 (x : option In) (o : option Out) : x = None \/ o = None ->
    ev1 (x, o) = match vis (x, o) with Some v => [v] | None => [] end.
  Proof. intros [E|E]; subst; [destruct o|destruct x]; reflexivity. Qed.

  Lemma runto_onevis (P : @SP (option In) (option Out)) : OneVis P ->
    forall s xs os s', SRunTo P s xs os s' -> oev (combine xs os) = proj (In + Out) vis (combine xs os).
  Proof.
    intros One s xs os s' T. induction T as [s|s x o s1 xs os s2 St _ IH]; [reflexivity|].
    change (oev (combine (x :: xs) (o :: os))) with (ev1 (x, o) ++ oev (combine xs os)).
    change (proj (In + Out) vis (combine (x :: xs) (o :: os))) with
      ((match vis (x, o) with Some v => [v] | None => [] end) ++ proj (In + Out) vis (combine xs os)).
    rewrite IH, (onevis_ev1 x o (One _ _ _ _ St)). reflexivity.
  Qed.

  Lemma sobs_hreach (P : @SP (option In) (option Out)) xs os : SObs P xs os ->
    exists h c, HReach (sp_st P) (option In * option Out) (sp_init P) (Step P) h c /\ evs h = combine xs os /\
      exists s, sp_init P s /\ SRunTo P s xs os c.
  Proof.
    intros (s & Is & R). destruct (srun_runto P s xs os R) as (c & T).
    destruct (startr_hreach _ _ (sp_init P) (Step P) [] s (combine xs os) c (HInit _ _ _ _ s Is) (runto_star P s xs os c T))
      as (h & H & E).
    exists h, c. split; [exact H|split; [exact E|exists s; split; assumption]].
  Qed.

  Lemma hreach_sobs (P : @SP (option In) (option Out)) h c :
    HReach (sp_st P) (option In * option Out) (sp_init P) (Step P) h c ->
    exists s, sp_init P s /\ SRunTo P s (map fst (evs h)) (map snd (evs h)) c.
  Proof.
    induction 1 as [s Is|h s e s' _ (s0 & I0 & T) St]; [exists s; split; [exact Is|constructor]|].
    exists s0. split; [exact I0|]. rewrite evs_app, !map_app. cbn.
    exact (runto_snoc P s0 _ _ s (fst e) (snd e) s' T St).
  Qed.

  Theorem obsfwd_oobs (P Q : @SP (option In) (option Out)) Rel : OneVis P -> OneVis Q ->
    ObsFwdSim (sp_st Q) (option In * option Out) (sp_st P) (option In * option Out) (In + Out)
      (sp_init Q) (Step Q) (sp_init P) (Step P) vis vis Rel -> OObsLe P Q.
  Proof.
    intros Op Oq Hs h (xs & os & O & <-). destruct (sobs_hreach P xs os O) as (hp & c & Hp & Ep & (s & Is & Tp)).
    destruct (obs_trace_sim _ _ _ _ _ _ _ _ _ _ _ Rel Hs hp c Hp) as (hq & a & Hq & _ & Eo).
    destruct (hreach_sobs Q hq a Hq) as (u & Iu & Tq).
    exists (map fst (evs hq)), (map snd (evs hq)). split.
    - exists u. split; [exact Iu|exact (runto_srun Q _ _ _ _ Tq)].
    - rewrite (runto_onevis Q Oq _ _ _ _ Tq), combine_fs, Eo, Ep. symmetry. exact (runto_onevis P Op _ _ _ _ Tp).
  Qed.
End Vis.

(** ** P3-118: asynchronous decomposition with the order contract *)
Section ADecOrd.
  Context {In Mid Out : Type}.

  Definition OrdDec {I : @SP (option In) (option Out)} {I1 : @SP In Mid} {I2 : @SP Mid Out} (D : ADecomp I I1 I2) : Prop :=
    forall s x o s', sp_step I s x o s' -> OHStep (aseq I1 I2) (ap D s) x o (ap D s').

  Theorem orddec_stepsim I I1 I2 (D : ADecomp I I1 I2) : OrdDec D ->
    StepSim I (ohide (aseq I1 I2)) (fun s c => c = ap D s).
  Proof.
    intros Od. split; [exact (proj1 (adec_stepsim I I1 I2 D))|].
    intros s c x o s' -> St. exists (ap D s'). split; [exact (Od s x o s' St)|reflexivity].
  Qed.

  Theorem async_system_oref I I1 I2 P1 P2 Q J RQ (D : ADecomp I I1 I2) : OrdDec D ->
    Refines KStep I1 P1 -> Refines KStep I2 P2 -> AJointInv P1 P2 J -> AConf P1 P2 Q J RQ ->
    Refines KStep I (ohide Q).
  Proof.
    intros Od H1 H2 Hj Hc. destruct (async_joint_refines I1 P1 I2 P2 Q J RQ H1 H2 Hj Hc) as (R & S).
    eexists. exact (StepTrans _ _ _ _ _ (orddec_stepsim I I1 I2 D Od) (ohide_stepsim _ _ _ S)).
  Qed.

  Theorem async_system_oobs I I1 I2 P1 P2 Q J RQ (D : ADecomp I I1 I2) : OrdDec D ->
    Refines KStep I1 P1 -> Refines KStep I2 P2 -> AJointInv P1 P2 J -> AConf P1 P2 Q J RQ -> OObsLe I Q.
  Proof.
    intros Od H1 H2 Hj Hc h O. apply (proj1 (ohide_oobs Q h)).
    destruct (async_system_oref I I1 I2 P1 P2 Q J RQ D Od H1 H2 Hj Hc) as (R & S). exact (stepsim_oobs _ _ _ S h O).
  Qed.

  Theorem async_system_otrace I I1 I2 P1 P2 Q (D : ADecomp I I1 I2) : OrdDec D ->
    SObsLe I1 P1 -> SObsLe I2 P2 -> SObsLe (aseq P1 P2) Q -> OObsLe I Q.
  Proof.
    intros Od H1 H2 H h O. apply (sobs_oobs _ _ H), (sobs_oobs _ _ (aseq_trace_mono I1 P1 I2 P2 H1 H2)).
    apply (proj1 (ohide_oobs (aseq I1 I2) h)). exact (stepsim_oobs _ _ _ (orddec_stepsim I I1 I2 D Od) h O).
  Qed.

  Lemma oev_left (xs : list (option In)) (os : list (option Out)) : length xs = length os -> flat os = [] ->
    oev (combine xs os) = map inl (flat xs).
  Proof.
    revert os. induction xs as [|x xs IH]; intros [|o os] L E; cbn in L; try discriminate; [reflexivity|].
    destruct o; [discriminate E|]. injection L as L.
    change (oev (combine (x :: xs) (None :: os))) with (ev1 (x, @None Out) ++ oev (combine xs os)).
    rewrite (IH os L E). destruct x; reflexivity.
  Qed.

  Lemma oev_right (xs : list (option In)) (os : list (option Out)) : length xs = length os -> flat xs = [] ->
    oev (combine xs os) = map inr (flat os).
  Proof.
    revert os. induction xs as [|x xs IH]; intros [|o os] L E; cbn in L; try discriminate; [reflexivity|].
    destruct x; [discriminate E|]. injection L as L.
    change (oev (combine (None :: xs) (o :: os))) with (ev1 (@None In, o) ++ oev (combine xs os)).
    rewrite (IH os L E). destruct o; reflexivity.
  Qed.

  Theorem onevis_orddec I I1 I2 (D : ADecomp I I1 I2) : OneVis I -> OrdDec D.
  Proof.
    intros One s x o s' St. destruct (a_step _ _ _ D s x o s' St) as (xs & os & T & Ex & Eo).
    pose proof (runto_len _ _ _ _ _ T) as L. exists xs, os. split; [exact T|].
    destruct (One s x o s' St) as [Hx|Ho].
    - subst x. rewrite (oev_right xs os L Ex), Eo. destruct o; reflexivity.
    - subst o. rewrite (oev_left xs os L Eo), Ex. destruct x; cbn; [reflexivity|reflexivity].
  Qed.

  Theorem aseq_onevis (P1 : @SP In Mid) (P2 : @SP Mid Out) : OneVis (aseq P1 P2).
  Proof.
    intros ((t1, q), t2) x o c' St. destruct (astep_inv P1 P2 t1 q t2 x o c' St) as
      [(? & ? & ? & _ & E & _)|(? & ? & ? & ? & _ & E & _)]; [right|left]; exact E.
  Qed.

  Theorem sync_orddec (I : @SP In Out) (I1 : @SP In Mid) (I2 : @SP Mid Out) (D : SDecomp I I1 I2) : OrdDec (sdec_adec I I1 I2 D).
  Proof.
    intros s x o s' (a & b & -> & -> & St). destruct (d_step _ _ _ D s a b s' St) as (m & S1 & S2).
    exists [Some a; None], [None; Some b]. split; [|reflexivity].
    econstructor; [exact (ALeft I1 I2 _ [] _ a m _ S1)|].
    econstructor; [exact (ARight I1 I2 _ m [] _ b _ S2)|constructor].
  Qed.
End ADecOrd.

Theorem cut_orddec : OrdDec cut_adec.
Proof.
  intros q x o q' [(a & -> & -> & ->)|[(a & -> & -> & ->)|[(a & -> & -> & -> & ->)|(-> & -> & ->)]]]; cbn.
  - apply ohs_one. exact (ALeft idP idP tt q tt a a tt eq_refl).
  - apply ohs_one. exact (ARight idP idP tt a q' tt a tt eq_refl).
  - exists [Some a; None], [None; Some a]. split; [|reflexivity].
    econstructor; [exact (ALeft idP idP tt [] tt a a tt eq_refl)|].
    econstructor; [exact (ARight idP idP tt a [] tt a tt eq_refl)|constructor].
  - apply ohs_stutter.
Qed.

(** ** P3-117: plain hiding does not keep the order *)
Definition outin : @SP (option nat) (option nat) :=
  mkSP nat (fun n => n = 0) (fun n x o n' => (n = 0 /\ x = None /\ o = Some 0 /\ n' = 1) \/ (n = 1 /\ x = Some 1 /\ o = None /\ n' = 2)).

Theorem hide_not_ordered : OObs (hide outin) [inl 1; inr 0] /\ ~ OObs outin [inl 1; inr 0] /\ ~ OObsLe (hide outin) outin.
Proof.
  assert (A : OObs (hide outin) [inl 1; inr 0]).
  { exists [Some 1], [Some 0]. split; [|reflexivity]. exists 0. split; [reflexivity|].
    apply (SCons (hide outin) 0 (Some 1) (Some 0) 2); [|constructor].
    exists [None; Some 1], [Some 0; None]. split; [|split; reflexivity].
    econstructor; [left; repeat split|]. econstructor; [right; repeat split|constructor]. }
  assert (B : ~ OObs outin [inl 1; inr 0]).
  { intros (xs & os & (s & Is & R) & E). cbn in Is. subst s.
    inversion R as [|s x o s' xs' os' St _ E1 E2 E3]; subst; [discriminate E|].
    destruct St as [(_ & -> & -> & _)|(Z & _)]; [discriminate E|discriminate Z]. }
  split; [exact A|split; [exact B|intros H; exact (B (H _ A))]].
Qed.

(** ** P3-115: ordered inclusion does not give trace inclusion *)
Definition idle : @SP (option nat) (option nat) := mkSP unit (fun _ => True) (fun _ x o _ => x = None /\ o = None).
Definition mute : @SP (option nat) (option nat) := mkSP unit (fun _ => True) (fun _ _ _ _ => False).

Theorem oobs_not_sobs : OObsLe idle mute /\ ~ SObsLe idle mute.
Proof.
  split.
  - intros h (xs & os & (s & _ & R) & <-). exists [], []. split; [exists tt; split; [exact I|constructor]|].
    induction R as [s|s x o s' xs os (-> & ->) _ IH]; [reflexivity|exact IH].
  - intros H. destruct (H [None] [None]) as (u & _ & R); [exists tt; split; [exact I|apply (SCons idle tt None None tt); [split; reflexivity|constructor]]|].
    inversion R as [|? ? ? ? ? ? St]; exact St.
Qed.

(** ** P3-F08: visible observations lose the interleaving *)

(** A script object: its runs are the prefixes of the listed scripts. *)
Definition scr (ls : list (list (option nat * option nat))) : @SP (option nat) (option nat) :=
  mkSP (list (option nat * option nat)) (fun l => List.In l ls) (fun l x o l' => l = (x, o) :: l').

Lemma scr_run ls l xs os : SRun (scr ls) l xs os -> exists r, l = combine xs os ++ r.
Proof.
  induction 1 as [l|l x o l' xs os St _ (r & E)]; [exists l; reflexivity|].
  exists r. cbn in St. rewrite St, E. reflexivity.
Qed.

Lemma run_scr ls p r : SRun (scr ls) (p ++ r) (map fst p) (map snd p).
Proof. induction p as [|(x, o) p IH]; cbn; [constructor|econstructor; [reflexivity|exact IH]]. Qed.

Lemma app_firstn {A} (p r l : list A) : p ++ r = l -> p = firstn (length p) l /\ length p <= length l.
Proof. intros <-. rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all, length_app. split; [reflexivity|lia]. Qed.

Lemma oobs_scr ls h : OObs (scr ls) h <-> exists l k, List.In l ls /\ k <= length l /\ oev (firstn k l) = h.
Proof.
  split.
  - intros (xs & os & (l & Il & R) & <-). destruct (scr_run ls l xs os R) as (r & E).
    destruct (app_firstn _ _ _ (eq_sym E)) as (F & L). exists l, (length (combine xs os)). split; [exact Il|]. split; [exact L|].
    rewrite <- F. reflexivity.
  - intros (l & k & Il & _ & <-). exists (map fst (firstn k l)), (map snd (firstn k l)).
    split; [|rewrite combine_fs; reflexivity]. exists l. split; [exact Il|].
    rewrite <- (firstn_skipn k l) at 1. apply run_scr.
Qed.

Lemma vobs_scr ls vi vo : VObs (scr ls) vi vo <-> exists l k, List.In l ls /\ k <= length l /\
  flat (map fst (firstn k l)) = vi /\ flat (map snd (firstn k l)) = vo.
Proof.
  split.
  - intros (xs & os & (l & Il & R) & <- & <-). destruct (scr_run ls l xs os R) as (r & E).
    destruct (app_firstn _ _ _ (eq_sym E)) as (F & L). exists l, (length (combine xs os)). split; [exact Il|]. split; [exact L|].
    rewrite <- F. pose proof (srun_len _ _ _ _ R) as Lx. clear -Lx.
    revert os Lx. induction xs as [|x xs IH]; intros [|o os] Lx; cbn in Lx |- *; try discriminate; [split; reflexivity|].
    injection Lx as Lx. destruct (IH os Lx) as (A & B). unfold flat in A, B |- *; cbn. rewrite A, B. split; reflexivity.
  - intros (l & k & Il & _ & <- & <-). exists (map fst (firstn k l)), (map snd (firstn k l)).
    split; [|split; reflexivity]. exists l. split; [exact Il|].
    rewrite <- (firstn_skipn k l) at 1. apply run_scr.
Qed.

Definition sP : list (list (option nat * option nat)) := [[(Some 1, None); (Some 2, None); (None, Some 1); (None, Some 2)]].
Definition sQ : list (list (option nat * option nat)) :=
  [[(Some 1, None); (Some 2, None)]; [(Some 1, None); (None, Some 1); (Some 2, None); (None, Some 2)]].

(** No output right after two consecutive inputs. *)
Definition NoOutAfter2 (h : list (nat + nat)) : Prop := forall pre a b c post, h <> pre ++ inl a :: inl b :: inr c :: post.

Lemma nooutafter2_closed : PClosed NoOutAfter2.
Proof.
  intros h k S pre a b c post E. apply (S pre a b c (post ++ skipn k h)).
  rewrite <- (firstn_skipn k h) at 1. rewrite E, <- app_assoc. reflexivity.
Qed.

Ltac small_k k L := destruct k as [|[|[|[|[|k]]]]]; cbn in L |- *; try lia.

Lemma no_pat (h : list (nat + nat)) : length h <= 2 -> NoOutAfter2 h.
Proof.
  intros L pre a b c post E. subst h. rewrite length_app in L. cbn in L. lia.
Qed.

Theorem vobs_loses_order :
  VObsLe (scr sP) (scr sQ) /\ ~ OObsLe (scr sP) (scr sQ) /\
  PClosed NoOutAfter2 /\ SafeO NoOutAfter2 (scr sQ) /\ ~ SafeO NoOutAfter2 (scr sP).
Proof.
  assert (Op : OObs (scr sP) [inl 1; inl 2; inr 1]).
  { apply oobs_scr. exists (hd [] sP), 3. split; [left; reflexivity|split; [cbn; lia|reflexivity]]. }
  assert (Bad : ~ NoOutAfter2 [inl 1; inl 2; inr 1]) by (intros S; exact (S [] 1 2 1 [] eq_refl)).
  assert (Sq : SafeO NoOutAfter2 (scr sQ)).
  { intros h Oh. apply oobs_scr in Oh. destruct Oh as (l & k & [<-|[<-|[]]] & L & <-).
    - apply no_pat. small_k k L.
    - small_k k L; try (apply no_pat; cbn; lia).
      + intros pre a b c post E. destruct pre as [|? [|? [|? [|? ?]]]]; cbn in E; congruence.
      + intros pre a b c post E. destruct pre as [|? [|? [|? [|? [|? ?]]]]]; cbn in E; congruence. }
  split; [|split; [|split; [exact nooutafter2_closed|split; [exact Sq|]]]].
  - intros vi vo V. apply vobs_scr in V. destruct V as (l & k & [<-|[]] & L & <- & <-). apply vobs_scr.
    small_k k L.
    + exists [(Some 1, None); (Some 2, None)], 0. split; [left; reflexivity|split; [cbn; lia|split; reflexivity]].
    + exists [(Some 1, None); (Some 2, None)], 1. split; [left; reflexivity|split; [cbn; lia|split; reflexivity]].
    + exists [(Some 1, None); (Some 2, None)], 2. split; [left; reflexivity|split; [cbn; lia|split; reflexivity]].
    + exists [(Some 1, None); (None, Some 1); (Some 2, None); (None, Some 2)], 3. split; [right; left; reflexivity|split; [cbn; lia|split; reflexivity]].
    + exists [(Some 1, None); (None, Some 1); (Some 2, None); (None, Some 2)], 4. split; [right; left; reflexivity|split; [cbn; lia|split; reflexivity]].
  - intros H. exact (Bad (Sq _ (H _ Op))).
  - intros S. exact (Bad (S _ Op)).
Qed.

(** ** P3-119: FIFO delivery on [aseq idP idP] and the cut-through FIFO *)

(** From a buffer [q], each output is the oldest pending input. *)
Inductive FF : list nat -> list (nat + nat) -> Prop :=
| FNil q : FF q []
| FIn q a h : FF (q ++ [a]) h -> FF q (inl a :: h)
| FOut a q h : FF q h -> FF (a :: q) (inr a :: h).

Lemma ff_prefix q h k : FF q h -> FF q (firstn k h).
Proof.
  intros F. revert k. induction F as [q|q a h _ IH|a q h _ IH]; intros [|k]; cbn; try constructor; apply IH.
Qed.

Theorem fifo_closed : PClosed (FF []).
Proof. intros h k F. exact (ff_prefix [] h k F). Qed.

Lemma aseq_ff c xs os : SRun (aseq (@idP nat) (@idP nat)) c xs os -> FF (snd (fst c)) (oev (combine xs os)).
Proof.
  induction 1 as [c|c x o c' xs os St _ IH]; [constructor|].
  destruct c as ((t1, q), t2). destruct (astep_inv idP idP t1 q t2 x o c' St) as
    [(a & m & t1' & -> & -> & S1 & ->)|(n & q' & b & t2' & -> & -> & -> & S2 & ->)].
  - cbn in S1 |- *. subst m. constructor. exact IH.
  - cbn in S2 |- *. subst b. constructor. exact IH.
Qed.

Theorem aseq_fifo : SafeO (FF []) (aseq (@idP nat) (@idP nat)).
Proof.
  intros h (xs & os & (c & Ic & R) & <-). destruct c as ((t1, q), t2). destruct Ic as (_ & Eq & _). subst q.
  exact (aseq_ff _ _ _ R).
Qed.

Lemma idp_step_refl {A} : Refines KStep (@idP A) (@idP A).
Proof. exact idp_refl. Qed.

Theorem cut_fifo : OObsLe cut (aseq (@idP nat) (@idP nat)) /\ SafeO (FF []) cut /\ OObs cut [inl 0; inr 0].
Proof.
  assert (H : OObsLe cut (aseq (@idP nat) (@idP nat))).
  { exact (async_system_oobs cut idP idP idP idP (aseq idP idP) (fun _ _ _ => True) eq cut_adec cut_orddec
      idp_refl idp_refl (ajinv_true _ _) (aconf_self _ _ _)). }
  split; [exact H|split; [exact (safeo_transfer _ _ _ H aseq_fifo)|]].
  exists [Some 0], [Some 0]. split; [|reflexivity]. exists []. split; [reflexivity|].
  econstructor; [right; right; left; exists 0; auto|constructor].
Qed.

(** ** P3-120 *)
Definition P3OrdBaseline : Prop :=
  (forall (In Out : Type) (P Q : @SP (option In) (option Out)), OObsLe P Q -> VObsLe P Q) /\
  (forall (In Out : Type) (P Q : @SP (option In) (option Out)), SObsLe P Q -> OObsLe P Q) /\
  (forall (In Out : Type) (P : @SP (option In) (option Out)) h, OObs (ohide P) h <-> OObs P h) /\
  (forall (In Out : Type) (P Q : @SP (option In) (option Out)) Rel, OneVis P -> OneVis Q ->
     ObsFwdSim (sp_st Q) (option In * option Out) (sp_st P) (option In * option Out) (In + Out)
       (sp_init Q) (Step Q) (sp_init P) (Step P) vis vis Rel -> OObsLe P Q) /\
  (forall (In Mid Out : Type) (I : @SP (option In) (option Out)) I1 I2 (P1 : @SP In Mid) (P2 : @SP Mid Out) Q J RQ
     (D : ADecomp I I1 I2), OrdDec D ->
     Refines KStep I1 P1 -> Refines KStep I2 P2 -> AJointInv P1 P2 J -> AConf P1 P2 Q J RQ -> OObsLe I Q) /\
  (forall (In Mid Out : Type) (I : @SP (option In) (option Out)) I1 I2 (P1 : @SP In Mid) (P2 : @SP Mid Out) Q
     (D : ADecomp I I1 I2), OrdDec D -> SObsLe I1 P1 -> SObsLe I2 P2 -> SObsLe (aseq P1 P2) Q -> OObsLe I Q) /\
  (forall (In Mid Out : Type) (I : @SP (option In) (option Out)) (I1 : @SP In Mid) (I2 : @SP Mid Out)
     (D : ADecomp I I1 I2), OneVis I -> OrdDec D) /\
  (forall (In Out : Type) S (P Q : @SP (option In) (option Out)), OObsLe P Q -> SafeO S Q -> SafeO S P) /\
  ~ OObsLe (hide outin) outin /\ (OObsLe idle mute /\ ~ SObsLe idle mute) /\
  (VObsLe (scr sP) (scr sQ) /\ ~ OObsLe (scr sP) (scr sQ)) /\
  (SafeO (FF []) cut /\ OObs cut [inl 0; inr 0]).

Theorem p3_ord_baseline : P3OrdBaseline.
Proof.
  split; [exact @oobsle_vobsle|]. split; [exact @sobs_oobs|]. split; [exact @ohide_oobs|].
  split; [exact @obsfwd_oobs|]. split; [exact @async_system_oobs|]. split; [exact @async_system_otrace|].
  split; [exact @onevis_orddec|]. split; [exact @safeo_transfer|].
  split; [exact (proj2 (proj2 hide_not_ordered))|]. split; [exact oobs_not_sobs|].
  destruct vobs_loses_order as (A & B & _). split; [exact (conj A B)|].
  destruct cut_fifo as (_ & C & E). exact (conj C E).
Qed.
