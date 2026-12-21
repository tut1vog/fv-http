(** * P3-III-D2 (P3-101 to P3-110): asynchronous system decomposition

    [P3System.SDecomp] factors every system step into one step of each
    component joined by one interface message: the system is synchronous.
    [P3Async.aseq] (P3-III-D1) composes two components through a FIFO
    buffer, but there the system implementation had to be [aseq I1 I2]
    itself.  This file lets an arbitrary system implementation be
    decomposed onto a buffered pair.

    - P3-101: [aseq_not_both]: an [aseq] step never reads an input and
      emits an output at once, so a synchronous system step is not an
      [aseq] step; [sync_not_aseq]: the lifted synchronous composition is
      not trace-included in [aseq] (hiding is needed).
    - P3-102 [ADecomp I I1 I2]: projections [a1], [aq], [a2] of the system
      state onto the two component states and the buffer.
    - P3-103 [a_init]: initial states project onto initial component
      states and the empty buffer; [ainit_needed]: without the empty
      buffer the conclusion fails.  [adec_inv]: an asynchronous joint
      invariant of the components holds, through the projections, on
      every reachable system state ([INVCore.Invariant]).
    - P3-104 [HStep], [hide]: one system step corresponds to a finite run
      of [aseq] (zero, one or several steps) carrying at most one visible
      input and one visible output; [hs_stutter], [hs_left], [hs_right],
      [hs_sync], [hs_lr] are the usual shapes.
    - P3-105 [VObs], [VObsLe]: visible observations (the [None] events
      erased); [hide_vobs]: hiding keeps visible observations;
      [sobs_vobs]: trace inclusion in [hide Q] gives visible inclusion in
      [Q]; [adec_obsfwdsim]: when every system step shows at most one
      visible event, [ADecomp] is an [INVEvent.ObsFwdSim] (INV's event
      correspondence) from [I] to [aseq I1 I2].
    - P3-106 [adec_stepsim], [adec_sobs]: [ADecomp] gives a lockstep
      simulation of [I] by [hide (aseq I1 I2)].
    - P3-107 [async_system_refines]: [ADecomp], local [KStep]
      refinements, [AJointInv] and [AConf] give [Refines KStep I (hide Q)];
      [async_system_vobs]: visible inclusion in [Q].
    - P3-108 [aseq_trace_mono]: [aseq] is monotone under trace inclusion
      of the components (P3-O27); [aseq_by]: under [KBy] with the
      interface condition [Resp]; [aseq_resp_needed]: the condition
      cannot be dropped; [hide_sobs]; [async_system_trace],
      [async_system_kinds]: the system theorem for [KTrace] and [KStep]
      component refinements.
    - P3-109 [aseq_adec]: [aseq] decomposes onto itself; [sdec_adec],
      [sync_system], [sync_vis]: a synchronous decomposition is an
      asynchronous one with an always empty buffer; [cut], [cut_inst]: a
      FIFO with cut-through whose steps cover zero, one and two [aseq]
      steps.
    - P3-110 [P3ADecBaseline], [p3_adec_baseline].

    Scope: finite runs, two components, one FIFO direction, unbounded
    lossless buffer, safety only.  The reference side of the system
    theorem is [hide Q], not [Q]: one system step may stand for several
    reference steps.  [KBy] system refinement through [hide] is not
    treated.

    Model only.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import INVCore INVEvent P3Core P3Compose P3System P3Joint P3Async.
Import ListNotations.

Definition olist {A} (x : option A) : list A := match x with Some a => [a] | None => [] end.
Definition flat {A} (l : list (option A)) : list A := flat_map olist l.

Lemma flat_app {A} (l1 l2 : list (option A)) : flat (l1 ++ l2) = flat l1 ++ flat l2.
Proof. unfold flat. apply flat_map_app. Qed.

Lemma flat_map_some {A} (l : list A) : flat (map Some l) = l.
Proof. induction l as [|a l IH]; [reflexivity|cbn; f_equal; exact IH]. Qed.

Lemma srun_cons_d {I O} (P : @SP I O) s x xs o os : SRun P s (x :: xs) (o :: os) ->
  exists s', sp_step P s x o s' /\ SRun P s' xs os.
Proof. intros Hr. inversion Hr; subst. eexists. split; eassumption. Qed.

Lemma runto_len {I O} (P : @SP I O) s xs os s' : SRunTo P s xs os s' -> length xs = length os.
Proof. induction 1; cbn; [reflexivity|f_equal; assumption]. Qed.

Lemma runto_app {I O} (P : @SP I O) s xs os s1 ys ps s2 :
  SRunTo P s xs os s1 -> SRunTo P s1 ys ps s2 -> SRunTo P s (xs ++ ys) (os ++ ps) s2.
Proof. induction 1; cbn; intros Hr; [exact Hr|econstructor; eauto]. Qed.

Lemma runto_srun_app {I O} (P : @SP I O) s xs os s1 ys ps :
  SRunTo P s xs os s1 -> SRun P s1 ys ps -> SRun P s (xs ++ ys) (os ++ ps).
Proof. induction 1; cbn; intros Hr; [exact Hr|econstructor; eauto]. Qed.

Lemma srun_split {I O} (P : @SP I O) s a b ys ps : length a = length b -> SRun P s (a ++ ys) (b ++ ps) ->
  exists s1, SRunTo P s a b s1 /\ SRun P s1 ys ps.
Proof.
  revert s b. induction a as [|x a IH]; intros s b L R; destruct b as [|o b]; cbn in L; try discriminate.
  - exists s. split; [constructor|exact R].
  - cbn in R. destruct (srun_cons_d P s x _ o _ R) as (s' & St & R').
    injection L as L. destruct (IH s' b L R') as (s1 & T & R1). exists s1. split; [econstructor; eassumption|exact R1].
Qed.

(** ** P3-104, P3-105: hiding *)
Section Hide.
  Context {In Out : Type}.

  (** One hidden step: a finite run carrying at most one visible input
      and at most one visible output. *)
  Definition HStep (P : @SP (option In) (option Out)) (s : sp_st P) (x : option In) (o : option Out) (s' : sp_st P) : Prop :=
    exists xs os, SRunTo P s xs os s' /\ flat xs = olist x /\ flat os = olist o.

  Definition hide (P : @SP (option In) (option Out)) : @SP (option In) (option Out) :=
    mkSP (sp_st P) (sp_init P) (HStep P).

  Lemma hs_stutter P s : HStep P s None None s.
  Proof. exists [], []. split; [constructor|split; reflexivity]. Qed.

  Lemma hs_one P s x o s' : sp_step P s x o s' -> HStep P s x o s'.
  Proof.
    intros St. exists [x], [o]. split; [econstructor; [exact St|constructor]|].
    unfold flat; cbn. rewrite !app_nil_r. split; reflexivity.
  Qed.

  Lemma runto_sim (P Q : @SP (option In) (option Out)) R : StepSim P Q R ->
    forall s xs os s', SRunTo P s xs os s' -> forall u, R s u -> exists u', SRunTo Q u xs os u' /\ R s' u'.
  Proof.
    intros (_ & Hs) s xs os s' T. induction T as [s|s x o s1 xs os s2 St _ IH]; intros u Ru.
    - exists u. split; [constructor|exact Ru].
    - destruct (Hs _ _ _ _ _ Ru St) as (u1 & Su & R1). destruct (IH u1 R1) as (u2 & T2 & R2).
      exists u2. split; [econstructor; eassumption|exact R2].
  Qed.

  Theorem hide_stepsim (P Q : @SP (option In) (option Out)) R : StepSim P Q R -> StepSim (hide P) (hide Q) R.
  Proof.
    intros S. pose proof S as (Hi & _). split; [exact Hi|].
    intros s u x o s' Ru (xs & os & T & Ex & Eo). destruct (runto_sim P Q R S s xs os s' T u Ru) as (u' & T' & R').
    exists u'. split; [exists xs, os; split; [exact T'|split; assumption]|exact R'].
  Qed.

  (** Grouping of a flat run into hidden steps. *)
  Inductive Grp : list (option In) -> list (option Out) -> list (option In) -> list (option Out) -> Prop :=
  | GNil : Grp [] [] [] []
  | GCons a b ys ps x o X O : length a = length b -> flat a = olist x -> flat b = olist o -> Grp ys ps X O ->
      Grp (a ++ ys) (b ++ ps) (x :: X) (o :: O).

  Lemma hide_flat P s X O : SRun (hide P) s X O -> exists ys ps, SRun P s ys ps /\ Grp ys ps X O.
  Proof.
    induction 1 as [s|s x o s' X O St _ IH]; [exists [], []; split; constructor|].
    destruct St as (a & b & T & Ea & Eb). destruct IH as (ys & ps & R & G).
    exists (a ++ ys), (b ++ ps). split; [exact (runto_srun_app P _ _ _ _ _ _ T R)|].
    constructor; [exact (runto_len P _ _ _ _ T)|exact Ea|exact Eb|exact G].
  Qed.

  Lemma flat_hide P ys ps X O : Grp ys ps X O -> forall s, SRun P s ys ps -> SRun (hide P) s X O.
  Proof.
    induction 1 as [|a b ys ps x o X O L Ea Eb _ IH]; intros s R; [constructor|].
    destruct (srun_split P s a b ys ps L R) as (s1 & T & R1).
    econstructor; [exists a, b; split; [exact T|split; assumption]|exact (IH s1 R1)].
  Qed.

  Lemma grp_flat ys ps X O : Grp ys ps X O -> flat ys = flat X /\ flat ps = flat O.
  Proof.
    induction 1 as [|a b ys ps x o X O _ Ea Eb _ (E1 & E2)]; [split; reflexivity|].
    rewrite !flat_app, Ea, Eb, E1, E2. split; reflexivity.
  Qed.

  Theorem hide_sobs P Q : SObsLe P Q -> SObsLe (hide P) (hide Q).
  Proof.
    intros H X O (s & Is & R). destruct (hide_flat P s X O R) as (ys & ps & R1 & G).
    destruct (H ys ps (ex_intro _ s (conj Is R1))) as (u & Iu & Ru). exists u. split; [exact Iu|].
    exact (flat_hide Q _ _ _ _ G u Ru).
  Qed.

  Lemma run_hide P s xs os : SRun P s xs os -> SRun (hide P) s xs os.
  Proof. induction 1; [constructor|econstructor; [apply hs_one; eassumption|assumption]]. Qed.

  (** Visible observations: the [None] events erased. *)
  Definition VObs (P : @SP (option In) (option Out)) (vi : list In) (vo : list Out) : Prop :=
    exists xs os, SObs P xs os /\ flat xs = vi /\ flat os = vo.
  Definition VObsLe (P Q : @SP (option In) (option Out)) : Prop := forall vi vo, VObs P vi vo -> VObs Q vi vo.

  Theorem hide_vobs P vi vo : VObs (hide P) vi vo <-> VObs P vi vo.
  Proof.
    split.
    - intros (X & O & (s & Is & R) & E1 & E2). destruct (hide_flat P s X O R) as (ys & ps & R1 & G).
      destruct (grp_flat _ _ _ _ G) as (F1 & F2). exists ys, ps.
      split; [exists s; split; assumption|split; congruence].
    - intros (xs & os & (s & Is & R) & E1 & E2). exists xs, os.
      split; [exists s; split; [exact Is|exact (run_hide P s xs os R)]|split; assumption].
  Qed.

  Theorem sobs_vobs P Q : SObsLe P (hide Q) -> VObsLe P Q.
  Proof.
    intros H vi vo (xs & os & O & E1 & E2). apply (proj1 (hide_vobs Q vi vo)).
    exists xs, os. split; [exact (H _ _ O)|split; assumption].
  Qed.

  (** Lifting a synchronous object: every step reads and emits. *)
  Definition slift (P : @SP In Out) : @SP (option In) (option Out) :=
    mkSP (sp_st P) (sp_init P) (fun s x o s' => exists a b, x = Some a /\ o = Some b /\ sp_step P s a b s').

  Lemma slift_run (P : @SP In Out) s xs os : SRun P s xs os -> SRun (slift P) s (map Some xs) (map Some os).
  Proof. induction 1; cbn; [constructor|econstructor; [eexists _, _; split; [reflexivity|split; [reflexivity|eassumption]]|assumption]]. Qed.
End Hide.

(** ** P3-101 to P3-104: the decomposition *)
Section ADec.
  Context {In Mid Out : Type}.

  Lemma astep_inv (P1 : @SP In Mid) (P2 : @SP Mid Out) t1 q t2 x o c' :
    AStep P1 P2 (t1, q, t2) x o c' ->
    (exists a m t1', x = Some a /\ o = None /\ sp_step P1 t1 a m t1' /\ c' = (t1', q ++ [m], t2)) \/
    (exists n q' b t2', q = n :: q' /\ x = None /\ o = Some b /\ sp_step P2 t2 n b t2' /\ c' = (t1, q', t2')).
  Proof.
    intros H. remember (t1, q, t2) as c eqn:E. destruct H as [u1 u t x' m u1' S|u1 n u t o' t' S];
      injection E as E1 E2 E3; subst.
    - left. exists x', m, u1'. auto.
    - right. exists n, u, o', t'. auto.
  Qed.

  (** ** P3-101 *)
  Theorem aseq_not_both (P1 : @SP In Mid) (P2 : @SP Mid Out) c a b c' : ~ AStep P1 P2 c (Some a) (Some b) c'.
  Proof.
    destruct c as ((t1, q), t2). intros H. destruct (astep_inv P1 P2 t1 q t2 _ _ c' H) as
      [(? & ? & ? & _ & E & _)|(? & ? & ? & ? & _ & E & _)]; discriminate E.
  Qed.

  (** ** P3-102, P3-103 *)
  Record ADecomp (I : @SP (option In) (option Out)) (I1 : @SP In Mid) (I2 : @SP Mid Out) : Type := mkADec {
    a1 : sp_st I -> sp_st I1;
    aq : sp_st I -> list Mid;
    a2 : sp_st I -> sp_st I2;
    a_init : forall s, sp_init I s -> sp_init I1 (a1 s) /\ aq s = [] /\ sp_init I2 (a2 s);
    a_step : forall s x o s', sp_step I s x o s' -> HStep (aseq I1 I2) (a1 s, aq s, a2 s) x o (a1 s', aq s', a2 s')
  }.
  Arguments a1 {I I1 I2}. Arguments aq {I I1 I2}. Arguments a2 {I I1 I2}.

  Definition ap {I I1 I2} (D : ADecomp I I1 I2) (s : sp_st I) : sp_st (aseq I1 I2) := (a1 D s, aq D s, a2 D s).

  (** ** P3-104: the shapes of a hidden [aseq] step *)
  Lemma hs_left (P1 : @SP In Mid) (P2 : @SP Mid Out) t1 q t2 x m t1' : sp_step P1 t1 x m t1' ->
    HStep (aseq P1 P2) (t1, q, t2) (Some x) None (t1', q ++ [m], t2).
  Proof. intros S. apply hs_one. exact (ALeft P1 P2 t1 q t2 x m t1' S). Qed.

  Lemma hs_right (P1 : @SP In Mid) (P2 : @SP Mid Out) t1 n q t2 o t2' : sp_step P2 t2 n o t2' ->
    HStep (aseq P1 P2) (t1, n :: q, t2) None (Some o) (t1, q, t2').
  Proof. intros S. apply hs_one. exact (ARight P1 P2 t1 n q t2 o t2' S). Qed.

  Lemma hs_lr (P1 : @SP In Mid) (P2 : @SP Mid Out) t1 n q t2 x m t1' o t2' :
    sp_step P1 t1 x m t1' -> sp_step P2 t2 n o t2' ->
    HStep (aseq P1 P2) (t1, n :: q, t2) (Some x) (Some o) (t1', q ++ [m], t2').
  Proof.
    intros S1 S2. exists [Some x; None], [None; Some o]. split; [|split; reflexivity].
    econstructor; [exact (ALeft P1 P2 t1 (n :: q) t2 x m t1' S1)|].
    econstructor; [exact (ARight P1 P2 t1' n (q ++ [m]) t2 o t2' S2)|constructor].
  Qed.

  Lemma hs_sync (P1 : @SP In Mid) (P2 : @SP Mid Out) t1 t2 x m t1' o t2' :
    sp_step P1 t1 x m t1' -> sp_step P2 t2 m o t2' -> HStep (aseq P1 P2) (t1, [], t2) (Some x) (Some o) (t1', [], t2').
  Proof.
    intros S1 S2. exists [Some x; None], [None; Some o]. split; [|split; reflexivity].
    econstructor; [exact (ALeft P1 P2 t1 [] t2 x m t1' S1)|].
    econstructor; [exact (ARight P1 P2 t1' m [] t2 o t2' S2)|constructor].
  Qed.

  (** ** P3-106 *)
  Theorem adec_stepsim I I1 I2 (D : ADecomp I I1 I2) : StepSim I (hide (aseq I1 I2)) (fun s c => c = ap D s).
  Proof.
    split.
    - intros s Is. exists (ap D s). split; [|reflexivity]. destruct (a_init _ _ _ D s Is) as (A & B & C).
      cbn. unfold ap. rewrite B. split; [exact A|split; [reflexivity|exact C]].
    - intros s c x o s' -> St. exists (ap D s'). split; [exact (a_step _ _ _ D s x o s' St)|reflexivity].
  Qed.

  Theorem adec_sobs I I1 I2 (D : ADecomp I I1 I2) : SObsLe I (hide (aseq I1 I2)).
  Proof. exact (stepsim_sobs _ _ _ (adec_stepsim I I1 I2 D)). Qed.

  (** ** P3-103: the asynchronous joint invariant through the projections *)
  Lemma runto_aj (P1 : @SP In Mid) (P2 : @SP Mid Out) (J : sp_st P1 -> list Mid -> sp_st P2 -> Prop) : AJointInv P1 P2 J ->
    forall c xs os c', SRunTo (aseq P1 P2) c xs os c' -> AJ (P1:=P1) (P2:=P2) J c -> AJ (P1:=P1) (P2:=P2) J c'.
  Proof.
    intros H c xs os c' T. destruct (ajinv_indinv P1 P2 J H) as (_ & Hp).
    induction T as [c|c x o c1 xs os c2 St _ IH]; intros Jc; [exact Jc|].
    apply IH. exact (Hp c (x, o) c1 Jc St).
  Qed.

  Theorem adec_inv I I1 I2 J (D : ADecomp I I1 I2) : AJointInv I1 I2 J ->
    Invariant (sp_st I) (option In * option Out) (sp_init I) (Step I) (fun s => J (a1 D s) (aq D s) (a2 D s)).
  Proof.
    intros H. apply ind_invariant. split.
    - intros s Is. destruct (a_init _ _ _ D s Is) as (A & B & C). rewrite B. exact (aji_init _ _ _ H _ _ A C).
    - intros s (x, o) s' Js St. destruct (a_step _ _ _ D s x o s' St) as (xs & os & T & _).
      exact (runto_aj I1 I2 J H _ _ _ _ T Js).
  Qed.

  (** ** P3-107 *)
  Theorem async_system_refines I I1 I2 P1 P2 Q J RQ : ADecomp I I1 I2 ->
    Refines KStep I1 P1 -> Refines KStep I2 P2 -> AJointInv P1 P2 J -> AConf P1 P2 Q J RQ ->
    Refines KStep I (hide Q).
  Proof.
    intros D H1 H2 Hj Hc. destruct (async_joint_refines I1 P1 I2 P2 Q J RQ H1 H2 Hj Hc) as (R & S).
    eexists. exact (StepTrans _ _ _ _ _ (adec_stepsim I I1 I2 D) (hide_stepsim _ _ _ S)).
  Qed.

  Theorem async_system_vobs I I1 I2 P1 P2 Q J RQ : ADecomp I I1 I2 ->
    Refines KStep I1 P1 -> Refines KStep I2 P2 -> AJointInv P1 P2 J -> AConf P1 P2 Q J RQ -> VObsLe I Q.
  Proof.
    intros D H1 H2 Hj Hc. apply sobs_vobs. exact (step_trace _ _ (async_system_refines I I1 I2 P1 P2 Q J RQ D H1 H2 Hj Hc)).
  Qed.

  (** ** P3-108: trace-kind component refinements under [aseq] *)

  (** The schedule of a buffered run: which steps are left and right,
      with the messages produced and consumed. *)
  Inductive ASched : list Mid -> list In -> list Mid -> list Mid -> list Out -> list (option In) -> list (option Out) -> Prop :=
  | SchNil q : ASched q [] [] [] [] [] []
  | SchL q x m xs ms ns os es eo : ASched (q ++ [m]) xs ms ns os es eo ->
      ASched q (x :: xs) (m :: ms) ns os (Some x :: es) (None :: eo)
  | SchR n q xs ms ns o os es eo : ASched q xs ms ns os es eo ->
      ASched (n :: q) xs ms (n :: ns) (o :: os) (None :: es) (Some o :: eo).

  Lemma asplit (P1 : @SP In Mid) (P2 : @SP Mid Out) t1 q t2 es eo : SRun (aseq P1 P2) (t1, q, t2) es eo ->
    exists xs ms ns os, SRun P1 t1 xs ms /\ SRun P2 t2 ns os /\ ASched q xs ms ns os es eo.
  Proof.
    remember (t1, q, t2) as c eqn:E. intros R. revert t1 q t2 E.
    induction R as [c|c x o c' es eo St _ IH]; intros t1 q t2 E; subst c.
    - exists [], [], [], []. split; [constructor|split; constructor].
    - destruct (astep_inv P1 P2 t1 q t2 x o c' St) as [(a & m & t1' & -> & -> & S1 & ->)|(n & q' & b & t2' & -> & -> & -> & S2 & ->)].
      + destruct (IH t1' (q ++ [m]) t2 eq_refl) as (xs & ms & ns & os & R1 & R2 & Sc).
        exists (a :: xs), (m :: ms), ns, os. split; [econstructor; eassumption|split; [exact R2|constructor; exact Sc]].
      + destruct (IH t1 q' t2' eq_refl) as (xs & ms & ns & os & R1 & R2 & Sc).
        exists xs, ms, (n :: ns), (b :: os). split; [exact R1|split; [econstructor; eassumption|constructor; exact Sc]].
  Qed.

  Lemma ajoin (P1 : @SP In Mid) (P2 : @SP Mid Out) q xs ms ns os es eo : ASched q xs ms ns os es eo ->
    forall t1 t2, SRun P1 t1 xs ms -> SRun P2 t2 ns os -> SRun (aseq P1 P2) (t1, q, t2) es eo.
  Proof.
    induction 1 as [q|q x m xs ms ns os es eo _ IH|n q xs ms ns o os es eo _ IH]; intros t1 t2 R1 R2.
    - constructor.
    - destruct (srun_cons_d P1 t1 x xs m ms R1) as (t1' & S1 & R1').
      econstructor; [exact (ALeft P1 P2 t1 q t2 x m t1' S1)|exact (IH t1' t2 R1' R2)].
    - destruct (srun_cons_d P2 t2 n ns o os R2) as (t2' & S2 & R2').
      econstructor; [exact (ARight P1 P2 t1 n q t2 o t2' S2)|exact (IH t1 t2' R1 R2')].
  Qed.

  Theorem aseq_trace_mono (I1 P1 : @SP In Mid) (I2 P2 : @SP Mid Out) :
    SObsLe I1 P1 -> SObsLe I2 P2 -> SObsLe (aseq I1 I2) (aseq P1 P2).
  Proof.
    intros H1 H2 es eo (((t1, q), t2) & (J1 & Eq & J2) & R). subst q.
    destruct (asplit I1 I2 t1 [] t2 es eo R) as (xs & ms & ns & os & R1 & R2 & Sc).
    destruct (H1 xs ms (ex_intro _ t1 (conj J1 R1))) as (u1 & K1 & U1).
    destruct (H2 ns os (ex_intro _ t2 (conj J2 R2))) as (u2 & K2 & U2).
    exists (u1, [], u2). split; [cbn; split; [exact K1|split; [reflexivity|exact K2]]|].
    exact (ajoin P1 P2 [] xs ms ns os es eo Sc u1 u2 U1 U2).
  Qed.

  Definition oR (R : Out -> Out -> Prop) (a b : option Out) : Prop :=
    match a, b with Some x, Some y => R x y | None, None => True | _, _ => False end.

  Lemma sched_out R q xs ms ns os es eo : ASched q xs ms ns os es eo ->
    forall os', Forall2 R os os' -> exists eo', ASched q xs ms ns os' es eo' /\ Forall2 (oR R) eo eo'.
  Proof.
    induction 1 as [q|q x m xs ms ns os es eo _ IH|n q xs ms ns o os es eo _ IH]; intros os' F.
    - inversion F; subst. exists []. split; constructor.
    - destruct (IH os' F) as (eo' & S & G). exists (None :: eo'). split; [constructor; exact S|constructor; [exact I|exact G]].
    - inversion F as [|a b l l' Rab F']; subst. destruct (IH l' F') as (eo' & S & G).
      exists (Some b :: eo'). split; [constructor; exact S|constructor; [exact Rab|exact G]].
  Qed.

  Lemma sched_mid R1 q xs ms ns os es eo : ASched q xs ms ns os es eo ->
    forall q' ms', Forall2 R1 q q' -> Forall2 R1 ms ms' -> exists ns', Forall2 R1 ns ns' /\ ASched q' xs ms' ns' os es eo.
  Proof.
    induction 1 as [q|q x m xs ms ns os es eo _ IH|n q xs ms ns o os es eo _ IH]; intros q' ms' Fq Fm.
    - inversion Fm; subst. exists []. split; constructor.
    - inversion Fm as [|a b l l' Rab F']; subst.
      destruct (IH (q' ++ [b]) l' (Forall2_app Fq (Forall2_cons _ _ Rab (Forall2_nil _))) F') as (ns' & G & S).
      exists ns'. split; [exact G|constructor; exact S].
    - inversion Fq as [|a b l l' Rab F']; subst. destruct (IH l' ms' F' Fm) as (ns' & G & S).
      exists (b :: ns'). split; [constructor; assumption|constructor; exact S].
  Qed.

  Theorem aseq_by (R1 : Mid -> Mid -> Prop) (R2 : Out -> Out -> Prop) (I1 P1 : @SP In Mid) (I2 P2 : @SP Mid Out) :
    (forall a b c, R2 a b -> R2 b c -> R2 a c) ->
    SObsLeBy R1 I1 P1 -> SObsLeBy R2 I2 P2 -> Resp R1 R2 P2 -> SObsLeBy (oR R2) (aseq I1 I2) (aseq P1 P2).
  Proof.
    intros T H1 H2 Rs es eo (((t1, q), t2) & (J1 & Eq & J2) & R). subst q.
    destruct (asplit I1 I2 t1 [] t2 es eo R) as (xs & ms & ns & os & R1' & R2' & Sc).
    destruct (H1 xs ms (ex_intro _ t1 (conj J1 R1'))) as (ms' & (u1 & K1 & U1) & F1).
    destruct (sched_mid R1 _ _ _ _ _ _ _ Sc [] ms' (Forall2_nil _) F1) as (ns' & Fn & Sc').
    destruct (H2 ns os (ex_intro _ t2 (conj J2 R2'))) as (os1 & O1 & G1).
    destruct (Rs ns ns' os1 Fn O1) as (os2 & (u2 & K2 & U2) & G2).
    destruct (sched_out R2 _ _ _ _ _ _ _ Sc' os2 (forall2_trans R2 T _ _ _ G1 G2)) as (eo' & Sc'' & G).
    exists eo'. split; [|exact G]. exists (u1, [], u2). split; [cbn; split; [exact K1|split; [reflexivity|exact K2]]|].
    exact (ajoin P1 P2 [] xs ms' ns' os2 es eo' Sc'' u1 u2 U1 U2).
  Qed.

  (** The system theorem for trace-kind component refinements. *)
  Theorem async_system_trace I I1 I2 P1 P2 Q : ADecomp I I1 I2 ->
    SObsLe I1 P1 -> SObsLe I2 P2 -> SObsLe (aseq P1 P2) Q -> SObsLe I (hide Q).
  Proof.
    intros D H1 H2 H xs os O. apply (hide_sobs _ _ H), (hide_sobs _ _ (aseq_trace_mono I1 P1 I2 P2 H1 H2)).
    exact (adec_sobs I I1 I2 D _ _ O).
  Qed.

  Definition AKOk (k1 : RKind In Mid) (k2 : RKind Mid Out) : Prop :=
    match k1, k2 with KBy _, _ | _, KBy _ => False | _, _ => True end.

  Definition aksys (k1 : RKind In Mid) (k2 : RKind Mid Out) : RKind (option In) (option Out) :=
    match k1, k2 with KStep, KStep => KStep | _, _ => KTrace end.

  Theorem async_system_kinds k1 k2 I I1 I2 P1 P2 Q J RQ : ADecomp I I1 I2 -> AKOk k1 k2 ->
    Refines k1 I1 P1 -> Refines k2 I2 P2 -> AJointInv P1 P2 J -> AConf P1 P2 Q J RQ ->
    Refines (aksys k1 k2) I (hide Q).
  Proof.
    intros D Ok H1 H2 Hj Hc. pose proof (async_trace P1 P2 Q J RQ Hj Hc) as HQ.
    destruct k1 as [|R1|], k2 as [|R2|]; cbn in Ok |- *; try contradiction.
    - exact (async_system_trace I I1 I2 P1 P2 Q D H1 H2 HQ).
    - exact (async_system_trace I I1 I2 P1 P2 Q D H1 (step_trace _ _ H2) HQ).
    - exact (async_system_trace I I1 I2 P1 P2 Q D (step_trace _ _ H1) H2 HQ).
    - exact (async_system_refines I I1 I2 P1 P2 Q J RQ D H1 H2 Hj Hc).
  Qed.

  (** ** P3-109: the identity decomposition and the synchronous case *)
  Definition aseq_adec (I1 : @SP In Mid) (I2 : @SP Mid Out) : ADecomp (aseq I1 I2) I1 I2.
  Proof.
    refine (mkADec (aseq I1 I2) I1 I2 (fun c => fst (fst c)) (fun c => snd (fst c)) snd _ _).
    - intros ((t1, q), t2) H. exact H.
    - intros ((t1, q), t2) x o ((t1', q'), t2') St. exact (hs_one _ _ _ _ _ St).
  Defined.

  Definition sdec_adec (I : @SP In Out) (I1 : @SP In Mid) (I2 : @SP Mid Out) (D : SDecomp I I1 I2) : ADecomp (slift I) I1 I2.
  Proof.
    refine (mkADec (slift I) I1 I2 (d1 D) (fun _ => []) (d2 D) _ _).
    - intros s Is. destruct (d_init _ _ _ D s Is) as (A & B). split; [exact A|split; [reflexivity|exact B]].
    - intros s x o s' (a & b & -> & -> & St). destruct (d_step _ _ _ D s a b s' St) as (m & S1 & S2).
      exact (hs_sync I1 I2 _ _ a m _ b _ S1 S2).
  Defined.

  Theorem sync_system (I : @SP In Out) (I1 P1 : @SP In Mid) (I2 P2 : @SP Mid Out) Q J RQ : SDecomp I I1 I2 ->
    Refines KStep I1 P1 -> Refines KStep I2 P2 -> AJointInv P1 P2 J -> AConf P1 P2 Q J RQ ->
    Refines KStep (slift I) (hide Q).
  Proof. intros D. exact (async_system_refines (slift I) I1 I2 P1 P2 Q J RQ (sdec_adec I I1 I2 D)). Qed.

  Theorem sync_vis (I : @SP In Out) (I1 P1 : @SP In Mid) (I2 P2 : @SP Mid Out) Q J RQ : SDecomp I I1 I2 ->
    Refines KStep I1 P1 -> Refines KStep I2 P2 -> AJointInv P1 P2 J -> AConf P1 P2 Q J RQ ->
    forall xs os, SObs I xs os -> VObs Q xs os.
  Proof.
    intros D H1 H2 Hj Hc xs os (s & Is & R).
    apply (async_system_vobs (slift I) I1 I2 P1 P2 Q J RQ (sdec_adec I I1 I2 D) H1 H2 Hj Hc).
    exists (map Some xs), (map Some os). split; [exists s; split; [exact Is|exact (slift_run I s xs os R)]|].
    split; apply flat_map_some.
  Qed.

  Theorem seq_hide (P1 : @SP In Mid) (P2 : @SP Mid Out) : Refines KStep (slift (seq P1 P2)) (hide (aseq P1 P2)).
  Proof. eexists. exact (adec_stepsim _ _ _ (sdec_adec _ _ _ (seq_decomp P1 P2))). Qed.

  (** Trivial joint premises: [aseq] against itself. *)
  Theorem ajinv_true (P1 : @SP In Mid) (P2 : @SP Mid Out) : AJointInv P1 P2 (fun _ _ _ => True).
  Proof. split; intros; exact I. Qed.

  Theorem aconf_self (P1 : @SP In Mid) (P2 : @SP Mid Out) J : AConf P1 P2 (aseq P1 P2) J eq.
  Proof.
    split; [|split].
    - intros t1 t2 I1 I2. exists (t1, [], t2). split; [cbn; split; [exact I1|split; [reflexivity|exact I2]]|reflexivity].
    - intros t1 q t2 u x m t1' _ <- S. exists (t1', q ++ [m], t2). split; [exact (ALeft P1 P2 t1 q t2 x m t1' S)|reflexivity].
    - intros t1 m q t2 u o t2' _ <- S. exists (t1, q, t2'). split; [exact (ARight P1 P2 t1 m q t2 o t2' S)|reflexivity].
  Qed.

  Lemma aseq_quiet (P1 : @SP In Mid) (P2 : @SP Mid Out) t1 t2 xs os : SRun (aseq P1 P2) (t1, [], t2) xs os -> flat xs = [] -> os = [].
  Proof.
    intros R E. inversion R as [|c x o c' xs' os' St R' E1 E2 E3]; subst; [reflexivity|].
    destruct (astep_inv P1 P2 t1 [] t2 x o c' St) as [(a & _ & _ & -> & _)|(n & q' & _ & _ & Eq & _)]; [discriminate E|discriminate Eq].
  Qed.
End ADec.

Arguments a1 {In Mid Out I I1 I2}. Arguments aq {In Mid Out I I1 I2}. Arguments a2 {In Mid Out I I1 I2}.

(** ** P3-105: [ADecomp] as INV's observation-keeping simulation *)
Section Bridge.
  Context {In Mid Out : Type}.

  Definition vis (e : option In * option Out) : option (In + Out) :=
    match e with (Some a, _) => Some (inl a) | (None, Some b) => Some (inr b) | (None, None) => None end.

  Definition OneVis (I : @SP (option In) (option Out)) : Prop := forall s x o s', sp_step I s x o s' -> x = None \/ o = None.

  Lemma runto_star (P : @SP (option In) (option Out)) c xs os c' :
    SRunTo P c xs os c' -> StarT (sp_st P) (option In * option Out) (Step P) c (combine xs os) c'.
  Proof. induction 1; cbn; [constructor|econstructor; [exact H|assumption]]. Qed.

  Lemma proj_left (xs : list (option In)) (os : list (option Out)) : length xs = length os -> flat os = [] ->
    proj (In + Out) vis (combine xs os) = map inl (flat xs).
  Proof.
    unfold proj, flat. revert os. induction xs as [|x xs IH]; intros [|o os] L E; cbn in L |- *; try discriminate; [reflexivity|].
    destruct o; [discriminate E|]. injection L as L. destruct x; cbn; rewrite (IH os L E); reflexivity.
  Qed.

  Lemma proj_right (xs : list (option In)) (os : list (option Out)) : length xs = length os -> flat xs = [] ->
    proj (In + Out) vis (combine xs os) = map inr (flat os).
  Proof.
    unfold proj, flat. revert os. induction xs as [|x xs IH]; intros [|o os] L E; cbn in L |- *; try discriminate; [reflexivity|].
    destruct x; [discriminate E|]. injection L as L. destruct o; cbn; rewrite (IH os L E); reflexivity.
  Qed.

  Theorem adec_obsfwdsim I I1 I2 (D : @ADecomp In Mid Out I I1 I2) : OneVis I ->
    ObsFwdSim (sp_st (aseq I1 I2)) (option In * option Out) (sp_st I) (option In * option Out) (In + Out)
      (sp_init (aseq I1 I2)) (Step (aseq I1 I2)) (sp_init I) (Step I) vis vis (fun s c => c = ap D s).
  Proof.
    intros One. destruct (adec_stepsim I I1 I2 D) as (Hi & _). split; [exact Hi|].
    intros s c (x, o) s' _ -> St. unfold Step in St; cbn in St.
    destruct (a_step _ _ _ D s x o s' St) as (xs & os & T & Ex & Eo).
    exists (combine xs os), (ap D s'). split; [exact (runto_star _ _ _ _ _ T)|split; [reflexivity|]].
    pose proof (runto_len _ _ _ _ _ T) as L.
    destruct (One s x o s' St) as [Hx|Ho].
    - subst x. rewrite (proj_right xs os L Ex), Eo. destruct o; reflexivity.
    - subst o. rewrite (proj_left xs os L Eo), Ex. destruct x; reflexivity.
  Qed.
End Bridge.

(** ** P3-101: a synchronous system step is not an [aseq] step *)
Theorem sync_not_aseq :
  inhabited (ADecomp (slift (seq (@idP nat) (@idP nat))) (@idP nat) (@idP nat)) /\
  ~ SObsLe (slift (seq (@idP nat) (@idP nat))) (aseq (@idP nat) (@idP nat)).
Proof.
  split; [exact (inhabits (sdec_adec _ _ _ (seq_decomp _ _)))|].
  intros H. assert (O : SObs (slift (seq (@idP nat) (@idP nat))) [Some 0] [Some 0]).
  { exists (tt, tt). split; [split; exact I|].
    apply (SCons (slift (seq (@idP nat) (@idP nat))) (tt, tt) (Some 0) (Some 0) (tt, tt)); [exists 0, 0; split; [reflexivity|split; [reflexivity|exists 0; split; reflexivity]]|constructor]. }
  destruct (H _ _ O) as (c & _ & R). inversion R as [|c0 x o c' xs os St _ E1 E2 E3]; subst.
  exact (aseq_not_both _ _ _ _ _ _ St).
Qed.

(** ** P3-103: the empty-buffer initial condition is needed *)
Definition pre : @SP (option nat) (option nat) :=
  mkSP (list nat) (fun q => q = [0]) (fun q x o q' =>
    (exists a, x = Some a /\ o = None /\ q' = q ++ [a]) \/ (exists a, q = a :: q' /\ x = None /\ o = Some a)).

Theorem ainit_needed :
  (forall q x o q', sp_step pre q x o q' -> HStep (aseq (@idP nat) (@idP nat)) (tt, q, tt) x o (tt, q', tt)) /\
  VObs pre [] [0] /\ ~ VObs (aseq (@idP nat) (@idP nat)) [] [0].
Proof.
  split; [|split].
  - intros q x o q' [(a & -> & -> & ->)|(a & -> & -> & ->)].
    + exact (hs_left idP idP tt q tt a a tt eq_refl).
    + exact (hs_right idP idP tt a q' tt a tt eq_refl).
  - exists [None], [Some 0]. split; [|split; reflexivity]. exists [0]. split; [reflexivity|].
    econstructor; [right; exists 0; split; [reflexivity|split; reflexivity]|constructor].
  - intros (xs & os & (((t1, q), t2) & (_ & Eq & _) & R) & E1 & E2). subst q.
    rewrite (aseq_quiet _ _ _ _ _ _ R E1) in E2. discriminate E2.
Qed.

(** ** P3-108: the interface condition is needed *)
Theorem aseq_resp_needed :
  SObsLeBy (fun _ _ => True) (emit 0) (emit 1) /\ SObsLeBy eq test0 test0 /\
  ~ SObsLeBy (oR eq) (aseq (emit 0) test0) (aseq (emit 1) test0).
Proof.
  destruct resp_needed as (A & B & _). split; [exact A|split; [exact B|]].
  intros H. assert (O : SObs (aseq (emit 0) test0) [Some tt; None] [None; Some true]).
  { exists (tt, [], tt). split; [split; [exact I|split; [reflexivity|exact I]]|].
    econstructor; [exact (ALeft (emit 0) test0 tt [] tt tt 0 tt eq_refl)|].
    econstructor; [exact (ARight (emit 0) test0 tt 0 [] tt true tt eq_refl)|constructor]. }
  destruct (H _ _ O) as (eo & (c & Ic & R) & F).
  destruct c as ((t1, q), t2). destruct Ic as (_ & Eq & _). subst q.
  destruct (asplit _ _ _ _ _ _ _ R) as (xs & ms & ns & os & R1 & R2 & Sc).
  inversion Sc as [|q x m xs' ms' ns' os' es' eo' Sc1| ]; subst.
  inversion Sc1 as [| |n q xs'' ms'' ns'' o os'' es'' eo'' Sc2]; subst.
  inversion Sc2; subst.
  destruct (srun_cons_d _ _ _ _ _ _ R1) as (v1 & E1 & _). cbn in E1.
  destruct (srun_cons_d _ _ _ _ _ _ R2) as (v2 & E2 & _). cbn in E2. subst.
  inversion F as [|a b l l' _ F2]; subst. inversion F2 as [|a b l l' E _]; subst. cbn in E. discriminate E.
Qed.

(** ** P3-109: a FIFO with cut-through *)
Definition cut : @SP (option nat) (option nat) :=
  mkSP (list nat) (fun q => q = []) (fun q x o q' =>
    (exists a, x = Some a /\ o = None /\ q' = q ++ [a]) \/
    (exists a, q = a :: q' /\ x = None /\ o = Some a) \/
    (exists a, q = [] /\ x = Some a /\ o = Some a /\ q' = []) \/
    (x = None /\ o = None /\ q' = q)).

Definition cut_adec : ADecomp cut (@idP nat) (@idP nat).
Proof.
  refine (mkADec cut idP idP (fun _ => tt) (fun q => q) (fun _ => tt) _ _).
  - intros q Iq. split; [exact I|split; [exact Iq|exact I]].
  - intros q x o q' [(a & -> & -> & ->)|[(a & -> & -> & ->)|[(a & -> & -> & -> & ->)|(-> & -> & ->)]]].
    + exact (hs_left idP idP tt q tt a a tt eq_refl).
    + exact (hs_right idP idP tt a q' tt a tt eq_refl).
    + exact (hs_sync idP idP tt tt a a tt a tt eq_refl eq_refl).
    + apply hs_stutter.
Defined.

Lemma idp_refl {A} : Refines KStep (@idP A) (@idP A).
Proof. exists eq. split; [intros s Is; exists s; split; [exact Is|reflexivity]|intros s t x o s' <- St; exists s'; split; [exact St|reflexivity]]. Qed.

Theorem cut_inst :
  inhabited (ADecomp cut (@idP nat) (@idP nat)) /\ ~ SObsLe cut (aseq (@idP nat) (@idP nat)) /\
  Refines KStep cut (hide (aseq (@idP nat) (@idP nat))) /\ VObsLe cut (aseq (@idP nat) (@idP nat)) /\ VObs cut [0] [0].
Proof.
  split; [exact (inhabits cut_adec)|split; [|split; [|split]]].
  - intros H. assert (O : SObs cut [Some 0] [Some 0]).
    { exists []. split; [reflexivity|]. econstructor; [right; right; left; exists 0; auto|constructor]. }
    destruct (H _ _ O) as (c & _ & R). inversion R as [|c0 x o c' xs os St _ E1 E2 E3]; subst.
    exact (aseq_not_both _ _ _ _ _ _ St).
  - exact (async_system_refines cut idP idP idP idP (aseq idP idP) (fun _ _ _ => True) eq cut_adec idp_refl idp_refl
      (ajinv_true _ _) (aconf_self _ _ _)).
  - exact (async_system_vobs cut idP idP idP idP (aseq idP idP) (fun _ _ _ => True) eq cut_adec idp_refl idp_refl
      (ajinv_true _ _) (aconf_self _ _ _)).
  - exists [Some 0], [Some 0]. split; [|split; reflexivity]. exists []. split; [reflexivity|].
    econstructor; [right; right; left; exists 0; auto|constructor].
Qed.

(** ** P3-110 *)
Definition P3ADecBaseline : Prop :=
  (forall (In Mid Out : Type) (I : @SP (option In) (option Out)) I1 I2 (P1 : @SP In Mid) (P2 : @SP Mid Out) Q J RQ,
     ADecomp I I1 I2 -> Refines KStep I1 P1 -> Refines KStep I2 P2 -> AJointInv P1 P2 J -> AConf P1 P2 Q J RQ ->
     Refines KStep I (hide Q) /\ VObsLe I Q) /\
  (forall (In Mid Out : Type) (I : @SP (option In) (option Out)) (I1 : @SP In Mid) (I2 : @SP Mid Out) J,
     ADecomp I I1 I2 -> AJointInv I1 I2 J -> exists D : ADecomp I I1 I2,
     Invariant (sp_st I) (option In * option Out) (sp_init I) (Step I) (fun s => J (a1 D s) (aq D s) (a2 D s))) /\
  (forall (In Mid Out : Type) (I1 P1 : @SP In Mid) (I2 P2 : @SP Mid Out),
     SObsLe I1 P1 -> SObsLe I2 P2 -> SObsLe (aseq I1 I2) (aseq P1 P2)) /\
  (forall (In Mid Out : Type) (I : @SP (option In) (option Out)) I1 I2 (P1 : @SP In Mid) (P2 : @SP Mid Out) Q,
     ADecomp I I1 I2 -> SObsLe I1 P1 -> SObsLe I2 P2 -> SObsLe (aseq P1 P2) Q -> SObsLe I (hide Q)) /\
  (forall (In Out : Type) (P : @SP (option In) (option Out)) vi vo, VObs (hide P) vi vo <-> VObs P vi vo) /\
  (forall (In Mid Out : Type) (I : @SP In Out) (I1 : @SP In Mid) (I2 : @SP Mid Out), SDecomp I I1 I2 -> inhabited (ADecomp (slift I) I1 I2)) /\
  ~ SObsLe (slift (seq (@idP nat) (@idP nat))) (aseq (@idP nat) (@idP nat)) /\
  ~ VObs (aseq (@idP nat) (@idP nat)) [] [0] /\ VObs pre [] [0] /\
  ~ SObsLeBy (oR eq) (aseq (emit 0) test0) (aseq (emit 1) test0) /\
  VObsLe cut (aseq (@idP nat) (@idP nat)) /\ VObs cut [0] [0].

Theorem p3_adec_baseline : P3ADecBaseline.
Proof.
  split; [intros; split; [eapply async_system_refines|eapply async_system_vobs]; eassumption|].
  split; [intros In Mid Out I I1 I2 J D H; exists D; exact (adec_inv I I1 I2 J D H)|].
  split; [exact @aseq_trace_mono|]. split; [exact @async_system_trace|]. split; [exact @hide_vobs|].
  split; [intros In Mid Out I I1 I2 D; exact (inhabits (sdec_adec I I1 I2 D))|]. split; [exact (proj2 sync_not_aseq)|].
  destruct ainit_needed as (_ & A & B). split; [exact B|]. split; [exact A|].
  split; [exact (proj2 (proj2 aseq_resp_needed))|].
  destruct cut_inst as (_ & _ & _ & C & E). split; [exact C|exact E].
Qed.
