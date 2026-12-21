(** * P3-O25 (P381-P390): joint invariants for asynchronous, buffered composition

    [P3Joint.JointInv] is a condition on one synchronous step of the
    pair: [P1] emits a message and [P2] reads it in the same step, so
    the intermediate channel is always empty.  This file drops that
    assumption.  [aseq P1 P2] puts a FIFO buffer between the two
    components and interleaves their steps: a left step reads an input
    and appends [P1]'s message to the buffer (no output, [None]); a right
    step takes the head of the buffer, feeds it to [P2] and emits its
    output (no input, [None]).

    - P382 [AStep], [aseq]; [seq_aseq]: every run of the synchronous
      composition is a run of [aseq] in which each left step is followed
      at once by the matching right step.
    - P383 [AJointInv P1 P2 J]: a joint invariant over the encoder state,
      the buffer contents and the decoder state, with an initial clause
      (empty buffer), a left clause and a right clause.  It mentions no
      reference for the system and no refinement.  [ajinv_indinv],
      [ajinv_reach]: it is an [INVCore] inductive invariant of
      [aseq P1 P2].
    - P384 [ajinv_sync]: restricted to the empty buffer, an asynchronous
      joint invariant is a synchronous one ([P3Joint.JointInv]).  The
      converse fails ([sync_not_async] below).
    - P385 [AConf], [aconf_stepsim], [async_trace]: under the joint
      invariant, left and right steps are matched by a system reference
      [Q] over [option] events.
    - P386 [aseq_stepsim]: [aseq] is monotone under lockstep component
      simulations (the buffers are equal); [async_joint_refines]: local
      [KStep] refinements, [AJointInv] and [AConf] give [KStep] system
      refinement of [aseq I1 I2] against [Q].
    - P387 [AId]: the buffered identity (a FIFO of accepted blocks);
      [Replay]: the decoder table read forward through the buffered
      bytes reaches the encoder table; [abs_ajinv], [abs_aconf] for
      [P3Joint.AbsEnc] and [P3Joint.AbsDec]; [async_codec]: an encoder
      meeting [P3Codec.EncContract] and a sound decoder, composed through
      a buffer, refine [AId].
    - P388 [async_witness]: [ESXSyncWitness]'s codec; [async_lag]: a run
      where two blocks are in flight.
    - P389 [async_desync], [sync_not_async]: equality of the two tables
      is a synchronous joint invariant but is false on a reachable state
      of the buffered system, so the asynchronous invariant must mention
      the buffer; [ajinit_needed]: the joint initial condition cannot be
      dropped.
    - P390 [P3AsyncBaseline], [p3_async_baseline].

    The implementation is [aseq I1 I2] itself: the decomposition of an
    arbitrary system into a buffered pair (P3-O16) is not treated, nor
    are trace-kind component refinements under [aseq], nor fairness or
    draining of the buffer.

    Model only.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec INVCore IPCompose P3Core P3Compose P3System P3Codec P3Joint.
From FvHttp Require ESXSyncWitness.
Import ListNotations.

Section Async.
  Context {In Mid Out : Type}.

  (** ** P382 *)
  Inductive AStep (P1 : @SP In Mid) (P2 : @SP Mid Out) :
      sp_st P1 * list Mid * sp_st P2 -> option In -> option Out -> sp_st P1 * list Mid * sp_st P2 -> Prop :=
  | ALeft t1 q t2 x m t1' : sp_step P1 t1 x m t1' -> AStep P1 P2 (t1, q, t2) (Some x) None (t1', q ++ [m], t2)
  | ARight t1 m q t2 o t2' : sp_step P2 t2 m o t2' -> AStep P1 P2 (t1, m :: q, t2) None (Some o) (t1, q, t2').

  Definition AInit (P1 : @SP In Mid) (P2 : @SP Mid Out) (s : sp_st P1 * list Mid * sp_st P2) : Prop :=
    let '(t1, q, t2) := s in sp_init P1 t1 /\ q = [] /\ sp_init P2 t2.

  Definition aseq (P1 : @SP In Mid) (P2 : @SP Mid Out) : @SP (option In) (option Out) :=
    mkSP (sp_st P1 * list Mid * sp_st P2) (AInit P1 P2) (AStep P1 P2).

  Definition sin (xs : list In) : list (option In) := flat_map (fun x => [Some x; None]) xs.
  Definition sout (os : list Out) : list (option Out) := flat_map (fun o => [None; Some o]) os.

  Lemma seq_aseq_run P1 P2 t1 t2 xs os :
    SRun (seq P1 P2) (t1, t2) xs os -> SRun (aseq P1 P2) (t1, [], t2) (sin xs) (sout os).
  Proof.
    remember (t1, t2) as s eqn:E. intros R. revert t1 t2 E.
    induction R as [s|s x o s' xs os St _ IH]; intros t1 t2 E; subst s; [constructor|].
    destruct s' as (t1', t2'). destruct St as (m & S1 & S2). cbn in S1, S2. cbn [sin sout flat_map app].
    apply (SCons (aseq P1 P2) _ _ _ (t1', [m], t2)); [exact (ALeft P1 P2 t1 [] t2 x m t1' S1)|].
    apply (SCons (aseq P1 P2) _ _ _ (t1', [], t2')); [exact (ARight P1 P2 t1' m [] t2 o t2' S2)|].
    exact (IH _ _ eq_refl).
  Qed.

  Theorem seq_aseq P1 P2 xs os : SObs (seq P1 P2) xs os -> SObs (aseq P1 P2) (sin xs) (sout os).
  Proof.
    intros ((t1, t2) & (I1 & I2) & R). exists (t1, [], t2). split; [cbn; split; [exact I1|split; [reflexivity|exact I2]]|].
    exact (seq_aseq_run _ _ _ _ _ _ R).
  Qed.

  (** ** P383 *)
  Record AJointInv (P1 : @SP In Mid) (P2 : @SP Mid Out) (J : sp_st P1 -> list Mid -> sp_st P2 -> Prop) : Prop := {
    aji_init : forall t1 t2, sp_init P1 t1 -> sp_init P2 t2 -> J t1 [] t2;
    aji_left : forall t1 q t2 x m t1', J t1 q t2 -> sp_step P1 t1 x m t1' -> J t1' (q ++ [m]) t2;
    aji_right : forall t1 m q t2 o t2', J t1 (m :: q) t2 -> sp_step P2 t2 m o t2' -> J t1 q t2'
  }.

  Definition AJ {P1 : @SP In Mid} {P2 : @SP Mid Out} (J : sp_st P1 -> list Mid -> sp_st P2 -> Prop)
    (s : sp_st P1 * list Mid * sp_st P2) : Prop := let '(t1, q, t2) := s in J t1 q t2.

  Theorem ajinv_indinv P1 P2 J : AJointInv P1 P2 J ->
    IndInv (sp_st (aseq P1 P2)) (option In * option Out) (sp_init (aseq P1 P2)) (Step (aseq P1 P2)) (AJ J).
  Proof.
    intros H. split.
    - intros ((t1, q), t2) Hi. destruct Hi as (I1 & E & I2). subst q. exact (aji_init _ _ _ H t1 t2 I1 I2).
    - intros s (x, o) s' Js St. unfold Step in St. cbn in St.
      destruct St as [t1 q t2 x' m t1' S1|t1 m q t2 o' t2' S2].
      + exact (aji_left _ _ _ H t1 q t2 x' m t1' Js S1).
      + exact (aji_right _ _ _ H t1 m q t2 o' t2' Js S2).
  Qed.

  Theorem ajinv_reach P1 P2 J : AJointInv P1 P2 J ->
    Invariant (sp_st (aseq P1 P2)) (option In * option Out) (sp_init (aseq P1 P2)) (Step (aseq P1 P2)) (AJ J).
  Proof. intros H. apply ind_invariant, ajinv_indinv, H. Qed.

  (** ** P384 *)
  Theorem ajinv_sync P1 P2 J : AJointInv P1 P2 J -> JointInv P1 P2 (fun t1 t2 => J t1 [] t2).
  Proof.
    intros H. split; [exact (aji_init _ _ _ H)|].
    intros t1 t2 x m o t1' t2' Jt S1 S2. apply (aji_right _ _ _ H t1' m [] t2 o t2'); [|exact S2].
    exact (aji_left _ _ _ H t1 [] t2 x m t1' Jt S1).
  Qed.

  (** ** P385 *)
  Definition AConf (P1 : @SP In Mid) (P2 : @SP Mid Out) (Q : @SP (option In) (option Out))
      (J : sp_st P1 -> list Mid -> sp_st P2 -> Prop) (RQ : sp_st P1 * list Mid * sp_st P2 -> sp_st Q -> Prop) : Prop :=
    (forall t1 t2, sp_init P1 t1 -> sp_init P2 t2 -> exists u, sp_init Q u /\ RQ (t1, [], t2) u) /\
    (forall t1 q t2 u x m t1', J t1 q t2 -> RQ (t1, q, t2) u -> sp_step P1 t1 x m t1' ->
       exists u', sp_step Q u (Some x) None u' /\ RQ (t1', q ++ [m], t2) u') /\
    (forall t1 m q t2 u o t2', J t1 (m :: q) t2 -> RQ (t1, m :: q, t2) u -> sp_step P2 t2 m o t2' ->
       exists u', sp_step Q u None (Some o) u' /\ RQ (t1, q, t2') u').

  Theorem aconf_stepsim P1 P2 Q J RQ : AJointInv P1 P2 J -> AConf P1 P2 Q J RQ ->
    StepSim (aseq P1 P2) Q (fun s u => AJ J s /\ RQ s u).
  Proof.
    intros Hj (Ci & Cl & Cr). split.
    - intros ((t1, q), t2) Hi. destruct Hi as (I1 & E & I2). subst q. destruct (Ci t1 t2 I1 I2) as (u & Iu & R).
      exists u. split; [exact Iu|split; [exact (aji_init _ _ _ Hj t1 t2 I1 I2)|exact R]].
    - intros s u x o s' (Js & R) St. cbn in St. destruct St as [t1 q t2 x' m t1' S1|t1 m q t2 o' t2' S2].
      + destruct (Cl t1 q t2 u x' m t1' Js R S1) as (u' & Su & R'). exists u'.
        split; [exact Su|split; [exact (aji_left _ _ _ Hj t1 q t2 x' m t1' Js S1)|exact R']].
      + destruct (Cr t1 m q t2 u o' t2' Js R S2) as (u' & Su & R'). exists u'.
        split; [exact Su|split; [exact (aji_right _ _ _ Hj t1 m q t2 o' t2' Js S2)|exact R']].
  Qed.

  Theorem async_trace P1 P2 Q J RQ : AJointInv P1 P2 J -> AConf P1 P2 Q J RQ -> SObsLe (aseq P1 P2) Q.
  Proof. intros Hj Hc. exact (stepsim_sobs _ _ _ (aconf_stepsim P1 P2 Q J RQ Hj Hc)). Qed.

  (** ** P386 *)
  Definition ARel {I1 P1 : @SP In Mid} {I2 P2 : @SP Mid Out} (R1 : sp_st I1 -> sp_st P1 -> Prop) (R2 : sp_st I2 -> sp_st P2 -> Prop)
    (s : sp_st I1 * list Mid * sp_st I2) (u : sp_st P1 * list Mid * sp_st P2) : Prop :=
    let '(s1, q, s2) := s in let '(u1, q', u2) := u in R1 s1 u1 /\ q = q' /\ R2 s2 u2.

  Theorem aseq_stepsim (I1 P1 : @SP In Mid) (I2 P2 : @SP Mid Out) R1 R2 : StepSim I1 P1 R1 -> StepSim I2 P2 R2 ->
    StepSim (aseq I1 I2) (aseq P1 P2) (ARel R1 R2).
  Proof.
    intros (H1 & S1) (H2 & S2). split.
    - intros ((s1, q), s2) Hi. destruct Hi as (J1 & E & J2). subst q.
      destruct (H1 s1 J1) as (u1 & K1 & L1), (H2 s2 J2) as (u2 & K2 & L2).
      exists (u1, [], u2). split; [cbn; split; [exact K1|split; [reflexivity|exact K2]]|].
      cbn. split; [exact L1|split; [reflexivity|exact L2]].
    - intros s ((u1, q'), u2) x o s' R St. cbn in St. destruct St as [s1 q s2 x' m s1' T1|s1 m q s2 o' s2' T2];
        cbn in R; destruct R as (L1 & E & L2); subst q'.
      + destruct (S1 _ _ _ _ _ L1 T1) as (u1' & U1 & L1'). exists (u1', q ++ [m], u2).
        split; [exact (ALeft P1 P2 u1 q u2 x' m u1' U1)|cbn; split; [exact L1'|split; [reflexivity|exact L2]]].
      + destruct (S2 _ _ _ _ _ L2 T2) as (u2' & U2 & L2'). exists (u1, q, u2').
        split; [exact (ARight P1 P2 u1 m q u2 o' u2' U2)|cbn; split; [exact L1|split; [reflexivity|exact L2']]].
  Qed.

  Theorem async_joint_refines (I1 P1 : @SP In Mid) (I2 P2 : @SP Mid Out) Q J RQ :
    Refines KStep I1 P1 -> Refines KStep I2 P2 -> AJointInv P1 P2 J -> AConf P1 P2 Q J RQ ->
    Refines KStep (aseq I1 I2) Q.
  Proof.
    intros (R1 & S1) (R2 & S2) Hj Hc. eexists.
    exact (StepTrans _ _ _ _ _ (aseq_stepsim _ _ _ _ _ _ S1 S2) (aconf_stepsim _ _ _ _ _ Hj Hc)).
  Qed.

  Theorem async_joint_sobs (I1 P1 : @SP In Mid) (I2 P2 : @SP Mid Out) Q J RQ :
    Refines KStep I1 P1 -> Refines KStep I2 P2 -> AJointInv P1 P2 J -> AConf P1 P2 Q J RQ ->
    SObsLe (aseq I1 I2) Q.
  Proof. intros A B C D. destruct (async_joint_refines I1 P1 I2 P2 Q J RQ A B C D) as (R & S). exact (stepsim_sobs _ _ _ S). Qed.
End Async.

(** ** P387: the codec through a buffer *)
Section AsyncCodec.
  Context {F T : Type}.
  Variables (Ok : F -> Prop) (interp : T -> bytes -> option F) (upd : T -> F -> T) (te0 td0 : T).

  (** The buffered identity: accepted blocks queue up and leave in order. *)
  Definition AId : @SP (option F) (option F) :=
    mkSP (list F) (fun p => p = [])
      (fun p x o p' => match x, o with
        | Some f, None => Ok f /\ p' = p ++ [f]
        | None, Some g => p = g :: p'
        | _, _ => False end).

  (** Reading the buffered bytes forward from table [t] yields the blocks
      [fs] and ends in table [t']. *)
  Inductive Replay : T -> list bytes -> list F -> T -> Prop :=
  | RpNil t : Replay t [] [] t
  | RpCons t b q f fs t' : interp t b = Some f -> Replay (upd t f) q fs t' -> Replay t (b :: q) (f :: fs) t'.

  Lemma replay_snoc t q fs t1 b f : Replay t q fs t1 -> interp t1 b = Some f -> Replay t (q ++ [b]) (fs ++ [f]) (upd t1 f).
  Proof.
    intros R. induction R as [t|t b' q f' fs t' E' _ IH]; intros E; cbn.
    - apply RpCons; [exact E|constructor].
    - apply RpCons; [exact E'|exact (IH E)].
  Qed.

  Lemma replay_cons t b q fs t1 : Replay t (b :: q) fs t1 ->
    exists f fs', fs = f :: fs' /\ interp t b = Some f /\ Replay (upd t f) q fs' t1.
  Proof. intros R. inversion R; subst. eexists _, _. split; [reflexivity|split; eassumption]. Qed.

  Definition AJc (t1 : T) (q : list bytes) (t2 : T) : Prop := exists fs, Replay t2 q fs t1.
  Definition RQc (s : T * list bytes * T) (p : list F) : Prop := let '(t1, q, t2) := s in Replay t2 q p t1.

  Theorem abs_ajinv : te0 = td0 -> AJointInv (AbsEnc Ok interp upd te0) (AbsDec interp upd td0) AJc.
  Proof.
    intros E. split.
    - intros t1 t2 I1 I2. cbn in I1, I2. rewrite I1, I2, E. exists []. constructor.
    - intros t1 q t2 x m t1' (fs & R) (K & A & ->). exists (fs ++ [x]). exact (replay_snoc _ _ _ _ _ _ R A).
    - intros t1 m q t2 o t2' (fs & R) (A & ->). destruct (replay_cons _ _ _ _ _ R) as (f & fs' & -> & B & R').
      rewrite A in B. injection B as <-. exists fs'. exact R'.
  Qed.

  Theorem abs_aconf : te0 = td0 -> AConf (AbsEnc Ok interp upd te0) (AbsDec interp upd td0) AId AJc RQc.
  Proof.
    intros E. split; [|split].
    - intros t1 t2 I1 I2. cbn in I1, I2. exists []. split; [reflexivity|]. cbn. rewrite I1, I2, E. constructor.
    - intros t1 q t2 p x m t1' _ R (K & A & ->). cbn in R. exists (p ++ [x]).
      split; [cbn; split; [exact K|reflexivity]|exact (replay_snoc _ _ _ _ _ _ R A)].
    - intros t1 m q t2 p o t2' _ R (A & ->). cbn in R. destruct (replay_cons _ _ _ _ _ R) as (f & fs' & -> & B & R').
      rewrite A in B. injection B as <-. exists fs'. split; [reflexivity|exact R'].
  Qed.

  Theorem async_codec {Ex D : Type} (enc : Ex -> F -> Ex * bytes) (dec : D -> bytes -> option (D * F)) en0 d0 ae ad :
    EncContract enc Ok interp upd ae -> DecSound dec interp upd ad -> ae en0 = te0 -> ad d0 = td0 -> te0 = td0 ->
    Refines KStep (aseq (EncP enc en0 Ok) (DecP dec d0)) AId.
  Proof.
    intros He Hd E1 E2 E.
    apply (async_joint_refines _ (AbsEnc Ok interp upd te0) _ (AbsDec interp upd td0) AId AJc RQc).
    - eexists. eapply enc_abs; eassumption.
    - eexists. eapply dec_abs; eassumption.
    - exact (abs_ajinv E).
    - exact (abs_aconf E).
  Qed.
End AsyncCodec.

(** ** P388: the one-entry codec through a buffer *)
Theorem async_witness :
  Refines KStep (aseq (EncP ESXSyncWitness.henc None (fun _ => True)) (DecP ESXSyncWitness.hdec None))
                (AId (fun (_ : list field) => True)).
Proof.
  destruct witness_components as (He & _ & _ & _).
  eapply (async_codec (fun _ => True) hinterp hupd None None); [exact He|exact hdec_sound|reflexivity|reflexivity|reflexivity].
Qed.

Lemma hinterp_lit t fs : hinterp t (Byte.x03 :: ESXSyncWitness.sfs fs) = Some fs.
Proof. unfold hinterp. rewrite ESXSyncWitness.hdec_lit. reflexivity. Qed.

Definition wb (fs : list field) : bytes := Byte.x03 :: ESXSyncWitness.sfs fs.

(** Two blocks in flight before the decoder reads either. *)
Theorem async_lag :
  SObs (aseq (WEnc None) (WDec None)) [Some hfs2; Some hfs1; None; None] [None; None; Some hfs2; Some hfs1].
Proof.
  exists (None, [], None). split; [cbn; split; [reflexivity|split; reflexivity]|].
  apply (SCons (aseq (WEnc None) (WDec None)) _ _ _ (Some hfs2, [wb hfs2], None)).
  { exact (ALeft (WEnc None) (WDec None) None [] None hfs2 (wb hfs2) (Some hfs2) (conj I (conj (hinterp_lit _ _) eq_refl))). }
  apply (SCons (aseq (WEnc None) (WDec None)) _ _ _ (Some hfs1, [wb hfs2; wb hfs1], None)).
  { exact (ALeft (WEnc None) (WDec None) (Some hfs2) [wb hfs2] None hfs1 (wb hfs1) (Some hfs1) (conj I (conj (hinterp_lit _ _) eq_refl))). }
  apply (SCons (aseq (WEnc None) (WDec None)) _ _ _ (Some hfs1, [wb hfs1], Some hfs2)).
  { exact (ARight (WEnc None) (WDec None) (Some hfs1) (wb hfs2) [wb hfs1] None hfs2 (Some hfs2) (conj (hinterp_lit _ _) eq_refl)). }
  apply (SCons (aseq (WEnc None) (WDec None)) _ _ _ (Some hfs1, [], Some hfs1)).
  { exact (ARight (WEnc None) (WDec None) (Some hfs1) (wb hfs1) [] (Some hfs2) hfs1 (Some hfs1) (conj (hinterp_lit _ _) eq_refl)). }
  constructor.
Qed.

(** ** P389 *)
(** A reachable state of the buffered system where the two tables differ. *)
Theorem async_desync :
  exists s, Reach (sp_st (aseq (WEnc None) (WDec None))) (option (list field) * option (list field))
              (sp_init (aseq (WEnc None) (WDec None))) (Step (aseq (WEnc None) (WDec None))) s /\
            ~ AJ (P1 := WEnc None) (P2 := WDec None) (fun t1 _ t2 => t1 = t2) s.
Proof.
  exists (Some hfs1, [wb hfs1], None). split.
  - apply (RNext _ _ _ _ (None, [], None) (Some hfs1, None)).
    + apply RInit. cbn. split; [reflexivity|split; reflexivity].
    + exact (ALeft (WEnc None) (WDec None) None [] None hfs1 (wb hfs1) (Some hfs1) (conj I (conj (hinterp_lit _ _) eq_refl))).
  - intros E. cbn in E. discriminate E.
Qed.

(** Equal tables: a synchronous joint invariant, not an asynchronous
    one; the replay relation is. *)
Theorem sync_not_async :
  JointInv (WEnc None) (WDec None) (fun t1 t2 => t1 = t2) /\
  ~ AJointInv (WEnc None) (WDec None) (fun t1 _ t2 => t1 = t2) /\
  AJointInv (WEnc None) (WDec None) (AJc hinterp hupd).
Proof.
  split; [exact (abs_jinv (fun _ => True) hinterp hupd None None eq_refl)|]. split.
  - intros H. assert (E : Some hfs1 = None).
    { apply (aji_left _ _ _ H None [] None hfs1 (wb hfs1) (Some hfs1) eq_refl).
      exact (conj I (conj (hinterp_lit _ _) eq_refl)). }
    discriminate E.
  - exact (abs_ajinv (fun _ => True) hinterp hupd None None eq_refl).
Qed.

(** The joint initial condition cannot be dropped. *)
Theorem ajinit_needed :
  SObs (aseq (WEnc (Some hfs1)) (WDec (Some hfs2))) [Some hfs1; None] [None; Some hfs2] /\
  ~ SObsLe (aseq (WEnc (Some hfs1)) (WDec (Some hfs2))) (AId (fun (_ : list field) => True)).
Proof.
  assert (O : SObs (aseq (WEnc (Some hfs1)) (WDec (Some hfs2))) [Some hfs1; None] [None; Some hfs2]).
  { exists (Some hfs1, [], Some hfs2). split; [cbn; split; [reflexivity|split; reflexivity]|].
    apply (SCons (aseq (WEnc (Some hfs1)) (WDec (Some hfs2))) _ _ _ (Some hfs1, [[Byte.x02]], Some hfs2)).
    { exact (ALeft (WEnc (Some hfs1)) (WDec (Some hfs2)) (Some hfs1) [] (Some hfs2) hfs1 [Byte.x02] (Some hfs1)
               (conj I (conj eq_refl eq_refl))). }
    apply (SCons (aseq (WEnc (Some hfs1)) (WDec (Some hfs2))) _ _ _ (Some hfs1, [], Some hfs2)).
    { exact (ARight (WEnc (Some hfs1)) (WDec (Some hfs2)) (Some hfs1) [Byte.x02] [] (Some hfs2) hfs2 (Some hfs2)
               (conj eq_refl eq_refl)). }
    constructor. }
  split; [exact O|]. intros H. apply H in O. destruct O as (p & Ip & R). cbn in Ip. subst p.
  inversion R as [|s x o s' xs os St R1]; subst. cbn in St. destruct St as (_ & ->).
  inversion R1 as [|s2 x2 o2 s2' xs2 os2 St2 _]; subst. cbn in St2. injection St2 as E _. discriminate E.
Qed.

(** ** P390: summary *)
Definition P3AsyncBaseline : Prop :=
  (forall (In Mid Out : Type) (I1 P1 : @SP In Mid) (I2 P2 : @SP Mid Out) Q J RQ,
     Refines KStep I1 P1 -> Refines KStep I2 P2 -> AJointInv P1 P2 J -> AConf P1 P2 Q J RQ ->
     Refines KStep (aseq I1 I2) Q) /\
  (forall (In Mid Out : Type) (P1 : @SP In Mid) (P2 : @SP Mid Out) J, AJointInv P1 P2 J ->
     Invariant (sp_st (aseq P1 P2)) (option In * option Out) (sp_init (aseq P1 P2)) (Step (aseq P1 P2)) (AJ J)) /\
  (forall (In Mid Out : Type) (P1 : @SP In Mid) (P2 : @SP Mid Out) J, AJointInv P1 P2 J -> JointInv P1 P2 (fun t1 t2 => J t1 [] t2)) /\
  (forall (In Mid Out : Type) (P1 : @SP In Mid) (P2 : @SP Mid Out) xs os, SObs (seq P1 P2) xs os -> SObs (aseq P1 P2) (sin xs) (sout os)) /\
  (forall (Ex D F T : Type) enc dec (en0 : Ex) (d0 : D) (Ok : F -> Prop) (interp : T -> bytes -> option F) upd te0 td0 ae ad,
     EncContract enc Ok interp upd ae -> DecSound dec interp upd ad -> ae en0 = te0 -> ad d0 = td0 -> te0 = td0 ->
     Refines KStep (aseq (EncP enc en0 Ok) (DecP dec d0)) (AId Ok)) /\
  Refines KStep (aseq (EncP ESXSyncWitness.henc None (fun _ => True)) (DecP ESXSyncWitness.hdec None)) (AId (fun (_ : list field) => True)) /\
  (JointInv (WEnc None) (WDec None) (fun t1 t2 => t1 = t2) /\ ~ AJointInv (WEnc None) (WDec None) (fun t1 _ t2 => t1 = t2)) /\
  ~ SObsLe (aseq (WEnc (Some hfs1)) (WDec (Some hfs2))) (AId (fun (_ : list field) => True)).

Theorem p3_async_baseline : P3AsyncBaseline.
Proof.
  split; [intros; eapply async_joint_refines; eassumption|].
  split; [intros; apply ajinv_reach; assumption|]. split; [intros; apply ajinv_sync; assumption|].
  split; [intros; apply seq_aseq; assumption|].
  split; [intros Ex D F T enc dec en0 d0 Ok interp upd te0 td0 ae ad He Hd E1 E2 E;
          exact (async_codec Ok interp upd te0 td0 enc dec en0 d0 ae ad He Hd E1 E2 E)|].
  split; [exact async_witness|]. split; [split; [exact (proj1 sync_not_async)|exact (proj1 (proj2 sync_not_async))]|].
  exact (proj2 ajinit_needed).
Qed.
