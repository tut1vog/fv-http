(** * P3-III-C1-B (P371-P380): joint state invariants and component composition

    [P3Codec.codec_not_product] shows that a codec's round trip is not
    a lockstep simulation under any product of a relation on encoder
    states and one on decoder states: synchronisation couples the two
    states.  This file adds joint invariants to the composition theory.

    The joint invariant lives on the reference components: [J] relates a
    state of [P1] to a state of [P2].  It is a relation between two
    separately owned states (a shared abstraction), not a shared mutable
    state: each component still steps on its own state only, and
    [P3System.shared_no_decomp] still rules out shared state.

    - P372 [JointInv P1 P2 J]: the interface, [ji_init] (P373: both
      initial states related) and [ji_step] (P374: one synchronous step of
      the pair keeps the relation).  It mentions no reference for the
      system and no refinement.  [jinv_indinv], [jinv_reach]: it is an
      [INVCore] inductive invariant of [seq P1 P2], so it holds on every
      reachable state.
    - [JConf P1 P2 Q J RQ]: under [J], the pair's steps are matched by the
      system reference [Q] (a lockstep condition on one step, relative to
      [RQ]); [JConfRel]: the stateless case [Q = of_rel Rq], where it is
      only a condition on one step of the pair.
    - P375 [jconf_stepsim], [joint_sobs]: [JointInv] and [JConf] give a
      lockstep simulation of [seq P1 P2] by [Q], with relation
      [J /\ RQ], hence trace inclusion.
    - P376 [joint_system_refines]: component refinements, a
      decomposition, the interface contract, [JointInv] and [JConf] give
      the system refinement against [Q], for every refinement kind
      [system_refines] supports.  [stepsim_seq_inv]: product simulations
      compose and also carry a joint invariant of the implementations.
    - P377 [system_refines_joint]: [system_refines] is the special case
      [J = True], [Q = seq P1 P2], [RQ] = equality; [jinv_product]: a
      product of two local invariants is a joint invariant.
    - P378 [AbsEnc], [AbsDec]: reference encoder and decoder over a
      shared table semantics ([interp], [upd]); [abs_jinv]: equal tables
      are a joint invariant when the tables start equal; [abs_jconf]: the
      pair then conforms to the identity; [enc_abs], [dec_abs]: an
      encoder satisfying [P3Codec.EncContract] and a sound decoder
      ([DecSound]) refine the references by lockstep simulation;
      [codec_joint]: the codec round trip, now through the composition
      theorem.
    - P379 [witness_joint]: [ESXSyncWitness]'s one-entry codec;
      [jinit_needed], [jpres_needed]: the joint initial condition and the
      joint preservation cannot be dropped.
    - P380 [P3JointBaseline], [p3_joint_baseline].

    Model only.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec INVCore IPCompose P3Core P3Compose P3System P3Codec.
From FvHttp Require ESXSyncWitness.
Import ListNotations.

Section Joint.
  Context {In Mid Out : Type}.

  (** ** P372-P374 *)
  Record JointInv (P1 : @SP In Mid) (P2 : @SP Mid Out) (J : sp_st P1 -> sp_st P2 -> Prop) : Prop := {
    ji_init : forall t1 t2, sp_init P1 t1 -> sp_init P2 t2 -> J t1 t2;
    ji_step : forall t1 t2 x m o t1' t2', J t1 t2 -> sp_step P1 t1 x m t1' -> sp_step P2 t2 m o t2' -> J t1' t2'
  }.

  Theorem jinv_indinv P1 P2 J : JointInv P1 P2 J ->
    IndInv (sp_st (seq P1 P2)) (In * Out) (sp_init (seq P1 P2)) (Step (seq P1 P2)) (fun s => J (fst s) (snd s)).
  Proof.
    intros H. split.
    - intros (t1, t2) (I1 & I2). exact (ji_init _ _ _ H t1 t2 I1 I2).
    - intros (t1, t2) (x, o) (t1', t2') Jt (m & S1 & S2). exact (ji_step _ _ _ H _ _ _ _ _ _ _ Jt S1 S2).
  Qed.

  Theorem jinv_reach P1 P2 J : JointInv P1 P2 J ->
    Invariant (sp_st (seq P1 P2)) (In * Out) (sp_init (seq P1 P2)) (Step (seq P1 P2)) (fun s => J (fst s) (snd s)).
  Proof. intros H. apply ind_invariant, jinv_indinv, H. Qed.

  (** Under [J], the pair's steps are matched by the system reference. *)
  Definition JConf (P1 : @SP In Mid) (P2 : @SP Mid Out) (Q : @SP In Out) (J : sp_st P1 -> sp_st P2 -> Prop)
    (RQ : sp_st P1 * sp_st P2 -> sp_st Q -> Prop) : Prop :=
    (forall t1 t2, sp_init P1 t1 -> sp_init P2 t2 -> exists q, sp_init Q q /\ RQ (t1, t2) q) /\
    (forall t1 t2 q x m o t1' t2', J t1 t2 -> RQ (t1, t2) q -> sp_step P1 t1 x m t1' -> sp_step P2 t2 m o t2' ->
       exists q', sp_step Q q x o q' /\ RQ (t1', t2') q').

  (** The stateless case: a condition on one step of the pair. *)
  Definition JConfRel (P1 : @SP In Mid) (P2 : @SP Mid Out) (Rq : In -> Out -> Prop) (J : sp_st P1 -> sp_st P2 -> Prop) : Prop :=
    forall t1 t2 x m o t1' t2', J t1 t2 -> sp_step P1 t1 x m t1' -> sp_step P2 t2 m o t2' -> Rq x o.

  Theorem jconfrel_jconf P1 P2 Rq J : JConfRel P1 P2 Rq J -> JConf P1 P2 (of_rel Rq) J (fun _ _ => True).
  Proof.
    intros H. split; [intros; exists tt; split; exact I|].
    intros t1 t2 q x m o t1' t2' Jt _ S1 S2. exists tt. split; [exact (H _ _ _ _ _ _ _ Jt S1 S2)|exact I].
  Qed.

  (** ** P375 *)
  Theorem jconf_stepsim P1 P2 Q J RQ : JointInv P1 P2 J -> JConf P1 P2 Q J RQ ->
    StepSim (seq P1 P2) Q (fun s q => J (fst s) (snd s) /\ RQ s q).
  Proof.
    intros Hj (Ci & Cs). split.
    - intros (t1, t2) (I1 & I2). destruct (Ci t1 t2 I1 I2) as (q & Iq & R). exists q.
      split; [exact Iq|split; [exact (ji_init _ _ _ Hj t1 t2 I1 I2)|exact R]].
    - intros (t1, t2) q x o (t1', t2') (Jt & R) (m & S1 & S2).
      destruct (Cs t1 t2 q x m o t1' t2' Jt R S1 S2) as (q' & Sq & R'). exists q'.
      split; [exact Sq|split; [exact (ji_step _ _ _ Hj _ _ _ _ _ _ _ Jt S1 S2)|exact R']].
  Qed.

  Theorem joint_sobs P1 P2 Q J RQ : JointInv P1 P2 J -> JConf P1 P2 Q J RQ -> SObsLe (seq P1 P2) Q.
  Proof. intros Hj Hc. exact (stepsim_sobs _ _ _ (jconf_stepsim P1 P2 Q J RQ Hj Hc)). Qed.

  (** ** P376 *)
  Theorem joint_system_refines k1 k2 (I : @SP In Out) (I1 : @SP In Mid) (I2 : @SP Mid Out) P1 P2 Q J RQ :
    Refines k1 I1 P1 -> Refines k2 I2 P2 -> SDecomp I I1 I2 -> IContract k1 k2 P2 ->
    JointInv P1 P2 J -> JConf P1 P2 Q J RQ -> Refines (ksys k1 k2) I Q.
  Proof.
    intros H1 H2 D C Hj Hc. pose proof (system_refines k1 k2 I I1 I2 P1 P2 H1 H2 D C) as S.
    pose proof (jconf_stepsim P1 P2 Q J RQ Hj Hc) as T.
    destruct k1 as [|R1|], k2 as [|R2|]; cbn in C, S |- *; try contradiction.
    - intros xs os O. exact (stepsim_sobs _ _ _ T _ _ (S _ _ O)).
    - intros xs os O. exact (stepsim_sobs _ _ _ T _ _ (S _ _ O)).
    - intros xs os O. destruct (S _ _ O) as (os' & O' & F). exists os'. split; [exact (stepsim_sobs _ _ _ T _ _ O')|exact F].
    - intros xs os O. exact (stepsim_sobs _ _ _ T _ _ (S _ _ O)).
    - destruct S as (Rel & S). eexists. exact (StepTrans _ _ _ _ _ S T).
  Qed.

  (** Product simulations compose and carry a joint invariant of the
      implementations. *)
  Theorem stepsim_seq_inv I1 P1 I2 P2 R1 R2 Ji : StepSim I1 P1 R1 -> StepSim I2 P2 R2 -> JointInv I1 I2 Ji ->
    StepSim (seq I1 I2) (seq P1 P2) (fun s t => Ji (fst s) (snd s) /\ R1 (fst s) (fst t) /\ R2 (snd s) (snd t)).
  Proof.
    intros S1 S2 Hj. destruct (stepsim_seq _ _ _ _ _ _ S1 S2) as (Hi & Hs). split.
    - intros (s1, s2) (I1' & I2'). destruct (Hi (s1, s2) (conj I1' I2')) as (t & It & R).
      exists t. split; [exact It|split; [exact (ji_init _ _ _ Hj s1 s2 I1' I2')|exact R]].
    - intros (s1, s2) t x o (s1', s2') (Js & R) St. destruct (Hs (s1, s2) t x o (s1', s2') R St) as (t' & St' & R').
      exists t'. split; [exact St'|split; [|exact R']]. destruct St as (m & A & B). exact (ji_step _ _ _ Hj _ _ _ _ _ _ _ Js A B).
  Qed.

  (** ** P377 *)
  Theorem system_refines_joint k1 k2 (I : @SP In Out) (I1 : @SP In Mid) (I2 : @SP Mid Out) P1 P2 :
    Refines k1 I1 P1 -> Refines k2 I2 P2 -> SDecomp I I1 I2 -> IContract k1 k2 P2 ->
    Refines (ksys k1 k2) I (seq P1 P2).
  Proof.
    intros H1 H2 D C. apply (joint_system_refines k1 k2 I I1 I2 P1 P2 (seq P1 P2) (fun _ _ => True) (fun s q => q = s) H1 H2 D C).
    - split; intros; exact Logic.I.
    - split; [intros t1 t2 I1' I2'; exists (t1, t2); split; [split; assumption|reflexivity]|].
      intros t1 t2 q x m o t1' t2' _ -> S1 S2. exists (t1', t2'). split; [exists m; split; assumption|reflexivity].
  Qed.

  Theorem jinv_product P1 P2 (A : sp_st P1 -> Prop) (B : sp_st P2 -> Prop) :
    (forall t, sp_init P1 t -> A t) -> (forall t x m t', A t -> sp_step P1 t x m t' -> A t') ->
    (forall t, sp_init P2 t -> B t) -> (forall t m o t', B t -> sp_step P2 t m o t' -> B t') ->
    JointInv P1 P2 (fun t1 t2 => A t1 /\ B t2).
  Proof.
    intros A0 As B0 Bs. split.
    - intros t1 t2 I1 I2. split; [exact (A0 _ I1)|exact (B0 _ I2)].
    - intros t1 t2 x m o t1' t2' (Ha & Hb) S1 S2. split; [exact (As _ _ _ _ Ha S1)|exact (Bs _ _ _ _ Hb S2)].
  Qed.
End Joint.

(** ** P378: the codec, through the composition theorem *)
Section AbsCodec.
  Context {Ex D F T : Type}.
  Variable enc : Ex -> F -> Ex * bytes.
  Variable dec : D -> bytes -> option (D * F).
  Variables (en0 : Ex) (d0 : D) (Ok : F -> Prop).
  Variables (interp : T -> bytes -> option F) (upd : T -> F -> T) (te0 td0 : T).
  Variables (ae : Ex -> T) (ad : D -> T).

  (** Reference encoder: any bytes the table reads as the block.
      Reference decoder: the table's reading. *)
  Definition AbsEnc : @SP F bytes := mkSP T (fun t => t = te0) (fun t f b t' => Ok f /\ interp t b = Some f /\ t' = upd t f).
  Definition AbsDec : @SP bytes F := mkSP T (fun t => t = td0) (fun t b f t' => interp t b = Some f /\ t' = upd t f).

  Theorem abs_jinv : te0 = td0 -> JointInv AbsEnc AbsDec (fun t1 t2 => t1 = t2).
  Proof.
    intros E. split.
    - intros t1 t2 I1 I2. cbn in I1, I2. congruence.
    - intros t1 t2 x m o t1' t2' -> (_ & A & ->) (B & ->). rewrite A in B. injection B as ->. reflexivity.
  Qed.

  Theorem abs_jconf : JConfRel AbsEnc AbsDec (fun x y => Ok x /\ x = y) (fun t1 t2 => t1 = t2).
  Proof.
    intros t1 t2 x m o t1' t2' -> (K & A & _) (B & _). rewrite A in B. injection B as ->. split; [exact K|reflexivity].
  Qed.

  (** The decoder's soundness: what it decodes is the table's reading. *)
  Definition DecSound : Prop := forall d b f d', dec d b = Some (d', f) -> interp (ad d) b = Some f /\ ad d' = upd (ad d) f.

  Theorem enc_abs : EncContract enc Ok interp upd ae -> ae en0 = te0 -> StepSim (EncP enc en0 Ok) AbsEnc (fun e t => ae e = t).
  Proof.
    intros He E0. split.
    - intros e Ie. cbn in Ie. subst e. exists te0. split; [reflexivity|exact E0].
    - intros e t f b e' <- (K & Ee). destruct (He e f K) as (A & U). rewrite Ee in A, U. cbn in A, U.
      exists (ae e'). split; [split; [exact K|split; [exact A|exact U]]|reflexivity].
  Qed.

  Theorem dec_abs : DecSound -> ad d0 = td0 -> StepSim (DecP dec d0) AbsDec (fun d t => ad d = t).
  Proof.
    intros Hd E0. split.
    - intros d Id. cbn in Id. subst d. exists td0. split; [reflexivity|exact E0].
    - intros d t b f d' <- Dd. destruct (Hd d b f d' Dd) as (A & U). exists (ad d'). split; [split; [exact A|exact U]|reflexivity].
  Qed.

  Theorem codec_joint : EncContract enc Ok interp upd ae -> DecSound -> ae en0 = te0 -> ad d0 = td0 -> te0 = td0 ->
    Refines KStep (seq (EncP enc en0 Ok) (DecP dec d0)) (IdOk Ok).
  Proof.
    intros He Hd E1 E2 E.
    apply (joint_system_refines KStep KStep (seq (EncP enc en0 Ok) (DecP dec d0)) (EncP enc en0 Ok) (DecP dec d0)
             AbsEnc AbsDec (IdOk Ok) (fun t1 t2 => t1 = t2) (fun _ _ => True)).
    - exists (fun e t => ae e = t). exact (enc_abs He E1).
    - exists (fun d t => ad d = t). exact (dec_abs Hd E2).
    - exact (seq_decomp _ _).
    - exact I.
    - exact (abs_jinv E).
    - exact (jconfrel_jconf _ _ _ _ abs_jconf).
  Qed.
End AbsCodec.

(** ** P379: the one-entry codec *)
Lemma hdec_sound : DecSound ESXSyncWitness.hdec hinterp hupd (fun d => d).
Proof.
  intros d b f d' E. unfold hinterp. rewrite E. split; [reflexivity|exact (hdec_shape _ _ _ _ E)].
Qed.

Theorem witness_joint :
  Refines KStep (seq (EncP ESXSyncWitness.henc None (fun _ => True)) (DecP ESXSyncWitness.hdec None))
                (IdOk (fun (_ : list field) => True)).
Proof.
  destruct witness_components as (He & _ & _ & _).
  exact (codec_joint ESXSyncWitness.henc ESXSyncWitness.hdec None None (fun _ => True) hinterp hupd None None
           (fun e => e) (fun d => d) He hdec_sound eq_refl eq_refl eq_refl).
Qed.

(** The joint initial condition cannot be dropped: reference tables
    that start apart. *)
Definition WEnc (t0 : option (list field)) := @AbsEnc (list field) _ (fun _ => True) hinterp hupd t0.
Definition WDec (t0 : option (list field)) := @AbsDec (list field) _ hinterp hupd t0.

Theorem jinit_needed :
  SObs (seq (WEnc (Some hfs1)) (WDec (Some hfs2))) [hfs1] [hfs2] /\
  ~ SObsLe (seq (WEnc (Some hfs1)) (WDec (Some hfs2))) (IdOk (fun (_ : list field) => True)).
Proof.
  assert (O : SObs (seq (WEnc (Some hfs1)) (WDec (Some hfs2))) [hfs1] [hfs2]).
  { exists (Some hfs1, Some hfs2). split; [split; reflexivity|].
    apply (SCons (seq (WEnc (Some hfs1)) (WDec (Some hfs2))) (Some hfs1, Some hfs2) hfs1 hfs2 (Some hfs1, Some hfs2)); [|constructor].
    exists [Byte.x02]. split; [split; [exact I|split; reflexivity]|split; reflexivity]. }
  split; [exact O|]. intros H. apply H, of_rel_sobs in O. inversion O as [|a b l l' (_ & E)]. discriminate E.
Qed.

(** Nor the joint preservation: a decoder reference whose table update
    disagrees with the encoder's. *)
Definition WDecBad : @SP bytes (list field) :=
  mkSP (option (list field)) (fun t => t = None) (fun t b f t' => hinterp t b = Some f /\ t' = Some hfs2).

Theorem jpres_needed :
  (forall t1 t2, sp_init (WEnc None) t1 -> sp_init WDecBad t2 -> t1 = t2) /\
  ~ JointInv (WEnc None) WDecBad (fun t1 t2 => t1 = t2) /\
  ~ SObsLe (seq (WEnc None) WDecBad) (IdOk (fun (_ : list field) => True)).
Proof.
  assert (L : forall t fs, hinterp t (Byte.x03 :: ESXSyncWitness.sfs fs) = Some fs).
  { intros t fs. unfold hinterp. rewrite ESXSyncWitness.hdec_lit. reflexivity. }
  split; [intros t1 t2 I1 I2; cbn in I1, I2; congruence|]. split.
  - intros H. assert (E : Some hfs1 = Some hfs2).
    { apply (ji_step _ _ _ H None None hfs1 (Byte.x03 :: ESXSyncWitness.sfs hfs1) hfs1 (Some hfs1) (Some hfs2) eq_refl).
      - split; [exact I|split; [apply L|reflexivity]].
      - split; [apply L|reflexivity]. }
    discriminate E.
  - intros H. assert (O : SObs (seq (WEnc None) WDecBad) [hfs1; hfs1] [hfs1; hfs2]).
    { exists (None, None). split; [split; reflexivity|].
      apply (SCons (seq (WEnc None) WDecBad) (None, None) hfs1 hfs1 (Some hfs1, Some hfs2)).
      - exists (Byte.x03 :: ESXSyncWitness.sfs hfs1). split; [split; [exact I|split; [apply L|reflexivity]]|split; [apply L|reflexivity]].
      - apply (SCons (seq (WEnc None) WDecBad) (Some hfs1, Some hfs2) hfs1 hfs2 (Some hfs1, Some hfs2)); [|constructor].
        exists [Byte.x02]. split; [split; [exact I|split; reflexivity]|split; reflexivity]. }
    apply H, of_rel_sobs in O. inversion O as [|a b l l' _ F]. inversion F as [|a' b' l1 l1' (_ & E)]. discriminate E.
Qed.

(** ** P380: summary *)
Definition P3JointBaseline : Prop :=
  (forall (In Mid Out : Type) k1 k2 (I : @SP In Out) (I1 : @SP In Mid) (I2 : @SP Mid Out) P1 P2 Q J RQ,
     Refines k1 I1 P1 -> Refines k2 I2 P2 -> SDecomp I I1 I2 -> IContract k1 k2 P2 ->
     JointInv P1 P2 J -> JConf P1 P2 Q J RQ -> Refines (ksys k1 k2) I Q) /\
  (forall (In Mid Out : Type) (P1 : @SP In Mid) (P2 : @SP Mid Out) Q J RQ,
     JointInv P1 P2 J -> JConf P1 P2 Q J RQ -> StepSim (seq P1 P2) Q (fun s q => J (fst s) (snd s) /\ RQ s q)) /\
  (forall (In Mid Out : Type) (P1 : @SP In Mid) (P2 : @SP Mid Out) J, JointInv P1 P2 J ->
     Invariant (sp_st (seq P1 P2)) (In * Out) (sp_init (seq P1 P2)) (Step (seq P1 P2)) (fun s => J (fst s) (snd s))) /\
  (forall (In Mid Out : Type) k1 k2 (I : @SP In Out) (I1 : @SP In Mid) (I2 : @SP Mid Out) P1 P2,
     Refines k1 I1 P1 -> Refines k2 I2 P2 -> SDecomp I I1 I2 -> IContract k1 k2 P2 -> Refines (ksys k1 k2) I (seq P1 P2)) /\
  (forall (Ex D F T : Type) enc dec (en0 : Ex) (d0 : D) (Ok : F -> Prop) (interp : T -> bytes -> option F) upd te0 td0 ae ad,
     EncContract enc Ok interp upd ae -> DecSound dec interp upd ad -> ae en0 = te0 -> ad d0 = td0 -> te0 = td0 ->
     Refines KStep (seq (EncP enc en0 Ok) (DecP dec d0)) (IdOk Ok)) /\
  Refines KStep (seq (EncP ESXSyncWitness.henc None (fun _ => True)) (DecP ESXSyncWitness.hdec None)) (IdOk (fun (_ : list field) => True)) /\
  (~ SObsLe (seq (WEnc (Some hfs1)) (WDec (Some hfs2))) (IdOk (fun (_ : list field) => True))) /\
  (~ JointInv (WEnc None) WDecBad (fun t1 t2 => t1 = t2) /\ ~ SObsLe (seq (WEnc None) WDecBad) (IdOk (fun (_ : list field) => True))).

Theorem p3_joint_baseline : P3JointBaseline.
Proof.
  split; [intros; eapply joint_system_refines; eassumption|].
  split; [intros; apply jconf_stepsim; assumption|]. split; [intros; apply jinv_reach; assumption|].
  split; [intros; eapply system_refines_joint; eassumption|].
  split; [intros Ex D F T enc dec en0 d0 Ok interp upd te0 td0 ae ad He Hd E1 E2 E;
          exact (codec_joint enc dec en0 d0 Ok interp upd te0 td0 ae ad He Hd E1 E2 E)|].
  split; [exact witness_joint|]. split; [exact (proj2 jinit_needed)|]. exact (proj2 jpres_needed).
Qed.
