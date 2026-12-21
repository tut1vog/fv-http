(** * PES-III-D2 (PES119): from P3 system refinement to the PES
    observable guarantees, and a synthetic instance

    - PES119 [pes119]: an asynchronous decomposition of a system [I] onto
      two components, local [KStep] refinements of the components, a
      joint invariant and a conformance of the buffered reference pair to
      a reference system [Q] (P3-107), a visible correspondence of [Q]
      with the two-sided execution ([ObsCorr]) and the system contract
      ([SysC]) give [Guar] and [Causal] on every ordered observation of
      [I].  No ordering condition on the decomposition is needed
      ([PESSys.pes116]).
    - [pes119_ord]: with the ordering condition of P3-III-D3 ([OrdDec])
      and the ordered correspondence ([OrdCorr]), every ordered
      observation property of the two-sided execution, and every
      ordered property of [aseq W Vview] ([PESSys.pes112]), holds for
      [I].
    - [pes119_attr]: for a deterministic writer, the observable
      attribution holds for [I].
    - [pes119_state]: with the state correspondence ([StateCorr]), every
      reachable state of [I] has a two-sided execution with the same
      inputs and commits that is SD safe and attributed ([pes48]).  This
      speaks of the reference execution, not of [I]'s own state.
    - [pes119_instance]: a synthetic chain.  Component implementations
      [si_I1], [si_I2] (counters) refine local profiles [si_P1], [si_P2]
      (one-shot), a synchronous system [si_sys] decomposes onto them, the
      buffered profile pair conforms to [aseq si_P1 si_P2], whose ordered
      observations are those of the PES-F04 two-sided execution
      ([si_corr]), and that execution's system contract holds.  Each
      layer is a separate theorem; the conclusion is not among the
      premises.

    The components are abstract and synthetic; they model no product.
    Model only.  No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun H1Infer Coverage ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst.
From FvHttp Require Import ParserSpace PrefixSufficient ImplContract.
From FvHttp Require Import SDCorrespondence SDSyntax SDCarrier SDH1 SDMsg SDTrans SDGeneric SDGenericH1 SDTransChain SDAudit SDConsolidate.
From FvHttp Require Import ILCore ILExec ILSender ILSD PESH1 PESWriter INVCore P3Core P3Embed PESState PESJoint PESJointInstance PESObs.
From FvHttp Require Import P3Compose P3System P3Joint P3Async P3ADec P3Ord PESSys.
Import ListNotations.

Local Abbreviation Vw := (bytes * bytes * bytes)%type.

Section Unified.
  Context {X Mid : Type}.
  Variables (W : @SP X qwrite) (B : HP3).

  (** Reachable states of [JSys] are two-sided executions. *)
  Lemma jsys_reach u0 xs os u : sp_init (JSys W B) u0 -> SRunTo (JSys W B) u0 xs os u ->
    exists t, JExec W B (u :: t) /\ j_ins W B u = flat xs /\ s_got _ _ _ (j_es W B u) = flat os.
  Proof.
    intros Iu T. destruct (runto_jexec W B u0 xs os u T [] (jinit_exec W B u0 Iu)) as (t & Xe & Eo).
    pose proof (runto_len _ _ _ _ _ T) as L. destruct (pes54 W B _ Xe u t eq_refl) as (I1 & C1 & _).
    exists t. split; [exact Xe|]. rewrite <- I1, <- C1, <- ins_oseq, <- outs_oseq, Eo. cbn [ohist oseq flat_map app].
    rewrite ins_oev, outs_oev by exact L. split; reflexivity.
  Qed.

  (** ** PES119 *)
  Theorem pes119 I (I1 : @SP X Mid) (I2 : @SP Mid Vw) P1 P2 Q J RQ Lw prof b (D : ADecomp I I1 I2) :
    Refines KStep I1 P1 -> Refines KStep I2 P2 -> AJointInv P1 P2 J -> AConf P1 P2 Q J RQ ->
    ObsCorr W B Q -> SysC W B Lw prof b ->
    SafeO (GuarE W) I /\ SafeO CausalE I.
  Proof.
    intros H1 H2 Hj Hc Co Sc. pose proof (async_system_vobs I I1 I2 P1 P2 Q J RQ D H1 H2 Hj Hc) as Le.
    assert (Le' : VObsLe I (JSys W B)) by (intros vi vo V; exact (Co _ _ (Le _ _ V))).
    destruct (jsys_safe W B Lw prof b Sc) as (G & K). split.
    - apply (proj1 (safeg_iff W I)). exact (pes115 W I (JSys W B) Le' (proj2 (safeg_iff W (JSys W B)) G)).
    - exact (pes116 I (JSys W B) Le' K).
  Qed.

  Theorem pes119_ord I (I1 : @SP X Mid) (I2 : @SP Mid Vw) P1 P2 Q J RQ Lw prof b (D : ADecomp I I1 I2) :
    OrdDec D -> Refines KStep I1 P1 -> Refines KStep I2 P2 -> AJointInv P1 P2 J -> AConf P1 P2 Q J RQ ->
    OrdCorr W B Q -> SysC W B Lw prof b ->
    OObsLe I (JSys W B) /\ OObsLe I (aseq W (Vview)) /\
    (forall S, SafeO S (JSys W B) -> SafeO S I) /\ SafeO (GuarE W) I /\ SafeO CausalE I.
  Proof.
    intros Od H1 H2 Hj Hc Co Sc. pose proof (async_system_oobs I I1 I2 P1 P2 Q J RQ D Od H1 H2 Hj Hc) as Le.
    pose proof (oobsle_trans _ _ _ Le Co) as Le'. destruct (jsys_safe W B Lw prof b Sc) as (G & K).
    split; [exact Le'|]. split; [exact (oobsle_trans _ _ _ Le' (pes112 W B Lw prof b Sc))|].
    split; [intros S HS; exact (safeo_transfer S I (JSys W B) Le' HS)|].
    split; [exact (safeo_transfer _ I (JSys W B) Le' G)|exact (safeo_transfer _ I (JSys W B) Le' K)].
  Qed.

  Theorem pes119_attr I (I1 : @SP X Mid) (I2 : @SP Mid Vw) P1 P2 Q J RQ Lw prof b (D : ADecomp I I1 I2) :
    WDet W -> Refines KStep I1 P1 -> Refines KStep I2 P2 -> AJointInv P1 P2 J -> AConf P1 P2 Q J RQ ->
    ObsCorr W B Q -> SysC W B Lw prof b -> SafeO (AttrE W) I.
  Proof.
    intros Dt H1 H2 Hj Hc Co Sc. pose proof (async_system_vobs I I1 I2 P1 P2 Q J RQ D H1 H2 Hj Hc) as Le.
    assert (Le' : VObsLe I (JSys W B)) by (intros vi vo V; exact (Co _ _ (Le _ _ V))).
    destruct (jsys_safe W B Lw prof b Sc) as (G & _).
    apply (pes117_transfer W W I (JSys W B) Le' (fun xs os O => O)). intros h O. exact (pes117_det W h Dt (G h O)).
  Qed.

  Theorem pes119_state I (I1 : @SP X Mid) (I2 : @SP Mid Vw) P1 P2 Q J RQ Rel Lw prof b (D : ADecomp I I1 I2) :
    Refines KStep I1 P1 -> Refines KStep I2 P2 -> AJointInv P1 P2 J -> AConf P1 P2 Q J RQ ->
    StateCorr W B Q Rel -> SysC W B Lw prof b ->
    forall s0 xs os s, sp_init I s0 -> SRunTo I s0 xs os s ->
      exists j t, JExec W B (j :: t) /\ j_ins W B j = flat xs /\ s_got _ _ _ (j_es W B j) = flat os /\
        SDSafeSt (j_es W B j) (map (j_es W B) (j :: t)) /\ Attr W B j.
  Proof.
    intros H1 H2 Hj Hc Co Sc s0 xs os s I0 T.
    destruct (async_system_refines I I1 I2 P1 P2 Q J RQ D H1 H2 Hj Hc) as (R1 & S1).
    pose proof (StepTrans _ _ _ _ _ S1 (hide_stepsim _ _ _ Co)) as S.
    destruct (proj1 S s0 I0) as (u0 & Iu & R0).
    destruct (runto_sim _ _ _ S s0 xs os s T u0 R0) as (u & Tu & _).
    destruct (runto_hide _ _ _ _ _ Tu) as (ys & ps & T1 & E1 & E2).
    destruct (runto_hide _ _ _ _ _ (runto_ohide _ _ _ _ _ T1)) as (zs & qs & T2 & F1 & F2).
    destruct (jsys_reach u0 zs qs u Iu T2) as (t & Xe & Ei & Ec).
    destruct (pes59 W B Lw prof b u t Sc Xe) as ((Sd & At) & _).
    exists u, t. split; [exact Xe|]. split; [congruence|]. split; [congruence|]. auto.
  Qed.
End Unified.

(** ** PES119: a synthetic instance *)

Definition si_I1 : @SP unit unit := mkSP nat (fun n => n = 0) (fun n _ _ n' => n = 0 /\ n' = 1).
Definition si_P1 : @SP unit unit := mkSP bool (fun b => b = false) (fun b _ _ b' => b = false /\ b' = true).
Definition si_I2 : @SP unit Vw := mkSP nat (fun n => n = 0) (fun n _ o n' => n = 0 /\ n' = 1 /\ o = v1).
Definition si_P2 : @SP unit Vw := mkSP bool (fun b => b = false) (fun b _ o b' => b = false /\ b' = true /\ o = v1).
Definition si_sync : @SP unit Vw := mkSP bool (fun b => b = false) (fun b _ o b' => b = false /\ b' = true /\ o = v1).

Definition si_d (b : bool) : nat := if b then 1 else 0.

(** Layer 1: local profile refinement of each component. *)
Theorem si_local1 : Refines KStep si_I1 si_P1.
Proof.
  exists (fun n b => n = si_d b). split.
  - intros n ->. exists false. split; reflexivity.
  - intros n b x m n' -> (E & ->). destruct b; [discriminate E|]. exists true. split; [split; reflexivity|reflexivity].
Qed.

Theorem si_local2 : Refines KStep si_I2 si_P2.
Proof.
  exists (fun n b => n = si_d b). split.
  - intros n ->. exists false. split; reflexivity.
  - intros n b x o n' -> (E & -> & ->). destruct b; [discriminate E|]. exists true. split; [split; [reflexivity|split; reflexivity]|reflexivity].
Qed.

(** Layer 2: the system decomposes onto the components. *)
Definition si_dec : SDecomp si_sync si_I1 si_I2.
Proof.
  refine (@mkDec unit unit Vw si_sync si_I1 si_I2 si_d si_d _ _).
  - intros s ->. split; reflexivity.
  - intros s x o s' (-> & -> & ->). exists tt. split; [split; reflexivity|split; [reflexivity|split; reflexivity]].
Defined.

Definition si_sys : @SP (option unit) (option Vw) := slift si_sync.
Definition si_adec : ADecomp si_sys si_I1 si_I2 := sdec_adec si_sync si_I1 si_I2 si_dec.

Theorem si_orddec : OrdDec si_adec.
Proof. exact (sync_orddec si_sync si_I1 si_I2 si_dec). Qed.

Definition si_J (t1 : bool) (q : list unit) (t2 : bool) : Prop := True.

Theorem si_ajinv : AJointInv si_P1 si_P2 si_J.
Proof. split; intros; exact Logic.I. Qed.

Theorem si_aconf : AConf si_P1 si_P2 (aseq si_P1 si_P2) si_J (fun s u => s = u).
Proof.
  split; [|split].
  - intros t1 t2 I1 I2. exists (t1, [], t2). split; [split; [exact I1|split; [reflexivity|exact I2]]|reflexivity].
  - intros t1 q t2 u x m t1' _ <- S. eexists. split; [exact (ALeft si_P1 si_P2 t1 q t2 x m t1' S)|reflexivity].
  - intros t1 m q t2 u o t2' _ <- S. eexists. split; [exact (ARight si_P1 si_P2 t1 m q t2 o t2' S)|reflexivity].
Qed.

(** Layer 3: the system refines the hidden reference (P3-III-D3). *)
Theorem si_system : Refines KStep si_sys (ohide (aseq si_P1 si_P2)).
Proof.
  exact (async_system_oref si_sys si_I1 si_I2 si_P1 si_P2 _ si_J _ si_adec si_orddec si_local1 si_local2 si_ajinv si_aconf).
Qed.

(** Layer 4: the ordered observations of the reference are those of the
    PES-F04 two-sided execution. *)
Lemma si_runs xs os : SRun (aseq si_P1 si_P2) (false, [], false) xs os ->
  oev (combine xs os) = [] \/ oev (combine xs os) = [inl tt] \/ oev (combine xs os) = [inl tt; inr v1].
Proof.
  intros R. inversion R as [|c x o c' xs1 os1 St R1]; subst; [left; reflexivity|].
  destruct (astep_inv si_P1 si_P2 false [] false x o c' St) as
    [(a & m & t1' & -> & -> & (_ & ->) & ->)|(n & q' & b & t2' & E & _)]; [|discriminate E].
  inversion R1 as [|c x o c' xs2 os2 St2 R2]; subst; [right; left; destruct a; reflexivity|].
  destruct (astep_inv si_P1 si_P2 true ([] ++ [m]) false x o c' St2) as
    [(a' & m' & t1'' & _ & _ & (E & _) & _)|(n & q' & b & t2' & E & -> & -> & (_ & -> & ->) & ->)]; [discriminate E|].
  cbn in E. injection E as <- <-.
  inversion R2 as [|c x o c' xs3 os3 St3 R3]; subst; [right; right; destruct a; reflexivity|].
  destruct (astep_inv si_P1 si_P2 true [] true x o c' St3) as
    [(a' & m' & t1'' & _ & _ & (E & _) & _)|(n' & q'' & b' & t2'' & E & _)]; discriminate E.
Qed.

Lemma jh_tails : JExec wh (two_req strict) [j0] /\ JExec wh (two_req strict) [j1; j0] /\
  JExec wh (two_req strict) [j3; j2; j1; j0].
Proof.
  pose proof jh_exec as X6. unfold jh in X6.
  pose proof (jexec_tail _ _ _ _ X6 ltac:(discriminate)) as X5.
  pose proof (jexec_tail _ _ _ _ X5 ltac:(discriminate)) as X4.
  pose proof (jexec_tail _ _ _ _ X4 ltac:(discriminate)) as X3.
  pose proof (jexec_tail _ _ _ _ X3 ltac:(discriminate)) as X2.
  pose proof (jexec_tail _ _ _ _ X2 ltac:(discriminate)) as X1.
  pose proof (jexec_tail _ _ _ _ X1 ltac:(discriminate)) as X0.
  auto.
Qed.

Theorem si_corr : OrdCorr wh (two_req strict) (aseq si_P1 si_P2).
Proof.
  intros h (xs & os & (c & Ic & R) & <-). destruct c as ((t1, q), t2). destruct Ic as (I1 & Eq & I2). cbn in I1, I2, Eq. subst.
  apply (proj2 (pes113 wh (two_req strict) _)). destruct jh_tails as (X0 & X1 & X3).
  destruct (si_runs xs os R) as [-> | [-> | ->]].
  - exists j0, []. split; [exact X0|reflexivity].
  - exists j1, [j0]. split; [exact X1|vm_compute; reflexivity].
  - exists j3, [j2; j1; j0]. split; [exact X3|vm_compute; reflexivity].
Qed.

(** Layer 5: the reference two-sided execution meets the system
    contract. *)
Theorem si_sysc : SysC wh (two_req strict) qw_ok (fun _ => strict) strict.
Proof. exact (conj wh_contract (conj (two_req_contract strict) (compatB_ok strict))). Qed.

(** The chain: the observable guarantees of the system, and one of its
    observations to show that they are not vacuous. *)
Theorem pes119_instance :
  SafeO (GuarE wh) si_sys /\ SafeO CausalE si_sys /\
  (forall S, SafeO S (JSys wh (two_req strict)) -> SafeO S si_sys) /\
  OObsLe si_sys (aseq wh Vview) /\
  OObs si_sys [inl tt; inr v1].
Proof.
  destruct (pes119_ord wh (two_req strict) si_sys si_I1 si_I2 si_P1 si_P2 _ si_J _ qw_ok (fun _ => strict) strict si_adec
              si_orddec si_local1 si_local2 si_ajinv si_aconf si_corr si_sysc) as (_ & Le & HS & G & K).
  split; [exact G|]. split; [exact K|]. split; [exact HS|]. split; [exact Le|].
  exists [Some tt], [Some v1]. split; [|reflexivity]. exists false. split; [reflexivity|].
  econstructor; [exists tt, v1; split; [reflexivity|split; [reflexivity|split; [reflexivity|split; reflexivity]]]|constructor].
Qed.
