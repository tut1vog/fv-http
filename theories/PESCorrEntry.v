(** * PES-IV-A (PES128, PES129): the constructed correspondence in the
    system theorem, and an inductive synthetic instance

    - PES129 [pes129], [pes129_vis], [pes129_state]: [PESSysEntry.pes119]
      with the correspondence hypothesis replaced by the local
      obligations of [PESCorr]: an asynchronous decomposition of [I] onto
      [I1], [I2], local [KStep] refinements into the profiles [P1], [P2],
      the writer simulation [WSim], the reader acceptance [RAcc], the
      view agreement [P2View] and the system contract give the observable
      guarantees of [I] (with [OrdDec], every ordered property of the
      two-sided execution), and, for every finite run of [I], an SD safe,
      attributed two-sided execution with the same inputs and commits.
      The reference system is [aseq P1 P2] itself; its conformance and
      joint invariant are proved once for all ([aconf_self],
      [ajinv_true]).
    - PES128 [pes128_instance], [pes128_state]: a synthetic system with
      unboundedly many requests.  The writer always writes [w_ok], the
      reader is the stateless strict parser, the profiles are stateless,
      the implementation is a synchronous counter.  The correspondence is
      obtained from [PESCorr.pes125]; every observation [reps k] (k
      requests, each answered) exists, and each has an SD safe two-sided
      execution.  Nothing is enumerated.

    - PES130 [pes130_on]: the same chain on a domain of final states,
      from the on-domain inclusion [P3PC.OObsLeOn] of P3-IV-A.

    The components are abstract and synthetic; they model no product.
    Model only.  No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun H1Infer Coverage ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst.
From FvHttp Require Import ParserSpace PrefixSufficient ImplContract.
From FvHttp Require Import SDCorrespondence SDSyntax SDCarrier SDH1 SDMsg SDTrans SDGeneric SDGenericH1 SDTransChain SDAudit SDConsolidate.
From FvHttp Require Import ILCore ILExec ILSender ILSD PESH1 PESWriter INVCore P3Core P3Embed PESState PESJoint PESJointInstance PESObs.
From FvHttp Require Import P3Compose P3System P3Joint P3Async P3ADec P3Ord P3PC PESSys PESSysEntry PESCorr.
Import ListNotations.

Local Abbreviation Vw := (bytes * bytes * bytes)%type.

Lemma ajinv_true {In Mid Out : Type} (P1 : @SP In Mid) (P2 : @SP Mid Out) : AJointInv P1 P2 (fun _ _ _ => True).
Proof. split; intros; exact Logic.I. Qed.

Lemma aconf_self {In Mid Out : Type} (P1 : @SP In Mid) (P2 : @SP Mid Out) J : AConf P1 P2 (aseq P1 P2) J (fun s u => s = u).
Proof.
  split; [|split].
  - intros t1 t2 I1 I2. exists (t1, [], t2). split; [split; [exact I1|split; [reflexivity|exact I2]]|reflexivity].
  - intros t1 q t2 u x m t1' _ <- S. eexists. split; [exact (ALeft P1 P2 t1 q t2 x m t1' S)|reflexivity].
  - intros t1 m q t2 u o t2' _ <- S. eexists. split; [exact (ARight P1 P2 t1 m q t2 o t2' S)|reflexivity].
Qed.

Section Unified.
  Context {X Mid : Type}.
  Variables (W : @SP X qwrite) (B : HP3).

  (** ** PES129 *)
  Theorem pes129 I (I1 : @SP X Mid) (I2 : @SP Mid Vw) P1 P2 mu Rw Rr Lw prof b (D : ADecomp I I1 I2) :
    OrdDec D -> Refines KStep I1 P1 -> Refines KStep I2 P2 ->
    WSim W P1 mu Rw -> RAcc B P2 mu Rr -> P2View P2 mu -> SysC W B Lw prof b ->
    OObsLe I (JSys W B) /\ OObsLe I (aseq W Vview) /\
    (forall S, SafeO S (JSys W B) -> SafeO S I) /\ SafeO (GuarE W) I /\ SafeO CausalE I.
  Proof.
    intros Od H1 H2 Ws Ra Pv Sc.
    exact (pes119_ord W B I I1 I2 P1 P2 (aseq P1 P2) (fun _ _ _ => True) (fun s u => s = u) Lw prof b D Od H1 H2
             (ajinv_true P1 P2) (aconf_self P1 P2 _) (pes125 W B P1 P2 mu Rw Rr Lw prof b Sc Ws Ra Pv) Sc).
  Qed.

  Theorem pes129_vis I (I1 : @SP X Mid) (I2 : @SP Mid Vw) P1 P2 mu Rw Rr Lw prof b (D : ADecomp I I1 I2) :
    Refines KStep I1 P1 -> Refines KStep I2 P2 ->
    WSim W P1 mu Rw -> RAcc B P2 mu Rr -> P2View P2 mu -> SysC W B Lw prof b ->
    SafeO (GuarE W) I /\ SafeO CausalE I.
  Proof.
    intros H1 H2 Ws Ra Pv Sc.
    exact (pes119 W B I I1 I2 P1 P2 (aseq P1 P2) (fun _ _ _ => True) (fun s u => s = u) Lw prof b D H1 H2
             (ajinv_true P1 P2) (aconf_self P1 P2 _)
             (pes126_obs W B P1 P2 mu Rw Rr Lw prof b (aseq P1 P2) Sc Ws Ra Pv (fun _ _ V => V)) Sc).
  Qed.

  Theorem pes129_state I (I1 : @SP X Mid) (I2 : @SP Mid Vw) P1 P2 mu Rw Rr Lw prof b (D : ADecomp I I1 I2) :
    Refines KStep I1 P1 -> Refines KStep I2 P2 ->
    WSim W P1 mu Rw -> RAcc B P2 mu Rr -> P2View P2 mu -> SysC W B Lw prof b ->
    forall s0 xs os s, sp_init I s0 -> SRunTo I s0 xs os s ->
      exists j t, JExec W B (j :: t) /\ j_ins W B j = flat xs /\ s_got _ _ _ (j_es W B j) = flat os /\
        SDSafeSt (j_es W B j) (map (j_es W B) (j :: t)) /\ Attr W B j.
  Proof.
    intros H1 H2 Ws Ra Pv Sc.
    exact (pes119_state W B I I1 I2 P1 P2 (aseq P1 P2) (fun _ _ _ => True) (fun s u => s = u) _ Lw prof b D H1 H2
             (ajinv_true P1 P2) (aconf_self P1 P2 _) (pes125_state W B P1 P2 mu Rw Rr Lw prof b Sc Ws Ra Pv) Sc).
  Qed.
  (** ** PES130: on-domain linkage with P3-IV-A ([P3PC]).  An
      implementation whose ordered observations, on a domain [D] of final
      states, are observations of [aseq P1 P2] ([P3PC.OObsLeOn], what
      [P3PC.conforms_oobs] produces from conformance evidence) inherits,
      on that domain, inclusion in the two-sided execution and the PES
      guarantees.  No decomposition of [I] is needed. *)
  Theorem pes130_on (I : @SP (option X) (option Vw)) D (P1 : @SP X Mid) (P2 : @SP Mid Vw) mu Rw Rr Lw prof b :
    OObsLeOn I (aseq P1 P2) D ->
    WSim W P1 mu Rw -> RAcc B P2 mu Rr -> P2View P2 mu -> SysC W B Lw prof b ->
    OObsLeOn I (JSys W B) D /\ forall h, OObsOn I D h -> GuarE W h /\ CausalE h.
  Proof.
    intros Le Ws Ra Pv Sc.
    pose proof (oobsleon_trans _ _ _ D Le (pes125 W B P1 P2 mu Rw Rr Lw prof b Sc Ws Ra Pv)) as L.
    split; [exact L|]. intros h O. destruct (jsys_safe W B Lw prof b Sc) as (G & K).
    exact (conj (G h (L h O)) (K h (L h O))).
  Qed.
End Unified.

(** ** PES128: an inductive synthetic instance *)

Definition sc_W : @SP unit qwrite := of_rel F_ok.
Definition sc_B : HP3 := of_parser (spec strict).
Definition sc_P1 : @SP unit unit := of_rel (fun _ _ => True).
Definition sc_P2 : @SP unit Vw := of_rel (fun _ o => o = qw_view w_ok).
Definition sc_mu (_ : unit) : qwrite := w_ok.

(** Component obligations. *)
Theorem sc_wsim : WSim sc_W sc_P1 sc_mu (fun _ _ => True).
Proof.
  split.
  - intros t1 _. exists tt. split; exact Logic.I.
  - intros t1 ws x m t1' _ _. exists tt. split; [reflexivity|exact Logic.I].
Qed.

Theorem sc_racc : RAcc sc_B sc_P2 sc_mu (fun _ _ => True).
Proof.
  split.
  - intros t2 _. exists tt. split; exact Logic.I.
  - intros t2 r m o t2' _ _ _.
    assert (H : match spec strict (qw_bytes w_ok) with OAccept r rest c => Some (rest, c) | _ => None end = Some ([], false))
      by (vm_compute; reflexivity).
    destruct (spec strict (qw_bytes w_ok)) as [rq rest c| |] eqn:E; try discriminate H.
    injection H as -> ->. exists rq, tt. split; [exact E|exact Logic.I].
Qed.

Theorem sc_view : P2View sc_P2 sc_mu.
Proof. intros t2 m o t2' E. exact E. Qed.

(** The system contract of the reference two-sided execution. *)
Theorem sc_sysc : SysC sc_W sc_B qw_ok (fun _ => strict) strict.
Proof.
  split; [|split].
  - apply wscontract_of_rel. intros i w ->. exists w_ok. split; [exact w_ok_ok|apply oeq_refl].
  - exact (proj1 (pes29 _ _) (pcontract_spec strict)).
  - exact (compatB_ok strict).
Qed.

(** The implementation: counters. *)
Definition sc_I1 : @SP unit unit := mkSP nat (fun n => n = 0) (fun n _ _ n' => n' = S n).
Definition sc_I2 : @SP unit Vw := mkSP nat (fun n => n = 0) (fun n _ o n' => n' = S n /\ o = qw_view w_ok).
Definition sc_sync : @SP unit Vw := mkSP nat (fun n => n = 0) (fun n _ o n' => n' = S n /\ o = qw_view w_ok).

Theorem sc_local1 : Refines KStep sc_I1 sc_P1.
Proof.
  exists (fun _ _ => True). split.
  - intros n _. exists tt. split; exact Logic.I.
  - intros n u x m n' _ _. exists tt. split; exact Logic.I.
Qed.

Theorem sc_local2 : Refines KStep sc_I2 sc_P2.
Proof.
  exists (fun _ _ => True). split.
  - intros n _. exists tt. split; exact Logic.I.
  - intros n u x o n' _ (_ & ->). exists tt. split; [reflexivity|exact Logic.I].
Qed.

Definition sc_dec : SDecomp sc_sync sc_I1 sc_I2.
Proof.
  refine (@mkDec unit unit Vw sc_sync sc_I1 sc_I2 (fun n => n) (fun n => n) _ _).
  - intros s ->. split; reflexivity.
  - intros s x o s' (-> & ->). exists tt. split; [reflexivity|split; reflexivity].
Defined.

Definition sc_sys : @SP (option unit) (option Vw) := slift sc_sync.
Definition sc_adec : ADecomp sc_sys sc_I1 sc_I2 := sdec_adec sc_sync sc_I1 sc_I2 sc_dec.

Fixpoint reps (k : nat) : list (unit + Vw) :=
  match k with 0 => [] | S k => inl tt :: inr (qw_view w_ok) :: reps k end.

Lemma sc_runto k n : SRunTo sc_sys n (repeat (Some tt) k) (repeat (Some (qw_view w_ok)) k) (k + n).
Proof.
  revert n. induction k as [|k IH]; intros n; [constructor|].
  apply (STCons sc_sys n (Some tt) (Some (qw_view w_ok)) (S n)).
  - exists tt, (qw_view w_ok). split; [reflexivity|split; [reflexivity|split; reflexivity]].
  - replace (S k + n) with (k + S n) by lia. exact (IH (S n)).
Qed.

Lemma oev_reps k : oev (combine (repeat (Some tt) k) (repeat (Some (qw_view w_ok)) k)) = reps k.
Proof.
  induction k as [|k IH]; [reflexivity|].
  change (oev (combine (repeat (Some tt) (S k)) (repeat (Some (qw_view w_ok)) (S k))))
    with (ev1 (Some tt, Some (qw_view w_ok)) ++ oev (combine (repeat (Some tt) k) (repeat (Some (qw_view w_ok)) k))).
  rewrite IH. reflexivity.
Qed.

Lemma flat_repeat {A} (a : A) k : flat (repeat (Some a) k) = repeat a k.
Proof. induction k as [|k IH]; [reflexivity|cbn; f_equal; exact IH]. Qed.

(** The chain on the instance; [reps k] is an observation for every
    [k]. *)
Theorem pes128_instance :
  SafeO (GuarE sc_W) sc_sys /\ SafeO CausalE sc_sys /\
  (forall S, SafeO S (JSys sc_W sc_B) -> SafeO S sc_sys) /\
  forall k, OObs sc_sys (reps k).
Proof.
  destruct (pes129 sc_W sc_B sc_sys sc_I1 sc_I2 sc_P1 sc_P2 sc_mu _ _ qw_ok (fun _ => strict) strict sc_adec
              (sync_orddec sc_sync sc_I1 sc_I2 sc_dec) sc_local1 sc_local2 sc_wsim sc_racc sc_view sc_sysc)
    as (_ & _ & HS & G & K).
  split; [exact G|]. split; [exact K|]. split; [exact HS|].
  intros k. exists (repeat (Some tt) k), (repeat (Some (qw_view w_ok)) k). split; [|apply oev_reps].
  exists 0. split; [reflexivity|].
  pose proof (runto_srun_app sc_sys _ _ _ _ [] [] (sc_runto k 0) (SNil _ _)) as R. rewrite !app_nil_r in R. exact R.
Qed.

Theorem pes128_state k : exists j t, JExec sc_W sc_B (j :: t) /\ j_ins _ _ j = repeat tt k /\
  s_got _ _ _ (j_es _ _ j) = repeat (qw_view w_ok) k /\ SDSafeSt (j_es _ _ j) (map (j_es _ _) (j :: t)) /\ Attr sc_W sc_B j.
Proof.
  destruct (pes129_state sc_W sc_B sc_sys sc_I1 sc_I2 sc_P1 sc_P2 sc_mu _ _ qw_ok (fun _ => strict) strict sc_adec
              sc_local1 sc_local2 sc_wsim sc_racc sc_view sc_sysc 0 _ _ _ eq_refl (sc_runto k 0))
    as (j & t & Xe & Ei & Ec & Sd & At).
  exists j, t. split; [exact Xe|]. split; [rewrite Ei; apply flat_repeat|].
  split; [rewrite Ec; apply flat_repeat|]. auto.
Qed.
