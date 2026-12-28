From Stdlib Require Import ZArith NArith List Bool Arith Lia Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec H1Ser HFOctets RResp5 RField5.
From FvHttp Require SNTarget HFTargetUri HFNegotiate Ambiguity.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct HapState.
From FvHapBridge Require Import HapHtx.
From FvHapBridge Require HeadSpec HapNext HapEmit HapBack.
From IVHF Require NgxHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import LifeHS.
From IVLife Require ConnSafe HapForward HapMany HapSafe HapOutput HapOptions HapRules HapReads.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapFwdKeeps HapRelay HapRespSrc HapRespObs HccView.
From IVLife Require Import RespText NgxRespGen NgxRespText HapRespOut CloseRules NgxClose HapClose NgxJoint HapPtr.
From IVLife Require NgxPartial.
From IVLife Require Import RespCut RespEvents HccExpand HapInterim NgxInterim HccInterim HapFeed HapFeedOut HapFeedSrc HccFeed NgxLate NgxLateRun NgxLateNext.
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccEarly HapNums NgxPlace HapWire HccWhose HccEarlyRun HccXSeen NgxOctets HccOctets HccXLook HapSpans NgxSpans.
From FvHttp Require Import XOne XOneDec XOneH1B XOneH1Ex.
From FvHttp Require XOneH1Hist XOneView.
From FvHapBridge Require HeadStop.
From IVLife Require Import HccXSafe HccConn HccTwoLook HapTaken HapReason HccClient HccTwoSeen HccTwoFirst.
From FvHttp Require Import RHop4 Response XTwo.
From FvHttp Require Sender HFExact.
From IVLife Require Import HccTwoSafe.
From FvHttp Require Import RRole HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFContext HFXRun HFXInst HFXOctets HFXProxy HFXHops XTwoEx UHfx UHfx2.
From IVDelta Require Import DeltaExact DeltaHop DeltaHopSafe DeltaTwo DeltaPath DeltaSerial DeltaObs DeltaPict.
From IVDelta Require Import DeltaRows DeltaSem DeltaText DeltaEvs DeltaLife DeltaCover.
From FvHttp Require UClose UCand UCand2 UConvR UConvR4 UConvR5 UV02 UV02U HFXFate.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The judge of HCC-X v0.2 *)
Definition J11r := UConvR5.jdq3 UV02U.h1qu UV02U.h1qu v1of v1of.
Definition TSafe2 (o : two hobs hobs) : Prop := UCand2.TWFV J11r o /\ ~ UCand2.TConflictV J11r o /\ UCand.TCompleteR J11r o.

Lemma hop_v2 o : JSafe h1p o -> JSafe UV02U.h1qu o.
Proof.
  intros S. apply h1p_safe, UV02.safe_Q in S. destruct S as (W & N & C). exact (conj W (conj N (UV02U.complete_nil_u _ C))).
Qed.
Theorem safe_v2 o : TSafe XTwoEx.J11 o -> ~ ConvR J11r o -> TSafe2 o.
Proof.
  intros S Nr. pose proof (proj1 (UCand2.tsafe_iff _ _) S) as ((W & Un & Da) & Nc & _). pose proof (UCand.tsafe_tsafeR _ _ S) as (_ & _ & Cr).
  assert (HA : JSafe UV02U.h1qu (ta o) /\ JSafe UV02U.h1qu (tb o)).
  { destruct S as (_ & N & C). destruct W as (Wa & Wb & _). destruct C as (Ca & Cb & _). split; apply hop_v2; (split; [assumption|split; [|assumption]]); intros H; apply N; unfold TConflict, HopConf; tauto. }
  destruct HA as [(A1 & A2 & A3) (B1 & B2 & B3)]. split; [|split].
  - exact (conj W (conj Un Da)).
  - intros [H|[H|[H|H]]]; [destruct H as [H|H]; [exact (A2 H)|exact (B2 H)]|apply Nc; right; left; exact H|exact (Nr H)|apply Nc; do 3 right; exact H].
  - destruct Cr as (_ & _ & R). exact (conj A3 (conj B3 R)).
Qed.

Lemma give_kept_r a r r' m m' : Gives a r r' -> XTwo.lift v1of v1of UConvR.fwd1r (vrD m r) (vrD m' r').
Proof.
  intros [S Bo Tr F]. unfold vrD, client_view. rewrite S, Bo, Tr. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply agree_eq|]. split; [intros x y X; discriminate X|]. split; [|split; [apply agree_eq|]].
  - intros x y X Y. cbn in X, Y. injection X as <-. injection Y as <-. intros n _. apply SNField.fkeep_eq. destruct (bytes_eqb n s_conn) eqn:E; [apply bytes_eqb_eq in E; subst n; rewrite !values_none; reflexivity|].
    assert (N : n <> s_conn) by (intros ->; discriminate E). rewrite !values_plain by exact N. exact (F n N).
  - intros x y X Y. cbn in X, Y. injection Y as <-. left. reflexivity.
Qed.

(** One choice of the roles, where any with [P1] to [P6] would do. *)
Definition cd0 : ccfg := mkCcfg RoleUA true Must.
Definition sd0 : scfg := mkScfg true true HFServerRead.no_limits Must (fun _ => False).
Definition cu0 : ccfg := mkCcfg RoleProxy true Must.
Definition su0 : scfg := mkScfg false true HFServerRead.no_limits Must (fun _ => False).

Section Fin.
Variable cx : HFTargetUri.inbound.
Variables (cd cu : ccfg) (sd su : scfg).
Local Notation Pair := (Pair cx cd cu sd su).
Local Notation look := (twoV cd sd (vqD cx) vrD External).

Theorem pair_noconv t : Pair t -> ~ ConvR J11r (look t).
Proof.
  intros P (y & i & x & Iy & Rl & Ix & Sx & N). apply N. destruct P as [(s & bu & R & Se) O1 O2 Sr].
  refine (passed cd cu sd su (vqD cx) vrD External _ t s bu R O2 Sr Se _ _ y i x Iy Rl Ix Sx). intros h g n r me me' V (n1 & r1 & V1 & P). rewrite V in V1. injection V1 as _ <-.
  destruct (give_kept_r _ _ _ me me' P) as (a & b & Ea & Eb & Fw). exists a, b. split; [exact Ea|split; [exact Eb|exact (UConvR4.fwd1r_r3 _ _ Fw)]].
Qed.
Theorem pair_safe2 t : Pair t -> TSafe2 (look t).
Proof. intros P. exact (safe_v2 _ (pair_safe cx cd cu sd su t P) (pair_noconv t P)). Qed.
End Fin.

Section GEN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (qs : list request) (us : list bytes) (cx : HFTargetUri.inbound).
Local Abbreviation Run := (egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0).
Hypothesis HS : HeadStop.HeadStops K C Kq.                                      (* IV-O411 *)
Variable rp : RProfile.
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).

Local Abbreviation Env2 := (Env2 K cap B qs us cx).
Local Abbreviation Settled := (Settled K).


(** ** IV935 to IV938: a state at rest is an execution of the base with the
    delta, and is seen as it *)
Theorem state_cover (cd cu : ccfg) (sd su : scfg) t v1 v2 :
  c_persist cd = true -> k_persist sd = true -> k_lv sd = Must -> c_persist cu = true -> k_persist su = true -> k_lv su = Must ->
  TRun t -> Env2 t -> Views1 K cx qs us t v1 -> HccXSeen.Views K cx K0 (t_e K t) v2 -> Settled2 K qs us t ->
  exists tr, Pair cx cd cu sd su tr /\ twoV cd sd (vqD cx) vrD External tr = seen_two K K0 qs us t v1 v2.
Proof.
  intros P1 P2 P3 P4 P5 P6 Rn En V1 V2 St.
  assert (X : exists l, Valid (k_proxy sd) (k_proxy su) (Sends cx) Gives l /\ Clean l /\ seen_two K K0 qs us t v1 v2 = pict (vqD cx) vrD External l) by (eapply state_rounds; eassumption).
  destruct X as (l & Va & Cn & ->). destruct (rounds_run cd cu sd su (Sends cx) Gives P1 P2 P3 P4 P5 P6 (vqD cx) vrD External l Va Cn) as (tr & s & bu & R & O1 & O2 & Sr & Se & E & _).
  exists tr. split; [split; [exists s, bu; auto|assumption..]|exact E].
Qed.
(** ** IV939: safety, from the protocol theorem *)
Theorem state_safe t v1 v2 : TRun t -> Env2 t -> Views1 K cx qs us t v1 -> HccXSeen.Views K cx K0 (t_e K t) v2 -> Settled2 K qs us t ->
  TSafe J (seen_two K K0 qs us t v1 v2) /\ TSafe2 (seen_two K K0 qs us t v1 v2).
Proof.
  intros Rn En V1 V2 St. assert (X : exists tr, Pair cx cd0 cu0 sd0 su0 tr /\ twoV cd0 sd0 (vqD cx) vrD External tr = seen_two K K0 qs us t v1 v2) by (apply state_cover; auto).
  destruct X as (tr & P & <-). split; [exact (pair_safe _ _ _ _ _ _ P)|exact (pair_safe2 _ _ _ _ _ _ P)].
Qed.
(** What is not covered: a message that is only in part there.  No execution
    of the base, whatever its program, is seen so. *)
Theorem part_front (cd : ccfg) (sd : scfg) vq vr org (tr : list (pev (h1_front cd sd))) t v1 v2 :
  HapTaken.taking K (s_f K (h_s K (t_e K t))) <> None -> twoV cd sd vq vr org tr <> seen_two K K0 qs us t v1 v2.
Proof. intros N E. apply (f_equal (fun o => bp (hq (ta o)))) in E. cbn in E. destruct (HapTaken.taking _ _); [discriminate E|exact (N eq_refl)]. Qed.
Theorem part_back (cd : ccfg) (sd : scfg) vq vr org (tr : list (pev (h1_front cd sd))) t v1 v2 :
  NgxPartial.ngx_ip (nj K (t_e K t)) <> None -> twoV cd sd vq vr org tr <> seen_two K K0 qs us t v1 v2.
Proof. intros N E. apply (f_equal (fun o => bp (hq (tb o)))) in E. cbn in E. destruct (NgxPartial.ngx_ip _); [discriminate E|exact (N eq_refl)]. Qed.
End GEN.
