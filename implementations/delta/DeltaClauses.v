(** * IV-XI, IV933 and IV938 (file DeltaClauses): the clauses that the
    delta replaces, and how far the pilot goes

    - [no_via], [no_max], [no_via_back]: D1 and D2.  A request that the delta
      sends on is not a [HFProxy.FwdReq], whatever the proxy's name, when
      there was no Via, and when Max-Forwards applies; the same for Via on
      responses;
    - [no_options], [stays_open]: D3, D4, D5 and most of R1 do not arise in
      the domain of IV-X: no Connection, Upgrade, TE and no name with an
      underscore is in it;
    - [state_lrun]: the execution as one of [HFXFate.LRun];
    - [covered_iff]: the states of IV-X that the pilot covers are exactly
      those at rest.  This one uses IV-X's verdict, for the part "only".

    No axiom. *)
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
From IVDelta Require Import DeltaFinal.
From FvHttp Require Import HFField.
From FvHttp Require HFProxy HapHeaders HapReq Proxy.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** D1, D2: the clauses of HF that do not hold *)
Section Clauses.
Variable cx : HFTargetUri.inbound.
Lemma sent_values q a n : Sends cx q a -> HapHeaders.has_us n = false -> ~ In n [s_connection; H1Ser.s_upgrade; s_te_n; s_transfer_encoding] -> field_values n (req_fields a) = field_values n (req_fields q).
Proof.
  intros (_ & _ & _ & [Co _ _ _ _]) U N. apply (HapForward.corr_values _ _ _ Co), HapRules.kept_name; [exact U|]. intros I. apply N. cbn in *. tauto.
Qed.
Theorem no_via q a : Sends cx q a -> field_values HFProxy.s_via_n (req_fields q) = [] -> forall lv px, ~ HFProxy.FwdReq lv px q a.
Proof.
  intros S E lv px F. destruct (HFProxy.fq_via _ _ _ _ F) as (old & _ & own & V & _).
  rewrite (sent_values q a _ S), E in V; [|reflexivity|vm_compute; intuition discriminate]. destruct old; discriminate V.
Qed.
Theorem no_max q a n : Sends cx q a -> Proxy.mf_applies (req_method q) = true -> Proxy.mf_value (req_fields q) = Some n -> forall lv px, ~ HFProxy.FwdReq lv px q a.
Proof.
  intros S M V lv px F. destruct (proj2 (HFProxy.fq_max _ _ _ _ F) n M V) as (N & V'). unfold Proxy.mf_value in *.
  rewrite (sent_values q a _ S) in V'; [|reflexivity|vm_compute; intuition discriminate]. rewrite V in V'. injection V' as V'. lia.
Qed.
Theorem no_via_back a r r' : Gives a r r' -> field_values HFProxy.s_via_n (rsp_fields r) = [] -> forall lv v px, ~ HFProxy.ViaOk lv v px (rsp_fields r) (rsp_fields r').
Proof.
  intros G E lv v px (old & _ & own & V & _). rewrite (gv_fields _ _ _ G), E in V by discriminate. destruct old; discriminate V.
Qed.
(** *** What cannot arise in the domain *)
Theorem no_options q : Dom cx q -> conn_options (req_fields q) = [] /\ (forall n, In n own_names -> field_values n (req_fields q) = []) /\ (forall n, HapHeaders.has_us n = true -> field_values n (req_fields q) = []).
Proof.
  intros [N _]. rewrite forallb_forall in N.
  assert (Own : forall n, In n own_names -> field_values n (req_fields q) = []).
  { intros n I. apply none_in. intros f If E. specialize (N f If). unfold dom_name in N. apply andb_true_iff in N as (_ & N). rewrite E in N. apply SNField.memb_in in I. rewrite I in N. discriminate N. }
  split; [unfold conn_options; rewrite (Own s_connection (or_introl eq_refl)); reflexivity|]. split; [exact Own|].
  intros n U. apply none_in. intros f If E. specialize (N f If). unfold dom_name in N. apply andb_true_iff in N as (N & _). rewrite <- E, HapReq.has_us_lower in U.
  unfold NgxHF.kept_name in N. unfold HapHeaders.has_us in U. rewrite forallb_forall in N. apply existsb_exists in U as (c & Ic & Ec). specialize (N c Ic). apply Byte.byte_dec_bl in Ec. subst c. discriminate N.
Qed.
Theorem stays_open q : Dom cx q -> ser_ok q = true -> HFPersist.ReqPersists false q.
Proof. intros D Ok. exact (proj2 (dom_reads cx q D Ok)). Qed.
End Clauses.

(** ** The execution with what may be given up: nothing is *)
Theorem state_lrun cx cd cu sd su tr : Pair cx cd cu sd su tr ->
  exists s, HFXFate.LRun (h1_front cd sd) (relay_prog cd sd (Sends cx) Gives) cu su jfresh (map (HFXFate.LDo (h1_front cd sd)) tr) s /\ HFXFate.does_ (h1_front cd sd) (map (HFXFate.LDo (h1_front cd sd)) tr) = tr.
Proof. intros [(s & bu & R & _) _ _ _]. exists s. exact (HFXFate.l_lift _ _ _ _ _ _ _ R). Qed.

Section Reach.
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


Theorem covered_iff t v1 v2 : TRun t -> Env2 t -> Views1 K cx qs us t v1 -> HccXSeen.Views K cx K0 (t_e K t) v2 ->
  ((exists tr, Pair cx cd0 cu0 sd0 su0 tr /\ twoV cd0 sd0 (vqD cx) vrD External tr = seen_two K K0 qs us t v1 v2) <-> Settled2 K qs us t).
Proof.
  intros Rn En V1 V2. split.
  - intros (tr & P & E). assert (Iff : TSafe J (seen_two K K0 qs us t v1 v2) <-> Settled2 K qs us t) by (eapply two_safe_iff; eassumption). apply Iff. rewrite <- E. exact (pair_safe _ _ _ _ _ _ P).
  - intros St. eapply state_cover; eauto.
Qed.
End Reach.
