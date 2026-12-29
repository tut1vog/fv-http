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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
From FvHttp Require Import HFPersist TREnds TRBook QAFrame QAPace.
From IVDelta Require Import DeltaText DeltaLife DeltaCover DeltaTexts DeltaNgx DeltaFollow DeltaUp.
From IVDelta Require DeltaLead.
From IVDelta Require Import DeltaWhose DeltaDuo DeltaDown.
From FvHttp Require QARead.
From IVDelta Require Import DeltaHop DeltaEnds DeltaBoth.
From IVLife Require Import RplyLook NgxShut RplyPlus.
From IVLife Require Import RespEvents HccClient HccInterim.

From IVDelta Require Import DeltaPast DeltaShut DeltaSide DeltaSent.
From IVLife Require Import RplyPart RplyStream.
From FvHttp Require Import HXWrite HXReply HXPledge HXGrow HXGrowFact HXGrowFrame.
From IVDelta Require Import DeltaOpen DeltaGrow DeltaFlow DeltaFlowOn.
From IVDelta Require Import DeltaJoint DeltaFlowJoint.
From IVDelta Require Import DeltaFact.
From FvHttp Require HFExpect.
From IVDelta Require Import DeltaLaid.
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
Variables (qs : list request) (cx : HFTargetUri.inbound).
Hypothesis HS : HeadStop.HeadStops K C Kq.                                      (* IV-O411 *)
Variable rp : RProfile.
Variables (ck cd : ccfg) (sd su : scfg).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist su = true) (Lv : k_lv su = Must).
Hypotheses (Q1 : c_persist ck = true) (Q2 : k_persist sd = true) (Lw : k_lv sd = Must).

Variable hr : hrule.
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation TStep := (tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation Env2 := (Env2 K cap B qs [] cx).
Local Abbreviation later := (later K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp).
Local Abbreviation PRun := (plrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation PStp := (pstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation usteps := (under_steps K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation FRun := (frun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation FStep := (fstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation hp t := (p_of K (h_s K (t_e K t))).
Local Abbreviation wrote t := (evs (l_W (h_l K (t_e K t)))).
Local Abbreviation Wa := (Wrote_as K qs).
Local Abbreviation rqs := (asks_of qs).
Local Abbreviation str := (str K).
Local Abbreviation at_t s := (pl_t K (st_p K s)).
Local Abbreviation wr0 t := (length (p_out (hp t))).

Local Abbreviation nR t := (length (l_R (h_l K (t_e K t)))).
Local Abbreviation nx t := (h_n K (t_e K t)).
Local Abbreviation lr t := (l_R (h_l K (t_e K t))).
Local Abbreviation lw t := (l_W (h_l K (t_e K t))).
Local Abbreviation plus := (plus K).
Local Abbreviation wait_on := (wait_on K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs [] cx rp).
Local Abbreviation USide := (USide K qs cd su).
Local Abbreviation UFol := (UFol K qs).
Local Abbreviation Flow := (Flow K B qs ck sd hr).
Local Abbreviation SFol := (SFol K B qs).
Local Abbreviation FShown := (FShown K ck sd hr).
Local Abbreviation marks_of := (marks_of K).
Local Abbreviation begun := (begun K).

Local Abbreviation SDom := (SDom K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs cx rp).
Local Abbreviation SJRel := (SJRel K B qs ck cd sd su hr).
Local Abbreviation Decided := (Decided K).
Local Abbreviation sources := (sources K).
Local Abbreviation taken := (taken K).
Local Abbreviation fcount := (fcount K B).
Local Abbreviation wrote' t := (evs (l_W (h_l K (t_e K t)))).
Local Abbreviation made := (made K).
Local Abbreviation text s := (text K s).
(** ** The facts of a history, with no execution chosen (IV1004)

    [Seen h M k f] is [DeltaFact.FactAt] with every part read from the
    states of the two programs and of the client at the moment [k]
    ([down_state], [up_state], [going_state]), and from the history where
    HAProxy decided ([Decided]).  No joint execution of HF-X is in it, and
    nothing that a verdict could depend on. *)
Inductive Seen (h : nat -> str) (M k : nat) : ifact -> Prop :=
| SE_view c f : ViewFact c (match c with Front => down_state K B qs (h k) | Back => up_state K qs (h k) end) f -> Seen h M k f
| SE_going g : going_state K (h k) = Some g -> Seen h M k (FGoing g)
| SE_from p c : Decided h M p c -> ca_made c <= k -> Seen h M k (FFrom p (ca_src c) (ca_read c) (ca_made c))
| SE_fwd i j : HccWhose.Forwarded K qs (gof K (t_e K (at_t (h k)))) (t_n K (at_t (h k))) i j -> Seen h M k (FFwd i j)
| SE_framed c : st_c K (h k) = Some c -> Seen h M k (FFramed (nR (at_t (h k))) (now_up (hp (at_t (h k)))) (p_pos (hp (at_t (h k)))) (oh_len (cu_h c)) (oh_bound (cu_h c)) (cu_k c))
| SE_stop w : stop_of (st_fate K (h k)) = Some w -> Seen h M k (FStop w).
Theorem seen_is h M J k f : SDom h M -> SJRel h M J -> k <= M -> Seen h M k f <-> FactAt K qs h J k f.
Proof.
  intros D A L. assert (Ed : down_view J k = down_state K B qs (h k)) by (eapply down_view_is; eassumption). assert (Eu : up_view J k = up_state K qs (h k)) by (eapply up_view_is; eassumption). assert (Eg : going_view J k = going_state K (h k)) by (eapply going_view_is; eassumption).
  split.
  - intros [c g V0|g G|p c Dc Lc|i j F|c Ec|w Ew].
    + apply (FA_view _ _ _ _ _ c). destruct c; [rewrite Ed|rewrite Eu]; exact V0.
    + apply FA_going. rewrite Eg. exact G.
    + apply FA_from; [|exact Lc]. pose proof Dc as (B1 & Lm & _). assert (So : (exists y, sources (h M) = sources (h (ca_made c)) ++ y) /\ taken (h (ca_made c)) <= taken (h M)) by (eapply src_on; [exact D|lia]). destruct So as ((y & Ey) & _).
      assert (Lp : p < length (sj_causes J)) by (rewrite (sr_all _ _ _ _ _ _ _ _ _ _ _ A), Ey, length_app; pose proof (nth_lt _ _ _ B1); lia). destruct (nth_some _ _ Lp) as (c' & Ec'). pose proof (sr_cause _ _ _ _ _ _ _ _ _ _ _ A p c' Ec') as Dc'.
      assert (Q : c = c') by (eapply decided_one; eassumption). rewrite Q. exact Ec'.
    + apply FA_fwd. exact F.
    + apply FA_framed. exact Ec.
    + apply FA_stop. exact Ew.
  - intros [c g V0|g G|p c Ec Lc|i j F|c Ec|w Ew].
    + apply (SE_view _ _ _ c). destruct c; [rewrite <- Ed|rewrite <- Eu]; exact V0.
    + apply SE_going. rewrite <- Eg. exact G.
    + apply SE_from; [|exact Lc]. exact (sr_cause _ _ _ _ _ _ _ _ _ _ _ A p c Ec).
    + apply SE_fwd. exact F.
    + apply SE_framed. exact Ec.
    + apply SE_stop. exact Ew.
Qed.
Definition Seen_to (h : nat -> str) (M k : nat) (f : ifact) : Prop := k <= M /\ Seen h M k f.
Lemma joint_there h M : SDom h M -> exists J, SJRel h M J.
Proof. intros D. eapply sjoint_there; eassumption. Qed.
(** They lie in the order of [Laid], for every history of the domain; the
    joint execution is found here and is not asked for. *)
Theorem seen_laid h M : SDom h M -> Laid (Seen_to h M) M.
Proof.
  intros D. destruct (joint_there h M D) as (J & A). assert (La : Laid (fun k f => k <= M /\ FactAt K qs h J k f) M) by (eapply laid; eassumption).
  refine (laid_same _ _ M _ La). intros k f. split; intros (L & X); (split; [exact L|]); apply (seen_is h M J k f D A L); exact X.
Qed.
End GEN.
