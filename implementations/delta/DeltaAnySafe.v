(** * IV1037 (file DeltaAnySafe): no desync between HAProxy and nginx, whatever
      octets the client wrote

    [Wide h M]: [h 0], ..., [h M] are states of a run in which the client may
    write any octets, and HAProxy takes its requests or refuses one
    ([DeltaAnyRefuse.wstep]).  No list of requests is given, and none is said
    to be well-formed.  What is asked of each state is in
    [DeltaAnyState.Here]; no part of it is about safety.

    [Any_facts]: what is read of the states, by the tables.  What the client
    meant by its octets is not known, so nothing is said of it: [Any_deeds]
    has no request that the client put or asked, and [Any_took], [Any_unsent]
    have none of its octets.  What HAProxy read of them it got, and that is
    all.  So the result is about

    - each request that HAProxy wrote and nginx read;
    - each response that nginx wrote and HAProxy read;
    - which request HAProxy forwarded for which that it had read, and which
      response it passed on for which;
    - the response that HAProxy wrote of its own.

    It is not about whether the client meant the same requests, and not about
    how the client reads the responses.

    [any_no_desync]: there is no desync in the sense of SD 2.0.  No axiom. *)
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
From IVDelta Require DeltaPartial DeltaReply.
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
From IVDelta Require Import DeltaJoint DeltaFlowJoint DeltaFact DeltaTable DeltaAnyRead DeltaAnyText DeltaAnyLog DeltaAnySpans DeltaAnyState DeltaAnyTab DeltaAnyOn DeltaAnyHalf DeltaAnyRefuse.
From IVDelta Require Import DeltaLaid DeltaFactTR DeltaCore DeltaHalf DeltaReuse.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.

Section GEN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)) (HM : HeadMarks (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variable rp : RProfile.
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation hp t := (p_of K (h_s K (t_e K t))).
Local Abbreviation wrote t := (evs (l_W (h_l K (t_e K t)))).
Local Abbreviation nR t := (length (l_R (h_l K (t_e K t)))).
Local Abbreviation nx t := (h_n K (t_e K t)).
Local Abbreviation lr t := (l_R (h_l K (t_e K t))).
Local Abbreviation lw t := (l_W (h_l K (t_e K t))).
Local Abbreviation E t := (x_e (nx t)).
Local Abbreviation mlog t := (HapBack.b_log (p_back (hp t))).
Local Abbreviation att t := (n_att (t_n K t)).


Local Abbreviation FRun := (frun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation str := (str K).
Local Abbreviation at_t s := (pl_t K (st_p K s)).
Local Abbreviation wr0 t := (length (p_out (hp t))).
Local Abbreviation Here := (Here K cap B).
Local Abbreviation asks_t := (asks_t K).
Local Abbreviation begun := (begun K).
Local Abbreviation made := (made K).
Local Abbreviation text s := (text K s).
Local Abbreviation out_items := (out_items K).
Local Abbreviation last_item := (last_item K).
Local Abbreviation dropped := (dropped K).
Local Abbreviation up_items := (up_items K).
Local Abbreviation no_of := (no_of K).


Local Abbreviation TStep := (tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation later := (later K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 [] rp).
Local Abbreviation PRun := (plrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation PStp := (pstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation FStep := (fstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation Qs := (HapDemuxSem.quiet_stages K Kq C).
Local Abbreviation asks_c := (asks_c K B).
Local Abbreviation front_items := (front_items K).
Local Abbreviation frame_of := (frame_of K).
Local Abbreviation tab_of := (tab_of K B).
Local Abbreviation hs t := (h_s K (t_e K t)).
Local Abbreviation hl t := (h_l K (t_e K t)).
Local Abbreviation seen t := (HapNums.seen K (s_f K (hs t))).

Local Abbreviation Past w := (forall k, HapDemux.d_st K w <> HapState.MHdr k).

Local Abbreviation wire t := (i_wire (x_i (nx t))).

Local Abbreviation Whole := (RplyStream.Whole K).

Local Abbreviation line_t := (conn * dir)%type.
Local Abbreviation wst := (wst K).
Local Abbreviation base := (base K).
Local Abbreviation tab_w := (tab_w K B).
Local Abbreviation wrun := (wrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Local Abbreviation wstep := (wstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Local Abbreviation Here_w := (Here_w K cap B).

(** ** What is read of the states *)
Definition bases (h : nat -> wst) (k : nat) : str := base (h k).
Definition Any_facts (h : nat -> wst) (M k : nat) (f : ifact) : Prop := k <= M /\ TabFact (fun k => tab_w (h k)) (DeltaFlowJoint.Decided K (bases h) M) k f.
Definition any_part (h : nat -> wst) (M k : nat) (c : conn) (w : dir) (i a z : nat) : Prop := k <= M /\ Halfway_a K (bases h k) c w i a z.
Record Wide (h : nat -> wst) (M : nat) : Prop := mkWide {
  wd_start : wrun (h 0); wd_step : forall k, k < M -> wstep (h k) (h (S k));
  wd_here : forall k, k <= M -> Here_w (h k) }.
(** Towards nginx the table is that of the run without the refusal. *)
Lemma back_same w : a_us (tab_w w) Back = a_us (tab_of (base w)) Back /\ a_z (tab_w w) Back = a_z (tab_of (base w)) Back /\ r_l (tab_w w) Back = r_l (tab_of (base w)) Back /\ r_z (tab_w w) Back = r_z (tab_of (base w)) Back.
Proof. destruct w; repeat split. Qed.
Lemma src_more w p m : nth_error (sources K (base w)) p = Some m -> nth_error (t_src (tab_w w)) p = Some m.
Proof. destruct w as [s|q e out got sh ce]; [auto|]. intros Q. exact (nth_old _ _ _ _ Q). Qed.
Section HIST.
Variables (h : nat -> wst) (M : nat).
Hypothesis A : Wide h M.
Lemma wd_run k : k <= M -> wrun (h k).
Proof. induction k as [|k IH]; intros Lk; [exact (wd_start _ _ A)|]. eapply WRS; [apply IH; lia|apply (wd_step _ _ A); lia]. Qed.
Lemma wd_on k k' : k <= k' -> k' <= M -> On (tab_w (h k)) (tab_w (h k')).
Proof.
  intros L. induction L as [|k' L IH]; intros Lk; [apply on_refl|]. eapply on_trans; [apply IH; lia|].
  apply (on_w K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp); [apply wd_run; lia|apply (wd_step _ _ A); lia|apply (wd_here _ _ A); lia|apply (wd_here _ _ A); lia].
Qed.
Theorem any_laid : Laid (Any_facts h M) M.
Proof.
  apply table_laid.
  - intros k Lk. exact (sound_w K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp (h k) (wd_run k Lk) (wd_here _ _ A k Lk)).
  - exact wd_on.
  - intros p c (E1 & Lm & _). split; [exact Lm|exact (src_more _ _ _ E1)].
Qed.
Lemma any_ask k c i a z : any_part h M k c ToServer i a z -> exists n s, Any_facts h M k (FPut c i a n) /\ Any_facts h M k (FSent c ToServer s) /\ a < z <= a + n /\ z <= length s.
Proof.
  intros (Lk & H). unfold bases in H. destruct (wrun_ok K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ (wd_run k Lk)) as (R & _). destruct (half_ask K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp _ _ _ _ _ R (wd_here _ _ A k Lk) H) as (-> & u & Eu & Ea & Lz & Ls).
  destruct (back_same (h k)) as (B1 & B2 & _). rewrite <- B1 in Eu, Ea. rewrite <- B2 in Ls. exists (length u), (a_z (tab_w (h k)) Back).
  split; [split; [exact Lk|]; apply tput; exists u; repeat split; auto; lia|]. split; [split; [exact Lk|]; apply tsent; reflexivity|]. split; assumption.
Qed.
Lemma any_rsp k c i a z : any_part h M k c ToClient i a z -> exists s, Any_facts h M k (FSent c ToClient s) /\ a < z <= length s /\
  ((exists p t fin, Any_facts h M k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ Any_facts h M k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g)).
Proof.
  intros (Lk & H). unfold bases in H. destruct (wrun_ok K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ (wd_run k Lk)) as (R & _). destruct (half_rsp K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp _ _ _ _ _ R (wd_here _ _ A k Lk) H) as (-> & p & t & fin & Et & Ea & (Lz & Lt) & Ls).
  destruct (back_same (h k)) as (_ & _ & B1 & B2). rewrite <- B1 in Et, Ea. rewrite <- B2 in Ls. exists (r_z (tab_w (h k)) Back).
  split; [split; [exact Lk|]; apply tsent; reflexivity|]. split; [split; assumption|]. left. exists p, t, fin. split; [|exact Lt]. split; [exact Lk|]. apply tgave. split; assumption.
Qed.

(** ** What the programs did, and what is not said of the client *)
Local Abbreviation asks_line := ((Front, ToServer) : line_t).
Definition any_all : TRDesync.deed line_t -> Prop := Did_h (Any_facts h M) (any_part h M).
Definition Of_client (d : TRDesync.deed line_t) : Prop := match d with TRDesync.Put l _ _ _ => l = asks_line | TRDesync.Asked q _ => fst q = asks_line | _ => False end.
Definition Any_deeds (d : TRDesync.deed line_t) : Prop := any_all d /\ ~ Of_client d.
Definition Any_took (l : line_t) (x : nat) (n : xid) : Prop := Took_h (Any_facts h M) (any_part h M) l x n /\ l <> asks_line.
Definition Any_unsent (l : line_t) (x : nat) : Prop := TRHistMade.Nowhere Any_deeds l x /\ l <> asks_line.
Lemma any_unsent l x : Any_unsent l x -> Unsent_h (Any_facts h M) (any_part h M) l x.
Proof. intros (N & Nl) a z e D. apply (N a z e). split; [exact D|]. exact Nl. Qed.
Theorem any_no_desync : ~ TRUnits.Desync_u Any_deeds Any_took Any_unsent.
Proof.
  intros D. apply (no_desync_any _ _ (any_part h M) any_laid any_ask any_rsp). fold any_all.
  assert (Le : forall d, Any_deeds d -> any_all d) by (intros d (X & _); exact X).
  destruct D as [[D|(l & x & n & (T & _) & U)]|[D|[D|D]]].
  - left. left. destruct D; [eapply TRDesync.DM_inside|eapply TRDesync.DM_across|eapply TRDesync.DM_short|eapply TRDesync.DM_long|eapply TRDesync.DM_cut]; eauto.
  - left. right. exists l, x, n. split; [exact T|exact (any_unsent _ _ U)].
  - right. left. destruct D as (l & a & z & e & x & q & n & n' & D1 & D2 & D3 & D4 & D5 & D6). exists l, a, z, e, x, q, n, n'. auto 10.
  - right. right. left. destruct D; [eapply TRDesync.DA_other|eapply TRDesync.DA_none|eapply TRDesync.DA_passed|eapply TRDesync.DA_own|eapply TRDesync.DA_passed_none]; eauto.
  - right. right. right. destruct D as (m & x & y & D1 & D2 & D3). exists m, x, y. auto.
Qed.
End HIST.
End GEN.
