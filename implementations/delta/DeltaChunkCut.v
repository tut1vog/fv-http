(** * IV-F37 (file DeltaChunkCut): when a chunked request counts as cut

    [DeltaChunkAll.chunk_put] of IV-XIV-D2-A registers a request as cut from
    the moment when HAProxy has given it up ([ch_up]).  Octets of it that
    wait may still be sent after that, so one request could be registered as
    cut at more than one place.  To give up and to stop sending are two
    moments.  Here the request is cut only when it was given up and its
    direction is closed ([way_e]); until then it is open.

    - [e_laid], [exact_no_desync]: the facts lie as before, and there is no
      desync among the deeds read in this way ([E_deeds]);
    - [cut_once]: a request is now cut at one place, and nothing of it was sent
      behind it;
    - [early_cuts]: a cut that D2-A registered is a front part of what was
      sent when the direction was closed: where the two readings differ, the
      earlier one stands at or before the end.

    [DeltaSeqTab] reads all requests in this way from the start.  No axiom. *)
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
From FvHttp Require Import H1Ser HSSend HapReqLine HapHeaders HapReq HapFwd.
From HapFV Require Import HapOct HapState HapDemux.
From FvHapBridge Require Import HapHtx HapEmit.
From IVLife Require Import HapOutput.
From IVDelta Require Import DeltaGiveUp DeltaPend DeltaPendTab DeltaAnyRead DeltaAnyRefuse DeltaAnySafe DeltaChunkOut DeltaChunkMsg DeltaChunkHead DeltaChunkRead.
From IVDelta Require Import DeltaPend DeltaPendTab DeltaAnyRefuse DeltaAnySafe DeltaChunkRun DeltaChunkSafe.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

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

Local Abbreviation TabFact_g := DeltaPendTab.TabFact_g.
Local Abbreviation now p := (HapFeed.cur K (s_f K (hs (pl_t K p)))).
Local Abbreviation lives t := (j_lives (x_j (nx t))).
Local Abbreviation sent t := (sent_of K (hs t)).

Local Abbreviation chst := (chst K).
Local Abbreviation cstp := (cstp K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Local Abbreviation crun_ := (crun_ K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Local Abbreviation Here_c := (Here_c K cap B).
Local Abbreviation cbase := (cbase K).
Local Abbreviation tab_c := (tab_c K B).
Local Abbreviation way_c := (way_c K).
Local Abbreviation C_run := (C_run K).
Local Abbreviation C_ch := (C_ch K).
Local Abbreviation Cwide := (Cwide K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Definition closed (c : chst) : bool := match c with DeltaChunkRun.C_run _ _ => false | DeltaChunkRun.C_ch _ _ x => ch_cl x end.
Definition way_e (c : chst) : way := fun d => match way_c c d with Some (m, u) => Some (m, u && closed c) | None => None end.
Definition E_facts (h : nat -> chst) (M : nat) : nat -> gfact -> Prop := TabFact_g (fun k => tab_c (h k)) (fun k => way_e (h k)) M (c_dec K h M).
Section HIST.
Variables (h : nat -> chst) (M : nat).
Hypothesis A : Cwide h M.
Lemma e_sound k : k <= M -> Sound_w (tab_c (h k)) (way_e (h k)).
Proof.
  intros L. destruct (cw_sound K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp h M A k L) as [S1 S2 S3]. split; [exact S1|exact S2|]. intros d. specialize (S3 d). unfold way_e. destruct (way_c (h k) d) as [(m, u)|]; exact S3.
Qed.
Lemma closed_on k k' : k <= k' -> k' <= M -> closed (h k) = true -> closed (h k') = true.
Proof.
  intros L L' Cl0. destruct (h k) as [w|p x] eqn:E; [discriminate Cl0|]. destruct (ch_later K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp h M A k k' p x L L' E Cl0) as (p' & x' & E' & C' & _). rewrite E'. exact C'.
Qed.
Lemma e_on k k' : k <= k' -> k' <= M -> On_w (tab_c (h k)) (way_e (h k)) (tab_c (h k')) (way_e (h k')).
Proof.
  intros L L'. destruct (cw_on K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp h M A k k' L L') as [S1 S2 S3]. split; [exact S1|exact S2|]. intros d m u E. unfold way_e in *.
  destruct (way_c (h k) d) as [(m0, u0)|] eqn:W; [|discriminate E]. injection E as <- <-. destruct (S3 d m0 u0 W) as [(Ln & m' & u' & W' & Lm & Up)|(-> & X)]; [left|right; split; [reflexivity|exact X]].
  split; [exact Ln|]. rewrite W'. exists m', (u' && closed (h k')). split; [reflexivity|]. split; [exact Lm|]. intros Q. apply andb_true_iff in Q as (Q1 & Q2). destruct (Up Q1) as (-> & ->). rewrite (closed_on k k' L L' Q2). auto.
Qed.
Theorem e_laid : Laid_g (E_facts h M) M.
Proof. exact (table_laid_g _ _ M _ e_sound e_on (c_dec_ok K B h M)). Qed.
(** The facts differ in the flag alone. *)
Lemma old_same k f : old (E_facts h M) k f <-> old (C_facts K B h M) k f. Proof. reflexivity. Qed.
Lemma under_same k q : C_facts K B h M k (Under q) -> E_facts h M k (Under (Pend (pn_c q) (pn_no q) (pn_at q) (pn_len q) (pn_up q && closed (h k)))).
Proof. intros (L & W & R). split; [exact L|]. cbn [pn_c pn_no pn_at pn_len pn_up]. unfold way_e. rewrite W. split; [reflexivity|exact R]. Qed.
Lemma ask_same k c i a m b : Ask_ (C_facts K B h M) k c i a m b -> Ask_ (E_facts h M) k c i a m b.
Proof. intros [F|u U]; [apply K_all; exact F|]. eapply K_part. exact (under_same _ _ U). Qed.
Local Abbreviation asks_line := ((Front, ToServer) : line_t).
Local Abbreviation part := (c_part K h M).
Local Abbreviation shut := (c_shut K h).
Definition E_deeds (d : TRDesync.deed line_t) : Prop := Did_g (E_facts h M) part shut d /\ ~ Of_client d.
Definition E_took (l : line_t) (x : nat) (n : xid) : Prop := Took_g (E_facts h M) part l x n /\ l <> asks_line.
Definition E_unsent (l : line_t) (x : nat) : Prop := TRHistMade.Nowhere E_deeds l x /\ l <> asks_line.
Theorem exact_no_desync : ~ TRUnits.Desync_u E_deeds E_took E_unsent.
Proof.
  intros D. apply (no_desync_g (E_facts h M) M part shut e_laid).
  - intros k c i a z P. destruct (c_ask K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp h M A k c i a z P) as (m & b & s & X & Y). exists m, b, s. split; [exact (ask_same _ _ _ _ _ _ X)|exact Y].
  - exact (c_rsp K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp h M A).
  - exact (c_stop K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp h M A).
  - apply TRUnits.desync_u_is in D. apply TRUnits.desync_u_is. destruct D as [D|(l & x & n & (T & _) & (N & Nl))].
    + left. eapply TRDesync.desync_more; [|exact D]. intros d (X & _). exact X.
    + right. exists l, x, n. split; [exact T|]. intros a z e D. apply (N a z e). split; [exact D|exact Nl].
Qed.

(** ** One place *)
Theorem cut_once k k' p x p' x' : k <= M -> k' <= M -> h k = C_ch p x -> h k' = C_ch p' x' -> closed (h k) = true -> closed (h k') = true -> ch_out x' = ch_out x.
Proof.
  intros L L' E E' Q Q'. assert (S : forall i j p x p' x', i <= j -> j <= M -> h i = C_ch p x -> h j = C_ch p' x' -> closed (h i) = true -> ch_out x' = ch_out x).
  { intros i j p0 x0 p1 x1 Lij Lj Ei Ej R. rewrite Ei in R. destruct (ch_later K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp h M A i j p0 x0 Lij Lj Ei R) as (p2 & x2 & E2 & _ & O & _). congruence. }
  destruct (Nat.le_ge_cases k k') as [Le|Le]; [exact (S _ _ _ _ _ _ Le L' E E' Q)|symmetry; exact (S _ _ _ _ _ _ Le L E' E Q')].
Qed.
Theorem early_cuts k k' z z' : k <= k' -> k' <= M -> old (C_facts K B h M) k (FSent Back ToServer z) -> old (C_facts K B h M) k' (FSent Back ToServer z') -> length z <= length z'.
Proof.
  intros L L' (_ & Z) (_ & Z'). apply tsent in Z, Z'. subst z z'. exact (ow_z _ _ _ _ (e_on k k' L L') Back).
Qed.
End HIST.
End GEN.
