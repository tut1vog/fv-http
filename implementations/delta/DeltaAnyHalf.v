(** * IV1035 (file DeltaAnyHalf): a message of which its reader has a part,
      whatever octets the client wrote

    [Halfway_a]: the current request of which nginx has read some octets, and
    the response that HAProxy is reading.  [half_ask], [half_rsp]: the sender
    has a message there, for the same exchange, that goes at least so far and
    was sent so far.  Both are about one state and its table.

    A request that HAProxy has read in part is not here: what the client
    meant by its octets is not known.  No axiom. *)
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
From IVDelta Require Import DeltaJoint DeltaFlowJoint DeltaFact DeltaTable DeltaAnyRead DeltaAnyText DeltaAnyLog DeltaAnySpans DeltaAnyState DeltaAnyTab DeltaAnyOn.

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

(** ** A message of which its reader has a part *)
Inductive Halfway_a (s : str) : conn -> dir -> nat -> nat -> nat -> Prop :=
| HA_ngx_ask sp : NgxPartial.ngx_ip (x_j (nx (at_t s))) = Some sp -> Halfway_a s Back ToServer (length (j_lives (x_j (nx (at_t s))))) (fst sp) (snd sp)
| HA_hap_rsp m : reading (hp (at_t s)) = Some m -> 0 < pl_up K (st_p K s) ->
    Halfway_a s Back ToClient (now_up (hp (at_t s))) (p_pos (hp (at_t s))) (p_pos (hp (at_t s)) + pl_up K (st_p K s)).
Section ONE.
Variable t : two_st K.
Hypotheses (Rn : TRun t) (He : Here t).
Lemma next_any m : reading (hp t) = Some m -> waits (hp t) <> [] -> exists te, nth_error (E t) (nR t) = Some te /\ t_no te = now_up (hp t) /\ forall rest, done m (t_txt te ++ rest) = Some (length (t_txt te)).
Proof.
  intros Rd Nw. destruct (wire_all K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 BRm BRi CRm Xf rp t Rn) as (zw & z3 & W6 & W3). destruct (read_in K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp t Rn He) as (_ & Ps & Lp). destruct (same_ev K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp t Rn He) as (Mt & _).
  pose proof (any_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp t Rn) as Nl. pose proof (any_elog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp t Rn) as El. destruct (owned _ _ _ _ _ _ _ _ Nl) as (Pp & _).
  assert (Lr : nR t < length (E t)).
  { destruct (Nat.lt_ge_cases (nR t) (length (E t))) as [Q|Q]; [exact Q|exfalso]. rewrite firstn_all2 in Ps by exact Q. rewrite W3, W6, !length_app in Ps. apply Nw. unfold waits. apply skipn_all2. lia. }
  destruct (nth_some _ _ Lr) as (te & Ek). exists te. split; [exact Ek|]. unfold reading in Rd. destruct (p_bcur (hp t)) as [a|] eqn:Eb; [|discriminate Rd]. destruct (HapBack.b_cur (p_back (hp t))) as [st|] eqn:Es; [|discriminate Rd]. destruct (p_res (hp t)) eqn:Rs; [discriminate Rd|]. injection Rd as <-.
  destruct (pt_back _ _ _ _ _ _ Pp a Eb) as (_ & _ & Nr). rewrite Rs in Nr. pose proof (pt_st _ _ _ _ _ _ Pp st Es) as Lg.
  assert (Tn : t_no te = now_up (hp t)).
  { set (k := nR t) in *. rewrite (early_counted _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ El k te Ek), <- Nr. unfold finals. rewrite Mt, NgxInterim.put_firstn. generalize (firstn k (E t)) 0. induction l as [|x l IH]; intros b; [reflexivity|]. unfold NgxInterim.tfin in *. cbn [NgxInterim.put filter ev_fin]. destruct (t_fin x); cbn [length]; rewrite <- (IH (b + length (t_txt x))); reflexivity. }
  split; [exact Tn|]. rewrite <- Tn in Lg. pose proof (answers K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp t Rn He _ te _ Ek Lg) as Tx. cbn [snd] in Tx. intros rest. destruct (t_fin te).
  - destruct Tx as (r & Ok & -> & Nc). destruct (done_reads1 _ _ _ _ _ (ngx_reads true _ r [] Ok Nc)) as (D & _). exact (proj1 (done_more _ _ _ rest D)).
  - rewrite Tx. destruct (done_reads100 (meth_of (HapBack.s_h st)) _ _ _ (reads_s100 [])) as (D & _). exact (proj1 (done_more _ _ _ rest D)).
Qed.
End ONE.

Theorem half_ask s c i a z : FRun s -> Here (at_t s) -> Halfway_a s c ToServer i a z ->
  c = Back /\ exists u, nth_error (a_us (tab_of s) Back) i = Some u /\ a = at_us (a_us (tab_of s) Back) i /\ a < z <= a + length u /\ z <= length (a_z (tab_of s) Back).
Proof.
  intros R Hk H. inversion H as [sp Ip|]; subst. pose proof (f_trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R) as Rt. set (t := at_t s) in *.
  destruct (asks_are K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp t Rt Hk) as (aa & zg & Fa & Eg & _). pose proof (any_elog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp t Rt) as El.
  assert (X : let n := length (j_lives (x_j (nx t))) in n < length (asks_t t) /\ fst sp = fst (HapFwdObs.place (asks_t t) n) /\ fst sp < snd sp /\ snd sp <= snd (HapFwdObs.place (asks_t t) n) /\ snd sp <= length (j_got (x_j (nx t)))) by (eapply ip_place; [..|exact Fa|exact (he_short _ _ _ _ Hk)|exact El|exact Eg|exact (he_going _ _ _ _ Hk)|exact Ip]; eassumption).
  cbv zeta in X. destruct X as (Lq & F & L1 & L2 & L3). destruct (nth_some _ _ Lq) as (u & Eu). unfold HapFwdObs.place in F, L2. cbn [fst snd] in F, L2. rewrite !DeltaPartial.xlen_us in *. rewrite (at_us_S _ _ _ Eu) in L2.
  destruct (came_len K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp t Rt) as (C1 & C2). split; [reflexivity|]. exists u. cbn [DeltaAnyTab.tab_of a_us a_z]. fold t. split; [exact Eu|]. split; [exact F|]. split; lia.
Qed.
Theorem half_rsp s c i a z : FRun s -> Here (at_t s) -> Halfway_a s c ToClient i a z ->
  c = Back /\ exists p t fin, nth_error (r_l (tab_of s) Back) p = Some (i, fin, t) /\ a = at_us (txs (r_l (tab_of s) Back)) p /\ a < z <= a + length t /\ z <= length (r_z (tab_of s) Back).
Proof.
  intros R Hk H. inversion H as [|m Rd Lu0]; subst. pose proof (f_trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R) as Rt. set (p := st_p K s) in *. set (t := pl_t K p) in *.
  assert (Ap : Ahead K rp [] p) by (eapply ahead; eapply RplyStream.under; exact R). pose proof (ah_up _ _ _ _ Ap) as Lu. pose proof (ah_first _ _ _ _ Ap m Rd) as Lf. fold t in Lu, Lf.
  assert (Nw : waits (hp t) <> []) by (intros Q; rewrite Q in Lu; cbn in Lu; lia). destruct (next_any t Rt Hk m Rd Nw) as (te & Ek & No & Dn).
  destruct (wire_all K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 BRm BRi CRm Xf rp t Rt) as (zw & z3 & W6 & W3). destruct (read_in K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp t Rt Hk) as (_ & Ps & Lp).
  assert (Wx : exists y, waits (hp t) ++ zw ++ z3 = t_txt te ++ y).
  { exists (NgxInterim.texts (skipn (S (nR t)) (E t))). assert (X : skipn (p_pos (hp t)) (NgxInterim.texts (E t)) = waits (hp t) ++ zw ++ z3) by (rewrite W3, W6, <- app_assoc; unfold waits; apply skipn_less; exact Lp). rewrite <- X, Ps.
    rewrite <- (firstn_skipn (nR t) (E t)) at 2. rewrite NgxInterim.texts_app, skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. rewrite (skipn_nth _ _ _ Ek). reflexivity. }
  destruct Wx as (y & Wx). assert (Le : pl_up K p <= length (t_txt te)).
  { destruct (Nat.le_gt_cases (pl_up K p) (length (t_txt te))) as [Q|Q]; [exact Q|exfalso]. destruct (DeltaReply.front_of cap _ _ _ _ (pred (pl_up K p)) Wx ltac:(lia)) as (r & Fr). rewrite Fr, Dn in Lf. discriminate Lf. }
  assert (Lw : length (p_in (hp t)) <= length (wire t)) by (rewrite W6, length_app; lia). assert (Lz : p_pos (hp t) + pl_up K p <= length (p_in (hp t))) by (unfold waits in Lu; rewrite length_skipn in Lu; lia).
  split; [reflexivity|]. exists (nR t), (t_txt te), (t_fin te). cbn [DeltaAnyTab.tab_of r_l r_z]. fold p t. split; [rewrite <- No; exact (up_nth K s _ _ Ek)|]. split; [|split; [lia|lia]].
  assert (Tx : txs (up_items t) = map t_txt (E t)) by exact (up_texts K s). rewrite Tx, Ps. unfold at_us, NgxInterim.texts. rewrite firstn_map. reflexivity.
Qed.

End GEN.
