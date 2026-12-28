(** * IV921, IV925, IV927, IV929: the results of IV-X in one place

    Nothing new is modelled or judged here.  Each statement puts results of
    [HccTwoSafe] and [HccTwoWit] into the form in which they are to be cited:

    - [two_hop_final] (IV921, IV929): for every state of the joint run in the
      domain, the record [Judged]: views of both hops exist, and whatever
      views fit, there is no conflict on either hop nor between them, and the
      verdict is [TSafe] exactly at rest and else [TGap]; with HAProxy's
      records from the same run ([Recorded], which is [proxy_evidence]);
    - [chain_of_hops] (IV925): in the domain the chain is safe exactly when
      both hops are, since the run supplies the association between them;
    - [hops_not_chain] (IV925, IV927): for observations in general that does
      not hold.  Two observations with the same two hops and the same record
      of responses, both hops safe in each; one is [TSafe], one [TViol].
      The first is from a run; the second is not said to be from any.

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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
From IVLife Require Import HccXSafe HccConn HccTwoLook HapTaken HapReason HccClient HccTwoSeen HccTwoFirst HccTwoSafe.
From FvHttp Require Import Response XTwo.

From IVLife Require HccTwoWit.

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

(** What HAProxy's records of a state say ([HccTwoSafe.proxy_evidence]). *)
Record Recorded (t : two_st K) : Prop := mkRecorded {
  (* each message was made from one request of the client *)
  rc_one : forall kB, kB < length (hlog K (t_e K t)) -> exists kA, forall i, In (i, kB) (forwards (t_n K t)) <-> i = kA;
  rc_made : forall kA kB, In (kA, kB) (forwards (t_n K t)) -> Sent_for K qs t kB kA;
  rc_order : forall kA kA' kB kB', In (kA, kB) (forwards (t_n K t)) -> In (kA', kB') (forwards (t_n K t)) -> (kA < kA' <-> kB < kB');
  (* each response to the client was made from one of nginx, given for the message that was made from the same request *)
  rc_back : forall i s, In (i, s) (relays (l_W (h_l K (t_e K t)))) -> exists p x m k, i = (0, p) /\ s = Relayed (0, m) /\ nth_error (l_W (h_l K (t_e K t))) p = Some (x, Some m) /\
    In (ev_no x, k) (forwards (t_n K t)) /\ Forwarded K qs (gof K (t_e K t)) (t_n K t) (ev_no x) k /\ GeneratedFor K K0 qs (gof K (t_e K t)) m k /\ DeliveredFor K (gof K (t_e K t)) x m (ev_no x);
  (* and none is given twice *)
  rc_once : forall i i' s, In (i, s) (relays (l_W (h_l K (t_e K t)))) -> In (i', s) (relays (l_W (h_l K (t_e K t)))) -> i = i' }.
Local Abbreviation VW1 := (Views1 K cx qs us).
Local Abbreviation VW2 := (HccXSeen.Views K cx K0).
Local Abbreviation Ob := (seen_two K K0 qs us).
Record Judged (t : two_st K) : Prop := mkJudged {
  jg_views : exists v1 v2, VW1 t v1 /\ VW2 (t_e K t) v2;
  jg_well : forall v1 v2, VW1 t v1 -> VW2 (t_e K t) v2 -> TWF J (Ob t v1 v2) /\ ~ TConflict J (Ob t v1 v2);
  jg_viol : forall v1 v2, VW1 t v1 -> VW2 (t_e K t) v2 -> ~ TViol J (Ob t v1 v2);
  jg_safe : forall v1 v2, VW1 t v1 -> VW2 (t_e K t) v2 -> (TSafe J (Ob t v1 v2) <-> Settled2 K qs us t);
  jg_gap : forall v1 v2, VW1 t v1 -> VW2 (t_e K t) v2 -> (TGap J (Ob t v1 v2) <-> ~ Settled2 K qs us t) }.
Theorem two_hop_final t : TRun t -> Env2 t -> Judged t /\ Recorded t.
Proof.
  intros Rn En. split.
  - split.
    + eapply two_views; eassumption.
    + intros v1 v2 V1 V2. eapply two_quiet; eassumption.
    + intros v1 v2 V1 V2. eapply two_never_viol; eassumption.
    + intros v1 v2 V1 V2. eapply two_safe_iff; eassumption.
    + intros v1 v2 V1 V2. assert (S : TSafe J (Ob t v1 v2) <-> Settled2 K qs us t) by (eapply two_safe_iff; eassumption). split.
      * intros (A & Q & N) St. apply N. exact (proj2 (proj2 (proj2 S St))).
      * intros N. assert (H : (Settled2 K qs us t -> TSafe J (Ob t v1 v2)) /\ (~ Settled2 K qs us t -> TGap J (Ob t v1 v2))) by (eapply two_hop_verdicts; eassumption). exact (proj2 H N).
  - destruct (proxy_evidence K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs us cx rp t Rn En) as (A1 & A2 & A3 & A4 & A5). split; assumption.
Qed.
(** Both hops at rest, each for itself, is the chain at rest. *)
Theorem hops_settled t v1 v2 : TRun t -> Env2 t -> VW1 t v1 -> VW2 (t_e K t) v2 -> HSafe (seen_front K qs us t v1) -> HSafe (HccXSeen.seen K K0 true true (t_e K t) v2) -> Settled2 K qs us t.
Proof.
  intros Rn En V1 V2 S1 S2.
  assert (Ft : Front (c_places K qs us t) (fun k => snd (place (map ser qs ++ us) k) <=? length (h_c K (t_e K t))) (taken K (s_f K (h_s K (t_e K t)))) (taking K (s_f K (h_s K (t_e K t)))) (evs (l_W (h_l K (t_e K t)))) (c_evs (t_k K t)) v1) by (eapply o1_fits; eassumption).
  destruct (front_only _ _ _ _ _ _ _ (ft_len _ _ _ _ _ _ _ Ft) S1) as (Np & Ln & An).
  assert (Lt : length (taken K (s_f K (h_s K (t_e K t)))) = done_count K (s_f K (h_s K (t_e K t)))) by (eapply tk_len; eassumption). rewrite Lt, (ws_len K cap) in Ln. rewrite (ws_len K cap) in An.
  assert (Rs : Run (t_e K t)) by (eapply s_run; eassumption). assert (Ee : Env K cap B qs us cx (t_e K t)) by exact (e2_env _ _ _ _ _ _ _ En).
  assert (St : Settled K (t_e K t)) by (eapply (proj1 (safe_iff K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs us cx (t_e K t) v2 Rs Ee V2)); exact S2).
  assert (Nl : nlog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) (h_s K (t_e K t)) (h_l K (t_e K t)) (t_n K t)) by (eapply s_num; eassumption).
  assert (La : length (n_att (t_n K t)) = length (hlog K (t_e K t))) by (eapply att_len; eassumption).
  assert (E1 : forall i, In i (seq 0 (done_count K (s_f K (h_s K (t_e K t))))) <-> In i (n_att (t_n K t))).
  { intros i. rewrite in_seq. split.
    - intros L. pose proof (proj1 (fin_is _ _) (An i ltac:(lia))) as (x & I & _ & <-). apply (HccTwoLook.in_read _ _ _ _ _ _ _ Ft) in I. apply In_nth_error in I as (k & I). apply evs_nth in I as ([m|] & Ep); [|destruct (e2_src _ _ _ _ _ _ _ En x (nth_error_In _ _ Ep))].
      assert (Dl : Delivered K qs t x m) by (eapply s_from; eassumption). destruct Dl as [(r1 & g & q & w0 & lin & _ & _ & Ei & _) _]. exact (nth_error_In _ _ Ei).
    - intros I. apply In_nth_error in I as (k & I). assert (Sf : Sent_for K qs t k i) by (eapply sent_for; eassumption). destruct (sf_read _ _ _ _ _ Sf) as [L|(_ & Q)]; [lia|destruct (Q Np)]. }
  assert (Nd : NoDup (n_att (t_n K t))) by (apply sorted_nodup; exact (proj1 (proj2 (forwarded _ _ _ _ _ _ _ _ Nl)))).
  assert (Dq : done_count K (s_f K (h_s K (t_e K t))) = length (hlog K (t_e K t))).
  { rewrite <- La. rewrite <- (length_seq (done_count K (s_f K (h_s K (t_e K t)))) 0) at 1. apply Nat.le_antisymm; apply NoDup_incl_length; try exact Nd; try apply seq_NoDup; intros i I; apply E1; exact I. }
  split; [exact St|]. split; [congruence|]. intros k L. apply fin_is. apply An. congruence.
Qed.
Theorem chain_of_hops t v1 v2 : TRun t -> Env2 t -> VW1 t v1 -> VW2 (t_e K t) v2 ->
  (TSafe J (Ob t v1 v2) <-> HSafe (seen_front K qs us t v1) /\ HSafe (HccXSeen.seen K K0 true true (t_e K t) v2)).
Proof.
  intros Rn En V1 V2. split; [exact (tsafe_hops J (Ob t v1 v2))|]. intros (S1 & S2). eapply two_safe; try eassumption. eapply hops_settled; eassumption.
Qed.
End GEN.

(** ** Safe hops do not make a safe chain *)
Theorem hops_not_chain : exists o o' : two hobs hobs,
  ta o' = ta o /\ tb o' = tb o /\ fr o' = fr o /\ fqc o' = fqc o /\ fo o' = fo o /\ frc o' = frc o /\ fx o' = fx o /\ fd o' = fd o /\
  JSafe h1p (ta o) /\ JSafe h1p (tb o) /\ TSafe J o /\ TViol J o' /\ Assoc J o' /\ fq o = [(0, 0); (1, 1)] /\ fq o' = [(1, 0); (0, 1)].
Proof.
  destruct HccTwoWit.reuse_two as (t & _ & _ & _ & _ & _ & _ & Fw & _ & ((v1 & v2 & X1 & X2) & Sf) & (_ & Sw)). specialize (Sf v1 v2 X1 X2). destruct (Sw v1 v2 X1 X2) as (Vi & S1 & S2 & As).
  exists (HccTwoWit.Ex2 t v1 v2), (HccTwoWit.swapped (HccTwoWit.Ex2 t v1 v2)). do 8 (split; [reflexivity|]). split; [exact S1|]. split; [exact S2|]. split; [exact Sf|]. split; [exact Vi|]. split; [exact As|]. split; [exact Fw|reflexivity].
Qed.
