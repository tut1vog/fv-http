(** * IV-XII-A, IV945 (file DeltaTexts): the messages for nginx stay what
      they are

    At one state [HccXSafe] gives the whole messages of which nginx has a
    front part.  The last of them need not be written yet: its rest is the
    rest of the client's body.  Here is that these messages are the same at
    every later state, with more behind them:

    - [whole_form]: a message is a function of its start line and fields and
      of the body of the client's request it was made for;
    - [front_on]: a step leaves the start line and the fields of the
      messages alone;
    - [texts_on]: so along a run the list of the messages only grows.

    [wait_on]: a run of the programs in the domain of IV-X.  Nothing here is
    about HF-X.  No axiom. *)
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


Lemma nth_prefix {A : Type} (l1 : list A) : forall l2, (forall k x, nth_error l1 k = Some x -> nth_error l2 k = Some x) -> exists t, l2 = l1 ++ t.
Proof.
  induction l1 as [|x l1 IH]; intros l2 H; [eexists; reflexivity|]. destruct l2 as [|y l2]; [specialize (H 0 x eq_refl); discriminate H|]. pose proof (H 0 x eq_refl) as E. injection E as ->.
  destruct (IH l2 (fun k z => H (S k) z)) as (t & ->). exists t. reflexivity.
Qed.

Section STEP.
Variables (K : Type) (Sg : HapInc.istages K) (kf : K -> N) (cap : nat) (x : HapDemux.dst K).
Definition Alike (g g' : HapEmit.phi * htx) : Prop := fst g' = fst g /\ front_part (hx_blks (snd g')) = front_part (hx_blks (snd g)).
Lemma alike_refl g : Alike g g. Proof. split; reflexivity. Qed.
Theorem front_on s l n s' l' k g : nlog K Sg kf cap x s l n -> sstep K Sg kf cap s l s' l' -> nth_error (HB.b_log (p_back (p_of K s))) k = Some g ->
  exists g', nth_error (HB.b_log (p_back (p_of K s'))) k = Some g' /\ Alike g g'.
Proof.
  intros R S E. pose proof (owned _ _ _ _ _ _ _ _ R) as (P & _). destruct S; unfold p_of in *; cbn [s_f s_q q_p] in *; try (exists g; split; [exact E|apply alike_refl]).
  - destruct P as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14]. destruct (P7 a H6) as (_ & Na & _). destruct (P10 a H5) as (_ & At & _).
    assert (Na' : n_of n a = nreq K f) by lia. rewrite Na' in At. unfold now_up in At. rewrite <- P3 in At. destruct (last_split _ _ At) as (t0 & Et).
    cbn [with_heap p_back more_back HB.b_log]. set (lg := HB.b_log (p_back p)) in *. clearbody lg. destruct lg as [|(q, h0) l0 _] using rev_ind; [destruct k; discriminate E|].
    assert (Ll : length t0 = length l0) by (rewrite Et, !length_app in P3; cbn in P3; lia). rewrite last_put. destruct (nth_snoc _ _ _ _ E) as [E'|(-> & ->)]; [exists g; split; [exact (nth_old _ _ _ _ E')|apply alike_refl]|].
    exists (q, h'). split; [apply nth_new|]. destruct (P13 (length l0) (q, h0) ltac:(apply nth_new)) as (j0 & Ei & O). rewrite Et, <- Ll, nth_new in Ei. injection Ei as <-. pose proof (of_now_inv K f h0 O) as Q. cbn [snd] in Q. rewrite H1 in Q. injection Q as <-.
    destruct (HapFeed.body_step K Sg cap _ _ _ _ _ _ H0 H1 H2 H3 H4) as (pre & d & e & (Hd & _) & -> & ->). split; [reflexivity|]. cbn [snd]. rewrite !front_shape by exact Hd. reflexivity.
  - destruct (back_grows K _ _ _ H) as (l0 & ->). exists g. split; [exact (nth_old _ _ _ _ E)|apply alike_refl].
Qed.
End STEP.

Section GEN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.

(** ** One state *)
Section ONE.
Variables (qs : list request) (B : HapOct.octs) (s : sst K) (l : lst) (z v : bytes).
Hypotheses (Pq : Forall HapMany.Plain qs) (LB : length B <= cap) (R : slog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) s l).
Local Abbreviation f := (s_f K s).
Local Abbreviation w := (cur K f).
Local Abbreviation log := (HB.b_log (p_back (p_of K s))).
Hypotheses (Wr : had K B s ++ z = xs (map ser qs) ++ v) (Lq : nreq K f < length qs).
Hypotheses (Fl : FlagsSeen K qs s) (Live : HapDemux.d_stat K w = HapDemux.DGo \/ HapDemux.d_stat K w = HapDemux.DBlk).
Definition all_text (q : request) (g : HapEmit.phi * htx) : bytes := HC.text (fst g, shape (front_part (hx_blks (snd g))) (req_body q) true).
Theorem whole_form n k g : nlog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) s l n -> nth_error log k = Some g ->
  exists i q, nth_error (n_att n) k = Some i /\ nth_error qs i = Some q /\ whole_text (body_now K qs s) g = all_text q g.
Proof.
  intros Nl E. destruct (forwarded _ _ _ _ _ _ _ _ Nl) as (_ & _ & Fw). destruct (Fw k g E) as (i & Ei & Li & w0 & Ew & So). destruct (so_some K w0 _ So) as (lin & El & [(Sd & Hh & _)|(Sd & Dh)]).
  - assert (i = nreq K f) as -> by (destruct (Nat.lt_ge_cases i (nreq K f)) as [L|L]; [pose proof (kept_done K Kq C kf IO cap B s l R i w0 Ew L); congruence|rewrite seen_len in Li; lia]).
    destruct (nth_error qs (nreq K f)) as [q|] eqn:Eq; [|apply nth_error_None in Eq; lia]. exists (nreq K f), q. split; [exact Ei|]. split; [exact Eq|].
    unfold whole_text, all_text, body_now. rewrite Eq, Hh. reflexivity.
  - destruct (seen_held K Kok Kq C kf OK QOK IO HR cap Hcap qs B s l z v Pq LB R Wr Lq Fl Live i w0 Ew Sd) as (q & lin0 & Eq & H & Dt & _). exists i, q. split; [exact Ei|]. split; [exact Eq|].
    pose proof (d_shape _ _ Dh) as Hs. unfold whole_text, all_text. destruct g as (p, h). cbn [fst snd] in *. rewrite Hs. rewrite (front_shape _ _ _ (proj1 (front_headed _))). cbn [shape hx_eom rec_now hr_data]. rewrite Dt. reflexivity.
Qed.
End ONE.

(** ** A run *)
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Variables (qs : list request) (us : list bytes) (cx : HFTargetUri.inbound).
Local Abbreviation Q := (HapDemuxSem.quiet_stages K Kq C).
Local Abbreviation Run := (egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0).
Variable rp : RProfile.
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation TStep := (tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation Env2 := (Env2 K cap B qs us cx).
Local Abbreviation hs t := (h_s K (t_e K t)).
Local Abbreviation olog t := (hlog K (t_e K t)).
Definition otexts (t : two_st K) : list bytes := msgs K qs (gof K (t_e K t)).
Definition alog (t : two_st K) : list nat := n_att (t_n K t).

Lemma t_nlog t : TRun t -> nlog K Q kf cap (HapMany.begin K Q false B) (hs t) (h_l K (t_e K t)) (t_n K t).
Proof. intros R. exact (bs_num _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (beside _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R)). Qed.
Lemma t_run t : TRun t -> Run (t_e K t).
Proof. intros R. exact (bs_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (beside _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R)). Qed.
Lemma t_order t : TRun t -> slog K Q kf cap (HapMany.begin K Q false B) (hs t) (h_l K (t_e K t)).
Proof. intros R. destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (t_run t R)) as ([H1 _ _ _ _ _] & _). exact H1. Qed.
Lemma t_form t k g : TRun t -> Env2 t -> nth_error (olog t) k = Some g -> exists i q, nth_error (alog t) k = Some i /\ nth_error qs i = Some q /\ nth_error (otexts t) k = Some (all_text q g).
Proof.
  intros R E Eg. destruct (e2_env _ _ _ _ _ _ _ E) as [[S1 S2 S3 S4 S5 S6 S7 S8 S9] _].
  destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (t_run t R)) as ([H1 H2 H3 H4 H5 _] & _).
  assert (Wr : exists z, had K B (hs t) ++ z = xs (map ser qs) ++ xs us) by (destruct (starts_trans _ _ _ H3 S3) as (z & X); exists z; rewrite xs_app in X; symmetry; exact X). destruct Wr as (z & Wr).
  destruct (whole_form qs B _ _ z _ S1 S2 H1 Wr S4 S5 S6 (t_n K t) k g (t_nlog t R) Eg) as (i & q & Ei & Eq & Tx). exists i, q. split; [exact Ei|]. split; [exact Eq|]. unfold otexts, msgs. rewrite <- Tx. exact (map_nth_error _ _ _ Eg).
Qed.

Lemma alike_on t t' : TRun t -> TStep t t' -> (exists a, alog t' = alog t ++ a) /\ forall k g, nth_error (olog t) k = Some g -> exists g', nth_error (olog t') k = Some g' /\ Alike g g'.
Proof.
  intros R S. assert (Nl : forall (l : list nat), exists a, l = l ++ a) by (intros l; exists []; symmetry; apply app_nil_r).
  destruct S as [e e' n k S|e n k x S|e n k k' S]; [|split; [apply Nl|intros k0 g E; exists g; split; [exact E|apply alike_refl]]..].
  split; [unfold alog; cbn [t_n]; destruct (att_grows (nreq K (s_f K (h_s K e))) (p_of K (h_s K e)) (p_of K (h_s K e')) n) as (y & ->); eauto|].
  pose proof (t_nlog _ R) as Lg. cbn [t_e t_n] in Lg. intros k0 g E. unfold hlog in *. cbn [t_e] in *. destruct S; cbn [h_s h_l] in *; try (exists g; split; [exact E|apply alike_refl]).
  eapply front_on; eassumption.
Qed.
(** A run that stays in the domain. *)
Inductive wait_on (t : two_st K) : two_st K -> Prop :=
| W_here : wait_on t t
| W_step t1 t2 : wait_on t t1 -> TStep t1 t2 -> Env2 t2 -> wait_on t t2.
Lemma wait_run t t' : TRun t -> Env2 t -> wait_on t t' -> TRun t' /\ Env2 t'.
Proof. intros R E W. induction W as [|t1 t2 W (R1 & E1) S E2]; [auto|]. split; [exact (TRS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 S)|exact E2]. Qed.
Lemma wait_trans t t1 t2 : wait_on t t1 -> wait_on t1 t2 -> wait_on t t2.
Proof. intros W1 W2. induction W2 as [|t3 t4 _ IH S E]; [exact W1|exact (W_step _ _ _ IH S E)]. Qed.
Theorem texts_on t t' : TRun t -> Env2 t -> wait_on t t' -> (exists a, alog t' = alog t ++ a) /\ exists o, otexts t' = otexts t ++ o.
Proof.
  intros R E W. induction W as [|t1 t2 W ((a & Ea) & (o & Eo)) S E2]; [split; exists []; symmetry; apply app_nil_r|].
  destruct (wait_run _ _ R E W) as (R1 & E1). pose proof (TRS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 S) as R2. destruct (alike_on _ _ R1 S) as ((a' & Ea') & Al).
  split; [exists (a ++ a'); rewrite Ea', Ea, <- app_assoc; reflexivity|].
  assert (X : exists o', otexts t2 = otexts t1 ++ o'); [|destruct X as (o' & ->); exists (o ++ o'); rewrite Eo, <- app_assoc; reflexivity].
  apply nth_prefix. intros k x Ex. assert (Lk : k < length (olog t1)) by (rewrite <- (length_map (whole_text (body_now K qs (hs t1))) (olog t1)); exact (nth_lt _ _ _ Ex)). destruct (nth_some _ _ Lk) as (g & Eg).
  destruct (t_form t1 k g R1 E1 Eg) as (i & q & Ei & Eq & Tx). rewrite Tx in Ex. injection Ex as <-. destruct (Al k g Eg) as (g' & Eg' & A1 & A2). destruct (t_form t2 k g' R2 E2 Eg') as (i' & q' & Ei' & Eq' & Tx').
  rewrite Ea', (nth_old _ _ _ _ Ei) in Ei'. injection Ei' as <-. rewrite Eq in Eq'. injection Eq' as <-. rewrite Tx'. unfold all_text. rewrite A1, A2. reflexivity.
Qed.
End GEN.
