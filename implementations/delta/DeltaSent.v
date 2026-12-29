(** * IV964 and IV966 (file DeltaSent): what HAProxy generated is not yet
      what it sent; and the executions of the two connections go on after a
      close

    In [DeltaDown.DRel] the octets that HAProxy generated count as written at
    once.  Here is the state of [RplyPlus.plus], where the kernel took
    [pl_out] octets and the rest waits.  HF-X has an event for generating a
    response and one for writing its octets, but its server generates only
    when all that it generated before is written.  So:

    - [started l out]: of the responses that HAProxy generated, those that
      begin at or before the octet [out]: all but the ones behind a response
      that is not sent whole.  [sent_count] is the count of the connection to
      the client with these, and with the octets that were really sent;
    - [DSide p l], [USide p l]: the execution [l] of HF-X is one of the state
      [p] on the connection to the client ([d]) and on that to nginx ([u]);
      each knows whether its server closed and whether its reader saw it;
    - [d_starts], [u_starts], [d_step], [u_step]: there is one at the start,
      and with each step of the run it goes on by events behind those that
      are there.  What this asks of the step is [DFol] and [UFol];
    - [closed_still]: nginx takes, generates and writes nothing after it has
      closed; so [UFol] does not have to ask for it.

    A response that HAProxy generated while an earlier one is not sent whole
    is generated in the execution of HF-X at the step that sends the end of
    the earlier one: later than in the program, never sooner.  No verdict
    of IV-X or of SD is used.  No axiom. *)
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


From IVDelta Require Import DeltaShut DeltaSide.

(** ** Which responses were begun *)
Definition started (l : list RespEvents.ev) (out : nat) : nat := length (filter (fun x => fst (ev_at x) <=? out) l).
Lemma run_from l : forall a z, HapRelay.Run a (map ev_at l) z -> forall x, In x l -> a <= fst (ev_at x) < snd (ev_at x).
Proof.
  induction l as [|y l IH]; intros a z R x I; [destruct I|]. cbn [map HapRelay.Run] in R. destruct (ev_at y) as [a1 b1] eqn:Ey. destruct R as (-> & L & R). destruct I as [<-|I]; [rewrite Ey; cbn; lia|]. pose proof (IH _ _ R x I). lia.
Qed.
Lemma started_none l out : (forall x, In x l -> out < fst (ev_at x)) -> started l out = 0.
Proof. intros H. unfold started. induction l as [|x l IH]; [reflexivity|]. cbn [filter]. rewrite (proj2 (Nat.leb_gt _ _) (H x (or_introl eq_refl))). apply IH. intros y I. apply H. now right. Qed.
Lemma started_is l out : forall a z, HapRelay.Run a (map ev_at l) z -> forall j x, nth_error l j = Some x -> (j < started l out <-> fst (ev_at x) <= out).
Proof.
  induction l as [|y l IH]; intros a z R j x E; [destruct j; discriminate E|]. pose proof R as R0. cbn [map HapRelay.Run] in R. destruct (ev_at y) as [a1 b1] eqn:Ey. destruct R as (-> & L & R). unfold started. cbn [filter]. rewrite Ey. cbn [fst]. destruct (Nat.leb_spec a out) as [Q|Q].
  - cbn [length]. fold (started l out). destruct j as [|j]; [injection E as <-; rewrite Ey; cbn; lia|]. cbn [nth_error] in E. rewrite <- (IH _ _ R j x E). lia.
  - fold (started l out). rewrite started_none; [|intros w I; pose proof (run_from _ _ _ R w I); lia]. pose proof (run_from _ _ _ R0 x (nth_error_In _ _ E)). lia.
Qed.
Lemma started_le l out : started l out <= length l. Proof. unfold started. induction l as [|x l IH]; cbn; [lia|]. destruct (_ <=? _); cbn; lia. Qed.
Lemma started_more l y out out' : out <= out' -> started l out <= started (l ++ y) out'.
Proof.
  intros L. unfold started. rewrite filter_app, length_app. enough (length (filter (fun x => fst (ev_at x) <=? out) l) <= length (filter (fun x => fst (ev_at x) <=? out') l)) by lia. induction l as [|x l IH]; cbn; [lia|].
  destruct (Nat.leb_spec (fst (ev_at x)) out), (Nat.leb_spec (fst (ev_at x)) out'); cbn; lia.
Qed.
Lemma grew_by {A : Type} (l l' : list A) : grew l l' -> length l <= length l'. Proof. intros (a & ->). rewrite length_app. apply Nat.le_add_r. Qed.
Lemma run_same l y : forall a z, HapRelay.Run a (map ev_at l) z -> HapRelay.Run a (map ev_at (l ++ y)) z -> y = [].
Proof.
  induction l as [|x l IH]; intros a z R R'; cbn [app map HapRelay.Run] in *.
  - subst z. destruct y as [|w y]; [reflexivity|exfalso]. pose proof (run_from _ _ _ R' w (or_introl eq_refl)). pose proof (run_le _ _ _ R' (ev_at w) (or_introl eq_refl)). lia.
  - destruct (ev_at x) as [a1 b1]. destruct R as (_ & _ & R), R' as (_ & _ & R'). exact (IH _ _ R R').
Qed.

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
Local Abbreviation Run := (egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0).
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation TStep := (tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation Env2 := (Env2 K cap B qs [] cx).
Local Abbreviation wait_on := (wait_on K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs [] cx rp).
Variables (ck cd : ccfg) (sd su : scfg).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist su = true) (Lv : k_lv su = Must).
Hypotheses (Q1 : c_persist ck = true) (Q2 : k_persist sd = true) (Lw : k_lv sd = Must).
Local Abbreviation Up t := (Rel K qs cd su t).
Local Abbreviation Dn t := (DRel K B qs ck sd t).
Local Abbreviation hp t := (p_of K (h_s K (t_e K t))).
Local Abbreviation wrote t := (evs (l_W (h_l K (t_e K t)))).
Local Abbreviation plus := (plus K).
Local Abbreviation PRun := (plrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation asks t := (asks K qs t).
Local Abbreviation cwaits t := (cwaits K t).


Local Abbreviation nx t := (h_n K (t_e K t)).
Local Abbreviation lr t := (l_R (h_l K (t_e K t))).
Local Abbreviation rqs := (asks_of qs).
Local Abbreviation PStp := (pstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).

(** ** The connection to the client *)
Definition gen_out (p : plus) : nat := started (wrote (pl_t K p)) (pl_out K p).
Definition sent_count (p : plus) : duo := let n := down_count K B (pl_t K p) in
  Duo (u_sent n) (u_in n) (u_done n) (u_body n) (u_at n) (gen_out p) (pl_out K p) (u_ar n) (u_rd n).
Definition DSd (sh ce : bool) (p : plus) (l : list xev) : Prop := exists es, Wrote_as K qs (pl_t K p) es /\ Side ck sd rqs head_size es sh ce l (sent_count p).
Definition DSide (p : plus) (l : list xev) : Prop := DSd (pl_shut K p) (pl_ceof K p) p l.
(** What the step may not do on this connection: HF-X has no event for it.
    HAProxy takes no request after it closed or began to send the response
    that ends the connection; a client that read that response sends no more;
    no 1xx is first sent when its request is complete ([DeltaMute], IV-O426);
    a client that has seen the end only goes on with the request it is in. *)
Record DFol (p p' : plus) : Prop := mkDFol {
  dl_shut : pl_shut K p = true \/ DEnded K qs (pl_t K p) (gen_out p) -> u_done (sent_count p') = u_done (sent_count p) /\ u_body (sent_count p') = u_body (sent_count p);
  dl_quit : DEnded K qs (pl_t K p) (length (c_log (t_k K (pl_t K p)))) -> length (h_c K (t_e K (pl_t K p'))) = length (h_c K (t_e K (pl_t K p)));
  dl_mid : forall x, gen_out p < gen_out p' -> nth_error (wrote (pl_t K p')) (pred (gen_out p')) = Some x -> ev_fin x = false -> ev_no x < u_done (sent_count p') -> u_done (sent_count p) <= ev_no x;
  dl_end : pl_ceof K p = true -> length (h_c K (t_e K (pl_t K p'))) = length (h_c K (t_e K (pl_t K p))) \/
    exists j, U rqs j < length (h_c K (t_e K (pl_t K p))) /\ length (h_c K (t_e K (pl_t K p'))) <= U rqs (S j) }.

Lemma ahead_p p : PRun p -> Ahead K rp qs p. Proof. intros R. eapply ahead; eassumption. Qed.
Lemma trun_p p : PRun p -> TRun (pl_t K p). Proof. intros R. exact (forgets_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R). Qed.
Lemma places_p p : PRun p -> HapRelay.Run 0 (map ev_at (wrote (pl_t K p))) (length (p_out (hp (pl_t K p)))).
Proof. intros R. eapply places_t; exact (trun_p p R). Qed.
Lemma starts_at p es : PRun p -> Wrote_as K qs (pl_t K p) es -> (forall j x, nth_error (wrote (pl_t K p)) j = Some x -> (j < gen_out p <-> DeltaDuo.W es j <= pl_out K p)) /\ DeltaDuo.W es (length es) = length (p_out (hp (pl_t K p))).
Proof.
  intros R Wa. pose proof (places_p p R) as Pl. split; [|eapply dw_all; [exact (trun_p p R)|exact Wa]]. intros j x Ex.
  assert (Wi : DeltaDuo.W es j = stop 0 (firstn j (wrote (pl_t K p)))) by (eapply dw_is; [exact (trun_p p R)|exact Wa]).
  rewrite Wi, <- (run_start _ _ _ _ _ Pl Ex). exact (started_is _ _ _ _ Pl j x Ex).
Qed.
Theorem fits_s p es : PRun p -> Env2 (pl_t K p) -> Wrote_as K qs (pl_t K p) es -> Fits rqs head_size es (sent_count p).
Proof.
  intros R E Wa. assert (F : Fits rqs head_size es (down_count K B (pl_t K p))) by (eapply fits_d; [..|exact (trun_p p R)|exact E|exact Wa]; eassumption). destruct F as [F1 F2 F3 F4 [F5 F5'] _ [F7 F7']].
  pose proof (ah_out _ _ _ _ (ahead_p p R)) as Lo. assert (Le : length es = length (wrote (pl_t K p))) by (eapply des_len; eassumption). destruct (starts_at p es R Wa) as (Sp & Wl).
  pose proof (started_le (wrote (pl_t K p)) (pl_out K p)) as Lg. fold (gen_out p) in Lg.
  split; cbn [sent_count down_count u_sent u_in u_done u_body u_at u_gen u_wr u_ar u_rd] in *; try assumption.
  - split; [lia|]. intros j it Lj Ej. apply (F5' j it); [lia|exact Ej].
  - split.
    + destruct (Nat.eq_dec (gen_out p) (length es)) as [->|N]; [rewrite Wl; lia|]. destruct (nth_some (wrote (pl_t K p)) (gen_out p) ltac:(lia)) as (x & Ex). pose proof (Sp _ _ Ex). lia.
    + intros j Lj. destruct (nth_some (wrote (pl_t K p)) j ltac:(lia)) as (x & Ex). apply (Sp _ _ Ex). exact Lj.
  - split; [lia|]. destruct (Nat.le_gt_cases (length (c_log (t_k K (pl_t K p)))) (gen_out p)) as [Q|Q]; [exact Q|exfalso]. destruct (nth_some (wrote (pl_t K p)) (gen_out p) ltac:(lia)) as (x & Ex). pose proof (proj2 (Sp _ _ Ex)) as X.
    pose proof (at_mono (map i_txt es) (gen_out p) _ (Nat.lt_le_incl _ _ Q)). unfold DeltaDuo.W in *. lia.
Qed.
Lemma d_grow p p' l : PRun p -> PRun p' -> Env2 (pl_t K p) -> wait_on (pl_t K p) (pl_t K p') -> DSd (pl_shut K p) (pl_ceof K p) p l -> DFol p p' -> pl_out K p <= pl_out K p' ->
  (pl_shut K p = true -> p_out (hp (pl_t K p')) = p_out (hp (pl_t K p)) /\ pl_out K p' = pl_out K p) -> (pl_ceof K p = true -> length (c_got (t_k K (pl_t K p'))) = length (c_got (t_k K (pl_t K p)))) -> exists l', DSd (pl_shut K p) (pl_ceof K p) p' (l ++ l').
Proof.
  intros R R' E W (es & Wa & A) [F1 F2 F3 F4] Lo Cs Ce. pose proof (trun_p p R) as Rt. pose proof (trun_p p' R') as Rt'.
  destruct (wait_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs [] cx rp _ _ Rt E W) as (_ & E').
  assert (X : exists e2, Wrote_as K qs (pl_t K p') (es ++ e2)) by (eapply wrote_on; [..|exact Rt|exact E|exact W|exact Wa]; eassumption). destruct X as (e2 & Wa').
  pose proof (fits_s p es R E Wa) as F. pose proof (fits_s p' _ R' E' Wa') as F'.
  pose proof (side_more ck sd rqs head_size es [] e2 _ _ l _ A) as A'. pose proof (fits_more head_size rqs [] es e2 _ F) as Fm. rewrite app_nil_r in A', Fm.
  assert (G : grew (p_out (hp (pl_t K p))) (p_out (hp (pl_t K p'))) /\ grew (wrote (pl_t K p)) (wrote (pl_t K p')) /\ grew (c_got (t_k K (pl_t K p))) (c_got (t_k K (pl_t K p'))) /\ grew (c_log (t_k K (pl_t K p))) (c_log (t_k K (pl_t K p')))) by (eapply grows_d; eassumption).
  destruct G as (G1 & (a & Ea) & G3 & G4). apply grew_by in G1, G3, G4. assert (Le : length es = length (wrote (pl_t K p))) by (eapply des_len; eassumption).
  assert (Lt : later K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp (pl_t K p) (pl_t K p')) by (eapply wait_later; eassumption).
  assert (Cb : DeltaLead.Before (count_of K B (pl_t K p)) (count_of K B (pl_t K p'))) by (eapply count_before; eassumption). destruct Cb as (I1 & I2 & I3).
  assert (Gm : gen_out p <= gen_out p') by (unfold gen_out; rewrite Ea; apply started_more; exact Lo).
  pose proof (started_le (wrote (pl_t K p)) (pl_out K p)) as Lg. fold (gen_out p) in Lg.
  assert (S1 : DeltaDuo.Says rqs (es ++ e2)) by (eapply says_d; [..|exact Rt'|exact E'|exact Wa']; eassumption). assert (S0 : Asks sd rqs head_size) by (eapply asks_d; eassumption).
  destruct (side_on ck sd rqs head_size (es ++ e2) Q1 Q2 Lw S0 S1 _ _ l _ (sent_count p') A' Fm F') as (l' & X); [|exists l', (es ++ e2); split; [exact Wa'|exact X]].
  pose proof (proj2 (ft_rd _ _ _ _ F)) as Lr. cbn [sent_count down_count u_rd u_gen] in Lr.
  destruct (pl_shut K p) eqn:Sh; cbn [Next].
  - destruct (Cs eq_refl) as (C1 & C2).
    assert (Eg : gen_out p' = gen_out p).
    { pose proof (places_p p' R') as Pl'. rewrite C1, Ea in Pl'. pose proof (run_same _ _ _ _ (places_p p R) Pl') as ->. unfold gen_out. rewrite Ea, app_nil_r, C2. reflexivity. }
    destruct (F1 (or_introl eq_refl)) as (D1 & D2). split; cbn [sent_count down_count count_of u_gen u_rd u_done u_body u_sent u_in u_wr u_ar DeltaLead.n_sent DeltaLead.n_in] in *; auto.
    intros H. rewrite shut_app in H by lia. apply F2. eapply shut_dended; eassumption.
  - split; cbn [sent_count down_count count_of u_gen u_rd u_done u_body u_sent u_in u_wr u_ar u_at DeltaLead.n_sent DeltaLead.n_in DeltaLead.n_done DeltaLead.n_body DeltaLead.n_at] in *; [auto|auto|auto|exact I3|..].
    + intros H. rewrite shut_app in H by lia. apply F1. right. eapply shut_dended; eassumption.
    + intros H. rewrite shut_app in H by lia. apply F2. eapply shut_dended; eassumption.
    + intros it L Ek Fi Ln. destruct (forall2_at _ _ _ Wa' _ _ Ek) as (x0 & Ex & (N & Ft & _)). rewrite N in *. apply (F3 x0 L Ex); congruence || lia.
Qed.
Lemma step_waits p p' : PStp p p' -> Env2 (pl_t K p') -> wait_on (pl_t K p) (pl_t K p').
Proof. intros S E. destruct (forgets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S) as [X| ->]; [|apply W_here]. eapply W_step; [apply W_here|exact X|exact E]. Qed.
Theorem d_step p p' l : PRun p -> PStp p p' -> Env2 (pl_t K p) -> Env2 (pl_t K p') -> DSide p l -> DFol p p' -> exists l', DSide p' (l ++ l').
Proof.
  intros R S E E' A F. assert (R' : PRun p') by (eapply PLS; eassumption). pose proof (step_waits _ _ S E') as W.
  assert (St : pl_shut K p = true -> pl_shut K p' = true /\ p_out (hp (pl_t K p')) = p_out (hp (pl_t K p)) /\ pl_out K p' = pl_out K p) by (intros Q; eapply shut_stays; eassumption).
  assert (Lo : pl_out K p <= pl_out K p') by (destruct S; cbn [pl_out]; lia).
  assert (Ce : pl_ceof K p = true -> length (c_got (t_k K (pl_t K p'))) = length (c_got (t_k K (pl_t K p)))).
  { intros Q. pose proof (ah_ceof _ _ _ _ (ahead_p p R) Q) as (Q1' & Q3). destruct (St Q1') as (Q4 & Q5 & Q6). assert (Q7 : pl_ceof K p' = true) by (destruct S; cbn [pl_ceof] in *; congruence). pose proof (ah_ceof _ _ _ _ (ahead_p p' R') Q7) as (_ & Q8). congruence. }
  destruct (d_grow p p' l R R' E W A F Lo ltac:(tauto) Ce) as (l1 & X). unfold DSide.
  destruct S; cbn [pl_shut pl_ceof] in *; try (exists l1; exact X).
  - destruct X as (es & Wa & X). exists (l1 ++ [XsShut]), es. split; [exact Wa|]. rewrite app_assoc. pose proof (side_shuts _ _ _ _ _ _ _ _ X) as Y. destruct ce; [|exact Y]. exfalso.
    destruct (ah_ceof _ _ _ _ (ahead_p _ R) eq_refl) as (Q & _). discriminate Q.
  - destruct X as (es & Wa & X). exists (l1 ++ [XcEnd EFin]), es. split; [exact Wa|]. rewrite app_assoc. apply side_ends; [exact X|]. cbn [sent_count down_count u_ar u_wr pl_t pl_out].
    destruct (ah_shut _ _ _ _ (ahead_p _ R) eq_refl) as (_ & Q). cbn [pl_out pl_t] in Q. rewrite Q. congruence.
Qed.
Theorem d_starts p : PRun p -> Env2 (pl_t K p) -> exists l, DSide p l.
Proof.
  intros R E. pose proof (trun_p p R) as Rt. assert (X : exists es, Wrote_as K qs (pl_t K p) es) by (eapply wrote_there; eassumption). destruct X as (es & Wa). pose proof (fits_s p es R E Wa) as F.
  assert (S1 : DeltaDuo.Says rqs es) by (eapply says_d; [..|exact Rt|exact E|exact Wa]; eassumption). assert (S0 : Asks sd rqs head_size) by (eapply asks_d; eassumption).
  destruct (side_on ck sd rqs head_size es Q1 Q2 Lw S0 S1 false false [] none (sent_count p) (side_start _ _ _ _ _ _) (none_fits _ _ _) F) as (l & X).
  { split; cbn [none u_sent u_in u_gen u_wr u_ar u_rd u_done u_body u_at]; try (split; lia); try (intros X; discriminate X); try (intros; lia).
    destruct (u_done (sent_count p)); [right|left; lia]. split; [reflexivity|]. destruct (u_body (sent_count p)); [right; auto|left; split; [reflexivity|lia]]. }
  cbn [app] in X. unfold DSide, DSd. pose proof (ah_shut _ _ _ _ (ahead_p p R)) as As. pose proof (ah_ceof _ _ _ _ (ahead_p p R)) as Ac. destruct (pl_shut K p).
  - apply side_shuts in X. destruct (pl_ceof K p); [|eauto]. eexists. exists es. split; [exact Wa|]. apply side_ends; [exact X|]. destruct (Ac eq_refl) as (_ & Q), (As eq_refl) as (_ & Q'). cbn [sent_count down_count u_ar u_wr]. rewrite Q', Q. reflexivity.
  - destruct (pl_ceof K p); [destruct (Ac eq_refl); discriminate|]. eauto.
Qed.

(** ** The connection to nginx *)
Definition closed_n (x : xst) : bool := k_ling (x_k x) || j_over (x_j x).
Lemma closed_is x : Closed_w x <-> closed_n x = true. Proof. unfold Closed_w, closed_n. rewrite orb_true_iff. reflexivity. Qed.
Definition USd (sh ce : bool) (p : plus) (l : list xev) : Prop := exists ps es, Lists K qs (pl_t K p) ps es /\ Side cd su ps head_size es sh ce l (up_count K qs (pl_t K p)).
Definition USide (p : plus) (l : list xev) : Prop := USd (closed_n (nx (pl_t K p))) (pl_eof K p) p l.
(** What the step may not do here: as [DeltaUp.Followable]; and HAProxy,
    when it saw the end, begins no request on this connection. *)
Record UFol (p p' : plus) : Prop := mkUFol {
  ul_stays : Stays K qs (pl_t K p');
  ul_fol : Followable K qs (pl_t K p) (pl_t K p');
  ul_end : pl_eof K p = true -> length (sent_of K (h_s K (t_e K (pl_t K p')))) = length (sent_of K (h_s K (t_e K (pl_t K p)))) \/
    exists j, xlen j (otexts K qs (pl_t K p')) < length (sent_of K (h_s K (t_e K (pl_t K p)))) /\ length (sent_of K (h_s K (t_e K (pl_t K p')))) <= xlen (S j) (otexts K qs (pl_t K p')) }.

Local Abbreviation Xstep := (xstep Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects true).
Local Abbreviation Xrun := (xrun Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects true).
Local Abbreviation One := (i1 Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Lemma one_logs i E i' E' : One i E i' E' -> (exists o, j_cur (i_j i) = Some o /\ o_sent o = true) \/ j_cur (i_j i') = j_cur (i_j i) -> j_over (i_j i') = true \/ (exists o, j_cur (i_j i) = Some o /\ o_sent o = true) -> E' = E.
Proof.
  intros S H H'. destruct S as [j j' t w x E S W|j w o E Eo Ov Oh Os Ex]; cbn [i_j] in *.
  - unfold head_of. destruct H as [(o & -> & Os)|Ec]; [rewrite Os; destruct (j_cur j'); apply app_nil_r|]. rewrite Ec. destruct (j_cur j) as [o|]; [|apply app_nil_r]. destruct (o_sent o); apply app_nil_r.
  - exfalso. destruct H' as [Q|(o' & Q & Q')]; congruence.
Qed.
Theorem closed_still x x' : Xrun x -> Xstep x x' -> closed_n x = true -> length (j_lives (x_j x')) = length (j_lives (x_j x)) /\ NgxFate.working (x_j x') = NgxFate.working (x_j x) /\ x_e x' = x_e x /\ i_wire (x_i x') = i_wire (x_i x) /\ closed_n x' = true.
Proof.
  intros R S D. rewrite <- closed_is in D |- *. assert (Q0 : i_wire (x_i x') = i_wire (x_i x) /\ Closed_w x') by (eapply closed_quiet; eassumption). destruct Q0 as (Q1' & Q2').
  enough (X : length (j_lives (x_j x')) = length (j_lives (x_j x)) /\ NgxFate.working (x_j x') = NgxFate.working (x_j x) /\ x_e x' = x_e x) by tauto. clear Q1' Q2'.
  assert (Le : k_ling (x_k x) = true -> k_end (x_k x) = true) by (eapply ling_end; eassumption).
  assert (Q : k_ling (x_k x) = true -> All_out (x_j x)).
  { intros L. specialize (Le L). destruct (fields _ _ _ _ _ _ _ _ _ _ _ x R) as (_ & I). unfold FInv in I. destruct (j_cur (x_j x)) as [o|] eqn:Eo; [destruct (o_hand o) eqn:Ho|]; try (rewrite I in Le; discriminate Le).
    eapply resp_out; [exact R|unfold handed; rewrite Eo; exact Ho|]. pose proof (fi_cnt _ _ I) as Q. rewrite Le in Q. exact (proj1 Q). }
  assert (O : forall i E i' E', One i E i' E' -> x_i x = i -> k_ling (x_k x) = true /\ exists o, j_cur (i_j i) = Some o /\ o_sent o = true).
  { intros i E i' E' H Ei. pose proof (one_over _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Ov. destruct D as [D|D]; [|unfold x_j in D; rewrite Ei in D; congruence]. split; [exact D|]. destruct (Q D) as (_ & o & Eo & _ & Os & _). unfold x_j in Eo. rewrite Ei in Eo. eauto. }
  unfold Closed_w, x_j in *. destruct S; cbn [x_i x_k x_j x_e k_ling i_j] in *; auto;
    try (match goal with H : One _ _ _ _ |- _ => destruct (O _ _ _ _ H eq_refl) as (L & os & Eos & Os) end; cbn in L; try discriminate L; try congruence;
         try (match goal with H : at_work _ |- _ => destruct H as ((_ & X) & _); congruence end)).
  - (* a step for the response *) match goal with H : NgxFate.still _ _ |- _ => destruct H as (o & o' & E1 & E2 & _ & H1 & H2 & _ & H3 & _) end. rewrite H3. split; [reflexivity|]. split; [unfold NgxFate.working; rewrite E1, E2, H1, H2; reflexivity|]. eapply one_logs; eauto.
  - (* a request kept *) exfalso. destruct D as [D|D]; [congruence|discriminate D].
  - (* closed *) match goal with H : One _ _ _ _, G : j_over _ = true |- _ => destruct (i1_shut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H G) as (Ec & El) end. rewrite El. split; [reflexivity|]. split; [unfold NgxFate.working; rewrite Ec; reflexivity|]. eapply one_logs; eauto.
Qed.
Lemma closed_step t t' : TRun t -> TStep t t' -> closed_n (nx t) = true -> closed_n (nx t') = true /\ u_done (up_count K qs t') = u_done (up_count K qs t) /\ u_body (up_count K qs t') = u_body (up_count K qs t) /\ u_gen (up_count K qs t') = u_gen (up_count K qs t) /\ u_wr (up_count K qs t') = u_wr (up_count K qs t).
Proof.
  intros R S D. assert (Er : Run (t_e K t)) by (eapply DeltaTexts.t_run; exact R). cbn [up_count u_done u_body u_gen u_wr]. unfold nj.
  destruct S as [e e' n k S|e n k x S|e n k k' S]; cbn [t_e] in *; auto. destruct S as [c s l r n0 x P0|c s l r n0 s' l' S P3 P4|c s l r n0 x P0|c s l r n0 n' S P3 P4]; cbn [h_n] in *; auto.
  assert (Xr : Xrun n0) by (change n0 with (h_n K (Est K c s l r n0)); eapply early_order; eassumption). destruct (closed_still _ _ Xr S D) as (A1 & A2 & A3 & A4 & A5). rewrite A3, A4. auto.
Qed.
Lemma u_grow p p' l : PRun p -> PRun p' -> PStp p p' -> Env2 (pl_t K p) -> Env2 (pl_t K p') -> USide p l -> UFol p p' -> exists l', USd (closed_n (nx (pl_t K p))) (pl_eof K p) p' (l ++ l').
Proof.
  intros R R' S E E' (ps & es & Ls & A) [St [F1 F2 F3] F4]. pose proof (step_waits _ _ S E') as W. pose proof (trun_p p R) as Rt. pose proof (trun_p p' R') as Rt'.
  assert (X : exists p2 e2, Lists K qs (pl_t K p') (ps ++ p2) (es ++ e2)) by (eapply lists_on; [..|exact Rt|exact E|exact W|exact St|exact Ls]; eassumption). destruct X as (p2 & e2 & Ls').
  assert (F : Fits ps head_size es (up_count K qs (pl_t K p))) by (eapply fits_t; [..|exact Rt|exact E|exact Ls]; eassumption). assert (F' : Fits (ps ++ p2) head_size (es ++ e2) (up_count K qs (pl_t K p'))) by (eapply fits_t; [..|exact Rt'|exact E'|exact Ls']; eassumption).
  pose proof (side_more cd su ps head_size es p2 e2 _ _ l _ A) as A'. pose proof (fits_more head_size ps p2 es e2 _ F) as Fm.
  assert (Gr : let n := up_count K qs (pl_t K p) in let n' := up_count K qs (pl_t K p') in u_sent n <= u_sent n' /\ u_in n <= u_in n' /\ u_gen n <= u_gen n' /\ u_wr n <= u_wr n' /\ u_ar n <= u_ar n' /\ u_rd n <= u_rd n' /\
    Onward (u_done n) (u_body n) (u_at n) (u_done n') (u_body n') (u_at n') /\ exists X, x_e (nx (pl_t K p')) = x_e (nx (pl_t K p)) ++ X) by (eapply goes_on; [..|exact Rt|exact E|exact W|exact St]; eassumption).
  destruct Gr as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & _). cbv zeta in *. pose proof (es_len K qs (pl_t K p) ps es Ls) as Le.
  assert (S1 : DeltaDuo.Says (ps ++ p2) (es ++ e2)) by (eapply says_t; [..|exact Rt'|exact E'|exact Ls']; eassumption). assert (S0 : Asks su (ps ++ p2) head_size) by (eapply asks_t; eassumption).
  destruct (side_on cd su (ps ++ p2) head_size (es ++ e2) P1 P2 Lv S0 S1 _ _ l _ (up_count K qs (pl_t K p')) A' Fm F') as (l' & X); [|exists l', (ps ++ p2), (es ++ e2); split; [exact Ls'|exact X]].
  pose proof (proj2 (ft_rd _ _ _ _ F)) as Lr. cbn [up_count u_rd u_gen] in Lr.
  assert (Qu : DeltaDuo.shut (es ++ e2) (u_rd (up_count K qs (pl_t K p))) = true -> u_sent (up_count K qs (pl_t K p')) = u_sent (up_count K qs (pl_t K p))).
  { intros H. cbn [up_count u_rd] in H. rewrite shut_app in H by lia. apply F2. eapply shut_ended; eassumption. }
  destruct (closed_n (nx (pl_t K p))) eqn:Sh; cbn [Next].
  - assert (D : u_done (up_count K qs (pl_t K p')) = u_done (up_count K qs (pl_t K p)) /\ u_body (up_count K qs (pl_t K p')) = u_body (up_count K qs (pl_t K p)) /\ u_gen (up_count K qs (pl_t K p')) = u_gen (up_count K qs (pl_t K p)) /\ u_wr (up_count K qs (pl_t K p')) = u_wr (up_count K qs (pl_t K p))).
    { destruct (forgets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S) as [X| ->]; [exact (proj2 (closed_step _ _ Rt X Sh))|auto]. }
    split; auto.
    + intros Q. cbn [up_count u_ar]. f_equal. eapply eof_stays; eassumption.
    + intros Q. destruct (F4 Q) as [X|(j & L1 & L2)]; [left; exact X|right]. exists j. rewrite !(u_is K qs _ _ _ Ls'). auto.
  - split; auto; cbn [up_count u_gen u_rd u_done u_body u_sent] in *.
    + intros H. rewrite shut_app in H by lia. apply F1. eapply shut_ended; [..|exact Ls|apply le_n|exact H]; eassumption.
    + intros it L Ek Fi Ln. destruct (item_last K qs (pl_t K p') _ _ it Ls' Ek) as (te & Em & N & Ft). rewrite N in *. apply (F3 te L Em); congruence || lia.
Qed.
Theorem u_step p p' l : PRun p -> PStp p p' -> Env2 (pl_t K p) -> Env2 (pl_t K p') -> USide p l -> UFol p p' -> exists l', USide p' (l ++ l').
Proof.
  intros R S E E' A F. assert (R' : PRun p') by (eapply PLS; eassumption). destruct (u_grow p p' l R R' S E E' A F) as (l1 & X). unfold USide in *.
  assert (Eo : pl_eof K p = true -> closed_n (nx (pl_t K p)) = true) by (intros Q; apply closed_is; eapply eof_closed; eassumption).
  assert (Cn : closed_n (nx (pl_t K p)) = true -> closed_n (nx (pl_t K p')) = true).
  { intros Q. destruct (forgets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S) as [Y| ->]; [exact (proj1 (closed_step _ _ (trun_p p R) Y Q))|exact Q]. }
  destruct (pl_eof K p') eqn:E1.
  - pose proof (ah_eof _ _ _ _ (ahead_p p' R') E1) as (Q3 & Q4). apply closed_is in Q3. rewrite Q3.
    destruct (pl_eof K p) eqn:E0; [rewrite (Eo eq_refl) in X; exists l1; exact X|]. destruct S; cbn [pl_eof pl_t] in *; try congruence. rewrite Q3 in X. destruct X as (ps & es & Ls & X). exists (l1 ++ [XcEnd EFin]), ps, es. split; [exact Ls|].
    rewrite app_assoc. apply side_ends; [exact X|]. cbn [up_count u_ar u_wr pl_t]. rewrite Q4. reflexivity.
  - assert (E0 : pl_eof K p = false) by (destruct S; cbn [pl_eof] in *; congruence). rewrite E0 in X. destruct (closed_n (nx (pl_t K p))) eqn:C0; [rewrite (Cn eq_refl); exists l1; exact X|]. destruct (closed_n (nx (pl_t K p'))) eqn:C1; [|exists l1; exact X].
    destruct X as (ps & es & Ls & X). exists (l1 ++ [XsShut]), ps, es. split; [exact Ls|]. rewrite app_assoc. exact (side_shuts _ _ _ _ _ _ _ _ X).
Qed.
Theorem u_starts p : PRun p -> Env2 (pl_t K p) -> Stays K qs (pl_t K p) -> exists l, USide p l.
Proof.
  intros R E St. pose proof (trun_p p R) as Rt. assert (X : exists g, Up (pl_t K p) g) by (eapply up_start; eassumption). destruct X as (g & ps & es & b & x & y & Ls & A).
  assert (X : Side cd su ps head_size es false false (erase g) (up_count K qs (pl_t K p))) by (exists g, b, x, y; auto).
  pose proof (ah_eof _ _ _ _ (ahead_p p R)) as Ae. unfold USide, USd. rewrite closed_is in Ae. destruct (closed_n (nx (pl_t K p))).
  - apply side_shuts in X. destruct (pl_eof K p); [|eauto]. eexists. exists ps, es. split; [exact Ls|]. apply side_ends; [exact X|]. destruct (Ae eq_refl) as (_ & Q). cbn [up_count u_ar u_wr]. rewrite Q. reflexivity.
  - destruct (pl_eof K p); [destruct (Ae eq_refl); discriminate|]. eauto 7.
Qed.
End GEN.
