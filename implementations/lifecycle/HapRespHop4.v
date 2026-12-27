(** * IV584, IV585, IV588: the same observation, judged by SD-II-R-IV

    [RHop4] adds to the two hops: relayed responses by instance ([fr]), the
    proxy's own requests and answers ([fo], [fl]), statuses ([ust]), and the
    claims [fqc], [frc] that the records are complete.

    - [hop4_of]: the observation of [HapRespObs] in that form.  [fo] is
      empty, because every message on the server connection was attached by
      a stream (IV-O390); [fl] are HAProxy's own answers; [frc] is claimed
      because [HapRelay] has no other step that writes a response.  In the
      program the multiplexer writes some errors without a stream; they are
      outside this model, and with them the claim would need more;
    - [wf4] (IV585): it is well-formed, both claims included;
    - [cons4] (IV588): it is consistent, if and only if the two begun reads
      fit;
    - [safe4]: and [Safe4], if the values are full in the sense of the
      caller.  [full] stays a parameter.  R-IV's own choice, [cfull], is
      about its fixed views of a request, and no map from HAProxy's and
      nginx's states to these views is given here.

    No component other than the four roles is observed ([ux] is empty).  No
    axiom. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec.
From FvHttp Require Import RHccI RHop2.
From FvHttp Require RHop3 RHop4.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct.
From FvHapBridge Require HeadSpec HapNext HapHtx HapEmit HapBack.
From IVHF Require NgxHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require ConnSafe HapForward HapMany HapSafe.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapFwdC HapReads NgxReads ReqProj HapReqC HapRelay HapRespSrc HapRespObs.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module R4 := RHop4.

(** The status of each response read, by its instance. *)
Definition statuses (y : yst) : list ((nat * nat) * nat) := map (fun x => ((pos_of (rd_sid x) (y_att y), 0), rp_code (rd_val x))) (y_rd y).
Definition hop4_of (y : yst) (o : @iobs request) (e2 : @hop2 request) : @R4.hop4 request :=
  R4.Hop4 [(o, [])] (up e2) [] (fq e2) [] (fr4 y) (own_answers y) [] (statuses y) true true [].

Section Hops.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (qs : list request) (us : list bytes) (B : HapOct.octs) (t : hops K).
Hypothesis H : Hops K Kq C kf cap IR BR V Call Disp PCall KR qs us B t.
Variables (y : yst) (g : list (nat * bytes)).
Hypotheses (Ry : yrun code K (t_front K t) y) (Ey : y_x y = t_mid K t) (Sv : Served y g).
Variables (j : nat) (vs ds : list request) (o : @iobs request) (e2 : @hop2 request) (c : nat).
Hypotheses (Se : Sees K qs us t j vs ds o e2) (L2 : 2 <= j) (Lj : j <= length (HapBack.b_log (x_back (t_mid K t)))).
Hypothesis Sr : SeesResp y g o e2 c.
Local Abbreviation e4 := (hop4_of y o e2).
Local Abbreviation ups := (firstn j (up_w K (t_front K t) (t_mid K t))).

Lemma known4 : Known2 e2.
Proof. exact (known K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y g Ry Ey Sv j vs ds o e2 c Se L2 Lj Sr). Qed.
Lemma relays4 : Relays y (length (client_all qs us vs)) j /\ forall a m k n, In (a, m, (k, n)) (fr4 y) -> In (a, k) (fq e2) /\ exists sp v, nth_error (ir (up e2)) k = Some (sp, v).
Proof. exact (relays K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y g Ry Ey Sv j vs ds o e2 c Se L2 Lj Sr). Qed.
Lemma cinst4 i : R4.cinst e4 0 i = inst_at (cl_ig y) i.
Proof. unfold R4.cinst, hop4_of. cbn. rewrite (sr_wrote _ _ _ _ _ Sr). reflexivity. Qed.
Lemma cinst_none c' i : c' <> 0 -> R4.cinst e4 c' i = [].
Proof. destruct c' as [|c']; [contradiction|]. intros _. unfold R4.cinst, hop4_of. cbn. destruct c'; reflexivity. Qed.
Lemma uinst4 k : R4.uinst e4 k = recs_at (up_ic y) k.
Proof. unfold R4.uinst, hop4_of. cbn. rewrite (sr_read _ _ _ _ _ Sr). reflexivity. Qed.
Lemma refa i : i < length (client_all qs us vs) -> R4.RefA e4 (0, i).
Proof. intros L. split; [cbn; lia|]. intros o' xs w N Ew. cbn in N. injection N as <- <-. rewrite (se_wrote _ _ _ _ _ _ _ _ _ Se) in Ew. injection Ew as <-. exact L. Qed.
Lemma refk k : k < j -> R4.RefK e4 k.
Proof. intros L w Ew. cbn in Ew. rewrite (se_sent _ _ _ _ _ _ _ _ _ Se) in Ew. injection Ew as <-. rewrite (sent_len K Kq C kf cap IR BR V Call Disp PCall KR qs us B t H j L2 Lj). exact L. Qed.
Lemma fq4 a k : In (a, k) (fq e2) -> fst a = 0 /\ k < j /\ nth_error (x_who (t_mid K t)) k = Some (snd a).
Proof. rewrite (se_fwd _ _ _ _ _ _ _ _ _ Se). intros I. apply (noted_in (t_mid K t) j j Lj Lj) in I. tauto. Qed.

Theorem wf4 : R4.WF4 e4.
Proof.
  pose proof relays4 as (Rs & _). pose proof known4 as (Kc & (w2 & E2 & Wf2 & _)). assert (Bd : Bound K (t_front K t) (t_mid K t)) by (apply run_bound; exact (ho_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)).
  assert (Lw : length (y_own y) <= length (client_all qs us vs)).
  { rewrite (na_len _ (names code K _ y Ry)), (all_len K qs us t j vs ds o e2 Se). pose proof (got_asked K Kq C kf cap IR BR V Call Disp PCall KR qs us B t H y Ry j L2 Lj). lia. }
  split; [|split; [split; [exact Wf2|constructor]|split; [|split; [|split; [|split; [intros k []|split; [|split; [|split; [intros k []|split; [|split; [|intros a []]]]]]]]]]]].
  - intros [|c'] o' xs N; [|destruct c'; discriminate N]. cbn in N. injection N as <- <-. destruct (Kc 0 o ltac:(rewrite (se_one _ _ _ _ _ _ _ _ _ Se); reflexivity)) as (w & _ & Wf & _). split; [exact Wf|constructor].
  - intros _ k L. right. cbn [hop4_of R4.up R4.fq] in *. unfold RHop3.wof in L. rewrite (se_sent _ _ _ _ _ _ _ _ _ Se) in L. rewrite (se_fwd _ _ _ _ _ _ _ _ _ Se).
    exact (proj2 (cut_covers K _ _ Bd j j Lj Lj) (le_n j) k L).
  - intros _ c' i m L. destruct (Nat.eq_dec c' 0) as [->|N]; [|rewrite (cinst_none _ _ N) in L; cbn in L; lia]. rewrite cinst4 in L. exact (rl_all _ _ _ Rs i m L).
  - intros [c' i] k I. apply fq4 in I as (Ec & Lk & W). cbn [fst snd] in Ec, W. subst c'. split; [|exact (refk k Lk)]. apply refa.
    rewrite <- Ey in W. pose proof (co_got _ (counts K _ _ (run_x code K _ y Ry))) as Fg. rewrite Forall_forall in Fg. pose proof (Fg i (nth_error_In _ _ W)) as Q. rewrite <- (na_len _ (names code K _ y Ry)) in Q. lia.
  - intros [c' i] m k n I. destruct (rl_ref _ _ _ Rs _ _ _ _ _ I) as (-> & Li & Lk & Lm & Ln). cbn [fst snd]. rewrite cinst4, uinst4. split; [exact (refa i Li)|]. split; [exact Lm|exact Ln].
  - intros [c' i] I. apply (own_not_relayed K _ y Ry) in I as (Ec & w & Ew & _). cbn [fst snd] in *. subst c'. apply refa.
    assert (i < length (y_wr y)) by (apply nth_error_Some; congruence). pose proof (wt_le _ (writes code K _ y eq_refl Ry)). lia.
  - intros k n st I. cbn [hop4_of R4.ust] in I. unfold statuses in I. apply in_map_iff in I as (x & E & I). injection E as <- <- <-. apply In_nth_error in I as (m & Em). rewrite (rd_pos K _ y Ry m x Em), uinst4, (up_ic_at K _ y Ry), recs_taken, (map_nth_error rd_at _ _ Em). cbn. lia.
  - intros x s1 s2 I1 I2. cbn [hop4_of R4.ust] in I1, I2. unfold statuses in I1, I2. apply in_map_iff in I1 as (x1 & E1 & I1), I2 as (x2 & E2' & I2). apply In_nth_error in I1 as (m1 & N1), I2 as (m2 & N2).
    rewrite (rd_pos K _ y Ry _ _ N1) in E1. rewrite (rd_pos K _ y Ry _ _ N2) in E2'. injection E1 as <- <-. injection E2' as -> <-. rewrite N1 in N2. injection N2 as ->. reflexivity.
Qed.

Theorem cons4 : R4.Cons4 Held NgxHF.Corresponds HapForward.FwdCorr e4 <-> Fits (client_all qs us vs) (length qs) (ip o) /\ Fits ups 2 (ip (up e2)).
Proof.
  pose proof relays4 as (Rs & Rf). pose proof (history K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y g Ry Ey Sv j vs ds o e2 c Se L2 Lj Sr) as Hi.
  rewrite (hcc2_local _ _ _ e2 known4) in Hi. rewrite <- Hi. pose proof (se_one _ _ _ _ _ _ _ _ _ Se) as E1.
  assert (F : FwdC HapForward.FwdCorr e2).
  { apply fwdc_split. split; [exact (sees_fwd K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t H j vs ds o e2 Se Lj)|].
    exact (proj2 (proj2 (answers K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y g Ry Ey Sv j vs ds o e2 c Se L2 Lj Sr))). }
  split.
  - intros (Cc & Cu & _). split; [|split; [exact (proj1 (hccix_nil _ _) Cu)|exact F]]. intros [|c'] o' N; rewrite E1 in N; [|destruct c'; discriminate N]. injection N as <-. exact (proj1 (hccix_nil _ _) (Cc 0 o [] eq_refl)).
  - intros (Cc & Cu & _). split; [|split; [exact (proj2 (hccix_nil _ _) Cu)|]].
    { intros [|c'] o' xs N; [|destruct c'; discriminate N]. cbn in N. injection N as <- <-. apply hccix_nil. apply (Cc 0). rewrite E1. reflexivity. }
    split.
    { intros c' i k v v' I Ev Ek. apply fwdc_split in F as ((Vs & _) & _). destruct (Vs c' i k I) as (w & w' & A1 & A2 & R). cbn [hop4_of] in *. unfold R4.pval in Ek. cbn [R4.up] in Ek. change (pval e2 k = Some v') in Ek. rewrite A2 in Ek. injection Ek as <-.
      destruct (fq4 _ _ I) as (Ec & _). cbn in Ec. subst c'. unfold cval in A1. rewrite E1 in A1. cbn [nth_error] in A1. change (option_map snd (nth_error (wof o) i) = Some v) in Ev. rewrite A1 in Ev. injection Ev as <-. exact R. }
    split; [intros _ a m k n I; exact (proj1 (Rf a m k n I))|]. split; [exact (rl_one _ _ _ Rs)|]. split; [exact (rl_once _ _ _ Rs)|]. split; [exact (rl_up _ _ _ Rs)|].
    split; [intros _ a m k n I n' L _; left; rewrite uinst4 in L; exact (rl_drop _ _ _ Rs a m k n I n' L)|]. split; [exact (rl_own _ _ _ Rs)|].
    intros a m k n sp v I Ew. left. destruct (Rf a m k n I) as (_ & sp' & v' & Er). cbn [hop4_of R4.up] in *. exists v'. rewrite Er. repeat f_equal.
    apply (hcci_req _ _) in Cu. destruct Cu as (Hh & _ & Wh & Rh & _). unfold RHop3.wof in Ew. rewrite (se_sent _ _ _ _ _ _ _ _ _ Se) in Ew. destruct (Wh _ (se_sent _ _ _ _ _ _ _ _ _ Se)) as (Sp & _).
    destruct (Rh k sp' v' Er) as (v0 & gg & Nh & _). apply (map_nth_error fst) in Ew. rewrite Sp, nth_error_map, Nh in Ew. cbn in Ew. injection Ew as <-. reflexivity.
Qed.

(** With the values full, the verdict is [Safe4]. *)
Theorem safe4 (full : request -> Prop) : R4.Views full o -> R4.Views full (up e2) -> Fits (client_all qs us vs) (length qs) (ip o) -> Fits ups 2 (ip (up e2)) ->
  R4.Safe4 Held NgxHF.Corresponds HapForward.FwdCorr full e4.
Proof.
  intros V1 V2 F1 F2. split; [exact wf4|]. split; [|exact (proj2 cons4 (conj F1 F2))]. pose proof relays4 as (Rs & _).
  split; [|split; [eexists; exact (se_sent _ _ _ _ _ _ _ _ _ Se)|split; [exact V2|split; [reflexivity|split; [reflexivity|]]]]].
  - intros [|c'] o' xs N; [|destruct c'; discriminate N]. cbn in N. injection N as <- <-. split; [eexists; exact (se_wrote _ _ _ _ _ _ _ _ _ Se)|exact V1].
  - intros a m k n n' I L. left. rewrite uinst4 in L. exact (rl_drop _ _ _ Rs a m k n I n' L).
Qed.
End Hops.
