(** * DELTA-IV-C (file HcHap): the requests that HAProxy writes to nginx

    Of [DeltaSeqHap]'s runs, octet by octet:
    - [put_units]: the octets that HAProxy has sent to nginx, each with the
      number of its request, by the texts that HAProxy decided on ([hx_t]);
    - [put_grows]: a step only adds to them, and a connection that is given
      up gets no more;
    - [few_begun]: a request is begun only when every one before it has its
      final response read.
    Everything here is of HAProxy alone.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFOctets.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From NginxFV Require SpecChunked.
From FvNgxBridge Require ReqLineStep IVNgxTarget ImplDecide.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import HapFeedOut HapFeed.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxPartial.
From DMJoint Require Import NgxCorr NgxReadsAs ChunkReads RespAgree.
From DMHaproxy Require Import HapProxy.
From DMHaproxy Require HapFacts.
From FvHttp Require Import RRole HFSeq HFXOctets.
From IVLife Require Import RplyLook RplyPart RespEvents.
From IVDelta Require Import DeltaCover DeltaWhose DeltaDuo DeltaJoint DeltaFact DeltaLaid DeltaTable DeltaPend DeltaPendTab.
From IVDelta Require Import DeltaAnySpans DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkRead DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqNow DeltaSeqHead DeltaSeqNgx DeltaSeqRead DeltaSeqJoint DeltaSeqAns DeltaSeqCut DeltaSeqTab DeltaSeqHalf.
From IVDelta Require Import DeltaGiveUp DeltaFactTR DeltaCore DeltaHalf DeltaReuse DeltaAnySafe.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.
From DMJoint Require PartRead.
From IVDelta Require Import DeltaSeqSafe DeltaMixHap DeltaMixJoint DeltaMixTab.
From DMSource Require Import EarlyConn EarlyFacts.
From DMAttr Require Import LineCuts ConnRun ConnSide ConnBook ConnUnits ConnReal.
From IVLife Require HapOutput.
From IVHapConn Require Import HcUnits.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := (map (@length byte)).

Lemma total_len (l : list bytes) : total (len l) = length (concat l).
Proof. unfold total. induction l as [|a l IH]; [reflexivity|]. cbn [map list_sum concat fold_right]. rewrite length_app. cbn in IH. unfold list_sum in IH. lia. Qed.
Section HAP.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variable B : octs.
Hypothesis LB : length B <= cap.
Local Abbreviation bk x := (p_back (h_p (hx_b K x))).
Local Abbreviation rds x := (g_rd (h_log (hx_b K x))).
Local Abbreviation Run := (seq_run K Kq C kf cap B).
Local Abbreviation Step := (hxstep K Q kf cap).

Definition put_units (x : hx K) : list piece := units (len (hx_t K x)) (length (b_sent (bk x))).
Lemma put_of_run x : Run x -> exists L w, DeltaSeqPut.Put K L w (bk x) (hx_w K x) (hx_t K x).
Proof. intros R. destruct (seq_inv K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB x R) as (_ & [_ _ _ _ _ P]). eauto. Qed.
Lemma sent_put x : Run x -> length (b_sent (bk x)) <= length (b_put (bk x)).
Proof. intros R. pose proof (put_order K Kq C kf cap B x R) as (-> & _). rewrite !length_app. lia. Qed.

(** *** One step *)
Lemma last_out q0 o d tl : cstep q0 o d tl XDone -> 0 < length o.
Proof. intros S. destruct o; [|cbn; lia]. inversion S; try discriminate; try congruence. Qed.
Lemma put_strict x x' u : Run x -> Step x x' -> hx_t K x' = hx_t K x ++ [u] -> length (b_sent (bk x)) <= length (concat (hx_t K x)) \/ length (b_sent (bk x)) < length (concat (hx_t K x)) + length u.
Proof.
  intros R S E. destruct (put_of_run _ R) as (L & w & P). pose proof (sent_put _ R) as Ls. pose proof (put_order K Kq C kf cap B x R) as Ko. destruct (put_step K Kq C kf cap L w x x' S P Ko) as (_ & [(X & _)|(u' & X & _ & [Y|Y])]).
  - exfalso. rewrite X in E. apply (f_equal (@length _)) in E. rewrite length_app in E. cbn in E. lia.
  - left. exact Y.
  - rewrite X in E. apply app_inv_head in E. injection E as ->. destruct S; cbn [hx_b hx_w hx_t] in *; try (exfalso; apply (f_equal (@length _)) in X; rewrite ?length_app in X; cbn in X; lia).
    + left. destruct Ko as (Op & _). destruct (step_taken K Kq C kf cap [] (Nat.le_0_l _) _ _ H H0) as (a & sr & h & ph & b' & _ & _ & _ & Bs & _). destruct (take_idle _ _ _ _ _ _ _ _ _ Bs P) as (T & _ & Eb & El & _). rewrite (concat_len _ _ El), <- Eb, Op, length_app. lia.
    + right. apply app_inv_head in X. injection X as <-. pose proof (last_out _ _ _ _ H0) as Lo. destruct H as [_ _ Cu _ _ Ck _].
      destruct P as [sv0 T M Hd pre d1 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|sv0 T E1 E2 E3 E4 E5 E6 E7 E8 E9 E10|sv0 T x E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12|sv0 T k0 x E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|T E1 E2 E3 E4 E5|T y E1 E2 E3 E4 E5 E6|T part E1 E2 E3 E4 E5 E6 E7]; try congruence; assert (sv0 = sv) as -> by congruence; try congruence.
      * rewrite E8, length_app, <- (concat_len _ _ E9) in Ls. rewrite length_app. lia.
      * exfalso. injection E4 as <-. cbn [cw_s] in E5. subst q0. inversion H0.
Qed.
Theorem put_grows x x' : Run x -> Step x x' -> (exists y, put_units x' = put_units x ++ y) /\ (dead (bk x) = true -> put_units x' = put_units x /\ dead (bk x') = true).
Proof.
  intros R S. destruct (put_of_run _ R) as (L & w & P). pose proof (put_order K Kq C kf cap B x R) as Ko. pose proof (hx_onward K Kq C kf cap _ _ S) as [_ X2 _ _ _].
  assert (Ls : length (b_sent (bk x)) <= length (b_sent (bk x'))) by (destruct X2 as (y & X2); unfold h_sent in X2; rewrite X2, length_app; lia).
  unfold put_units. destruct (put_step K Kq C kf cap L w x x' S P Ko) as (_ & [(X & D)|(u & X & D & _)]).
  - rewrite X. split; [|intros Dd; destruct (D Dd) as (_ & -> & D'); auto]. destruct (units_more (len (hx_t K x)) [] _ _ Ls (or_intror Logic.I)) as (y & E). rewrite app_nil_r in E. exists y. exact E.
  - split; [|congruence]. rewrite X, map_app. apply units_more; [exact Ls|]. cbn [map]. rewrite total_len. exact (put_strict _ _ _ R S X).
Qed.

(** *** Not before its turn *)
Lemma few_run x : Run x -> length (b_log (bk x)) <= S (DeltaSeqAns.fins (rds x)).
Proof.
  intros R. induction R as [|x x' R IH Sx St]; [cbn; lia|]. pose proof (cnt_run K Kq C kf cap Any_client B LB _ R) as [_ _ Ci _].
  assert (H : forall s s', hstep K Q kf cap s s' -> length (b_log (p_back (h_p s))) <= S (DeltaSeqAns.fins (g_rd (h_log s))) -> (b_cur (p_back (h_p s)) = None -> b_ph (p_back (h_p s)) = CIdle -> DeltaSeqAns.fins (g_rd (h_log s)) = length (b_log (p_back (h_p s)))) ->
    length (b_log (p_back (h_p s'))) <= S (DeltaSeqAns.fins (g_rd (h_log s')))).
  { clear. intros s s' T L I. destruct T; cbn [h_p h_log p_back g_rd open_stream with_heap more_back b_log b_cur b_ph] in *; rewrite ?HapFacts.last_len; try exact L.
    - inversion H1; subst; cbn [b_log b_cur b_ph] in *. rewrite length_app, <- (I ltac:(assumption) ltac:(assumption)). cbn. lia.
    - rewrite (proj2 (proj2 (HapFacts.back_onward _ _ _ H)) H0). exact L.
    - rewrite DeltaSeqAns.fins_app. lia.
    - rewrite DeltaSeqAns.fins_app. lia. }
  destruct Sx; cbn [hx_b with_back put_in h_p h_log p_back b_log] in *; try exact IH; eapply H; eassumption.
Qed.
Lemma begun_log L w b c t n : DeltaSeqPut.Put K L w b c t -> n <= length t -> total (firstn n (len t)) < length (b_put b) -> n < length (b_log b).
Proof.
  intros P Ln Lt. unfold octs, bytes in *. rewrite firstn_map, total_len in Lt.
  assert (Al : length t <= n -> length (concat (firstn n t)) = length (concat t)) by (intros X; now rewrite firstn_all2 by exact X).
  assert (Cl : forall T, len t = len T -> length t = length T /\ length (concat t) = length (concat T)) by (intros T E; split; [apply (f_equal (@length _)) in E; now rewrite !length_map in E|exact (concat_len _ _ E)]).
  destruct P as [sv T M H pre d E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|sv T E1 E2 E3 E4 E5 E6 E7 E8 E9 E10|sv T x E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12|sv T k0 x E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|T E1 E2 E3 E4 E5|T y E1 E2 E3 E4 E5 E6|T part E1 E2 E3 E4 E5 E6 E7].
  all: unfold octs, bytes in *.
  - rewrite E11. assert (Lt' : length t = S (length T)) by (apply (f_equal (@length _)) in E5; rewrite length_app, !length_map in E5; cbn in E5; rewrite Nat.add_1_r in E5; exact E5). destruct (Nat.eq_dec n (length t)) as [->|N]; [exfalso|lia]. rewrite (Al (le_n _)) in Lt.
    set (z := repeat x00 M). assert (Lz : length z = M) by apply repeat_length. destruct (E8 z Lz) as (Tx & _). destruct (E9 z Lz) as (cs & W1 & _). destruct (IVLife.HapOutput.written_prefix _ _ _ _ _ Tx W1) as (y & Ey).
    apply (f_equal (@length _)) in Ey. rewrite !length_app in Ey. rewrite <- total_len, E5, total_app, total_len in Lt. cbn in Lt. rewrite E4, length_app in Lt. lia.
  - destruct (Cl _ E8). lia.
  - destruct (Cl _ E9). lia.
  - rewrite E10. destruct (Cl _ E8) as (Q1 & Q2). rewrite length_app in Q1. cbn in Q1. destruct (Nat.eq_dec n (length t)) as [->|N]; [exfalso|lia]. rewrite (Al (le_n _)), Q2, concat_snoc, <- E7 in Lt. lia.
  - destruct (Cl _ E4) as (Q1 & Q2). destruct (Nat.eq_dec n (length t)) as [->|N]; [exfalso|lia]. rewrite (Al (le_n _)), Q2, <- E3 in Lt. lia.
  - destruct (Cl _ E5) as (Q1 & Q2). destruct (Nat.eq_dec n (length t)) as [->|N]; [exfalso|lia]. rewrite (Al (le_n _)), Q2, E4, length_app in Lt. lia.
  - destruct (Cl _ E6). lia.
Qed.
Theorem few_begun x p : Run x -> In p (put_units x) -> p_no p <= DeltaSeqAns.fins (rds x).
Proof.
  intros R I. destruct (units_low _ _ _ I) as (Ln & Lt). rewrite length_map in Ln. destruct (put_of_run _ R) as (L & w & P). pose proof (sent_put _ R). pose proof (begun_log _ _ _ _ _ _ P Ln ltac:(lia)). pose proof (few_run _ R). lia.
Qed.
End HAP.
Print Assumptions put_grows.
Print Assumptions few_begun.
