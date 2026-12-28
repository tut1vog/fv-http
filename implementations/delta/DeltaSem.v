(** * IV-XI, IV932 to IV934 (file DeltaSem): the delta of HAProxy and nginx

    What the pair adds to the base semantics [H] (HF-X with an
    intermediary, [HFXProxy.PRun]) is here and nowhere else:

    - [Sends]: which request HAProxy may write for a client's request;
    - [Gives]: which response it may write for one of nginx;
    - [vqD], [vrD]: what of a message is in the observation;
    - [Pair]: the executions of [H] with these, that are plain, straight and
      at rest.  Nothing else is asked of an execution.

    [pair_safe]: every one of them, whatever its interleaving, is [TSafe]
    for HCC-X's judge [XTwoEx.J11].  This is the protocol theorem
    [DeltaTwo.two_safe] at the delta; no state of either program, and no
    result about one, is used. *)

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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section Sem.
Variable cx : HFTargetUri.inbound.
(** ** The rules of the delta *)
Definition Sends (q a : request) : Prop := Dom cx q /\ ser_ok q = true /\ ser_ok a = true /\ FwdMore q a.
Record Gives (a : request) (r r' : response) : Prop := mkGives {
  gv_status : rsp_status r' = rsp_status r; gv_body : rsp_body r' = rsp_body r; gv_trailers : rsp_trailers r' = [];
  gv_fields : forall n, n <> s_conn -> field_values n (rsp_fields r') = field_values n (rsp_fields r) }.
(** ** The views *)
Definition vqD (n : nat) (q : request) : hv := HQ (qv_of cx (0, n + length (req_body q)) q).
Definition vrD (m : option bytes) (r : response) : hv := client_view (match m with Some m => m | None => [] end) (200 <=? rsp_status r) r.
Lemma vq_at sp q (u : bytes) : snd sp - fst sp = length u -> vqD (length u - length (req_body q)) q = HQ (qv_of cx sp q).
Proof. intros E. unfold vqD, qv_of. cbn [fst snd]. rewrite E. do 3 f_equal. lia. Qed.

Lemma values_plain n fs : n <> s_conn -> field_values n (plain fs) = field_values n fs.
Proof.
  intros N. unfold field_values, plain. induction fs as [|f fs IH]; [reflexivity|]. cbn [filter]. destruct (bytes_eqb (lower (fst f)) s_conn) eqn:E; cbn [negb filter].
  - apply bytes_eqb_eq in E. destruct (bytes_eqb (lower (fst f)) n) eqn:F; [apply bytes_eqb_eq in F; congruence|exact IH].
  - destruct (bytes_eqb (lower (fst f)) n); cbn [map]; rewrite IH; reflexivity.
Qed.
Lemma values_none fs : field_values s_conn (plain fs) = [].
Proof. apply none_in. intros f I E. apply filter_In in I as (_ & I). apply negb_true_iff in I. rewrite E in I. discriminate I. Qed.
Lemma send_kept q a n n' : Sends q a -> XTwo.lift v1of v1of fwd1 (vqD n q) (vqD n' a).
Proof. intros (D & Ok & Oa & Mo). apply fwd_of. apply (HccView.fwd_view cx _ _ q q a D Ok); auto using ser_trailers. Qed.
Lemma give_kept a r r' m m' : Gives a r r' -> XTwo.lift v1of v1of fwd1 (vrD m r) (vrD m' r').
Proof.
  intros [S Bo Tr F]. unfold vrD, client_view. rewrite S, Bo, Tr. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply agree_eq|]. split; [intros x y X; discriminate X|]. split; [|split; [apply agree_eq|]].
  - intros x y X Y. cbn in X, Y. injection X as <-. injection Y as <-. intros n _. apply SNField.fkeep_eq. destruct (bytes_eqb n s_conn) eqn:E; [apply bytes_eqb_eq in E; subst n; rewrite !values_none; reflexivity|].
    assert (N : n <> s_conn) by (intros ->; discriminate E). rewrite !values_plain by exact N. exact (F n N).
  - intros x y X Y. cbn in X, Y. injection Y as <-. left. reflexivity.
Qed.
Lemma send_ident q a : Sends q a -> SNTarget.IdentT cx (fview_of q) /\ SNTarget.IdentT cx (fview_of a).
Proof.
  intros (D & _ & _ & [Co _ _ _ _]). split; [exact (dm_target _ _ D)|]. apply (ident_same cx q a (HapForward.fc_method _ _ Co) (HapForward.fc_target _ _ Co)); [|exact (dm_target _ _ D)].
  apply (HapForward.corr_values _ _ _ Co), HapRules.kept_name; [reflexivity|vm_compute; intuition discriminate].
Qed.
Lemma vq_full n q : SNTarget.IdentT cx (fview_of q) -> hfull (vqD n q).
Proof. intros I. apply full_q, ident_view. exact I. Qed.

(** ** Executions of the base with the delta *)
Variables (cd cu : ccfg) (sd su : scfg).
Local Notation F := (h1_front cd sd).
Local Notation G := (relay_prog cd sd Sends Gives).
Record Pair (t : list (pev F)) : Prop := mkPair {
  pr_run : exists s bu, PRun G cu su jfresh t s /\ SettledTwo cd sd t s bu;
  pr_down : Ordinary (down_ev t); pr_up : Ordinary (up_ev 0 t); pr_straight : Straight cd sd t }.
Lemma sem_faithful : Faithful cd sd vqD vrD G.
Proof. split; [intros q q' n n' S; exact (send_kept _ _ _ _ S)|intros h x n r me me' V (n1 & r1 & V1 & P); rewrite V in V1; injection V1 as _ <-; exact (give_kept _ _ _ _ _ P)]. Qed.
Lemma rsp_full X : (forall x, In x (begun X) -> SNTarget.IdentT cx (fview_of (qi_req x))) -> FullViews vqD vrD X.
Proof. intros H. split; [intros x I; apply vq_full; exact (H x I)|intros g m _; apply client_full|intros g m _; apply client_full|intros g m _; apply client_final]. Qed.
Lemma pair_full t : Pair t -> FullViews vqD vrD (down_ev t) /\ FullViews vqD vrD (up_ev 0 t).
Proof.
  intros [(s & bu & R & Se) O1 O2 Sr]. split; apply rsp_full; intros x I.
  - pose proof (se_down _ _ _ _ _ Se) as (_ & Ln & _). apply In_nth_error in I as (i & N). assert (L : i < length (takes (down_ev t))) by (rewrite Ln; apply nth_error_Some; congruence).
    destruct (se_sent _ _ _ _ _ Se i L) as (j & Sf). edestruct sent_made as (x' & y & Nx & _ & _ & S); [exact R|exact O1|exact Sr|exact Se|exact Sf|]. rewrite N in Nx. injection Nx as <-. exact (proj1 (send_ident _ _ S)).
  - pose proof (proj1 (up_proj _ _ _ _ _ _ _ R) _ _ (se_one _ _ _ _ _ Se)) as Xu. destruct bu as [b1 b2]. pose proof (num_low _ _ _ _ _ Xu x I) as L.
    edestruct all_sent as (i & Sf); [exact R|exact Sr|exact Se|exact L|]. edestruct sent_made as (x' & y & _ & Iy & Ey & S); [exact R|exact O1|exact Sr|exact Se|exact Sf|].
    assert (y = x) as ->. { apply In_nth_error in Iy as (n1 & N1). apply In_nth_error in I as (n2 & N2). pose proof (st_num _ _ _ _ _ Xu _ _ N1). pose proof (st_num _ _ _ _ _ Xu _ _ N2). replace n2 with n1 in N2 by congruence. congruence. }
    exact (proj2 (send_ident _ _ S)).
Qed.
Theorem pair_safe t : Pair t -> TSafe XTwoEx.J11 (twoV cd sd vqD vrD External t).
Proof.
  intros P. destruct (pair_full t P) as [Vd Vu]. destruct P as [(s & bu & R & Se) O1 O2 Sr]. exact (two_safe cd cu sd su vqD vrD External G t s bu R O1 O2 Sr Se sem_faithful Vd Vu ltac:(discriminate)).
Qed.
End Sem.
