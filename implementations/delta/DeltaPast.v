(** * IV956, IV957: where a response comes from, in a given history

    [DeltaWhose.origin_right] gives for a final response some reachable
    state and a step from it.  Here the history is given: [h 0], ..., [h N]
    are the states of one run of the three programs and the client, one step
    of [HccTwoSeen.tstep] after the other ([Hist]).  What is found are places
    in it.

    - [Read_at], [Read1_at]: step [j] of the history read a final response,
      or a 100, from the connection to nginx into stream object [a], as the
      [m]-th event of that connection;
    - [Kept]: from there up to state [i] the channel of [a] had the response,
      and no other final response was read into it;
    - [Queued]: the same for a 100, which waits in a queue: it keeps its
      place when others come behind it, and moves up by one when the first
      is written.  At each state the place holds its reason text;
    - [Wrote_at]: step [i] appended exactly this event to what HAProxy
      generated for the client ([p_out]) and to the record of it.  "Written"
      in this file is that: the response enters the output of HAProxy.  Which
      sending ([RplyPlus.PSent]) takes which of its octets is not said here;
    - [final_past] (IV957), [interim_past] (IV956): each response that is
      recorded with a source was written by one step of this history, which
      took it from the object that the client connection pointed to, and
      had been read by an earlier step of the same history into the same
      object, as the event that the record names;
    - [wrote_once], [read_once]: there is only one such step of each kind.

    [Kept] and [Queued] do not mention the record [l_W], nor the labels
    [l_lab] and [l_fin] that go with it.  No axiom. *)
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
From IVDelta Require Import DeltaTexts DeltaWhose.

Section PAST.
Variables (K : Type) (Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z) (rp : RProfile) (qs : list request).
Local Abbreviation TStep := (tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation Sstep := (sstep K (HapDemuxSem.quiet_stages K Kq C) kf cap).
Local Abbreviation prog t := (p_of K (h_s K (t_e K t))).
Local Abbreviation lg t := (h_l K (t_e K t)).
Local Abbreviation chan t a := (match p_heap (prog t) a with Some o => so_ch o | None => None end).
Local Abbreviation queue t a := (q_ic (s_q K (h_s K (t_e K t))) a).

(** ** A history *)
Definition Hist (h : nat -> two_st K) (N : nat) : Prop := h 0 = two0 K Kq C B /\ forall i, i < N -> TStep (h i) (h (S i)).
Lemma hist_run h N : Hist h N -> forall i, i <= N -> TRun (h i).
Proof. intros (H0 & S0). induction i as [|i IH]; intros L; [rewrite H0; constructor|]. eapply TRS; [apply IH; lia|apply S0; lia]. Qed.
Lemma hist_less h N : Hist h (S N) -> Hist h N.
Proof. intros (H0 & S0). split; [exact H0|]. intros i L. apply S0. lia. Qed.
(** Every reachable state is the end of one. *)
Theorem hist_of t : TRun t -> exists h N, Hist h N /\ h N = t.
Proof.
  induction 1 as [|t t' _ (h & N & (H0 & S0) & E) St]; [exists (fun _ => two0 K Kq C B), 0; split; [split; [reflexivity|lia]|reflexivity]|].
  exists (fun i => if i <=? N then h i else t'), (S N). rewrite (proj2 (Nat.leb_gt (S N) N)) by lia. split; [|reflexivity]. split; [exact H0|]. intros i L. rewrite (proj2 (Nat.leb_le i N)) by lia. destruct (Nat.leb_spec (S i) N) as [Q|Q]; [apply S0; lia|]. assert (i = N) as -> by lia. rewrite E. exact St.
Qed.

(** ** What the steps of it do *)
Definition Read_at (h : nat -> two_st K) (j a m : nat) (c : HapRelay.resp * bytes) : Prop := exists z,
  p_bcur (prog (h j)) = Some a /\ m = length (l_R (lg (h j))) /\ l_R (lg (h (S j))) = l_R (lg (h j)) ++ [Ev (now_up (prog (h j))) true (p_pos (prog (h j)), z)] /\
  p_pos (prog (h j)) < z /\ p_pos (prog (h (S j))) = z /\ chan (h (S j)) a = Some c.
Definition Read1_at (h : nat -> two_st K) (j a m : nat) (why : bytes) : Prop := exists z,
  p_bcur (prog (h j)) = Some a /\ m = length (l_R (lg (h j))) /\ l_R (lg (h (S j))) = l_R (lg (h j)) ++ [Ev (now_up (prog (h j))) false (p_pos (prog (h j)), z)] /\
  p_pos (prog (h j)) < z /\ p_pos (prog (h (S j))) = z /\ queue (h (S j)) a = queue (h j) a ++ [why].
Definition Kept (h : nat -> two_st K) (j i a : nat) (c : HapRelay.resp * bytes) : Prop :=
  (forall k, j < k <= i -> chan (h k) a = Some c) /\ forall k, j < k < i -> p_bcur (prog (h k)) = Some a -> finals (l_R (lg (h (S k)))) = finals (l_R (lg (h k))).
(** [d k]: its place in the queue at state [k]. *)
Definition Queued (h : nat -> two_st K) (j i a : nat) (why : bytes) (d : nat -> nat) : Prop :=
  d (S j) = length (queue (h j) a) /\ (forall k, j < k <= i -> nth_error (queue (h k) a) (d k) = Some why) /\
  forall k, j < k < i -> (d (S k) = d k /\ exists y, queue (h (S k)) a = queue (h k) a ++ y) \/ (d k = S (d (S k)) /\ exists w, queue (h k) a = w :: queue (h (S k)) a).
(** Step [i] appends this event, for the object at hand, and nothing else. *)
Definition Wrote_at (h : nat -> two_st K) (i n a : nat) (y : ev) (o : option nat) (t : bytes) : Prop :=
  p_fcur (prog (h i)) = Some a /\ n = length (l_W (lg (h i))) /\ l_W (lg (h (S i))) = l_W (lg (h i)) ++ [(y, o)] /\ p_out (prog (h (S i))) = p_out (prog (h i)) ++ t /\ ev_at y = (length (p_out (prog (h i))), length (p_out (prog (h i)) ++ t)).

Local Ltac flat := cbn [p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out so_ch so_req q_p q_ic s_f s_q took gave with_heap with_stream] in *.
(** The step of the history, as HAProxy's or none. *)
Lemma step_hap t t' : TStep t t' -> (h_s K (t_e K t') = h_s K (t_e K t) /\ lg t' = lg t) \/ Sstep (h_s K (t_e K t)) (lg t) (h_s K (t_e K t')) (lg t').
Proof. intros S. destruct S as [e e' n k S|e n k x S|e n k k' S]; cbn [t_e]; auto. destruct S; cbn [h_s h_l]; auto. Qed.
Definition upto {T : Type} (d : nat -> T) (N : nat) (x : T) : nat -> T := fun k => if k <=? N then d k else x.
Lemma upto_in {T : Type} (d : nat -> T) N x k : k <= N -> upto d N x k = d k. Proof. intros L. unfold upto. now rewrite (proj2 (Nat.leb_le _ _) L). Qed.
Lemma upto_out {T : Type} (d : nat -> T) N x : upto d N x (S N) = x. Proof. unfold upto. now rewrite (proj2 (Nat.leb_gt _ _) (Nat.lt_succ_diag_r N)). Qed.
(** What a step does to a queue and to the labels beside it. *)
Section QUEUE.
Variables (Sg : HapInc.istages K) (cp : nat) (x : HapDemux.dst K).
Local Abbreviation Sst1 := (sstep K Sg kf cp).
Local Abbreviation ic s := (q_ic (s_q K s)).
Lemma queue_step s l s' l' a : Sst1 s l s' l' ->
  (ic s' a = [] /\ l_lab l' a = []) \/
  (ic s' a = ic s a /\ l_lab l' a = l_lab l a) \/
  (exists why z, ic s' a = ic s a ++ [why] /\ l_lab l' a = l_lab l a ++ [length (l_R l)] /\ p_bcur (p_of K s) = Some a /\
    l_R l' = l_R l ++ [Ev (now_up (p_of K s)) false (p_pos (p_of K s), z)] /\ p_pos (p_of K s) < z /\ p_pos (p_of K s') = z) \/
  (exists w, ic s a = w :: ic s' a /\ l_lab l' a = tl (l_lab l a)).
Proof.
  intros S. destruct S as [f q l v y S E|f p ic l a0 kp G W Fc Fe Ha Md|f p ic l v y h h' z a0 ch G S Eh Eh' D Nz W Fc Ha|f p ic l v y h h' z a0 G S Eh Eh' D Nz Bc Fc Cu|f p ic l p' S Sil|f p ic l a0 st t rest why Ba A Cu Pu Ve Rs Sk Rd|f p ic l a0 why r Fa A Fs Ic|f q l m c0 d e c' w' G Fc Rc Lo A1 N1 A2 Le];
    unfold p_of in *; cbn [s_f s_q q_p q_ic] in *; auto.
  - unfold base_l, live. cbn [l_lab]. destruct (p_heap _ a); auto.
  - unfold base_l, live. cbn [l_lab]. destruct (p_heap _ a); auto.
  - unfold read_l. cbn [l_lab l_R]. destruct (Nat.eq_dec a a0) as [->|Q]; [|rewrite !upd_off by exact Q; auto]. rewrite !upd_at. right. right. left. exists why, (p_pos p + length t). assert (0 < length t) by (pose proof (reads100_some _ _ _ Rd); destruct t; [congruence|cbn; lia]). repeat split; auto. lia.
  - unfold write_l. cbn [l_lab]. destruct (Nat.eq_dec a a0) as [->|Q]; [|rewrite !upd_off by exact Q; auto]. rewrite !upd_at. right. right. right. exists why. auto.
Qed.
Lemma labels_fit s l : slog K Sg kf cp x s l -> forall a, length (ic s a) = length (l_lab l a).
Proof.
  induction 1 as [|s l s' l' _ IH S]; intros a; [reflexivity|]. specialize (IH a). destruct (queue_step _ _ _ _ a S) as [(-> & ->)|[(-> & ->)|[(why & z & -> & -> & _)|(w & E & ->)]]]; [reflexivity|exact IH|rewrite !length_app; cbn; lia|].
  rewrite E in IH. destruct (l_lab l a); [discriminate IH|]. cbn in *. lia.
Qed.
End QUEUE.
Lemma finals_none l y : finals (l ++ [y]) = finals l -> ev_fin y = false.
Proof. rewrite finals_app. intros E. rewrite <- (app_nil_r (finals l)) in E at 2. apply app_inv_head in E. cbn in E. destruct (ev_fin y); [discriminate E|reflexivity]. Qed.
(** What it does to what is written, and how far it reads. *)
Section WRITE.
Variables (Sg : HapInc.istages K) (cp : nat) (x : HapDemux.dst K).
Local Abbreviation Sst1 := (sstep K Sg kf cp).
Local Abbreviation ch s a := (match p_heap (p_of K s) a with Some o => so_ch o | None => None end).
Lemma read_pos s l s' l' e : Sst1 s l s' l' -> l_R l' = l_R l ++ [e] -> snd (ev_at e) = p_pos (p_of K s').
Proof.
  assert (Z : forall l1 : list ev, l1 = l1 ++ [e] -> False) by (intros l1 E; apply (f_equal (@length _)) in E; rewrite length_app in E; cbn in E; lia).
  intros S E. destruct S; unfold base_l, read_l, write_l in E; cbn [l_R] in E; try (destruct (Z _ E)).
  - destruct (_ =? _); [rewrite app_nil_r in E; destruct (Z _ E)|]. apply app_inv_head in E. injection E as <-. reflexivity.
  - destruct (_ =? _); [rewrite app_nil_r in E; destruct (Z _ E)|]. apply app_inv_head in E. injection E as <-. reflexivity.
  - apply app_inv_head in E. injection E as <-. reflexivity.
Qed.
Lemma write_step s l s' l' : slog K Sg kf cp x s l -> Sst1 s l s' l' -> l_W l' = l_W l \/
  exists a y o t, p_fcur (p_of K s) = Some a /\ l_W l' = l_W l ++ [(y, o)] /\ p_out (p_of K s') = p_out (p_of K s) ++ t /\ ev_at y = (length (p_out (p_of K s)), length (p_out (p_of K s) ++ t)) /\
    if ev_fin y then match ch s a with Some (r, why) => o = l_fin l a /\ o <> None /\ t = hap_text (p_keep (p_of K s)) why r | None => o = None end
    else exists why r, q_ic (s_q K s) a = why :: r /\ o = hd_error (l_lab l a) /\ t = text100 why.
Proof.
  intros R S. pose proof (labels_fit _ _ _ _ _ R) as Lf. pose proof (record_carried K Sg kf cp x s l) as Rc0.
  destruct S as [f q l v z S E|f p ic l a0 kp G W Fc Fe Ha Md|f p ic l v z h h' z0 a0 c G S Eh Eh' D Nz W Fc Ha|f p ic l v z h h' z0 a0 G S Eh Eh' D Nz Bc Fc Cu|f p ic l p' S Sil|f p ic l a0 st t rest why Ba A Cu Pu Ve Rs Sk Rd|f p ic l a0 why r Fa A Fs Ic|f q l m c0 d e c' w' G Fc Rc Lo A1 N1 A2 Le]; auto.
  - left. unfold base_l, with_stream. cbn [l_W p_out]. rewrite Nat.eqb_refl. apply app_nil_r.
  - unfold base_l. cbn [l_W]. destruct (Nat.eqb_spec (length (p_out p')) (length (p_out p))) as [Q|Q]; [left; apply app_nil_r|]. right.
    assert (X : exists a o t, p_fcur p = Some a /\ p_heap p a = Some o /\ p_out p' = p_out p ++ t /\ (so_ch o = None \/ exists r why, so_ch o = Some (r, why) /\ t = hap_text (p_keep p) why r)).
    { destruct S; flat; try (destruct (Q eq_refl)); [exists a, (Strm_obj rq (Some (r, why))), (hap_text kp why r)|exists a, (Strm_obj rq None), t]; flat; (split; [reflexivity|]); (split; [assumption|]); (split; [reflexivity|]); [right; eauto|left; reflexivity]. }
    destruct X as (a & ob & t & Fa & Ho & Eo & Cc). unfold p_of in *. cbn [s_q q_p] in *. rewrite Fa. eexists a, _, _, t. split; [reflexivity|]. split; [reflexivity|]. split; [exact Eo|]. cbn [ev_at ev_fin]. rewrite Eo. split; [reflexivity|]. rewrite Ho.
    destruct Cc as [Cc|(r & why & Cc & ->)]; rewrite Cc.
    + destruct (nlog_any K Sg kf cp x (Sst K f (HapInterim.Q p ic)) l) as (Nl & _). destruct (Nl R) as (nn & Rn). destruct (owned _ _ _ _ _ _ _ _ Rn) as (_ & _ & T). pose proof (ts_ch _ _ _ T a ob Ho) as Ch. unfold Chan in Ch. rewrite Cc in Ch. destruct (l_fin l a); [destruct Ch|reflexivity].
    + split; [reflexivity|]. split; [|reflexivity]. destruct (Rc0 a (r, why) R) as (m & -> & _); [rewrite Ho; exact Cc|discriminate].
  - right. unfold p_of. cbn [write_l l_W s_q q_p q_ic gave p_out]. eexists a0, _, _, _. split; [exact Fa|]. split; [reflexivity|]. split; [reflexivity|]. cbn [ev_at ev_fin]. rewrite length_app. split; [reflexivity|]. exists why, r. auto.
Qed.
End WRITE.

(** ** The places in the history *)
Section PLACES.
Variables (h : nat -> two_st K) (N : nat).
Hypothesis H : Hist h N.
Local Abbreviation Qst := (HapDemuxSem.quiet_stages K Kq C).
Local Abbreviation Slg t := (slog K Qst kf cap (HapMany.begin K Qst false B) (h_s K (t_e K t)) (lg t)).
Lemma hist_slog i : i <= N -> Slg (h i).
Proof. intros L. pose proof (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp _ (hist_run h N H i L)) as Nl. eapply nlog_any. eexists. exact Nl. Qed.
Theorem final_read i : i <= N -> forall a c, chan (h i) a = Some c -> exists m j, l_fin (lg (h i)) a = Some m /\ j < i /\ Read_at h j a m c /\ Kept h j i a c.
Proof.
  induction i as [|i IH]; intros L a c E; [destruct H as (H0 & _); rewrite H0 in E; discriminate E|]. destruct (step_hap _ _ (proj2 H i ltac:(lia))) as [(E1 & E2)|Ss].
  - rewrite E1 in E. destruct (IH ltac:(lia) a c E) as (m & j & F & Lj & Rd & (K1 & K2)). exists m, j. rewrite E2. split; [exact F|]. split; [lia|]. split; [exact Rd|]. split.
    + intros k Lk. destruct (Nat.eq_dec k (S i)) as [->|Q]; [rewrite E1; exact E|apply K1; lia].
    + intros k Lk. destruct (Nat.eq_dec k i) as [->|Q]; [rewrite E2; auto|apply K2; lia].
  - destruct (channel_step K Qst kf cap _ _ _ _ a c Ss E) as [(Ba & F & z & El & Lz)|(E' & F & Nf)].
    + exists (length (l_R (lg (h i)))), i. split; [exact F|]. split; [lia|]. split; [exists z; pose proof (read_pos _ _ _ _ _ _ _ Ss El) as P; cbn in P; auto 7|]. split; [intros k Lk; assert (k = S i) as -> by lia; exact E|intros; lia].
    + destruct (IH ltac:(lia) a c E') as (m & j & Fm & Lj & Rd & (K1 & K2)). exists m, j. split; [congruence|]. split; [lia|]. split; [exact Rd|]. split.
      * intros k Lk. destruct (Nat.eq_dec k (S i)) as [->|Q]; [exact E|apply K1; lia].
      * intros k Lk. destruct (Nat.eq_dec k i) as [->|Q]; [exact Nf|apply K2; lia].
Qed.
Theorem interim_read i : i <= N -> forall a q why, nth_error (queue (h i) a) q = Some why -> exists m j d, nth_error (l_lab (lg (h i)) a) q = Some m /\ j < i /\ Read1_at h j a m why /\ Queued h j i a why d /\ d i = q.
Proof.
  induction i as [|i IH]; intros L a q why E; [destruct H as (H0 & _); rewrite H0 in E; destruct q; discriminate E|].
  assert (Go : forall q', nth_error (queue (h i) a) q' = Some why -> (forall m, nth_error (l_lab (lg (h i)) a) q' = Some m -> nth_error (l_lab (lg (h (S i))) a) q = Some m) ->
    ((q = q' /\ exists y, queue (h (S i)) a = queue (h i) a ++ y) \/ (q' = S q /\ exists w, queue (h i) a = w :: queue (h (S i)) a)) ->
    exists m j d, nth_error (l_lab (lg (h (S i))) a) q = Some m /\ j < S i /\ Read1_at h j a m why /\ Queued h j (S i) a why d /\ d (S i) = q).
  { intros q' E' Lb Mv. destruct (IH ltac:(lia) a q' why E') as (m & j & d & Lm & Lj & Rd & (D0 & D1 & D2) & Di). exists m, j, (upto d i q). split; [exact (Lb m Lm)|]. split; [lia|]. split; [exact Rd|]. rewrite upto_out. split; [|reflexivity]. split; [rewrite upto_in by lia; exact D0|]. split.
    - intros k Lk. destruct (Nat.eq_dec k (S i)) as [->|Q]; [rewrite upto_out; exact E|rewrite upto_in by lia; apply D1; lia].
    - intros k Lk. rewrite (upto_in d i q k) by lia. destruct (Nat.eq_dec k i) as [->|Q]; [rewrite upto_out, Di; exact Mv|rewrite upto_in by lia; apply D2; lia]. }
  destruct (step_hap _ _ (proj2 H i ltac:(lia))) as [(E1 & E2)|Ss].
  - apply (Go q); [rewrite E1 in E; exact E|rewrite E2; auto|left; split; [reflexivity|]; exists []; rewrite E1; symmetry; apply app_nil_r].
  - pose proof (labels_fit _ _ _ _ _ (hist_slog i ltac:(lia)) a) as Lf. destruct (queue_step _ _ _ _ _ _ a Ss) as [(E1 & E2)|[(E1 & E2)|[(w & z & E1 & E2 & Ba & El & Lz & Pz)|(w & E1 & E2)]]].
    + rewrite E1 in E. destruct q; discriminate E.
    + apply (Go q); [rewrite E1 in E; exact E|rewrite E2; auto|left; split; [reflexivity|]; exists []; rewrite E1; symmetry; apply app_nil_r].
    + pose proof E as E0. rewrite E1 in E. destruct (nth_snoc _ _ _ _ E) as [E'|(Eq & Ew)].
      * apply (Go q); [exact E'|rewrite E2; intros m Em; exact (nth_old _ _ _ _ Em)|left; split; [reflexivity|]; eexists; exact E1].
      * subst w q. exists (length (l_R (lg (h i)))), i, (fun _ => length (queue (h i) a)). split; [rewrite E2, Lf, nth_error_app2, Nat.sub_diag by lia; reflexivity|]. split; [lia|]. split; [exists z; auto 7|]. split; [|reflexivity].
        split; [reflexivity|]. split; [intros k Lk; assert (k = S i) as -> by lia; exact E0|intros; lia].
    + apply (Go (S q)); [rewrite E1; exact E|rewrite E2; intros m Em; destruct (l_lab (lg (h i)) a); [discriminate Em|exact Em]|right; split; [reflexivity|]; eauto].
Qed.
(** Where a recorded write comes from. *)
Definition From_past (i a : nat) (y : ev) (o : option nat) (t : bytes) : Prop :=
  if ev_fin y then match o with
    | Some m => exists j r why, j < i /\ Read_at h j a m (r, why) /\ Kept h j i a (r, why) /\ t = hap_text (p_keep (prog (h i))) why r
    | None => chan (h i) a = None end
  else exists m j why d, o = Some m /\ j < i /\ Read1_at h j a m why /\ Queued h j i a why d /\ d i = 0 /\ t = text100 why.
Theorem written_past i : i <= N -> forall n y o, nth_error (l_W (lg (h i))) n = Some (y, o) -> exists w a t, w < i /\ Wrote_at h w n a y o t /\ From_past w a y o t.
Proof.
  induction i as [|i IH]; intros L n y o E; [destruct H as (H0 & _); rewrite H0 in E; destruct n; discriminate E|].
  assert (Old : nth_error (l_W (lg (h i))) n = Some (y, o) -> exists w a t, w < S i /\ Wrote_at h w n a y o t /\ From_past w a y o t) by (intros E'; destruct (IH ltac:(lia) n y o E') as (w & a & t & Lw & X); exists w, a, t; split; [lia|exact X]).
  destruct (step_hap _ _ (proj2 H i ltac:(lia))) as [(E1 & E2)|Ss]; [rewrite E2 in E; exact (Old E)|].
  destruct (write_step _ _ _ _ _ _ _ (hist_slog i ltac:(lia)) Ss) as [E1|(a & y' & o' & t & Fa & E1 & Eo & Ay & Fr)]; [rewrite E1 in E; exact (Old E)|].
  rewrite E1 in E. destruct (nth_snoc _ _ _ _ E) as [E'|(-> & [= -> ->])]; [exact (Old E')|]. exists i, a, t. split; [lia|]. split; [repeat split; assumption|]. unfold From_past. destruct (ev_fin y').
  - destruct (chan (h i) a) as [(r & why)|] eqn:Ec.
    + destruct Fr as (-> & _ & ->). destruct (final_read i ltac:(lia) a _ Ec) as (m & j & -> & Lj & Rd & Kp). exists j, r, why. auto.
    + subst o'. reflexivity.
  - destruct Fr as (why & r & Ei & -> & ->). destruct (interim_read i ltac:(lia) a 0 why) as (m & j & d & Lm & Lj & Rd & Qd & D0); [rewrite Ei; reflexivity|]. exists m, j, why, d. split; [destruct (l_lab (lg (h i)) a); [discriminate Lm|exact Lm]|]. auto 6.
Qed.
(** There is one step for each event. *)
Lemma logs_on i j : i <= j <= N -> (exists y, l_R (lg (h j)) = l_R (lg (h i)) ++ y) /\ exists y, l_W (lg (h j)) = l_W (lg (h i)) ++ y.
Proof.
  intros (L & Lj). induction L as [|j L IH]; [split; apply prefix_refl|]. destruct (IH ltac:(lia)) as (A1 & A2). destruct (step_hap _ _ (proj2 H j ltac:(lia))) as [(_ & ->)|Ss]; [auto|]. destruct (log_on _ _ _ _ _ _ _ _ Ss) as (B1 & B2). split; eapply prefix_trans; eassumption.
Qed.
Theorem read_once j j' e e' : j < N -> j' < N -> l_R (lg (h (S j))) = l_R (lg (h j)) ++ [e] -> l_R (lg (h (S j'))) = l_R (lg (h j')) ++ [e'] -> length (l_R (lg (h j))) = length (l_R (lg (h j'))) -> j = j'.
Proof.
  assert (G : forall j j' e, j < j' -> j' < N -> l_R (lg (h (S j))) = l_R (lg (h j)) ++ [e] -> length (l_R (lg (h j))) = length (l_R (lg (h j'))) -> False).
  { intros k k' x L L' E Q. destruct (logs_on (S k) k' ltac:(lia)) as ((y & Y) & _). apply (f_equal (@length _)) in Y. rewrite E, !length_app in Y. cbn in Y. lia. }
  intros L L' E E' Q. destruct (Nat.lt_trichotomy j j') as [X|[X|X]]; [|exact X|]; exfalso; [exact (G _ _ _ X L' E Q)|exact (G _ _ _ X L E' (eq_sym Q))].
Qed.
Theorem wrote_once i i' n a a' y y' o o' t t' : i < N -> i' < N -> Wrote_at h i n a y o t -> Wrote_at h i' n a' y' o' t' -> i = i' /\ a = a' /\ y = y' /\ o = o' /\ t = t'.
Proof.
  assert (G : forall i i' a a' y y' o o' t t', i < i' -> i' < N -> Wrote_at h i n a y o t -> Wrote_at h i' n a' y' o' t' -> False).
  { intros k k' b b' x x' q q' u u' L L' (_ & E1 & E2 & _) (_ & F1 & _). destruct (logs_on (S k) k' ltac:(lia)) as (_ & (z & Z)). apply (f_equal (@length _)) in Z. rewrite E2, !length_app in Z. cbn in Z. lia. }
  intros L L' W W'. assert (i = i') as <- by (destruct (Nat.lt_trichotomy i i') as [X|[X|X]]; [|exact X|]; exfalso; eauto).
  destruct W as (A1 & _ & A2 & A3 & _), W' as (B1 & _ & B2 & B3 & _). rewrite A1 in B1. rewrite A2 in B2. rewrite A3 in B3. apply app_inv_head in B2, B3. injection B1 as ->. injection B2 as -> ->. auto.
Qed.
End PLACES.
(** The two statements, for a response that is recorded with a source. *)
Theorem final_past h N n y m : Hist h N -> nth_error (l_W (lg (h N))) n = Some (y, Some m) -> ev_fin y = true ->
  exists i j a r why, j < i < N /\ Read_at h j a m (r, why) /\ Kept h j i a (r, why) /\ Wrote_at h i n a y (Some m) (hap_text (p_keep (prog (h i))) why r).
Proof. intros H E F. destruct (written_past h N H N (le_n N) n y _ E) as (i & a & t & L & W & P). unfold From_past in P. rewrite F in P. destruct P as (j & r & why & Lj & Rd & Kp & ->). exists i, j, a, r, why. auto. Qed.
Theorem interim_past h N n y o : Hist h N -> nth_error (l_W (lg (h N))) n = Some (y, o) -> ev_fin y = false ->
  exists m i j a why d, o = Some m /\ j < i < N /\ Read1_at h j a m why /\ Queued h j i a why d /\ d i = 0 /\ Wrote_at h i n a y (Some m) (text100 why).
Proof. intros H E F. destruct (written_past h N H N (le_n N) n y _ E) as (i & a & t & L & W & P). unfold From_past in P. rewrite F in P. destruct P as (m & j & why & d & -> & Lj & Rd & Kp & D0 & ->). exists m, i, j, a, why, d. auto 7. Qed.
End PAST.
