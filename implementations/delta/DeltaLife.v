(** * IV-XI, IV937 (file DeltaLife): who announces the end is the last

    HF-X ends a connection behind a message that says so.  In the programs
    of IV-X this is a fact about their states, in three places:

    - [shut_last]: a final response that HAProxy wrote to the client with
      "connection: close" is the last thing that it wrote there;
    - [ngx_last]: a final response of nginx without keep-alive is its last
      event, once no response is ahead of its request's body;
    - [open_before]: a request that HAProxy wrote to nginx with another one
      behind it persists.

    These are lemmas about the implementation part of the delta.  They use
    no verdict of IV-X.  No axiom. *)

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
From IVLife Require HapKeep HccClose HapBackConn.
From IVLife Require Import HapOutput.
From FvHttp Require HapReqLine ReqFwd HFPersist.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** From HAProxy to the client *)
Local Ltac flat := cbn [p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out so_ch so_req] in *.
(** The mode is "close" and the response is out, or the connection is at its
    end: nothing is written from here on. *)
Definition Shut (p : pst) : Prop := p_fsent p = true /\ p_keep p = false /\ p_fcur p <> None \/ p_fend p = true /\ p_fcur p = None.
Section Hap.
Variables (K : Type) (Sg : HapInc.istages K) (kf : K -> N) (cap : nat).
Lemma step_shut p p' : pstep true K (noreq K Sg) p p' -> Shut p -> Shut p' /\ p_out p' = p_out p.
Proof. intros S H. unfold Shut in *. destruct S; flat; try (split; [exact H|reflexivity]); destruct H as [(A & B & D)|(A & B)]; try congruence; split; auto; right; auto. Qed.
Lemma step_put p p' : pstep true K (noreq K Sg) p p' -> p_out p' = p_out p \/ exists a o t, p_fcur p = Some a /\ p_heap p a = Some o /\ p_out p' = p_out p ++ t /\ t <> [] /\
  (so_ch o = None \/ exists r why, so_ch o = Some (r, why) /\ Out_ok r /\ t = hap_text (p_keep p) why r /\ (p_keep p = true \/ Shut p')).
Proof.
  intros S. destruct S; flat; auto; right.
  - exists a, (Strm_obj rq (Some (r, why))), (hap_text kp why r). split; [reflexivity|]. split; [exact H|]. split; [reflexivity|]. split; [discriminate|]. right. exists r, why. do 3 (split; [reflexivity || assumption|]). destruct kp; [left; reflexivity|right; left; flat]. repeat split. discriminate.
  - exists a, (Strm_obj rq None), t. do 4 (split; [reflexivity || assumption|]). left. reflexivity.
Qed.
(** Behind such a response the connection goes on: it is response [m] of
    nginx, written with the mode at keep-alive. *)
Definition Said_open (p : pst) (R : list ev) (x : ev) (m : nat) : Prop := exists r why, Read_as p R m r /\ Reason_is p R m why /\ at_place (p_out p) (ev_at x) = hap_text true why r.
Definition Kinds (p : pst) (R : list ev) (lW : list wev) : Prop := forall k x m, nth_error lW k = Some (x, Some m) -> ev_fin x = true -> Said_open p R x m \/ Shut p /\ S k = length lW.
Local Abbreviation Nlog x := (nlog K Sg kf cap x).
Lemma step_keeps x s l s' l' n : Nlog x s l n -> sstep K Sg kf cap s l s' l' -> exists z Rx, p_in (p_of K s') = p_in (p_of K s) ++ z /\ l_R l' = l_R l ++ Rx /\ Kept_log (p_of K s) (p_of K s').
Proof.
  intros Nl St. pose proof (owned _ _ _ _ _ _ _ _ Nl) as Ow.
  destruct St as [f q l v y S E|f p ic l a kp G W Fc Fe Ha Md|f p ic l v y h h' z a ch G S Eh Eh' D Nz W Fc Ha|f p ic l v y h h' z a G S Eh Eh' D Nz Bc Fc Cu|f p ic l p' S Sil|f p ic l a st t rest why Ba A Cu Pu Ve Rs Sk Rd|f p ic l a why r Fa A Fs Ic|f q l m c d e c' w' G Fc Rc Lo A1 N1 A2 Le];
    unfold p_of in *; cbn [s_f s_q q_p] in *; try (exists [], []; rewrite !app_nil_r; repeat split; apply HapNums.kept_refl; reflexivity).
  - exists [], []. unfold base_l. cbn [l_R]. unfold p', with_stream. flat. rewrite Nat.eqb_refl, !app_nil_r. repeat split. apply HapNums.kept_refl. reflexivity.
  - exists [], []. rewrite !app_nil_r. do 2 (split; [reflexivity|]). destruct Ow as (P & _). unfold p_of in P. cbn [s_f s_q q_p] in P. exact (proj2 (ptr_more K f p n _ _ v y h h' z a P G Eh Eh' (ds_meth K Sg cap _ _ _ _ _ _ S Eh Eh' D Nz) Bc Fc)).
  - pose proof (HapNums.log_kept K Sg p p' S) as Lg. destruct (HapInterim.kind K _ p p' S) as [_ _ (z & Ki) _|a o o' t _ _ _ _ _ _ _ _ Ki _ _ _|a o o' t _ _ _ _ _ _ _ _ _ _ Ki _].
    + exists z. eexists. split; [exact Ki|]. split; [reflexivity|exact Lg].
    + exists []. eexists. rewrite app_nil_r. split; [exact Ki|]. split; [reflexivity|exact Lg].
    + exists []. eexists. rewrite app_nil_r. split; [exact Ki|]. split; [reflexivity|exact Lg].
  - exists [], [Ev (now_up p) false (p_pos p, p_pos p + length t)]. rewrite app_nil_r. repeat split. apply HapNums.kept_refl. reflexivity.
Qed.
Theorem shut_last x s l n : Nlog x s l n -> Kinds (p_of K s) (l_R l) (l_W l).
Proof.
  induction 1 as [|s l n s' l' R IH S]; [intros [|k] x1 s1 E; discriminate E|]. destruct (step_keeps _ _ _ _ _ _ R S) as (z & Rx & Ei & Er & Lg). destruct (owned _ _ _ _ _ _ _ _ R) as (_ & _ & T). pose proof (told _ _ _ _ _ _ _ _ R) as D.
  pose proof (ts_runW _ _ _ T) as Rw. pose proof (ts_runR _ _ _ T) as Rr. pose proof (ts_pos _ _ _ T) as Lp. set (p := p_of K s) in *. set (p' := p_of K s') in *.
  assert (Old : forall t k x1 m, p_out p' = p_out p ++ t -> nth_error (l_W l) k = Some (x1, Some m) -> Said_open p (l_R l) x1 m -> Said_open p' (l_R l') x1 m).
  { intros t k x1 m Eo E (r & why & A & W & Tx). exists r, why. rewrite Er. split; [exact (HapNums.as_more p p' _ Rx z Rr Lp Ei Lg m r A)|]. split; [exact (reason_more p p' _ Rx z m why Rr Lp Ei W)|]. rewrite Eo, place_app; [exact Tx|].
    pose proof (run_le _ _ _ Rw (ev_at x1) (in_map ev_at _ _ (in_map fst _ _ (nth_error_In _ _ E)))). lia. }
  assert (Same : p_out p' = p_out p -> l_W l' = l_W l -> (Shut p -> Shut p') -> Kinds p' (l_R l') (l_W l')).
  { intros Eo Ew Sh k x1 m E F. rewrite Ew in *. destruct (IH k x1 m E F) as [A|(A & B)]; [left; exact (Old [] k x1 m ltac:(rewrite app_nil_r; exact Eo) E A)|right; auto]. }
  (* one more event, behind the old ones *)
  assert (More : forall y t, p_out p' = p_out p ++ t -> l_W l' = l_W l ++ [y] -> ~ Shut p -> (forall x1 m, y = (x1, Some m) -> ev_fin x1 = true -> Said_open p' (l_R l') x1 m \/ Shut p') -> Kinds p' (l_R l') (l_W l')).
  { intros y t Eo Ew Ns Hy k x1 m E F. rewrite Ew in *. destruct (nth_snoc _ _ _ _ E) as [E'|(-> & Ey)].
    - destruct (IH k x1 m E' F) as [A|(A & _)]; [left; exact (Old t k x1 m Eo E' A)|destruct (Ns A)].
    - destruct (Hy x1 m (eq_sym Ey) F) as [A|A]; auto. right. split; [exact A|]. rewrite length_app, Nat.add_1_r. reflexivity. }
  destruct S; unfold p_of in p, p'; cbn [s_q q_p] in p, p'; subst p p'.
  - apply Same; auto.
  - apply Same; [reflexivity|unfold base_l, with_stream; cbn [l_W p_out]; rewrite Nat.eqb_refl, app_nil_r; reflexivity|]. unfold Shut, with_stream. flat. intros [(_ & _ & X)|(X & _)]; congruence.
  - apply Same; [reflexivity|reflexivity|unfold Shut, with_heap; flat; auto].
  - apply Same; [reflexivity|reflexivity|unfold Shut, with_heap; flat; auto].
  - destruct (step_put _ _ H) as [Eo|(a & o & t & Fa & Ho & Eo & Nt & Cc)].
    + apply Same; [exact Eo|unfold base_l; cbn [l_W]; rewrite Eo, Nat.eqb_refl, app_nil_r; reflexivity|]. intros Sh. exact (proj1 (step_shut _ _ H Sh)).
    + assert (Ln : (length (p_out p'0) =? length (p_out p0)) = false) by (apply Nat.eqb_neq; rewrite Eo, length_app; destruct t; [congruence|cbn; lia]).
      eapply (More _ t Eo); [unfold base_l; cbn [l_W]; rewrite Ln, Fa; reflexivity| |].
      * intros Sh. destruct (step_shut _ _ H Sh) as (_ & X). rewrite Eo in X. apply (f_equal (@length _)) in X. rewrite length_app in X. destruct t; [congruence|cbn in X; lia].
      * intros x1 m E _. injection E as <- E. pose proof (ts_ch _ _ _ T a o Ho) as Ch. pose proof (td_ch _ _ D a o Ho) as Cw. unfold Chan, ChanW in Ch, Cw. rewrite E in Ch, Cw. destruct Cc as [Cc|(r & why & Cc & O & -> & Dd)]; rewrite Cc in Ch, Cw; [destruct Ch|].
        destruct Dd as [Dd|Dd]; [|auto]. left. exists r, why. rewrite Er. split; [exact (HapNums.as_more _ _ _ Rx z Rr Lp Ei Lg m r Ch)|]. split; [exact (reason_more _ _ _ Rx z m why Rr Lp Ei Cw)|].
        rewrite Dd in Eo. cbn [ev_at]. rewrite Eo, length_app. apply at_new.
  - apply Same; [reflexivity|reflexivity|unfold Shut, took; flat; auto].
  - eapply (More _ (text100 why)); [reflexivity|reflexivity|unfold Shut; intros [(X & _)|(_ & X)]; congruence|]. intros x1 s1 E F. injection E as <- _. discriminate F.
  - apply Same; auto.
Qed.
End Hap.

(** ** From nginx to HAProxy *)
Section Ngx.
Variables (C : Q.conf) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Theorem ngx_last i E : elog C V Call Disp PCall KR IR BR CR K0 Expects i E -> (forall x, In x E -> t_no x < length (j_lives (i_j i))) ->
  forall m x, nth_error E m = Some x -> t_fin x = true -> exists l d r, nth_error (j_lives (i_j i)) (t_no x) = Some l /\ NgxJoint.Held (l_end l) d /\ nresp_ok r /\ t_txt x = ngx_text (req_method d) r /\ (nr_keep r = false -> S m = length E).
Proof.
  intros R Lo m x N F. assert (Ea : NgxEarly.early (i_j i) = false).
  { pose proof (beside_inv C V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as X. unfold EInv in X. destruct (NgxEarly.early (i_j i)); [|reflexivity]. destruct X as (o & j' & w' & E' & m0 & r & u & B). exfalso.
    pose proof (Lo (Tev (length (j_lives (i_j i))) true (ngx_text m0 r))) as Q. rewrite (bh_ev _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B) in Q. specialize (Q ltac:(apply in_or_app; right; left; reflexivity)). cbn [t_no] in Q. lia. }
  pose proof (settled C V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R Ea) as Kl. destruct (brought _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ Kl) as (j' & L & Sm).
  pose proof (good _ _ _ _ _ _ _ _ _ _ _ _ L) as G. cbn [i_j i_wire i_test] in G. destruct (gd_ans _ _ _ _ G m x N F) as (b & An & Q). pose proof An as (l & d & r & El & H & Ok & Tx & <-). destruct (nth_some (j_lives (i_j i)) (t_no x) (Lo x (nth_error_In _ _ N))) as (l0 & E0). exists l0.
  destruct (forall2_fwd _ _ _ (sm_lives _ _ Sm) (t_no x) l0 E0) as (l1 & E1 & (_ & Le & _)). rewrite El in E1. injection E1 as <-. exists d, r. split; [exact E0|]. split; [rewrite <- Le; exact H|]. split; [exact Ok|]. split; [exact Tx|]. intros X. exact (proj1 (Q X)).
Qed.
End Ngx.

(** ** From HAProxy to nginx *)
Lemma octets_same o a c a' c' : ReqOctets strict o a c -> ReqOctets strict o a' c' -> req_trailers a = [] -> a' = a.
Proof.
  intros (_ & R1) (_ & R2) Tn. destruct (Ambiguity.req_unique _ _ _ _ _ _ _ _ _ (R1 []) (R2 [])) as ((M & T & Ve & _ & Bo & Tr) & _). rewrite Tn in Tr. assert (Ta : req_trailers a' = []) by (inversion Tr; reflexivity).
  assert (Fe : req_fields a' = req_fields a) by (specialize (R1 []); specialize (R2 []); inversion R1; inversion R2; subst; cbn [req_fields]; eapply HFExact.head_exact; eassumption).
  destruct a, a'. cbn in *. congruence.
Qed.
Section Open.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Local Abbreviation Q := (HapDemuxSem.quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (qs : list request) (B : HapOct.octs) (s : sst K) (l : lst) (z v : bytes).
Hypotheses (Pq : Forall HapMany.Plain qs) (LB : length B <= cap) (R : slog K Q kf cap (HapMany.begin K Q false B) s l).
Local Abbreviation f := (s_f K s).
Local Abbreviation w := (cur K f).
Local Abbreviation log := (HB.b_log (p_back (p_of K s))).
Hypotheses (Wr : had K B s ++ z = xs (map ser qs) ++ v) (Lq : nreq K f < length qs).
Hypotheses (Fl : FlagsSeen K qs s) (Live : HapDemux.d_stat K w = HapDemux.DGo \/ HapDemux.d_stat K w = HapDemux.DBlk).
Theorem open_before n k g : nlog K Q kf cap (HapMany.begin K Q false B) s l n -> At_hand K s -> nth_error log k = Some g -> hx_eom (snd g) = true -> S k < length log ->
  exists a, ReqOctets strict (HC.text g) a false /\ HFPersist.ReqPersists false a /\ ser_ok a = true.
Proof.
  intros Nl Ah E Em Lk. destruct (beside_whole K Kok Kq C kf OK QOK IO HR cap Hcap qs B s l z v Pq LB R Wr Lq Fl Live Ah) as (e & q0 & ls & hs & Q1 & _ & _ & Lg & Gd & _).
  assert (E' : nth_error (HB.b_log (p_back (q_p q0))) k = Some g).
  { destruct (forall2_fwd _ _ _ Lg k g E) as (g' & E' & F1 & [F2|(X & _)]); [|congruence]. rewrite E'. f_equal. destruct g, g'. cbn in *. congruence. }
  destruct (whole_log K e q0 ls Gd Q1) as (_ & T & _). destruct (back_run K e q0 ls Q1) as (es & Br).
  pose proof (HapKeep.reused_open es _ k g Br T E' ltac:(rewrite <- (Forall2_length Lg); exact Lk)) as Op. rewrite Forall_forall in T. specialize (T g (nth_error_In _ _ E')).
  destruct (forwarded _ _ _ _ _ _ _ _ Nl) as (_ & _ & Fw). destruct (Fw k g E) as (i & _ & _ & w0 & Ew & So). destruct (so_some K w0 _ So) as (lin & El & Cs). destruct g as [p h]. cbn [snd] in *.
  destruct Cs as [(_ & Hh & _)|(Sd & Dh)]; [rewrite Hh in Em; discriminate Em|].
  destruct (seen_held K Kok Kq C kf OK QOK IO HR cap Hcap qs B s l z v Pq LB R Wr Lq Fl Live i w0 Ew Sd) as (q & lin0 & Eq & H & Dt & Fq). rewrite (he_line _ _ _ _ H) in El. injection El as <-. unfold rec_now in Dh.
  pose proof Pq as Pq1. rewrite Forall_forall in Pq1. destruct (Pq1 q (nth_error_In _ _ Eq)) as (Ok & Nc & NT). set (c := HRec lin0 (HapDemux.d_hdrs K w0) (HapDemux.d_flags K w0) (HapDemux.d_body K w0) (HapDemux.d_data K w0)) in *.
  destruct (held_good _ _ _ _ Ok H Fq (HapDemux.d_data K w0)) as (G & Sn & Kp). fold c in G, Sn. destruct (HapOutput.w_request p _ _ G Sn Dh) as (Oa & o & HW & _ & Rd).
  pose proof (HapKeep.persists_open p c G (HapKeep.open_closes p c h Dh T Op)) as Ps. exists (fwd_request p c). split; [|split; [exact Ps|exact Oa]]. unfold HC.text. cbn [fst snd]. rewrite HW.
  assert (Pr : persistent 1 (req_fields (fwd_request p c)) = true) by exact (proj1 (proj1 (HFPersist.persists_iff _ _ _ _) Ps)). rewrite Pr in Rd. exact (HapForward.octets_all _ _ _ Rd).
Qed.
End Open.
