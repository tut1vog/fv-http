(** * IV1078 (file DeltaMixJoint): HAProxy with responses under way and
      refusals, and nginx, on one connection

    [mix_proxy] is [DeltaSeqJoint.seq_proxy] with the steps of [DeltaMixHap].
    What the client is given has the response under way, and HAProxy's own
    response, behind the octets of before.

    - [mix_seq]: a run of it is a run of [DeltaSeqJoint] ([low]), with what
      the client was given last beside it ([Tail_ok]).  So all that was shown
      of that run holds here: nothing of it is shown again;
    - [open_here]: the head that HAProxy passes on is that of the response of
      nginx that is next ([Of_ngx]): the one with the number of the read that
      is to come, for the request at hand, and its length is the length that
      nginx wrote;
    - [mix_ngx]: so it is in each state of a run.
    No axiom. *)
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
From IVDelta Require Import DeltaCover DeltaWhose DeltaDuo DeltaJoint DeltaFact DeltaLaid DeltaTable DeltaPend DeltaPendTab DeltaRespText DeltaRespPart.
From IVDelta Require Import DeltaAnySpans DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkRead DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqNow DeltaSeqHead DeltaSeqNgx DeltaSeqRead DeltaSeqJoint DeltaSeqAns DeltaSeqCut DeltaRespText DeltaRespPart.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := (map (@length byte)).
Local Abbreviation texts := NgxFacts.texts.


From DMJoint Require Import RespAgree.
From IVLife Require RplyLook.
From IVDelta Require Import DeltaMixHap DeltaMixRead DeltaRespText DeltaRespPart.
Local Open Scope nat_scope.

(** The response under way is the one of nginx with that number. *)
(** With a length: it is the length that nginx wrote.  In chunks: nginx wrote
    it in chunks. *)
Definition Of_text (n : now) (t : bytes) : Prop := match n_c n with
  | None => exists b, oh_bound (n_h n) = BLen b /\ oh_len (n_h n) + b = length t
  | Some _ => exists r o, O.resp_ok r /\ Chk_resp (n_m n) r o /\ t = ngx_chk r o end.
Record Of_ngx (E : list D.out_ev) (n : now) : Prop := mkOfNgx {
  of_ev : exists ev, nth_error E (n_rd n) = Some ev /\ D.e_final ev = true /\ D.e_no ev = n_no n /\ Of_text n (D.e_text ev);
  of_at : n_at n = upto E (n_rd n) }.
Lemma of_more E x n : Of_ngx E n -> Of_ngx (E ++ x) n.
Proof. intros [(ev & A1 & A2) A3]. assert (L : n_rd n < length E) by (apply nth_error_Some; congruence). split; [exists ev; split; [rewrite nth_error_app1 by exact L; exact A1|exact A2]|rewrite upto_more by lia; exact A3]. Qed.

Section JOINT.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KA : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KA.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Local Abbreviation cd := (ocd V Call Disp PCall KA IR BR CR K0 Expects).
Variables (Cl : bytes -> bytes -> bytes -> Prop) (B : octs).
Hypothesis LB : length B <= cap.
Local Abbreviation SeqP := (seq_proxy K Kq C kf cap B).
Local Abbreviation J := (Compose.joint SeqP (sq_origin cd)).
Local Abbreviation Run := (jo_run SeqP (sq_origin cd) Cl B).
Local Abbreviation Step := (jo_step SeqP (sq_origin cd) Cl).
Local Abbreviation px := (@jo_px SeqP (sq_origin cd)).
Local Abbreviation ng := (@jo_or SeqP (sq_origin cd)).
Local Abbreviation nt := (@jo_net SeqP (sq_origin cd)).
Local Abbreviation hp j := (h_p (hx_b K (px j))).
Local Abbreviation hg j := (h_log (hx_b K (px j))).
Local Abbreviation bk j := (p_back (hp j)).
Local Abbreviation asks j := (hx_t K (px j)).

Local Abbreviation rds x := (g_rd (h_log (hx_b K x))).
Local Abbreviation There := (There V Call Disp PCall KA K0).
Local Abbreviation Word := (Word V Call Disp PCall KA K0).
(** The octets that wait in HAProxy begin where nginx began the text that is
    next, and it is the one for the request at hand. *)
Theorem next_here j a m : Run j -> Ready (hp j) a m -> waits_in (hp j) <> [] -> exists ev z u, nth_error (D.s_resp (ng j)) (length (rds (px j))) = Some ev /\ D.e_no ev = no_msg (bk j) /\
  p_pos (hp j) = upto (D.s_resp (ng j)) (length (rds (px j))) /\ waits_in (hp j) ++ z = D.e_text ev ++ u /\
  if D.e_final ev then exists r, O.resp_ok r /\ Wtext m r (D.e_text ev) /\ m <> s_CONNECT /\ There (ng j) (no_msg (bk j)) /\ Word (ng j) (no_msg (bk j)) m else D.e_text ev = D.s100.
Proof.
  intros R [U1 (sv & U2 & U3 & U4) U5 _ _] Nw. destruct (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B j R) as (R1 & R2). pose proof (cnt_run K Kq C kf cap Cl B LB _ R1) as Cn.
  destruct (run_order K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB j R) as (_ & _ & (zw & Ew)). pose proof (sq_text _ _ R2) as Bt. change (texts (D.s_resp (ng j)) = D.s_wire (ng j) ++ NgxFacts.waits (ng j)) in Bt.
  pose proof (nums_run _ _ R2) as Nu. pose proof (shaped V Call Disp PCall KA IR BR CR K0 Expects IRm BRm BRi CRm _ R2) as Shp. rewrite Forall_forall in Shp.
  pose proof (answers K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB j R) as An.
  set (E := D.s_resp (ng j)) in *. set (k := length (rds (px j))) in *. pose proof (an_pos _ _ _ An) as Ps. fold k in Ps. pose proof (cn_in _ _ Cn) as Lp.
  assert (Sx : texts E = p_in (hp j) ++ (zw ++ NgxFacts.waits (ng j))) by (rewrite Bt, Ew, <- app_assoc; reflexivity).
  assert (Sy : texts (skipn k E) = waits_in (hp j) ++ (zw ++ NgxFacts.waits (ng j))).
  { unfold waits_in. pose proof (f_equal (skipn (p_pos (hp j))) Sx) as X. rewrite skipn_app, (proj2 (Nat.sub_0_le _ _) Lp) in X. cbn [skipn] in X. rewrite <- X, Ps. unfold upto. rewrite <- (firstn_skipn k E) at 3. change NgxFacts.texts with texts. rewrite NgxFacts.texts_app, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  destruct (nth_error E k) as [ev|] eqn:Ev.
  2: { exfalso. apply nth_error_None in Ev. rewrite skipn_all2 in Sy by exact Ev. symmetry in Sy. apply app_eq_nil in Sy as (Sy & _). exact (Nw Sy). }
  assert (Tx : texts (skipn k E) = D.e_text ev ++ texts (skipn (Datatypes.S k) E)).
  { pose proof (texts_at E k ev Ev) as X. rewrite <- (firstn_skipn k E) in X at 1. rewrite NgxFacts.texts_app in X. exact (app_inv_head _ _ _ X). }
  assert (No : D.e_no ev = fins (rds (px j))) by (rewrite (nu_ev _ Nu _ _ Ev); symmetry; exact (fins_same cap B LB _ _ _ An)).
  assert (Nm : fins (rds (px j)) = no_msg (bk j)) by (unfold no_msg; rewrite <- (cn_open _ _ Cn U1) by congruence; reflexivity).
  destruct (Shp ev (nth_error_In _ _ Ev)) as (Th & Sh). exists ev, (zw ++ NgxFacts.waits (ng j)), (texts (skipn (Datatypes.S k) E)). split; [reflexivity|]. split; [congruence|]. split; [exact Ps|]. split; [rewrite <- Sy; exact Tx|].
  destruct (D.e_final ev) eqn:Fv; [|exact Sh]. destruct Sh as (m' & r & Ok & Wt & Wd). rewrite No, Nm in Wd, Th.
  destruct (word_meth K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB j sv m' R U2 U3 Wd) as (-> & Nc). rewrite U4 in *. exists r. auto 8.
Qed.
Theorem open_here j a m h : Run j -> Ready (hp j) a m -> opens m (waits_in (hp j)) = Some h -> exists ev b, nth_error (D.s_resp (ng j)) (length (rds (px j))) = Some ev /\ D.e_final ev = true /\ D.e_no ev = no_msg (bk j) /\
  p_pos (hp j) = upto (D.s_resp (ng j)) (length (rds (px j))) /\ oh_bound h = BLen b /\ oh_len h + b = length (D.e_text ev).
Proof.
  intros R Rd Oh. assert (Nw : waits_in (hp j) <> []) by (intros Q; destruct (opens_more _ _ _ [] Oh) as (_ & Lh & _); rewrite Q in Lh; cbn in Lh; lia).
  destruct (next_here j a m R Rd Nw) as (ev & z & u & X1 & X2 & X3 & X4 & X5). destruct (opens_more _ _ _ z Oh) as (Oh' & _). rewrite X4 in Oh'. destruct (D.e_final ev) eqn:Fv; [|rewrite X5, opens_100 in Oh'; discriminate Oh'].
  destruct X5 as (r & Ok & [Le Et|o Kr Et] & Nc & _); [|exfalso; rewrite Et in Oh'; exact (opens_chk _ _ _ _ _ Ok Kr Oh')].
  rewrite Et in Oh'. destruct (opens_text _ _ _ _ Ok Le Nc Oh') as (Q1 & Q2). exists ev, (length (O.resp_body m r)). rewrite Et. auto 8.
Qed.
Theorem open_chunked j a m h : Run j -> Ready (hp j) a m -> copens m (waits_in (hp j)) = Some h -> exists ev r o, nth_error (D.s_resp (ng j)) (length (rds (px j))) = Some ev /\ D.e_final ev = true /\ D.e_no ev = no_msg (bk j) /\
  p_pos (hp j) = upto (D.s_resp (ng j)) (length (rds (px j))) /\ O.resp_ok r /\ Chk_resp m r o /\ D.e_text ev = ngx_chk r o.
Proof.
  intros R Rd Oh. assert (Nw : waits_in (hp j) <> []) by (intros Q; destruct (copens_more _ _ _ [] Oh) as (_ & Lh & _); rewrite Q in Lh; cbn in Lh; lia).
  destruct (next_here j a m R Rd Nw) as (ev & z & u & X1 & X2 & X3 & X4 & X5). destruct (copens_more _ _ _ z Oh) as (Oh' & _). rewrite X4 in Oh'. destruct (D.e_final ev) eqn:Fv; [|rewrite X5, copens_100 in Oh'; discriminate Oh'].
  destruct X5 as (r & Ok & [Le Et|o Kr Et] & _); [exfalso; rewrite Et in Oh'; exact (copens_len _ _ _ _ Ok Le Oh')|]. exists ev, r, o. auto 8.
Qed.
(** Later too: what stands from there on is that text, then what is next. *)
Lemma there_at j k ev : Run j -> nth_error (D.s_resp (ng j)) k = Some ev -> upto (D.s_resp (ng j)) k <= length (p_in (hp j)) -> exists z u, skipn (upto (D.s_resp (ng j)) k) (p_in (hp j)) ++ z = D.e_text ev ++ u.
Proof.
  intros R Ev La. destruct (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B j R) as (_ & R2). destruct (run_order K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB j R) as (_ & _ & (zw & Ew)). pose proof (sq_text _ _ R2) as Bt. rewrite Ew, <- app_assoc in Bt.
  exists (zw ++ NgxFacts.waits (ng j)), (texts (skipn (S k) (D.s_resp (ng j)))). rewrite <- RplyLook.skipn_less by exact La. transitivity (skipn (upto (D.s_resp (ng j)) k) (texts (D.s_resp (ng j)))); [f_equal; symmetry; exact Bt|].
  unfold upto. etransitivity; [apply f_equal; exact (texts_at _ _ _ Ev)|]. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.
End JOINT.

(** ** The two programs together *)
Section MIX.

Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KA : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KA.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Local Abbreviation cd := (ocd V Call Disp PCall KA IR BR CR K0 Expects).
Variables (Cl : bytes -> bytes -> bytes -> Prop) (B : octs).
Hypothesis LB : length B <= cap.
Local Abbreviation Fx := (fx K).
Definition mix_proxy : proxy := Proxy Fx (fun f => f = FX K (HX K (start K Q B) None []) TNone) (fun f f' => fxstep K Q kf cap f f' /\ In_dom K (fx_x K f'))
  (Port (fun f c => starts (c_had (h_c (hx_b K (fx_x K f)))) c) (fx_out K)) (Port (fun f c => starts (p_in (h_p (hx_b K (fx_x K f)))) c) (fun f => h_sent K (hx_b K (fx_x K f)))).
Local Abbreviation SeqP := (seq_proxy K Kq C kf cap B).
Definition Any_client : bytes -> bytes -> bytes -> Prop := fun _ _ _ => Logic.True.
Local Abbreviation Jm := (Compose.joint mix_proxy (sq_origin cd)).
Local Abbreviation RunM := (jo_run mix_proxy (sq_origin cd) Cl B).
Local Abbreviation RunS := (jo_run SeqP (sq_origin cd) Any_client B).
Local Abbreviation StepS := (jo_step SeqP (sq_origin cd) Any_client).
Local Abbreviation StepM := (jo_step mix_proxy (sq_origin cd) Cl).
Local Abbreviation pm := (@jo_px mix_proxy (sq_origin cd)).
Local Abbreviation ngm := (@jo_or mix_proxy (sq_origin cd)).
(** The run of before that is in it. *)
Definition low (j : Jm) : Compose.joint SeqP (sq_origin cd) := @Compose.Joint SeqP (sq_origin cd) (jo_client j) (fx_x K (pm j)) (jo_net j) (ngm j).
Definition low_up (j j' : Compose.joint SeqP (sq_origin cd)) : Prop := j' = j \/ StepS j j' \/ exists j1, StepS j j1 /\ StepS j1 j'.
Lemma tail_on f f' : fxstep K Q kf cap f f' -> Tail_ok K f -> seq_run K Kq C kf cap B (fx_x K f) -> Tail_ok K f'.
Proof.
  intros S T R. destruct S; unfold Tail_ok in *; cbn [fx_tail fx_x] in *; auto.
  - (* the head *) destruct (H : Ready _ _ _) as [U1 (sv & U2 & U3 & U4) U5 (U6 & U7 & U8) (s & U9 & U10 & U11)]. pose proof (cnt_run K Kq C kf cap Cl B LB _ R) as Cn. pose proof (pair_seq K Kq C kf cap B _ R) as Pa. pose proof (cn_in _ _ Cn) as Lp.
    destruct (opens_more _ _ _ [] H0) as (_ & Lh & _). destruct (HapFacts.pa_up _ _ Pa _ U5) as (s1 & X1 & _ & X2). destruct (HapFacts.pa_down _ _ Pa _ U6) as (s2 & Y1 & Y2). assert (s1 = s) as -> by congruence. assert (s2 = s) as -> by congruence.
    split; cbn [n_at n_m n_h n_k n_t n_ka n_no n_for n_up n_a n_rd].
    + exact Lp.
    + split; cbn [n_m n_h n_k n_t n_ka]; [exact H0|destruct H1 as (b & Eb & _); split; [lia|rewrite Eb; lia]|reflexivity|exact H1].
    + rewrite X2, <- Y2. reflexivity.
    + intros _. auto 8.
    + discriminate.
  - (* the head of one in chunks *) destruct (H : Ready _ _ _) as [U1 (sv & U2 & U3 & U4) U5 (U6 & U7 & U8) (s & U9 & U10 & U11)]. pose proof (cnt_run K Kq C kf cap Cl B LB _ R) as Cn. pose proof (pair_seq K Kq C kf cap B _ R) as Pa. pose proof (cn_in _ _ Cn) as Lp.
    destruct (HapFacts.pa_up _ _ Pa _ U5) as (s1 & X1 & _ & X2). destruct (HapFacts.pa_down _ _ Pa _ U6) as (s2 & Y1 & Y2). assert (s1 = s) as -> by congruence. assert (s2 = s) as -> by congruence.
    split; cbn [n_at n_m n_h n_k n_t n_ka n_no n_for n_up n_a n_rd].
    + exact Lp.
    + split; cbn [n_m n_h n_k n_t n_ka cp_d cp_r cp_o cp_w cp_q]; [exact H0|exact H1|exists [], (content h (waits_in (h_p (hx_b K x)))); split; [reflexivity|split; [reflexivity|constructor]]|constructor|exists []; reflexivity|discriminate|symmetry; apply app_nil_r].
    + rewrite X2, <- Y2. reflexivity.
    + intros _. auto 8.
    + discriminate.
  - (* more *) destruct T as [A1 A2 A6 A7 A8]. destruct (A7 H) as (B1 & B2 & B3). unfold given, waits_in in *. unfold Got_ok in A2. rewrite H0 in A2. destruct A2 as [G1 G2 G3 G4]. split; cbn [n_at n_m n_h n_k n_t n_ka n_no n_for n_up n_a n_rd]; auto. unfold Got_ok. cbn [n_c]. rewrite H0. split; cbn [n_m n_h n_k n_t n_ka]; auto; rewrite B2; auto.
  - (* a piece was read *) destruct T as [A1 A2 A6 A7 A8]. destruct (A7 H) as (B1 & B2 & B3). split; auto. unfold waits_in in *. rewrite <- B2 in *. exact (got_took _ _ _ _ _ _ _ H0 A2 H1 H2).
  - (* a piece was written *) destruct T as [A1 A2 A6 A7 A8]. split; auto. exact (got_gave _ _ _ _ _ _ H0 A2 H1 H2 H3).
  - (* the others *) apply (now_later K Q kf cap _ _ _ H0 T); [right; auto|congruence].
  - (* the end of the client's side *) exact (stop_later K Q kf cap _ _ _ H0 T H1).
  - (* and after it *) apply (now_later K Q kf cap _ _ _ H0 T); [auto|]. intros _. exact (proj2 (out_stop K Kq C kf cap B LB _ _ R H0 (nk_up _ _ _ T H))).
  - destruct T as (Ne & F). split; [exact Ne|exact (proj2 (out_stop K Kq C kf cap B LB _ _ R H F))].
Qed.
Theorem low_step j j' : StepM j j' -> Tail_ok K (pm j) -> In_dom K (fx_x K (pm j)) -> low_up (low j) (low j').
Proof.
  intros S T Dm. unfold low_up, low. destruct S as [c p r o x H|c p r o p' (H & Dm') H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_client jo_px jo_net jo_or] in *.
  - right. left. apply JoClient. exact Logic.I.
  - destruct (fx_two K Q kf cap _ _ H T) as [E|S|x1 S1 S2 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10].
    + left. rewrite E. reflexivity.
    + right. left. apply JoProxy; [split; [exact S|exact Dm']|exact H1|exact H2].
    + right. right. exists (@Compose.Joint SeqP (sq_origin cd) c x1 r o). split; (apply JoProxy; [split; [assumption|]| |]); auto; cbn in *.
      * unfold In_dom, Counts in *. rewrite E1, E3, E4, E5. exact Dm.
      * rewrite E1, <- E6. exact H1.
      * rewrite E2, <- E7. exact H2.
  - right. left. apply JoNet. exact H.
  - right. left. apply JoOrigin; assumption.
Qed.
Lemma first_dom : In_dom K (HX K (start K Q B) None []).
Proof. split; [|vm_compute; discriminate]. exact (proj1 (seq_inv K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB _ (SR0 K Kq C kf cap B))). Qed.
Lemma low_run j j' : RunS j -> low_up j j' -> RunS j'.
Proof. intros R [->|[S|(j1 & S1 & S2)]]; [exact R|eapply JoStep; eassumption|]. eapply JoStep; [eapply JoStep; eassumption|exact S2]. Qed.
Theorem mix_seq j : RunM j -> RunS (low j) /\ Tail_ok K (pm j) /\ In_dom K (fx_x K (pm j)).
Proof.
  induction 1 as [p o -> Io Co|j j' R (I1 & I2 & I3) S].
  - split; [apply JoInit; [reflexivity|exact Io|exact Co]|]. split; [exact Logic.I|exact first_dom].
  - pose proof (low_run _ _ I1 (low_step _ _ S I2 I3)) as R'. split; [exact R'|]. destruct (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Any_client B _ I1) as (R1 & _). destruct S as [c p r o x H|c p r o p' (H & Dm') H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_client jo_px jo_net jo_or] in *; auto.
    split; [exact (tail_on _ _ H I2 R1)|exact Dm'].
Qed.
(** ** The response under way, and nginx *)
Definition Tail_ngx (j : Jm) : Prop := match fx_tail K (pm j) with TNow n => Of_ngx (D.s_resp (ngm j)) n | _ => Logic.True end.
Theorem mix_ngx j : RunM j -> Tail_ngx j.
Proof.
  induction 1 as [p o -> Io Co|j j' R I S]; [exact Logic.I|]. destruct (mix_seq j R) as (I1 & I2 & _). destruct S as [c p r o x H|c p r o p' (H & Dm') H1 H2|c p r o x H|c p r o o' H H1]; unfold Tail_ngx in *; cbn [jo_client jo_px jo_net jo_or] in *; auto.
  - destruct H; cbn [fx_tail fx_x] in *; auto; try (destruct I as [I3 I4]; split; assumption); try (destruct I as [(ev & J1 & J2 & J3 & J4) I4]; split; [exists ev; unfold Of_text in *; cbn [given took gave n_c n_h n_m n_rd n_no]; rewrite H0 in J4; auto|exact I4]; fail).
    + destruct (open_here K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB _ a m h I1 H H0) as (ev & b & X1 & X2 & X3 & X4 & X5 & X6). split; [exists ev; unfold Of_text; cbn [n_c n_h]; eauto 8|exact X4].
    + destruct (open_chunked K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB _ a m h I1 H H0) as (ev & r1 & o1 & X1 & X2 & X3 & X4 & X5). split; [exists ev; unfold Of_text; cbn [n_c n_m]; eauto 8|exact X4].
  - destruct (fx_tail K p); auto. destruct (sq_resp _ _ _ _ _ _ _ _ _ _ _ _ H) as (y & ->). apply of_more. exact I.
Qed.
(** It ends no later than the text of nginx; in chunks, what was read of it is
    a front part of the content that nginx gave, all of it at the end. *)
Theorem now_in j n : RunM j -> fx_tail K (pm j) = TNow n -> exists ev, nth_error (D.s_resp (ngm j)) (n_rd n) = Some ev /\ D.e_final ev = true /\ D.e_no ev = n_no n /\ n_at n = upto (D.s_resp (ngm j)) (n_rd n) /\ oh_len (n_h n) + n_k n <= length (D.e_text ev) /\
  (exists z u, skipn (n_at n) (p_in (h_p (hx_b K (fx_x K (pm j))))) ++ z = D.e_text ev ++ u) /\
  forall c, n_c n = Some c -> exists r o b, O.resp_ok r /\ Chk_resp (n_m n) r o /\ D.e_text ev = ngx_chk r o /\ O.r_body r = cp_d c ++ b /\ (cp_r c = RDone -> b = []).
Proof.
  intros R E. destruct (mix_seq j R) as (I1 & T & _). pose proof (mix_ngx j R) as N. unfold Tail_ok, Tail_ngx in *. rewrite E in T, N. destruct N as [(ev & N1 & N2 & N3 & N4) N5]. destruct T as [A1 A2 _ _ _].
  destruct (there_at K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB _ (n_rd n) ev I1 N1) as (z & u & Ez); [cbn [low jo_px jo_or]; rewrite <- N5; exact A1|]. cbn [low jo_px jo_or] in Ez. rewrite <- N5 in Ez.
  exists ev. split; [exact N1|]. split; [exact N2|]. split; [exact N3|]. split; [exact N5|]. unfold Of_text, Got_ok in *. destruct (n_c n) as [c|].
  - destruct N4 as (r & o & Ok & Kr & Et). destruct A2 as [C1 _ (w & y & C2 & C3 & C4) _ _ _ _]. rewrite Et in Ez. destruct (read_in _ _ _ _ _ _ _ _ _ _ _ Ok Kr Ez C1 C2 C4) as ((b & Eb & Db) & Le). rewrite C3 in Le. rewrite Et. split; [exact Le|]. split; [exists z, u; exact Ez|].
    intros c0 [= <-]. exists r, o, b. auto 8.
  - destruct N4 as (b & Eb & Lb). destruct A2 as [_ (_ & F) _ _]. rewrite Eb in F. split; [lia|]. split; [exists z, u; exact Ez|discriminate].
Qed.
End MIX.
