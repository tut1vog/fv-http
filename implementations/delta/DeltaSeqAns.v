(** * IV1066, IV1067 (file DeltaSeqAns): each response that HAProxy read is
      nginx's response to the same request

    For the joint system of [DeltaSeqJoint], any number of requests:

    [Answers]: read number [k] of HAProxy lies at the places of event number
    [k] of nginx, it is final if that is, and HAProxy took it for the
    message for which nginx gave it.  It holds at each moment, so also for
    a response that was given and read before the body was there.

    Why: nginx numbers its responses by the final ones before them
    ([DeltaSeqNgx.Nums]) and so does HAProxy ([Cnt]: one final response for
    each message, by [p_res] and [HapBack.keeps]).  That both see the same
    ends needs the method: nginx answers for the word that it read at the
    begin of the message, HAProxy reads for the method of the stream, and
    these are the same ([word_meth]), because the octets are the same.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFOctets.
From FvHttp Require CurlRespFull.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From NginxFV Require SpecChunked.
From FvNgxBridge Require ReqLineStep IVNgxTarget ImplDecide.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import HapFeedOut HapFeed.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxChunk.
From IVLife Require NgxPlace.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxPartial.
From DMJoint Require Import NgxCorr NgxReadsAs ChunkReads.
From DMHaproxy Require Import HapProxy.
From DMHaproxy Require HapFacts.
From IVDelta Require Import DeltaAnyRead DeltaAnyText DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqNow DeltaSeqHead DeltaSeqNgx DeltaSeqRead DeltaSeqJoint.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module HF := DMHaproxy.HapFacts.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := (map (@length byte)).
From DMJoint Require Import RespAgree.
From DMNginx Require Import NgxFacts.
From IVLife Require RespText HapInterim HapRespSrc HccInterim.
From DMJoint Require HapCorr.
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
Local Abbreviation Hx := (hx K).
Local Abbreviation bk x := (p_back (h_p (hx_b K x))).
Local Abbreviation px := (@jo_px (seq_proxy K Kq C kf cap B) (sq_origin cd)).
Local Abbreviation ng := (@jo_or (seq_proxy K Kq C kf cap B) (sq_origin cd)).
Local Abbreviation Run := (jo_run (seq_proxy K Kq C kf cap B) (sq_origin cd) Cl B).
Local Abbreviation rds x := (g_rd (h_log (hx_b K x))).
Local Abbreviation Word := (Word V Call Disp PCall KA K0).
Local Abbreviation Shape := (Shape V Call Disp PCall KA K0).

(** ** HAProxy counts its final responses *)
Definition fins (l : list rd_ev) : nat := length (filter rv_fin l).
Lemma fins_app a b : fins (a ++ b) = fins a + fins b. Proof. unfold fins. rewrite filter_app, length_app. reflexivity. Qed.
Record Cnt (p : prog) (g : log) : Prop := mkCnt {
  cn_got : p_res p = true -> fins (g_rd g) = length (b_log (p_back p));
  cn_open : p_res p = false -> b_cur (p_back p) <> None -> S (fins (g_rd g)) = length (b_log (p_back p));
  cn_idle : b_cur (p_back p) = None -> b_ph (p_back p) = CIdle -> fins (g_rd g) = length (b_log (p_back p));
  cn_in : p_pos p <= length (p_in p) }.
Lemma cnt_base s s' : hstep K Q kf cap s s' -> Cnt (h_p s) (h_log s) -> Cnt (h_p s') (h_log s').
Proof.
  intros S [A1 A2 A3 A4]. destruct S; cbn [h_p h_log p_res p_back p_in p_pos g_rd open_stream with_heap] in *; try (split; assumption).
  - (* more *) split; cbn [more_back b_cur b_log b_ph p_res p_back p_in p_pos with_heap]; rewrite ?HF.last_len; auto.
    intros X. apply A3. destruct (b_cur (p_back p)); [discriminate X|reflexivity].
  - (* taken *) match goal with X : bstep _ _ _ |- _ => inversion X; subst end. split; cbn [b_cur b_log b_ph p_res p_back p_in p_pos g_rd]; try discriminate; [|apply le_n].
    intros _ _. rewrite length_app, A3 by assumption. cbn. lia.
  - (* its own steps *) match goal with X : bstep _ _ _ |- _ => pose proof X as Bs; destruct X end; cbn [b_cur b_log b_ph p_res p_back p_in p_pos g_rd] in *; try (split; cbn [b_cur b_log b_ph p_res p_back p_in p_pos g_rd]; auto; try congruence; try (intros X _; apply A2; [exact X|congruence]); fail).
    + exfalso. match goal with N : ~ attaches _ |- _ => exact (N Logic.I) end.
    + (* detach *) split; cbn [b_cur b_log b_ph p_res p_back p_in p_pos g_rd]; auto. intros _ X. destruct (keeps b s r) eqn:Kp; [|destruct (b_ph b); discriminate X]. unfold keeps in Kp. rewrite !andb_true_iff in Kp. apply A1. tauto.
  - split; cbn [b_cur b_log b_ph p_res p_back p_in p_pos g_rd]; auto. rewrite length_app. lia.
  - (* a final response *) match goal with X : skipn _ _ = _ |- _ => pose proof (f_equal (@length _) X) as Ls end. rewrite length_skipn, length_app in Ls. assert (0 < length t) by (destruct t; [congruence|cbn; lia]).
    split; cbn [b_cur b_log b_ph p_res p_back p_in p_pos g_rd]; try congruence; [|lia]. intros _. rewrite fins_app. cbn. rewrite <- A2; [lia|reflexivity|congruence].
  - match goal with X : skipn _ _ = _ |- _ => pose proof (f_equal (@length _) X) as Ls end. rewrite length_skipn, length_app in Ls.
    split; cbn [b_cur b_log b_ph p_res p_back p_in p_pos g_rd]; try congruence; rewrite ?fins_app; cbn; rewrite ?Nat.add_0_r; auto. lia.
Qed.
Lemma cnt_run x : seq_run K Kq C kf cap B x -> Cnt (h_p (hx_b K x)) (h_log (hx_b K x)).
Proof.
  induction 1 as [|x x' _ IH S _]; [split; cbn; auto; congruence|]. destruct S; cbn [hx_b] in *; try (eapply cnt_base; eassumption); [destruct IH as [A1 A2 A3 A4]; split; assumption| | | |].
  all: match goal with X : Writes _ _ _ |- _ => destruct X as [_ _ Cu _ _ _ _] end; destruct IH as [A1 A2 A3 A4]; (split; cbn [with_back put_in h_p h_log p_res p_back p_in p_pos b_cur b_log b_ph]; auto; [intros X _; apply A2; [exact X|congruence]|discriminate]).
Qed.

(** ** Where a request of nginx begins *)
Local Abbreviation There := (There V Call Disp PCall KA K0).
Local Abbreviation Chained := (ChunkReads.Chained V Call Disp PCall KA K0).
Lemma row_front j T q n P : Run j -> b_put (bk (px j)) = concat T ++ q -> len T = firstn (length T) (len (hx_t K (px j))) -> n = length T -> n <= length (D.s_lives (ng j)) -> Chained (D.s_got (ng j)) (firstn n (D.s_lives (ng j))) P ->
  P = zs (concat T) /\ exists z, zs (b_put (bk (px j))) = D.s_got (ng j) ++ z.
Proof.
  intros R Eb Lt En Ln Ch. subst n.
  destruct (took_row K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB j R) as (os & y & qs & Rw & Sh & Os & _).
  destruct (run_order K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB j R) as ((z & Ez) & _). set (n := length T) in *.
  assert (Ew : zs (concat os) = D.s_got (ng j) ++ (z ++ zs y)) by (rewrite (rw_text _ _ _ _ Rw), zs_app, Ez, <- app_assoc; reflexivity).
  destruct (chained_places on V Call Disp PCall KA CS K0 os qs Os _ _ _ Ch ltac:(intros m ? _; do 14 intro; right; exact (NgxPlace.short_from os Sh m)) _ Ew) as (Lo & EP & _). rewrite length_firstn, (Nat.min_l _ _ Ln) in Lo, EP.
  assert (Nt : n <= length (hx_t K (px j))).
  { pose proof (f_equal (@length _) Lt) as X. rewrite length_firstn, !length_map in X. fold n in X. unfold bytes in *. lia. }
  split; [|exists z; exact Ez]. rewrite EP. f_equal.
  assert (Lc : length (concat (firstn n os)) = length (concat T)).
  { apply concat_len. rewrite <- firstn_map, Lt, (rw_t _ _ _ _ Rw), firstn_firstn, Nat.min_l by exact Nt. reflexivity. }
  pose proof (rw_text _ _ _ _ Rw) as X. rewrite <- (firstn_skipn n os), concat_app, Eb, <- app_assoc in X. exact (proj1 (same_front_eq _ _ _ _ X Lc)).
Qed.
(** ** The method that both have *)
Theorem word_meth j sv m : Run j -> b_cur (bk (px j)) = Some sv -> s_put sv <> [] -> Word (ng j) (no_msg (bk (px j))) m -> m = meth_of (s_h sv) /\ m <> s_CONNECT.
Proof.
  intros R Cu Np (Ln & P & r & Ch & Eg & Wd). destruct (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B j R) as (R1 & R2).
  destruct (seq_inv K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB _ R1) as (_ & [_ _ _ _ _ Pt]). destruct (cur_now K _ _ _ _ _ sv Pt Cu) as (T & y' & Eb & Lt & Ll & Ok').
  destruct Ok' as [X|Ok']; [contradiction|]. unfold no_msg in *. rewrite Ll in *. cbn [pred] in *.
  destruct (row_front j T _ _ P R Eb Lt eq_refl Ln Ch) as (EP & z & Ez).
  assert (Er : exists w, zs (s_put sv) = r ++ w).
  { exists z. rewrite Eb, zs_app, Eg, EP, <- app_assoc in Ez. exact (app_inv_head _ _ _ Ez). }
  destruct Er as (w & Er). destruct (first_word _ _ Ok') as ((w' & Ew') & Nsp & Fi).
  assert (Br : Forall ST.isb r) by (pose proof (zs_isb (s_put sv)) as Q; rewrite Er in Q; apply Forall_app in Q; apply Q).
  assert (Fr : Firm r). { specialize (Fi []). rewrite app_nil_r, zs_app, Er, <- app_assoc in Fi. exact (firm_front _ _ Fi). }
  destruct (Wd Br Fr) as ((x & ->) & Nsm). split.
  - assert (Bw : Forall ST.isb w) by (pose proof (zs_isb (s_put sv)) as Q; rewrite Er in Q; apply Forall_app in Q; apply Q). rewrite <- (IVNgxTarget.zs_bs w Bw) in Er. change (ReqLineStep.zs (ImplDecide.bs w)) with (zs (ImplDecide.bs w)) in Er. rewrite <- zs_app in Er. apply ReqLineStep.zs_inj in Er.
    rewrite Er, <- !app_assoc in Ew'. cbn [app] in Ew'. exact (word_cut _ _ _ _ Nsm Nsp Ew').
  - destruct Ok' as (a & c & _ & Em & Nc). intros E. apply Nc. rewrite <- E.
    assert (Q : m = meth_of (s_h sv)). { assert (Bw : Forall ST.isb w) by (pose proof (zs_isb (s_put sv)) as Q; rewrite Er in Q; apply Forall_app in Q; apply Q). rewrite <- (IVNgxTarget.zs_bs w Bw) in Er. change (ReqLineStep.zs (ImplDecide.bs w)) with (zs (ImplDecide.bs w)) in Er. rewrite <- zs_app in Er. apply ReqLineStep.zs_inj in Er.
      rewrite Er, <- !app_assoc in Ew'. cbn [app] in Ew'. exact (word_cut _ _ _ _ Nsm Nsp Ew'). }
    symmetry. exact Q.
Qed.

(** ** The responses *)
Record Answers (rd : list rd_ev) (pos : nat) (E : list D.out_ev) : Prop := mkAnswers {
  an_few : length rd <= length E;
  an_pos : pos = upto E (length rd);
  an_ev : forall k e, nth_error rd k = Some e -> exists ev, nth_error E k = Some ev /\ rv_no e = D.e_no ev /\ rv_fin e = D.e_final ev /\ rv_at e = (upto E k, upto E (S k)) }.
Lemma answers_more rd pos E x : Answers rd pos E -> Answers rd pos (E ++ x).
Proof.
  intros [A1 A2 A3]. split; [rewrite length_app; lia|rewrite upto_more by exact A1; exact A2|]. intros k e Ek. destruct (A3 k e Ek) as (ev & Ev & B1 & B2 & B3). assert (Lk : S k <= length E) by (apply nth_error_Some; congruence).
  exists ev. rewrite !upto_more by lia. split; [rewrite nth_error_app1 by lia; exact Ev|auto].
Qed.
Lemma fins_same rd pos E : Answers rd pos E -> fins rd = finals (firstn (length rd) E).
Proof.
  intros [_ _ A]. unfold fins, finals. clear pos. revert E A. induction rd as [|e rd IH] using rev_ind; intros E A; [reflexivity|]. rewrite length_app. cbn [length]. rewrite Nat.add_1_r.
  destruct (A (length rd) e ltac:(rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity)) as (ev & Ev & _ & Ef & _). rewrite (NgxFacts.firstn_snoc _ _ _ Ev), !filter_app, !length_app. cbn [filter]. rewrite Ef.
  rewrite (IH E); [destruct (D.e_final ev); reflexivity|]. intros k e' Ek. apply A. rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact Ek.
Qed.
Lemma sq_resp s s' : sq_step cd s s' -> exists x, D.s_resp s' = D.s_resp s ++ x.
Proof. intros [S|S|h b m r o S _ _ _ _ _ _ _ _|a b _ _ _ _ _ ->]; [destruct S|destruct S|destruct S; subst a|]; first [exists []; symmetry; apply app_nil_r|eexists; reflexivity]. Qed.
(** Nothing of nginx is unread when the connection is idle.  So the
    condition of [HapProxy.HTake], that all that came was parsed, holds
    whenever the connection is free: it excludes no execution here. *)
Lemma idle_all j : Run j -> Answers (rds (px j)) (p_pos (h_p (hx_b K (px j)))) (D.s_resp (ng j)) -> b_cur (bk (px j)) = None -> b_ph (bk (px j)) = CIdle -> p_pos (h_p (hx_b K (px j))) = length (p_in (h_p (hx_b K (px j)))).
Proof.
  intros R An Cu Ph. destruct (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B j R) as (R1 & R2). pose proof (cnt_run _ R1) as Cn. pose proof (cn_idle _ _ Cn Cu Ph) as Fn.
  destruct (seq_inv K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB _ R1) as (_ & [_ _ _ _ _ Pt]). destruct Pt; try congruence. match goal with X : b_put _ = concat T |- _ => rename X into Eb end. match goal with X : len _ = len T |- _ => rename X into Lt end. match goal with X : length (b_log _) = length T |- _ => rename X into Ll end.
  assert (Al : length (rds (px j)) = length (D.s_resp (ng j))).
  { destruct (Nat.eq_dec (length (rds (px j))) (length (D.s_resp (ng j)))) as [Q0|Q0]; [exact Q0|exfalso]. pose proof (an_few _ _ _ An) as Fe. destruct (nth_error (D.s_resp (ng j)) (length (rds (px j)))) as [ev|] eqn:Ev; [|apply nth_error_None in Ev; lia].
    pose proof (nu_ev _ (nums_run _ _ R2) _ _ Ev) as No. rewrite <- (fins_same _ _ _ An), Fn, Ll in No. pose proof (shaped V Call Disp PCall KA IR BR CR K0 Expects IRm BRm BRi CRm _ R2) as Shp. rewrite Forall_forall in Shp. destruct (Shp ev (nth_error_In _ _ Ev)) as ((Lv & P & r & Ch & Eg & Nr) & _). rewrite No in *.
    destruct (row_front j T [] _ P R ltac:(rewrite app_nil_r; exact Eb) ltac:(rewrite Lt; symmetry; apply all_lens) eq_refl Lv Ch) as (EP & z & Ez). rewrite Eg, EP, Eb, <- app_assoc in Ez. rewrite <- (app_nil_r (zs (concat T))) in Ez at 1. apply app_inv_head in Ez. symmetry in Ez. apply app_eq_nil in Ez as (X & _). exact (Nr X). }
  destruct (run_order K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB j R) as (_ & _ & (z & Ew)). pose proof (KC.body_text _ _ (sq_body_run _ _ R2)) as Bt. pose proof (f_equal (@length _) Bt) as Lb. rewrite Ew, !length_app in Lb.
  pose proof (an_pos _ _ _ An) as Ps. rewrite Al in Ps. unfold upto in Ps. rewrite firstn_all in Ps. pose proof (cn_in _ _ Cn) as Pi. change (NgxFacts.texts (D.s_resp (ng j))) with (texts (D.s_resp (ng j))) in *. lia.
Qed.
Lemma answers_base (j : joint (seq_proxy K Kq C kf cap B) (sq_origin cd)) s s' w tt0 : Run j -> px j = HX K s w tt0 -> hstep K Q kf cap s s' -> Answers (g_rd (h_log s)) (p_pos (h_p s)) (D.s_resp (ng j)) -> Answers (g_rd (h_log s')) (p_pos (h_p s')) (D.s_resp (ng j)).
Proof.
  intros R Ex S An. destruct (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B j R) as (R1 & R2). pose proof (cnt_run _ R1) as Cn. pose proof (word_meth j) as Wm.
  destruct (run_order K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB j R) as (_ & _ & (zw & Ew)). pose proof (KC.body_text _ _ (sq_body_run _ _ R2)) as Bt.
  pose proof (nums_run _ _ R2) as Nu. pose proof (shaped V Call Disp PCall KA IR BR CR K0 Expects IRm BRm BRi CRm _ R2) as Shp. rewrite Forall_forall in Shp. change NgxFacts.texts with texts in Bt.
  rewrite Ex in *. cbn [hx_b] in *.
  (* what stands behind the last response that was read *)
  assert (Nx : forall t rest, skipn (p_pos (h_p s)) (p_in (h_p s)) = t ++ rest -> t <> [] -> exists ev y, nth_error (D.s_resp (ng j)) (length (g_rd (h_log s))) = Some ev /\ D.e_no ev = fins (g_rd (h_log s)) /\ Shape (ng j) ev /\ (t ++ rest) ++ y = D.e_text ev ++ texts (skipn (Datatypes.S (length (g_rd (h_log s)))) (D.s_resp (ng j))) /\
    p_pos (h_p s) + length (D.e_text ev) = upto (D.s_resp (ng j)) (Datatypes.S (length (g_rd (h_log s))))).
  { intros t rest Sk Nt. set (E := D.s_resp (ng j)) in *. set (k := length (g_rd (h_log s))) in *. pose proof (an_pos _ _ _ An) as Ps. fold k in Ps.
    assert (Sx : texts E = p_in (h_p s) ++ (zw ++ waits (ng j))) by (rewrite Bt, Ew, <- app_assoc; reflexivity).
    assert (Lp : p_pos (h_p s) <= length (p_in (h_p s))) by exact (cn_in _ _ Cn).
    assert (Sy : texts (skipn k E) = (t ++ rest) ++ (zw ++ waits (ng j))).
    { rewrite <- Sk. pose proof (f_equal (skipn (p_pos (h_p s))) Sx) as X. rewrite skipn_app, (proj2 (Nat.sub_0_le _ _) Lp) in X. cbn [skipn] in X. rewrite <- X, Ps. unfold upto. rewrite <- (firstn_skipn k E) at 3. rewrite texts_app, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
    destruct (nth_error E k) as [ev|] eqn:Ev; [|apply nth_error_None in Ev; rewrite skipn_all2 in Sy by exact Ev; destruct t; [congruence|discriminate Sy]].
    exists ev, (zw ++ waits (ng j)). split; [reflexivity|]. split; [rewrite (nu_ev _ Nu _ _ Ev); symmetry; exact (fins_same _ _ _ An)|]. split; [exact (Shp _ (nth_error_In _ _ Ev))|]. split.
    - rewrite <- Sy. pose proof (texts_at E k ev Ev) as X. rewrite <- (firstn_skipn k E) in X at 1. rewrite texts_app in X. exact (app_inv_head _ _ _ X).
    - rewrite Ps. symmetry. exact (upto_next E k ev Ev). }
  assert (Add : forall t ev f n, nth_error (D.s_resp (ng j)) (length (g_rd (h_log s))) = Some ev -> n = D.e_no ev -> f = D.e_final ev -> t = D.e_text ev -> p_pos (h_p s) + length (D.e_text ev) = upto (D.s_resp (ng j)) (Datatypes.S (length (g_rd (h_log s)))) ->
    Answers (g_rd (h_log s) ++ [RdEv n f (p_pos (h_p s), p_pos (h_p s) + length t)]) (p_pos (h_p s) + length t) (D.s_resp (ng j))).
  { intros t ev f n Ev -> -> -> Up. pose proof An as [A1 A2 A3]. assert (Lk : length (g_rd (h_log s)) < length (D.s_resp (ng j))) by (apply nth_error_Some; congruence). split.
    - rewrite length_app. cbn. lia.
    - rewrite length_app. cbn [length]. rewrite Nat.add_1_r. exact Up.
    - intros k e Ek. destruct (Nat.lt_ge_cases k (length (g_rd (h_log s)))) as [L|L]; [rewrite nth_error_app1 in Ek by exact L; exact (A3 _ _ Ek)|]. rewrite nth_error_app2 in Ek by exact L. destruct (k - length (g_rd (h_log s))) as [|i] eqn:Q0; [|destruct i; discriminate Ek]. injection Ek as <-. replace k with (length (g_rd (h_log s))) by lia.
      exists ev. cbn [rv_no rv_fin rv_at]. rewrite Up, <- A2. auto. }
  destruct S; cbn [h_p h_log p_pos g_rd open_stream with_heap p_in p_back p_res] in *; try exact An.
  - (* a final response *) destruct (Nx t rest ltac:(assumption) ltac:(assumption)) as (ev & y & Ev & No & (_ & Sh) & Tx & Up).
    assert (Nm : fins (g_rd g) = no_msg bk) by (unfold no_msg; pose proof (cn_open _ _ Cn eq_refl) as X; cbn [hx_b h_p h_log p_back p_res] in X; rewrite <- X by congruence; reflexivity).
    match goal with X : reads_final _ _ _ _ _ |- _ => rename X into Rf end. pose proof Rf as Rf0. apply (HapCorr.same_reads q11 _ _ _ (HapCorr.ur r)) in Rf0.
    destruct (D.e_final ev) eqn:Fv.
    + destruct Sh as (m & r0 & Ok & Le & Et & Wd). rewrite No, Nm in Wd. destruct (Wm sv m R ltac:(assumption) ltac:(assumption) Wd) as (-> & Nc).
      refine (Add t ev true (no_msg bk) Ev _ _ _ Up); [congruence|congruence|]. rewrite Et in *. rewrite <- app_assoc in Tx.
      refine (one_text q11 _ t (rest ++ y) r r0 _ Ok Le Nc _ Tx). exact (proj2 (HapCorr.same_reads q11 _ _ _ (HapCorr.ur r)) (HapRespSrc.reads1_app _ _ _ _ _ y Rf0)).
    + exfalso. rewrite Sh in Tx. rewrite <- app_assoc in Tx. exact (HapInterim.reads100_not _ _ _ _ _ _ _ _ (HccInterim.reads_s100 _) (HapRespSrc.reads1_app _ _ _ _ _ y Rf0) (eq_sym Tx)).
  - (* a 100 *) match goal with X : reads_100 _ _ _ |- _ => rename X into Rf end. pose proof (HapInterim.reads100_some _ _ _ Rf) as Nt. destruct (Nx t rest ltac:(assumption) Nt) as (ev & y & Ev & No & (_ & Sh) & Tx & Up).
    assert (Nm : fins (g_rd g) = no_msg bk) by (unfold no_msg; pose proof (cn_open _ _ Cn eq_refl) as X; cbn [hx_b h_p h_log p_back p_res] in X; rewrite <- X by congruence; reflexivity).
    rewrite <- app_assoc in Tx. destruct (D.e_final ev) eqn:Fv.
    + exfalso. destruct Sh as (m & r0 & Ok & Le & Et & Wd). rewrite Et in Tx. destruct (HapInterim.reads100_any _ _ _ (rest ++ y) Rf) as (v & x & s1 & P & _). rewrite Tx in P. pose proof (O.ro_code _ Ok) as Hc.
      assert (Q0 : exists x', O.resp_text m r0 ++ texts (skipn (Datatypes.S (length (g_rd g))) (D.s_resp (ng j))) = s_HTTP11 ++ SP :: RSer.st_bytes (O.r_code r0) ++ SP :: O.r_why r0 ++ Bytes.CR :: Bytes.LF :: x')
        by (eexists; unfold O.resp_text, msg_text; repeat (cbn [app CRLF_b]; repeat rewrite <- app_assoc); reflexivity).
      destruct Q0 as (x' & Q0). rewrite Q0, (RespText.prun_line (O.r_code r0) (O.r_why r0) x' ltac:(lia) (O.ro_why _ Ok)) in P. injection P as _ Q1 _ _. lia.
    + refine (Add t ev false (no_msg bk) Ev _ _ _ Up); [congruence|congruence|]. rewrite Sh in *. exact (proj1 (HapInterim.reads100_same _ _ _ _ _ _ (HapInterim.reads100_any _ _ _ (rest ++ y) Rf) (HccInterim.reads_s100 _) Tx)).
Qed.
Theorem answers j : Run j -> Answers (rds (px j)) (p_pos (h_p (hx_b K (px j)))) (D.s_resp (ng j)).
Proof.
  induction 1 as [p o -> -> _|j j' R IH S]; [split; cbn; auto; intros [|k] e X; discriminate X|]. destruct S as [c p r o x H|c p r o p' H H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_px jo_or] in *; try exact IH.
  2: { destruct (sq_resp _ _ H) as (x & ->). apply answers_more. exact IH. }
  destruct H as [S _]. cbn in H1, H2. destruct (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B _ R) as (R1 & _). cbn [jo_px] in R1.
  destruct S as [s s' w t S _|s s' w t sv S _ _ _|s s' w t sv S _ _ _| | | | |]; cbn [hx_b h_log h_p] in *; try exact IH.
  all: exact (answers_base _ _ _ _ _ R eq_refl S IH).
Qed.
End JOINT.
