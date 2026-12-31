(** * IV1089 (file DeltaCliRow): what stands on the way to the client, each
      text for itself

    In the runs of [seq_proxy] with nginx, with any number of requests:

    - [the_row]: each text that HAProxy wrote for the client is a slice of
      what it wrote; an interim one is the bare 100; a final one that has a
      source is one strict response for the method that nginx had read at the
      message that the source answers, with a status from 200 on.  A final
      one without a source is HAProxy's own, and of that the model says only
      that it is not empty ([HapProxy.HOwn]);
    - [kept]: the same of what waits in the streams.
    - [nos_run]: the texts have the numbers of the requests, one final each;
    - [read_sent]: the method of a message, as nginx read it, stands in what
      HAProxy wrote, where that message begins.
    The method is the one that nginx read ([DeltaSeqNgx.Word]).  That it is
    the method of the client's own request is not said here.  No axiom. *)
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
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxPartial.
From IVLife Require SentText.
From DMJoint Require Import NgxCorr NgxReadsAs ChunkReads.
From DMHaproxy Require Import HapProxy.
From DMHaproxy Require HapFacts.
From IVDelta Require Import DeltaAnyRead DeltaAnyText DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqNow DeltaSeqHead DeltaSeqNgx DeltaSeqRead DeltaSeqJoint DeltaSeqAns DeltaRespText DeltaChunkOut DeltaCliText.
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
Definition Slice (t x : bytes) (at_ : nat * nat) : Prop := exists a b, t = a ++ x ++ b /\ at_ = (length a, length a + length x).
Lemma slice_more t u x p : Slice t x p -> Slice (t ++ u) x p.
Proof. intros (a & b & -> & E). exists a, (b ++ u). rewrite <- !app_assoc. auto. Qed.
Lemma slice_one t x : Slice (t ++ x) x (length t, length t + length x).
Proof. exists t, []. rewrite app_nil_r. auto. Qed.
Lemma app_eq_length {T : Type} (a b c d : list T) : a ++ c = b ++ d -> length a = length b -> a = b /\ c = d.
Proof. revert b. induction a as [|x a IH]; intros [|y b] E L; try discriminate L; [auto|]. injection E as -> E. destruct (IH b E ltac:(injection L; auto)) as (-> & ->). auto. Qed.
Lemma slice_same t x y p : Slice t x p -> Slice t y p -> x = y.
Proof.
  intros (a & b & E1 & P1) (a' & b' & E2 & P2). rewrite P1 in P2. injection P2 as La Lb. rewrite E1 in E2. destruct (app_eq_length a a' (x ++ b) (y ++ b') E2 La) as (_ & E3). exact (proj1 (app_eq_length _ _ _ _ E3 ltac:(lia))).
Qed.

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

(** ** What waits, and what was written *)
(** nginx read some octet of its message [j], and [m] is the method there. *)
Definition Read_m (o : D.st) (j : nat) (m : bytes) : Prop := There V Call Disp PCall KA K0 o j /\ Word o j m.
Definition Good (o : D.st) (rd : list rd_ev) (m : nat) (r : resp) (why : bytes) : Prop :=
  exists e w, nth_error rd m = Some e /\ rv_fin e = true /\ Read_m o (rv_no e) w /\ w <> s_CONNECT /\ 200 <= rp_code r /\ (forall ka, out_ok r -> Strict w (final_text ka why r) (rp_code r)) /\ (forall ka o, chk_ok r -> crun XSize o (rp_body r) [] XDone -> Strict w (chk_text ka why r ++ o) (rp_code r)).
Definition Waits (o : D.st) (rd : list rd_ev) (s : stream) : Prop :=
  Forall (fun w => text100 w = D.s100) (so_int s) /\ forall r why, so_resp s = Some (r, why) -> exists m, so_fin s = Some m /\ Good o rd m r why.
Definition Wrote (o : D.st) (rd : list rd_ev) (out : bytes) (w : wr_ev) : Prop := exists t, Slice out t (wv_at w) /\ t <> [] /\
  if wv_fin w then forall m, wv_src w = Some m -> exists e mt code, nth_error rd m = Some e /\ rv_fin e = true /\ Read_m o (rv_no e) mt /\ mt <> s_CONNECT /\ 200 <= code /\ Strict mt t code
  else t = D.s100.
Record Kept (o : D.st) (p : prog) (g : log) : Prop := mkKept {
  kp_heap : forall a s, p_heap p a = Some s -> Waits o (g_rd g) s;
  kp_wr : Forall (Wrote o (g_rd g) (p_out p)) (g_wr g) }.
Definition Grown (o o' : D.st) : Prop := forall j m, Read_m o j m -> Read_m o' j m.
Lemma good_more o o' rd x m r why : Grown o o' -> Good o rd m r why -> Good o' (rd ++ x) m r why.
Proof. intros G (e & w & E & F & W & N & L & T). exists e, w. split; [rewrite nth_error_app1; [exact E|apply nth_error_Some; congruence]|]. split; [exact F|]. split; [exact (G _ _ W)|]. auto. Qed.
Lemma waits_more o o' rd x s : Grown o o' -> Waits o rd s -> Waits o' (rd ++ x) s.
Proof. intros G (I & F). split; [exact I|]. intros r why E. destruct (F _ _ E) as (m & Em & Gd). exists m. split; [exact Em|exact (good_more _ _ _ _ _ _ _ G Gd)]. Qed.
Lemma wrote_more o o' rd x out y w : Grown o o' -> Wrote o rd out w -> Wrote o' (rd ++ x) (out ++ y) w.
Proof.
  intros G (t & S & N & H). exists t. split; [exact (slice_more _ _ _ _ S)|]. split; [exact N|]. destruct (wv_fin w); [|exact H]. intros m Em. destruct (H m Em) as (e & mt & code & E & F & W & R). exists e, mt, code. split; [rewrite nth_error_app1; [exact E|apply nth_error_Some; congruence]|]. split; [exact F|]. split; [exact (G _ _ W)|exact R].
Qed.
Lemma grown_same o : Grown o o. Proof. intros j m W. exact W. Qed.
Lemma kept_origin o o' p g : Grown o o' -> Kept o p g -> Kept o' p g.
Proof.
  intros G [A1 A2]. split.
  - intros a s E. rewrite <- (app_nil_r (g_rd g)). exact (waits_more _ _ _ _ _ G (A1 _ _ E)).
  - eapply Forall_impl; [|exact A2]. intros w W. rewrite <- (app_nil_r (g_rd g)), <- (app_nil_r (p_out p)). exact (wrote_more _ _ _ _ _ _ _ G W).
Qed.
(** A response that was read last is a text of nginx. *)
Lemma read_last j rd e : Run j -> rds (px j) = rd ++ [e] -> p_pos (h_p (hx_b K (px j))) = snd (rv_at e) -> forall t, Slice (p_in (h_p (hx_b K (px j)))) t (rv_at e) ->
  exists ev, D.e_text ev = t /\ D.e_no ev = rv_no e /\ D.e_final ev = rv_fin e /\ Shape (ng j) ev.
Proof.
  intros R Er _ t Sl. destruct (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B j R) as (R1 & R2).
  destruct (answers K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB j R) as [_ _ A3].
  destruct (A3 (length rd) e) as (ev & Ev & No & Fi & At); [change (nth_error (rds (px j)) (length rd) = Some e); rewrite Er, nth_error_app2, Nat.sub_diag by apply le_n; reflexivity|].
  exists ev. split; [|split; [auto|split; [auto|]]].
  - destruct (run_order K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB j R) as (_ & _ & (zw & Ew)). pose proof (sq_text _ _ R2) as Bt. rewrite Ew in Bt.
    apply (slice_more _ (zw ++ waits (ng j))) in Sl. rewrite app_assoc, <- Bt in Sl. refine (slice_same _ _ _ _ _ Sl). rewrite At. unfold upto. set (E := D.s_resp (ng j)) in *.
    destruct (nth_error_split _ _ Ev) as (l1 & l2 & El & Ll). exists (texts l1), (texts l2). change NgxFacts.texts with texts. rewrite El. rewrite <- Ll.
    replace (firstn (length l1) (l1 ++ ev :: l2)) with l1 by (rewrite firstn_app, firstn_all, Nat.sub_diag; cbn; rewrite app_nil_r; reflexivity).
    replace (firstn (S (length l1)) (l1 ++ ev :: l2)) with (l1 ++ [ev]) by (rewrite firstn_app, firstn_all2 by lia; replace (S (length l1) - length l1) with 1 by lia; reflexivity).
    rewrite !texts_app. change (texts (ev :: l2)) with (D.e_text ev ++ texts l2). replace (texts [ev]) with (D.e_text ev) by (unfold texts; cbn; rewrite app_nil_r; reflexivity). rewrite length_app. auto.
  - pose proof (shaped V Call Disp PCall KA IR BR CR K0 Expects IRm BRm BRi CRm _ R2) as Shp. rewrite Forall_forall in Shp. exact (Shp ev (nth_error_In _ _ Ev)).
Qed.
Lemma skip_slice (i t rest : bytes) pos : skipn pos i = t ++ rest -> t <> [] -> Slice i t (pos, pos + length t).
Proof.
  intros E N. assert (L : pos <= length i). { destruct (Nat.le_gt_cases pos (length i)) as [L|L]; [exact L|]. rewrite skipn_all2 in E by lia. destruct t; [congruence|discriminate E]. }
  exists (firstn pos i), rest. split; [rewrite <- E, firstn_skipn; reflexivity|]. rewrite length_firstn, Nat.min_l by exact L. reflexivity.
Qed.
Lemma upd_all (P : stream -> Prop) (hp : heap) a o : (forall b s, hp b = Some s -> P s) -> (forall s, o = Some s -> P s) -> forall b s, upd hp a o b = Some s -> P s.
Proof. intros H Ho b s E. destruct (Nat.eq_dec b a) as [->|N]; [rewrite HF.upd_at in E; exact (Ho _ E)|rewrite HF.upd_off in E by exact N; exact (H _ _ E)]. Qed.
Lemma final_some ka why r : final_text ka why r <> []. Proof. unfold final_text, msg_text. discriminate. Qed.
Lemma kept_base (j j' : joint (seq_proxy K Kq C kf cap B) (sq_origin cd)) s s' w w' t t' : Run j -> Run j' -> ng j' = ng j -> px j = HX K s w t -> px j' = HX K s' w' t' -> hstep K Q kf cap s s' -> Kept (ng j) (h_p s) (h_log s) -> Kept (ng j) (h_p s') (h_log s').
Proof.
  intros R R' En Ex Ex' S Kp. pose proof (word_meth K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB j) as Wm. pose proof (read_last j') as Rl. rewrite Ex in Wm. rewrite Ex', En in Rl.
  destruct S; cbn [hx_b h_p h_log p_pos p_in p_heap p_out p_back g_rd g_wr open_stream with_heap] in *; try exact Kp; destruct Kp as [A1 A2]; cbn [p_heap p_out g_rd g_wr] in *.
  all: try (split; cbn [p_heap p_out g_rd g_wr]; [exact A1|exact A2]).
  - (* a stream *) split; [|exact A2]. cbn [p_heap g_rd]. apply (upd_all (Waits _ _)); [exact A1|]. intros s0 [= <-]. split; [constructor|discriminate].
  - (* more *) split; [|exact A2]. cbn [p_heap g_rd]. apply (upd_all (Waits _ _)); [exact A1|]. intros s0 [= <-]. match goal with X : p_heap p a = Some s |- _ => exact (A1 _ _ X) end.
  - (* a final response *) destruct (Rl (g_rd g) _ R' eq_refl eq_refl t0 ltac:(cbn [rv_at]; apply (skip_slice _ _ rest); assumption)) as (ev & Et & No & Fi & (Th & Sh)). cbn [rv_no rv_fin] in *.
    rewrite Fi in Sh. destruct Sh as (m0 & r0 & Ok & Wt & Wd). rewrite No in Wd, Th. destruct (Wm sv m0 R ltac:(assumption) ltac:(assumption) Wd) as (Em & Nc). rewrite <- Em in *.
    split; cbn [p_heap g_rd g_wr p_out]; [|eapply Forall_impl; [|exact A2]; intros w0 W0; rewrite <- (app_nil_r z); exact (wrote_more _ _ _ _ _ _ _ (grown_same _) W0)].
    apply (upd_all (Waits _ _)); [intros b s0 E0; exact (waits_more _ _ _ _ _ (grown_same _) (A1 _ _ E0))|]. intros s0 [= <-]. destruct (A1 _ _ ltac:(eassumption)) as (I & _). split; [exact I|]. cbn [so_resp so_fin]. intros r1 why1 [= <- <-]. exists (length (g_rd g)). split; [reflexivity|].
    exists (RdEv (no_msg bk) true (pos, pos + length t0)), m0. split; [rewrite nth_error_app2, Nat.sub_diag by apply le_n; reflexivity|]. split; [reflexivity|]. split; [exact (conj Th Wd)|]. split; [exact Nc|]. split; [match goal with X : reads_final _ _ _ _ _ |- _ => exact (proj2 (proj2 X)) end|].
    eapply (any_strict q11 m0 r0 _ rest t0 rest r v why (rp_code r) x Ok Wt Nc); [rewrite <- Et; reflexivity|eassumption|eassumption].
  - (* a 100 *) match goal with X : reads_100 _ _ _ |- _ => rename X into Rf end. pose proof (HapInterim.reads100_some _ _ _ Rf) as Nt.
    destruct (Rl (g_rd g) _ R' eq_refl eq_refl t0 ltac:(cbn [rv_at]; apply (skip_slice _ _ rest); assumption)) as (ev & Et & No & Fi & (Th & Sh)). cbn [rv_no rv_fin] in *. rewrite Fi in Sh.
    split; cbn [p_heap g_rd g_wr p_out]; [|eapply Forall_impl; [|exact A2]; intros w0 W0; rewrite <- (app_nil_r z); exact (wrote_more _ _ _ _ _ _ _ (grown_same _) W0)].
    apply (upd_all (Waits _ _)); [intros b s0 E0; exact (waits_more _ _ _ _ _ (grown_same _) (A1 _ _ E0))|]. intros s0 [= <-]. destruct (waits_more _ _ _ [RdEv (no_msg bk) false (pos, pos + length t0)] _ (grown_same _) (A1 _ _ ltac:(eassumption))) as (I & F). split; [|exact F].
    cbn [so_int]. apply Forall_app. split; [exact I|]. constructor; [|constructor]. rewrite HapCorr.same_100. apply HccInterim.s100_why. rewrite <- Et, Sh in Rf. exact (HapInterim.reads100_any _ _ _ [] Rf).
  - (* an interim one goes out *) destruct (A1 _ _ ltac:(eassumption)) as (I & F). match goal with X : so_int s = _ :: _ |- _ => rewrite X in I; inversion I as [|? ? I1 I2]; subst end.
    split; cbn [p_heap g_rd g_wr p_out].
    + apply (upd_all (Waits _ _)); [exact A1|]. intros s0 [= <-]. split; [exact I2|exact F].
    + apply Forall_app. split; [eapply Forall_impl; [|exact A2]; intros w0 W0; rewrite <- (app_nil_r (g_rd g)); exact (wrote_more _ _ _ _ _ _ _ (grown_same _) W0)|]. constructor; [|constructor].
      exists (text100 why). split; [apply slice_one|]. split; [rewrite I1; discriminate|exact I1].
  - (* a final one *) destruct (A1 _ _ ltac:(eassumption)) as (I & F). destruct (F _ _ ltac:(eassumption)) as (m & Em & (e & mt & E1 & E2 & E3 & E4 & E5 & E6 & _)).
    split; cbn [p_heap g_rd g_wr p_out].
    + apply (upd_all (Waits _ _)); [exact A1|]. intros s0 [= <-]. split; [constructor|discriminate].
    + apply Forall_app. split; [eapply Forall_impl; [|exact A2]; intros w0 W0; rewrite <- (app_nil_r (g_rd g)); exact (wrote_more _ _ _ _ _ _ _ (grown_same _) W0)|]. constructor; [|constructor].
      exists (final_text kp why r). split; [apply slice_one|]. split; [apply final_some|]. cbn [wv_fin wv_src]. intros m1 Em1. rewrite Em in Em1. injection Em1 as <-. exists e, mt, (rp_code r). auto 8.
  - (* its own *) split; [exact A1|]. cbn [p_heap g_rd g_wr p_out]. apply Forall_app. split; [eapply Forall_impl; [|exact A2]; intros w0 W0; rewrite <- (app_nil_r (g_rd g)); exact (wrote_more _ _ _ _ _ _ _ (grown_same _) W0)|]. constructor; [|constructor].
    eexists. split; [apply slice_one|]. split; [assumption|]. discriminate.
  - (* a stream ends *) split; [|exact A2]. cbn [p_heap g_rd]. apply (upd_all (Waits _ _)); [exact A1|discriminate].
Qed.
Lemma grown_step o o' : sq_step cd o o' -> Grown o o'.
Proof. intros S j m (T & W). pose proof (sq_onward _ _ _ S) as On. split; [exact (there_more V Call Disp PCall KA K0 _ _ _ (NgxFacts.on_lives _ _ On) (NgxFacts.on_got _ _ On) T)|exact (word_more V Call Disp PCall KA K0 _ _ _ _ (NgxFacts.on_lives _ _ On) (NgxFacts.on_got _ _ On) W)]. Qed.
Theorem kept j : Run j -> Kept (ng j) (h_p (hx_b K (px j))) (h_log (hx_b K (px j))).
Proof.
  intros R. induction R as [p o -> -> Cv|j j' R IH S]; [split; [discriminate|constructor]|]. assert (R' : Run j') by (eapply JoStep; eassumption).
  destruct S as [c p r o x H|c p r o p' H H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_px jo_or] in *; try exact IH.
  2: { exact (kept_origin _ _ _ _ (grown_step _ _ H) IH). }
  destruct H as [S _].
  destruct S as [s s' w t S0 _|s s' w t sv S0 _ _ _|s s' w t sv S0 _ _ _| | | | | |c0 hp wt bc fe kp hb rs i pos got z g a s r0 why o1 w t Ea _ Er Ck Cr]; cbn [hx_b with_back h_log h_p] in *;
    try (exact (kept_base _ _ _ _ _ _ _ _ R R' eq_refl eq_refl eq_refl S0 IH)); destruct IH as [A1 A2]; cbn [p_heap g_rd g_wr p_out] in *; try ((split; [|exact A2]); exact A1).
  - (* a stream *) split; [|exact A2]. cbn [p_heap open_stream]. apply (upd_all (Waits _ _)); [exact A1|]. intros s0 [= <-]. split; [constructor|discriminate].
  - (* one in chunks goes out *) destruct (A1 _ _ Ea) as (I & F). destruct (F _ _ Er) as (m & Em & (e & mt & E1 & E2 & E3 & E4 & E5 & _ & E6)).
    split; cbn [p_heap g_rd g_wr p_out].
    + apply (upd_all (Waits _ _)); [exact A1|]. intros s0 [= <-]. split; [constructor|discriminate].
    + apply Forall_app. split; [eapply Forall_impl; [|exact A2]; intros w0 W0; rewrite <- (app_nil_r (g_rd g)); exact (wrote_more _ _ _ _ _ _ _ (grown_same _) W0)|]. constructor; [|constructor].
      exists (chk_text kp why r0 ++ o1). split; [apply slice_one|]. split; [intros X; apply (f_equal (@length _)) in X; rewrite length_app in X; pose proof (chk_some kp why r0); cbn in X; lia|]. cbn [wv_fin wv_src]. intros m1 Em1. rewrite Em in Em1. injection Em1 as <-. exists e, mt, (rp_code r0). auto 8.
Qed.

(** ** Whose each text is: the numbers count the final ones *)
Definition wfins (l : list wr_ev) : nat := length (filter wv_fin l).
Lemma wfins_app a b : wfins (a ++ b) = wfins a + wfins b. Proof. unfold wfins. rewrite filter_app, length_app. reflexivity. Qed.
Record Nos (p : prog) (g : log) : Prop := mkNos {
  no_idle : p_fend p = false -> p_fcur p = None -> wfins (g_wr g) = p_got p;
  no_busy : p_fcur p <> None -> (if p_fsent p then 0 else 1) + wfins (g_wr g) = p_got p;
  no_each : forall n w, nth_error (g_wr g) n = Some w -> wv_no w = wfins (firstn n (g_wr g)) }.
Lemma each_snoc l w0 : (forall n w, nth_error l n = Some w -> wv_no w = wfins (firstn n l)) -> wv_no w0 = wfins l -> forall n w, nth_error (l ++ [w0]) n = Some w -> wv_no w = wfins (firstn n (l ++ [w0])).
Proof.
  intros H E0 n w E. destruct (Nat.lt_ge_cases n (length l)) as [L|L].
  - rewrite nth_error_app1 in E by exact L. rewrite firstn_app, (proj2 (Nat.sub_0_le n _)) by lia. cbn [firstn]. rewrite app_nil_r. exact (H _ _ E).
  - rewrite nth_error_app2 in E by exact L. destruct (n - length l) as [|i] eqn:Q0; [|destruct i; discriminate E]. injection E as <-. replace n with (length l) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r. exact E0.
Qed.
Lemma nos_base s s' : hstep K Q kf cap s s' -> Nos (h_p s) (h_log s) -> Nos (h_p s') (h_log s').
Proof.
  intros S [A1 A2 A3]. destruct S; cbn [h_p h_log p_fend p_fcur p_fsent p_got g_wr open_stream with_heap] in *; try (split; assumption);
    try (split; cbn [p_fend p_fcur p_fsent p_got g_wr open_stream with_heap]; auto; try congruence; intros _; rewrite A1 by assumption; reflexivity).
  - (* an interim one *) specialize (A2 ltac:(discriminate)). cbn in A2. split; cbn [p_fend p_fcur p_fsent p_got g_wr]; try discriminate.
    + intros _. rewrite wfins_app. cbn. lia.
    + apply each_snoc; [exact A3|]. cbn [wv_no]. lia.
  - (* a final one *) specialize (A2 ltac:(discriminate)). cbn in A2. split; cbn [p_fend p_fcur p_fsent p_got g_wr]; try discriminate.
    + intros _. rewrite wfins_app. cbn. lia.
    + apply each_snoc; [exact A3|]. cbn [wv_no]. lia.
  - (* its own *) specialize (A2 ltac:(discriminate)). cbn in A2. split; cbn [p_fend p_fcur p_fsent p_got g_wr]; try discriminate.
    + intros _. rewrite wfins_app. cbn. lia.
    + apply each_snoc; [exact A3|]. cbn [wv_no]. lia.
  - (* done *) specialize (A2 ltac:(discriminate)). cbn in A2. split; cbn [p_fend p_fcur p_fsent p_got g_wr]; auto; congruence.
Qed.
Theorem nos_run x : seq_run K Kq C kf cap B x -> Nos (h_p (hx_b K x)) (h_log (hx_b K x)).
Proof.
  induction 1 as [|x x' _ IH S _]; [split; cbn; auto; try congruence; intros [|n] w E; discriminate E|]. destruct S; cbn [hx_b with_back h_p h_log] in *; try (eapply nos_base; eassumption); destruct IH as [A1 A2 A3]; cbn [p_fend p_fcur p_fsent p_got g_wr open_stream] in *; try (split; cbn [p_fend p_fcur p_fsent p_got g_wr open_stream]; auto; try congruence; fail).
  specialize (A2 ltac:(discriminate)). cbn in A2. split; cbn [p_fend p_fcur p_fsent p_got g_wr]; try discriminate.
  - intros _. rewrite wfins_app. cbn. lia.
  - apply each_snoc; [exact A3|]. cbn [wv_no]. lia.
Qed.

(** ** The method that nginx read is the one that HAProxy wrote there *)
Theorem read_sent j k m : Run j -> Read_m (ng j) k m -> ~ In SP m /\ exists w, skipn (length (concat (firstn k (hx_t K (px j))))) (b_put (bk (px j))) = m ++ SP :: w.
Proof.
  intros R ((Ln & P0 & r0 & Ch0 & Eg0 & Nr) & (_ & P & r & Ch & Eg & Wd)).
  destruct (took_row K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB j R) as (os & y & qs & Rw & Sh & Os & Lh & _).
  destruct (run_order K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB j R) as ((z & Ez) & _).
  assert (Ew : zs (concat os) = D.s_got (ng j) ++ (z ++ zs y)) by (rewrite (rw_text _ _ _ _ Rw), zs_app, Ez, <- app_assoc; reflexivity).
  destruct (chained_places on V Call Disp PCall KA CS K0 os qs (SentText.all_texts _ _ Os) _ _ _ Ch _ Ew) as (Lo & EP & _).
  destruct (chained_places on V Call Disp PCall KA CS K0 os qs (SentText.all_texts _ _ Os) _ _ _ Ch0 _ Ew) as (_ & EP0 & _).
  rewrite length_firstn, (Nat.min_l _ _ Ln) in Lo, EP, EP0. change (P = zs (concat (firstn k os))) in EP. change (P0 = zs (concat (firstn k os))) in EP0.
  assert (r0 = r) as -> by (rewrite Eg0, EP, <- EP0 in Eg; exact (app_inv_head _ _ _ Eg)).
  assert (Er : zs (concat (skipn k os)) = r ++ z ++ zs y).
  { rewrite <- (firstn_skipn k os) in Ew at 1. rewrite concat_app, zs_app, Eg, EP, <- !app_assoc in Ew. exact (app_inv_head _ _ _ Ew). }
  assert (Fr : Firm r). { destruct (skipn k os) as [|u l] eqn:Sk; [cbn in Er; symmetry in Er; apply app_eq_nil in Er as (X & _); contradiction|].
    assert (Iu : In u os) by (rewrite <- (firstn_skipn k os), Sk; apply in_or_app; right; left; reflexivity). pose proof (rw_ok _ _ _ _ Rw) as Fo. rewrite Forall_forall in Fo. destruct (Fo _ Iu) as (mu & Ou). destruct (first_word _ _ Ou) as (_ & _ & Fi).
    cbn [concat] in Er. rewrite zs_app in Er. specialize (Fi (zs (concat l))). rewrite Er in Fi. exact (firm_front _ _ Fi). }
  assert (Ba : Forall ST.isb (r ++ z ++ zs y)) by (rewrite <- Er; apply zs_isb). apply Forall_app in Ba as (Br & Ba). apply Forall_app in Ba as (Bz & _).
  destruct (Wd Br Fr) as ((x & Ex) & Nsm). split; [exact Nsm|].
  assert (Lt : length (concat (firstn k (hx_t K (px j)))) = length (concat (firstn k os))).
  { apply concat_len. rewrite <- !firstn_map. refine (eq_trans (f_equal (firstn k) (rw_t _ _ _ _ Rw)) _). rewrite firstn_firstn. f_equal. apply Nat.min_l. unfold bytes in *. lia. }
  rewrite Lt. exists (x ++ ImplDecide.bs z). apply ReqLineStep.zs_inj. change ReqLineStep.zs with zs.
  assert (Eq : zs (b_put (bk (px j))) = zs (concat (firstn k os)) ++ (r ++ z)) by (rewrite Ez, Eg, EP, <- app_assoc; reflexivity).
  assert (Sk : zs (skipn (length (concat (firstn k os))) (b_put (bk (px j)))) = skipn (length (zs (concat (firstn k os)))) (zs (b_put (bk (px j))))) by (unfold ReqLineStep.zs; rewrite length_map, skipn_map; reflexivity).
  rewrite Sk, Eq, skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. rewrite Ex. rewrite <- (IVNgxTarget.zs_bs z Bz) at 1. change (ReqLineStep.zs (ImplDecide.bs z)) with (zs (ImplDecide.bs z)). rewrite <- zs_app, <- app_assoc. reflexivity.
Qed.
End JOINT.
