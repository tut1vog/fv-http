(** * IV1065, IV1069 (file DeltaSeqJoint): HAProxy and nginx on one
      connection, any number of requests, by length or chunked

    [seq_proxy], [sq_origin]: the two programs, put together by
    [DMCommon.Compose]: each reads what the network brought of what the
    other wrote.  The client writes any octets, at any time.

    The octets on the connection are one row for both.  HAProxy's record is
    completed to a row of whole messages ([row]); nginx reads the row by
    itself, with its own state from request to request ([ChunkReads]).

    - [took_in]: the request that nginx read whole as number [n] is the
      message that HAProxy wrote as number [n], from its first octet to its
      last, and its end was decided by HAProxy then.  So also the next
      request begins where this one ended, whatever came before: a chunked
      body, a body that nginx dropped, a response given early.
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
From IVDelta Require Import DeltaAnyRead DeltaAnyText DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqNow DeltaSeqHead DeltaSeqNgx.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module HF := DMHaproxy.HapFacts.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := (map (@length byte)).

Lemma octz_zs x : D.octz x = zs x. Proof. reflexivity. Qed.

(** A message of the strict grammar begins with its method and a space. *)
Lemma first_word m u : Okm m u -> (exists w, u = m ++ SP :: w) /\ ~ In SP m /\ forall z, Firm (zs u ++ z).
Proof.
  intros (a & c & O & <- & _). destruct (text_z _ _ _ O) as (_ & _ & _ & Fi). destruct O as (_ & O). specialize (O []). rewrite app_nil_r in O.
  inversion O; subst. cbn [req_method]. match goal with H : Head _ _ _ _ _ |- _ => rename H into Hd end. inversion Hd as [? ? ? ? ? X|? c0 x2 ? ? ? E L _]; subst; [discriminate X|].
  assert (Nsp : matches method_r m -> ~ In SP m).
  { intros M I. assert (A : alpha_ok (fun c => negb (byte_eqb c SP)) method_r = true) by (vm_compute; reflexivity). pose proof (alpha_ok_sound _ _ _ A M) as F. rewrite Forall_forall in F. specialize (F _ I). vm_compute in F. discriminate F. }
  unfold pline in E. change (line false false u = LOk c0 x2) in E. rewrite line_nocr in E. unfold Spec.next_line in E. destruct (split_lf u) as [(raw, z)|] eqn:Sp; [|discriminate E]. apply split_lf_spec in Sp as (Eu & _).
  destruct (strip_cr raw) as [c1|] eqn:Sc; [|discriminate E]. injection E as -> ->. apply CurlRespFull.strip_cr_some in Sc. subst raw. inversion L as [? ? ? M|? ? ? ? ? ? ? X]; subst; [|discriminate X].
  split; [|split; [exact (Nsp M)|exact Fi]]. eexists. rewrite <- !app_assoc. cbn [app]. reflexivity.
Qed.
Lemma word_cut n r n' r' : ~ In SP n -> ~ In SP n' -> n ++ SP :: r = n' ++ SP :: r' -> n = n'.
Proof.
  revert n'. induction n as [|c n IH]; intros [|c' n'] A P E; cbn [app] in E; [reflexivity|injection E as E1 _; destruct P; left; congruence|injection E as E1 _; destruct A; left; congruence|injection E as E1 E2].
  subst c'. f_equal. exact (IH n' ltac:(intros I; apply A; right; exact I) ltac:(intros I; apply P; right; exact I) E2).
Qed.
Lemma zs_app a b : zs (a ++ b) = zs a ++ zs b. Proof. apply map_app. Qed.
Lemma zs_len a : length (zs a) = length a. Proof. apply length_map. Qed.
Lemma zs_isb a : Forall ST.isb (zs a). Proof. unfold ReqLineStep.zs. apply Forall_forall. intros z I. apply in_map_iff in I as (b & <- & _). destruct b; vm_compute; split; congruence. Qed.
(** Two front parts, of one length. *)
Lemma same_front_eq {T : Type} (a b x y : list T) : a ++ x = b ++ y -> length a = length b -> a = b /\ x = y.
Proof.
  revert b. induction a as [|c a IH]; intros [|c' b] E L; try discriminate L; cbn [app] in E; [auto|]. injection E as -> E. injection L as L. destruct (IH b E L) as (-> & ->). auto.
Qed.
Lemma reqs_of os : Forall Okt os -> exists qs, Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs.
Proof. induction 1 as [|u os (m & a & c & O & _) _ (qs & IH)]; [exists []; constructor|]. exists (a :: qs). constructor; eauto. Qed.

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
Local Abbreviation nowr x := (snd (c_at (h_c (hx_b K x)))).

(** ** The two roles *)
(** Fewer octets than an [off_t] can count, those that are still to come of
    the messages included. *)
Definition Counts (x : Hx) : Prop := (Z.of_nat (Nat.max (length (concat (hx_t K x))) (length (b_put (bk x)) + room (hx_w K x))) <= SpecChunked.MAXOFF - 9)%Z.
(** What is asked of each state of HAProxy. *)
Definition In_dom (x : Hx) : Prop := Stands K (nowr x) /\ Counts x.
Definition seq_proxy : proxy := Proxy Hx (fun x => x = HX K (start K Q B) None []) (fun x x' => hxstep K Q kf cap x x' /\ In_dom x')
  (Port (fun x c => starts (c_had (h_c (hx_b K x))) c) (fun x => h_out K (hx_b K x))) (Port (fun x c => starts (p_in (h_p (hx_b K x))) c) (fun x => h_sent K (hx_b K x))).
Local Abbreviation J := (joint seq_proxy (sq_origin cd)).
Local Abbreviation Run := (jo_run seq_proxy (sq_origin cd) Cl B).
Local Abbreviation px := (@jo_px seq_proxy (sq_origin cd)).
Local Abbreviation ng := (@jo_or seq_proxy (sq_origin cd)).
Local Abbreviation nt := (@jo_net seq_proxy (sq_origin cd)).
Local Abbreviation cl := (@jo_client seq_proxy (sq_origin cd)).

Record Hx_on (x x' : Hx) : Prop := mkHxOn {
  xo_out : More (h_out K (hx_b K x)) (h_out K (hx_b K x')); xo_sent : More (h_sent K (hx_b K x)) (h_sent K (hx_b K x')); xo_in : More (p_in (h_p (hx_b K x))) (p_in (h_p (hx_b K x')));
  xo_had : More (c_had (h_c (hx_b K x))) (c_had (h_c (hx_b K x'))); xo_t : More (hx_t K x) (hx_t K x') }.
Lemma hx_onward x x' : hxstep K Q kf cap x x' -> Hx_on x x'.
Proof.
  assert (R : forall {T : Type} (l : list T), More l l) by (intros T l; exists []; symmetry; apply app_nil_r).
  intros S. destruct S; cbn [hx_b hx_t]; try (match goal with X : hstep _ _ _ _ _ _ |- _ => destruct (HF.hstep_onward _ _ _ _ _ _ X); split; auto; eexists; reflexivity end); split; cbn; auto; eexists; reflexivity.
Qed.
Lemma fit_seq : Fit_proxy seq_proxy.
Proof.
  split.
  - intros x x' (S & _). exact (xo_sent _ _ (hx_onward _ _ S)).
  - intros x c z (y & ->). exists (y ++ z). cbn. rewrite <- app_assoc. reflexivity.
  - intros x c z (y & ->). exists (y ++ z). cbn. rewrite <- app_assoc. reflexivity.
  - intros x ->. exists []. reflexivity.
Qed.
Lemma fit_sq : Fit_origin (sq_origin cd).
Proof.
  split.
  - intros s s' S. exact (NgxFacts.on_wire _ _ (KC.body_onward _ _ _ (sq_body _ _ _ S))).
  - intros s c x ((z & E) & L). split; [exists (z ++ D.octz x); unfold D.octz in *; rewrite map_app, E, <- app_assoc; reflexivity|rewrite length_app; lia].
  - intros s ->. split; [exists []; reflexivity|]. vm_compute. discriminate.
Qed.
Lemma run_two j : Run j -> seq_run K Kq C kf cap B (px j) /\ sq_run cd (ng j).
Proof.
  induction 1 as [p o -> -> _|j j' _ (I1 & I2) S]; [split; constructor|]. destruct S as [c p r o x H|c p r o p' (H & St & _) H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_px jo_or] in *; auto.
  - split; [eapply SRS; eassumption|exact I2].
  - split; [exact I1|eapply SqRS; eassumption].
Qed.

Lemma run_counts j : Run j -> Counts (px j).
Proof.
  induction 1 as [p o -> _ _|j j' _ I S]; [vm_compute; discriminate|]. destruct S as [c p r o x H|c p r o p' (_ & _ & H) H1 H2|c p r o x H|c p r o o' H H1]; assumption.
Qed.

(** ** What HAProxy wrote, as a row of messages *)
Lemma put_order x : seq_run K Kq C kf cap B x -> Kept_order (bk x).
Proof.
  induction 1 as [|x x' _ IH S _]; [split; [reflexivity|auto]|].
  assert (Bs : forall s s', hstep K Q kf cap s s' -> Kept_order (p_back (h_p s)) -> Kept_order (p_back (h_p s'))).
  { intros s s' X (A1 & A2). destruct X; cbn [h_p p_back open_stream with_heap] in *; try (split; assumption); try (eapply back_order; [eassumption|split; assumption]). }
  destruct S; cbn [hx_b] in *; try (eapply Bs; eassumption); [exact IH| | | |]; destruct IH as (A1 & A2); destruct H as [_ _ _ Er _ _ _]; (split; cbn [with_back put_in h_p p_back b_put b_sent b_lost b_buf b_err]; [rewrite A1, (A2 Er), !app_nil_l, <- app_assoc; reflexivity|intros _; exact (A2 Er)]).
Qed.
Record Row (x : Hx) (os : list bytes) (y : bytes) : Prop := mkRow {
  rw_ok : Forall Okt os; rw_text : concat os = b_put (bk x) ++ y; rw_len : length (hx_t K x) <= length os <= S (length (hx_t K x));
  rw_t : len (hx_t K x) = firstn (length (hx_t K x)) (len os);
  rw_part : length os = S (length (hx_t K x)) -> y <> [] /\ length (concat (hx_t K x)) <= length (b_put (bk x)) }.
Lemma concat_len (l l' : list bytes) : len l = len l' -> length (concat l) = length (concat l').
Proof. revert l'. induction l as [|a l IH]; intros [|b l'] E; try discriminate E; [reflexivity|]. injection E as E1 E2. cbn [concat]. rewrite !length_app, E1, (IH _ E2). reflexivity. Qed.
Theorem row x : seq_run K Kq C kf cap B x -> Counts x -> exists os y, Row x os y /\ NgxHF.Short (concat os).
Proof.
  intros R Co. destruct (seq_inv K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB x R) as (_ & I). destruct I as [_ _ _ _ _ I]. pose proof (text_now K _ _ _ _ _ I) as Tn. unfold Counts in Co.
  destruct Tn as [T y A1 A2 A3|T u y A1 A2 A3 A4 A5 A6].
  - exists T, y. pose proof (f_equal (@length _) A3) as Ll. rewrite !length_map in Ll. unfold bytes in *. split; [constructor; [exact A1|exact A2|unfold bytes in *; lia|unfold bytes in *; rewrite A3, Ll; symmetry; apply all_lens|intros X; exfalso; unfold bytes in *; lia]|].
    unfold NgxHF.Short. rewrite <- (concat_len _ _ A3). lia.
  - exists (T ++ [u]), y. pose proof (f_equal (@length _) A5) as Ll. rewrite !length_map in Ll. unfold bytes in *. split; [constructor; [exact A1|exact A2|rewrite length_app; cbn [length]; unfold bytes in *; lia|unfold bytes in *; rewrite A5, Ll, map_app; symmetry; apply front_lens|]|].
    + intros _. split; [exact A3|]. rewrite (concat_len _ _ A5). exact A4.
    + unfold NgxHF.Short. rewrite A2, length_app. lia.
Qed.

(** ** One row for both *)
Lemma run_order j : Run j -> (exists z, zs (b_put (bk (px j))) = D.s_got (ng j) ++ z) /\ length (D.s_got (ng j)) <= length (nt j) <= length (b_sent (bk (px j))) /\ (exists z, D.s_wire (ng j) = p_in (h_p (hx_b K (px j))) ++ z).
Proof.
  intros R. destruct (joint_order _ _ _ _ _ fit_seq fit_sq R) as (_ & O2 & (z1 & O3) & ((z2 & O4) & _)). cbn in O2, O3, O4. unfold h_sent in O3. destruct (put_order _ (proj1 (run_two j R))) as (Op & _).
  change (D.octz (nt j)) with (zs (nt j)) in O4. split; [exists (z2 ++ zs (z1 ++ b_lost (bk (px j)) ++ b_buf (bk (px j)))); rewrite Op, O3, !zs_app, O4, <- !app_assoc; reflexivity|]. split; [|exact O2].
  split; [rewrite <- (zs_len (nt j)), O4, length_app; lia|rewrite O3, length_app; lia].
Qed.
Definition behind (us : list bytes) (n : nat) : nat := length (concat (firstn n us)).
Lemma behind_len us us' n : firstn n (len us) = firstn n (len us') -> behind us n = behind us' n.
Proof. intros E. apply concat_len. rewrite <- !firstn_map. exact E. Qed.
Lemma behind_S us n u : nth_error us n = Some u -> behind us (S n) = behind us n + length u.
Proof. intros E. unfold behind. rewrite (NgxFacts.firstn_snoc _ _ _ E), concat_app, length_app. cbn [concat]. rewrite app_nil_r. reflexivity. Qed.
(** IV1070: any [n]. *)
Theorem took_row j : Run j -> exists os y qs, Row (px j) os y /\ NgxHF.Short (concat os) /\ Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs /\
  length (D.s_lives (ng j)) <= length (hx_t K (px j)) /\
  forall n l, nth_error (D.s_lives (ng j)) n = Some l -> exists u a t, nth_error os n = Some u /\ nth_error qs n = Some a /\ IsMessage K0 l (behind os n) u a /\ nth_error (hx_t K (px j)) n = Some t /\ length t = length u /\
    behind os n = behind (hx_t K (px j)) n /\ behind (hx_t K (px j)) (S n) <= length (D.s_got (ng j)).
Proof.
  intros R. pose proof (run_counts j R) as Co. destruct (run_two j R) as (R1 & R2). destruct (row _ R1 Co) as (os & y & Rw & Sh). destruct (reqs_of _ (rw_ok _ _ _ Rw)) as (qs & Os). destruct (run_order j R) as ((z & Ez) & Lg & _). pose proof (put_order _ R1) as (Op & _).
  assert (Ew : zs (concat os) = D.s_got (ng j) ++ (z ++ zs y)) by (rewrite (rw_text _ _ _ Rw), zs_app, Ez, <- app_assoc; reflexivity).
  pose proof (places on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm os qs Os (ng j) _ (sq_client _ _ _ _ _ _ _ _ _ _ _ R2) ltac:(intros m ? _; do 14 intro; right; exact (NgxPlace.short_from os Sh m)) Ew) as Pl.
  pose proof (nu_whole _ (nums_run _ _ R2)) as Wh. rewrite Forall_forall in Wh.
  assert (G : forall n l, nth_error (D.s_lives (ng j)) n = Some l -> n < length (hx_t K (px j)) /\ exists u a, nth_error os n = Some u /\ nth_error qs n = Some a /\ IsMessage K0 l (behind os n) u a /\ behind os n + length u <= length (D.s_got (ng j))).
  { intros n l El. destruct (Pl n l El (Wh _ (nth_error_In _ _ El))) as (u & a & Eu & Ea & Im & Le). split; [|exists u, a; auto]. destruct (Nat.lt_ge_cases n (length (hx_t K (px j)))) as [L|L]; [exact L|exfalso].
    assert (Lo : n < length os) by (apply nth_error_Some; congruence). pose proof (rw_len _ _ _ Rw) as Q0. assert (n = length (hx_t K (px j)) /\ length os = S n) as (En & El') by lia. destruct (rw_part _ _ _ Rw ltac:(lia)) as (Ny & _).
    change (ChunkReads.behind os n) with (behind os n) in Le. rewrite <- (behind_S _ _ _ Eu), <- El' in Le. unfold behind in Le. rewrite firstn_all, (rw_text _ _ _ Rw), Op, !length_app in Le. destruct y; [congruence|cbn in Le; lia]. }
  exists os, y, qs. split; [exact Rw|]. split; [exact Sh|]. split; [exact Os|]. split.
  { destruct (Nat.le_gt_cases (length (D.s_lives (ng j))) (length (hx_t K (px j)))) as [L|L]; [exact L|exfalso]. destruct (nth_error (D.s_lives (ng j)) (length (hx_t K (px j)))) as [l|] eqn:E; [destruct (G _ _ E); lia|apply nth_error_None in E; lia]. }
  intros n l El. destruct (G n l El) as (Ln & u & a & Eu & Ea & Im & Le). destruct (nth_error (hx_t K (px j)) n) as [t|] eqn:Et; [|apply nth_error_None in Et; lia].
  assert (Fr : forall k, k <= length (hx_t K (px j)) -> behind os k = behind (hx_t K (px j)) k).
  { intros k Lk. apply behind_len. rewrite (rw_t _ _ _ Rw), firstn_firstn, Nat.min_l by exact Lk. reflexivity. }
  exists u, a, t. split; [exact Eu|]. split; [exact Ea|]. split; [exact Im|]. split; [reflexivity|]. assert (Lt : length t = length u).
  { pose proof (Fr (S n) ltac:(lia)) as Q1. rewrite (behind_S _ _ _ Eu), (behind_S _ _ _ Et), (Fr n ltac:(lia)) in Q1. lia. }
  split; [exact Lt|]. split; [apply Fr; lia|]. rewrite (behind_S _ _ _ Et), Lt, <- (Fr n) by lia. exact Le.
Qed.
End JOINT.
