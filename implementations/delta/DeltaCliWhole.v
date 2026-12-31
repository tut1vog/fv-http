(** * IV1101 (file DeltaCliWhole): the client reads whole responses, and
      there is no desync

    [DeltaCliRead] enters what the client has of a response in part.  Here a
    response that it has read to its end is entered too, as the client's own
    parser finds it ([DeltaCliWalk.Walk], [DeltaCliWalk.WS]): [Got] of all of
    its octets, whole; [Used] of each; and [Then_], whether the client waits
    for more for the same request.

    - [ended], [close_step]: once every octet of a response is made, no step
      adds one; if the program leaves it, it is recorded with that text.  So
      the table in which it counts as over ([DeltaClose.close]) is in order;
    - [whole_there]: what the client reads whole is one response of HAProxy,
      from its begin to its end, all of it was sent, and it is for the
      request that the client counts;
    - [whole_no_desync]: with these deeds there is no desync;
    - [whole_keeps]: every deed of [DeltaCliRead] is kept.  One word is
      corrected: a response of which every octet was made was told as given
      up when the client's side ended before the program left it.

    The premises are those of [DeltaCliRead].  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser HFOctets.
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
From IVDelta Require Import DeltaSeqSafe DeltaMixHap DeltaMixJoint DeltaMixTab DeltaMixSafe DeltaMixRead DeltaRespText DeltaCliText DeltaCliRow DeltaCliWalk DeltaCliSaid DeltaRecv DeltaCliRead DeltaClose.
From IVLife Require HapRespOut RespText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation at_place := HapFwdObs.at_place.
Local Abbreviation texts := NgxFacts.texts.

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
Local Abbreviation rjs := (rj K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation jof := (rj_j K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation comes := (come K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation Wide := (Rwide K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B).
Local Abbreviation facts := (R_facts K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation parts := (r_part K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation shuts := (r_shut_ K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation asks_line := ((Front, ToServer) : conn * dir).

Local Abbreviation MixP := (mix_proxy K Kq C kf cap B).
Local Abbreviation SeqP := (seq_proxy K Kq C kf cap B).
Local Abbreviation J := (Compose.joint MixP (sq_origin cd)).
Local Abbreviation Run := (jo_run MixP (sq_origin cd) Any_client B).
Local Abbreviation Step := (jo_step MixP (sq_origin cd) Any_client).
Local Abbreviation px := (@jo_px MixP (sq_origin cd)).
Local Abbreviation xp j := (h_p (hx_b K (fx_x K (px j)))).
Local Abbreviation wrs j := (g_wr (h_log (hx_b K (fx_x K (px j))))).
Local Abbreviation lowr := (low K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation tab_l := (tab_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation tab_ := (tab_m K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation tabr := (tab_r K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation wayr := (way_r K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation rstep_ := (rstp K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B).
Local Abbreviation line_t := (conn * dir)%type.
Local Abbreviation rspF := ((Front, ToClient) : line_t).

(** ** Every octet is made *)
Definition ended (n : now) : bool := length (fill_with n) =? 0.
Definition fin_of (j : J) : bool := match fx_tail K (px j) with TNow n => ended n | _ => false end.
Lemma ended_fill n : ended n = true <-> fill n = n_t n.
Proof.
  unfold ended, fill. rewrite Nat.eqb_eq. split; [intros E; destruct (fill_with n); [apply app_nil_r|discriminate E]|intros E; apply (f_equal (@length _)) in E; rewrite length_app in E; lia].
Qed.
(** It is what [DeltaMixHap.FDone] asks. *)
Lemma ended_is x n : Got_ok n x -> ended n = true <-> Ended n.
Proof.
  unfold ended, Ended, fill_with, Got_ok. rewrite Nat.eqb_eq. destruct (n_c n) as [c|]; intros Gk.
  - split; [|intros ->; reflexivity]. destruct (cp_q c); cbn; rewrite ?length_app; try discriminate; try reflexivity. cbn. intros X. lia.
  - destruct (lg_send _ _ Gk) as (l & El & _). pose proof (lg_fits _ _ Gk) as (_ & F). unfold bound_of. rewrite El in *. rewrite repeat_length. split; [intros X; f_equal; lia|intros [= ->]; apply Nat.sub_diag].
Qed.
Lemma go_m j n : fx_tail K (px j) = TNow n -> r_go (tab_ j) = Some (Going_ (length (wrs j)) (n_for n) (length (p_out (xp j))) (n_t n) true (n_up n)).
Proof. intros E. unfold tab_m. rewrite E. cbn [ext r_go tail_go low jo_px tab_s r_l r_z]. rewrite length_map. reflexivity. Qed.
Lemma go_none j : (forall n, fx_tail K (px j) <> TNow n) -> r_go (tab_ j) = None.
Proof. intros N. unfold tab_m. cbn [ext r_go]. destruct (fx_tail K (px j)) as [|n|]; try reflexivity. destruct (N n eq_refl). Qed.
Lemma rl_now j : (forall i e, fx_tail K (px j) <> TOwn i e) -> r_l (tab_ j) Front = map (down_item (p_out (xp j))) (wrs j).
Proof. intros N. unfold tab_m. cbn [ext r_l]. destruct (fx_tail K (px j)) as [| |i e]; cbn [tail_items]; try apply app_nil_r. destruct (N i e eq_refl). Qed.
Lemma keep j j' n n' : fx_tail K (px j) = TNow n -> fx_tail K (px j') = TNow n' -> length (wrs j') = length (wrs j) -> n_for n' = n_for n -> (ended n = true -> ended n' = true /\ n_t n' = n_t n) -> (ended n = false -> ended n' = true -> n_up n = false) ->
  Close_on (fin_of j) (tab_ j) (fin_of j') (tab_ j').
Proof.
  intros E E' Lw Ef A B0. unfold fin_of. rewrite E, E'. constructor; rewrite (go_m _ _ E).
  - intros F g [= <-]. destruct (A F) as (F' & Et). left. split; [exact F'|]. eexists. split; [exact (go_m _ _ E')|]. unfold item_of. cbn. rewrite Ef, Et, Lw. auto.
  - intros F F' g [= <-]. exact (B0 F F').
Qed.
Lemma keep_none j j' : (forall n, fx_tail K (px j) <> TNow n) -> Close_on (fin_of j) (tab_ j) (fin_of j') (tab_ j').
Proof. intros N. constructor; rewrite (go_none _ N); intros; discriminate. Qed.
Lemma close_refl f T0 : Close_on f T0 f T0.
Proof. constructor; [intros F g G; left; split; [exact F|]; exists g; auto|intros -> F; discriminate F]. Qed.
Theorem close_step j j' : Run j -> Step j j' -> Close_on (fin_of j) (tab_ j) (fin_of j') (tab_ j').
Proof.
  intros R S. assert (R' : Run j') by (eapply JoStep; eassumption). destruct (fx_tail K (px j)) as [|n|i e] eqn:Et; [apply keep_none; intros n; rewrite Et; discriminate| |apply keep_none; intros n; rewrite Et; discriminate].
  destruct (low_of K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB _ R) as (_ & T0 & _). unfold Tail_ok in T0. rewrite Et in T0.
  pose proof (low_seq K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB _ R) as R1. pose proof (low_seq K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB _ R') as R2.
  assert (Sm : forall x x', fx_x K (px j) = x -> fx_x K (px j') = x' -> hxstep K Q kf cap x x' -> p_out (h_p (hx_b K x')) = p_out (h_p (hx_b K x)) -> length (wrs j') = length (wrs j)).
  { intros x x' E E' S0 Eo. rewrite E, E' in *. destruct (in_on K Q kf cap _ _ S0) as (_ & _ & _ & W). rewrite (wr_same K Kq C kf cap Any_client B LB _ _ R1 R2 W Eo). reflexivity. }
  destruct S as [c p r o x H|c p r o p' (H & Dm') H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_client jo_px jo_net jo_or] in *; try (apply (keep _ _ n n); cbn [jo_px]; auto; congruence).
  pose proof (nk_got _ _ _ T0) as Gk. destruct H; cbn [fx_tail fx_x] in *; try discriminate Et; injection Et as ->.
  - (* more *) apply (keep _ _ n (given n (waits_in (h_p (hx_b K x))) k)); cbn [jo_px fx_tail]; auto. intros F. exfalso. apply (ended_is _ _ Gk) in F. unfold Ended in F. unfold Got_ok in Gk. rewrite H0 in *. destruct (H4 : fits _ _ _) as (_ & Fk). rewrite F in Fk. lia.
  - (* read *) apply (keep _ _ n (took n c0 w d q)); cbn [jo_px fx_tail]; auto; unfold ended, fill_with; cbn [took n_c cp_q]; rewrite H0; auto; congruence.
  - (* write *) apply (keep _ _ n (gave n c0 o0 d q)); cbn [jo_px fx_tail]; auto. intros F. exfalso. apply (ended_is _ _ Gk) in F. unfold Ended in F. rewrite H0 in F. match goal with X : cstep _ _ _ _ _ |- _ => rewrite F in X; inversion X end.
  - (* the run below *) apply (keep _ _ n n); cbn [jo_px fx_tail]; auto; try congruence. match goal with X : Same_out _ _ |- _ => exact (Sm _ _ eq_refl eq_refl ltac:(eassumption) (sm_out _ _ X)) end.
  - (* over *) constructor; [|unfold fin_of; cbn [jo_px fx_tail]; discriminate]. intros F g G. right. match type of G with r_go (tab_ ?j0) = _ => rewrite (go_m j0 n eq_refl) in G end. injection G as <-. cbn [jo_px fx_x hx_b go_nth]. unfold item_of. cbn [go_no go_fin go_text].
    destruct (finishes K Q kf cap s w t n s0 T0 H H0 H3) as (_ & _ & Fo & Fw & _). pose proof (out_run K Kq C kf cap B LB _ R1) as Ou. cbn [hx_b] in Ou. rewrite rl_now by (intros; discriminate). cbn [jo_px fx_x hx_b]. rewrite Fo, Fw, map_app, nth_error_app2 by (rewrite length_map; apply le_n). rewrite length_map, Nat.sub_diag. cbn [map nth_error].
    destruct (nk_live _ _ _ T0 H) as (_ & _ & _ & _ & _ & Nf). unfold down_item. cbn [wv_no wv_fin wv_at]. rewrite Nf. f_equal. f_equal. apply (slice_place cap Any_client B LB). exists (p_out (h_p s)), []. rewrite app_nil_r. auto.
  - (* stop *) apply (keep _ _ n (stopped n)); cbn [jo_px fx_tail]; auto. destruct (nk_live _ _ _ T0 H) as (Rd & _). exact (Sm _ _ eq_refl eq_refl H0 (end_out K Q kf cap _ _ H0 (proj2 (proj2 (rd_front _ _ _ Rd))) H3)).
  - (* after *) apply (keep _ _ n n); cbn [jo_px fx_tail]; auto; try congruence. exact (Sm _ _ eq_refl eq_refl H0 (proj1 (out_stop K Kq C kf cap B LB _ _ R1 H0 (nk_up _ _ _ T0 H)))).
Qed.

(** ** The table in which it is over *)
Local Abbreviation fin_r r := (fin_of (jof r)).
Definition tab_e (r : rjs) : tab := close (fin_r r) (tabr r).
Lemma close_r r r' : Close_on (fin_r r) (tab_ (jof r)) (fin_r r') (tab_ (jof r')) -> Close_on (fin_r r) (tabr r) (fin_r r') (tabr r').
Proof. intros [A1 A2]. constructor; [exact A1|exact A2]. Qed.
Definition W_facts (h : nat -> rjs) (M : nat) : nat -> gfact -> Prop :=
  TabFact_g (fun k => tab_e (h k)) (fun k => wayr (h k)) M (m_dec K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (fun k => jof (h k)) M).
Variables (rp : RProfile) (ms : list bytes).
(** The client has read a response to its end. *)
Definition c_whole (h : nat -> rjs) (M k i a z : nat) (f : bool) : Prop := k <= M /\ exists e m v rest c, Walk rp ms (comes (h k)) e i a /\ nth_error ms i = Some m /\ Response.Resp rp false m (skipn a (comes (h k))) v rest c /\ z = length (comes (h k)) - length rest /\ f = (200 <=? rsp_status v).
Local Abbreviation c_parts := (c_part K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B rp ms).
Local Abbreviation Env_ := (Env K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B ms).
Section HIST.
Variables (h : nat -> rjs) (M : nat).
Hypotheses (A : Wide h M) (En : Env_ h M).
Local Abbreviation G := (facts h M).
Local Abbreviation E := (W_facts h M).
Local Abbreviation at_run := (rw_at K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB h M A).
Local Abbreviation r_sound := (rw_sound K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB h M A).
Lemma e_on k k' : k <= k' -> k' <= M -> On_w (tab_e (h k)) (wayr (h k)) (tab_e (h k')) (wayr (h k')).
Proof.
  intros L. induction L as [|k' L IH]; intros Lk; [apply on_w_refl|]. eapply on_w_trans; [apply IH; lia|]. apply on_close_w; [apply r_sound; lia|apply r_sound; exact Lk|exact (rw_on K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB h M A k' (Datatypes.S k') (Nat.le_succ_diag_r _) Lk)|].
  apply close_r. destruct (at_run k' ltac:(lia)) as (R & _). destruct (jpart_mix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (rq_steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A k' Lk))) as [->|S]; [apply close_refl|exact (close_step _ _ R S)].
Qed.
Theorem w_laid : Laid_g E M.
Proof.
  refine (table_laid_g _ _ M _ _ e_on _); [intros k Lk; apply sound_close_w, r_sound, Lk|]. intros p c D. destruct (m_dec_ok K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (fun k => jof (h k)) M p c D) as (Lc & X). split; [exact Lc|]. unfold tab_e. rewrite close_src. exact X.
Qed.

(** *** What was told is told, but that it is over now *)
Lemma tab_e_is k : tab_e (h k) = tabr (h k) \/ exists g, fin_r (h k) = true /\ r_go (tabr (h k)) = Some g /\ tab_e (h k) = close true (tabr (h k)).
Proof. unfold tab_e. destruct (fin_r (h k)) eqn:F; [|left; reflexivity]. destruct (r_go (tabr (h k))) as [g|] eqn:Eg; [right; eauto|left]. unfold close. rewrite Eg. reflexivity. Qed.
Lemma over_there k g : k <= M -> fin_r (h k) = true -> old G k (FGoing g) -> old E k (FGave Front (go_nth g) (go_no g) (go_at g) (go_text g) (go_fin g)).
Proof.
  intros Lk F (_ & Gg). apply tgoing in Gg. split; [exact Lk|]. apply tgave. unfold tab_e. rewrite F. unfold close. rewrite Gg. cbn [r_l]. pose proof (sw_t _ _ (r_sound k Lk)) as So. destruct (so_go _ So g Gg) as (G1 & G2 & _). cbn [trim r_l] in G1, G2.
  rewrite G1. split; [rewrite nth_error_app2, Nat.sub_diag by apply le_n; reflexivity|]. unfold txs in *. rewrite map_app, at_us_old by (rewrite length_map; apply le_n). rewrite G2. unfold DeltaFact.at_us. rewrite firstn_all2 by (rewrite length_map; apply le_n). reflexivity.
Qed.
Lemma view_but c v v' f : ViewFact c v f -> (forall p i a t fin, f <> FGave c p i a t fin) -> v_ask v' = v_ask v -> v_asked v' = v_asked v -> v_rsp v' = v_rsp v -> v_got v' = v_got v -> v_put v' = v_put v -> v_took v' = v_took v ->
  v_read v' = v_read v -> v_shut v' = v_shut v -> v_end v' = v_end v -> v_left v' = v_left v -> ViewFact c v' f.
Proof. intros F N E1 E2 E3 E4 E5 E6 E7 E8 E9 E10. destruct F; try (rewrite <- ?E1, <- ?E2, <- ?E3, <- ?E4; constructor; congruence). destruct (N _ _ _ _ _ eq_refl). Qed.
Lemma fact_on k f : old G k f -> (forall g, f <> FGoing g) -> old E k f.
Proof.
  intros (Lk & X) N. split; [exact Lk|]. destruct (tab_e_is k) as [Eq|(g & F & Eg & Eq)]; [cbv beta; change (tab_e (h k)) with (tab_e (h k)) in *; destruct X as [c f V0|g Gg|p c D0 Lc|i j Nf|f Ef]; [apply (TF_view _ _ _ c); cbv beta; rewrite Eq; exact V0|destruct (N g eq_refl)|apply TF_from; assumption|apply TF_fwd; cbv beta; rewrite Eq; exact Nf|apply (TF_framed _ _ _ f); cbv beta; rewrite Eq; exact Ef]|].
  destruct X as [c f V0|g0 Gg|p c D0 Lc|i j Nf|f Ef]; [|destruct (N g0 eq_refl)|apply TF_from; assumption|apply TF_fwd; cbv beta; rewrite Eq; unfold close; rewrite Eg; exact Nf|apply (TF_framed _ _ _ f); cbv beta; rewrite Eq; unfold close; rewrite Eg; exact Ef].
  destruct c; [|apply (TF_view _ _ _ Back); cbv beta; rewrite Eq; unfold close; rewrite Eg; exact V0].
  assert (Gv : forall p i a t fin, f = FGave Front p i a t fin -> TabFact (fun k0 => tab_e (h k0)) (m_dec K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (fun k0 => jof (h k0)) M) k f).
  { intros p i a t fin ->. assert (V1 : TabFact (fun k0 => tabr (h k0)) (m_dec K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (fun k0 => jof (h k0)) M) k (FGave Front p i a t fin)) by exact (TF_view _ _ _ Front _ V0).
    apply tgave in V1 as (E1 & ->). apply tgave. rewrite Eq. unfold close. rewrite Eg. cbn [r_l]. split; [exact (nth_more _ _ _ _ E1)|]. unfold txs. rewrite map_app, at_us_old; [reflexivity|]. rewrite length_map. apply Nat.lt_le_incl. exact (nth_lt _ _ _ E1). }
  assert (Dg : (exists p i a t fin, f = FGave Front p i a t fin) \/ forall p i a t fin, f <> FGave Front p i a t fin) by (destruct V0; first [left; do 5 eexists; reflexivity|right; intros; discriminate]).
  destruct Dg as [(p & i & a & t & fin & Ef)|Ng]; [exact (Gv _ _ _ _ _ Ef)|]. apply (TF_view _ _ _ Front). apply (view_but _ _ _ _ V0 Ng); cbv beta; rewrite Eq; unfold close; rewrite Eg; reflexivity.
Qed.
Lemma sent_back k c w z : old E k (FSent c w z) -> old G k (FSent c w z).
Proof.
  intros (Lk & X). split; [exact Lk|]. apply tsent in X. subst z. apply tsent. destruct (tab_e_is k) as [->|(g & _ & Eg & ->)]; [reflexivity|]. unfold close. rewrite Eg. destruct w; reflexivity.
Qed.
Lemma under_on k p : G k (Under p) <-> E k (Under p).
Proof. unfold R_facts, W_facts, TabFact_g, tab_e, base. rewrite close_us. reflexivity. Qed.
Lemma ask_on k c i a m b : Ask_ G k c i a m b -> Ask_ E k c i a m b.
Proof. intros [O|u U]; [apply K_all, fact_on; [exact O|discriminate]|apply (K_part _ _ _ _ _ _ u), under_on, U]. Qed.
Lemma stands_on c i q : Stands (old G) c i q -> Stands (old E) c i q.
Proof. intros [X|(k0 & j & a0 & Ei & F)]; [left; exact X|right]. exists k0, j, a0. split; [exact Ei|]. apply fact_on; [exact F|discriminate]. Qed.
Lemma going_on k g : k <= M -> old G k (FGoing g) -> old E k (FGoing g) \/ fin_r (h k) = true /\ old E k (FGave Front (go_nth g) (go_no g) (go_at g) (go_text g) (go_fin g)).
Proof.
  intros Lk Gg. destruct (fin_r (h k)) eqn:F; [right; split; [reflexivity|exact (over_there k g Lk F Gg)]|left]. destruct Gg as (_ & Gg). split; [exact Lk|]. apply tgoing in Gg. apply tgoing. unfold tab_e. rewrite F. exact Gg.
Qed.
(** *** The parts *)
Lemma e_ask k c i a z : c_parts h M k c ToServer i a z -> exists m b s, Ask_ E k c i a m b /\ old E k (FSent c ToServer s) /\ a < z <= a + m /\ z <= length s.
Proof.
  intros [P|((_ & _ & X) & _)]; [|discriminate X]. destruct (r_ask K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB h M A k c i a z P) as (m & b & s & X & S & R).
  exists m, b, s. split; [apply ask_on, X|]. split; [apply fact_on; [exact S|discriminate]|exact R].
Qed.
Lemma e_rsp k c i a z : c_parts h M k c ToClient i a z -> exists s, old E k (FSent c ToClient s) /\ a < z <= length s /\
  ((exists p t fin, old E k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ old E k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g)).
Proof.
  intros P. assert (X : exists s, old G k (FSent c ToClient s) /\ a < z <= length s /\ ((exists p t fin, old G k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ old G k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g))).
  { destruct P as [P|((Lk & -> & _) & P)]; [exact (r_rsp K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB h M A k c i a z P)|].
    exact (cli_part K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB rp ms h M A En k i a z Lk P). }
  destruct X as (s & S & R & [(p & t & fin & Gv & Lz)|(g & -> & Gg & E1 & E2 & Lz)]); exists s; (split; [apply fact_on; [exact S|discriminate]|]); (split; [exact R|]).
  - left. exists p, t, fin. split; [apply fact_on; [exact Gv|discriminate]|exact Lz].
  - destruct (going_on k g (proj1 S) Gg) as [X|(_ & X)]; [right; exists g; auto|left]. rewrite E1, E2 in X. eauto 6.
Qed.
Lemma e_stop k k' c z z' : shuts h k c -> old E k (FSent c ToServer z) -> old E k' (FSent c ToServer z') -> length z' <= length z.
Proof. intros S X Y. apply sent_back in X, Y. exact (r_stop K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB h M A k k' c z z' S X Y). Qed.

(** *** Read whole *)
Theorem whole_there k i a z f : c_whole h M k i a z f -> exists p t s, old E k (FGave Front p i a t f) /\ old E k (FSent Front ToClient s) /\ z = a + length t /\ z <= length s.
Proof.
  intros (Lk & e & m & v & rest & c & W & Em & Rs & Ez & Ef). destruct (at_run k Lk) as (R & Eo). destruct (En k Lk) as (T1 & T2).
  pose proof (told K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB ms _ R T1 T2) as T. pose proof (row_front K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB _ R) as Rf.
  set (out := fx_out K (jo_px (jof (h k)))) in *. set (e0 := rj_e K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (h k)) in *. destruct Eo as [_ E2 E3 _]. change (e_got e0 <= e_sent e0) in E2. change (e_sent e0 <= length out) in E3.
  assert (Ec : comes (h k) = firstn (e_got e0) out) by reflexivity.
  assert (Fr : starts (comes (h k)) (concat (txs (L_of K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (jof (h k)))))).
  { destruct Rf as (y & ->). rewrite Ec. exists (skipn (e_got e0) out ++ y). rewrite app_assoc, firstn_skipn. reflexivity. }
  destruct (whole_row rp ms _ _ T Fr _ _ _ _ _ _ _ W Em Rs) as (t & Ep & Ea & Lz & Le). rewrite <- Ez in Lz. assert (Lc : a + length t <= e_got e0) by (rewrite Ec, length_firstn in Le; lia).
  assert (Se : old G k (FSent Front ToClient (firstn (e_sent e0) out))) by (split; [exact Lk|]; apply tsent; reflexivity).
  exists e, t, (firstn (e_sent e0) out). split; [|split; [apply fact_on; [exact Se|discriminate]|split; [exact Lz|rewrite length_firstn; lia]]].
  set (j := jof (h k)) in *. set (T0 := tab_ j). set (bs := map (down_item (p_out (xp j))) (wrs j)) in *.
  assert (Lo : L_of K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B j = bs ++ last_item (fx_tail K (jo_px j))) by reflexivity. rewrite Lo in *.
  assert (Rl : r_l T0 Front = bs ++ tail_items (fx_tail K (jo_px j))) by reflexivity.
  assert (Old : fx_tail K (jo_px j) = fx_tail K (jo_px j) -> nth_error (r_l T0 Front) e = Some (i, 200 <=? rsp_status v, t) -> a = at_us (txs (r_l T0 Front)) e -> old E k (FGave Front e i a t f)).
  { intros _ X1 X2. apply fact_on; [|discriminate]. split; [exact Lk|]. apply tgave. rewrite Ef. split; [exact X1|exact X2]. }
  destruct (fx_tail K (jo_px j)) as [|n|i0 x] eqn:Et; cbn [last_item tail_items] in *; [apply (Old eq_refl); rewrite Rl; assumption| |apply (Old eq_refl); rewrite Rl; assumption].
  destruct (Nat.lt_ge_cases e (length bs)) as [Lp|Lp].
  - apply (Old eq_refl); rewrite Rl, app_nil_r; [rewrite nth_error_app1 in Ep by exact Lp; exact Ep|]. rewrite Ea. unfold at_us, txs. rewrite map_app, firstn_app, length_map, (proj2 (Nat.sub_0_le e _)) by lia. cbn [firstn]. rewrite app_nil_r. reflexivity.
  - rewrite nth_error_app2 in Ep by exact Lp. destruct (e - length bs) as [|q] eqn:Q0; [|destruct q; discriminate Ep]. injection Ep as Ei Ev Ett.
    assert (Eb : a = length (p_out (xp j))).
    { rewrite Ea. replace e with (length bs) by lia. unfold at_us, txs. rewrite map_app, firstn_app, length_map, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r, firstn_all2 by (rewrite length_map; apply le_n). exact (f_equal (@length _) (base_text K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB j R)). }
    assert (Lt : length out = length (p_out (xp j)) + length (n_t n)) by (unfold out, fx_out; rewrite Et; apply length_app).
    assert (Fe : ended n = true) by (unfold ended; apply Nat.eqb_eq; rewrite <- Ett in Lc; unfold fill in Lc; rewrite length_app in Lc; lia).
    assert (Ff : fin_r (h k) = true) by (unfold fin_of; fold j; rewrite Et; exact Fe).
    assert (Gg : old G k (FGoing (Going_ (length (wrs j)) (n_for n) (length (p_out (xp j))) (n_t n) true (n_up n)))) by (split; [exact Lk|]; apply tgoing; exact (go_m j n Et)).
    pose proof (over_there k _ Lk Ff Gg) as X. cbn [go_nth go_no go_at go_text go_fin] in X. rewrite Ei, <- Eb, <- (proj1 (ended_fill n) Fe), Ett in X. replace e with (length (wrs j)) by (rewrite <- (length_map (down_item (p_out (xp j))) (wrs j)); fold bs; lia). assert (Ft : f = true) by (rewrite Ef; symmetry; exact Ev). rewrite Ft. exact X.
Qed.

(** ** What the programs and the client did, and no desync *)
Definition w_all : TRDesync.deed line_t -> Prop := Did_w E (c_parts h M) (shuts h) (c_whole h M).
Definition W_deeds (d : TRDesync.deed line_t) : Prop := w_all d /\ ~ Of_client d.
Definition W_took (l : line_t) (x : nat) (n : xid) : Prop := Took_w E (c_parts h M) (c_whole h M) l x n /\ l <> asks_line.
Definition W_unsent (l : line_t) (x : nat) : Prop := TRHistMade.Nowhere W_deeds l x /\ l <> asks_line.
Theorem whole_no_desync : ~ TRUnits.Desync_u W_deeds W_took W_unsent.
Proof.
  intros D. apply (no_desync_w E M (c_parts h M) (shuts h) (c_whole h M) w_laid e_ask e_rsp e_stop whole_there). apply TRUnits.desync_u_is in D. apply TRUnits.desync_u_is.
  destruct D as [D|(l & x & n & (T & _) & (N & Nl))]; [left; refine (TRDesync.desync_more _ _ _ D); intros d (X & _); exact X|right]. exists l, x, n. split; [exact T|]. intros a z e D. apply (N a z e). split; [exact D|exact Nl].
Qed.
(** The complete read is entered, with each octet and with how it goes on. *)
Theorem whole_got k i a z f : c_whole h M k i a z f -> W_deeds (TRDesync.Got rspF a z true) /\ W_deeds (TRDesync.Then_ true (rspF, a) (if f then TRDesync.Ends_ else TRDesync.Goes_on)) /\
  (forall x, a <= x < z -> W_deeds (TRDesync.Used (rspF, x) (who Front i)) /\ W_took rspF x (who Front i)) /\ W_deeds (TRDesync.Put rspF a z TRDesync.Over).
Proof.
  intros W. split; [split; [exact (DW_got _ _ _ _ _ _ _ _ _ W)|exact (fun X => X)]|]. split; [split; [exact (DW_then _ _ _ _ _ _ _ _ _ W)|exact (fun X => X)]|]. split.
  - intros x Lx. split; [split; [exact (DW_used _ _ _ _ _ _ _ _ _ _ W Lx)|exact (fun X => X)]|split; [|discriminate]]. right. split; [reflexivity|]. exists k, i, a, z, f. auto.
  - destruct (whole_there _ _ _ _ _ W) as (p & t & s & Gv & S & -> & Ls). split; [|discriminate]. destruct (lg_rsp _ _ w_laid _ _ _ _ _ _ _ _ _ _ _ _ _ Gv Gv) as (N & _).
    apply DW_g, DG_old, DA_did, DH_did. pose proof (D_gave _ _ _ _ _ _ _ _ _ Gv S ltac:(lia)) as D. unfold done_of in D. rewrite (proj2 (Nat.leb_le _ _) Ls), Nat.min_l in D by exact Ls. exact D.
Qed.
(** Nothing that was told is lost; what was given up after its last octet was
    made is over. *)
Theorem whole_keeps d : C_deeds K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B rp ms h M d ->
  W_deeds d \/ exists k g z e e', d = TRDesync.Put rspF (go_at g) z e /\ k <= M /\ fin_r (h k) = true /\ old G k (FGoing g) /\ W_deeds (TRDesync.Put rspF (go_at g) z e').
Proof.
  intros (D & N). assert (Up : forall d0, Did_g E (c_parts h M) (shuts h) d0 -> ~ Of_client d0 -> W_deeds d0) by (intros d0 X Y; split; [apply DW_g, X|exact Y]).
  destruct D as [d [d0 [d1 D|k c w i a z P0|k c i a z x P0 R]|c i a e (k & n & z & P & Z & Ab & X)]|k c i a m u z U Z0|k c i a m u U|k k' i j a m u q W U Sq].
  - assert (Dd : forall d2, Did (old E) d2 -> ~ Of_client d2 -> W_deeds d2) by (intros d2 X Y; apply Up; [apply DG_old, DA_did, DH_did, X|exact Y]).
    assert (Fo : forall k f, old G k f -> (forall g, f <> FGoing g) -> old E k f) by exact fact_on.
    destruct D; try (left; apply Dd; [econstructor; first [eassumption|apply stands_on; eassumption|eapply Fo; [eassumption|discriminate]]|exact N]).
    + (* under way *) destruct (going_on k g (proj1 H) H) as [X|(F & X)]; [left; apply Dd; [eapply D_going; [exact X|apply Fo; [eassumption|discriminate]|assumption]|exact N]|right].
      eexists k, g, _, _, _. split; [reflexivity|]. split; [exact (proj1 H)|]. split; [exact F|]. split; [exact H|]. apply Dd; [eapply D_gave; [exact X|apply Fo; [eassumption|discriminate]|assumption]|discriminate].
    + destruct (going_on k g (proj1 H) H) as [X|(F & X)]; left; (apply Dd; [|exact N]); [eapply D_made_on; [exact X|apply stands_on; assumption]|eapply D_made; [exact X|apply stands_on; assumption]].
    + destruct (going_on k' g (proj1 H0) H0) as [X|(F & X)]; left; (apply Dd; [|exact N]); [eapply D_passed_on; [apply Fo; [eassumption|discriminate]|exact X|apply Fo; [eassumption|discriminate]|apply stands_on; assumption]|eapply D_passed; [apply Fo; [eassumption|discriminate]|exact X|apply Fo; [eassumption|discriminate]|apply stands_on; assumption]].
  - left. apply Up; [apply DG_old, DA_did; exact (DH_got _ _ _ _ _ _ _ _ P0)|exact N].
  - left. apply Up; [apply DG_old, DA_did; eapply DH_used; eassumption|exact N].
  - left. apply Up; [|exact N]. apply DG_old, (DA_up _ _ _ c i a e). exists k, n, z. split; [apply fact_on; [exact P|discriminate]|]. split; [apply fact_on; [exact Z|discriminate]|auto].
  - left. apply Up; [|exact N]. eapply DG_put; [apply under_on; exact U|apply fact_on; [exact Z0|discriminate]].
  - left. apply Up; [|exact N]. eapply DG_asked. apply under_on. exact U.
  - left. apply Up; [|exact N]. eapply DG_behalf; [apply fact_on; [exact W|discriminate]|apply under_on; exact U|apply stands_on; exact Sq].
Qed.
End HIST.
End MIX.
