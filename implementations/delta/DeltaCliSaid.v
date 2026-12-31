(** * IV1091 (file DeltaCliSaid): the row of texts that the client gets

    In the runs of [mix_proxy] with nginx, with any number of requests,
    responses under way, and refusals:

    - [L_of j]: the texts that HAProxy wrote for the client, each with the
      number of its request; a response under way stands there with its
      content filled up to the length that its head announced ([fill]);
    - [Tells], [Own_ok]: what is asked of the client's side.  [ms] are the
      methods that the client has in mind.  [Tells]: a message that HAProxy
      sent on for request [i] begins with the method [i] of the client, as
      far as that message was written.  [Own_ok]: a text that HAProxy made
      by itself is one final response for the method of that request.  Of
      these texts the model says nothing else, so this is a premise, and it
      is one of the open points of the report;
    - [told]: under these two each text of the row is one response, by the
      strict grammar, for the method of its request ([DeltaCliWalk.Told]);
    - [row_front]: what HAProxy wrote is a front part of the row.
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
From IVDelta Require Import DeltaCover DeltaWhose DeltaDuo DeltaJoint DeltaFact DeltaLaid DeltaTable DeltaPend DeltaPendTab.
From IVDelta Require Import DeltaAnySpans DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkRead DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqNow DeltaSeqHead DeltaSeqNgx DeltaSeqRead DeltaSeqJoint DeltaSeqAns DeltaSeqCut DeltaSeqTab DeltaSeqHalf.
From DMJoint Require PartRead.
From IVDelta Require Import DeltaSeqSafe DeltaMixHap DeltaMixJoint DeltaMixTab DeltaMixRead DeltaRespText DeltaRespPart DeltaChunkOut DeltaCliText DeltaCliRow DeltaCliWalk.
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
Local Abbreviation SeqP := (seq_proxy K Kq C kf cap B).
Local Abbreviation MixP := (mix_proxy K Kq C kf cap B).
Local Abbreviation J := (Compose.joint MixP (sq_origin cd)).
Local Abbreviation Run := (jo_run MixP (sq_origin cd) Cl B).
Local Abbreviation Step := (jo_step MixP (sq_origin cd) Cl).
Local Abbreviation px := (@jo_px MixP (sq_origin cd)).
Local Abbreviation ng := (@jo_or MixP (sq_origin cd)).
Local Abbreviation lowr := (low K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation RunS := (jo_run SeqP (sq_origin cd) Any_client B).
Local Abbreviation StepS := (jo_step SeqP (sq_origin cd) Any_client).
Local Abbreviation tab_l := (tab_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation way_l := (way_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation xp j := (h_p (hx_b K (fx_x K (px j)))).
Local Abbreviation xg j := (h_log (hx_b K (fx_x K (px j)))).

Local Abbreviation rds x := (g_rd (h_log (hx_b K x))).
Local Abbreviation Read_o := (Read_m V Call Disp PCall KA K0).
Local Abbreviation wrs j := (g_wr (xg j)).

(** ** Who is asked, and for which method: the response under way *)
Definition Tail_no (j : J) : Prop := match fx_tail K (px j) with TNone => Logic.True | TNow n => n_for n = wfins (wrs j) | TOwn i _ => i = wfins (wrs j) end.
Theorem tail_no j : Run j -> Tail_no j.
Proof.
  induction 1 as [p o -> Io Co|j j' R I S]; [exact Logic.I|]. assert (R' : Run j') by (eapply JoStep; eassumption).
  pose proof (low_seq K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ R) as R1. pose proof (low_seq K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ R') as R2.
  pose proof (nos_run K Kq C kf cap B LB _ R2) as N2. pose proof (nos_run K Kq C kf cap B LB _ R1) as N1. destruct (low_of K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ R') as (_ & T' & _). destruct (low_of K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ R) as (_ & T0 & _).
  assert (Live : forall n, fx_tail K (px j') = TNow n -> n_up n = false -> Tail_no j').
  { intros n E U. unfold Tail_no, Tail_ok in *. rewrite E in *. destruct (nk_live _ _ _ T' U) as (Rd & _ & _ & _ & _ & ->). destruct (rd_front _ _ _ Rd) as (F1 & F2 & _). pose proof (no_busy _ _ N2 ltac:(rewrite F1; discriminate)) as X. rewrite F2 in X. rewrite <- X. reflexivity. }
  assert (Sm : forall x x', fx_x K (px j) = x -> fx_x K (px j') = x' -> hxstep K Q kf cap x x' -> p_out (h_p (hx_b K x')) = p_out (h_p (hx_b K x)) -> wrs j' = wrs j).
  { intros x x' E E' S0 Eo. rewrite E, E' in *. destruct (in_on K Q kf cap _ _ S0) as (_ & _ & _ & W). exact (wr_same K Kq C kf cap Cl B LB _ _ R1 R2 W Eo). }
  destruct S as [c p r o x H|c p r o p' (H & Dm') H1 H2|c p r o x H|c p r o o' H H1]; unfold Tail_no in *; cbn [jo_client jo_px jo_net jo_or] in *; auto.
  destruct H; cbn [fx_tail fx_x] in *; auto; try (eapply Live; [reflexivity|assumption]); try (eapply Live; [reflexivity|reflexivity]).
  - rewrite (Sm _ _ eq_refl eq_refl H0 (end_out K Q kf cap _ _ H0 (proj2 (proj2 (rd_front _ _ _ (proj1 (nk_live _ _ _ T0 H))))) H3)). exact I.
  - rewrite (Sm _ _ eq_refl eq_refl H0 (proj1 (out_stop K Kq C kf cap B LB _ _ R1 H0 (nk_up _ _ _ T0 H)))). exact I.
  - destruct (H : Refuses _ _) as (_ & F1 & F2 & _). rewrite (Sm _ _ eq_refl eq_refl H3 (end_out K Q kf cap _ _ H3 F2 H4)). symmetry. exact (no_idle _ _ N1 F2 F1).
  - rewrite (Sm _ _ eq_refl eq_refl H (proj1 (out_stop K Kq C kf cap B LB _ _ R1 H (proj2 T0)))). exact I.
Qed.
Definition Tail_m (j : J) : Prop := match fx_tail K (px j) with TNow n => exists ev r, nth_error (D.s_resp (ng j)) (n_rd n) = Some ev /\ Wtext (n_m n) r (D.e_text ev) /\ O.resp_ok r /\ Read_o (ng j) (n_no n) (n_m n) /\ n_m n <> s_CONNECT | _ => Logic.True end.
Theorem tail_m j : Run j -> Tail_m j.
Proof.
  induction 1 as [p o -> Io Co|j j' R I S]; [exact Logic.I|]. destruct (low_of K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ R) as (I1 & _ & _). destruct S as [c p r o x H|c p r o p' (H & Dm') H1 H2|c p r o x H|c p r o o' H H1]; unfold Tail_m in *; cbn [jo_client jo_px jo_net jo_or] in *; auto.
  - assert (Hd : forall x a m, fx_x K p = x -> Ready (h_p (hx_b K x)) a m -> waits_in (h_p (hx_b K x)) <> [] -> (exists h, opens m (waits_in (h_p (hx_b K x))) = Some h \/ copens m (waits_in (h_p (hx_b K x))) = Some h) ->
      exists ev r0, nth_error (D.s_resp o) (length (rds x)) = Some ev /\ Wtext m r0 (D.e_text ev) /\ O.resp_ok r0 /\ Read_o o (no_msg (p_back (h_p (hx_b K x)))) m /\ m <> s_CONNECT).
    { intros x a m Ex Rd Nw (h & Oh). destruct (next_here K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB _ a m I1) as (ev & z & u & X1 & X2 & X3 & X4 & X5); [cbn [low jo_px]; rewrite Ex; exact Rd|cbn [low jo_px]; rewrite Ex; exact Nw|]. cbn [low jo_px jo_or] in *. rewrite Ex in *.
      destruct (D.e_final ev); [destruct X5 as (r0 & Y1 & Y2 & Y3 & Y4 & Y5); exists ev, r0; split; [exact X1|]; split; [exact Y2|]; split; [exact Y1|]; split; [exact (conj Y4 Y5)|exact Y3]|].
      exfalso. rewrite X5 in X4. destruct Oh as [Oh|Oh]; [destruct (opens_more _ _ _ z Oh) as (Oh' & _); rewrite X4, opens_100 in Oh'|destruct (copens_more _ _ _ z Oh) as (Oh' & _); rewrite X4, copens_100 in Oh']; discriminate Oh'. }
    destruct H; cbn [fx_tail fx_x] in *; auto; (eapply Hd; [reflexivity|eassumption| |eauto]); intros Q; [destruct (opens_more _ _ _ [] H0) as (_ & Lh & _)|destruct (copens_more _ _ _ [] H0) as (_ & Lh & _)]; rewrite Q in Lh; cbn in Lh; lia.
  - destruct (fx_tail K p); auto. destruct I as (ev & r0 & X1 & X2 & X3 & X5 & X6). exists ev, r0. destruct (sq_resp _ _ _ _ _ _ _ _ _ _ _ _ H) as (y & ->). split; [rewrite nth_error_app1; [exact X1|apply nth_error_Some; congruence]|]. split; [exact X2|]. split; [exact X3|]. split; [|exact X6]. exact (grown_step V Call Disp PCall KA IR BR CR K0 Expects _ _ H _ _ X5).
Qed.

(** ** The row *)
Definition bound_of (h : ohead) : nat := match oh_bound h with BLen n => n | BEnd => 0 end.
(** Octets that end a content in chunks from where the writer is. *)
Definition rest_out (q : xst) : bytes := match q with XSize => (x30 :: crlf) ++ crlf | XOct k => repeat x61 k ++ crlf ++ (x30 :: crlf) ++ crlf | XCr => crlf ++ (x30 :: crlf) ++ crlf | XTlr => crlf | XDone => [] end.
Lemma rest_run q : live q -> exists d, crun q (rest_out q) d [] XDone.
Proof.
  intros Lv. assert (Z : crun XTlr crlf [] [] XDone) by exact (CRS _ _ [] [] _ _ _ _ _ C_over (CR0 _)).
  assert (S : crun XSize ((x30 :: crlf) ++ crlf) [] [] XDone) by exact (CRS _ _ [] [] _ _ _ _ _ C_zero Z).
  assert (Q : crun XCr (crlf ++ (x30 :: crlf) ++ crlf) [] [] XDone) by exact (CRS _ _ [] [] _ _ _ _ _ C_cr S).
  destruct q as [|k| | |]; [exists []; exact S| |exists []; exact Q|exists []; exact Z|exists []; constructor].
  destruct k as [|k]; [destruct (Lv eq_refl)|]. pose proof (C_oct (repeat x61 (Datatypes.S k)) (Datatypes.S k) ltac:(discriminate) ltac:(rewrite repeat_length; lia)) as T. rewrite repeat_length, Nat.eqb_refl in T.
  eexists. exact (CRS _ _ _ [] _ _ _ _ _ T Q).
Qed.
Definition fill_with (n : now) : bytes := match n_c n with None => repeat Byte.x00 (bound_of (n_h n) - n_k n) | Some c => rest_out (cp_q c) end.
Definition fill (n : now) : bytes := n_t n ++ fill_with n.
Definition last_item (t : tail) : list item := match t with TNone => [] | TNow n => [(n_for n, true, fill n)] | TOwn i e => [(i, true, e)] end.
Definition L_of (j : J) : list item := map (down_item (p_out (xp j))) (wrs j) ++ last_item (fx_tail K (px j)).
Lemma places_all z l : forall a, Contig a (map wv_at l) (length z) -> concat (map (fun w => at_place z (wv_at w)) l) = skipn a z.
Proof.
  induction l as [|w l IH]; intros a H; cbn [map Contig concat] in *; [subst; symmetry; apply skipn_all|]. destruct (wv_at w) as (b, c). destruct H as (-> & L & H). rewrite (IH _ H). unfold at_place. cbn [fst snd]. replace c with ((c - a) + a) at 2 by lia. rewrite <- List.skipn_skipn. apply firstn_skipn.
Qed.
Lemma base_text j : Run j -> concat (txs (map (down_item (p_out (xp j))) (wrs j))) = p_out (xp j).
Proof.
  intros R. pose proof (out_run K Kq C kf cap B LB _ (low_seq K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ R)) as Ou. pose proof (ou_at _ _ Ou) as Ct. destruct (out_places _ _ 0 Ct) as (O1 & _). rewrite O1. exact (places_all _ _ 0 Ct).
Qed.
Theorem row_front j : Run j -> starts (fx_out K (px j)) (concat (txs (L_of j))).
Proof.
  intros R. unfold L_of, txs. rewrite map_app, concat_app. change (starts (fx_out K (px j)) (concat (txs (map (down_item (p_out (xp j))) (wrs j))) ++ concat (txs (last_item (fx_tail K (px j)))))). rewrite (base_text j R). unfold fx_out, h_out. destruct (fx_tail K (px j)) as [|n|i e]; cbn [last_item txs map concat snd tail_text]; rewrite ?app_nil_r.
  - apply starts_refl.
  - exists (fill_with n). unfold fill. rewrite <- app_assoc. reflexivity.
  - apply starts_refl.
Qed.
Variable ms : list bytes.
Definition Tells (j : J) : Prop := Forall (fun m => ~ In SP m) ms /\ forall k i m, nth_error (g_for (xg j)) k = Some i -> nth_error ms i = Some m ->
  starts (firstn (S (length m)) (skipn (length (concat (firstn k (hx_t K (fx_x K (px j)))))) (b_put (p_back (xp j))))) (m ++ [SP]).
Definition Own_text (i : nat) (t : bytes) : Prop := forall m, nth_error ms i = Some m -> exists s, 200 <= s /\ Strict m t s.
Definition Own_ok (j : J) : Prop := (forall w, In w (wrs j) -> wv_fin w = true -> wv_src w = None -> Own_text (wv_no w) (at_place (p_out (xp j)) (wv_at w))) /\
  match fx_tail K (px j) with TOwn i e => Own_text i e | _ => Logic.True end.
Lemma one_word (m m0 x : bytes) : ~ In SP m -> ~ In SP m0 -> starts (firstn (S (length m)) (m0 ++ SP :: x)) (m ++ [SP]) -> m0 = m.
Proof.
  intros N N0 (z & E). revert m0 N0 E. induction m as [|a m IH]; intros [|b m0] N0 E; cbn [app length firstn] in E.
  - reflexivity.
  - injection E as E _. exfalso. apply N0. left. symmetry. exact E.
  - injection E as E _. exfalso. apply N. left. exact E.
  - injection E as -> E. f_equal. apply IH; [intros I; apply N; right; exact I|intros I; apply N0; right; exact I|exact E].
Qed.
Lemma same_meth j k i m m0 : Run j -> Tells j -> Read_o (ng j) k m0 -> nth_error (g_for (xg j)) k = Some i -> nth_error ms i = Some m -> m0 = m.
Proof.
  intros R (T1 & T2) Rd Ef Em. destruct (low_of K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ R) as (I1 & _).
  destruct (read_sent K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB _ k m0 I1 Rd) as (N0 & w & Ew). specialize (T2 k i m Ef Em). cbn [low jo_px] in Ew. rewrite Ew in T2. rewrite Forall_forall in T1. exact (one_word m m0 w (T1 _ (nth_error_In _ _ Em)) N0 T2).
Qed.
Lemma slice_place z t p : Slice z t p -> at_place z p = t.
Proof. intros (a & b & -> & ->). unfold at_place. cbn [fst snd]. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. replace (length a + length t - length a) with (length t) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. apply app_nil_r. Qed.
Lemma ends_base z l : ends_ (map (down_item z) l) = wfins l.
Proof. unfold ends_, wfins. induction l as [|w l IH]; [reflexivity|]. cbn. destruct (wv_fin w); cbn; rewrite IH; reflexivity. Qed.
Theorem told j : Run j -> Tells j -> Own_ok j -> Told ms (L_of j).
Proof.
  intros R Tl (W1 & W2). destruct (low_of K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ R) as (I1 & T0 & _). pose proof (low_seq K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ R) as R1.
  pose proof (kept K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB _ I1) as [_ Kw]. pose proof (nos_run K Kq C kf cap B LB _ R1) as Ns. pose proof (pair_seq K Kq C kf cap B _ R1) as Pa. pose proof (tail_no j R) as Tn. pose proof (tail_m j R) as Tm.
  rewrite Forall_forall in Kw. cbn [low jo_px jo_or] in Kw. set (base := map (down_item (p_out (xp j))) (wrs j)) in *.
  assert (Lb : length base = length (wrs j)) by apply length_map.
  assert (Old : forall p i f t, nth_error base p = Some (i, f, t) -> exists w, nth_error (wrs j) p = Some w /\ In w (wrs j) /\ i = wv_no w /\ f = wv_fin w /\ t = at_place (p_out (xp j)) (wv_at w)).
  { intros p i f t E. unfold base in E. rewrite nth_error_map in E. destruct (nth_error (wrs j) p) as [w|] eqn:Ew; [|discriminate E]. injection E as <- <- <-. exists w. split; [reflexivity|]. split; [exact (nth_error_In _ _ Ew)|auto]. }
  assert (New : forall p i f t, nth_error (L_of j) p = Some (i, f, t) -> nth_error base p = Some (i, f, t) /\ p < length base \/ p = length base /\ last_item (fx_tail K (px j)) = [(i, f, t)] /\ f = true).
  { intros p i f t E. unfold L_of in E. fold base in E. destruct (Nat.lt_ge_cases p (length base)) as [Lp|Lp]; [left; rewrite nth_error_app1 in E by exact Lp; auto|right]. rewrite nth_error_app2 in E by exact Lp.
    destruct (fx_tail K (px j)) as [|n|i0 e]; cbn [last_item] in *; destruct (p - length base) as [|q] eqn:Q0; try discriminate E; try (destruct q; discriminate E); injection E as <- <- <-; (split; [lia|auto]). }
  split.
  - intros p i f t E. destruct (New _ _ _ _ E) as [(E1 & Lp)|(-> & El & ->)].
    + destruct (Old _ _ _ _ E1) as (w & Ew & Iw & -> & -> & ->). split.
      * rewrite (no_each _ _ Ns _ _ Ew). unfold L_of. fold base. rewrite firstn_app, (proj2 (Nat.sub_0_le p _)) by lia. cbn [firstn]. rewrite app_nil_r. unfold base. rewrite firstn_map. symmetry. apply ends_base.
      * destruct (Kw _ Iw) as (t & Sl & Nt & _). rewrite (slice_place _ _ _ Sl). exact Nt.
    + assert (Ef : firstn (length base) (L_of j) = base) by (unfold L_of; fold base; rewrite firstn_app, firstn_all, Nat.sub_diag; cbn [firstn]; apply app_nil_r). rewrite Ef. unfold base at 1. rewrite ends_base. unfold Tail_no, Tail_ok in *.
      destruct (fx_tail K (px j)) as [|n|i0 e]; [discriminate El| |]; injection El as <- <-; (split; [exact Tn|]); [|exact (proj1 T0)].
      unfold fill. pose proof (got_some _ _ (nk_got _ _ _ T0)) as Lt. destruct (n_t n); [cbn in Lt; lia|discriminate].
  - intros p i f t m E Em. destruct (New _ _ _ _ E) as [(E1 & Lp)|(-> & El & ->)].
    + destruct (Old _ _ _ _ E1) as (w & Ew & Iw & -> & -> & ->). destruct (Kw _ Iw) as (t & Sl & Nt & H). rewrite (slice_place _ _ _ Sl). destruct (wv_fin w) eqn:Fw.
      * destruct (wv_src w) as [m0|] eqn:Sw.
        -- destruct (H _ eq_refl) as (e & mt & code & X1 & X2 & X3 & X4 & X5 & X6). destruct (HapFacts.pa_wr _ _ Pa _ _ Iw Sw) as (e' & Y1 & _ & Y3). rewrite X1 in Y1. injection Y1 as <-. rewrite (same_meth j _ _ m mt R Tl X3 Y3 Em) in X6. exists code. split; [exact X6|]. symmetry. apply Nat.leb_le. exact X5.
        -- destruct (W1 _ Iw Fw Sw _ Em) as (s & Ls & St). rewrite (slice_place _ _ _ Sl) in St. exists s. split; [exact St|]. symmetry. apply Nat.leb_le. exact Ls.
      * rewrite H. exists 100. split; [apply cont_strict|reflexivity].
    + unfold Tail_no, Tail_ok, Tail_m in *.
      destruct (fx_tail K (px j)) as [|n|i0 e] eqn:Et; [discriminate El| |]; injection El as <- <-.
      * destruct Tm as (ev & r0 & X1 & X2 & X3 & X5 & Nc). pose proof (same_meth j _ _ m _ R Tl X5 (nk_for _ _ _ T0) Em) as Eq. subst m.
        destruct (now_in K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB j n R Et) as (ev' & Y1 & _ & _ & _ & _ & (z & u & Ey) & _). rewrite X1 in Y1. injection Y1 as <-. pose proof (nk_got _ _ _ T0) as G. unfold Got_ok in G.
        set (y := skipn (n_at n) (p_in (xp j))) in *. unfold fill, fill_with. destruct (n_c n) as [c|].
        -- destruct G as [C1 C2 _ C4 _ _ C7]. destruct (copens_more _ _ _ z C1) as (Oh' & _). rewrite Ey in Oh'. destruct X2 as [Le Ex|o Kr Ex]; [exfalso; rewrite Ex in Oh'; exact (copens_len _ _ _ _ X3 Le Oh')|]. rewrite Ex in Oh'.
           destruct (copens_chk _ _ _ _ _ X3 Oh') as (Ew & Ec & _). destruct (rest_run (cp_q c) (live_run _ _ _ _ _ C4 ltac:(discriminate))) as (d & Rr). pose proof (crun_app _ _ _ _ _ C4 _ _ _ _ Rr) as Ra. cbn [app] in Ra.
           exists (oh_code (n_h n)). split; [|rewrite Ec; symmetry; apply Nat.leb_le; pose proof (O.ro_code _ X3); lia]. rewrite C7, <- app_assoc.
           refine (chk_strict (n_ka n) (oh_why (n_h n)) (n_m n) (HapCorr.mr (whole (n_h n) (cp_w c ++ d))) _ _ _ Nc (kr_meth _ _ _ Kr) Ra); [destruct C2 as [K1 K2 K3 K4]; split; auto|rewrite Ew; exact (O.ro_why _ X3)].
        -- destruct G as [Oh (F1 & F2) C3 C4]. destruct (opens_more _ _ _ z Oh) as (Oh' & _). rewrite Ey in Oh'. destruct X2 as [X4 Ex|o Kr Ex]; [|exfalso; rewrite Ex in Oh'; exact (opens_chk _ _ _ _ _ X3 Kr Oh')]. rewrite Ex in Oh'.
           destruct (opens_text _ _ _ _ X3 X4 Nc Oh') as (Bd & _). destruct (head_of _ _ _ _ X3 X4 Nc Oh') as (_ & Ec & _). rewrite Bd in F2. destruct C4 as (n' & Bd' & Sd). rewrite Bd in Bd'. injection Bd' as <-.
           assert (Lf : length (firstn (n_k n) (content (n_h n) y) ++ repeat Byte.x00 (bound_of (n_h n) - n_k n)) = length (O.resp_body (n_m n) r0)) by (rewrite length_app, length_firstn, repeat_length, Nat.min_l by exact F1; unfold bound_of; rewrite Bd; lia).
           exists (oh_code (n_h n)). split; [|rewrite Ec; symmetry; apply Nat.leb_le; pose proof (O.ro_code _ X3); lia].
           assert (Ff : n_t n ++ repeat Byte.x00 (bound_of (n_h n) - n_k n) = HapRespOut.hap_text (n_ka n) (oh_why (n_h n)) (whole (n_h n) (firstn (n_k n) (content (n_h n) y) ++ repeat Byte.x00 (bound_of (n_h n) - n_k n)))) by (rewrite C3; unfold part; rewrite text_split, <- app_assoc; reflexivity).
           rewrite Ff. exact (text_strict _ _ _ _ _ _ X3 X4 Nc Oh' Lf (Sd _ Lf)).
      * destruct (W2 _ Em) as (s & Ls & St). exists s. split; [exact St|]. symmetry. apply Nat.leb_le. exact Ls.
Qed.
End MIX.
