(** * IV1072 (file DeltaSeqAll): nothing that HAProxy and nginx did is left
      out of the deeds, for any number of requests on one kept connection

    [DeltaSeqSafe.seq_no_desync] says that there is no desync among
    [S_deeds].  That says nothing if something is missing there.  Each
    statement here begins at a state of the programs:

    - [seq_octet]: each octet on the line to nginx, and on the two lines of
      responses, is in one message that was put there, with its number or the
      request that it answers;
    - [seq_under]: the request that HAProxy is writing.  It is open, or cut
      ([DeltaSeqTab.dead]), and never both at one moment;
    - [seq_took]: for every number [n]: what nginx read whole as its request
      [n].  HAProxy had written its request [n] to the end, the two end at
      one place, and the next one begins there ([seq_next]);
    - [seq_half]: what nginx has read of a request in part, wherever it
      stands: in the header section, or in a body of either form;
    - [seq_inside]: when it stands in a chunked body, it is before the last
      octet of the message that HAProxy writes there, and the content that it
      has taken is a front part of the content of that message (IV-O455);
    - [seq_read]: what HAProxy read of the responses;
    - [seq_behalf]: which request of the client each one is passed on for;
    - [seq_passed]: which response of nginx a response to the client is.

    Not there: what the client meant by its octets.  No axiom. *)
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
From IVDelta Require Import DeltaAnySpans DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkRead DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqNow DeltaSeqHead DeltaSeqNgx DeltaSeqRead DeltaSeqJoint DeltaSeqAns DeltaSeqCut DeltaSeqTab DeltaSeqHalf DeltaSeqSafe.
From IVDelta Require Import DeltaGiveUp DeltaFactTR DeltaCore DeltaHalf DeltaReuse DeltaAnySafe DeltaAnyAll.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.
From DMJoint Require PartRead.
From IVLife Require NgxPlace.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := (map (@length byte)).
Local Abbreviation texts := NgxFacts.texts.


(** ** The numbers that HAProxy uses are those of requests that it has *)
Section NUMS.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N) (cap : nat).
Local Abbreviation Q := (quiet_stages K Kq C).
Record Few (s : HapProxy.st K) : Prop := mkFew {
  fw_got : p_got (h_p s) <= S (c_n (h_c s)); fw_heap : forall a t, p_heap (h_p s) a = Some t -> so_no t <= c_n (h_c s);
  fw_wr : forall w, In w (g_wr (h_log s)) -> wv_no w <= c_n (h_c s); fw_for : forall q, In q (g_for (h_log s)) -> q <= c_n (h_c s) }.
Lemma upd_in (hp : nat -> option stream) a o b t (n : nat) : (forall c x, hp c = Some x -> so_no x <= n) -> (forall x, o = Some x -> so_no x <= n) -> upd hp a o b = Some t -> so_no t <= n.
Proof. intros H Ho E. destruct (Nat.eq_dec b a) as [->|N]; [rewrite HapFacts.upd_at in E; exact (Ho _ E)|rewrite HapFacts.upd_off in E by exact N; exact (H _ _ E)]. Qed.
Lemma few_base s s' : hstep K Q kf cap s s' -> Few s -> Few s'.
Proof.
  intros S [F1 F2 F3 F4]. destruct S; cbn [h_c h_p h_log p_got p_heap g_wr g_for c_n feed open_stream with_heap] in *; split; cbn [h_c h_p h_log p_got p_heap g_wr g_for c_n feed open_stream with_heap]; auto; try lia;
    try (intros b0 t0 Eb; try (eapply upd_in; [exact F2| |exact Eb]; intros x0 [= <-]; cbn [so_no]; eauto; lia); specialize (F2 _ _ Eb); lia);
    try (intros w0 Iw; try (apply in_app_or in Iw as [Iw|[<-|[]]]; [|cbn [wv_no]; lia]); specialize (F3 _ Iw); lia);
    try (intros q0 Iq; try (apply in_app_or in Iq as [Iq|[<-|[]]]; [|eauto]); specialize (F4 _ Iq); lia).
Qed.
Lemma few_step x x' : hxstep K Q kf cap x x' -> Few (hx_b K x) -> Few (hx_b K x').
Proof.
  intros S F. destruct S; cbn [hx_b with_back] in *; try (eapply few_base; eassumption); destruct F as [F1 F2 F3 F4]; split; cbn [h_c h_p h_log p_got p_heap g_wr g_for c_n open_stream with_heap] in *; auto; try lia.
  - intros b0 t0 Eb. eapply upd_in; [exact F2| |exact Eb]. intros x0 [= <-]. cbn [so_no]. lia.
  - intros b0 t0 Eb. eapply upd_in; [exact F2| |exact Eb]. intros x0 [= <-]. cbn [so_no]. eauto.
  - intros w0 Iw. apply in_app_or in Iw as [Iw|[<-|[]]]; [exact (F3 _ Iw)|cbn [wv_no]; lia].
Qed.
Theorem few_run B x : seq_run K Kq C kf cap B x -> Few (hx_b K x).
Proof. induction 1 as [|x x' _ IH S _]; [split; cbn; [lia|discriminate|intros w []|intros q []]|exact (few_step _ _ S IH)]. Qed.
End NUMS.

(** Where the text of a write begins. *)
Lemma out_at z l : forall p w, Contig 0 (map wv_at l) (length z) -> nth_error l p = Some w -> at_us (map (fun w => at_place z (wv_at w)) l) p = fst (wv_at w).
Proof.
  assert (X : forall l a p w, Contig a (map wv_at l) (length z) -> nth_error l p = Some w -> a + length (concat (firstn p (map (fun w => at_place z (wv_at w)) l))) = fst (wv_at w)).
  { clear. induction l as [|v l IH]; intros a p w H E; [destruct p; discriminate E|]. cbn [map Contig] in H. destruct (wv_at v) as (b, c) eqn:Ev. destruct H as (-> & L & H). destruct p as [|p].
    - injection E as <-. rewrite Ev. cbn. lia.
    - cbn [map firstn concat]. specialize (IH _ _ _ H E). destruct (out_places z l c H) as (_ & _ & Lc & _). rewrite length_app, Ev, DeltaCover.place_length by (cbn; lia). cbn [fst snd]. lia. }
  intros p w H E. exact (X l 0 p w H E).
Qed.
Section ALL.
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



Local Abbreviation line_t := (conn * dir)%type.
Local Abbreviation asks_line := ((Front, ToServer) : line_t).
Local Abbreviation TS k := (tab_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B k).
Local Abbreviation Swide := (Swide K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B).
Section HIST.
Variables (h : nat -> J) (M : nat).
Hypothesis A : Swide h M.
Local Abbreviation T k := (TS (h k)).
Local Abbreviation G := (S_facts K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M).
Local Abbreviation Fs := (old G).
Local Abbreviation Deed := (S_deeds K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M).
Local Abbreviation Take := (DeltaSeqSafe.S_took K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M).
Lemma al_run k : k <= M -> Run (h k). Proof. intros L. exact (sw_run K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB h M A k L). Qed.
Lemma al_sound k : k <= M -> Sound_w (T k) (way_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (h k)).
Proof. intros L. exact (sound_s K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB _ (al_run k L)). Qed.
Lemma al_laid : Laid_g G M. Proof. exact (s_laid K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB h M A). Qed.
Lemma deed d : Did Fs d -> ~ Of_client d -> Deed d. Proof. intros D N. split; [apply DG_old, DA_did, DH_did; exact D|exact N]. Qed.
Lemma sent_f k c w : k <= M -> Fs k (FSent c w (match w with ToServer => a_z (T k) c | ToClient => r_z (T k) c end)).
Proof. intros L. split; [exact L|]. apply tsent. reflexivity. Qed.
Lemma put_f k c i u : k <= M -> nth_error (a_us (T k) c) i = Some u -> at_us (a_us (T k) c) i < length (a_z (T k) c) -> Fs k (FPut c i (at_us (a_us (T k) c) i) (length u)).
Proof. intros L E Lo. split; [exact L|]. apply tput. exists u. auto. Qed.
Lemma gave_f k c p i fin t : k <= M -> nth_error (r_l (T k) c) p = Some (i, fin, t) -> Fs k (FGave c p i (at_us (txs (r_l (T k) c)) p) t fin).
Proof. intros L E. split; [exact L|]. apply tgave. auto. Qed.
Lemma took_f k c i : k <= M -> i < a_n (T k) c -> Fs k (FTook c i (at_us (a_us (T k) c) i) (at_us (a_us (T k) c) (S i))).
Proof. intros L Li. split; [exact L|]. refine (TF_view _ _ k c _ _). apply VF_took. exact (took_in _ _ _ Li). Qed.
Lemma stands_f k c i : k <= M -> i <= a_n (T k) c -> exists q, Stands Fs c i q.
Proof. intros L Li. exact (stands_low cap Fs k c i (a_us (T k) c) (a_n (T k) c) (fun j Lj => took_f k c j L Lj) Li). Qed.
Lemma few_f k : k <= M -> Few K (hx_b K (px (h k))) /\ c_n (h_c (hx_b K (px (h k)))) <= length (reqs K (px (h k))).
Proof.
  intros L. destruct (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B _ (al_run k L)) as (R1 & _). split; [exact (few_run K Kq C kf cap B _ R1)|].
  unfold reqs, ends. rewrite cuts_length, length_map, (upto_len K Kq C kf cap B _ (cli_run K Kok Kq C kf OK QOK IO cap B LB _ R1)). lia.
Qed.
Lemma number_f k c x : k <= M -> In x (r_l (T k) c) -> fst (fst x) <= a_n (T k) c.
Proof.
  intros L I. destruct c; cbn [tab_s r_l a_n] in *; apply in_map_iff in I as (e & <- & I); cbn [down_item up_item fst].
  - destruct (few_f k L) as (F & Lc). pose proof (fw_wr _ _ F _ I). lia.
  - destruct (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B _ (al_run k L)) as (_ & R2). pose proof (shaped V Call Disp PCall KA IR BR CR K0 Expects IRm BRm BRi CRm _ R2) as Sp. rewrite Forall_forall in Sp. exact (proj1 (proj1 (Sp _ I))).
Qed.

(** *** The request that HAProxy is writing *)
Theorem seq_under k : k <= M -> let a := length (concat (asks (h k))) in let i := length (asks (h k)) in a < length (b_sent (bk (h k))) ->
  G k (Under (Pend Back i a (length (b_put (bk (h k))) - a) (dead (bk (h k))))) /\
  Deed (TRDesync.Put (Back, ToServer) a (length (b_sent (bk (h k)))) (if dead (bk (h k)) then TRDesync.Cut else TRDesync.Open_)) /\ Deed (TRDesync.Asked ((Back, ToServer), a) (who Back i)).
Proof.
  intros L a i Lo. assert (U : G k (Under (Pend Back i a (length (b_put (bk (h k))) - a) (dead (bk (h k)))))).
  { split; [exact L|]. cbn [pn_c pn_no pn_at pn_len pn_up]. unfold way_s, base. cbn [tab_s a_us]. rewrite (proj2 (Nat.ltb_lt (length (concat (asks (h k)))) _) Lo). auto. }
  split; [exact U|]. destruct (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B _ (al_run k L)) as (R1 & _). pose proof (put_order K Kq C kf cap B _ R1) as (Op & _). apply (f_equal (@length _)) in Op. rewrite !length_app in Op.
  split; (split; [|intros Q0; discriminate Q0]).
  - pose proof (DG_put _ (s_part K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M) (s_shut K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h) k Back i a _ _ _ U (sent_f k Back ToServer L)) as D. cbn [tab_s a_z] in D.
    replace (Nat.min (a + (length (b_put (bk (h k))) - a)) (length (b_sent (bk (h k))))) with (length (b_sent (bk (h k)))) in D by lia. exact D.
  - exact (DG_asked _ _ _ _ _ _ _ _ _ U).
Qed.

(** *** Each octet on the lines *)
Definition out_s (j : J) (l : line_t) : bytes := match l with (Front, ToServer) => [] | (Back, ToServer) => b_sent (bk j) | (Front, ToClient) => p_out (hp j) | (Back, ToClient) => D.s_wire (ng j) end.
Theorem seq_octet k c w y : k <= M -> y < length (out_s (h k) (c, w)) ->
  exists a z e, Deed (TRDesync.Put (c, w) a z e) /\ a <= y < z /\
    match w with ToServer => exists i, Deed (TRDesync.Asked ((c, w), a) (who c i)) | ToClient => exists q, Deed (TRDesync.Made_at ((c, w), a) ((c, ToServer), q)) end.
Proof.
  intros L Ly. destruct w; revgoals.
  - destruct c; cbn [out_s] in Ly; [exact (False_ind _ (Nat.nlt_0_r _ Ly))|]. destruct (Nat.lt_ge_cases y (length (concat (asks (h k))))) as [Q0|Q0].
    + destruct (at_find _ _ Q0) as (i & u & Eu & Rg). pose proof (put_f k Back i u L Eu (Nat.le_lt_trans _ _ _ (proj1 Rg) Ly)) as P0.
      eexists _, _, _. split; [apply deed; [eapply D_put; [exact P0|exact (sent_f k Back ToServer L)]|intros X; discriminate X]|]. split; [split; [exact (proj1 Rg)|apply Nat.min_glb_lt; [exact (proj2 Rg)|exact Ly]]|]. exists i. apply deed; [eapply D_asked; exact P0|intros X; discriminate X].
    + destruct (seq_under k L ltac:(lia)) as (_ & D1 & D2). do 3 eexists. split; [exact D1|]. split; [lia|]. eexists. exact D2.
  - assert (Lt : y < length (concat (txs (r_l (T k) c)))).
    { destruct (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B _ (al_run k L)) as (R1 & R2). destruct c; cbn [out_s tab_s r_l] in *.
      - destruct (out_places _ _ 0 (ou_at _ _ (out_run K Kq C kf cap B LB _ R1))) as (O1 & O2 & _). rewrite O1, O2. lia.
      - rewrite txs_up. pose proof (sq_text _ _ R2) as Bt. unfold NgxFacts.texts in Bt. rewrite Bt, length_app. lia. }
    destruct (at_find _ _ Lt) as (p & t & Et & Rg). unfold txs in Et. rewrite nth_error_map in Et. match type of Et with option_map _ ?y = _ => destruct y as [((i & fin) & t0)|] eqn:Ex; [|discriminate Et] end. injection Et as <-.
    pose proof (gave_f k c p i fin t0 L Ex) as Gv. destruct (stands_f k c i L (number_f k c _ L (nth_error_In _ _ Ex))) as (q & Sq).
    assert (Lz : y < length (r_z (T k) c)) by (destruct c; exact Ly).
    eexists _, _, _. split; [apply deed; [eapply D_gave; [exact Gv|exact (sent_f k c ToClient L)|exact (Nat.le_lt_trans _ _ _ (proj1 Rg) Lz)]|intros X; destruct c; discriminate X]|]. split; [split; [exact (proj1 Rg)|apply Nat.min_glb_lt; [exact (proj2 Rg)|exact Lz]]|].
    exists q. apply deed; [eapply D_made; [exact Gv|exact Sq]|exact (fun X => X)].
Qed.

(** *** What nginx read *)
Theorem seq_took k n l : k <= M -> nth_error (D.s_lives (ng (h k))) n = Some l -> let a := behind (asks (h k)) n in exists t, nth_error (asks (h k)) n = Some t /\ 0 < length t /\
  (NgxFacts.shift K0 (D.l_beg l) (D.l_tb l) + NgxFacts.starts_at (D.l_beg l))%Z = Z.of_nat a /\ (NgxFacts.shift K0 (D.l_beg l) (D.l_tb l) + D.stands (D.l_end l))%Z = Z.of_nat (a + length t) /\
  Deed (TRDesync.Put (Back, ToServer) a (a + length t) TRDesync.Over) /\ Deed (TRDesync.Got (Back, ToServer) a (a + length t) true) /\ behind (asks (h k)) (S n) = a + length t /\
  forall y, a <= y < a + length t -> Take (Back, ToServer) y (who Back n).
Proof.
  intros L El a. pose proof (al_run k L) as R. destruct (took_row K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB _ R) as (os & y0 & qs & _ & _ & _ & Ll & Tk).
  destruct (Tk n l El) as (u & a1 & t & _ & _ & [Ib Ie _] & Et & Lt & Eb & Lg). destruct (run_order K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ R) as (_ & (L1 & L2) & _). pose proof (behind_S _ _ _ Et) as Bs.
  exists t. split; [exact Et|]. split; [exact (asks_some K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ _ R (nth_error_In _ _ Et))|]. unfold a in *. rewrite <- Eb. split; [exact Ib|]. split; [rewrite Lt; exact Ie|]. rewrite Eb.
  assert (Lp : 0 < length t) by exact (asks_some K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ _ R (nth_error_In _ _ Et)).
  assert (P0 : Fs k (FPut Back n (behind (asks (h k)) n) (length t))) by (apply (put_f k Back n t L Et); change (behind (asks (h k)) n < length (b_sent (bk (h k)))); lia).
  assert (Tf : Fs k (FTook Back n (behind (asks (h k)) n) (behind (asks (h k)) n + length t))) by (rewrite <- Bs; apply (took_f k Back n L); cbn [tab_s a_n]; apply nth_error_Some; congruence).
  split; [|split; [apply deed; [eapply D_took; exact Tf|exact (fun X => X)]|split; [exact Bs|]]].
  - pose proof (D_put _ _ _ _ _ _ _ P0 (sent_f k Back ToServer L)) as D0. cbn [tab_s a_z] in D0. unfold done_of in D0. rewrite Nat.min_l in D0 by lia. rewrite (proj2 (Nat.leb_le _ _)) in D0 by lia. apply deed; [exact D0|intros X; discriminate X].
  - intros y Ly. split; [eapply TH_took, T_took; [exact Tf|exact Ly]|discriminate].
Qed.
Theorem seq_half k a z : k <= M -> PartRead.half (ng (h k)) = Some (a, z) -> let n := length (D.s_lives (ng (h k))) in
  a = behind (asks (h k)) n /\ Deed (TRDesync.Got (Back, ToServer) a z false) /\ forall y, a <= y < z -> Take (Back, ToServer) y (who Back n).
Proof.
  intros L Eh n. assert (P0 : s_part K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M k Back ToServer n a z) by (repeat split; assumption).
  split; [|split; [split; [apply DG_old, DA_did; exact (DH_got _ _ _ _ _ _ _ _ P0)|exact (fun X => X)]|intros y Ly; split; [eapply TH_half; [exact P0|exact Ly]|discriminate]]].
  destruct (s_ask K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB h M A _ _ _ _ _ P0) as (m & b & s & [F|u (_ & U)] & _).
  - destruct F as (_ & F). apply tput in F as (u & _ & E & _). exact E.
  - cbn [pn_c pn_no pn_at pn_len pn_up] in U. destruct U as (_ & E1 & E2). cbn [tab_s a_us] in E1. unfold base in E2. cbn [tab_s a_us] in E2. unfold behind. rewrite E1, firstn_all. exact E2.
Qed.
(** In a chunked body.  [os] are the messages that HAProxy writes, [y] what it
    has still to write of the last one. *)
Theorem seq_inside k a z o c : k <= M -> PartRead.half (ng (h k)) = Some (a, z) -> D.s_cur (ng (h k)) = Some o -> c_ph (D.o_c o) = PChunk c -> let n := length (D.s_lives (ng (h k))) in
  exists os y u q, concat os = b_put (bk (h k)) ++ y /\ nth_error os n = Some u /\ (exists cl, ReqOctets strict u q cl) /\ a = behind os n /\ a < z < a + length u /\ exists r, zs (req_body q) = BSC.k_out c ++ r.
Proof.
  intros L Eh Eo Ec n. pose proof (al_run k L) as R. destruct (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B _ R) as (R1 & R2). destruct (run_order K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ R) as ((z0 & Ez) & _).
  destruct (row K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB _ R1 (run_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R)) as (os & y & Rw & Sh). destruct (reqs_of _ (rw_ok _ _ _ _ Rw)) as (qs & Os).
  assert (Ew : zs (concat os) = D.s_got (ng (h k)) ++ (z0 ++ zs y)) by (rewrite (rw_text _ _ _ _ Rw), zs_app, Ez, <- app_assoc; reflexivity).
  pose proof (sq_line V Call Disp PCall KA IR BR CR K0 Expects IRm BRm BRi CRm _ R2) as Ln.
  destruct (half_reading on V Call Disp PCall KA CS K0 os qs Os Sh _ _ _ Ln Ew Eh) as (u & Eu & Ea & Lz & _). destruct (half_content on V Call Disp PCall KA CS K0 os qs Os Sh _ _ _ _ _ Ln Ew Eh Eo Ec) as (u' & q & Eu' & Eq & Le & X). fold n in Eu, Eu', Eq, Ea. cbn [fst snd] in *.
  assert (u' = u) by congruence. subst u'. destruct (NgxPlace.os_at os qs Os n u Eu) as (q' & cl & Eq' & U). assert (q' = q) by congruence. subst q'.
  exists os, y, u, q. split; [exact (rw_text _ _ _ _ Rw)|]. split; [exact Eu|]. split; [exists cl; exact U|]. split; [exact Ea|]. split; [lia|exact X].
Qed.
(** Request [n + 1] begins where request [n] ends, for nginx and for HAProxy. *)
Theorem seq_next k k' i a e a' m b : Fs k (FTook Back i a e) -> Ask_ G k' Back (S i) a' m b -> a' = e.
Proof. intros F X. exact (lg_next _ _ al_laid _ _ _ _ _ _ _ _ _ F X). Qed.

(** *** What HAProxy read, and passed on *)
Theorem seq_read k m e : k <= M -> nth_error (g_rd (hg (h k))) m = Some e -> let (a, z) := rv_at e in
  Fs k (FRead Back m (rv_no e) a z (rv_fin e)) /\ Deed (TRDesync.Got (Back, ToClient) a z true) /\ forall x, a <= x < z -> Deed (TRDesync.Used ((Back, ToClient), x) (who Back (rv_no e))) /\ Take (Back, ToClient) x (who Back (rv_no e)).
Proof.
  intros L Ee. pose proof (answers_t K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB _ (al_run k L)) as An. destruct (an_ev _ _ _ An _ _ Ee) as (ev & Em & E1 & E2 & E3). rewrite E3.
  assert (F : Fs k (FRead Back m (rv_no e) (upto (D.s_resp (ng (h k))) m) (upto (D.s_resp (ng (h k))) (S m)) (rv_fin e))).
  { split; [exact L|]. refine (TF_view _ _ k Back _ _). apply VF_read. cbn [view_t v_read tab_s r_l r_n]. pose proof (read_nth (map up_item (D.s_resp (ng (h k)))) (length (g_rd (hg (h k)))) m _ ltac:(apply nth_error_Some; congruence) (map_nth_error up_item _ _ Em)) as X. rewrite !at_up in X. cbn [up_item fst snd] in X. rewrite <- E1, <- E2 in X. exact X. }
  split; [exact F|]. split; [apply deed; [eapply D_read; exact F|exact (fun X => X)]|]. intros x Lx. split; [apply deed; [eapply D_used; [exact F|exact Lx]|exact (fun X => X)]|]. split; [eapply TH_took, T_read; [exact F|exact Lx]|discriminate].
Qed.
Theorem seq_behalf k i j a m b : k <= M -> nth_error (g_for (hg (h k))) j = Some i -> Ask_ G k Back j a m b -> exists q, Stands Fs Front i q /\ Deed (TRDesync.Behalf ((Back, ToServer), a) ((Front, ToServer), q)).
Proof.
  intros L Ei X. destruct (few_f k L) as (F & Lc). destruct (stands_f k Front i L) as (q & Sq); [cbn [tab_s a_n]; pose proof (fw_for _ _ F _ (nth_error_In _ _ Ei)); lia|]. exists q. split; [exact Sq|].
  assert (Fw : Fs k (FFwd i j)) by (split; [exact L|apply TF_fwd; exact Ei]). destruct X as [P0|u U].
  - apply deed; [exact (D_behalf _ _ _ _ _ _ _ _ Fw P0 Sq)|exact (fun X => X)].
  - split; [exact (DG_behalf _ _ _ _ _ _ _ _ _ _ _ Fw U Sq)|exact (fun X => X)].
Qed.
Theorem seq_passed p w m : nth_error (g_wr (hg (h M))) p = Some w -> wv_src w = Some m -> exists e q, nth_error (D.s_resp (ng (h M))) m = Some e /\ D.e_final e = wv_fin w /\ nth_error (g_for (hg (h M))) (D.e_no e) = Some (wv_no w) /\ Stands Fs Front (wv_no w) q /\
  Deed (TRDesync.Passed ((Front, ToClient), fst (wv_at w)) ((Back, ToClient), upto (D.s_resp (ng (h M))) m) ((Front, ToServer), q)).
Proof.
  intros Ew Em. pose proof (al_run M (le_n _)) as R. destruct (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B _ R) as (R1 & _).
  destruct (HapFacts.pa_wr _ _ (pair_seq K Kq C kf cap B _ R1) w m (nth_error_In _ _ Ew) Em) as (r & Er & Rf & Nf). destruct (an_ev _ _ _ (answers_t K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB _ R) _ _ Er) as (e & Ee & E1 & E2 & _).
  destruct (few_f M (le_n _)) as (F & Lc). destruct (stands_f M Front (wv_no w) (le_n _)) as (q & Sq); [cbn [tab_s a_n]; pose proof (fw_wr _ _ F _ (nth_error_In _ _ Ew)); lia|].
  destruct (s_dec_there K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB h M A p m ltac:(rewrite nth_error_map, Ew; cbn; congruence)) as (c & Dc & Sc). subst m.
  exists e, q. split; [exact Ee|]. split; [congruence|]. split; [congruence|]. split; [exact Sq|].
  pose proof (gave_f M Front p (wv_no w) (wv_fin w) _ (le_n _) (map_nth_error (down_item (p_out (hp (h M)))) _ _ Ew)) as Gf. pose proof (gave_f M Back (ca_src c) (D.e_no e) (D.e_final e) _ (le_n _) (map_nth_error up_item _ _ Ee)) as Gb.
  assert (Ff : Fs M (FFrom p (ca_src c) (ca_read c) (ca_made c))) by (split; [exact (le_n _)|apply TF_from; [exact Dc|exact (proj1 Dc)]]).
  pose proof (D_passed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ff Gf Gb Sq) as D0. cbn [tab_s r_l] in D0. rewrite at_up in D0.
  destruct (out_places _ _ 0 (ou_at _ _ (out_run K Kq C kf cap B LB _ R1))) as (O1 & _). rewrite O1 in D0. rewrite (out_at _ _ _ _ (ou_at _ _ (out_run K Kq C kf cap B LB _ R1)) Ew) in D0. apply deed; [exact D0|exact (fun X => X)].
Qed.
End HIST.
End ALL.
