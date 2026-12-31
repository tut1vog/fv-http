(** * IV1082 (file DeltaMixAll): nothing that HAProxy and nginx did is left
      out of the deeds, with responses under way and refusals

    [DeltaMixSafe.mix_no_desync] says that there is no desync among
    [M_deeds].  That says nothing if something is missing there.  Each
    statement here begins at a state of the programs, as in [DeltaSeqAll]:

    - [mix_took], [mix_half], [mix_inside], [mix_under]: the requests on the
      kept connection.  What nginx read whole or in part, up to the place in
      a chunked body where it stands, and what HAProxy is writing;
    - [mix_going]: a response of nginx that HAProxy passes on while it comes.
      The octets of it that HAProxy has used are told as read in part, and
      those that it has written to the client as open, or cut;
    - [mix_octet]: each octet on the line to nginx and on the two lines of
      responses, HAProxy's own refusal with them, is in one message that was
      put there, with its number or the request that it answers;
    - [mix_passed]: which response of nginx a response to the client is,
      whether it was passed on whole or is under way;
    - [mix_own]: a response of HAProxy's own has no source, and it answers a
      request that HAProxy has.

    The first four are read off the run below ([DeltaMixJoint.mix_seq]).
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
From IVDelta Require Import DeltaAnySpans DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkRead DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqNow DeltaSeqHead DeltaSeqNgx DeltaSeqRead DeltaSeqJoint DeltaSeqAns DeltaSeqCut DeltaSeqTab DeltaSeqHalf.
From IVDelta Require Import DeltaGiveUp DeltaFactTR DeltaCore DeltaHalf DeltaReuse DeltaAnySafe.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.
From DMJoint Require PartRead.
From IVDelta Require Import DeltaAnyAll DeltaSeqSafe DeltaSeqAll DeltaMixHap DeltaMixJoint DeltaMixTab DeltaMixSafe.
From IVDelta Require Import DeltaPendTab.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := (map (@length byte)).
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

Local Abbreviation line_t := (conn * dir)%type.
Local Abbreviation TS := (tab_m K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation fxs j := (fx_x K (px j)).
Local Abbreviation hc j := (h_c (hx_b K (fxs j))).
Local Abbreviation bk j := (p_back (xp j)).
Local Abbreviation asks j := (hx_t K (fxs j)).

(** ** The number of a refusal *)
Lemma no_base s s' : HapProxy.hstep K Q kf cap s s' -> c_n (h_c s) <= c_n (h_c s').
Proof. intros S. destruct S; cbn [h_c c_n feed open_stream with_heap] in *; auto; lia. Qed.
Lemma no_hx x x' : hxstep K Q kf cap x x' -> c_n (h_c (hx_b K x)) <= c_n (h_c (hx_b K x')).
Proof. intros S. destruct S; cbn [hx_b with_back] in *; try (apply no_base; assumption); try apply le_n; unfold with_back; cbn [h_c c_n]; apply le_n. Qed.
Lemma own_no j : Run j -> forall i e, fx_tail K (px j) = TOwn i e -> i <= c_n (hc j).
Proof.
  induction 1 as [p o Ip Io Co|j j' R I S]; [intros i e; cbn; change (p = FX K (HX K (HapProxy.start K Q B) None []) TNone) in Ip; rewrite Ip; discriminate|]. destruct S as [c p r o x H|c p r o p' (H & Dm') H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_client jo_px jo_net jo_or] in *; auto.
  destruct H as [x x' Hs|x a m hd|x a m hd|x n k|x n c0 w d q y|x n c0 o0 d q|x x' n Hs|s w t n s0|x x' n Hs|x x' n Hs|x x' e1 (Rp & _) Ne Hs|x x' i0 e0 Hs]; cbn [fx_tail fx_x] in *; intros i2 e2 Et; try discriminate Et.
  - injection Et as <- _. rewrite Rp. exact (no_hx _ _ Hs).
  - injection Et as <- <-. exact (Nat.le_trans _ _ _ (I _ _ eq_refl) (no_hx _ _ Hs)).
Qed.

Section HIST.
Variables (h : nat -> J) (M : nat).
Hypothesis A : Mwide K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B h M.
Local Abbreviation T k := (TS (h k)).
Local Abbreviation G := (M_facts K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M).
Local Abbreviation Fs := (old G).
Local Abbreviation Deed := (M_deeds K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M).
Local Abbreviation Take := (DeltaMixSafe.M_took K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M).
Local Abbreviation mrun := (mw_run K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB h M A).
(** The run below, at one moment. *)
Local Abbreviation hl k := (fun _ : nat => lowr (h k)).
Local Abbreviation G0 k := (S_facts K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (hl k) 0).
Local Abbreviation Deed0 k := (S_deeds K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (hl k) 0).
Local Abbreviation Take0 k := (DeltaSeqSafe.S_took K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (hl k) 0).
Lemma low_wide k : k <= M -> Swide K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Any_client B (hl k) 0.
Proof. intros L. constructor; [exact (proj1 (low_of K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ (mrun k L)))|intros; lia]. Qed.
Lemma low_seq_ k : k <= M -> seq_run K Kq C kf cap B (fxs (h k)).
Proof. intros L. exact (low_seq K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ (mrun k L)). Qed.

(** *** What the run below tells is told here too, but for the line to the
    client *)
Definition Keep (f : ifact) : Prop := match f with FSent c ToClient _ | FCame c ToClient _ => c = Back | FFrom _ _ _ _ => False | _ => True end.
Definition Keep_d (d : TRDesync.deed line_t) : Prop := match d with TRDesync.Put l _ _ _ => l <> (Front, ToClient) | TRDesync.Passed _ _ _ => False | TRDesync.Then_ _ _ _ => False | _ => True end.
Lemma fact_low k k0 f : k <= M -> old (G0 k) k0 f -> Keep f -> Fs k f.
Proof.
  intros L (_ & X) Kp. split; [exact L|]. unfold tab_m. destruct X as [c f V0|g Gg|p c0 D0 Lc|i j N|f Ef]; [|discriminate Gg|destruct Kp|apply TF_fwd; exact N|discriminate Ef].
  apply (TF_view _ _ _ c). destruct c; [|destruct V0; constructor; assumption].
  destruct V0 as [| | | |i a n I|i a e I|p i a t fin I|p i a e fin I|S0|S0|S0]; try discriminate Kp;
    match goal with |- ViewFact _ ?v _ => first [exact (VF_ask Front v)|exact (VF_asked Front v)|exact (VF_put Front v _ _ _ I)|exact (VF_took Front v _ _ _ I)|exact (VF_read Front v _ _ _ _ _ I)|exact (VF_shut Front v S0)|exact (VF_saw Front v S0)|exact (VF_http Front v S0)|idtac] end.
  - assert (Y : TabFact (fun _ => tab_l (lowr (h k))) (fun _ _ => False) 0 (FGave Front p i a t fin)) by (apply (TF_view _ _ _ Front), VF_gave; exact I).
    apply tgave in Y as (Y1 & Y2). assert (Z0 : TabFact (fun _ => ext (tab_l (lowr (h k))) (fx_tail K (px (h k)))) (fun _ _ => False) 0 (FGave Front p i a t fin)).
    { apply tgave. cbn [ext r_l]. split; [rewrite nth_error_app1 by (apply nth_error_Some; congruence); exact Y1|]. rewrite Y2. unfold txs, DeltaFact.at_us. rewrite map_app, firstn_app. rewrite length_map.
      assert (Lp : p < length (r_l (tab_l (lowr (h k))) Front)) by (apply nth_error_Some; congruence). rewrite (proj2 (Nat.sub_0_le _ _)) by lia. cbn [firstn]. rewrite app_nil_r. reflexivity. }
    inversion Z0 as [c1 f1 V1| | | |]; subst. inversion V1; subst. apply VF_gave. assumption.
Qed.
Lemma part_low k k0 c w i a z : k <= M -> s_part K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (hl k) 0 k0 c w i a z -> m_part K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M k c w i a z.
Proof. intros L (_ & -> & -> & E1 & E2). split; [exact L|]. split; [reflexivity|]. exact (conj E1 E2). Qed.
Lemma stands_low_ k c i q : k <= M -> Stands (old (G0 k)) c i q -> Stands Fs c i q.
Proof. intros L [X|(k0 & j & a0 & E & F)]; [left; exact X|right]. exists k, j, a0. split; [exact E|exact (fact_low _ _ _ L F Logic.I)]. Qed.
Lemma under_low k k0 p : k <= M -> G0 k k0 (Under p) -> G k (Under p).
Proof. intros L (_ & X). split; [exact L|exact X]. Qed.
Theorem deed_low k d : k <= M -> Deed0 k d -> Keep_d d -> Deed d.
Proof.
  intros L (D & N) Kp. split; [|exact N]. pose proof (fun k0 f => fact_low k k0 f L) as FL. pose proof (fun c i q => stands_low_ k c i q L) as SL.
  destruct D as [d D|k0 c i a m u z U Z0|k0 c i a m u U|k0 k1 i j a m u q W U Sq].
  - destruct D as [d D|c i a e (k0 & n & z & P0 & Z0 & Ab & X)].
    + destruct D as [d D|k0 c w i a z P0|k0 c i a z x P0 R]; [|eapply DG_old, DA_did, DH_got; exact (part_low _ _ _ _ _ _ _ L P0)|eapply DG_old, DA_did, DH_used; [exact (part_low _ _ _ _ _ _ _ L P0)|exact R]].
      apply DG_old, DA_did, DH_did. destruct D; cbn [Keep_d] in Kp; try contradiction.
      all: try match goal with c : conn, X : (?c0, ToClient) <> (Front, ToClient) |- _ => destruct c0; [congruence|] end; try congruence.
      * eapply D_put; apply (FL k0); try eassumption; exact Logic.I.
      * eapply D_asked; apply (FL k0); try eassumption; exact Logic.I.
      * eapply D_took; apply (FL k0); try eassumption; exact Logic.I.
      * eapply D_gave; try (apply (FL k0); [eassumption|]); try eassumption; first [exact Logic.I|reflexivity].
      * eapply D_cut; try (apply (FL k0); [eassumption|]); try eassumption; first [exact Logic.I|reflexivity].
      * eapply D_read; apply (FL k0); try eassumption; exact Logic.I.
      * eapply D_used; [apply (FL k0); [eassumption|exact Logic.I]|assumption].
      * eapply D_reads; apply (FL k0); try eassumption; exact Logic.I.
      * eapply D_uses; [apply (FL k0); [eassumption|exact Logic.I]|assumption].
      * eapply D_made; [apply (FL k0); [eassumption|exact Logic.I]|apply SL; assumption].
      * eapply D_made_on; [apply (FL k0); [eassumption|exact Logic.I]|apply SL; assumption].
      * eapply D_behalf; [eapply FL; [eassumption|exact Logic.I]|eapply FL; [eassumption|exact Logic.I]|apply SL; assumption].
    + apply DG_old. apply (DA_up _ _ _ c i a e). exists k, n, z. split; [exact (FL _ _ P0 Logic.I)|]. split; [exact (FL _ _ Z0 Logic.I)|]. split; [exact Ab|exact X].
  - eapply DG_put; [exact (under_low _ _ _ L U)|exact (FL _ _ Z0 Logic.I)].
  - eapply DG_asked. exact (under_low _ _ _ L U).
  - eapply DG_behalf; [exact (FL _ _ W Logic.I)|exact (under_low _ _ _ L U)|apply SL; exact Sq].
Qed.
Theorem take_low k l x n : k <= M -> Take0 k l x n -> Take l x n.
Proof.
  intros L (X & N). split; [|exact N]. pose proof (fun k0 f => fact_low k k0 f L) as FL. destruct X as [l x n X|k0 c w i a z x P0 R]; [|eapply TH_half; [exact (part_low _ _ _ _ _ _ _ L P0)|exact R]].
  apply TH_took. destruct X; [eapply T_read|eapply T_pass|eapply T_took]; try (eapply FL; [eassumption|exact Logic.I]); assumption.
Qed.

(** *** The requests *)
Theorem mix_took k n l : k <= M -> nth_error (D.s_lives (ng (h k))) n = Some l -> let a := behind (asks (h k)) n in exists t, nth_error (asks (h k)) n = Some t /\ 0 < length t /\
  Deed (TRDesync.Put (Back, ToServer) a (a + length t) TRDesync.Over) /\ Deed (TRDesync.Got (Back, ToServer) a (a + length t) true) /\ behind (asks (h k)) (S n) = a + length t /\
  forall y, a <= y < a + length t -> Take (Back, ToServer) y (who Back n).
Proof.
  intros L El a. destruct (seq_took K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB (hl k) 0 (low_wide k L) 0 n l (le_n _) El) as (t & E1 & E2 & _ & _ & D1 & D2 & E3 & Tk).
  exists t. split; [exact E1|]. split; [exact E2|]. split; [exact (deed_low k _ L D1 ltac:(discriminate))|]. split; [exact (deed_low k _ L D2 Logic.I)|]. split; [exact E3|]. intros y Ly. exact (take_low k _ _ _ L (Tk y Ly)).
Qed.
Theorem mix_half k a z : k <= M -> PartRead.half (ng (h k)) = Some (a, z) -> let n := length (D.s_lives (ng (h k))) in
  a = behind (asks (h k)) n /\ Deed (TRDesync.Got (Back, ToServer) a z false) /\ forall y, a <= y < z -> Take (Back, ToServer) y (who Back n).
Proof.
  intros L Eh n. destruct (seq_half K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB (hl k) 0 (low_wide k L) 0 a z (le_n _) Eh) as (E1 & D1 & Tk).
  split; [exact E1|]. split; [exact (deed_low k _ L D1 Logic.I)|]. intros y Ly. exact (take_low k _ _ _ L (Tk y Ly)).
Qed.
Theorem mix_inside k a z o c : k <= M -> PartRead.half (ng (h k)) = Some (a, z) -> D.s_cur (ng (h k)) = Some o -> c_ph (D.o_c o) = PChunk c -> let n := length (D.s_lives (ng (h k))) in
  exists os y u q, concat os = b_put (bk (h k)) ++ y /\ nth_error os n = Some u /\ (exists cl, ReqOctets strict u q cl) /\ a = behind os n /\ a < z < a + length u /\ exists r, zs (req_body q) = BSC.k_out c ++ r.
Proof. intros L. exact (seq_inside K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB (hl k) 0 (low_wide k L) 0 a z o c (le_n _)). Qed.
Theorem mix_under k : k <= M -> let a := length (concat (asks (h k))) in let i := length (asks (h k)) in a < length (b_sent (bk (h k))) ->
  G k (Under (Pend Back i a (length (b_put (bk (h k))) - a) (dead (bk (h k))))) /\
  Deed (TRDesync.Put (Back, ToServer) a (length (b_sent (bk (h k)))) (if dead (bk (h k)) then TRDesync.Cut else TRDesync.Open_)) /\ Deed (TRDesync.Asked ((Back, ToServer), a) (who Back i)).
Proof.
  intros L a i Lo. destruct (seq_under K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB (hl k) 0 (low_wide k L) 0 (le_n _) Lo) as (U & D1 & D2).
  split; [exact (under_low _ _ _ L U)|]. split; [exact (deed_low k _ L D1 ltac:(discriminate))|exact (deed_low k _ L D2 Logic.I)].
Qed.

(** *** The line to the client *)
Lemma new_deed d : Did Fs d -> ~ Of_client d -> Deed d. Proof. intros D N. split; [apply DG_old, DA_did, DH_did; exact D|exact N]. Qed.
Lemma sent_m k c w : k <= M -> Fs k (FSent c w (match w with ToServer => a_z (T k) c | ToClient => r_z (T k) c end)).
Proof. intros L. split; [exact L|]. apply tsent. reflexivity. Qed.
Lemma gave_m k c p i fin t : k <= M -> nth_error (r_l (T k) c) p = Some (i, fin, t) -> Fs k (FGave c p i (DeltaFact.at_us (txs (r_l (T k) c)) p) t fin).
Proof. intros L E. split; [exact L|]. apply tgave. auto. Qed.
Lemma stands_m k i : k <= M -> i <= c_n (hc (h k)) -> exists q, Stands Fs Front i q.
Proof.
  intros L Li. destruct (few_f K Kok Kq C kf OK QOK IO cap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB (hl k) 0 (low_wide k L) 0 (le_n _)) as (_ & Lc).
  destruct (stands_f K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (hl k) 0 0 Front i (le_n _)) as (q & Sq); [cbn [tab_s a_n]; cbn [low jo_px] in *; lia|]. exists q. exact (stands_low_ k _ _ _ L Sq).
Qed.
Lemma front_text k : k <= M -> length (p_out (xp (h k))) = length (concat (txs (r_l (tab_l (lowr (h k))) Front))).
Proof. intros L. exact (pl_z _ (plain_l K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ (mrun k L))). Qed.
Lemma going_m k n : k <= M -> fx_tail K (px (h k)) = TNow n -> Fs k (FGoing (Going_ (length (g_wr (xg (h k)))) (n_for n) (length (p_out (xp (h k)))) (n_t n) true (n_up n))).
Proof. intros L E. split; [exact L|]. apply tgoing. unfold tab_m. rewrite E. cbn [ext r_go tail_go low jo_px tab_s r_l r_z]. rewrite length_map. reflexivity. Qed.
Lemma now_no k n : k <= M -> fx_tail K (px (h k)) = TNow n -> n_for n <= c_n (hc (h k)).
Proof.
  intros L E. destruct (low_of K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ (mrun k L)) as (_ & To & _). unfold Tail_ok in To. rewrite E in To.
  exact (fw_for _ _ (few_run K Kq C kf cap B _ (low_seq_ k L)) _ (nth_error_In _ _ (nk_for _ _ _ To))).
Qed.
Theorem mix_going k n : k <= M -> fx_tail K (px (h k)) = TNow n -> let a := length (p_out (xp (h k))) in let z := n_at n + oh_len (n_h n) + n_k n in
  Deed (TRDesync.Got (Back, ToClient) (n_at n) z false) /\ (forall y, n_at n <= y < z -> Deed (TRDesync.Used ((Back, ToClient), y) (who Back (n_no n))) /\ Take (Back, ToClient) y (who Back (n_no n))) /\ n_at n = upto (D.s_resp (ng (h k))) (n_rd n) /\
  0 < length (n_t n) /\ Deed (TRDesync.Put (Front, ToClient) a (a + length (n_t n)) (if n_up n then TRDesync.Cut else TRDesync.Open_)) /\ exists q, Stands Fs Front (n_for n) q /\ Deed (TRDesync.Made_at ((Front, ToClient), a) ((Front, ToServer), q)).
Proof.
  intros L E a z. assert (P0 : m_part K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M k Back ToClient (n_no n) (n_at n) z) by (split; [exact L|]; split; [reflexivity|]; exists n; auto).
  pose proof (mrun k L) as R. pose proof (tail_l K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB _ R) as Tl. rewrite E in Tl. destruct Tl as (Lt & _).
  pose proof (mix_ngx K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB _ R) as N. unfold Tail_ngx in N. rewrite E in N.
  split; [split; [apply DG_old, DA_did; exact (DH_got _ _ _ _ _ _ _ _ P0)|exact (fun X => X)]|].
  split; [intros y Ly; split; [split; [apply DG_old, DA_did; exact (DH_used _ _ _ _ _ _ _ _ P0 Ly)|exact (fun X => X)]|split; [eapply TH_half; [exact P0|exact Ly]|discriminate]]|].
  split; [exact (of_at _ _ N)|]. split; [exact Lt|]. pose proof (going_m k n L E) as Go. destruct (stands_m k _ L (now_no k n L E)) as (q & Sq). split.
  - pose proof (sent_m k Front ToClient L) as S0. cbv iota beta in S0. assert (Ez : length (r_z (T k) Front) = a + length (n_t n)) by (unfold tab_m; rewrite E; cbn [ext r_z tail_text low jo_px tab_s]; apply length_app).
    pose proof (D_going _ _ _ _ Go S0 ltac:(rewrite Ez; cbn [go_at]; lia)) as D. rewrite Ez in D. cbn [go_at go_text go_up] in D. rewrite Nat.min_id in D. apply new_deed; [exact D|discriminate].
  - exists q. split; [exact Sq|]. apply new_deed; [exact (D_made_on _ _ _ _ Go Sq)|exact (fun X => X)].
Qed.
Theorem mix_own k i e : k <= M -> fx_tail K (px (h k)) = TOwn i e -> let a := length (p_out (xp (h k))) in
  Deed (TRDesync.Put (Front, ToClient) a (a + length e) TRDesync.Over) /\ (exists q, Stands Fs Front i q /\ Deed (TRDesync.Made_at ((Front, ToClient), a) ((Front, ToServer), q))) /\ 0 < length e /\ nth_error (t_src (T k)) (length (g_wr (xg (h k)))) = Some None.
Proof.
  intros L E a. pose proof (mrun k L) as R. pose proof (tail_l K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB _ R) as Tl. rewrite E in Tl. cbn [Tail_t] in Tl.
  assert (Gv : Fs k (FGave Front (length (g_wr (xg (h k)))) i a e true)).
  { split; [exact L|]. apply tgave. unfold tab_m. rewrite E. cbn [ext r_l tail_items].
    assert (Lm : length (g_wr (xg (h k))) = length (r_l (tab_l (lowr (h k))) Front)) by (cbn [tab_s r_l]; rewrite length_map; reflexivity). rewrite Lm. split; [rewrite nth_error_app2 by apply le_n; rewrite Nat.sub_diag; reflexivity|].
    unfold a. rewrite (front_text k L). unfold txs, DeltaFact.at_us. rewrite map_app, firstn_app, length_map, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r, firstn_all2 by (rewrite length_map; apply le_n). reflexivity. }
  split; [|split; [|split; [exact Tl|]]].
  - pose proof (sent_m k Front ToClient L) as S0. cbv iota beta in S0. assert (Ez : length (r_z (T k) Front) = a + length e) by (unfold tab_m; rewrite E; cbn [ext r_z tail_text low jo_px tab_s]; apply length_app).
    pose proof (D_gave _ _ _ _ _ _ _ _ _ Gv S0 ltac:(rewrite Ez; lia)) as D. rewrite Ez, Nat.min_id in D. unfold done_of in D. rewrite (proj2 (Nat.leb_le _ _) (le_n _)) in D. apply new_deed; [exact D|discriminate].
  - destruct (stands_m k i L (own_no _ R _ _ E)) as (q & Sq). exists q. split; [exact Sq|]. apply new_deed; [exact (D_made _ _ _ _ _ _ _ _ _ Gv Sq)|exact (fun X => X)].
  - unfold tab_m. rewrite E. cbn [ext t_src tail_src low jo_px tab_s]. rewrite nth_error_app2 by (rewrite length_map; apply le_n). rewrite length_map, Nat.sub_diag. reflexivity.
Qed.

(** *** Each octet on the lines *)
Definition out_m (j : J) (l : line_t) : bytes := match l with (Front, ToServer) => [] | (Back, ToServer) => b_sent (bk j) | (Front, ToClient) => fx_out K (px j) | (Back, ToClient) => D.s_wire (ng j) end.
Theorem mix_octet k c w y : k <= M -> y < length (out_m (h k) (c, w)) ->
  exists a z e, Deed (TRDesync.Put (c, w) a z e) /\ a <= y < z /\
    match w with ToServer => exists i, Deed (TRDesync.Asked ((c, w), a) (who c i)) | ToClient => exists q, Deed (TRDesync.Made_at ((c, w), a) ((c, ToServer), q)) end.
Proof.
  intros L Ly. assert (Old : (c, w) <> (Front, ToClient) -> y < length (out_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (lowr (h k)) (c, w)) -> exists a z e, Deed (TRDesync.Put (c, w) a z e) /\ a <= y < z /\
    match w with ToServer => exists i, Deed (TRDesync.Asked ((c, w), a) (who c i)) | ToClient => exists q, Deed (TRDesync.Made_at ((c, w), a) ((c, ToServer), q)) end).
  { intros Nl Lo. destruct (seq_octet K Kok Kq C kf OK QOK IO cap V Call Disp PCall KA IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB (hl k) 0 (low_wide k L) 0 c w y (le_n _) Lo) as (a & z & e & D1 & Rg & X).
    exists a, z, e. split; [exact (deed_low k _ L D1 Nl)|]. split; [exact Rg|]. destruct w, X as (i & X); exists i; exact (deed_low k _ L X Logic.I). }
  destruct c, w; try (apply Old; [discriminate|exact Ly]). clear Old. cbn [out_m] in Ly. unfold fx_out, h_out in Ly.
  assert (Low : y < length (p_out (xp (h k))) -> exists a z e, Deed (TRDesync.Put (Front, ToClient) a z e) /\ a <= y < z /\ exists q, Deed (TRDesync.Made_at ((Front, ToClient), a) ((Front, ToServer), q))).
  { intros Lo. pose proof Lo as Lt. rewrite (front_text k L) in Lt. destruct (at_find _ _ Lt) as (p & t & Et & Rg). unfold txs in Et. rewrite nth_error_map in Et. match type of Et with option_map _ ?y = _ => destruct y as [((i & fin) & t0)|] eqn:Ex; [|discriminate Et] end. injection Et as <-.
    assert (Ex' : nth_error (r_l (T k) Front) p = Some (i, fin, t0)) by (unfold tab_m; cbn [ext r_l]; rewrite nth_error_app1 by exact (nth_lt _ _ _ Ex); exact Ex).
    pose proof (gave_m k Front p i fin t0 L Ex') as Gv.
    assert (Ea : DeltaFact.at_us (txs (r_l (T k) Front)) p = DeltaFact.at_us (txs (r_l (tab_l (lowr (h k))) Front)) p).
    { unfold tab_m. cbn [ext r_l]. unfold txs, DeltaFact.at_us. rewrite map_app, firstn_app, length_map. assert (Lp : p < length (r_l (tab_l (lowr (h k))) Front)) by exact (nth_lt _ _ _ Ex). rewrite (proj2 (Nat.sub_0_le _ _)) by lia. cbn [firstn]. rewrite app_nil_r. reflexivity. }
    rewrite Ea in Gv. assert (Lz : y < length (r_z (T k) Front)) by (unfold tab_m; cbn [ext r_z low jo_px tab_s]; rewrite length_app; lia).
    destruct (stands_m k i L) as (q & Sq).
    { cbn [tab_s r_l] in Ex. rewrite nth_error_map in Ex. destruct (nth_error (g_wr (h_log (hx_b K (jo_px (lowr (h k)))))) p) as [v|] eqn:Ev; [|discriminate Ex]. injection Ex as <- _ _. exact (fw_wr _ _ (few_run K Kq C kf cap B _ (low_seq_ k L)) _ (nth_error_In _ _ Ev)). }
    eexists _, _, _. split; [apply new_deed; [eapply D_gave; [exact Gv|exact (sent_m k Front ToClient L)|exact (Nat.le_lt_trans _ _ _ (proj1 Rg) Lz)]|discriminate]|]. split; [split; [exact (proj1 Rg)|apply Nat.min_glb_lt; [exact (proj2 Rg)|exact Lz]]|].
    exists q. apply new_deed; [eapply D_made; [exact Gv|exact Sq]|exact (fun X => X)]. }
  destruct (Nat.lt_ge_cases y (length (p_out (xp (h k))))) as [Lo|Lo]; [exact (Low Lo)|]. rewrite length_app in Ly.
  destruct (fx_tail K (px (h k))) as [|n|i e] eqn:E; cbn [tail_text length] in Ly; [lia| |].
  - destruct (mix_going k n L E) as (_ & _ & _ & _ & D1 & q & _ & D2). do 3 eexists. split; [exact D1|]. split; [lia|]. exists q. exact D2.
  - destruct (mix_own k i e L E) as (D1 & (q & _ & D2) & _). do 3 eexists. split; [exact D1|]. split; [lia|]. exists q. exact D2.
Qed.

(** *** What is passed on *)
Theorem mix_passed p m : nth_error (t_src (T M)) p = Some (Some m) -> exists q a,
  Deed (TRDesync.Passed ((Front, ToClient), a) ((Back, ToClient), upto (D.s_resp (ng (h M))) m) ((Front, ToServer), q)) /\ a = DeltaFact.at_us (txs (r_l (T M) Front)) p /\
  exists ev i, nth_error (D.s_resp (ng (h M))) m = Some ev /\ Stands Fs Front i q /\ nth_error (g_for (xg (h M))) (D.e_no ev) = Some i /\
    ((exists t fin, Fs M (FGave Front p i a t fin)) \/ exists n, fx_tail K (px (h M)) = TNow n /\ n_rd n = m /\ n_for n = i).
Proof.
  intros Es. pose proof (mrun M (le_n _)) as R. destruct (m_dec_there K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB h M A p m Es) as (c & Dc & Sc). subst m.
  assert (Ff : Fs M (FFrom p (ca_src c) (ca_read c) (ca_made c))) by (split; [exact (le_n _)|apply TF_from; [exact Dc|exact (proj1 Dc)]]).
  destruct (low_of K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ R) as (Rl & To & _).
  unfold tab_m in Es. cbn [ext t_src] in Es. apply nth_app in Es as [(Lp & Es)|(Lp & Es)].
  - cbn [tab_s t_src low jo_px] in Es. rewrite nth_error_map in Es. destruct (nth_error (g_wr (xg (h M))) p) as [w|] eqn:Ew; [|discriminate Es]. cbn in Es. injection Es as Em.
    destruct (HapFacts.pa_wr _ _ (pair_seq K Kq C kf cap B _ (low_seq_ M (le_n _))) w (ca_src c) (nth_error_In _ _ Ew) Em) as (r & Er & Rf & Nf).
    destruct (an_ev _ _ _ (answers_t K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB _ Rl) _ _ Er) as (e & Ee & E1 & E2 & _). cbn [low jo_or] in Ee.
    destruct (stands_m M (wv_no w) (le_n _) (fw_wr _ _ (few_run K Kq C kf cap B _ (low_seq_ M (le_n _))) _ (nth_error_In _ _ Ew))) as (q & Sq).
    assert (Ex : nth_error (r_l (T M) Front) p = Some (down_item (p_out (xp (h M))) w)) by (unfold tab_m; cbn [ext r_l tab_s low jo_px]; rewrite nth_error_app1 by (rewrite length_map; apply nth_error_Some; congruence); exact (map_nth_error _ _ _ Ew)).
    pose proof (gave_m M Front p _ _ _ (le_n _) Ex) as Gf. pose proof (gave_m M Back (ca_src c) (D.e_no e) (D.e_final e) _ (le_n _) (map_nth_error up_item _ _ Ee)) as Gb.
    pose proof (D_passed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ff Gf Gb Sq) as D0. unfold tab_m in D0 at 2. cbn [ext tab_s r_l low jo_or] in D0. rewrite at_up in D0.
    eexists q, _. split; [apply new_deed; [exact D0|exact (fun X => X)]|]. split; [reflexivity|]. exists e, (wv_no w). split; [exact Ee|]. split; [exact Sq|]. split; [rewrite <- E1; congruence|]. left. do 2 eexists. exact Gf.
  - destruct (fx_tail K (px (h M))) as [|n|i e] eqn:E; cbn [tail_src] in Es; destruct (p - _) as [|y] eqn:Ep; try discriminate Es; try (destruct y; discriminate Es). injection Es as En.
    cbn [tab_s t_src low jo_px] in Lp, Ep. rewrite length_map in Lp, Ep. assert (Pn : p = length (g_wr (xg (h M)))) by lia.
    pose proof (going_m M n (le_n _) E) as Go. destruct (stands_m M _ (le_n _) (now_no M n (le_n _) E)) as (q & Sq).
    pose proof (mix_ngx K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB _ R) as N. unfold Tail_ngx in N. rewrite E in N. destruct N as [(ev & b & N1 & N2 & N3 & _) _].
    unfold Tail_ok in To. pose proof (gave_m M Back (n_rd n) (D.e_no ev) (D.e_final ev) _ (le_n _) (map_nth_error up_item _ _ N1)) as Gb. rewrite Pn, <- En in Ff.
    pose proof (D_passed_on Fs _ _ _ (Going_ (length (g_wr (xg (h M)))) (n_for n) (length (p_out (xp (h M)))) (n_t n) true (n_up n)) _ _ _ _ _ _ _ _ Ff Go Gb Sq) as D0. unfold tab_m in D0. cbn [ext tab_s r_l low jo_or go_at] in D0. rewrite at_up in D0.
    exists q, (length (p_out (xp (h M)))). rewrite <- En. split; [apply new_deed; [exact D0|exact (fun X => X)]|]. split.
    { rewrite (front_text M (le_n _)), Pn. unfold tab_m. cbn [ext r_l]. assert (Lm : length (g_wr (xg (h M))) = length (r_l (tab_l (lowr (h M))) Front)) by (cbn [tab_s r_l]; rewrite length_map; reflexivity). rewrite Lm.
      unfold txs, DeltaFact.at_us. rewrite map_app, firstn_app, length_map, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r, firstn_all2 by (rewrite length_map; apply le_n). reflexivity. }
    exists ev, (n_for n). split; [exact N1|]. split; [exact Sq|]. split; [rewrite N3; rewrite E in To; exact (nk_for _ _ _ To)|]. right. exists n. auto.
Qed.
End HIST.
End MIX.
