(** * IV1039 (file DeltaAnyOld): the old domain is in the new one, and the
      same is observed

    E0: the histories of IV-XIII ([DeltaFlowJoint.SDom]): one client that
    writes well-formed requests, a list of them given, and reads the
    responses.  E1: those of [DeltaAnySafe.Wide]: a client that writes any
    octets.

    - [old_here]: what E0 asks of a state gives what E1 asks of it.
      [old_lens]: the text of each request to nginx has the same length,
      whether the rest of its body is taken from the list or left open.
    - [bare]: a state without what the client has read.  [bare_step]: a step
      of the old run is one of the new, or the client only read.
    - [old_wide]: so each history of E0 is one of E1 ([wide]), at the same
      moments.
    - [old_facts], [old_deeds], [old_took], [old_unsent]: the same facts and
      the same deeds are read of both, but for the client's own account
      ([Hop_fact], [Hop_deed]): what it put and asked, how it read the
      responses, and the part that HAProxy has of a request that it has not
      read whole.
    - [old_from_new]: for the other deeds the frozen theorem of IV-XIII
      follows from the new one.  The frozen one says more, and both stay.

    No axiom. *)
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
From IVDelta Require DeltaPartial DeltaReply.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
From FvHttp Require Import HFPersist TREnds TRBook QAFrame QAPace.
From IVDelta Require Import DeltaText DeltaLife DeltaCover DeltaTexts DeltaNgx DeltaFollow DeltaUp.
From IVDelta Require DeltaLead.
From IVDelta Require Import DeltaWhose DeltaDuo DeltaDown.
From FvHttp Require QARead.
From IVDelta Require Import DeltaHop DeltaEnds DeltaBoth.
From IVLife Require Import RplyLook NgxShut RplyPlus.
From IVLife Require Import RespEvents HccClient HccInterim.

From IVDelta Require Import DeltaPast DeltaShut DeltaSide DeltaSent.
From IVLife Require Import RplyPart RplyStream.
From FvHttp Require Import HXWrite HXReply HXPledge HXGrow HXGrowFact HXGrowFrame.
From IVDelta Require Import DeltaOpen DeltaGrow DeltaFlow DeltaFlowOn.
From IVDelta Require Import DeltaJoint DeltaFlowJoint DeltaFact DeltaTable DeltaAnyRead DeltaAnyText DeltaAnyLog DeltaAnySpans DeltaAnyState DeltaAnyTab DeltaAnyOn DeltaAnyHalf DeltaAnyRefuse DeltaAnySafe DeltaAnyAll.
From IVDelta Require Import DeltaSeen DeltaPartial DeltaNoDesync.
From IVDelta Require Import DeltaLaid DeltaFactTR DeltaCore DeltaHalf DeltaReuse.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.

Section GEN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)) (HM : HeadMarks (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variable rp : RProfile.
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation hp t := (p_of K (h_s K (t_e K t))).
Local Abbreviation wrote t := (evs (l_W (h_l K (t_e K t)))).
Local Abbreviation nR t := (length (l_R (h_l K (t_e K t)))).
Local Abbreviation nx t := (h_n K (t_e K t)).
Local Abbreviation lr t := (l_R (h_l K (t_e K t))).
Local Abbreviation lw t := (l_W (h_l K (t_e K t))).
Local Abbreviation E t := (x_e (nx t)).
Local Abbreviation mlog t := (HapBack.b_log (p_back (hp t))).
Local Abbreviation att t := (n_att (t_n K t)).


Local Abbreviation FRun := (frun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation str := (str K).
Local Abbreviation at_t s := (pl_t K (st_p K s)).
Local Abbreviation wr0 t := (length (p_out (hp t))).
Local Abbreviation Here := (Here K cap B).
Local Abbreviation asks_t := (asks_t K).
Local Abbreviation begun := (begun K).
Local Abbreviation made := (made K).
Local Abbreviation text s := (text K s).
Local Abbreviation out_items := (out_items K).
Local Abbreviation last_item := (last_item K).
Local Abbreviation dropped := (dropped K).
Local Abbreviation up_items := (up_items K).
Local Abbreviation no_of := (no_of K).


Local Abbreviation TStep := (tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation later := (later K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 [] rp).
Local Abbreviation PRun := (plrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation PStp := (pstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation FStep := (fstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp []).
Local Abbreviation Qs := (HapDemuxSem.quiet_stages K Kq C).
Local Abbreviation asks_c := (asks_c K B).
Local Abbreviation front_items := (front_items K).
Local Abbreviation frame_of := (frame_of K).
Local Abbreviation tab_of := (tab_of K B).
Local Abbreviation hs t := (h_s K (t_e K t)).
Local Abbreviation hl t := (h_l K (t_e K t)).
Local Abbreviation seen t := (HapNums.seen K (s_f K (hs t))).

Local Abbreviation Past w := (forall k, HapDemux.d_st K w <> HapState.MHdr k).

Local Abbreviation wire t := (i_wire (x_i (nx t))).

Local Abbreviation Whole := (RplyStream.Whole K).

Local Abbreviation line_t := (conn * dir)%type.
Local Abbreviation wst := (wst K).
Local Abbreviation base := (base K).
Local Abbreviation tab_w := (tab_w K B).
Local Abbreviation wrun := (wrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Local Abbreviation wstep := (wstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Local Abbreviation Here_w := (Here_w K cap B).

Local Abbreviation Any_facts := (Any_facts K B).
Local Abbreviation Wide := (Wide K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Variables (qs : list request) (cx : HFTargetUri.inbound).
Local Abbreviation Env2 := (Env2 K cap B qs [] cx).
Local Abbreviation SDom := (SDom K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs cx rp).
Local Abbreviation TRunq := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation TStepq := (tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation PStpq := (pstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation FRunq := (frun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation FStepq := (fstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation otexts := (otexts K qs).

(** ** What the old domain asks gives what the new one asks *)
Section STATE.
Variable t : two_st K.
Hypotheses (Rn : TRunq t) (En : Env2 t).
Lemma old_scene : Scene K cap B qs [] (gof K (t_e K t)). Proof. exact (en_scene _ _ _ _ _ _ _ (e2_env _ _ _ _ _ _ _ En)). Qed.
Lemma old_nlog : nlog K Qs kf cap (HapMany.begin K Qs false B) (hs t) (hl t) (t_n K t).
Proof. exact (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp t Rn). Qed.
Lemma old_slog : slog K Qs kf cap (HapMany.begin K Qs false B) (hs t) (hl t).
Proof. apply (proj2 (HapNums.nlog_any _ _ _ _ _ _ _)). eexists. exact old_nlog. Qed.
Lemma old_wr : exists z, had K B (hs t) ++ z = xs (map ser qs) ++ xs []. Proof. exact (t_wr K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs [] cx rp t Rn En). Qed.
Lemma old_held w0 h : In w0 (seen t) -> so_far K w0 = Some h -> exists q lin, In q qs /\ HapFeedSrc.Held K q w0 lin /\ HapForward.FlagsOf q (HapDemux.d_flags K w0).
Proof.
  intros I So. destruct old_wr as (z & Wr). destruct old_scene as [S1 S2 S3 S4 S5 S6 S7 S8 S9]. cbn [gof g_s] in *. destruct (In_nth_error _ _ I) as (i & Ei). destruct (so_some K w0 h So) as (lin & El & [(Sd & _)|(Sd & _)]).
  - destruct (Nat.lt_ge_cases i (HapFeed.nreq K (s_f K (hs t)))) as [L|L]; [pose proof (kept_done K Kq C kf IO cap B _ _ old_slog i w0 Ei L); congruence|].
    assert (i = HapFeed.nreq K (s_f K (hs t))) as -> by (pose proof (nth_lt _ _ _ Ei) as X; rewrite HapNums.seen_len in X; lia). rewrite HapNums.seen_last in Ei. injection Ei as <-.
    destruct (now_held K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 old_slog Wr S4 S6 (or_introl Sd)) as (q & l0 & c & Eq & H & _). exists q, l0. split; [exact (nth_error_In _ _ Eq)|]. split; [exact H|]. exact (S5 _ _ q (HapNums.seen_last K _) Eq (or_introl Sd)).
  - destruct (seen_held K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 old_slog Wr S4 S5 S6 i w0 Ei Sd) as (q & l0 & Eq & H & _ & F). exists q, l0. split; [exact (nth_error_In _ _ Eq)|]. auto.
Qed.
Lemma old_fits : DeltaAnyText.Fits K (hs t).
Proof.
  intros w0 h I So l El. destruct (old_held w0 h I So) as (q & lin & Iq & H & Fq). pose proof (sc_plain _ _ _ _ _ _ old_scene) as P. rewrite Forall_forall in P. destruct (P q Iq) as (Ok & _).
  rewrite (he_line _ _ _ _ H) in El. injection El as <-. destruct (held_good K q w0 lin Ok H Fq []) as (_ & [_ S2 S3 S4] & _). auto.
Qed.
Lemma old_settled : DeltaAnyText.Settled K (hs t).
Proof. intros G Sd _. destruct (sc_hand _ _ _ _ _ _ old_scene) as [X|[X|(_ & _ & X)]]; cbn [gof g_s] in X; [rewrite G in X; destruct (Nat.neq_succ_diag_l _ X)|congruence|exact X]. Qed.
(** The two texts of a message of which the body has not come whole have one
    length. *)
Lemma old_lens : map (@length _) (asks_t t) = map (@length _) (otexts t).
Proof.
  destruct old_wr as (z & Wr). pose proof old_scene as Sc. destruct Sc as [S1 S2 S3 S4 S5 S6 S7 S8 S9]. cbn [gof g_s] in *. unfold DeltaTexts.otexts, HccWhose.msgs, DeltaAnyState.asks_t. rewrite !map_map. apply map_ext_in. intros g I. cbn [gof g_s]. unfold whole_text.
  destruct (hx_eom (snd g)) eqn:Eo; [reflexivity|]. destruct (In_nth_error _ _ I) as (k & Ek). destruct (forwarded _ _ _ _ _ _ _ _ old_nlog) as (_ & _ & Fw). destruct (Fw k g Ek) as (i & Ei & _ & w0 & Ew & So). destruct g as (p, h). cbn [snd fst] in *.
  destruct (so_some K w0 h So) as (lin & El & [(Sd & Hh & _)|(_ & Dh)]); [|destruct (HapOutput.d_message _ _ Dh) as (_ & _ & X & _); congruence].
  assert (i = HapFeed.nreq K (s_f K (hs t))) as ->.
  { destruct (Nat.lt_ge_cases i (HapFeed.nreq K (s_f K (hs t)))) as [L|L]; [pose proof (kept_done K Kq C kf IO cap B _ _ old_slog i w0 Ew L); congruence|]. pose proof (nth_lt _ _ _ Ew) as X. rewrite HapNums.seen_len in X. lia. }
  rewrite HapNums.seen_last in Ew. injection Ew as <-. destruct (owned _ _ _ _ _ _ _ _ old_nlog) as (Pt & _).
  assert (Gt : p_got (p_of K (hs t)) = S (HapFeed.nreq K (s_f K (hs t)))).
  { pose proof (pt_low _ _ _ _ _ _ Pt) as X. rewrite Forall_forall in X. specialize (X _ (nth_error_In _ _ Ei)). destruct (pt_got _ _ _ _ _ _ Pt) as [G|G]; [rewrite G in X; lia|exact G]. }
  destruct (beside_whole K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 old_slog Wr S4 S5 S6 S7) as (_ & _ & _ & hs1 & _ & _ & _ & _ & _ & Cu). destruct (Cu Sd Gt) as (q & l0 & rest & Eq & H & Er & _ & HD).
  destruct (beside_any K Kok Kq C kf OK QOK IO HR HM cap Hcap B _ _ S2 old_slog old_settled) as (_ & _ & _ & hs2 & _ & _ & _ & _ & Ca). destruct (Ca Sd Gt ltac:(congruence)) as (l1 & El1 & _ & HD').
  pose proof (he_line _ _ _ _ H) as El0. rewrite El in El0, El1. injection El0 as <-. injection El1 as <-. unfold body_now. rewrite Eq. rewrite Hh. cbn [hx_eom shape hx_blks fst snd].
  change (front_part (front_of (rec_now K (HapFeed.cur K (s_f K (hs t))) lin) ++ BEoh :: dat (HapDemux.d_data K (HapFeed.cur K (s_f K (hs t)))))) with (front_part (hx_blks (shape (front_of (rec_now K (HapFeed.cur K (s_f K (hs t))) lin)) (HapDemux.d_data K (HapFeed.cur K (s_f K (hs t)))) false))).
  rewrite (front_shape _ _ _ (proj1 (front_headed _))). assert (Nh : forall k0, HapDemux.d_st K (HapFeed.cur K (s_f K (hs t))) <> HapState.MHdr k0) by (rewrite Sd; discriminate).
  assert (Iw : In (HapFeed.cur K (s_f K (hs t))) (seen t)) by (apply in_or_app; right; left; reflexivity).
  assert (Tx : forall d h1, D (HRec lin (HapDemux.d_hdrs K (HapFeed.cur K (s_f K (hs t)))) (HapDemux.d_flags K (HapFeed.cur K (s_f K (hs t)))) (HapDemux.d_body K (HapFeed.cur K (s_f K (hs t)))) d) = DFwd h1 ->
    length (HapBackConn.text (p, shape (front_of (rec_now K (HapFeed.cur K (s_f K (hs t))) lin)) d true)) = length (HapFeedOut.head_text p (rec_now K (HapFeed.cur K (s_f K (hs t))) lin)) + length d).
  { intros d h1 Dc. pose proof (good_seen K Kok Kq C kf OK QOK IO HR HM cap Hcap B _ _ S2 old_slog _ lin h1 d Iw Nh El Dc) as G. pose proof (d_shape _ _ Dc) as Es. pose proof (HapFeedOut.text_is p _ _ G Dc) as X. rewrite Es in X. unfold HapBackConn.text. cbn [fst snd]. change (shape (front_of (rec_now K (HapFeed.cur K (s_f K (hs t))) lin)) d true) with (shape (front_of (HRec lin (HapDemux.d_hdrs K (HapFeed.cur K (s_f K (hs t)))) (HapDemux.d_flags K (HapFeed.cur K (s_f K (hs t)))) (HapDemux.d_body K (HapFeed.cur K (s_f K (hs t)))) d)) d true).
    cbn [hr_data] in X. rewrite X, length_app. reflexivity. }
  rewrite (Tx _ _ HD), (Tx _ _ HD'). f_equal. destruct S7 as [X|[X|(_ & _ & Cn)]]; [rewrite Gt in X; destruct (Nat.neq_succ_diag_l _ X)|congruence|].
  destruct (now_held K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 old_slog Wr S4 S6 (or_introl Sd)) as (q' & l2 & c & Eq' & _ & _ & _ & Ln & _). rewrite Eq in Eq'. injection Eq' as <-. specialize (Ln Sd).
  unfold pad_now. rewrite length_app, repeat_length. lia.
Qed.
Lemma old_len_all : length (concat (asks_t t)) = length (concat (otexts t)).
Proof. pose proof (f_equal (@length _) old_lens) as Ln. rewrite !length_map in Ln. rewrite !us_all, !us_sum, old_lens. f_equal. f_equal. exact Ln. Qed.
Theorem old_here : Here t.
Proof.
  pose proof old_scene as Sc. split; [exact (sc_fit _ _ _ _ _ _ Sc)|exact old_fits|exact old_settled| |exact (sc_going _ _ _ _ _ _ Sc)|exact (e2_src _ _ _ _ _ _ _ En)].
  pose proof (sc_short _ _ _ _ _ _ Sc) as X. unfold NgxHF.Short in *. rewrite old_len_all. exact X.
Qed.
End STATE.
(** ** Without the client's reader

    The runs of the old domain have a client that reads the responses, and
    those of the new one have none: whoever writes any octets may read as it
    likes.  [bare s] is the state [s] without what the client has read; what
    it has received is still there. *)
Definition bare_t (t : two_st K) : two_st K := T2 K (t_e K t) (t_n K t) (Cli (c_got (t_k K t)) []).
Definition bare_p (p : plus K) : plus K := Pl K (bare_t (pl_t K p)) (pl_up K p) (pl_eof K p) (pl_out K p) (pl_shut K p) 0 (pl_ceof K p).
Definition bare (s : str) : str := Str K (bare_p (st_p K s)) (st_c K s) (st_out K s) (st_got K s) (st_fate K s) (st_shut K s) (st_ceof K s).
Lemma bare_tstep t t' : TStepq t t' -> bare_t t' = bare_t t \/ TStep (bare_t t) (bare_t t').
Proof.
  intros S. destruct S as [e e' n k X|e n k x X|e n k k' X]; unfold bare_t; cbn [t_e t_n t_k c_got].
  - right. apply TProg. exact X.
  - right. exact (TRecv K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp [] e n (Cli (c_got k) []) x X).
  - left. destruct X. reflexivity.
Qed.
Lemma bare_pstep p p' : PStpq p p' -> bare_p p' = bare_p p \/ PStp (bare_p p) (bare_p p').
Proof.
  intros S. destruct S as [t t' up eof out sh cl ce S L1 L2 L3|t up eof out sh cl ce m n R L D0|t up out sh cl ce S E1|t up eof out cl ce n L|t up eof cl ce E1|t up eof out sh cl ce m n A1 L D0|t up eof out cl E1]; unfold bare_p; cbn [pl_t pl_up pl_eof pl_out pl_shut pl_cli pl_ceof].
  - destruct (bare_tstep _ _ S) as [E1|S'].
    + left. pose proof (f_equal (t_e K) E1) as E2. cbn [bare_t t_e] in E2. rewrite E1, E2. f_equal. lia.
    + right. apply (PStep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp [] (bare_t t) (bare_t t') up eof out sh 0 ce S'); [exact L1|cbn; lia|exact L3].
  - right. eapply PLook; [exact R|exact L|exact D0].
  - right. apply PEof; assumption.
  - right. apply PSent. exact L.
  - right. exact (PShut K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp [] (bare_t t) up eof 0 ce E1).
  - left. reflexivity.
  - right. apply PCEof. exact E1.
Qed.
Lemma bare_steps p p' : under_steps K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs p p' -> under_steps K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp [] (bare_p p) (bare_p p').
Proof.
  intros U. induction U as [p|p p' p'' _ IH S]; [constructor|]. destruct (bare_pstep _ _ S) as [->|S']; [exact IH|]. eapply USS; eassumption.
Qed.
Lemma bare_whole p : bare (Whole p) = Whole (bare_p p). Proof. reflexivity. Qed.
Theorem bare_step s s' : FStepq s s' -> bare s' = bare s \/ FStep (bare s) (bare s').
Proof.
  intros S. destruct S as [p p' S|p a m h Rd Oh Lh Wh Sh Ch|p c out gt k Lk Fk Lu|p p' c out gt f sh ce S U0 Lo Lg Sh|p c out gt n p' Bd Ck Cp Sh Ch|p c out gt n Bd Lk Ef Ll|p c out gt Bd Ef Ll|p c out gt f Nf|p Sh|p c out gt f z Lz Nf|p o out gt f sh z Hf Lz|p c out gt f Hf Lz|p o out f Nf].
  - rewrite !bare_whole. destruct (bare_pstep _ _ S) as [->|S']; [left; reflexivity|right; apply SWhole; exact S'].
  - right. refine (SOpen K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp [] (bare_p p) a m h _ Oh Lh Wh Sh Ch). destruct Rd. constructor; assumption.
  - right. exact (SMore K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp [] (bare_p p) c out gt k Lk Fk Lu).
  - destruct (bare_pstep _ _ S) as [E1|S']; [left; unfold bare; cbn [st_p st_c st_out st_got st_fate st_shut st_ceof]; rewrite E1; reflexivity|]. right.
    refine (SUnder K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp [] (bare_p p) (bare_p p') c out gt f sh ce S' _ Lo Lg Sh). destruct U0 as [[] ? ? ?]. constructor; [constructor; assumption|assumption|assumption|assumption].
  - right. rewrite bare_whole. refine (SDone K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp [] (bare_p p) c out gt n (bare_p p') Bd Ck _ Sh Ch). destruct Cp as [C1 C2 C3 C4 C5 C6 C7 C8]. constructor; try assumption. exact (bare_steps _ _ C1).
  - right. exact (SCut K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp [] (bare_p p) c out gt n Bd Lk Ef Ll).
  - right. exact (SEnd K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp [] (bare_p p) c out gt Bd Ef Ll).
  - right. exact (SLost K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp [] (bare_p p) c out gt f Nf).
  - right. rewrite bare_whole. exact (SLost0 K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp [] (bare_p p) Sh).
  - right. exact (SSent K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp [] (bare_p p) c out gt f z Lz Nf).
  - right. exact (SGot K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp [] (bare_p p) o out gt f sh z Hf Lz).
  - right. exact (SShut K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp [] (bare_p p) c out gt f Hf Lz).
  - right. exact (SCEof K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp [] (bare_p p) o out f Nf).
Qed.
Theorem bare_run s : FRunq s -> FRun (bare s).
Proof. induction 1 as [|s s' _ IH S]; [apply SR0|]. destruct (bare_step _ _ S) as [->|S']; [exact IH|eapply SRS; eassumption]. Qed.
Lemma bare_here s : FRunq s -> Env2 (at_t s) -> Here (at_t (bare s)).
Proof.
  intros R En. assert (Rn : TRunq (at_t s)) by (eapply forgets_run; eapply RplyStream.under; exact R). destruct (old_here _ Rn En) as [H1 H2 H3 H4 H5 H6]. constructor; assumption.
Qed.

(** ** Each history of the old domain is one of the new (E0 in E1)

    Where the client only read, the bare states are the same: the new
    history stays where it is ([WS_stay]). *)
Definition wide (h : nat -> str) (k : nat) : wst := W_run K (bare (h k)).
Lemma runs_wide s : FRun s -> wrun (W_run K s).
Proof. induction 1 as [|s s' _ IH S]; [apply WR0|]. eapply WRS; [exact IH|]. apply WS_run. exact S. Qed.
Theorem old_wide h M : SDom h M -> Wide (wide h) M.
Proof.
  intros D. constructor.
  - apply runs_wide, bare_run. eapply sdom_run; [exact D|lia].
  - intros k Lk. assert (S0 : FStepq (h k) (h (S k))) by (eapply sd_steps; eassumption). unfold wide. destruct (bare_step _ _ S0) as [->|S]; [apply WS_stay|apply WS_run; exact S].
  - intros k Lk. apply bare_here; [eapply sdom_run|eapply sdom_env]; eassumption.
Qed.

(** ** The same is observed

    [Hop_fact]: a fact that is not the client's own account.  Not among
    them: what the client wrote as which request, and what it read as which
    response; the octets that came, which no deed names. *)
Definition Hop_fact (f : ifact) : Prop :=
  match f with
  | FPut c _ _ _ | FRead c _ _ _ _ _ => c = Back
  | FSent c w _ => (c, w) <> (Front, ToServer)
  | FCame _ _ _ | FSaw _ | FStop _ => False
  | _ => Logic.True
  end.
Record Same_view (c : conn) (v v' : hview) : Prop := mkSameView {
  sv_ask : c = Back -> v_ask v = v_ask v'; sv_rsp : v_rsp v = v_rsp v';
  sv_put : c = Back -> forall x, In x (v_put v) <-> In x (v_put v'); sv_took : v_took v = v_took v';
  sv_gave : v_gave v = v_gave v'; sv_read : c = Back -> v_read v = v_read v'; sv_shut : v_shut v = v_shut v'; sv_left : v_left v = v_left v' }.
Lemma same_view c v v' f : Same_view c v v' -> Hop_fact f -> ViewFact c v f -> ViewFact c v' f.
Proof.
  intros [S1 S2 S3 S4 S5 S6 S7 S8] H F. destruct F; cbn [Hop_fact] in H; try contradiction.
  - destruct c; [destruct (H eq_refl)|]. rewrite (S1 eq_refl). apply VF_ask.
  - rewrite S2. apply VF_rsp.
  - subst c. apply VF_put. apply (S3 eq_refl). assumption.
  - apply VF_took. rewrite <- S4. assumption.
  - apply VF_gave. rewrite <- S5. assumption.
  - subst c. apply VF_read. rewrite <- (S6 eq_refl). assumption.
  - apply VF_shut. rewrite <- S7. assumption.
  - apply VF_http. rewrite <- S8. assumption.
Qed.
Lemma same_back c v v' : Same_view c v v' -> Same_view c v' v.
Proof. intros [S1 S2 S3 S4 S5 S6 S7 S8]. constructor; auto; try (intros E0; intros; symmetry; auto). Qed.
Lemma lens_at us us' k : map (@length _) us = map (@length _) us' -> at_us us k = at_us us' k.
Proof. intros E0. rewrite !us_sum, E0. reflexivity. Qed.
Lemma lens_put us us' n x : map (@length _) us = map (@length _) us' -> In x (put_ us n) -> In x (put_ us' n).
Proof.
  intros E0 I. destruct x as ((i & a) & m). apply put_from in I as (u & Eu & -> & -> & Lo). pose proof (map_nth_error (@length _) _ _ Eu) as Q. rewrite E0, nth_error_map in Q. match type of Q with option_map _ ?y = _ => destruct y as [u'|] eqn:Eu' end; [|discriminate Q]. injection Q as Q.
  rewrite (lens_at _ _ i E0) in Lo |- *. rewrite <- Q. exact (put_there _ _ _ _ Eu' Lo).
Qed.
Lemma lens_took us us' n : (forall k, k <= n -> at_us us k = at_us us' k) -> took_ us n = took_ us' n.
Proof. intros E0. unfold took_. apply map_ext_in. intros k I. apply in_seq in I. rewrite !E0 by lia. reflexivity. Qed.
Lemma gave_front l n : gave_ (firstn n l) (length (firstn n l)) = gave_ l n.
Proof.
  unfold gave_. rewrite firstn_all. apply map_ext_in. intros (i & x) I. cbn [fst snd]. f_equal. f_equal. f_equal.
  pose proof (num_low _ _ I) as L. cbn [fst] in L. rewrite length_firstn in L.
  unfold txs, at_us. rewrite <- firstn_map, firstn_firstn, Nat.min_l by lia. reflexivity.
Qed.
(** What HAProxy has read of the client: the client's requests, each at its
    place. *)
Lemma old_lens_c t : TRunq t -> Env2 t -> length (asks_c t) = done_count K (s_f K (hs t)) /\ forall k, k <= done_count K (s_f K (hs t)) -> at_us (asks_c t) k = at_us (map ser qs) k.
Proof.
  intros Rn En. destruct (old_wr _ Rn En) as (z & Wr). destruct (old_scene _ En) as [S1 S2 S3 S4 S5 S6 S7 S8 S9]. cbn [gof g_s] in *.
  destruct (taken_at K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 (old_slog _ Rn) Wr S4 S6) as (E1 & E2 & E3).
  assert (Ln : length (asks_c t) = done_count K (s_f K (hs t))) by (unfold DeltaAnyTab.asks_c; rewrite E1, !length_map, List.length_seq; reflexivity). split; [exact Ln|].
  induction k as [|k IH]; intros Lk; [reflexivity|]. specialize (IH ltac:(lia)). destruct (nth_some (map ser qs) k ltac:(rewrite length_map; lia)) as (u & Eu).
  assert (Ec : nth_error (asks_c t) k = Some (at_place (had K B (hs t)) (HapFwdObs.place (map ser qs) k))).
  { unfold DeltaAnyTab.asks_c. rewrite E1, map_map. rewrite nth_error_map, (nth_error_nth' _ 0) by (rewrite List.length_seq; lia). rewrite List.seq_nth by lia. reflexivity. }
  rewrite (at_us_S _ _ _ Ec), (at_us_S _ _ _ Eu), IH. f_equal. pose proof (E3 k ltac:(lia)) as L. unfold at_place, HapFwdObs.place in *. cbn [fst snd] in *. rewrite length_firstn, length_skipn. rewrite !DeltaPartial.xlen_us in *. rewrite (at_us_S _ _ _ Eu) in *. lia.
Qed.
Section FACTS.
Variables (h : nat -> str) (M k : nat).
Hypotheses (D0 : SDom h M) (Lk : k <= M).
Lemma old_run : FRunq (h k). Proof. eapply sdom_run; eassumption. Qed.
Lemma old_trun : TRunq (at_t (h k)). Proof. eapply forgets_run; eapply RplyStream.under; exact old_run. Qed.
Lemma old_env : Env2 (at_t (h k)). Proof. eapply sdom_env; eassumption. Qed.
Lemma old_view c : Same_view c (match c with Front => down_state K B qs (h k) | Back => up_state K qs (h k) end) (view_t c (tab_w (wide h k))).
Proof.
  pose proof (old_lens _ old_trun old_env) as Ln. destruct (old_lens_c _ old_trun old_env) as (Lc & Ac). destruct c.
  - constructor; try discriminate; try reflexivity.
    + cbn [down_state view_t v_took]. unfold down_count. cbn [u_done]. change (a_us (tab_w (wide h k)) Front) with (asks_c (at_t (h k))). change (a_n (tab_w (wide h k)) Front) with (length (asks_c (at_t (h k)))). rewrite Lc. apply lens_took. intros j Lj. symmetry. exact (Ac j Lj).
    + cbn [down_state view_t v_gave]. change (r_l (tab_w (wide h k)) Front) with (front_items (h k)). unfold DeltaAnyTab.front_items. symmetry. apply gave_front.
  - constructor; try reflexivity.
    + intros _ x. cbn [up_state view_t v_put]. change (a_us (tab_w (wide h k)) Back) with (asks_t (at_t (h k))). split; apply lens_put; [symmetry|]; exact Ln.
    + cbn [up_state view_t v_took]. change (a_us (tab_w (wide h k)) Back) with (asks_t (at_t (h k))). apply lens_took. intros j _. symmetry. exact (lens_at _ _ j Ln).
Qed.
Lemma old_fwd i j : nth_error (att (at_t (h k))) j = Some i <-> Seen K B qs h M k (FFwd i j).
Proof.
  split.
  - intros Ej. destruct (forwarded _ _ _ _ _ _ _ _ (old_nlog _ old_trun)) as (Lm & _). assert (Lo : j < length (otexts (at_t (h k)))) by (unfold DeltaTexts.otexts, HccWhose.msgs; rewrite length_map; cbn [gof g_s]; rewrite <- Lm; exact (nth_lt _ _ _ Ej)).
    destruct (nth_some _ _ Lo) as (o & Eo). assert (X : exists i', Seen K B qs h M k (FFwd i' j)) by (eapply fwd_seen; eassumption). destruct X as (i' & X). pose proof X as X0. inversion X as [c0 f Vf| | |i0 j0 W| |]; subst; [destruct c0; inversion Vf|]. destruct W as (W & _). rewrite Ej in W. injection W as ->. exact X0.
  - intros X. inversion X as [c0 f Vf| | |i0 j0 W| |]; subst; [destruct c0; inversion Vf|]. exact (proj1 W).
Qed.
Theorem old_facts f : Hop_fact f -> Any_facts (wide h) M k f <-> Seen_to K B qs h M k f.
Proof.
  intros Hf. unfold DeltaAnySafe.Any_facts, Seen_to. split; intros (_ & F); (split; [exact Lk|]).
  - inversion F as [c0 f0 Vf|g G|p c Dc Lc|i j W|fr Ef]; subst.
    + apply (SE_view _ _ _ _ _ _ c0). exact (same_view _ _ _ _ (same_back _ _ _ (old_view c0)) Hf Vf).
    + apply SE_going. exact G.
    + apply SE_from; [exact Dc|exact Lc].
    + apply old_fwd. exact W.
    + change (frame_of (h k) = Some fr) in Ef. unfold DeltaAnyTab.frame_of in Ef. destruct (st_c K (h k)) as [c|] eqn:Ec; [|discriminate Ef]. injection Ef as <-. cbn [f_m f_j f_a f_l f_b f_n]. apply (SE_framed K B qs h M k c Ec).
  - inversion F as [c0 f0 Vf|g G|p c Dc Lc|i j W|c Ec|w Ew]; subst.
    + apply (TF_view _ _ k c0). exact (same_view _ _ _ _ (old_view c0) Hf Vf).
    + apply TF_going. exact G.
    + apply TF_from; [exact Dc|exact Lc].
    + apply TF_fwd. apply old_fwd in F. exact F.
    + apply (TF_framed _ _ k (Framing (nR (at_t (h k))) (now_up (hp (at_t (h k)))) (p_pos (hp (at_t (h k)))) (oh_len (cu_h c)) (oh_bound (cu_h c)) (cu_k c))). change (frame_of (h k) = Some (Framing (nR (at_t (h k))) (now_up (hp (at_t (h k)))) (p_pos (hp (at_t (h k)))) (oh_len (cu_h c)) (oh_bound (cu_h c)) (cu_k c))). unfold DeltaAnyTab.frame_of. rewrite Ec. reflexivity.
    + destruct Hf.
Qed.
End FACTS.
(** ** So are the deeds

    [Hop_deed]: a deed of HAProxy or nginx on what they wrote, and on what
    they read whole; not what the client put and asked, how it read the
    responses, or the part that HAProxy has of a request that it has not read
    whole. *)
Local Abbreviation asks_line := ((Front, ToServer) : line_t).
Local Abbreviation tells_line := ((Front, ToClient) : line_t).
Definition Hop_deed (d : TRDesync.deed line_t) : Prop :=
  match d with
  | TRDesync.Put l _ _ _ => l <> asks_line
  | TRDesync.Asked q _ => fst q <> asks_line
  | TRDesync.Got l _ _ v => l <> tells_line /\ (l = asks_line -> v = true)
  | TRDesync.Then_ r q _ => r = true -> fst q <> tells_line
  | TRDesync.Used q _ => fst q <> tells_line
  | _ => Logic.True
  end.
Section MONO.
Variables F F' : nat -> ifact -> Prop.
Hypothesis Mono : forall k f, Hop_fact f -> F k f -> F' k f.
Lemma stands_mono c i q : Stands F c i q -> Stands F' c i q.
Proof. intros [X|(k & j & a & E0 & X)]; [left; exact X|right]. exists k, j, a. split; [exact E0|]. apply Mono; [exact Logic.I|exact X]. Qed.
Ltac hop_side := cbn [Hop_fact]; first [exact Logic.I|discriminate|reflexivity|match goal with c : conn |- _ => destruct c; first [reflexivity|discriminate|exfalso; cbn in *; tauto] end].
Ltac hop := first [apply stands_mono; eassumption|eapply Mono; [|eassumption]; hop_side|assumption].
Lemma did_mono d : Hop_deed d -> Did F d -> Did F' d.
Proof.
  intros H D. destruct D; cbn [Hop_deed fst] in H.
  - eapply D_put; hop.
  - eapply D_asked; hop.
  - eapply D_took; hop.
  - eapply D_gave; hop.
  - eapply D_cut; hop.
  - eapply D_going; hop.
  - eapply D_gave_on; hop.
  - eapply D_gave_over; hop.
  - eapply D_read; hop.
  - eapply D_read_on; hop.
  - eapply D_read_over; hop.
  - eapply D_used; hop.
  - eapply D_reads; hop.
  - eapply D_uses; hop.
  - eapply D_made; hop.
  - eapply D_made_on; hop.
  - eapply D_passed; hop.
  - eapply D_passed_on; hop.
  - eapply D_behalf; hop.
Qed.
Lemma took_mono c x n w : c = Back -> Took_ F (c, w) x n -> Took_ F' (c, w) x n.
Proof.
  intros Ec T0. inversion T0; subst.
  - eapply T_read; hop.
  - eapply T_pass; hop.
  - eapply T_took; hop.
Qed.
End MONO.
Local Abbreviation any_part := (any_part K).
Local Abbreviation Any_deeds := (Any_deeds K B).
Local Abbreviation Any_took := (Any_took K B).
Section DEEDS.
Variables (h : nat -> str) (M : nat).
Hypothesis D0 : SDom h M.
Lemma old_part k w i a z : any_part (wide h) M k Back w i a z <-> part_of K qs rp h M k Back w i a z.
Proof.
  unfold DeltaAnySafe.any_part, part_of. split; intros (L & P); (split; [exact L|]).
  - inversion P as [sp Ip|m Rd Lu]; subst; [apply (HW_ngx_ask K qs rp (h k) sp Ip)|exact (HW_hap_rsp K qs rp (h k) m Rd Lu)].
  - inversion P as [|sp Ip|m Rd Lu|]; subst; [apply (HA_ngx_ask K (bare (h k)) sp Ip)|exact (HA_hap_rsp K (bare (h k)) m Rd Lu)].
Qed.
Lemma mono_to k f : Hop_fact f -> Any_facts (wide h) M k f -> Seen_to K B qs h M k f.
Proof. intros H F. apply (old_facts h M k D0 (proj1 F) f H). exact F. Qed.
Lemma mono_from k f : Hop_fact f -> Seen_to K B qs h M k f -> Any_facts (wide h) M k f.
Proof. intros H F. apply (old_facts h M k D0 (proj1 F) f H). exact F. Qed.
Lemma part_back k c w i a z : any_part (wide h) M k c w i a z -> c = Back.
Proof. intros (_ & P). inversion P; reflexivity. Qed.
Theorem old_deeds d : Hop_deed d -> Any_deeds (wide h) M d <-> IV_deeds K B qs rp h M d.
Proof.
  intros H. split.
  - intros (D & _). destruct D as [d D|k c w i a z P|k c i a z x P R].
    + apply DH_did. exact (did_mono _ _ mono_to d H D).
    + pose proof (part_back _ _ _ _ _ _ P) as ->. eapply DH_got. apply old_part. exact P.
    + pose proof (part_back _ _ _ _ _ _ P) as ->. eapply DH_used; [|exact R]. apply old_part. exact P.
  - intros D. split.
    + destruct D as [d D|k c w i a z P|k c i a z x P R].
      * apply DH_did. exact (did_mono _ _ mono_from d H D).
      * assert (c = Back) as -> by (destruct H as (H1 & H2); destruct c; [destruct w; [destruct (H1 eq_refl)|discriminate (H2 eq_refl)]|reflexivity]). eapply DH_got. apply old_part. exact P.
      * assert (c = Back) as -> by (destruct c; [destruct (H eq_refl)|reflexivity]). eapply DH_used; [|exact R]. apply old_part. exact P.
    + intros X. destruct d; cbn [DeltaAnySafe.Of_client Hop_deed] in *; try contradiction; exact (H X).
Qed.
Theorem old_took w x n : Any_took (wide h) M (Back, w) x n <-> IV_took K B qs rp h M (Back, w) x n.
Proof.
  split.
  - intros (T0 & _). inversion T0 as [l x0 n0 T1|k c w0 i a z x0 P R]; subst; [apply TH_took; exact (took_mono _ _ mono_to Back x n w eq_refl T1)|]. eapply TH_half; [apply old_part; exact P|exact R].
  - intros T0. split; [|discriminate]. inversion T0 as [l x0 n0 T1|k c w0 i a z x0 P R]; subst; [apply TH_took; exact (took_mono _ _ mono_from Back x n w eq_refl T1)|]. eapply TH_half; [apply old_part; exact P|exact R].
Qed.
Theorem old_unsent l x : l <> asks_line -> Any_unsent K B (wide h) M l x <-> IV_unsent K B qs rp h M l x.
Proof.
  intros N. split.
  - intros (U & _) a z e D. apply (U a z e). apply old_deeds; [exact N|exact D].
  - intros U. split; [|exact N]. intros a z e D. apply (U a z e). apply old_deeds; [exact N|exact D].
Qed.
End DEEDS.
(** So of a history of the old domain the new theorem says again what the old
    one says of these deeds.  The old one says more: there the client's own
    account is among the deeds.  Both stay. *)
Lemma desync_mono (D D' : TRDesync.deed line_t -> Prop) (T T' : line_t -> nat -> xid -> Prop) (U U' : line_t -> nat -> Prop) :
  (forall d, D d -> D' d) -> (forall l x n, T l x n -> T' l x n) -> (forall l x, U l x -> U' l x) -> TRUnits.Desync_u D T U -> TRUnits.Desync_u D' T' U'.
Proof.
  intros HD HT HU [[X|(l & x & n & X1 & X2)]|[X|[X|X]]].
  - left. left. destruct X; [eapply TRDesync.DM_inside|eapply TRDesync.DM_across|eapply TRDesync.DM_short|eapply TRDesync.DM_long|eapply TRDesync.DM_cut]; eauto.
  - left. right. exists l, x, n. auto.
  - right. left. destruct X as (l & a & z & e & x & q & n & n' & D1 & D2 & D3 & D4 & D5 & D6). exists l, a, z, e, x, q, n, n'. auto 10.
  - right. right. left. destruct X; [eapply TRDesync.DA_other|eapply TRDesync.DA_none|eapply TRDesync.DA_passed|eapply TRDesync.DA_own|eapply TRDesync.DA_passed_none]; eauto.
  - right. right. right. destruct X as (m & x & y & D1 & D2 & D3). exists m, x, y. auto.
Qed.
Theorem old_from_new h M : SDom h M -> ~ TRUnits.Desync_u (fun d => Hop_deed d /\ IV_deeds K B qs rp h M d) (fun l x n => fst l = Back /\ IV_took K B qs rp h M l x n) (fun l x => l <> asks_line /\ IV_unsent K B qs rp h M l x).
Proof.
  intros D0 X. apply (any_no_desync K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp (wide h) M (old_wide h M D0)). revert X. apply desync_mono.
  - intros d (H & D). apply (old_deeds h M D0 d H). exact D.
  - intros (c & w) x n (E0 & T0). cbn [fst] in E0. subst c. apply (old_took h M D0). exact T0.
  - intros l x (N & U0). apply (old_unsent h M D0 l x N). exact U0.
Qed.
End GEN.
