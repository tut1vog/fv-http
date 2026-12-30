(** * IV1036 (file DeltaAnyRefuse): HAProxy refuses a request

    HAProxy does not forward what its parser refuses.  It writes a response of
    its own and closes (mux_h1.c: h1_handle_bad_req, h1_handle_parsing_error;
    h1_send_error).  [RplyStream.fstep] has no such step: a run ends there.

    [wst]: a state of that run, or one in which HAProxy has refused.  There
    the parser stands still, and what is on the line to the client is what
    HAProxy had written, and behind it its own response [e].

    - [WS_ref]: the parser has refused the request that is next, or its header
      section does not fit into the buffer ([Refuses]); the responses to the
      requests before it are all written, and HAProxy has not closed;
    - [WS_under]: the connection to nginx goes on by itself, and the client
      may write more, which nobody reads;
    - [WS_sent], [WS_got]: octets are sent, and come to the client;
    - [WS_shut]: HAProxy closes.  It may do so before all is sent: then it
      gave up;
    - [WS_ceof]: the client sees the end.

    Of [e] nothing is asked but that it is not empty.  Which status HAProxy
    writes and when is not said here, so there are more runs than HAProxy has,
    and not fewer.  HAProxy also refuses some requests that its parser took
    (413, 422); no such request is in the model of forwarding, so that is
    left open.

    [tab_w]: the table of such a state.  The response is the last of HAProxy,
    in the exchange of the request that was refused, made of no response of
    nginx.  [sound_w], [on_w]: the tables are in order and only go on.  No
    axiom. *)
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
From IVDelta Require Import DeltaJoint DeltaFlowJoint DeltaFact DeltaTable DeltaAnyRead DeltaAnyText DeltaAnyLog DeltaAnySpans DeltaAnyState DeltaAnyTab DeltaAnyOn DeltaAnyHalf.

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

(** ** The states and the steps *)
Definition Refuses (s : HapFeed.sst K) : Prop :=
  p_got (p_of K s) = nreq K (s_f K s) /\ p_fcur (p_of K s) = None /\ p_fend (p_of K s) = false /\
  ((exists st n, HapDemux.d_stat K (HapFeed.cur K (s_f K s)) = HapDemux.DRefuse st n) \/ HapDemux.d_stat K (HapFeed.cur K (s_f K s)) = HapDemux.DLimit).
Inductive wst := W_run (s : str) | W_ref (p : plus K) (e : bytes) (out got : nat) (sh ce : bool).
Definition base (w : wst) : str := match w with W_run s => s | W_ref p _ _ _ _ _ => Whole p end.
Local Abbreviation own_len p e := (wr0 (pl_t K p) + length e).
Inductive wstep : wst -> wst -> Prop :=
| WS_run s s' : FStep s s' -> wstep (W_run s) (W_run s')
| WS_ref p e : Refuses (hs (pl_t K p)) -> 0 < length e -> pl_shut K p = false -> wstep (W_run (Whole p)) (W_ref p e (pl_out K p) (length (c_got (t_k K (pl_t K p)))) false false)
| WS_under p p' e out got sh ce : PStp p p' -> hs (pl_t K p') = hs (pl_t K p) -> hl (pl_t K p') = hl (pl_t K p) -> t_k K (pl_t K p') = t_k K (pl_t K p) -> wstep (W_ref p e out got sh ce) (W_ref p' e out got sh ce)
| WS_sent p e out got z : out < z <= own_len p e -> wstep (W_ref p e out got false false) (W_ref p e z got false false)
| WS_got p e out got z sh : got < z <= out -> wstep (W_ref p e out got sh false) (W_ref p e out z sh false)
| WS_shut p e out got : wstep (W_ref p e out got false false) (W_ref p e out got true false)
| WS_stay w : wstep w w      (* none of the three programs does anything: the client reads what it has *)
| WS_ceof p e out : wstep (W_ref p e out out true false) (W_ref p e out out true true).
Definition wst0 : wst := W_run (Whole (plus0 K Kq C B)).
Inductive wrun : wst -> Prop :=
| WR0 : wrun wst0
| WRS w w' : wrun w -> wstep w w' -> wrun w'.
Definition Ref_ok (w : wst) : Prop := match w with W_run _ => Logic.True | W_ref p e out got _ _ => 0 < length e /\ got <= out <= own_len p e /\ Refuses (hs (pl_t K p)) end.
Theorem wrun_ok w : wrun w -> FRun (base w) /\ Ref_ok w.
Proof.
   induction 1 as [|w w' _ (R & O) S]; [split; [apply SR0|exact Logic.I]|]. destruct S as [s s' S|p e Rf Le Sh|p p' e out got sh ce S E1 E2 E3|p e out got z L|p e out got z sh L|p e out got|w0|p e out]; cbn [base Ref_ok] in *.
  - split; [eapply SRS; eassumption|exact Logic.I].
  - split; [exact R|]. destruct (outs_s K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 [] rp _ R) as (_ & Lo & _). pose proof (outs_s K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 [] rp _ R) as (Lg & _). unfold RplyStream.text in Lo. cbn [RplyStream.Whole st_p st_c st_out st_got] in Lg, Lo. rewrite app_nil_r in Lo. split; [exact Le|]. split; [lia|exact Rf].
  - split; [eapply SRS; [exact R|apply SWhole; exact S]|]. rewrite E1. exact O.
  - split; [exact R|]. split; [tauto|]. split; [lia|tauto].
  - split; [exact R|]. split; [tauto|]. split; [lia|tauto].
  - auto.
  - auto.
  - auto.
Qed.

(** ** The table *)
Definition own_text (p : plus K) (e : bytes) : bytes := p_out (hp (pl_t K p)) ++ e.
Definition own_item (p : plus K) (e : bytes) : item := (nreq K (s_f K (hs (pl_t K p))), true, e).
Definition own_made (p : plus K) (out : nat) : nat := started (wrote (pl_t K p)) out + if wr0 (pl_t K p) <=? out then 1 else 0.
Definition tab_w (w : wst) : tab :=
  match w with W_run s => tab_of s
  | W_ref p e out got sh ce => let T := tab_of (Whole p) in
      Tab (a_us T) (a_z T) (a_c T) (a_n T)
        (fun c => match c with Front => firstn (own_made p out) (out_items (Whole p) ++ [own_item p e]) | Back => r_l T Back end)
        (fun c => match c with Front => firstn out (own_text p e) | Back => r_z T Back end)
        (fun c => match c with Front => firstn got (own_text p e) | Back => r_c T Back end)
        (r_n T) (fun c => match c with Front => sh | Back => r_shut T Back end) None None (t_fw T) (t_src T ++ [None])
  end.
Section REF.
Variables (p : plus K) (e : bytes) (out got : nat) (sh ce : bool).
Local Abbreviation t := (pl_t K p).
Local Abbreviation w := (W_ref p e out got sh ce).
Hypotheses (R : FRun (Whole p)) (He : Here t) (Le : 0 < length e) (Lo : got <= out <= own_len p e).
Lemma own_len_is : length (own_text p e) = own_len p e. Proof. apply length_app. Qed.
Lemma own_nth k x : nth_error (r_l (tab_w w) Front) k = Some x -> (exists y, nth_error (wrote t) k = Some y /\ x = DeltaFact.ev_tx (p_out (hp t)) y) \/ k = length (wrote t) /\ x = own_item p e.
Proof.
  cbn [tab_w r_l]. rewrite nth_error_firstn. destruct (_ <? _); [|discriminate]. intros Ex. destruct (Nat.lt_ge_cases k (length (wrote t))) as [L|L].
  - left. rewrite nth_error_app1 in Ex by (rewrite (out_len K (Whole p)); exact L). unfold DeltaFact.out_items in Ex. cbn [RplyStream.Whole st_p] in Ex. rewrite nth_error_map in Ex. destruct (nth_error (wrote t) k) as [y|]; [|discriminate Ex]. injection Ex as <-. eauto.
  - right. rewrite nth_error_app2 in Ex by (rewrite (out_len K (Whole p)); exact L). rewrite (out_len K (Whole p)) in Ex. cbn [RplyStream.Whole st_p] in Ex. destruct (k - length (wrote t)) as [|q] eqn:Eq; [|destruct q; discriminate Ex]. injection Ex as <-. split; [lia|reflexivity].
Qed.
Lemma own_all : at_us (txs (out_items (Whole p) ++ [own_item p e])) (length (wrote t)) = wr0 t.
Proof. pose proof (out_all K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R) as Q. unfold txs in *. rewrite map_app, at_us_old; [exact Q|]. rewrite length_map. rewrite (out_len K (Whole p)). apply le_n. Qed.
Theorem sound_ref : Sound_t (tab_w w).
Proof.
  pose proof (sound_tab K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp _ R He) as [S1 S2 S3 S4 S5 S6 S7 S8 S9 S10]. pose proof (f_trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R) as Rt. pose proof (places_of K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ Rt) as P. cbn [RplyStream.Whole st_p] in Rt, P.
  constructor.
  - exact S1.
  - exact S2.
  - exact S3.
  - intros [|] x I; [|exact (S4 Back x I)]. destruct (In_nth_error _ _ I) as (k & Ek). destruct (own_nth k x Ek) as [(y & Ey & ->)|(_ & ->)]; [|exact Le].
    destruct (forall2_fwd _ _ _ (txs_out K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R) k y Ey) as (u & Eu & Lu). unfold txs, DeltaFact.out_items in Eu. rewrite map_map in Eu. cbn [RplyStream.Whole st_p] in Eu. rewrite (map_nth_error _ _ _ Ey) in Eu. injection Eu as <-. cbn [DeltaFact.ev_tx snd] in Lu |- *. rewrite Lu.
    pose proof (run_from _ _ _ P y (nth_error_In _ _ Ey)). lia.
  - intros [|]; [cbn [tab_w r_z r_c]; rewrite !length_firstn; lia|exact (S5 Back)].
  - split; [exact (proj1 S6)|]. cbn [tab_w r_z r_l r_go]. rewrite length_firstn, own_len_is, Nat.min_l by lia. rewrite concat_front, Nat.add_0_r. unfold own_made. destruct (Nat.leb_spec (wr0 t) out) as [L|L].
    + assert (Em : started (wrote t) out = length (wrote t)).
      { pose proof (started_le (wrote t) out) as Q. destruct (Nat.eq_dec (started (wrote t) out) (length (wrote t))) as [|N]; [assumption|exfalso]. destruct (nth_some (wrote t) (started (wrote t) out) ltac:(lia)) as (x & Ex).
        pose proof (started_is _ out _ _ P _ x Ex) as X. pose proof (run_from _ _ _ P x (nth_error_In _ _ Ex)). pose proof (run_le _ _ _ P (ev_at x) (in_map ev_at _ _ (nth_error_In _ _ Ex))). lia. }
      rewrite Em, Nat.add_1_r, (at_us_S _ _ e), own_all; [lia|]. unfold txs. rewrite map_app. cbn [map]. pose proof (out_len K (Whole p)) as Lq. cbn [RplyStream.Whole st_p] in Lq. rewrite <- Lq, <- (length_map snd). apply nth_new.
    + rewrite Nat.add_0_r. pose proof (started_le (wrote t) out) as Q. apply Nat.le_trans with (at_us (txs (out_items (Whole p) ++ [own_item p e])) (started (wrote t) out)); [|lia].
      destruct (Nat.eq_dec (started (wrote t) out) (length (wrote t))) as [Eq|N]; [rewrite Eq, own_all; lia|]. destruct (nth_some (wrote t) (started (wrote t) out) ltac:(lia)) as (x & Ex).
      unfold txs. rewrite map_app, at_us_old by (rewrite length_map, (out_len K (Whole p)); exact Q). fold (txs (out_items (Whole p))). rewrite (out_at K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ _ x R Ex). pose proof (started_is _ out _ _ P _ x Ex) as X. lia.
  - discriminate.
  - exact S8.
  - discriminate.
  - intros k m i j b x Es Eu Hi. destruct Hi as [(b' & x' & Hi)|(g & G & _)]; [|cbn in G; discriminate G]. cbn [tab_w t_src] in Es. apply nth_snoc in Es as [Es|(_ & Es)]; [|discriminate Es].
    destruct (up_nth_inv K (Whole p) m _ Eu) as (te & Et & Q). injection Q as -> _ _. cbn [DeltaAnyTab.tab_of t_src] in Es. unfold DeltaFlowJoint.sources in Es. cbn [RplyStream.Whole st_p st_c] in Es, Et. rewrite app_nil_r, nth_error_map in Es.
    match type of Es with option_map _ ?q = _ => destruct q as [(x0, o)|] eqn:Ex end; [|discriminate Es]. cbn [option_map snd] in Es. injection Es as ->. destruct (whose_any K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp _ Rt He k x0 m Ex) as (_ & te' & Et' & _ & At). rewrite Et in Et'. injection Et' as <-. cbn [tab_w DeltaAnyTab.tab_of t_fw RplyStream.Whole st_p]. rewrite At. f_equal.
    destruct (own_nth k _ Hi) as [(y & Ey & Q)|(-> & _)].
    + unfold evs in Ey. rewrite (map_nth_error fst _ _ Ex) in Ey. injection Ey as <-. injection Q as -> _ _. reflexivity.
    + exfalso. pose proof (nth_lt _ _ _ Ex) as L. unfold evs in L. rewrite length_map in L. exact (Nat.lt_irrefl _ L).
Qed.
End REF.
Lemma src_lw p : t_src (tab_of (Whole p)) = map snd (lw (pl_t K p)). Proof. cbn. unfold DeltaFlowJoint.sources. cbn [RplyStream.Whole st_p st_c]. apply app_nil_r. Qed.
Lemma on_ref p p' e out out' got got' sh sh' ce ce' : On (tab_of (Whole p)) (tab_of (Whole p')) -> hs (pl_t K p') = hs (pl_t K p) -> hl (pl_t K p') = hl (pl_t K p) ->
  out <= out' <= own_len p e -> (sh = true -> out' = out /\ sh' = true) -> On (tab_w (W_ref p e out got sh ce)) (tab_w (W_ref p' e out' got' sh' ce')).
Proof.
  intros [O1 O2 O3 O4 O5 O6 O7 O8] E1 E2 Lo Sh. constructor.
  - exact O1.
  - exact O2.
  - exact O3.
  - intros [|]; [|exact (O4 Back)]. cbn [tab_w r_l].
    assert (Ei : out_items (Whole p') ++ [own_item p' e] = out_items (Whole p) ++ [own_item p e]) by (unfold DeltaFact.out_items, own_item; cbn [RplyStream.Whole st_p]; rewrite E1, E2; reflexivity). rewrite Ei.
    assert (Em : own_made p' out' = own_made p out') by (unfold own_made; rewrite E1, E2; reflexivity). rewrite Em.
    pose proof (front_le (out_items (Whole p) ++ [own_item p e]) [] (own_made p out) (own_made p out')) as Q0. rewrite app_nil_r in Q0. apply Q0; clear Q0.
    + unfold own_made. pose proof (started_more (wrote (pl_t K p)) [] out out' (proj1 Lo)) as Q. rewrite app_nil_r in Q. destruct (Nat.leb_spec (wr0 (pl_t K p)) out), (Nat.leb_spec (wr0 (pl_t K p)) out'); lia.
    + unfold own_made. rewrite length_app, (out_len K (Whole p)). cbn [length RplyStream.Whole st_p]. pose proof (started_le (wrote (pl_t K p)) out). destruct (_ <=? _); lia.
  - intros [|]; [|exact (O5 Back)]. cbn [tab_w r_z r_shut]. rewrite !length_firstn, !own_len_is. rewrite E1. split; [lia|]. intros Q. destruct (Sh Q) as (-> & ->). auto.
  - discriminate.
  - exact O7.
  - exists []. rewrite app_nil_r. cbn [tab_w t_src]. rewrite !src_lw, E2. reflexivity.
Qed.
Lemma on_first p e : FRun (Whole p) -> 0 < length e -> pl_shut K p = false -> On (tab_of (Whole p)) (tab_w (W_ref p e (pl_out K p) (length (c_got (t_k K (pl_t K p)))) false false)).
Proof.
  intros R Le Sh. destruct (outs_s K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 [] rp _ R) as (_ & Lo & _). unfold RplyStream.text in Lo. cbn [RplyStream.Whole st_p st_c st_out] in Lo. rewrite app_nil_r in Lo.
  destruct (on_refl (tab_of (Whole p))) as [O1 O2 O3 O4 O5 O6 O7 O8]. constructor.
  - exact O1.
  - exact O2.
  - exact O3.
  - intros [|]; [|exact (O4 Back)]. cbn [tab_w DeltaAnyTab.tab_of r_l]. rewrite (front_open K (Whole p) eq_refl). apply front_le; [unfold own_made, DeltaFlow.made; cbn [RplyStream.Whole st_p st_out]; lia|]. change (made (Whole p) <= length (out_items (Whole p))). rewrite (out_len K (Whole p)). apply made_le.
  - intros [|]; [|exact (O5 Back)]. cbn [tab_w DeltaAnyTab.tab_of r_z r_shut]. unfold RplyStream.text, own_text. cbn [RplyStream.Whole st_p st_c st_out st_shut]. rewrite app_nil_r, !length_firstn, length_app. split; [lia|]. rewrite Sh. discriminate.
  - discriminate.
  - exact O7.
  - eexists. reflexivity.
Qed.

Definition Here_w (w : wst) : Prop := Here (at_t (base w)).
Theorem sound_w w : wrun w -> Here_w w -> Sound_t (tab_w w).
Proof.
  intros R H. destruct (wrun_ok w R) as (Rb & O). destruct w as [s|p e out got sh ce]; [exact (sound_tab K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp s Rb H)|]. destruct O as (Le & Lo & _). exact (sound_ref p e out got sh ce Rb H Le Lo).
Qed.
Theorem on_w w w' : wrun w -> wstep w w' -> Here_w w -> Here_w w' -> On (tab_w w) (tab_w w').
Proof.
  intros R S H H'. destruct (wrun_ok w R) as (Rb & O). destruct S as [s s' S|p e Rf Le Sh|p p' e out got sh ce S E1 E2 E3|p e out got z L|p e out got z sh L|p e out got|w0|p e out]; cbn [base Ref_ok] in *.
  - exact (on_step K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp s s' Rb S H H').
  - exact (on_first p e Rb Le Sh).
  - apply on_ref; auto; [|lia]. apply (on_step K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp); [exact Rb|apply SWhole; exact S|exact H|exact H'].
  - apply on_ref; auto; [apply on_refl|lia|discriminate].
  - apply on_ref; auto; [apply on_refl|lia].
  - apply on_ref; auto; [apply on_refl|lia].
  - apply on_refl.
  - apply on_ref; auto; [apply on_refl|lia].
Qed.
End GEN.
