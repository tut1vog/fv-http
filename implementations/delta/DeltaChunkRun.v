(** * IV1058 to IV1060 (file DeltaChunkRun): HAProxy passes on a chunked
      request while it comes, and nginx reads it

    [chst]: a state of the run of IV-XIV-B ([DeltaAnyRefuse.wst], which does
    not change), or [C_ch p x], in which HAProxy is at a chunked request.
    There [p] is the run below: HAProxy's reader of the client goes on in it
    and takes the chunks apart as before.  [x] is what is new:

    - what HAProxy has made for nginx so far ([ch_text]: the head, then
      [ch_o]), of which content ([ch_d]) and trailers ([ch_t]), and where its
      writer stands ([ch_s], [DeltaChunkOut.xst]);
    - how much of it was sent, has come, was taken up by nginx;
    - [ch_rd]: nginx has read the request whole.  The step asks for a run of
      nginx's caller model on what nginx has taken up ([NgxHF.Accepts]);
      nothing is said there of what HAProxy meant;
    - [ch_up]: HAProxy makes no more of it.  [ch_cl]: it sends no more.  The
      two are not the same: what was made may still be sent after [ch_up].

    The steps of HAProxy: it takes an octet to pass on only when its reader
    has it ([CS_make]: [ch_d] is a front part of [d_data]), and it writes the
    last chunk only when the reader is at the end of the message.  It may give
    up at any time, which is more than the code does.  Not here: what comes
    behind the request on either connection, and the response to it.  These
    are open obligations (docs/iv-xiv-d2.md), not results.

    [Ch_ok]: what holds along a run, by itself.  [Here_c]: what is asked of a
    state, no part of it about safety.  [tab_c], [way_c]: the table of a state
    and the request under way.

    - [text_grows], [up_stops], [close_stops] (IV1058): what is made is only
      added to; after [ch_up] nothing is made; after [ch_cl] nothing is sent;
    - [read_whole] (the content of [lg_took]): where nginx has read the
      request whole, HAProxy has decided its end, all of it has come, and it
      was read to that end;
    - [sound_c], [on_c] (IV1060): the conditions of [DeltaPendTab].  No axiom. *)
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
From IVDelta Require Import DeltaJoint DeltaFlowJoint DeltaFact DeltaTable DeltaAnyRead DeltaAnyText DeltaAnyLog DeltaAnySpans DeltaAnyState DeltaAnyTab DeltaAnyOn DeltaAnyHalf DeltaAnyRefuse.
From IVDelta Require Import DeltaLaid DeltaFactTR DeltaCore DeltaHalf DeltaReuse.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.
From FvHttp Require Import H1Ser HSSend HapReqLine HapHeaders HapReq HapFwd.
From HapFV Require Import HapOct HapState HapDemux.
From FvHapBridge Require Import HapHtx HapEmit.
From IVLife Require Import HapOutput.
From IVDelta Require Import DeltaGiveUp DeltaPend DeltaPendTab DeltaAnyRead DeltaAnyRefuse DeltaAnySafe DeltaChunkOut DeltaChunkMsg DeltaChunkHead DeltaChunkRead.
From IVDelta Require DeltaChunkNgx.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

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

Local Abbreviation TabFact_g := DeltaPendTab.TabFact_g.
Local Abbreviation now p := (HapFeed.cur K (s_f K (hs (pl_t K p)))).
Local Abbreviation lives t := (j_lives (x_j (nx t))).
Local Abbreviation sent t := (sent_of K (hs t)).

(** ** A chunked request at HAProxy *)
Record ch := Ch { ch_p : phi; ch_r : hrec; ch_o : bytes; ch_d : bytes; ch_t : list field; ch_s : xst; ch_out : nat; ch_come : nat; ch_see : nat; ch_rd : bool; ch_up : bool; ch_cl : bool }.
Definition ch_text (x : ch) : bytes := chunk_head (ch_p x) (ch_r x) ++ ch_o x.
Definition Takes (z : bytes) : Prop := exists a body rest, NgxHF.Accepts Q.any_srv V Call Disp PCall ST.TargetP KR z a body rest.
Inductive chst := C_run (w : wst) | C_ch (p : plus K) (x : ch).
Definition cbase (c : chst) : str := match c with C_run w => base w | C_ch p _ => Whole p end.
(** The connection to nginx is between two requests, and all is read. *)
Definition Rests (t : two_st K) : Prop :=
  length (lives t) = length (asks_t t) /\ length (sent t) = length (concat (asks_t t)) /\ length (h_r K (t_e K t)) = length (concat (asks_t t)).
Definition Begins (p : plus K) (r : hrec) : Prop := let t := pl_t K p in
  p_got (hp t) = nreq K (s_f K (hs t)) /\ p_wait (hp t) = None /\ p_bcur (hp t) = None /\ p_fcur (hp t) = None /\ p_fend (hp t) = false /\ pl_shut K p = false /\ closed_n (nx t) = false /\ Rests t /\
  Past (now p) /\ exists l, HapDemux.d_line K (now p) = Some l /\ r = rec_now K (now p) l /\ chunk_dom r = true /\ refused r = false.
(** The base goes on by the reader of the client alone. *)
Definition Reader_only (p p' : plus K) : Prop := let t := pl_t K p in let t' := pl_t K p' in
  s_q K (hs t') = s_q K (hs t) /\ hl t' = hl t /\ h_r K (t_e K t') = h_r K (t_e K t) /\ nx t' = nx t /\ att t' = att t /\ nreq K (s_f K (hs t')) = nreq K (s_f K (hs t)).
(** What the reader has, for the writer. *)
Definition Front_of {A : Type} (a b : list A) : Prop := exists z, b = a ++ z.
Definition Given (w : HapDemux.dst K) (d : bytes) (t : list field) (s : xst) : Prop :=
  Front_of d (HapDemux.d_data K w) /\ Front_of t (HapDemux.d_tlrs K w) /\ (s = XTlr \/ s = XDone -> HapDemux.d_st K w = HapState.MDone /\ d = HapDemux.d_data K w) /\ (s = XDone -> t = HapDemux.d_tlrs K w).
Definition made_of (x : ch) (o d : bytes) (t : list field) (s : xst) : ch := Ch (ch_p x) (ch_r x) (ch_o x ++ o) (ch_d x ++ d) (ch_t x ++ t) s (ch_out x) (ch_come x) (ch_see x) (ch_rd x) (ch_up x) (ch_cl x).
Definition counts_of (x : ch) (out come see : nat) (rd up cl : bool) : ch := Ch (ch_p x) (ch_r x) (ch_o x) (ch_d x) (ch_t x) (ch_s x) out come see rd up cl.
Definition ch0 (p : phi) (r : hrec) : ch := Ch p r [] [] [] XSize 0 0 0 false false false.
Inductive cstp : chst -> chst -> Prop :=
| CS_run w w' : wstep w w' -> cstp (C_run w) (C_run w')
| CS_start p ph r : Begins p r -> cstp (C_run (W_run K (Whole p))) (C_ch p (ch0 ph r))
| CS_under p p' x : PStp p p' -> Reader_only p p' -> cstp (C_ch p x) (C_ch p' x)
| CS_make p x o d t s : cstep (ch_s x) o d t s -> Given (now p) (ch_d x ++ d) (ch_t x ++ t) s -> ch_up x = false -> ch_cl x = false -> cstp (C_ch p x) (C_ch p (made_of x o d t s))
| CS_sent p x z : ch_out x < z <= length (ch_text x) -> ch_cl x = false -> cstp (C_ch p x) (C_ch p (counts_of x z (ch_come x) (ch_see x) (ch_rd x) (ch_up x) false))
| CS_come p x z : ch_come x < z <= ch_out x -> cstp (C_ch p x) (C_ch p (counts_of x (ch_out x) z (ch_see x) (ch_rd x) (ch_up x) (ch_cl x)))
| CS_see p x z : ch_see x < z <= ch_come x -> ch_rd x = false -> cstp (C_ch p x) (C_ch p (counts_of x (ch_out x) (ch_come x) z false (ch_up x) (ch_cl x)))
| CS_took p x : ch_rd x = false -> Takes (firstn (ch_see x) (ch_text x)) -> cstp (C_ch p x) (C_ch p (counts_of x (ch_out x) (ch_come x) (ch_see x) true (ch_up x) (ch_cl x)))
| CS_up p x : cstp (C_ch p x) (C_ch p (counts_of x (ch_out x) (ch_come x) (ch_see x) (ch_rd x) true (ch_cl x)))
| CS_shut p x : cstp (C_ch p x) (C_ch p (counts_of x (ch_out x) (ch_come x) (ch_see x) (ch_rd x) true true))
| CS_stay c : cstp c c.
Inductive crun_ : chst -> Prop :=
| CR_0 : crun_ (C_run (wst0 K Kq C B))
| CR_S c c' : crun_ c -> cstp c c' -> crun_ c'.

(** ** Along a run *)
Definition Read_good (r : hrec) : Prop := forallb xfield_ok (hr_hdrs r) = true /\ matchb method_r (hl_m (hr_line r)) = true /\ hl_m (hr_line r) <> s_CONNECT.
Record Ch_ok (p : plus K) (x : ch) : Prop := mkChOk {
  co_run : crun XSize (ch_o x) (ch_d x) (ch_t x) (ch_s x);
  co_len : ch_see x <= ch_come x <= ch_out x /\ ch_out x <= length (ch_text x);
  co_good : length B <= cap -> Read_good (ch_r x);
  co_rests : Rests (pl_t K p) /\ p_got (hp (pl_t K p)) = nreq K (s_f K (hs (pl_t K p)));
  co_open : closed_n (nx (pl_t K p)) = false;
  co_read : ch_rd x = true -> Takes (firstn (ch_see x) (ch_text x)) }.
Definition Cok (c : chst) : Prop := match c with C_run w => wrun w | C_ch p x => FRun (Whole p) /\ Ch_ok p x end.

(** The requests before it are whole, so their texts stay as they are. *)
Lemma log_whole s l : slog K Qs kf cap (HapMany.begin K Qs false B) s l -> p_got (p_of K s) = nreq K (s_f K s) -> Forall (fun g => hx_eom (snd g) = true) (HapBack.b_log (p_back (p_of K s))).
Proof.
  intros R G. destruct (projection K Qs kf cap _ s l R (or_introl G)) as (q & ls & Q1 & [_ _ (_ & _ & _ & _ & _ & _ & B7) _] & _). rewrite <- B7.
  destruct (HapInterim.owner _ _ _ _ Q1) as (ns & N1 & _). clear -N1. induction N1 as [|n [p h] ns lg (w0 & c & _ & _ & Dc) _ IH]; constructor; [|exact IH]. destruct (d_message _ _ Dc) as (_ & _ & E & _). exact E.
Qed.
Lemma asks_stay p p' : FRun (Whole p) -> p_got (hp (pl_t K p)) = nreq K (s_f K (hs (pl_t K p))) -> Reader_only p p' -> asks_t (pl_t K p') = asks_t (pl_t K p).
Proof.
  intros R G (E & _). pose proof (any_slog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ (f_trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R)) as Sl. cbn [RplyStream.Whole st_p] in Sl. pose proof (log_whole _ _ Sl G) as F.
  unfold DeltaAnyState.asks_t. unfold p_of in *. rewrite E. apply map_ext_in. intros g I. rewrite Forall_forall in F. unfold whole_text. rewrite (F g I). reflexivity.
Qed.
Definition Fit_r (r : hrec) : Prop := matchb request_target (hl_u (hr_line r)) = true /\ target_ok strict (hl_m (hr_line r)) (hl_u (hr_line r)) = true /\ host_ok 1 (map trimf (hr_hdrs r)) = true.
Lemma firstn_old {A : Type} (l y : list A) n : n <= length l -> firstn n (l ++ y) = firstn n l.
Proof. intros L. rewrite firstn_app, (proj2 (Nat.sub_0_le _ _) L). apply app_nil_r. Qed.
Lemma cok_step c c' : Cok c -> cstp c c' -> Cok c'.
Proof.
  intros H S. destruct S as [w w' S|p ph r Bg|p p' x S Ro|p x o d t s S Gv U Cl0|p x z L Cl0|p x z L|p x z L Rd|p x Rd Tk|p x|p x|c]; cbn [Cok] in *; try exact H.
  1: exact (WRS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H S).
  all: try (destruct H as (R & [C1 C2 C3 C4 C5 C6])).
  - destruct (wrun_ok K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ H) as (R & _). cbn [DeltaAnyRefuse.base] in R. split; [exact R|]. destruct Bg as (G & _ & _ & _ & _ & _ & Co & Rs & N & l & El & -> & Dm & _).
    constructor; cbn [ch0 ch_o ch_d ch_t ch_s ch_out ch_come ch_see ch_rd ch_r]; [constructor|lia| |split; assumption|exact Co|discriminate].
    intros LB. pose proof (any_slog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ (f_trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R)) as Sl. cbn [RplyStream.Whole st_p] in Sl.
    assert (Bw : Behind K C cap (now p)) by (apply (DeltaAnyRead.seen_any K Kok Kq C kf OK QOK IO cap B _ _ LB Sl); apply in_or_app; right; left; reflexivity).
    exact (chunk_good K C HR cap Hcap (now p) l Bw N El Dm).
  - destruct C4 as (Rs & G). pose proof (asks_stay p p' R G Ro) as Ea. destruct Ro as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6). split; [eapply SRS; [exact R|apply SWhole; exact S]|]. constructor; try assumption.
    + unfold Rests in *. rewrite Ea, Q3, Q4. unfold sent_of, p_of in *. rewrite Q1, Q6. split; assumption.
    + rewrite Q4. exact C5.
  - split; [exact R|]. assert (Tx : ch_text (made_of x o d t s) = ch_text x ++ o) by (unfold ch_text, made_of; cbn; apply app_assoc). constructor; try assumption; cbn [made_of ch_o ch_d ch_t ch_s ch_out ch_come ch_see ch_rd].
    + pose proof (crun_app _ _ _ _ _ C1 _ _ _ _ (CRS _ _ _ _ _ _ _ _ _ S (CR0 _))) as Q. rewrite !app_nil_r in Q. exact Q.
    + rewrite Tx, length_app. lia.
    + rewrite Tx, firstn_old by lia. exact C6.
  - split; [exact R|]. constructor; try assumption. change (ch_see x <= ch_come x <= z /\ z <= length (ch_text x)). lia.
  - split; [exact R|]. constructor; try assumption. change (ch_see x <= z <= ch_out x /\ ch_out x <= length (ch_text x)). lia.
  - split; [exact R|]. constructor; try assumption; [change (z <= ch_come x <= ch_out x /\ ch_out x <= length (ch_text x)); lia|discriminate].
  - split; [exact R|]. constructor; try assumption. intros _. exact Tk.
  - split; [exact R|]. constructor; assumption.
  - split; [exact R|]. constructor; assumption.
Qed.
Theorem cok c : crun_ c -> Cok c.
Proof. induction 1 as [|c c' _ IH S]; [exact (WR0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)|exact (cok_step _ _ IH S)]. Qed.

(** ** What a step can do to the request under way (IV1058) *)
Record Goes (x x' : ch) : Prop := mkGoes {
  gs_same : ch_p x' = ch_p x /\ ch_r x' = ch_r x;
  gs_text : exists o, ch_o x' = ch_o x ++ o /\ (ch_up x = true \/ ch_s x = XDone -> o = []);
  gs_end : ch_s x = XDone -> ch_s x' = XDone;
  gs_up : ch_up x = true -> ch_up x' = true /\ ch_s x' = ch_s x;
  gs_shut : ch_cl x = true -> ch_cl x' = true /\ ch_out x' = ch_out x;
  gs_places : ch_out x <= ch_out x' /\ ch_come x <= ch_come x' /\ ch_see x <= ch_see x' /\ (ch_rd x = true -> ch_rd x' = true) }.
Theorem step_goes p x p' x' : cstp (C_ch p x) (C_ch p' x') -> Goes x x'.
Proof.
  intros S. inversion S; subst; try (constructor; cbn; solve [auto|exists []; rewrite app_nil_r; auto|repeat split; auto; first [lia|congruence]|intros E; congruence]).
  constructor; cbn [made_of ch_p ch_r ch_o ch_s ch_up ch_cl ch_out ch_come ch_see ch_rd]; try solve [auto|intros E; congruence|repeat split; auto].
  - exists o. split; [reflexivity|]. intros [E|E]; [congruence|]. match goal with X : cstep _ _ _ _ _ |- _ => rewrite E in X; inversion X end.
  - intros E. match goal with X : cstep _ _ _ _ _ |- _ => rewrite E in X; inversion X end.
Qed.
Lemma goes_text x x' : Goes x x' -> exists o, ch_text x' = ch_text x ++ o /\ (ch_up x = true \/ ch_s x = XDone -> o = []).
Proof. intros [(E1 & E2) (o & Eo & Q) _ _ _ _]. exists o. unfold ch_text. rewrite E1, E2, Eo, app_assoc. auto. Qed.

Lemma us_all_n us n : n = length us -> at_us us n = length (concat us).
Proof. intros ->. symmetry. apply us_all. Qed.
(** ** Read whole: its end was decided, and came *)
Definition Here_c (c : chst) : Prop := match c with C_run w => Here_w w | C_ch p x => Here (pl_t K p) /\ Fit_r (ch_r x) /\ NgxHF.Short (ch_text x) end.
Lemma ch_sound p x : Ch_ok p x -> Here (pl_t K p) -> Fit_r (ch_r x) -> forallb xfield_ok (hr_hdrs (ch_r x)) = true /\ Sound (ch_r x) /\ hl_m (hr_line (ch_r x)) <> s_CONNECT.
Proof. intros O H (F1 & F2 & F3). destruct (co_good _ _ O (he_cap _ _ _ _ H)) as (G1 & G2 & G3). split; [exact G1|]. split; [split; assumption|exact G3]. Qed.
Theorem read_whole p x : Ch_ok p x -> Here_c (C_ch p x) -> ch_rd x = true -> ch_s x = XDone /\ ch_see x = length (ch_text x) /\ ch_come x = length (ch_text x) /\ ch_out x = length (ch_text x) /\
  exists a body rest, NgxHF.Accepts Q.any_srv V Call Disp PCall ST.TargetP KR (ch_text x) a body rest /\ rest = [] /\ NgxHF.Corresponds (DeltaChunkNgx.passed_on (ch_p x) (ch_r x) (ch_d x) (ch_t x)) (NgxHF.ngx_reads a body).
Proof.
  intros O (H & F & Sh) Rd. destruct (ch_sound p x O H F) as (G1 & G2 & G3). destruct O as [C1 C2 _ _ _ C6]. destruct (C6 Rd) as (a & body & rest & A).
  assert (Sf : NgxHF.Short (firstn (ch_see x) (ch_text x))) by (unfold NgxHF.Short in *; rewrite length_firstn; lia). pose proof (firstn_skipn (ch_see x) (ch_text x)) as E. symmetry in E.
  destruct (DeltaChunkNgx.ngx_done on Q.any_srv V Call Disp PCall ST.TargetP KR CS (ch_p x) (ch_r x) G1 G2 G3 _ _ _ _ C1 _ _ _ _ _ E Sf A) as (X1 & X2 & X3 & X4).
  rewrite X2, app_nil_r in E. assert (L : length (ch_text x) <= ch_see x) by (pose proof (f_equal (@length _) X2) as Q; rewrite length_skipn in Q; cbn in Q; lia).
  split; [exact X1|]. do 3 (split; [lia|]). exists a, body, rest. rewrite E at 1. auto.
Qed.

(** ** The table, and the request under way *)
Definition ended (x : ch) : bool := match ch_s x with XDone => true | _ => false end.
Definition of_text (x : ch) : list bytes := if ended x then [ch_text x] else [].
Definition tab_c (c : chst) : tab := match c with C_run w => tab_w w
  | C_ch p x => let t := pl_t K p in let T := tab_of (Whole p) in
      Tab (fun k => match k with Front => a_us T Front | Back => asks_t t ++ of_text x end) (fun k => match k with Front => a_z T Front | Back => sent t ++ firstn (ch_out x) (ch_text x) end)
        (fun k => match k with Front => a_c T Front | Back => h_r K (t_e K t) ++ firstn (ch_come x) (ch_text x) end) (fun k => match k with Front => a_n T Front | Back => length (lives t) + if ch_rd x then 1 else 0 end)
        (r_l T) (r_z T) (r_c T) (r_n T) (r_shut T) (r_go T) (r_fr T) (att t ++ [nreq K (s_f K (hs t))]) (t_src T) end.
Definition way_c (c : chst) : way := fun k => match c, k with C_ch p x, Back => if ended x || (ch_out x =? 0) then None else Some (length (ch_text x), ch_up x) | _, _ => None end.

(** A table with no request under way. *)
Lemma sound_none t : Sound_t t -> Sound_w t (fun _ => None).
Proof.
  intros [S1 S2 S3 S4 S5 S6 S7 S8 S9 S10]. constructor; [|intros c; exact (proj1 (S2 c))|intros c; exact (proj2 (S2 c))].
  constructor; try assumption; cbn [trim a_us a_z a_c a_n]; intros c; unfold DeltaPendTab.base; rewrite !length_firstn; [destruct (S2 c); lia|]. destruct (S2 c), (S3 c). split; [assumption|]. apply Nat.min_glb; lia.
Qed.
Lemma on_none t t' w : Sound_t t -> On t t' -> On_w t (fun _ => None) t' w.
Proof.
  intros [_ S2 _ _ _ _ _ _ _ _] [O1 O2 O3 O4 O5 O6 O7 O8]. constructor; [|exact O2|discriminate].
  constructor; try assumption. intros c. cbn [trim a_z]. unfold DeltaPendTab.base. rewrite !length_firstn. specialize (O2 c). destruct (S2 c) as (_ & Lc).
  assert (Lb : length (concat (a_us t c)) <= length (concat (a_us t' c))) by (rewrite (us_all (a_us t c)), (us_all (a_us t' c)); eapply Nat.le_trans; [apply Nat.eq_le_incl; symmetry; exact (front_at _ _ _ (O1 c) (le_n _))|apply us_upto; exact (front_len _ _ (O1 c))]). lia.
Qed.
Lemma text_some x : 0 < length (ch_text x).
Proof. unfold ch_text, chunk_head. rewrite !length_app. cbn [length]. lia. Qed.
Lemma concat_text t x : length (concat (asks_t t ++ of_text x)) = length (concat (asks_t t)) + if ended x then length (ch_text x) else 0.
Proof. rewrite concat_app, length_app. unfold of_text. destruct (ended x); cbn [concat]; rewrite ?app_nil_r; reflexivity. Qed.
Theorem sound_c c : Cok c -> Here_c c -> Sound_w (tab_c c) (way_c c).
Proof.
  intros O H. destruct c as [w|p x]; cbn [Cok Here_c] in *.
  - apply sound_none. exact (sound_w K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp w O H).
  - destruct O as (R & O). pose proof (read_whole p x O H) as Rw. destruct H as (H & F & Sh). pose proof (sound_tab K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp _ R H) as St.
    destruct O as [C1 (C2 & C2') C3 ((L1 & L2 & L3) & _) C5 C6]. pose proof (sound_none _ St) as [[S1 S2 S3 S4 S5 S6 S7 S8 S9 S10] _ _]. destruct St as [T1 T2 T3 _ _ _ _ _ _ _]. cbn [RplyStream.Whole st_p] in *.
    assert (En : ch_rd x = true -> ended x = true) by (intros Q; unfold ended; rewrite (proj1 (Rw Q)); reflexivity).
    pose proof (concat_text (pl_t K p) x) as Lc. set (t := pl_t K p) in *. constructor.
    + constructor; cbn [tab_c trim a_us a_z a_c a_n r_l r_z r_c r_n r_shut r_go r_fr t_fw t_src]; try assumption.
      * intros [|] u I; [exact (T1 Front u I)|]. apply in_app_or in I as [I|I]; [exact (T1 Back u I)|]. unfold of_text in I. destruct (ended x); [destruct I as [<-|[]]; apply text_some|destruct I].
      * intros [|]; [exact (S2 Front)|]. unfold DeltaPendTab.base. cbn [a_us]. rewrite !length_firstn, !length_app, !length_firstn. unfold bytes in *. fold t. lia.
      * intros [|]; [exact (S3 Front)|]. unfold DeltaPendTab.base. cbn [a_us]. fold t. rewrite length_firstn, !length_app, length_firstn, L1. unfold bytes in *. rewrite Lc. destruct (ch_rd x) eqn:Rd.
        -- destruct (Rw eq_refl) as (_ & _ & E1 & _). unfold of_text in *. rewrite (En eq_refl) in *. cbn [length]. split; [lia|]. assert (Eq : at_us (asks_t t ++ [ch_text x]) (length (lives t) + 1) = length (concat (asks_t t ++ [ch_text x]))) by (apply us_all_n; rewrite length_app, L1; reflexivity). unfold bytes in *. rewrite L1 in Eq. rewrite Eq, Lc. lia.
        -- rewrite Nat.add_0_r. split; [lia|]. rewrite at_us_old by (apply le_n). rewrite <- us_all. lia.
      * intros q m i j b y E1 E2 E3. apply nth_old. exact (S10 q m i j b y E1 E2 E3).
    + intros [|]; [exact (proj1 (T2 Front))|]. cbn [tab_c a_c a_z]. rewrite !length_app, !length_firstn. fold t. lia.
    + intros [|]; [exact (proj2 (T2 Front))|]. cbn [tab_c way_c a_z]. unfold DeltaPendTab.base. cbn [a_us]. fold t. unfold bytes in *. rewrite Lc, length_app, length_firstn. pose proof (text_some x) as Tp. destruct (ended x); cbn [orb]; [lia|]. destruct (Nat.eqb_spec (ch_out x) 0); [lia|]. split; lia.
Qed.

(** ** A later one goes on (IV1060) *)
Definition Same_below (t t' : two_st K) : Prop := asks_t t' = asks_t t /\ sent t' = sent t /\ h_r K (t_e K t') = h_r K (t_e K t) /\ length (lives t') = length (lives t) /\ att t' = att t /\ nreq K (s_f K (hs t')) = nreq K (s_f K (hs t)).
Lemma front_old us y y' : Same_front y y' -> Same_front (us ++ y) (us ++ y').
Proof. unfold Same_front, bytes in *. intros (z & E). exists z. rewrite !map_app, E, app_assoc. reflexivity. Qed.
Lemma of_text_on x x' : Goes x x' -> Same_front (of_text x) (of_text x') /\ (ended x = true -> ended x' = true /\ ch_text x' = ch_text x).
Proof.
  intros G. destruct (goes_text _ _ G) as (o & Eo & Q). assert (E : ended x = true -> ended x' = true /\ ch_text x' = ch_text x).
  { unfold ended. intros E. destruct (ch_s x) eqn:Es; try discriminate E. rewrite (gs_end _ _ G Es). split; [reflexivity|]. rewrite Eo, (Q (or_intror eq_refl)). apply app_nil_r. }
  split; [|exact E]. unfold of_text. destruct (ended x) eqn:Ex; [|eexists; reflexivity]. destruct (E eq_refl) as (-> & ->). apply front_refl.
Qed.
Lemma on_ch p x p' x' : On (tab_of (Whole p)) (tab_of (Whole p')) -> Same_below (pl_t K p) (pl_t K p') -> Goes x x' -> Ch_ok p x -> Ch_ok p' x' -> On_w (tab_c (C_ch p x)) (way_c (C_ch p x)) (tab_c (C_ch p' x')) (way_c (C_ch p' x')).
Proof.
  intros [O1 O2 O3 O4 O5 O6 O7 O8] (E1 & E2 & E3 & E4 & E5 & E6) G Ok Ok'. destruct (of_text_on _ _ G) as (Tf & Te). destruct (goes_text _ _ G) as (o & Eo & Qo). pose proof (co_len _ _ Ok) as (_ & Lo). pose proof (co_len _ _ Ok') as (_ & Lo').
  destruct (gs_places _ _ G) as (P1 & P2 & _ & P4). assert (Lt : length (ch_text x) <= length (ch_text x')) by (rewrite Eo, length_app; lia).
  assert (Lz : length (sent (pl_t K p) ++ firstn (ch_out x) (ch_text x)) <= length (sent (pl_t K p') ++ firstn (ch_out x') (ch_text x'))) by (rewrite E2, !length_app, !length_firstn; lia).
  constructor.
  - constructor; cbn [tab_c trim a_us a_z a_c a_n r_l r_z r_c r_n r_shut r_go r_fr t_fw t_src]; try assumption.
    + intros [|]; [exact (O1 Front)|]. rewrite E1. exact (front_old _ _ _ Tf).
    + intros [|]; unfold DeltaPendTab.base; cbn [a_us]; rewrite !length_firstn.
      * pose proof (O2 Front) as Q. pose proof (O1 Front) as Q1. cbn [DeltaAnyTab.tab_of a_us a_z] in *. unfold bytes in *. lia.
      * rewrite E1. unfold bytes in *. rewrite !concat_text. destruct (ended x) eqn:Ex; [destruct (Te eq_refl) as (Te1 & Te2); rewrite Te1, Te2 in *; lia|]. destruct (ended x'); lia.
    + intros [|]; [exact (O3 Front)|]. rewrite E4. destruct (ch_rd x); [rewrite (P4 eq_refl); apply le_n|destruct (ch_rd x'); lia].
    + rewrite E5, E6. exists []. symmetry. apply app_nil_r.
  - intros [|]; [exact (O2 Front)|exact Lz].
  - intros [|] m u E; [discriminate E|]. cbn [way_c] in E. destruct (ended x) eqn:Ex; [discriminate E|]. cbn [orb] in E. destruct (Nat.eqb_spec (ch_out x) 0) as [|Nz]; [discriminate E|]. injection E as <- <-. cbn [tab_c a_us way_c]. rewrite E1.
    destruct (ended x') eqn:Ex'.
    + right. split.
      * destruct (ch_up x) eqn:U; [|reflexivity]. destruct (gs_up _ _ G U) as (_ & Es). unfold ended in *. rewrite Es, Ex in Ex'. discriminate Ex'.
      * exists (ch_text x'). split; [|exact Lt]. unfold of_text. rewrite Ex, Ex', app_nil_r. apply nth_new.
    + left. split; [unfold of_text; rewrite Ex, Ex'; reflexivity|]. cbn [orb]. destruct (Nat.eqb_spec (ch_out x') 0); [lia|]. exists (length (ch_text x')), (ch_up x'). split; [reflexivity|]. split; [exact Lt|]. intros U. split; [exact (proj1 (gs_up _ _ G U))|]. rewrite Eo, (Qo (or_introl U)), app_nil_r. reflexivity.
Qed.
Lemma same_below_refl t : Same_below t t. Proof. repeat split. Qed.
Theorem on_c c c' : Cok c -> cstp c c' -> Here_c c -> Here_c c' -> On_w (tab_c c) (way_c c) (tab_c c') (way_c c').
Proof.
  intros O S H H'. pose proof (cok_step _ _ O S) as O'.
  assert (Same : forall p x x', c = C_ch p x -> c' = C_ch p x' -> On_w (tab_c c) (way_c c) (tab_c c') (way_c c')).
  { intros p x x' -> ->. exact (on_ch p x p x' (on_refl _) (same_below_refl _) (step_goes _ _ _ _ S) (proj2 O) (proj2 O')). }
  destruct S as [w w' S|p ph r Bg|p p' x S Ro|p x o d t s S Gv U Cl0|p x z L Cl0|p x z L|p x z L Rd|p x Rd Tk|p x|p x|c]; try (eapply Same; reflexivity).
  - cbn [Cok Here_c tab_c] in *. apply on_none; [exact (sound_w K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp w O H)|].
    exact (on_w K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp w w' O S H H').
  - cbn [Cok Here_c] in *. change (tab_c (C_run (W_run K (Whole p)))) with (tab_of (Whole p)). pose proof (sound_w K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp _ O H) as St. cbn [DeltaAnyRefuse.tab_w] in St.
    apply on_none; [exact St|]. destruct (on_refl (tab_of (Whole p))) as [Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8]. constructor; try assumption; cbn [tab_c a_us a_z a_n t_fw ch0 ch_out ch_rd of_text ended ch_s firstn].
    + intros [|]; [exact (Q1 Front)|]. unfold of_text, ended. cbn [ch0 ch_s]. rewrite app_nil_r. apply front_refl.
    + intros [|]; [exact (Q2 Front)|]. rewrite app_nil_r. apply le_n.
    + intros [|]; [exact (Q3 Front)|]. rewrite Nat.add_0_r. apply le_n.
    + eexists. reflexivity.
  - refine (on_ch p x p' x _ _ (step_goes _ _ _ _ (CS_under _ _ _ S Ro)) (proj2 O) (proj2 O')).
    + apply (on_step K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp); [exact (proj1 O)|apply SWhole; exact S|exact (proj1 H)|exact (proj1 H')].
    + destruct (co_rests _ _ (proj2 O)) as (_ & Gt). pose proof (asks_stay p p' (proj1 O) Gt Ro) as Ea. destruct Ro as (R1 & R2 & R3 & R4 & R5 & R6). split; [exact Ea|]. unfold sent_of, p_of. rewrite R1, R4. auto.
  - constructor; [apply on_refl|intros k; apply le_n|]. intros k m u E. left. split; [reflexivity|]. exists m, u. auto.
Qed.
End GEN.
