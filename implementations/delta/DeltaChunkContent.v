(** * IV1055, IV1057 (file DeltaChunkContent): the octets that came, the
      content, and the octets that went out

    Three texts are kept apart for a chunked request:
    - what the client wrote, with the client's chunks: HAProxy's reader has
      it in its buffer and takes the chunks apart ([HapDemux.BodyCall]);
    - the content ([d_data]) and the trailers ([d_tlrs]) that are left;
    - what HAProxy writes, in chunks of its own ([ch_text]).
    Only the content and the trailers go from the first to the last; the
    lengths and the bounds of the chunks do not.

    [Follows]: what the writer has passed on, against what the reader has.
    - [reader_keeps]: a step of the reader behind the header section keeps the
      record, and adds to the content; or it refuses the message;
    - [follows]: so along every run what was passed on is a front part of what
      was read; and all of it from the last chunk on;
    - [content_same]: where nginx has read the request whole, HAProxy has read
      the client's request to its end, and nginx has the same method, target,
      content and trailers.

    What a client meant by its octets is not said here, as in IV-XIV-B.  No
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
From IVDelta Require Import DeltaPend DeltaPendTab DeltaAnyRefuse DeltaAnySafe DeltaChunkRun DeltaChunkSafe.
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

Local Abbreviation chst := (chst K).
Local Abbreviation cstp := (cstp K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Local Abbreviation crun_ := (crun_ K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Local Abbreviation Here_c := (Here_c K cap B).
Local Abbreviation cbase := (cbase K).
Local Abbreviation tab_c := (tab_c K B).
Local Abbreviation way_c := (way_c K).
Local Abbreviation C_run := (C_run K).
Local Abbreviation C_ch := (C_ch K).
Local Abbreviation Ds := (HapDemux.DStep K Qs (HapDemuxSem.no_undo K) cap).
Definition Refused (w : HapDemux.dst K) : Prop := (exists s p, HapDemux.d_stat K w = HapDemux.DRefuse s p) \/ HapDemux.d_stat K w = HapDemux.DLimit.
Record Reads_on (w w' : HapDemux.dst K) : Prop := mkReadsOn {
  rn_past : Past w';
  rn_record : HapDemux.d_line K w' = HapDemux.d_line K w /\ HapDemux.d_hdrs K w' = HapDemux.d_hdrs K w /\ HapDemux.d_flags K w' = HapDemux.d_flags K w;
  rn_data : (exists z, HapDemux.d_data K w' = HapDemux.d_data K w ++ z) \/ Refused w';
  rn_refused : Refused w -> Refused w';
  rn_done : HapDemux.d_st K w = HapState.MDone -> HapDemux.d_st K w' = HapState.MDone /\ HapDemux.d_data K w' = HapDemux.d_data K w /\ HapDemux.d_tlrs K w' = HapDemux.d_tlrs K w }.
Lemma reads_refl w : Past w -> Reads_on w w.
Proof. intros N. constructor; auto. left. exists []. symmetry. apply app_nil_r. Qed.
(** A message is refused at the end of a call. *)
Definition Placed (x : HapDemux.dloc * HapDemux.dst K) : Prop := Refused (snd x) -> fst x = HapDemux.LOut.
Ltac no_ref := let H := fresh in intros [(? & ? & H)|H]; cbn in H; congruence.
Lemma body_keeps w t r ev w' : HapDemux.inbody (HapDemux.d_st K w) -> Past w -> HapDemux.BodyCall K Qs cap w t r ev w' ->
  Past w' /\ HapDemux.d_line K w' = HapDemux.d_line K w /\ HapDemux.d_hdrs K w' = HapDemux.d_hdrs K w /\ HapDemux.d_flags K w' = HapDemux.d_flags K w /\ HapDemux.d_stat K w' = HapDemux.d_stat K w /\
  (forall u, r = HapDemux.RdOk u -> exists z, HapDemux.d_data K w' = HapDemux.d_data K w ++ z).
Proof.
  intros Ib N (q' & (Br & _) & _ & _ & (d & E & Ed) & Rt). split; [rewrite E; exact (proj2 (flags_const _ (HapDemux.d_view K w t) _ _ N Br))|]. rewrite E. cbn [HapDemux.set_body HapDemux.d_line HapDemux.d_hdrs HapDemux.d_flags HapDemux.d_stat HapDemux.d_data]. do 4 (split; [reflexivity|]).
  intros u ->. destruct Rt as (En & _). eexists. exact (Ed En).
Qed.
Lemma reader_keeps x v y : Ds x v y -> Past (snd x) -> Placed x -> Reads_on (snd x) (snd y) /\ Placed y.
Proof.
  intros S N Pl. pose proof (step_past K Kq C cap _ _ _ S N) as N'.
  assert (Eq : forall w0 w1 : HapDemux.dst K, Past w1 -> HapDemux.d_line K w1 = HapDemux.d_line K w0 -> HapDemux.d_hdrs K w1 = HapDemux.d_hdrs K w0 -> HapDemux.d_flags K w1 = HapDemux.d_flags K w0 -> HapDemux.d_data K w1 = HapDemux.d_data K w0 -> HapDemux.d_tlrs K w1 = HapDemux.d_tlrs K w0 -> HapDemux.d_st K w1 = HapDemux.d_st K w0 -> (Refused w0 -> Refused w1) -> Reads_on w0 w1).
  { intros w0 w1 X0 X1 X2 X3 X4 X5 X6 X7. constructor; auto; [|intros Q; rewrite X6; auto]. left. exists []. rewrite X4. symmetry. apply app_nil_r. }
  destruct S; cbn [fst snd] in *; try (exfalso; eapply N; eassumption);
    try (split; [apply Eq; try reflexivity; try exact N'; try (intros Q; exact Q); try (intros Q; exfalso; pose proof (Pl Q) as Q1; discriminate Q1); try (intros Q; exfalso; revert Q; no_ref)|]; try (intros Q; reflexivity); try exact Pl; intros Q; exfalso; pose proof (Pl Q) as Q1; discriminate Q1).
  - split; [|intros _; reflexivity]. constructor; [exact N'|repeat split|left; eexists; reflexivity|intros [(a & b & Q)|Q]; congruence|congruence].
  - split; [exact (reads_refl _ N)|]. intros [(a & b & Q)|Q]; cbn in Q; congruence.
  - match goal with X : HapDemux.BodyCall _ _ _ _ _ _ _ _ |- _ => destruct (body_keeps _ _ _ _ _ H N X) as (_ & B1 & B2 & B3 & B4 & B5) end. assert (Z : ~ Refused w) by (intros Q; pose proof (Pl Q) as Q1; discriminate Q1).
    split; [|intros Q; exfalso; apply Z; cbn [snd] in Q; unfold Refused in *; rewrite B4 in Q; exact Q]. constructor; [exact N'|auto|left; exact (B5 _ eq_refl)|intros Q; destruct (Z Q)|]. intros Q. destruct H as [X|[X|X]]; congruence.
  - match goal with X : HapDemux.BodyCall _ _ _ _ _ _ _ _ |- _ => destruct (body_keeps _ _ _ _ _ H N X) as (_ & B1 & B2 & B3 & _) end. assert (Z : Refused (HapDemux.set_stat K w' (HapDemux.DRefuse s p))) by (left; do 2 eexists; reflexivity).
    split; [|intros _; reflexivity]. constructor; [exact N'|auto|right; exact Z|intros _; exact Z|]. intros Q. destruct H as [X|[X|X]]; congruence.
  - match goal with X : HapDemux.BodyCall _ _ _ _ _ _ _ _ |- _ => destruct (body_keeps _ _ _ _ _ H N X) as (_ & B1 & B2 & B3 & _) end. assert (Z : Refused (HapDemux.set_stat K w' HapDemux.DLimit)) by (right; reflexivity).
    split; [|intros _; reflexivity]. constructor; [exact N'|auto|right; exact Z|intros _; exact Z|]. intros Q. destruct H as [X|[X|X]]; congruence.
  - split; [|intros Q; exfalso; pose proof (Pl Q) as Q1; discriminate Q1]. constructor; [exact N'|repeat split|left; exists []; symmetry; apply app_nil_r|intros Q; exact Q|congruence].
  - split; [|intros [(a & b & Q)|Q]; discriminate Q]. apply Eq; try reflexivity; [exact N'|intros Q; pose proof (Pl Q) as Q1; discriminate Q1].
  - split; [|intros _; reflexivity]. destruct (HapDemux.d_st K w) eqn:Es; (apply Eq; [exact N'|reflexivity..|cbn; first [exact Es|symmetry; exact Es|reflexivity]|intros Q; exact Q]).
Qed.

(** ** In a run *)
Lemma placed_step x v y : Ds x v y -> Placed x -> Placed y.
Proof.
  intros S Pl. destruct S; try (intros _; reflexivity); try (intros Q; exfalso; pose proof (Pl Q) as Q1; discriminate Q1); try (intros Q; exfalso; cbn [snd] in Q; destruct Q as [(a & b1 & Q)|Q]; cbn in Q; congruence).
  match goal with X : HapDemux.BodyCall _ _ _ _ _ _ _ _ |- _ => destruct X as (q' & _ & _ & _ & (d9 & E & _) & _) end. intros Q. exfalso. cbn [snd] in Q. assert (Q0 : Refused w) by (unfold Refused in *; rewrite E in Q; exact Q). pose proof (Pl Q0) as Q1. discriminate Q1.
Qed.
Lemma placed_run s l : slog K Qs kf cap (HapMany.begin K Qs false B) s l -> Placed (HapFeed.f_at K (s_f K s)).
Proof.
  induction 1 as [|s l s' l' R IH S]; [intros _; reflexivity|]. destruct S; cbn [s_f move HapFeed.f_at] in *; try exact IH; try (eapply placed_step; eassumption). intros _. reflexivity.
Qed.
(** The base goes on by its reader, or stands. *)
Lemma reader_step p p' : FRun (Whole p) -> p_got (hp (pl_t K p)) = nreq K (s_f K (hs (pl_t K p))) -> PStp p p' -> Reader_only K p p' -> now p' = now p \/ exists v y, Ds (HapFeed.f_at K (s_f K (hs (pl_t K p)))) v y /\ now p' = snd y.
Proof.
  intros R Gt S (E1 & _ & _ & _ & _ & E6). destruct (RplyPlus.forgets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S) as [T|T]; [|left; rewrite T; reflexivity].
  destruct (hap_step K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ _ T) as [(Q & _)|(St & _)]; [left; rewrite Q; reflexivity|]. unfold p_of in *.
  destruct St; cbn [s_f s_q q_p] in *; try (left; reflexivity); try (exfalso; lia); try (right; do 2 eexists; split; [eassumption|reflexivity]).
Qed.

(** ** What was passed on, against what was read *)
Definition Late (s : xst) : Prop := s = XTlr \/ s = XDone.
Record Follows (w : HapDemux.dst K) (x : ch) : Prop := mkFollows {
  fo_past : Past w;
  fo_record : HapDemux.d_line K w = Some (hr_line (ch_r x)) /\ HapDemux.d_hdrs K w = hr_hdrs (ch_r x) /\ HapDemux.d_flags K w = hr_flags (ch_r x);
  fo_early : ~ Late (ch_s x) -> ch_t x = [] /\ (Front_of (ch_d x) (HapDemux.d_data K w) \/ Refused w);
  fo_late : Late (ch_s x) -> HapDemux.d_st K w = HapState.MDone /\ ch_d x = HapDemux.d_data K w /\ Front_of (ch_t x) (HapDemux.d_tlrs K w) /\ (ch_s x = XDone -> ch_t x = HapDemux.d_tlrs K w) }.
Lemma follows_reader w w' x : Reads_on w w' -> Follows w x -> Follows w' x.
Proof.
  intros [N (R1 & R2 & R3) D Rf Dn] [_ (F1 & F2 & F3) E L]. constructor; [exact N|rewrite R1, R2, R3; auto| |].
  - intros Q. destruct (E Q) as (T & [(z & Z)|Z]); (split; [exact T|]); [|right; exact (Rf Z)]. destruct D as [(z' & Z')|Z']; [left; exists (z ++ z'); rewrite Z', Z, app_assoc; reflexivity|right; exact Z'].
  - intros Q. destruct (L Q) as (L1 & L2 & L3 & L4). destruct (Dn L1) as (-> & -> & ->). auto.
Qed.
Lemma late_dec s : Late s \/ ~ Late s.
Proof. unfold Late. destruct s; first [left; auto; fail|right; intros [Q|Q]; discriminate Q]. Qed.
Lemma follows_make w x o d t s : cstep (ch_s x) o d t s -> Given K w (ch_d x ++ d) (ch_t x ++ t) s -> Follows w x -> Follows w (made_of x o d t s).
Proof.
  intros S (G1 & G2 & G3 & G4) [N R E L]. constructor; [exact N|exact R| |]; cbn [made_of ch_s ch_t ch_d]; intros Q.
  - assert (Ne : ~ Late (ch_s x) /\ t = []) by (inversion S; subst; try (exfalso; apply Q; unfold Late; auto; fail); split; try reflexivity; intros [X|X]; congruence). destruct Ne as (Ne & ->). destruct (E Ne) as (-> & _). split; [reflexivity|]. left. exact G1.
  - destruct (G3 Q) as (Q1 & Q2). auto.
Qed.
Lemma not_late_start : ~ Late XSize. Proof. intros [Q|Q]; discriminate Q. Qed.
Theorem follows c p x : crun_ c -> c = C_ch p x -> Follows (now p) x.
Proof.
  intros R. revert p x. induction R as [|c c' R IH S]; intros p x E; [discriminate E|]. pose proof (cok K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R) as O.
  destruct S as [w w' S|q ph r Bg|q q' y S Ro|q y o d t s S Gv U Cl0|q y z L Cl0|q y z L|q y z L Rd|q y Rd Tk|q y|q y|c]; try discriminate E; try (injection E as <- <-); try (destruct (IH _ _ eq_refl) as [F1 F2 F3 F4]; constructor; assumption).
  - destruct Bg as (_ & _ & _ & _ & _ & _ & _ & _ & N & l & El & -> & _). constructor; [exact N|repeat split; exact El| |].
    + intros _. split; [reflexivity|]. left. eexists. reflexivity.
    + intros Q. destruct (not_late_start Q).
  - pose proof (IH _ _ eq_refl) as F. destruct O as (Rb & O). destruct (co_rests _ _ _ _ _ _ _ _ _ _ O) as (_ & Gt). destruct (reader_step q q' Rb Gt S Ro) as [Q|(v & y0 & D & Q)]; [rewrite Q; exact F|].
    pose proof (placed_run _ _ (any_slog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ (f_trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ Rb))) as Pl. cbn [RplyStream.Whole st_p] in Pl.
    rewrite Q. exact (follows_reader _ _ _ (proj1 (reader_keeps _ _ _ D (fo_past _ _ F) Pl)) F).
  - exact (follows_make _ _ _ _ _ _ S Gv (IH _ _ eq_refl)).
  - exact (IH _ _ E).
Qed.
(** ** Where nginx has it whole *)
Theorem content_same p x : crun_ (C_ch p x) -> Here_c (C_ch p x) -> ch_rd x = true ->
  HapDemux.d_st K (now p) = HapState.MDone /\ exists l a body rest, HapDemux.d_line K (now p) = Some l /\ NgxHF.Accepts Q.any_srv V Call Disp PCall ST.TargetP KR (ch_text x) a body rest /\ rest = [] /\
    NgxHF.Corresponds (mkRequest (hl_m l) (hl_u l) (1, 1) (map trimf (chunk_lines (ch_p x) (ch_r x))) (HapDemux.d_data K (now p)) (map trimf (HapDemux.d_tlrs K (now p)))) (NgxHF.ngx_reads a body).
Proof.
  intros R H Rd. pose proof (follows _ _ _ R eq_refl) as [_ (F1 & _) _ F4]. pose proof (cok K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R) as (_ & O).
  destruct (read_whole K cap on V Call Disp PCall KR B CS p x O H Rd) as (E & _ & _ & _ & a & body & rest & A & Er & Co). destruct (F4 (or_intror E)) as (Dn & Ed & _ & Et). split; [exact Dn|]. exists (hr_line (ch_r x)), a, body, rest. do 3 (split; [assumption|]). rewrite <- Ed, <- (Et E). exact Co.
Qed.
End GEN.
