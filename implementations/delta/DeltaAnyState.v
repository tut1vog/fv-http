(** * IV1032 (file DeltaAnyState): one moment of the two connections,
      whatever the client wrote

    What [HccWhose] and [DeltaFact] show for a client that writes well-formed
    requests is shown here for one that writes any octets.  [Here t]: what is
    assumed of the moment.  It does not speak of what the client wrote, of
    which message is whose, or of any place on a connection.

    - [asks_are]: the texts of HAProxy's messages to nginx, each one request;
      what nginx has got is a front part of them.
    - [same_ev]: each response that HAProxy read is the one of that number
      that nginx made, with the same octets and for the same message.
    - [whose_any]: response [p] of HAProxy, made of response [m] of nginx, is
      an answer to that request of the client from which HAProxy made the
      message that [m] answers.
    - [open_any]: the same of a response that is under way.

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
From IVDelta Require Import DeltaJoint DeltaFlowJoint DeltaFact DeltaTable DeltaAnyRead DeltaAnyText DeltaAnyLog DeltaAnySpans.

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

(** The texts of the messages to nginx. *)
Definition asks_t (t : two_st K) : list bytes := map (whole_text (pad_now K (h_s K (t_e K t)))) (mlog t).
Record Here (t : two_st K) : Prop := mkHere {
  he_cap : length B <= cap;                                  (* the client's octets go into one buffer *)
  he_fits : Fits K (h_s K (t_e K t));                        (* the target and the Host value are of the RFC's grammar *)
  he_settled : Settled K (h_s K (t_e K t));
  he_short : NgxHF.Short (concat (asks_t t)); he_going : NgxPartial.Going (x_j (nx t));   (* nginx refuses nothing *)
  he_own : forall x, ~ In (x, None) (lw t) }.                (* HAProxy writes no response of its own *)

Section ONE.
Variable t : two_st K.
Hypotheses (Rn : TRun t) (He : Here t).
Lemma any_run : egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 (t_e K t). Proof. eapply t_run; exact Rn. Qed.
Lemma any_order : EOrder K Kq C kf cap IR BR CR V Call Disp PCall KR Expects B K0 (gof K (t_e K t)).
Proof. exact (proj1 (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ any_run)). Qed.
Lemma any_nlog : nlog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) (h_s K (t_e K t)) (h_l K (t_e K t)) (t_n K t).
Proof. eapply t_nlog; exact Rn. Qed.
Lemma any_slog : slog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) (h_s K (t_e K t)) (h_l K (t_e K t)).
Proof. exact (eo_hap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ any_order). Qed.
Lemma any_elog : elog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects (x_i (nx t)) (E t).
Proof. exact (eo_ngx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ any_order). Qed.
Lemma came_len : length (h_r K (t_e K t)) <= length (sent_of K (h_s K (t_e K t))) /\ length (j_got (x_j (nx t))) <= length (h_r K (t_e K t)).
Proof.
  destruct (eo_net _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ any_order) as (z & Ez). destruct (eo_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ any_order) as (y & Ey). cbn [gof g_r g_s g_n] in *. split; [rewrite Ez, length_app; lia|].
  apply (f_equal (@length _)) in Ey. unfold ReqLineStep.zs in Ey. rewrite length_app, length_map in Ey. unfold x_j. lia.
Qed.
Theorem asks_are : exists aa zg, Forall2 (fun o a => exists c, ReqOctets strict o a c) (asks_t t) aa /\ ReqLineStep.zs (concat (asks_t t)) = j_got (x_j (nx t)) ++ zg /\
  (exists y, concat (asks_t t) = sent_of K (h_s K (t_e K t)) ++ y) /\
  forall k g, nth_error (mlog t) k = Some g -> exists i w0 o a, nth_error (att t) k = Some i /\ nth_error (HapNums.seen K (s_f K (h_s K (t_e K t)))) i = Some w0 /\ nth_error (asks_t t) k = Some o /\ nth_error aa k = Some a /\ Of_any K w0 (fst g) (snd g) o a.
Proof.
  destruct He as [H1 H2 H3 H4 H5 H6]. destruct (texts_any K Kok Kq C kf OK QOK IO HR HM cap Hcap B _ _ H1 any_slog H2 H3 _ any_nlog) as (aa & A1 & (y & A2) & A3). fold (hp t) in A1, A2, A3. fold (asks_t t) in A1, A2, A3.
  destruct (eo_net _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ any_order) as (z & Ez). destruct (eo_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ any_order) as (y' & Ey). cbn [gof g_r g_s g_n] in *.
  destruct (sent_order _ _ _ _ _ _ _ any_slog) as (Ord & _). unfold bytes in *.
  exists aa, (y' ++ ReqLineStep.zs (z ++ (HapBack.b_lost (p_back (hp t)) ++ HapBack.b_buf (p_back (hp t))) ++ y)). split; [exact A1|]. split; [|split; [|exact A3]].
  - rewrite A2, Ord. unfold sent_of in Ez. change (HB.b_sent) with HapBack.b_sent in Ez. rewrite Ez. rewrite (app_assoc (j_got _)). unfold x_j. rewrite <- Ey. unfold ReqLineStep.zs. rewrite <- map_app, <- !app_assoc. reflexivity.
  - rewrite A2, Ord. eexists. rewrite <- app_assoc. reflexivity.
Qed.
Lemma asks_len : length (asks_t t) = length (mlog t). Proof. apply length_map. Qed.
Lemma asks_some u : In u (asks_t t) -> 0 < length u.
Proof. intros I. destruct asks_are as (aa & _ & A & _). destruct (In_nth_error _ _ I) as (k & Ek). destruct (forall2_fwd _ _ _ A k u Ek) as (a & _ & (c & O)). destruct O as (N & _). destruct u; [destruct (N eq_refl)|cbn; lia]. Qed.
Lemma sent_in : length (sent_of K (h_s K (t_e K t))) <= length (concat (asks_t t)).
Proof. destruct asks_are as (_ & _ & _ & _ & (y & E0) & _). unfold bytes in *. rewrite E0, length_app. lia. Qed.
Lemma lives_in : length (j_lives (x_j (nx t))) <= length (asks_t t) /\ at_us (asks_t t) (length (j_lives (x_j (nx t)))) <= length (h_r K (t_e K t)).
Proof.
  destruct asks_are as (aa & zg & A & Eg & _). pose proof (he_short _ He) as Sh. split; [eapply lives_few; [..|exact A|exact Sh|exact any_elog|exact Eg]; eassumption|].
  destruct came_len as (_ & L). destruct (j_lives (x_j (nx t))) as [|l0 ls] eqn:El; [cbn; lia|]. assert (X : exists l, nth_error (j_lives (x_j (nx t))) (length ls) = Some l) by (rewrite El; apply nth_some; cbn; lia). destruct X as (l & Ll).
  assert (G : snd (HapFwdObs.place (asks_t t) (length ls)) <= length (j_got (x_j (nx t)))) by (eapply life_got; [..|exact A|exact Sh|exact any_elog|exact Eg|exact Ll]; eassumption). cbn [length]. unfold HapFwdObs.place, xlen in G. cbn [snd] in G. rewrite xs_concat in G. unfold at_us. lia.
Qed.

(** ** What nginx answers *)
Theorem answers j te gk : nth_error (E t) j = Some te -> nth_error (mlog t) (t_no te) = Some gk ->
  if t_fin te then exists r, nresp_ok r /\ t_txt te = ngx_text (meth_of (snd gk)) r /\ bytes_eqb (meth_of (snd gk)) s_CONNECT = false else t_txt te = s100.
Proof.
  intros Ej Ek. destruct asks_are as (aa & zg & A & Eg & _ & Each). destruct (Each _ _ Ek) as (i & w0 & o & a & _ & _ & _ & Ea & [_ _ _ Me Nc]).
  pose proof (answers_message on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf (asks_t t) aa A (he_short _ He) _ _ zg j te a any_elog Eg (he_going _ He) Ej Ea) as X.
  destruct (t_fin te); [|exact X]. destruct X as ((r & Ok & Et) & _). exists r. rewrite Me. auto.
Qed.
Theorem ngx_number te : In te (E t) -> t_no te < length (mlog t).
Proof.
  intros I. destruct asks_are as (aa & zg & A & Eg & _). pose proof (he_short _ He) as Sh. pose proof (he_going _ He) as Go. rewrite <- asks_len.
  assert (X : t_no te < length (j_lives (x_j (nx t))) \/ t_no te = length (j_lives (x_j (nx t))) /\ NgxPartial.ngx_ip (x_j (nx t)) <> None) by (eapply answered; [..|exact A|exact Sh|exact any_elog|exact Eg|exact Go|exact I]; eassumption).
  destruct X as [X|(-> & X)]; [pose proof (proj1 lives_in); lia|]. destruct (NgxPartial.ngx_ip (x_j (nx t))) as [sp|] eqn:Ip; [|congruence].
  assert (Y : length (j_lives (x_j (nx t))) < length (asks_t t)) by (eapply ip_place; [..|exact A|exact Sh|exact any_elog|exact Eg|exact Go|exact Ip]; eassumption). exact Y.
Qed.
Lemma ngx_said te : In te (E t) -> 0 < length (t_txt te).
Proof.
  intros I. destruct (In_nth_error _ _ I) as (j & Ej). destruct (nth_some (mlog t) (t_no te) (ngx_number te I)) as (g & Eg). pose proof (answers j te g Ej Eg) as X. destruct (t_fin te); [|rewrite X; cbn; lia].
  destruct X as (r & _ & -> & _). unfold ngx_text, resp_text. cbn. lia.
Qed.
Lemma wire_all : exists zw p, i_wire (x_i (nx t)) = p_in (hp t) ++ zw /\ NgxInterim.texts (E t) = i_wire (x_i (nx t)) ++ p.
Proof.
  destruct (eo_wire _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ any_order) as (zw & W). cbn [gof g_s g_n] in W. destruct (early_octets _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ any_elog) as (z3 & W3). eauto.
Qed.
Theorem same_ev : lr t = firstn (nR t) (NgxInterim.put 0 (E t)) /\ forall m r, nth_error (lr t) m = Some r -> exists te, nth_error (E t) m = Some te /\ ev_no r = t_no te /\ ev_fin r = t_fin te /\ at_place (p_in (hp t)) (ev_at r) = t_txt te.
Proof.
  destruct wire_all as (zw & z3 & W6 & W3). pose proof any_nlog as Nl. destruct (read_places _ _ _ _ _ _ _ _ Nl) as (Rr & Lp & CoR & _ & Low). destruct (forwarded _ _ _ _ _ _ _ _ Nl) as (Ln & _ & _).
  pose proof (early_counted _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ any_elog) as CoE.
  assert (W : NgxInterim.texts (E t) = p_in (hp t) ++ (zw ++ z3)) by (rewrite W3, W6, <- app_assoc; reflexivity).
  assert (L' : forall r, In r (lr t) -> ev_no r < length (mlog t)) by (intros r I; rewrite <- Ln; exact (Low r I)).
  assert (H1 : forall j te, nth_error (E t) j = Some te -> t_fin te = false -> t_txt te = s100) by (intros j te Ej Fe; exact (hundreds V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ j te any_elog Ej Fe)).
  assert (H2 : forall j te gk, nth_error (E t) j = Some te -> t_fin te = true -> nth_error (mlog t) (t_no te) = Some gk -> exists r, nresp_ok r /\ t_txt te = ngx_text (meth_of (snd gk)) r /\ bytes_eqb (meth_of (snd gk)) s_CONNECT = false)
    by (intros j te gk Ej Fe Ek; pose proof (answers j te gk Ej Ek) as A; rewrite Fe in A; exact A).
  split; [exact (HccWhose.matched (hp t) (lr t) (E t) _ W Rr Lp CoR CoE L' (fun j r => HapNums.read_text _ _ _ _ _ _ _ _ j r Nl) H1 H2)|exact (HccWhose.same_event (hp t) (lr t) (E t) _ W Rr Lp CoR CoE L' (fun j r => HapNums.read_text _ _ _ _ _ _ _ _ j r Nl) H1 H2)].
Qed.
Theorem whose_any p x m : nth_error (lw t) p = Some (x, Some m) -> m < nR t /\ exists te, nth_error (E t) m = Some te /\ ev_fin x = t_fin te /\ nth_error (att t) (t_no te) = Some (ev_no x).
Proof.
  intros Ep. destruct (relayed_unfinished _ _ _ _ _ _ _ _ _ _ _ any_nlog Ep) as (r & Er & Fr & At & _). split; [exact (nth_lt _ _ _ Er)|]. destruct (proj2 same_ev m r Er) as (te & Em & N1 & N2 & _). exists te. split; [exact Em|]. split; [congruence|]. rewrite <- N1. exact At.
Qed.
Lemma any_src p y : nth_error (lw t) p = Some y -> exists x m, y = (x, Some m).
Proof. intros Ny. destruct y as (x & [m|]); [eauto|]. exfalso. exact (he_own _ He x (nth_error_In _ _ Ny)). Qed.
Lemma any_places : HapRelay.Run 0 (map ev_at (wrote t)) (length (p_out (hp t))). Proof. destruct (owned _ _ _ _ _ _ _ _ any_nlog) as (_ & _ & T). exact (ts_runW _ _ _ T). Qed.

(** What HAProxy read of nginx's responses. *)
Lemma read_in : nR t <= length (E t) /\ p_pos (hp t) = length (NgxInterim.texts (firstn (nR t) (E t))) /\ p_pos (hp t) <= length (p_in (hp t)).
Proof.
  destruct same_ev as (Mt & Sm). destruct (read_places _ _ _ _ _ _ _ _ any_nlog) as (Rp & Lp & _). fold (hp t) in Rp, Lp. split; [|split; [|exact Lp]].
  - destruct (Nat.le_gt_cases (nR t) (length (E t))) as [|L]; [assumption|]. destruct (nth_some (lr t) (length (E t)) L) as (r & Er). destruct (Sm _ _ Er) as (te & Ete & _). pose proof (nth_lt _ _ _ Ete). lia.
  - rewrite NgxInterim.put_firstn in Mt. rewrite Mt in Rp. exact (put_end _ _ Rp).
Qed.
(** ** A response under way *)
Theorem open_any a m h : Ready K t a m -> opens m (waits (hp t)) = Some h -> exists te r, nth_error (E t) (nR t) = Some te /\ t_fin te = true /\ t_no te = now_up (hp t) /\ nth_error (att t) (t_no te) = Some (length (finals (wrote t))) /\
  nresp_ok r /\ t_txt te = ngx_text m r /\ bytes_eqb m s_CONNECT = false /\ oh_bound h = BLen (length (ngx_body m r)) /\ 0 < oh_len h /\ oh_len h + length (ngx_body m r) = length (t_txt te).
Proof.
  intros [U1 (st & U2 & U2') U3 (U4 & U5 & U6) (rq & U7) U8] Oh. pose proof any_nlog as Nl. destruct wire_all as (zw & z3 & W6 & W3). destruct read_in as (_ & Ps & Lp). destruct (owned _ _ _ _ _ _ _ _ Nl) as (Pp & _). fold (hp t) in Pp. destruct same_ev as (Mt & _).
  set (k := nR t) in *.
  assert (Wt : waits (hp t) ++ zw ++ z3 = NgxInterim.texts (skipn k (E t))).
  { assert (X : skipn (p_pos (hp t)) (NgxInterim.texts (E t)) = waits (hp t) ++ zw ++ z3) by (rewrite W3, W6, <- app_assoc; unfold waits; apply skipn_less; exact Lp). rewrite <- X, Ps. rewrite <- (firstn_skipn k (E t)) at 2. rewrite NgxInterim.texts_app, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  destruct (opens_more _ _ _ (zw ++ z3) Oh) as (Oh0 & Lh & Ct). assert (Oh' : opens m (NgxInterim.texts (skipn k (E t))) = Some h) by (rewrite <- Wt; exact Oh0). clear Oh0.
  destruct (nth_error (E t) k) as [te|] eqn:Ek.
  2:{ exfalso. rewrite (skipn_all2 (E t)) in Oh' by (apply nth_error_None; exact Ek). destruct (opens_more _ _ _ [] Oh') as (_ & X & _). cbn in X. lia. }
  set (rest := NgxInterim.texts (skipn (S k) (E t))). assert (Tw : NgxInterim.texts (skipn k (E t)) = t_txt te ++ rest) by (rewrite (skipn_at _ _ _ Ek); reflexivity). rewrite Tw in Oh', Wt.
  destruct (t_fin te) eqn:Ft.
  2:{ exfalso. rewrite (hundreds V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ k te any_elog Ek Ft), no_early in Oh'. discriminate Oh'. }
  unfold reading in U1. rewrite U2, U3 in U1. destruct (p_res (hp t)) eqn:Rs; [discriminate U1|]. injection U1 as Um.
  destruct (pt_back _ _ _ _ _ _ Pp a U3) as (_ & Ab & Nr). rewrite Rs in Nr. pose proof (pt_st _ _ _ _ _ _ Pp st U2) as Es. destruct (pt_front _ _ _ _ _ _ Pp a U4) as (_ & _ & _ & Nw). rewrite U5 in Nw.
  assert (Tn : t_no te = now_up (hp t)).
  { rewrite (early_counted _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ any_elog k te Ek), <- Nr. unfold finals. rewrite Mt, NgxInterim.put_firstn. generalize (firstn k (E t)) 0. induction l as [|x l IH]; intros b; [reflexivity|]. unfold NgxInterim.tfin in *. cbn [NgxInterim.put filter ev_fin]. destruct (t_fin x); cbn [length]; rewrite <- (IH (b + length (t_txt x))); reflexivity. }
  assert (A : if t_fin te then exists r, nresp_ok r /\ t_txt te = ngx_text (meth_of (snd (HapBack.s_p st, HapBack.s_h st))) r /\ bytes_eqb (meth_of (snd (HapBack.s_p st, HapBack.s_h st))) s_CONNECT = false else t_txt te = s100) by (eapply answers; [exact Ek|rewrite Tn; exact Es]).
  rewrite Ft in A. cbn [snd] in A. rewrite Um in A. destruct A as (r & Ok & Et & Nc).
  exists te, r. split; [reflexivity|]. split; [exact Ft|]. split; [exact Tn|]. split; [rewrite Tn, Nw; exact Ab|]. split; [exact Ok|]. split; [exact Et|]. split; [exact Nc|]. rewrite Et in Oh'.
  destruct (reads_opens true m (ngx_text m r) rest _ (ngx_reads true m r rest Ok Nc)) as [(h1 & n1 & O1 & Bd & Vl & Ln)|(hh & Hh & Hf)].
  2:{ exfalso. destruct (opens_head _ _ _ Oh') as (b & Hb & Q). destruct (head_more _ _ _ rest Hh) as (Hh' & _). rewrite Hb in Hh'. injection Hh' as <-. cbn [hd_frame] in Hf. subst b. destruct (oh_bound h); discriminate Q. }
  assert (h1 = h) as -> by (rewrite Oh' in O1; congruence).
  assert (Bl : ngx_body m r = firstn n1 (content h (ngx_text m r ++ rest))) by (apply (f_equal rp_body) in Vl; exact Vl).
  assert (Ln1 : n1 = length (ngx_body m r)) by (rewrite Bl; unfold content; rewrite length_firstn, length_skipn, length_app; lia).
  rewrite <- Ln1. split; [exact Bd|]. split; [lia|]. rewrite Et. lia.
Qed.
End ONE.
End GEN.
