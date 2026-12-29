(** * IV983 (file DeltaOpen): the response that HAProxy begins to pass on

    [RplyStream.SOpen] is taken when the head of a final response is at the
    front of what came from nginx and was not read.  Here is what the rest
    of the state then says ([opened]):

    - it is the front of the response of nginx's record that is next, and
      that is a final one;
    - it is an answer to the request [no0] of the client, where [no0] is the
      number of final responses that HAProxy has written so far, and the
      method that the parser reads it with is that of this request;
    - this request was taken as a whole, or its content is being taken;
    - its content has a known length (all of nginx's final responses in this
      model have), so [BEnd] does not occur in this domain (IV-O438);
    - the content that is there is a front part of that of nginx.

    The content that is not there yet is named here only through nginx's
    record; nothing that HAProxy does depends on it.  No axiom. *)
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
From FvHttp Require HapHeaders.
Lemma opens_head m x h : opens m x = Some h -> exists b, head_at m x = Some (Hd (oh_len h) (oh_code h) b) /\ match oh_bound h with BLen n => b = FLen n | BEnd => b = RplyLook.FClose end.
Proof.
  intros E. unfold opens in E. unfold head_at. destruct (HapResp.prun HapResp.PBefore x) as [v code w x1| |]; try discriminate E. destruct (HapHeaders.hap_headers false HapHeaders.ix0r x1) as [s fs x2| |]; try discriminate E.
  destruct (negb _); [discriminate E|]. unfold framing, no_content. destruct (code <? 200); [discriminate E|]. cbn [orb]. destruct (_ && _); [discriminate E|].
  destruct ((code =? 204) || (code =? 304) || _); [injection E as <-; eexists; split; reflexivity|]. destruct (HapHeaders.ix_te s); [discriminate E|]. destruct (HapHeaders.ix_clen s); injection E as <-; eexists; split; reflexivity.
Qed.
Section GEN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (qs : list request) (cx : HFTargetUri.inbound).
Hypothesis HS : HeadStop.HeadStops K C Kq.                                      (* IV-O411 *)
Variable rp : RProfile.
Variables (ck cd : ccfg) (sd su : scfg).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist su = true) (Lv : k_lv su = Must).
Hypotheses (Q1 : c_persist ck = true) (Q2 : k_persist sd = true) (Lw : k_lv sd = Must).

Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation Env2 := (Env2 K cap B qs [] cx).
Local Abbreviation hp t := (p_of K (h_s K (t_e K t))).
Local Abbreviation wrote t := (evs (l_W (h_l K (t_e K t)))).
Local Abbreviation nR t := (length (l_R (h_l K (t_e K t)))).
Local Abbreviation E t := (x_e (h_n K (t_e K t))).
Local Abbreviation down_count := (down_count K B).

(** What the response at the front of the input is. *)
Record Opened (t : two_st K) (m : bytes) (h : ohead) (q : request) (r : nresp) (te : tev) : Prop := mkOpened {
  od_ev : nth_error (E t) (nR t) = Some te /\ t_fin te = true /\ t_txt te = ngx_text m r;
  od_ask : nth_error qs (length (finals (wrote t))) = Some q /\ req_method q = m /\ bytes_eqb m s_CONNECT = false;
  od_ok : nresp_ok r;
  od_len : oh_bound h = BLen (length (ngx_body m r)) /\ oh_len h + length (ngx_body m r) = length (ngx_text m r);
  od_val : value_of m r = whole h (ngx_body m r) /\ oh_why h = nr_why r;
  od_body : exists y rest, content h (waits (hp t)) ++ y = ngx_body m r ++ rest;
  od_led : length (finals (wrote t)) < u_done (down_count t) \/ length (finals (wrote t)) = u_done (down_count t) /\ u_body (down_count t) = true }.
Lemma skipn_at {A : Type} (l : list A) k x : nth_error l k = Some x -> skipn k l = x :: skipn (S k) l.
Proof. revert k. induction l as [|y l IH]; intros [|k] Q; try discriminate Q; [injection Q as ->; reflexivity|]. exact (IH k Q). Qed.
Lemma no_early m z : opens m (s100 ++ z) = None.
Proof. unfold opens. change (HapResp.prun HapResp.PBefore (s100 ++ z)) with (HapResp.PDone [x48; x54; x54; x50; x2f; x31; x2e; x31] 100 [x43; x6f; x6e; x74; x69; x6e; x75; x65] (CRLF_b ++ z)). cbv beta iota. match goal with |- context [HapHeaders.hap_headers ?a ?b ?c] => destruct (HapHeaders.hap_headers a b c) end; [|reflexivity|reflexivity]. destruct (negb _); reflexivity. Qed.
Theorem opened t a m h : TRun t -> Env2 t -> Ready K t a m -> opens m (waits (hp t)) = Some h -> exists q r te, Opened t m h q r te.
Proof.
  intros Rn En [U1 (st & U2 & U2') U3 (U4 & U5 & U6) (rq & U7) U8] Oh.
  assert (Rr : egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 (t_e K t)) by (eapply t_run; exact Rn).
  pose proof (e2_env _ _ _ _ _ _ _ En) as Ev.
  assert (Pt : exists aa n, Parts K Kq C kf cap B qs (t_e K t) aa n) by (eapply parts; eassumption). destruct Pt as (aa & n & Pa). pose proof (pa_log _ _ _ _ _ _ _ _ _ _ Pa) as Nl.
  assert (Mt : l_R (h_l K (t_e K t)) = firstn (length (l_R (h_l K (t_e K t)))) (NgxInterim.put 0 (E t)) /\ forall m0 r, nth_error (l_R (h_l K (t_e K t))) m0 = Some r -> exists te, nth_error (E t) m0 = Some te /\ ev_no r = t_no te /\ ev_fin r = t_fin te /\ at_place (p_in (hp t)) (ev_at r) = t_txt te) by (eapply matches; eassumption).
  destruct Mt as (Mt & _). destruct (read_places _ _ _ _ _ _ _ _ Nl) as (Rp & Lp & CoR & CoW & _). destruct (owned _ _ _ _ _ _ _ _ Nl) as (Pp & _). fold (hp t) in Rp, Lp, Pp.
  assert (El : elog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects (x_i (h_n K (t_e K t))) (E t)) by (exact (eo_ngx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rr)))).
  destruct (early_octets _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ El) as (z3 & W3).
  destruct (eo_wire _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rr))) as (zw & W6). cbn [gof g_s g_n] in W6. fold (hp t) in W6.
  set (k := nR t) in *.
  assert (Ps : p_pos (hp t) = length (NgxInterim.texts (firstn k (E t)))) by (rewrite NgxInterim.put_firstn in Mt; rewrite Mt in Rp; exact (put_end _ _ Rp)).
  assert (Wt : waits (hp t) ++ zw ++ z3 = NgxInterim.texts (skipn k (E t))).
  { assert (X : skipn (p_pos (hp t)) (NgxInterim.texts (E t)) = waits (hp t) ++ zw ++ z3) by (rewrite W3, W6, <- app_assoc; unfold waits; apply skipn_less; exact Lp). rewrite <- X, Ps. rewrite <- (firstn_skipn k (E t)) at 2. rewrite NgxInterim.texts_app, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  destruct (opens_more _ _ _ (zw ++ z3) Oh) as (Oh0 & Lh & Ct). assert (Oh' : opens m (NgxInterim.texts (skipn k (E t))) = Some h) by (rewrite <- Wt; exact Oh0). clear Oh0.
  destruct (nth_error (E t) k) as [te|] eqn:Ek.
  2:{ exfalso. rewrite (skipn_all2 (E t)) in Oh' by (apply nth_error_None; exact Ek). destruct (opens_more _ _ _ [] Oh') as (_ & X & _). cbn in X. lia. }
  set (rest := NgxInterim.texts (skipn (S k) (E t))). assert (Tw : NgxInterim.texts (skipn k (E t)) = t_txt te ++ rest) by (rewrite (skipn_at _ _ _ Ek); reflexivity). rewrite Tw in Oh', Wt.
  destruct (t_fin te) eqn:Ft.
  2:{ exfalso. rewrite (hundreds V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ k te El Ek Ft), no_early in Oh'. discriminate Oh'. }
  (* the message *)
  unfold reading in U1. rewrite U2, U3 in U1. destruct (p_res (hp t)) eqn:Rs; [discriminate U1|]. injection U1 as Um.
  destruct (pt_back _ _ _ _ _ _ Pp a U3) as (_ & Ab & Nr). rewrite Rs in Nr. pose proof (pt_st _ _ _ _ _ _ Pp st U2) as Es. destruct (pt_front _ _ _ _ _ _ Pp a U4) as (_ & _ & _ & Nw). rewrite U5 in Nw.
  assert (Tn : t_no te = now_up (hp t)).
  { rewrite (early_counted _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ El k te Ek), <- Nr. unfold finals. rewrite Mt, NgxInterim.put_firstn. generalize (firstn k (E t)) 0. induction l as [|x l IH]; intros b; [reflexivity|]. unfold NgxInterim.tfin in *. cbn [NgxInterim.put filter ev_fin]. destruct (t_fin x); cbn [length]; rewrite <- (IH (b + length (t_txt x))); reflexivity. }
  assert (Tx : exists r, nresp_ok r /\ t_txt te = ngx_text (meth_of (HapBack.s_h st)) r /\ bytes_eqb (meth_of (HapBack.s_h st)) s_CONNECT = false).
  { assert (A : if t_fin te then exists r, nresp_ok r /\ t_txt te = ngx_text (meth_of (snd (HapBack.s_p st, HapBack.s_h st))) r /\ bytes_eqb (meth_of (snd (HapBack.s_p st, HapBack.s_h st))) s_CONNECT = false else t_txt te = s100) by (eapply ans_text; try eassumption; rewrite Tn; exact Es). rewrite Ft in A. exact A. }
  rewrite Um in Tx. destruct Tx as (r & Ok & Et & Nc). rewrite Et in Oh', Wt.
  (* the client's request *)
  pose proof (pt_msgs _ _ _ _ _ _ Pp _ _ Es) as (i & Ei & (w0 & Ew & So)). rewrite Ab in Ei. injection Ei as Ei. cbn [snd] in So. destruct (so_some K w0 _ So) as (lin & Hl & Cs).
  destruct (en_scene _ _ _ _ _ _ _ Ev) as [S1 S2 S3 S4 S5 S6 S7 S8 S9].
  assert (Wr : exists z, had K B (h_s K (t_e K t)) ++ z = xs (map ser qs) ++ xs []) by (eapply t_wr; eassumption). destruct Wr as (z & Wr).
  assert (Sl : slog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) (h_s K (t_e K t)) (h_l K (t_e K t))) by (eapply t_slog; eassumption).
  destruct (wire_texts K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 Sl Wr S4 S5 S6 _ Nl S7) as (aa' & _ & _ & Each).
  destruct (Each _ _ Es) as (i' & q & o & a' & Ei' & Eq & _ & _ & [Co _ Me _]). rewrite Ab in Ei'. injection Ei' as Ei'. rewrite (HapForward.fc_method _ _ Co) in Me. cbn [snd] in Me. rewrite Um in Me.
  assert (Ni : i = length (finals (wrote t))) by congruence. assert (Ni' : i' = i) by congruence. rewrite Ni' in Eq.
  assert (Led : i < u_done (down_count t) \/ i = u_done (down_count t) /\ u_body (down_count t) = true).
  { cbn [DeltaDown.down_count u_done u_body]. rewrite (done_phase K t). pose proof (nth_lt _ _ _ Ew) as L. rewrite seen_len in L. destruct (Nat.eq_dec i (nreq K (s_f K (h_s K (t_e K t))))) as [Q|Q]; [|left; lia].
    rewrite Q, seen_last in Ew. injection Ew as <-. rewrite Q. destruct Cs as [(Sd & _)|(Sd & _)]; rewrite Sd; cbn [DeltaOnward.phase Nat.eqb]; [right; split; [lia|reflexivity]|left; lia]. }
  (* the head *)
  destruct (reads_opens true m (ngx_text m r) rest _ (ngx_reads true m r rest Ok Nc)) as [(h1 & n1 & O1 & Bd & Vl & Ln)|(hh & Hh & Hf)].
  2:{ exfalso. destruct (opens_head _ _ _ Oh') as (b & Hb & Q). destruct (head_more _ _ _ rest Hh) as (Hh' & _). rewrite Hb in Hh'. injection Hh' as <-. cbn [hd_frame] in Hf. subst b. destruct (oh_bound h); discriminate Q. }
  assert (h1 = h) as -> by (rewrite Oh' in O1; congruence).
  assert (Bl : ngx_body m r = firstn n1 (content h (ngx_text m r ++ rest))) by (apply (f_equal rp_body) in Vl; exact Vl).
  assert (Ln1 : n1 = length (ngx_body m r)) by (rewrite Bl; unfold content; rewrite length_firstn, length_skipn, length_app; lia).
  rewrite Ni in Eq, Led. exists q, r, te. split; auto.
  - rewrite Bd, <- Ln1. auto.
  - split; [rewrite Vl, <- Bl; reflexivity|]. destruct (opens_cut _ _ _ Oh') as (_ & _ & _ & _ & _ & _ & (v & x1 & Pr)). unfold ngx_text in Pr. rewrite prun_text in Pr; [congruence|pose proof (no_code _ Ok); lia|exact (no_why _ Ok)].
  - exists (zw ++ z3), rest. rewrite <- Ct, Wt. unfold content at 1. rewrite skipn_less by lia. f_equal. rewrite Bl. unfold content. rewrite skipn_less by lia. rewrite firstn_app, firstn_all2 by (rewrite length_skipn; lia). rewrite length_skipn. replace (n1 - _) with 0 by lia. symmetry. apply app_nil_r.
Qed.
End GEN.
