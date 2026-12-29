(** * IV1004, IV1007 (file DeltaSeen): the facts are read from the programs,
      and nothing that the programs did is left out

    [Seen h M k f]: the fact [f] read from the state of HAProxy, nginx and
    the client at the moment [k], and from the history where HAProxy decided.
    - [seen_is]: it is [DeltaFact.FactAt] of every joint execution of the
      history, so the meaning of the facts is that of the events of HF-X;
    - [seen_laid]: they lie in the order of [DeltaLaid.Laid].  The joint
      execution is found, the caller does not give one.

    Completeness (IV1007), each from a state of a program:
    [octet_seen] an octet on a line; [took_seen], [read_seen] a message that
    was read; [gave_seen], [wrote_seen] one that was written, and what it was
    made from; [fwd_seen] one that was forwarded; [way_seen] a response that
    is being passed on; [asked_seen] the request of a response.

    Nothing of a security definition is named here.  No axiom. *)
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
From IVDelta Require Import DeltaJoint DeltaFlowJoint.
From IVDelta Require Import DeltaFact.
From FvHttp Require HFExpect.
From IVDelta Require Import DeltaLaid.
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

Variable hr : hrule.
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation TStep := (tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation Env2 := (Env2 K cap B qs [] cx).
Local Abbreviation later := (later K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp).
Local Abbreviation PRun := (plrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation PStp := (pstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation usteps := (under_steps K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation FRun := (frun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation FStep := (fstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation hp t := (p_of K (h_s K (t_e K t))).
Local Abbreviation wrote t := (evs (l_W (h_l K (t_e K t)))).
Local Abbreviation Wa := (Wrote_as K qs).
Local Abbreviation rqs := (asks_of qs).
Local Abbreviation str := (str K).
Local Abbreviation at_t s := (pl_t K (st_p K s)).
Local Abbreviation wr0 t := (length (p_out (hp t))).

Local Abbreviation nR t := (length (l_R (h_l K (t_e K t)))).
Local Abbreviation nx t := (h_n K (t_e K t)).
Local Abbreviation lr t := (l_R (h_l K (t_e K t))).
Local Abbreviation lw t := (l_W (h_l K (t_e K t))).
Local Abbreviation plus := (plus K).
Local Abbreviation wait_on := (wait_on K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs [] cx rp).
Local Abbreviation USide := (USide K qs cd su).
Local Abbreviation UFol := (UFol K qs).
Local Abbreviation Flow := (Flow K B qs ck sd hr).
Local Abbreviation SFol := (SFol K B qs).
Local Abbreviation FShown := (FShown K ck sd hr).
Local Abbreviation marks_of := (marks_of K).
Local Abbreviation begun := (begun K).

Local Abbreviation SDom := (SDom K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs cx rp).
Local Abbreviation SJRel := (SJRel K B qs ck cd sd su hr).
Local Abbreviation Decided := (Decided K).
Local Abbreviation sources := (sources K).
Local Abbreviation taken := (taken K).
Local Abbreviation fcount := (fcount K B).
Local Abbreviation wrote' t := (evs (l_W (h_l K (t_e K t)))).
Local Abbreviation made := (made K).
Local Abbreviation text s := (text K s).
(** ** The facts of a history, with no execution chosen (IV1004)

    [Seen h M k f] is [DeltaFact.FactAt] with every part read from the
    states of the two programs and of the client at the moment [k]
    ([down_state], [up_state], [going_state]), and from the history where
    HAProxy decided ([Decided]).  No joint execution of HF-X is in it, and
    nothing that a verdict could depend on. *)
Inductive Seen (h : nat -> str) (M k : nat) : ifact -> Prop :=
| SE_view c f : ViewFact c (match c with Front => down_state K B qs (h k) | Back => up_state K qs (h k) end) f -> Seen h M k f
| SE_going g : going_state K (h k) = Some g -> Seen h M k (FGoing g)
| SE_from p c : Decided h M p c -> ca_made c <= k -> Seen h M k (FFrom p (ca_src c) (ca_read c) (ca_made c))
| SE_fwd i j : HccWhose.Forwarded K qs (gof K (t_e K (at_t (h k)))) (t_n K (at_t (h k))) i j -> Seen h M k (FFwd i j)
| SE_framed c : st_c K (h k) = Some c -> Seen h M k (FFramed (nR (at_t (h k))) (now_up (hp (at_t (h k)))) (p_pos (hp (at_t (h k)))) (oh_len (cu_h c)) (oh_bound (cu_h c)) (cu_k c))
| SE_stop w : stop_of (st_fate K (h k)) = Some w -> Seen h M k (FStop w).
Theorem seen_is h M J k f : SDom h M -> SJRel h M J -> k <= M -> Seen h M k f <-> FactAt K qs h J k f.
Proof.
  intros D A L. assert (Ed : down_view J k = down_state K B qs (h k)) by (eapply down_view_is; eassumption). assert (Eu : up_view J k = up_state K qs (h k)) by (eapply up_view_is; eassumption). assert (Eg : going_view J k = going_state K (h k)) by (eapply going_view_is; eassumption).
  split.
  - intros [c g V0|g G|p c Dc Lc|i j F|c Ec|w Ew].
    + apply (FA_view _ _ _ _ _ c). destruct c; [rewrite Ed|rewrite Eu]; exact V0.
    + apply FA_going. rewrite Eg. exact G.
    + apply FA_from; [|exact Lc]. pose proof Dc as (B1 & Lm & _). assert (So : (exists y, sources (h M) = sources (h (ca_made c)) ++ y) /\ taken (h (ca_made c)) <= taken (h M)) by (eapply src_on; [exact D|lia]). destruct So as ((y & Ey) & _).
      assert (Lp : p < length (sj_causes J)) by (rewrite (sr_all _ _ _ _ _ _ _ _ _ _ _ A), Ey, length_app; pose proof (nth_lt _ _ _ B1); lia). destruct (nth_some _ _ Lp) as (c' & Ec'). pose proof (sr_cause _ _ _ _ _ _ _ _ _ _ _ A p c' Ec') as Dc'.
      assert (Q : c = c') by (eapply decided_one; eassumption). rewrite Q. exact Ec'.
    + apply FA_fwd. exact F.
    + apply FA_framed. exact Ec.
    + apply FA_stop. exact Ew.
  - intros [c g V0|g G|p c Ec Lc|i j F|c Ec|w Ew].
    + apply (SE_view _ _ _ c). destruct c; [rewrite <- Ed|rewrite <- Eu]; exact V0.
    + apply SE_going. rewrite <- Eg. exact G.
    + apply SE_from; [|exact Lc]. exact (sr_cause _ _ _ _ _ _ _ _ _ _ _ A p c Ec).
    + apply SE_fwd. exact F.
    + apply SE_framed. exact Ec.
    + apply SE_stop. exact Ew.
Qed.
Definition Seen_to (h : nat -> str) (M k : nat) (f : ifact) : Prop := k <= M /\ Seen h M k f.
Lemma joint_there h M : SDom h M -> exists J, SJRel h M J.
Proof. intros D. eapply sjoint_there; eassumption. Qed.
(** They lie in the order of [Laid], for every history of the domain; the
    joint execution is found here and is not asked for. *)
Theorem seen_laid h M : SDom h M -> Laid (Seen_to h M) M.
Proof.
  intros D. destruct (joint_there h M D) as (J & A). assert (La : Laid (fun k f => k <= M /\ FactAt K qs h J k f) M) by (eapply laid; eassumption).
  refine (laid_same _ _ M _ La). intros k f. split; intros (L & X); (split; [exact L|]); apply (seen_is h M J k f D A L); exact X.
Qed.
(** ** Nothing of what the programs did is left out (IV1007)

    Each statement begins at a state of a program, and not at a fact: an
    octet that is on a line; a message that a program has read, written or
    forwarded; a response that it is passing on.  Each gives the fact. *)
Lemma cause_seen h M J k p m : SDom h M -> SJRel h M J -> k <= M -> nth_error (sources (h k)) p = Some (Some m) -> exists rd md, Seen h M k (FFrom p m rd md).
Proof.
  intros D A L E. assert (So : forall i j, i <= j -> j <= M -> (exists y, sources (h j) = sources (h i) ++ y) /\ taken (h i) <= taken (h j)) by (intros i j Lij Lj; eapply src_on; [exact D|lia]).
  destruct (So k M L (le_n _)) as ((y & Ey) & _). assert (Lp : p < length (sj_causes J)) by (rewrite (sr_all _ _ _ _ _ _ _ _ _ _ _ A), Ey, length_app; pose proof (nth_lt _ _ _ E); lia).
  destruct (nth_some _ _ Lp) as (ca & Ec). pose proof (sr_cause _ _ _ _ _ _ _ _ _ _ _ A p ca Ec) as Dc. pose proof Dc as (B1 & Lm & (_ & F2) & _).
  assert (Lc : ca_made ca <= k) by (destruct (Nat.le_gt_cases (ca_made ca) k) as [Q|Q]; [exact Q|exfalso; specialize (F2 k Q); cbn beta in F2; pose proof (nth_lt _ _ _ E); lia]).
  destruct (So _ _ Lc L) as ((z & Ez) & _). rewrite Ez, nth_error_app1 in E by exact (nth_lt _ _ _ B1). rewrite B1 in E. injection E as <-. eexists _, _. apply SE_from; [exact Dc|exact Lc].
Qed.
(** Each message that HAProxy has made for nginx is one that was forwarded
    for a request; there is none that it made of its own. *)
Theorem fwd_seen h M k j o : SDom h M -> k <= M -> nth_error (otexts K qs (at_t (h k))) j = Some o -> exists i, Seen h M k (FFwd i j).
Proof.
  intros D L E. assert (Dl : FRun (h k) /\ Env2 (at_t (h k))) by (split; [eapply sdom_run|eapply sdom_env]; eassumption). destruct Dl as (R & E0). assert (Rn : TRun (at_t (h k))) by (eapply forgets_run; eapply RplyStream.under; exact R). set (t := at_t (h k)) in *.
  assert (Rr : egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 (t_e K t)) by (eapply t_run; exact Rn). pose proof (e2_env _ _ _ _ _ _ _ E0) as Ev.
  pose proof (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp _ Rn) as Nl. destruct (owned _ _ _ _ _ _ _ _ Nl) as (Pp & _).
  destruct (en_scene _ _ _ _ _ _ _ Ev) as [S1 S2 S3 S4 S5 S6 S7 S8 S9]. assert (Wr : exists z, had K B (h_s K (t_e K t)) ++ z = xs (map ser qs) ++ xs []) by (eapply t_wr; eassumption). destruct Wr as (z & Wr).
  assert (Sl : slog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) (h_s K (t_e K t)) (h_l K (t_e K t))) by (eapply t_slog; eassumption).
  destruct (wire_texts K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 Sl Wr S4 S5 S6 _ Nl S7) as (aa' & _ & _ & Each).
  unfold otexts, HccWhose.msgs in E. rewrite nth_error_map in E. match type of E with option_map _ ?x = _ => destruct x as [g|] eqn:Eg; [|discriminate E] end.
  destruct (Each _ _ Eg) as (i & q & o' & a' & Ei & Eq & Eo & _ & [Co (c0 & Ro) Me0 _]). pose proof (pt_msgs _ _ _ _ _ _ Pp _ _ Eg) as (i' & Ei' & (w0 & Ew & So)). rewrite Ei in Ei'. injection Ei' as <-.
  exists i. apply SE_fwd. split; [exact Ei|]. destruct g as (p1 & h1). exists q, (p1, h1), a'. split; [exact Eq|]. split; [exact Eg|]. split; [exists w0; auto|]. split; [exact Co|]. split; [exact Me0|]. exists o', c0. split; [exact Eo|exact Ro].
Qed.
Definition line_out (c : conn) (w : dir) (s : str) : bytes :=
  match w, c with ToServer, Front => h_c K (t_e K (at_t s)) | ToServer, Back => sent_of K (h_s K (t_e K (at_t s))) | ToClient, Front => firstn (st_out K s) (text s) | ToClient, Back => i_wire (x_i (nx (at_t s))) end.
Lemma sent_seen h M k c w : Seen h M k (FSent c w (line_out c w (h k))).
Proof. apply (SE_view _ _ _ c). destruct c, w; first [exact (VF_rsp _ _)|exact (VF_ask _ _)]. Qed.
Theorem octet_seen h M k c w x : SDom h M -> k <= M -> x < length (line_out c w (h k)) ->
    match w with
    | ToServer => exists i a n, Seen h M k (FPut c i a n) /\ a <= x < a + n
    | ToClient => (exists p i a t fin, Seen h M k (FGave c p i a t fin) /\ a <= x < a + length t) \/ exists g, c = Front /\ Seen h M k (FGoing g) /\ go_at g <= x < go_at g + length (go_text g)
    end.
Proof.
  intros D L Lx. destruct (joint_there h M D) as (J & A). assert (Z : FactAt K qs h J k (FSent c w (line_out c w (h k)))) by (apply (seen_is h M J k _ D A L); apply sent_seen).
  assert (X : match w with
    | ToServer => exists i a n, FactAt K qs h J k (FPut c i a n) /\ a <= x < a + n
    | ToClient => (exists p i a t fin, FactAt K qs h J k (FGave c p i a t fin) /\ a <= x < a + length t) \/ exists g, c = Front /\ FactAt K qs h J k (FGoing g) /\ go_at g <= x < go_at g + length (go_text g)
    end) by (eapply all_told; [..|exact D|exact A|exact L|exact Z|exact Lx]; eassumption).
  destruct w.
  - destruct X as [(p & i & a & t & fin & G & R)|(g & E & G & R)]; [left; exists p, i, a, t, fin|right; exists g; split; [exact E|]]; (split; [apply (seen_is h M J k _ D A L); exact G|exact R]).
  - destruct X as (i & a & n & P & R). exists i, a, n. split; [apply (seen_is h M J k _ D A L); exact P|exact R].
Qed.
(** HAProxy has [done_count] requests of the client read whole, nginx has a
    request object for each that it read. *)
Theorem took_seen h M k i : (i < u_done (down_count K B (at_t (h k))) -> exists a e, Seen h M k (FTook Front i a e)) /\ (i < length (j_lives (x_j (nx (at_t (h k))))) -> exists a e, Seen h M k (FTook Back i a e)).
Proof. split; intros Li; eexists _, _; [apply (SE_view _ _ _ Front)|apply (SE_view _ _ _ Back)]; apply VF_took; exact (took_in _ _ _ Li). Qed.
Lemma read_nth l n p x : p < n -> nth_error l p = Some x -> nth_error (read_ l n) p = Some (fst (fst x), (at_us (txs l) p, at_us (txs l) (S p)), snd (fst x)).
Proof. intros L E. unfold read_. rewrite nth_error_map, (num_nth (firstn n l) p x); [reflexivity|]. rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) L). exact E. Qed.
(** Each response that the client has in its log, and each that HAProxy has
    in its own. *)
Theorem read_seen h M k p : SDom h M -> k <= M ->
  (p < length (c_log (t_k K (at_t (h k)))) -> exists i a e fin, Seen h M k (FRead Front p i a e fin)) /\ (p < nR (at_t (h k)) -> exists i a e fin, Seen h M k (FRead Back p i a e fin)).
Proof.
  intros D L. destruct (joint_there h M D) as (J & A). assert (Dl : FRun (h k) /\ Env2 (at_t (h k))) by (split; [eapply sdom_run|eapply sdom_env]; eassumption). destruct Dl as (R & E0). assert (Rt : TRun (at_t (h k))) by (eapply forgets_run; eapply RplyStream.under; exact R). split; intros Lp.
  - assert (X : length (c_log (t_k K (at_t (h k)))) <= made (h k) /\ at_us (txs (out_items K (h k))) (length (c_log (t_k K (at_t (h k))))) <= st_got K (h k)) by (eapply down_got; eassumption). destruct X as (X & _).
    assert (Lo : p < length (out_items K (h k))) by (pose proof (made_low K (h k)); lia). destruct (nth_some _ _ Lo) as (x & Ex). eexists _, _, _, _. apply (SE_view _ _ _ Front). apply VF_read. exact (read_nth _ _ _ _ Lp Ex).
  - destruct (sr_up _ _ _ _ _ _ _ _ _ _ _ A k L) as (ps & eu & Ls & _). assert (Fu : DeltaDuo.Fits ps head_size eu (up_count K qs (at_t (h k)))) by (eapply fits_t; [..|exact Rt|exact E0|exact Ls]; eassumption). destruct Fu as [_ _ _ _ _ _ (_ & F1)]. cbn [up_count u_rd u_gen] in F1.
    assert (Lo : p < length (up_items K (at_t (h k)))) by (unfold up_items; rewrite length_map; lia). destruct (nth_some _ _ Lo) as (x & Ex). eexists _, _, _, _. apply (SE_view _ _ _ Back). apply VF_read. exact (read_nth _ _ _ _ Lp Ex).
Qed.
(** Each response that nginx made. *)
Theorem gave_seen h M k p te : nth_error (x_e (nx (at_t (h k)))) p = Some te -> exists a, Seen h M k (FGave Back p (t_no te) a (t_txt te) (t_fin te)).
Proof. intros E. eexists. apply (SE_view _ _ _ Back). apply VF_gave. unfold up_state. cbn [v_gave]. assert (Ex : nth_error (up_items K (at_t (h k))) p = Some (t_no te, t_fin te, t_txt te)) by exact (map_nth_error _ _ _ E). exact (gave_nth _ _ _ _ (nth_lt _ _ _ Ex) Ex). Qed.
(** Each response that HAProxy wrote whole and of which the first octet
    could be sent; and that from which nginx's response it was made. *)
Theorem wrote_seen h M k p x o : SDom h M -> k <= M -> nth_error (lw (at_t (h k))) p = Some (x, o) -> p < made (h k) ->
  (exists a t, Seen h M k (FGave Front p (ev_no x) a t (ev_fin x))) /\ forall m, o = Some m -> exists rd md, Seen h M k (FFrom p m rd md).
Proof.
  intros D L E Lp. split.
  - assert (Ex : nth_error (out_items K (h k)) p = Some (ev_no x, ev_fin x, at_place (p_out (hp (at_t (h k)))) (ev_at x))) by (unfold out_items, evs; rewrite map_map; exact (map_nth_error _ _ _ E)).
    eexists _, _. apply (SE_view _ _ _ Front). apply VF_gave. unfold down_state. cbn [v_gave]. refine (gave_nth (out_items K (h k) ++ last_item K (h k)) _ p _ _ (nth_old _ _ _ _ Ex)). lia.
  - intros m ->. destruct (joint_there h M D) as (J & A). assert (S0 : nth_error (sources (h k)) p = Some (Some m)) by (unfold DeltaFlowJoint.sources; rewrite nth_error_app1 by (rewrite length_map; exact (nth_lt _ _ _ E)); exact (map_nth_error snd _ _ E)).
    exact (cause_seen h M J k p m D A L S0).
Qed.
(** The response that HAProxy is passing on: what it has read of it, what it
    gave of it, and from where. *)
Theorem way_seen h M k c : SDom h M -> k <= M -> st_c K (h k) = Some c ->
  (exists m j a l b, Seen h M k (FFramed m j a l b (cu_k c)) /\ exists rd md, Seen h M k (FFrom (length (lw (at_t (h k)))) m rd md)) /\
  (begun (h k) = true -> (exists g, Seen h M k (FGoing g) /\ go_nth g = made (h k) /\ go_text g = the_part K (st_p K (h k)) c) \/ exists i a, Seen h M k (FGave Front (made (h k)) i a (the_part K (st_p K (h k)) c) true)).
Proof.
  intros D L Ec. destruct (joint_there h M D) as (J & A). split.
  - eexists _, _, _, _, _. split; [apply SE_framed; exact Ec|]. apply (cause_seen h M J k _ _ D A L). unfold DeltaFlowJoint.sources. rewrite Ec, nth_error_app2, length_map, Nat.sub_diag by (rewrite length_map; apply le_n). reflexivity.
  - intros Bg. destruct (dropped K (h k)) eqn:Dr; [right|left].
    + assert (Dl : FRun (h k) /\ Env2 (at_t (h k))) by (split; [eapply sdom_run|eapply sdom_env]; eassumption). destruct Dl as (R & E0). assert (Md : made (h k) = length (out_items K (h k))) by (eapply begun_made; eassumption).
      eexists _, _. apply (SE_view _ _ _ Front). apply VF_gave. unfold down_state. cbn [v_gave]. rewrite Dr. refine (gave_nth (out_items K (h k) ++ last_item K (h k)) _ _ (no_of K (h k), true, the_part K (st_p K (h k)) c) _ _); [lia|]. rewrite Md, nth_error_app2, Nat.sub_diag by apply le_n. unfold last_item. rewrite Ec. reflexivity.
    + eexists. split; [apply SE_going; unfold going_state; rewrite Ec, Bg, Dr; reflexivity|]. split; reflexivity.
Qed.
(** Whose response it is: the request with that number is the first, or the
    one before it was read whole. *)
Definition Asked_of (h : nat -> str) (M k : nat) (c : conn) (i : nat) : Prop := i = 0 \/ exists j a e, i = S j /\ Seen h M k (FTook c j a e).
Theorem asked_seen h M k c : SDom h M -> k <= M ->
  (forall p i a t fin, Seen h M k (FGave c p i a t fin) -> Asked_of h M k c i) /\ (forall g, Seen h M k (FGoing g) -> Asked_of h M k Front (go_no g)).
Proof.
  intros D L. destruct (joint_there h M D) as (J & A). split.
  - intros p i a t fin F. apply (seen_is h M J k _ D A L) in F. assert (X : Asked_by K qs h J k c i) by (eapply gave_asked; eassumption). destruct X as [X|(j & a0 & e & E & X)]; [left; exact X|right]. exists j, a0, e. split; [exact E|]. apply (seen_is h M J k _ D A L). exact X.
  - intros g F. apply (seen_is h M J k _ D A L) in F. assert (X : Asked_by K qs h J k Front (go_no g)) by (eapply going_asked; eassumption). destruct X as [X|(j & a0 & e & E & X)]; [left; exact X|right]. exists j, a0, e. split; [exact E|]. apply (seen_is h M J k _ D A L). exact X.
Qed.
Theorem http_seen h M k c : Seen h M k (FHttp c).
Proof. apply (SE_view _ _ _ c). apply VF_http. destruct c; reflexivity. Qed.
Lemma sent_grows h M k c w z : SDom h M -> k <= M -> Seen h M k (FSent c w z) -> length z <= length (line_out c w (h M)).
Proof.
  intros D L Z. destruct (joint_there h M D) as (J & A). apply (seen_is h M J k _ D A L) in Z. destruct (sent_on K cap qs h J k M c w z L Z) as (z' & Z' & Lz). assert (Q : z' = line_out c w (h M)); [|rewrite <- Q; exact Lz].
  assert (X : z' = match w, c with ToServer, Front => h_c K (t_e K (at_t (h M))) | ToServer, Back => sent_of K (h_s K (t_e K (at_t (h M)))) | ToClient, Front => firstn (st_out K (h M)) (text (h M)) | ToClient, Back => i_wire (x_i (nx (at_t (h M)))) end) by (eapply sent_is; [..|exact D|exact A|apply le_n|exact Z']; eassumption). exact X.
Qed.
Lemma put_text h M k j a n : Seen h M k (FPut Back j a n) -> exists o, nth_error (otexts K qs (at_t (h k))) j = Some o.
Proof. intros F. inversion F as [c0 f Vf| | | | |]; subst. inversion Vf as [| | | |i0 a0 n0 I| | | | | |]; subst. cbn [up_state v_put] in I. apply put_from in I as (u & Eu & _). eauto. Qed.
End GEN.
