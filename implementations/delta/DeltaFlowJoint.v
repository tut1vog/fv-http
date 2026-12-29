(** * IV982 and IV986 to IV988 (file DeltaFlowJoint): one execution of both
      connections for a given streaming history

    [h 0], ..., [h M] is a given history of [RplyStream.fstep].

    - [SDom]: the domain.  The history starts with no response under way
      ([sd_start]); the domain of IV-X holds there and is not left by a step
      ([sd_env], [sd_wait]); and each step is one that HF-X can say
      ([SFol], [UFol]).  What a state holds is then the consequence
      ([sdom_env]).
    - [SJRel h M J]: the parts of [J] up to each moment [k] are executions
      for the state [h k], the one to the client by [DeltaFlow.Flow]
      (HF-X.G), the one to nginx by [DeltaSent.USide] (HF-X); and each step
      generates what [marks_of] says of it.  [sj_causes]: for each response
      the message of nginx that it is made from, the moment HAProxy took
      that up and the moment it decided on the response ([Decided]).
    - [sjoint_there], [sjoint_on], [sjoint_fork]: each history in the domain
      has a joint execution, each of them goes on with each longer history,
      and two futures share it.  [exec_kept]: the events and the rules of
      reading that were there stay.
    - [exec_runs], [sjoint_shows], [marks_upto], [way_open]: what it is, what
      was sent, seen and generated, and that a response on its way is open.
    - [unseen_step], [done_unseen], [lost_unseen], [flow_count]: what the
      execution has while the response on its way is not begun there; it may
      be done, or lost, before it is.  [way_lost]: a client that is lost is
      not a response cut short.
    - [octet_step]: in the given history exactly one step made each octet of
      the output.  [sent_after]: it is before the step that sent it.
    - [decision_moment]: at the moment of the decision the message was read,
      or its head was at the front and was checked.  [way_fixed]: what was
      decided then does not change while the response is under way.

    Not here: that a step of a run is always in the domain; that HAProxy's
    own rules of reading are those of the executions (they are in [h] and
    not in [J]); any verdict on what was decided.  No axiom. *)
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
From IVDelta Require Import DeltaJoint.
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

(** ** The connection to nginx under a step that passes a response on
    HAProxy reads the response whole there, in some steps of the smaller run
    and with nothing from nginx in them. *)
Lemma u_whole p p' l : PRun p -> PRun p' -> wait_on (pl_t K p) (pl_t K p') -> Env2 (pl_t K p) -> Env2 (pl_t K p') -> nx (pl_t K p') = nx (pl_t K p) -> p_in (hp (pl_t K p')) = p_in (hp (pl_t K p)) -> pl_eof K p' = pl_eof K p ->
  USide p l -> UFol p p' -> exists l', USide p' (l ++ l').
Proof.
  intros R R' W E E' En Ei Ee (ps & es & Ls & A) [St [F1 F2 F3] F4]. unfold DeltaSent.USide. rewrite En, Ee. pose proof (forgets_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as Rt. pose proof (forgets_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R') as Rt'.
  assert (X : exists p2 e2, Lists K qs (pl_t K p') (ps ++ p2) (es ++ e2)) by (eapply lists_on; [..|exact Rt|exact E|exact W|exact St|exact Ls]; eassumption). destruct X as (p2 & e2 & Ls').
  assert (F : DeltaDuo.Fits ps head_size es (up_count K qs (pl_t K p))) by (eapply fits_t; [..|exact Rt|exact E|exact Ls]; eassumption). assert (F' : DeltaDuo.Fits (ps ++ p2) head_size (es ++ e2) (up_count K qs (pl_t K p'))) by (eapply fits_t; [..|exact Rt'|exact E'|exact Ls']; eassumption).
  pose proof (side_more cd su ps head_size es p2 e2 _ _ l _ A) as A'. pose proof (DeltaDuo.fits_more head_size ps p2 es e2 _ F) as Fm.
  assert (Gr : let n := up_count K qs (pl_t K p) in let n' := up_count K qs (pl_t K p') in u_sent n <= u_sent n' /\ u_in n <= u_in n' /\ u_gen n <= u_gen n' /\ u_wr n <= u_wr n' /\ u_ar n <= u_ar n' /\ u_rd n <= u_rd n' /\
    Onward (u_done n) (u_body n) (u_at n) (u_done n') (u_body n') (u_at n') /\ exists X, x_e (nx (pl_t K p')) = x_e (nx (pl_t K p)) ++ X) by (eapply DeltaUp.goes_on; [..|exact Rt|exact E|exact W|exact St]; eassumption).
  destruct Gr as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & _). cbv zeta in *.
  assert (S1 : DeltaDuo.Says (ps ++ p2) (es ++ e2)) by (eapply says_t; [..|exact Rt'|exact E'|exact Ls']; eassumption). assert (S0 : Asks su (ps ++ p2) head_size) by (eapply asks_t; eassumption).
  destruct (side_on cd su (ps ++ p2) head_size (es ++ e2) P1 P2 Lv S0 S1 _ _ l _ (up_count K qs (pl_t K p')) A' Fm F') as (l' & X); [|exists l', (ps ++ p2), (es ++ e2); split; [exact Ls'|exact X]].
  pose proof (proj2 (ft_rd _ _ _ _ F)) as Lr. cbn [up_count u_rd u_gen] in Lr. pose proof (DeltaUp.es_len K qs (pl_t K p) ps es Ls) as Le.
  assert (Qu : DeltaDuo.shut (es ++ e2) (u_rd (up_count K qs (pl_t K p))) = true -> u_sent (up_count K qs (pl_t K p')) = u_sent (up_count K qs (pl_t K p))).
  { intros H. cbn [up_count u_rd] in H. rewrite shut_app in H by lia. apply F2. eapply shut_ended; eassumption. }
  destruct (closed_n (nx (pl_t K p))); cbn [Next].
  - split; auto; cbn [up_count u_done u_body u_gen u_wr]; rewrite ?En; auto.
    + unfold nj. rewrite !En. auto.
    + intros Q. cbn [up_count u_ar]. rewrite Ei. reflexivity.
    + intros Q. destruct (F4 Q) as [X|(j & L1 & L2)]; [left; exact X|right]. exists j. rewrite !(u_is K qs _ _ _ Ls'). auto.
  - split; auto; cbn [up_count u_gen u_rd u_done u_body u_sent] in *.
    + intros H. rewrite shut_app in H by lia. apply F1. eapply shut_ended; [..|exact Ls|apply le_n|exact H]; eassumption.
    + intros it L Ek Fi Ln. rewrite En in L. lia.
Qed.
Theorem origin_on s s' l : FRun s -> FStep s s' -> wait_on (at_t s) (at_t s') -> Env2 (at_t s) -> USide (st_p K s) l -> UFol (st_p K s) (st_p K s') -> exists l', USide (st_p K s') (l ++ l').
Proof.
  intros R S W E U F. assert (R' : FRun s') by (eapply SRS; eassumption). assert (Rp : PRun (st_p K s)) by (eapply RplyStream.under; exact R). assert (Rp' : PRun (st_p K s')) by (eapply RplyStream.under; exact R').
  assert (E' : Env2 (at_t s')) by (assert (X : TRun (at_t s') /\ Env2 (at_t s')) by (eapply wait_run; [|exact E|exact W]; eapply forgets_run; exact Rp); exact (proj2 X)).
  assert (One : PStp (st_p K s) (st_p K s') -> exists l', USide (st_p K s') (l ++ l')) by (intros S1; eapply u_step; [..|exact Rp|exact S1|exact E|exact E'|exact U|exact F]; eassumption).
  destruct S as [p p' S|p a m h Rd Oh Lh Wh Sh Ch|p c out gt k Lk Fk Lu|p p' c out gt f sh ce S U0 Lo Lg Sh|p c out gt n p' Bd Ck Cp Sh Ch|p c out gt n Bd Lk Ef Ll|p c out gt Bd Ef Ll|p c out gt f Nf|p Sh|p c out gt f z Lz Nf|p o out gt f sh z Hf Lz|p c out gt f Hf Lz|p o out f Nf];
    try (exists []; rewrite app_nil_r; exact U); try (apply One; exact S).
  destruct Cp as [_ _ _ _ _ _ _ (C1 & C2 & C3 & _)]. cbn [Whole st_p] in *. eapply u_whole; [..|exact Rp|exact Rp'|exact W|exact E|exact E'|exact C1|exact C2|exact C3|exact U|exact F]; eassumption.
Qed.

(** ** What was decided, and from what (IV982, IV988)
    [sources s]: for each response that HAProxy took up, in their order, the
    message of nginx it is made from: those written whole, and the one that
    is passed on.  [taken s]: how many messages of nginx it took up. *)
Definition sources (s : str) : list (option nat) := map snd (lw (at_t s)) ++ match st_c K s with Some _ => [Some (nR (at_t s))] | None => [] end.
Definition taken (s : str) : nat := nR (at_t s) + match st_c K s with Some _ => 1 | None => 0 end.
(** The two ways to begin a response: it is written whole by a step of the
    smaller run, or its head is passed on. *)
Definition Writes_whole (s s' : str) (m : nat) : Prop := exists p p' x, s = Whole K p /\ s' = Whole K p' /\ PStp p p' /\ lw (pl_t K p') = lw (pl_t K p) ++ [(x, Some m)].
Definition Takes_up (s s' : str) : Prop := exists p a m g out gt, s = Whole K p /\ s' = Str K p (Some (Cur m g (ka_of K (pl_t K p) g) a 0)) out gt RplyStream.Runs false false /\
  Ready K (pl_t K p) a m /\ opens m (waits (hp (pl_t K p))) = Some g /\ oh_len g <= pl_up K p.
Lemma src_step s s' : FRun s -> FStep s s' -> Env2 (at_t s) -> Env2 (at_t s') ->
  sources s' = sources s /\ taken s <= taken s' \/
  (exists m, sources s' = sources s ++ [Some m] /\ taken s' = taken s /\ m < taken s /\ Writes_whole s s' m) \/
  sources s' = sources s ++ [Some (taken s)] /\ taken s' = S (taken s) /\ Takes_up s s'.
Proof.
  intros R S E E'. assert (R' : FRun s') by (eapply SRS; eassumption). assert (Rp : PRun (st_p K s)) by (eapply RplyStream.under; exact R). assert (Rp' : PRun (st_p K s')) by (eapply RplyStream.under; exact R').
  pose proof (forgets_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rp) as Rt. pose proof (forgets_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rp') as Rt'.
  assert (L : later (at_t s) (at_t s')) by (eapply usteps_later; eapply step_down; eassumption).
  destruct S as [p p' S|p a m h Rd Oh Lh Wh Sh Ch|p c out gt k Lk Fk Lu|p p' c out gt f sh ce S U0 Lo Lg Sh|p c out gt n p' Bd Ck Cp Sh Ch|p c out gt n Bd Lk Ef Ll|p c out gt Bd Ef Ll|p c out gt f Nf|p Sh|p c out gt f z Lz Nf|p o out gt f sh z Hf Lz|p c out gt f Hf Lz|p o out f Nf];
    try (left; split; [reflexivity|apply le_n]); unfold sources, taken; cbn [Whole st_p st_c] in *.
  - destruct (step_logs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S) as [(-> & X)|((El & (y & Ew)) & _)]; [left; split; [reflexivity|destruct X as [->|(e & ->)]; rewrite ?length_app; lia]|].
    right. left. assert (Ny : nth_error (lw (pl_t K p')) (length (lw (pl_t K p))) = Some y) by (rewrite Ew, nth_error_app2, Nat.sub_diag by lia; reflexivity). assert (Hy : exists x m, y = (x, Some m)) by (eapply has_src; [exact E'|exact Ny]). destruct Hy as (x & m & ->).
    assert (Lm : m < length (lr (pl_t K p'))) by (eapply src_read; [exact Rt'|exact Ny]). rewrite El in *. exists m. rewrite Ew, map_app, !app_nil_r. split; [reflexivity|]. split; [lia|]. split; [lia|]. exists p, p', x. auto.
  - right. right. rewrite app_nil_r, Nat.add_0_r. split; [reflexivity|]. split; [lia|]. exists p, a, m, h, (pl_out K p), (length (c_got (t_k K (pl_t K p)))). auto 8.
  - left. assert (En : nR (pl_t K p') = nR (pl_t K p)) by (f_equal; eapply same_reads; [exact Rp|exact S|destruct U0; assumption]). rewrite En. split; [|apply le_n]. f_equal. f_equal.
    assert (Es : wrote (pl_t K p') = wrote (pl_t K p)) by (eapply wrote_same; [..|exact Rt|exact E|exact E'|exact L|exact (ud_out _ _ _ _ U0)]; eassumption).
    destruct (step_logs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S) as [(-> & _)|((_ & (y & Ew)) & _)]; [reflexivity|]. exfalso. apply (f_equal (@length _)) in Es. unfold evs in Es. rewrite Ew, !length_map, length_app in Es. cbn [length] in Es. rewrite Nat.add_1_r in Es. exact (Nat.neq_succ_diag_l _ Es).
  - left. destruct Cp as [_ _ _ _ _ (er & C1 & _) (ew & C2 & _) _]. rewrite C1, C2, map_app, length_app, app_nil_r. split; [reflexivity|]. cbn. lia.
Qed.

(** ** A given history of the streaming run, and the domain (IV982, IV986)
    It begins where no response is on its way: at the start of the program,
    or later.  [wait_on]: the states that a step passes through in the
    smaller run are in the domain of IV-X too. *)
Record SDom (h : nat -> str) (M : nat) : Prop := mkSDom {
  sd_start : exists p, PRun p /\ h 0 = Whole K p;
  sd_steps : forall k, k < M -> FStep (h k) (h (S k));
  sd_env : Env2 (at_t (h 0));
  sd_wait : forall k, k < M -> wait_on (at_t (h k)) (at_t (h (S k)));
  sd_stays : Stays K qs (at_t (h 0));
  sd_down : forall k, k < M -> SFol (h k) (h (S k));
  sd_up : forall k, k < M -> UFol (st_p K (h k)) (st_p K (h (S k))) }.
Lemma sdom_run h M : SDom h M -> forall k, k <= M -> FRun (h k).
Proof. intros [(p & R & E0) St _ _ _ _ _]. induction k as [|k IH]; intros L; [rewrite E0; eapply whole_run; eassumption|]. eapply SRS; [apply IH; lia|apply St; lia]. Qed.
Lemma sdom_env h M : SDom h M -> forall k, k <= M -> Env2 (at_t (h k)).
Proof.
  intros D. induction k as [|k IH]; intros L; [exact (sd_env _ _ D)|]. assert (Rp : PRun (st_p K (h k))) by (eapply RplyStream.under; exact (sdom_run _ _ D k ltac:(lia))).
  assert (X : TRun (at_t (h (S k))) /\ Env2 (at_t (h (S k)))) by (eapply wait_run; [|exact (IH ltac:(lia))|exact (sd_wait _ _ D k L)]; eapply forgets_run; exact Rp). exact (proj2 X).
Qed.
Lemma sdom_front h M M' : SDom h M' -> M <= M' -> SDom h M.
Proof. intros [A B0 C0 D0 E F G] L. split; auto; intros; [apply B0|apply D0|apply F|apply G]; lia. Qed.
Definition Same_hist (h h' : nat -> str) (M : nat) : Prop := forall k, k <= M -> h' k = h k.

Lemma src_on h M i j : SDom h M -> i <= j <= M -> (exists y, sources (h j) = sources (h i) ++ y) /\ taken (h i) <= taken (h j).
Proof.
  intros D (L & Lj). induction L as [|j L IH]; [split; [exists []; symmetry; apply app_nil_r|apply le_n]|]. destruct (IH ltac:(lia)) as ((y & Y) & T).
  destruct (src_step _ _ (sdom_run _ _ D j ltac:(lia)) (sd_steps _ _ D j ltac:(lia)) (sdom_env _ _ D j ltac:(lia)) (sdom_env _ _ D (S j) Lj)) as [(-> & T')|[(m & -> & T' & _)|(-> & T' & _)]]; rewrite Y, <- ?app_assoc; (split; [eauto|lia]).
Qed.
Lemma src_len h M i j : SDom h M -> i <= j <= M -> length (sources (h i)) <= length (sources (h j)).
Proof. intros D L. destruct (src_on h M i j D L) as ((y & ->) & _). rewrite length_app. lia. Qed.

(** The [p]-th response was decided on at the moment [ca_made c], from the
    message [ca_src c] of nginx, which was taken up first at the moment
    [ca_read c].  This one is earlier, or it is the same, and then the
    response is passed on while its message comes. *)
Definition Decided (h : nat -> str) (M p : nat) (c : cause) : Prop := nth_error (sources (h (ca_made c))) p = Some (Some (ca_src c)) /\ ca_made c <= M /\
  First (fun k => length (sources (h k))) p (ca_made c) /\ First (fun k => taken (h k)) (ca_src c) (ca_read c) /\
  (ca_read c < ca_made c \/ ca_made c = 0 /\ ca_read c = 0 \/ ca_read c = ca_made c /\ st_c K (h (ca_made c)) <> None).
Lemma decided_on h h' M M' p c : Same_hist h h' M -> M <= M' -> Decided h M p c -> Decided h' M' p c.
Proof.
  intros Sp L (A1 & A2 & (A3 & A4) & (A5 & A6) & A7). assert (Lr : ca_read c <= M) by lia. assert (X : forall i, i <= M -> h' i = h i) by exact Sp.
  unfold Decided, First. rewrite !(X (ca_made c)), (X (ca_read c)) by lia. split; [exact A1|]. split; [lia|]. split; [split; [exact A3|intros i Li; rewrite X by lia; exact (A4 i Li)]|]. split; [split; [exact A5|intros i Li; rewrite X by lia; exact (A6 i Li)]|]. exact A7.
Qed.
Theorem decided_one h M p c c' : Decided h M p c -> Decided h M p c' -> c = c'.
Proof.
  intros (A1 & _ & A3 & A4 & _) (B1 & _ & B3 & B4 & _). pose proof (DeltaJoint.first_one cap _ _ _ _ A3 B3) as E1. rewrite E1, B1 in A1. injection A1 as E2. rewrite <- E2 in A4. pose proof (DeltaJoint.first_one cap _ _ _ _ A4 B4) as E3. destruct c, c'. cbn in *. congruence.
Qed.

(** ** The two executions in parts, and the causes *)
Record sjoint := SJoint { sj_client : list (list iev); sj_origin : list (list xev); sj_causes : list cause }.
Definition part_to {A : Type} (l : list (list A)) (k : nat) : list A := concat (firstn (S k) l).
Definition SExtends (J J' : sjoint) : Prop := exists x y c, sj_client J' = sj_client J ++ x /\ sj_origin J' = sj_origin J ++ y /\ sj_causes J' = sj_causes J ++ c.
Lemma sextends_refl J : SExtends J J. Proof. exists [], [], []. rewrite !app_nil_r. auto. Qed.
Lemma sextends_trans J J1 J2 : SExtends J J1 -> SExtends J1 J2 -> SExtends J J2.
Proof. intros (x & y & c & E1 & E2 & E3) (x' & y' & c' & F1 & F2 & F3). exists (x ++ x'), (y ++ y'), (c ++ c'). rewrite F1, F2, F3, E1, E2, E3, !app_assoc. auto. Qed.
Lemma part_old {A : Type} (l x : list (list A)) k : k < length l -> part_to (l ++ x) k = part_to l k.
Proof. intros L. unfold part_to. rewrite firstn_app. replace (S k - length l) with 0 by lia. rewrite firstn_O, app_nil_r. reflexivity. Qed.
Lemma part_new {A : Type} (l : list (list A)) x k : length l = S k -> part_to (l ++ [x]) (S k) = part_to l k ++ x.
Proof. intros L. unfold part_to. rewrite !firstn_all2 by (rewrite ?length_app; cbn; lia). rewrite concat_app. cbn. rewrite app_nil_r. reflexivity. Qed.

Record SJRel (h : nat -> str) (M : nat) (J : sjoint) : Prop := mkSJRel {
  sr_len : length (sj_client J) = S M /\ length (sj_origin J) = S M;
  sr_down : forall k, k <= M -> exists x, Flow (h k) x (part_to (sj_client J) k);
  sr_up : forall k, k <= M -> USide (st_p K (h k)) (part_to (sj_origin J) k);
  sr_first : exists d, nth_error (sj_client J) 0 = Some d /\ marks d = [];
  sr_marks : forall k, k < M -> exists d, nth_error (sj_client J) (S k) = Some d /\ marks d = marks_of (h k) (h (S k));
  sr_all : length (sj_causes J) = length (sources (h M));
  sr_cause : forall p c, nth_error (sj_causes J) p = Some c -> Decided h M p c }.
Lemma sjoint_past h h' M J : Same_hist h h' M -> SJRel h M J -> SJRel h' M J.
Proof.
  intros Sp [A B0 C0 D0 D E F]. split; [exact A|intros; rewrite Sp by lia; auto|intros; rewrite Sp by lia; auto|exact D0|intros; rewrite !Sp by lia; auto|rewrite Sp by lia; exact E|]. intros p c Ec. exact (decided_on _ _ _ _ _ _ Sp (le_n _) (F p c Ec)).
Qed.
Lemma sjoint_first h : SDom h 0 -> exists J, SJRel h 0 J.
Proof.
  intros D. destruct (sd_start _ _ D) as (p & R & E0). pose proof (sd_env _ _ D) as E. pose proof (sd_stays _ _ D) as St. rewrite E0 in E, St. cbn [Whole st_p] in E, St.
  assert (Dd : exists tr, Flow (Whole K p) Idle tr /\ marks tr = []) by (eapply flow_starts; eassumption). destruct Dd as (tr & Dd & Mt). assert (Uu : exists l, USide p l) by (eapply u_starts; eassumption). destruct Uu as (l' & Uu).
  assert (H : forall q o, nth_error (sources (h 0)) q = Some o -> exists c, Decided h 0 q c).
  { intros q o Eq. pose proof Eq as Eq0. rewrite E0 in Eq. unfold sources in Eq. cbn [Whole st_p st_c] in Eq. rewrite app_nil_r, nth_error_map in Eq. match type of Eq with option_map _ ?z = _ => destruct z as [y|] eqn:Ny end; [|discriminate Eq]. assert (Hy : exists x m, y = (x, Some m)) by (eapply has_src; [exact E|exact Ny]). destruct Hy as (x & m & ->). cbn in Eq. injection Eq as <-.
    assert (Lm : m < length (lr (pl_t K p))) by (eapply src_read; [eapply forgets_run; exact R|exact Ny]). exists (Cause m 0 0). split; [exact Eq0|]. cbn [ca_made ca_src ca_read]. split; [apply le_n|]. split; [split; [exact (nth_lt _ _ _ Eq0)|intros; lia]|]. split; [|lia]. split; [|intros; lia]. rewrite E0. unfold taken. cbn [Whole st_p st_c]. lia. }
  assert (Cs : exists cs, length cs = length (sources (h 0)) /\ forall q c, nth_error cs q = Some c -> Decided h 0 q c).
  { enough (X : forall n, n <= length (sources (h 0)) -> exists cs, length cs = n /\ forall q c, nth_error cs q = Some c -> Decided h 0 q c) by exact (X _ (le_n _)).
    induction n as [|n IH]; intros L; [exists []; split; [reflexivity|intros [|q] c X; discriminate X]|]. destruct (IH ltac:(lia)) as (cs & C1 & C2). destruct (nth_some _ n L) as (y & Ey). destruct (H n y Ey) as (c0 & X0).
    exists (cs ++ [c0]). split; [rewrite length_app, C1; cbn; lia|]. intros q c Ec. destruct (nth_snoc _ _ _ _ Ec) as [X|(-> & ->)]; [exact (C2 _ _ X)|]. rewrite C1. exact X0. }
  destruct Cs as (cs & Lc & Hc). exists (SJoint [tr] [l'] cs). split; cbn [sj_client sj_origin sj_causes]; [split; reflexivity| | |exists tr; auto|intros; lia|exact Lc|exact Hc]; intros k L; assert (k = 0) as -> by lia; rewrite E0; unfold part_to; cbn; rewrite app_nil_r; [exists Idle|]; assumption.
Qed.
Lemma sjoint_step h M J : SDom h (S M) -> SJRel h M J -> exists J', SExtends J J' /\ SJRel h (S M) J'.
Proof.
  intros D [(A1 & A1') A2 A3 (d0 & Ad & Md0) Am A4 A5]. pose proof (sdom_run _ _ D M ltac:(lia)) as R. pose proof (sd_steps _ _ D M (Nat.lt_succ_diag_r M)) as S0. pose proof (sdom_env _ _ D M ltac:(lia)) as E. pose proof (sdom_env _ _ D (S M) (le_n _)) as E'.
  destruct (A2 M (le_n _)) as (x & Fl). assert (X : exists d x', Flow (h (S M)) x' (part_to (sj_client J) M ++ d) /\ marks d = marks_of (h M) (h (S M))) by (eapply flow_on; [..|exact R|exact S0|exact E|exact E'|exact (sd_down _ _ D M (Nat.lt_succ_diag_r M))|exact Fl]; eassumption). destruct X as (d & x' & X1 & Md).
  destruct (origin_on _ _ _ R S0 (sd_wait _ _ D M (Nat.lt_succ_diag_r M)) E (A3 M (le_n _)) (sd_up _ _ D M (Nat.lt_succ_diag_r M))) as (l & X2).
  assert (Cs : exists cs, length (sj_causes J ++ cs) = length (sources (h (S M))) /\ forall p c, nth_error (sj_causes J ++ cs) p = Some c -> Decided h (S M) p c).
  { assert (Old : forall p c, nth_error (sj_causes J) p = Some c -> Decided h (S M) p c) by (intros p c Ec; apply (decided_on h h M (S M)); [intros k _; reflexivity|lia|exact (A5 p c Ec)]).
    assert (New : forall m, sources (h (S M)) = sources (h M) ++ [Some m] -> m < taken (h (S M)) -> (m < taken (h M) \/ st_c K (h (S M)) <> None) -> exists cs, length (sj_causes J ++ cs) = length (sources (h (S M))) /\ forall p c, nth_error (sj_causes J ++ cs) p = Some c -> Decided h (S M) p c).
    { intros m Es Lm Wy. destruct (DeltaJoint.first_there cap (fun k => taken (h k)) m (S M) Lm) as (j & Lj & Fj). exists [Cause m j (S M)]. split; [rewrite Es, !length_app, A4; reflexivity|]. intros p c Ec. destruct (nth_snoc _ _ _ _ Ec) as [X|(-> & ->)]; [exact (Old _ _ X)|].
      unfold Decided. cbn [ca_made ca_src ca_read]. split; [rewrite Es, A4, nth_error_app2, Nat.sub_diag by lia; reflexivity|]. split; [apply le_n|]. split; [|split; [exact Fj|]].
      - split; [rewrite Es, A4, length_app; cbn; lia|]. intros i Li. rewrite A4. exact (src_len h (S M) i M D ltac:(lia)).
      - destruct (Nat.eq_dec j (S M)) as [->|N]; [|lia]. right. right. split; [reflexivity|]. destruct Wy as [Q|Q]; [|exact Q]. exfalso. pose proof (proj2 Fj M (Nat.lt_succ_diag_r M)). cbv beta in *. lia. }
    destruct (src_step _ _ R S0 E E') as [(Es & _)|[(m & Es & T & Lm & _)|(Es & T & N)]]; [exists []; rewrite app_nil_r, Es; auto|apply (New m Es); [lia|auto]|apply (New _ Es); [lia|right; destruct N as (p & a & m & g & o & y & _ & -> & _); discriminate]]. }
  destruct Cs as (cs & C1 & C2). exists (SJoint (sj_client J ++ [d]) (sj_origin J ++ [l]) (sj_causes J ++ cs)). split; [exists [d], [l], cs; auto|]. split; cbn [sj_client sj_origin sj_causes]; [rewrite !length_app, A1, A1'; cbn; lia| | |exists d0; split; [apply nth_old; exact Ad|exact Md0]| |exact C1|exact C2].
  - intros k L. destruct (Nat.eq_dec k (S M)) as [->|N]; [exists x'; rewrite part_new by exact A1; exact X1|rewrite part_old by lia; apply A2; lia].
  - intros k L. destruct (Nat.eq_dec k (S M)) as [->|N]; [rewrite part_new by exact A1'; exact X2|rewrite part_old by lia; apply A3; lia].
  - intros k L. destruct (Nat.eq_dec k M) as [->|N]; [exists d; split; [rewrite nth_error_app2, A1, Nat.sub_diag by lia; reflexivity|exact Md]|]. destruct (Am k ltac:(lia)) as (d2 & Q & Q'). exists d2. split; [apply nth_old; exact Q|exact Q'].
Qed.
(** Each joint execution goes on with each longer history (IV987). *)
Theorem sjoint_on h M J h' M' : SJRel h M J -> SDom h' M' -> Same_hist h h' M -> M <= M' -> exists J', SExtends J J' /\ SJRel h' M' J'.
Proof.
  intros A D Sp L. apply (sjoint_past _ _ _ _ Sp) in A. clear Sp. induction L as [|M' L IH]; [exists J; split; [apply sextends_refl|exact A]|].
  destruct (IH (sdom_front _ _ _ D (Nat.le_succ_diag_r M'))) as (J1 & X1 & A1). destruct (sjoint_step h' M' J1 D A1) as (J2 & X2 & A2). exists J2. split; [exact (sextends_trans _ _ _ X1 X2)|exact A2].
Qed.
(** Each history of the domain has one (IV986). *)
Theorem sjoint_there h M : SDom h M -> exists J, SJRel h M J.
Proof.
  intros D. destruct (sjoint_first h (sdom_front _ _ _ D (Nat.le_0_l M))) as (J & A). destruct (sjoint_on h 0 J h M A D (fun k _ => eq_refl) (Nat.le_0_l M)) as (J' & _ & A'). eauto.
Qed.
Corollary sjoint_fork h M J h1 M1 h2 M2 : SJRel h M J -> SDom h1 M1 -> Same_hist h h1 M -> M <= M1 -> SDom h2 M2 -> Same_hist h h2 M -> M <= M2 ->
  exists J1 J2, SExtends J J1 /\ SExtends J J2 /\ SJRel h1 M1 J1 /\ SJRel h2 M2 J2.
Proof. intros A D1 S1 L1 D2 S2 L2. destruct (sjoint_on _ _ _ _ _ A D1 S1 L1) as (J1 & X1 & Y1), (sjoint_on _ _ _ _ _ A D2 S2 L2) as (J2 & X2 & Y2). eauto 7. Qed.

(** One step more. *)
Lemma sdom_snoc h M s : SDom h M -> FStep (h M) s -> wait_on (at_t (h M)) (at_t s) -> SFol (h M) s -> UFol (st_p K (h M)) (st_p K s) ->
  SDom (DeltaPast.upto h M s) (S M) /\ Same_hist h (DeltaPast.upto h M s) M /\ DeltaPast.upto h M s (S M) = s.
Proof.
  intros [A B0 C0 D0 E F G] S1 S2 S3 S4. assert (I : forall k, k <= M -> DeltaPast.upto h M s k = h k) by (intros; apply DeltaPast.upto_in; lia). pose proof (DeltaPast.upto_out h M s) as O. split; [|split; [exact I|exact O]].
  split; [rewrite I by lia; exact A| |rewrite I by lia; exact C0| |rewrite I by lia; exact E| |]; intros k L; (destruct (Nat.eq_dec k M) as [->|N]; [rewrite O, I by lia; assumption|rewrite !I by lia]); [apply B0|apply D0|apply F|apply G]; lia.
Qed.
(** The parts up to a moment are a joint execution of the history up to
    there. *)
Theorem sjoint_front h M J k : SJRel h M J -> SDom h M -> k <= M -> exists J0, SJRel h k J0 /\ SExtends J0 J.
Proof.
  intros [(A1 & A1') A2 A3 (d0 & Ad & Md0) Am A4 A5] D L. pose proof (src_len h M k M D ltac:(lia)) as Lwn. set (n := length (sources (h k))) in *.
  exists (SJoint (firstn (S k) (sj_client J)) (firstn (S k) (sj_origin J)) (firstn n (sj_causes J))). split; [|exists (skipn (S k) (sj_client J)), (skipn (S k) (sj_origin J)), (skipn n (sj_causes J)); cbn [sj_client sj_origin sj_causes]; rewrite !firstn_skipn; auto].
  assert (Up : forall (A : Type) (l : list (list A)) i, i <= k -> part_to (firstn (S k) l) i = part_to l i) by (intros A l i Li; unfold part_to; rewrite firstn_firstn, Nat.min_l by lia; reflexivity).
  split; cbn [sj_client sj_origin sj_causes]; [rewrite !length_firstn; lia|intros; rewrite Up by lia; apply A2; lia|intros; rewrite Up by lia; apply A3; lia|exists d0; split; [rewrite nth_error_firstn; exact Ad|exact Md0]| |rewrite length_firstn; lia|].
  - intros i Li. destruct (Am i ltac:(lia)) as (d & Q & Q'). exists d. split; [|exact Q']. rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _)) by lia. exact Q.
  - intros p c Ec. rewrite nth_error_firstn in Ec. destruct (Nat.ltb_spec p n) as [Lp|]; [|discriminate Ec]. destruct (A5 p c Ec) as (B1 & B2 & B3 & B4). split; [exact B1|]. split; [|auto].
    destruct (Nat.le_gt_cases (ca_made c) k) as [|Q]; [assumption|]. pose proof (proj2 B3 k Q) as X. cbv beta in X. lia.
Qed.
Corollary scauses_same h M J J' : SJRel h M J -> SJRel h M J' -> sj_causes J = sj_causes J'.
Proof.
  intros [_ _ _ _ _ A4 A5] [_ _ _ _ _ B4 B5]. apply nth_error_ext. intros p. destruct (nth_error (sj_causes J) p) as [c|] eqn:E, (nth_error (sj_causes J') p) as [c'|] eqn:E'; auto.
  - f_equal. exact (decided_one h M p c c' (A5 _ _ E) (B5 _ _ E')).
  - apply nth_error_None in E'. pose proof (nth_lt _ _ _ E). lia.
  - apply nth_error_None in E. pose proof (nth_lt _ _ _ E'). lia.
Qed.

(** ** What the two executions say (IV985, IV986) *)
Theorem sjoint_shows h M J k : SDom h M -> SJRel h M J -> k <= M -> FShown (h k) (part_to (sj_client J) k) /\ DeltaJoint.UShown K cd su (st_p K (h k)) (part_to (sj_origin J) k).
Proof.
  intros D A L. pose proof (sdom_run _ _ D k L) as R. pose proof (sdom_env _ _ D k L) as E. destruct (sr_down _ _ _ A k L) as (x & Fl). split; [eapply flow_shows; eassumption|].
  eapply u_shows; [..|exact (sr_up _ _ _ A k L)]; try eassumption. eapply RplyStream.under; exact R.
Qed.
(** The execution on the connection to the client, with the rules it is
    read by.  They are in it, and no step changes them (IV988). *)
Definition client_exec (J : sjoint) (k : nat) : gexec := mkGexec (ghf ck sd) hr ck sd (part_to (sj_client J) k).
Theorem exec_runs h M J k : SDom h M -> SJRel h M J -> k <= M -> exists x, GRuns (client_exec J k) x /\ SRun hr (ghf ck sd) ck sd (y_events (client_exec J k)) x.
Proof. intros D A L. destruct (sjoint_shows h M J k D A L) as ([(b & x & S1 & _) _ _ _ _] & _). exists (mkIst b x). split; [exact (proj1 S1)|exact S1]. Qed.
Lemma part_more {A : Type} (l : list (list A)) i j : i <= j -> exists y, part_to l j = part_to l i ++ y.
Proof. intros L. unfold part_to. exists (concat (skipn (S i) (firstn (S j) l))). rewrite <- concat_app. f_equal. rewrite <- (firstn_skipn (S i) (firstn (S j) l)) at 1. f_equal. rewrite firstn_firstn, Nat.min_l by lia. reflexivity. Qed.
Theorem exec_kept h M J J' i j : SJRel h M J -> SExtends J J' -> i <= M -> i <= j -> client_exec J' i = client_exec J i /\ part_to (sj_origin J') i = part_to (sj_origin J) i /\
  let E := client_exec J i in let E' := client_exec J' j in y_rules E' = y_rules E /\ y_head E' = y_head E /\ y_client E' = y_client E /\ y_server E' = y_server E /\ exists y, y_events E' = y_events E ++ y.
Proof.
  intros A (x & y & c & E1 & E2 & _) Li L. destruct (sr_len _ _ _ A) as (L1 & L2). assert (Q : part_to (sj_client J') i = part_to (sj_client J) i) by (rewrite E1; apply part_old; lia).
  split; [unfold client_exec; rewrite Q; reflexivity|]. split; [rewrite E2; apply part_old; lia|]. cbn zeta. do 4 (split; [reflexivity|]). unfold client_exec. cbn [y_events]. rewrite <- Q. apply part_more. exact L.
Qed.

(** What the execution generates, step by step (IV983, IV984). *)
Theorem marks_upto h M J k : SJRel h M J -> k <= M -> marks (part_to (sj_client J) k) = flat_map (fun i => marks_of (h i) (h (S i))) (seq 0 k).
Proof.
  intros A L. induction k as [|k IH].
  - destruct (sr_first _ _ _ A) as (d & E & Md). unfold part_to. destruct (sj_client J) as [|d' l]; [discriminate E|]. injection E as ->. cbn. rewrite app_nil_r. exact Md.
  - destruct (sr_marks _ _ _ A k L) as (d & E & Md). rewrite seq_S, flat_map_app, <- (IH ltac:(lia)). cbn [flat_map Nat.add]. rewrite app_nil_r, <- Md, <- marks_app. f_equal. unfold part_to. rewrite (next_firstn _ _ _ E), concat_app. cbn. rewrite app_nil_r. reflexivity.
Qed.
(** A response on its way whose first octet was sent is open in the
    execution, and one that is cut is given up (IV986). *)
Theorem way_open h M J k c : SDom h M -> SJRel h M J -> k <= M -> st_c K (h k) = Some c -> begun (h k) = true ->
  (st_fate K (h k) = RplyStream.Runs -> exists b op, GRuns (client_exec J k) (mkIst b (Open op)) /\ op_num op = length (finals (wrote (at_t (h k)))) /\ length (op_body op) = cu_k c) /\
  (st_fate K (h k) = RplyStream.Cut -> exists b op, GRuns (client_exec J k) (mkIst b (Stopped op)) /\ op_num op = length (finals (wrote (at_t (h k)))) /\ length (op_body op) = cu_k c).
Proof.
  intros D A L Ec Bg. pose proof (sdom_run _ _ D k L) as R. pose proof (sdom_env _ _ D k L) as E. destruct (sr_down _ _ _ A k L) as (x & es & W & Fl). rewrite Bg in Fl. destruct Fl as (c0 & q & r & te & Ec0 & Op & Fl). rewrite Ec in Ec0. injection Ec0 as <-.
  destruct Fl as [(op & U & Ob & Fa)|(Fe & _)]; [|split; intros Q; congruence].
  assert (X : (exists b, GRuns (client_exec J k) (mkIst b x)) /\ op_num op = length (finals (wrote (at_t (h k)))) /\ length (op_body op) = cu_k c).
  { split; [|split].
    - destruct U as (_ & _ & _ & _ & _ & _ & _ & u & m & _ & [T _ _ _ _]). destruct T as (b & Rn & _). exists b. exact Rn.
    - rewrite (und_no _ _ _ _ _ _ _ _ _ _ _ _ _ U). eapply fins_wrote; [..|exact (forgets_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (RplyStream.under _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R))|exact E|exact W]; eassumption.
    - rewrite Ob, length_firstn. assert (Y : cu_k c <= length (ngx_body (cu_m c) r)) by (assert (Z : cu_k c <= length (ngx_body (cu_m c) r) /\ cu_ka c = p_keep (hp (at_t (h k))) /\ the_part K (st_p K (h k)) c = head_text (cu_ka c) (cu_h c) ++ firstn (cu_k c) (ngx_body (cu_m c) r)) by (eapply opened_k; eassumption); exact (proj1 Z)). unfold bdy. lia. }
  destruct X as ((b & X) & Y). destruct Fa as [(F1 & ->)|(F1 & -> & _)]; split; intros Q; try congruence; exists b, op; auto.
Qed.

(** ** Each octet has one step that made it (IV982) *)
Local Abbreviation text s := (text K s).
Local Abbreviation Made := (Made K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation LaterS := (Later K).
Lemma hist_later h M i j : SDom h M -> i <= j <= M -> LaterS (h i) (h j).
Proof. intros D (L & Lj). induction L as [|j L IH]; [apply later_refl|]. eapply later_trans; [exact (IH ltac:(lia))|]. eapply step_later; [..|exact (sdom_run _ _ D j ltac:(lia))|exact (sd_steps _ _ D j ltac:(lia))]; eassumption. Qed.
Lemma text_grows h M i j : SDom h M -> i <= j <= M -> exists y, text (h j) = text (h i) ++ y.
Proof. intros D L. destruct (lt_text _ _ _ (hist_later h M i j D L)) as (y & E & _). eauto. Qed.
Theorem octet_step h M z o : SDom h M -> nth_error (text (h M)) z = Some o -> length (text (h 0)) <= z -> exists k, k < M /\ length (text (h k)) <= z < length (text (h (S k))) /\ Made (h k) (h (S k)) z o /\
  (forall j, S k <= j <= M -> nth_error (text (h j)) z = Some o) /\ forall k', k' < M -> length (text (h k')) <= z < length (text (h (S k'))) -> k' = k.
Proof.
  intros D Eo L0. assert (X : exists k, k < M /\ length (text (h k)) <= z < length (text (h (S k)))).
  { pose proof (nth_lt _ _ _ Eo) as Lz. clear Eo D. induction M as [|M IH]; [lia|]. destruct (Nat.le_gt_cases (length (text (h M))) z) as [Q|Q]; [exists M; split; [lia|auto]|]. destruct (IH Q) as (k & Lk & X). exists k. split; [lia|exact X]. }
  destruct X as (k & Lk & Lz). assert (St : forall j, S k <= j <= M -> nth_error (text (h j)) z = Some o).
  { intros j Lj. destruct (text_grows h M j M D ltac:(lia)) as (y & Ey). destruct (text_grows h M (S k) j D ltac:(lia)) as (y' & Ey'). rewrite Ey, nth_error_app1 in Eo; [exact Eo|]. rewrite Ey', length_app. lia. }
  exists k. split; [exact Lk|]. split; [exact Lz|]. split; [|split; [exact St|]].
  - assert (X : nth_error (text (h k)) z = Some o \/ length (text (h k)) <= z /\ Made (h k) (h (S k)) z o) by (eapply step_makes; [..|exact (sdom_run _ _ D k ltac:(lia))|exact (sd_steps _ _ D k Lk)|exact (St (S k) ltac:(lia))]; eassumption). destruct X as [X|(_ & X)]; [|exact X]. pose proof (nth_lt _ _ _ X). lia.
  - intros k' Lk' Lz'. assert (Mo : forall i j, i <= j <= M -> length (text (h i)) <= length (text (h j))) by (intros i j Lij; destruct (text_grows h M i j D Lij) as (y & ->); rewrite length_app; lia).
    destruct (Nat.lt_trichotomy k k') as [Q|[Q|Q]]; [pose proof (Mo (S k) k' ltac:(lia)); lia|auto|pose proof (Mo (S k') k ltac:(lia)); lia].
Qed.
(** An octet is sent by a later step than the one that made it. *)
Lemma sends_made s s' : FRun s -> FStep s s' -> st_out K s < st_out K s' -> text s' = text s.
Proof.
  intros R S L. destruct S as [p p' S|p a m h Rd Oh Lh Wh Sh Ch|p c out gt k Lk Fk Lu|p p' c out gt f sh ce S U0 Lo Lg Sh|p c out gt n p' Bd Ck Cp Sh Ch|p c out gt n Bd Lk Ef Ll|p c out gt Bd Ef Ll|p c out gt f Nf|p Sh|p c out gt f z Lz Nf|p o out gt f sh z Hf Lz|p c out gt f Hf Lz|p o out f Nf]; cbn [Whole st_out] in *; try lia.
  - unfold RplyStream.text, Whole. cbn [st_p st_c]. rewrite (sends_alone _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S L). reflexivity.
  - destruct Cp as [_ _ _ Eo _ _ _ _]. rewrite Eo in L. lia.
  - reflexivity.
Qed.
Theorem sent_after h M k z o : SDom h M -> k < M -> st_out K (h k) <= z < st_out K (h (S k)) -> nth_error (text (h (S k))) z = Some o -> length (text (h 0)) <= z -> exists i, i < k /\ Made (h i) (h (S i)) z o.
Proof.
  intros D Lk Lz Eo L0. pose proof (sends_made _ _ (sdom_run _ _ D k ltac:(lia)) (sd_steps _ _ D k Lk) ltac:(lia)) as Et. rewrite Et in Eo. destruct (octet_step h k z o (sdom_front _ _ _ D (Nat.lt_le_incl _ _ Lk)) Eo L0) as (i & Li & _ & X & _). eauto.
Qed.

(** ** When it was decided (IV988) *)
(** At the moment [ca_made c] HAProxy either wrote the response whole, or
    began to pass it on.  Then it had the header section, from the octets
    that had come and that it had read ([pl_up]); the rule for reading it is
    [opens], of HAProxy; and nginx had generated the message
    [ca_src c], of which HAProxy had read no more. *)
Theorem decision_moment h M p c : SDom h M -> Decided h M p c -> 0 < ca_made c -> exists k q, ca_made c = S k /\ st_p K (h k) = q /\ h k = Whole K q /\
  ((exists q' x, h (S k) = Whole K q' /\ PStp q q' /\ lw (pl_t K q') = lw (pl_t K q) ++ [(x, Some (ca_src c))] /\ p = length (lw (pl_t K q)) /\ ca_src c < nR (pl_t K q)) \/
   (exists a m g ka out gt r te rq, h (S k) = Str K q (Some (Cur m g ka a 0)) out gt RplyStream.Runs false false /\ Ready K (pl_t K q) a m /\ opens m (waits (hp (pl_t K q))) = Some g /\ oh_len g <= pl_up K q /\
      p = length (lw (pl_t K q)) /\ ca_src c = nR (pl_t K q) /\ ca_read c = ca_made c /\ Opened K B qs (pl_t K q) m g rq r te)).
Proof.
  intros D (A1 & A2 & (A3 & A4) & (A5 & A6) & A7) Pm. destruct (ca_made c) as [|k] eqn:Ek; [lia|]. pose proof (sdom_run _ _ D k ltac:(lia)) as R. pose proof (sd_steps _ _ D k A2) as S0. pose proof (sdom_env _ _ D k ltac:(lia)) as E. pose proof (sdom_env _ _ D (S k) A2) as E'.
  specialize (A4 k (Nat.lt_succ_diag_r k)). cbv beta in A3, A4, A5. exists k, (st_p K (h k)). split; [reflexivity|]. split; [reflexivity|].
  destruct (src_step _ _ R S0 E E') as [(Es & _)|[(m & Es & T & Lm & N)|(Es & T & N)]]; [rewrite Es in A3; lia| |]; rewrite Es, length_app in A3; cbn [length] in A3; assert (p = length (sources (h k))) as Ep by lia; rewrite Es, Ep, nth_error_app2, Nat.sub_diag in A1 by apply le_n; cbn in A1; injection A1 as E1.
  - destruct N as (q & q' & x & Eq & Eq' & St & El). rewrite Eq in *. cbn [Whole st_p] in *. unfold sources, taken in *. cbn [Whole st_p st_c] in *. rewrite app_nil_r, length_map in Ep. split; [reflexivity|]. left. exists q', x. rewrite <- E1. split; [exact Eq'|]. split; [exact St|]. split; [exact El|]. split; [exact Ep|]. lia.
  - destruct N as (q & a & m & g & out & gt & Eq & Eq' & Rd & Oh & Lh). rewrite Eq in *. cbn [Whole st_p] in *. unfold sources in Ep. unfold taken in E1. cbn [Whole st_p st_c] in *. rewrite app_nil_r, length_map in Ep. rewrite Nat.add_0_r in E1. split; [reflexivity|]. right.
    assert (Rq : PRun q) by (change q with (st_p K (Whole K q)); eapply RplyStream.under; exact R). pose proof (forgets_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq) as Rt.
    assert (Op : exists rq r te, Opened K B qs (pl_t K q) m g rq r te) by (eapply opened; [..|exact Rt|exact E|exact Rd|exact Oh]; eassumption). destruct Op as (rq & r & te & Op).
    exists a, m, g, (ka_of K (pl_t K q) g), out, gt, r, te, rq. split; [exact Eq'|]. split; [exact Rd|]. split; [exact Oh|]. split; [exact Lh|]. split; [exact Ep|]. split; [symmetry; exact E1|]. split; [|exact Op].
    destruct A7 as [Q|[Q|(Q & _)]]; [exfalso|lia|exact Q]. pose proof (proj2 (src_on h M (ca_read c) k D ltac:(lia))) as X. rewrite Eq in X. unfold taken in X at 2. cbn [Whole st_p st_c] in X. lia.
Qed.
(** What is on its way has its cause, that of its place; and it is the same
    for as long as it is on its way, and after. *)
Theorem way_cause h M J k c : SDom h M -> SJRel h M J -> k <= M -> st_c K (h k) = Some c -> exists ca, nth_error (sj_causes J) (length (lw (at_t (h k)))) = Some ca /\ ca_src ca = nR (at_t (h k)) /\ ca_made ca <= k.
Proof.
  intros D A L Ec. assert (E0 : nth_error (sources (h k)) (length (lw (at_t (h k)))) = Some (Some (nR (at_t (h k))))) by (unfold sources; rewrite Ec, nth_error_app2, length_map, Nat.sub_diag by (rewrite length_map; apply le_n); reflexivity).
  destruct (src_on h M k M D ltac:(lia)) as ((y & Ey) & _). pose proof (nth_lt _ _ _ E0) as Lp. assert (Lc : length (lw (at_t (h k))) < length (sj_causes J)) by (rewrite (sr_all _ _ _ A), Ey, length_app; lia). destruct (nth_some _ _ Lc) as (ca & Ea).
  exists ca. split; [exact Ea|]. destruct (sr_cause _ _ _ A _ _ Ea) as (B1 & B2 & (B3 & B4) & _). assert (Lm : ca_made ca <= k) by (destruct (Nat.le_gt_cases (ca_made ca) k) as [|Q]; [assumption|]; specialize (B4 k Q); cbv beta in B4; lia). split; [|exact Lm].
  destruct (src_on h M (ca_made ca) k D ltac:(lia)) as ((y' & Ey') & _). rewrite Ey', nth_error_app1, B1 in E0 by exact (nth_lt _ _ _ B1). injection E0 as E0. exact E0.
Qed.
Theorem way_fixed h M i c : SDom h M -> i <= M -> st_c K (h i) = Some c -> forall j, i <= j <= M -> (forall k, i <= k <= j -> st_c K (h k) <> None) -> exists c', st_c K (h j) = Some c' /\ same_src c c' /\
  p_out (hp (at_t (h j))) = p_out (hp (at_t (h i))) /\ p_pos (hp (at_t (h j))) = p_pos (hp (at_t (h i))).
Proof.
  intros D Li Ec j (L & Lj). induction L as [|j L IH]; intros N; [exists c; split; [exact Ec|]; unfold same_src; repeat split; lia|]. destruct (IH ltac:(lia) ltac:(intros; apply N; lia)) as (c1 & E1 & (S1 & S2 & S3 & S4 & S5) & U1 & U2).
  assert (X : (exists c', st_c K (h (S j)) = Some c' /\ same_src c1 c' /\ p_pos (hp (at_t (h (S j)))) = p_pos (hp (at_t (h j))) /\ p_out (hp (at_t (h (S j)))) = p_out (hp (at_t (h j)))) \/ st_c K (h (S j)) = None).
  { edestruct decided_stays as [X|X]; [exact (sdom_run _ _ D j ltac:(lia))|exact (sd_steps _ _ D j ltac:(lia))|exact E1|left; exact X|right; exact (proj1 X)]. }
  destruct X as [(c2 & E2 & (T1 & T2 & T3 & T4 & T5) & U3 & U4)|X]; [|destruct (N (S j) ltac:(lia) X)]. exists c2. split; [exact E2|]. split; [unfold same_src; repeat split; try congruence; lia|]. split; congruence.
Qed.
(** ** What was given up stays so (IV985) *)
Theorem given_up s s' : FRun s -> FStep s s' -> begun s = true -> st_fate K s <> RplyStream.Runs -> begun s' = true /\ st_fate K s' <> RplyStream.Runs /\ marks_of s s' = [] /\ text s' = text s.
Proof.
  intros R S Bg Nf. assert (Tx : text s' = text s) by (assert (X : LaterS s s') by (eapply step_later; eassumption); destruct (lt_text _ _ _ X) as (y & -> & Y); rewrite (Y Nf), app_nil_r; reflexivity).
  assert (X : begun s' = true /\ st_fate K s' <> RplyStream.Runs /\ marks_of s s' = []); [|tauto]. clear Tx.
  destruct S as [q q' S|q a m0 h0 Rd Oh Lh Wh Sh Ch|q c0 out gt k0 Lk Fk Lu|q q' c0 out gt f sh ce S U0 Lo Lg Sh|q c0 out gt n q' Bd Ck Cp Sh Ch|q c0 out gt n Bd Lk Ef Ll|q c0 out gt Bd Ef Ll|q c0 out gt f Nf'|q Sh|q c0 out gt f z Lz Nf'|q o out gt f sh z Hf Lz|q c0 out gt f Hf Lz|q o out f Nf'];
    try discriminate Bg; try (cbn in Nf; congruence).
  - assert (Eb : begun (Str K q' (Some c0) out gt f sh ce) = begun (Str K q (Some c0) out gt f sh ce)) by (unfold DeltaFlow.begun; cbn [st_c st_out st_p]; rewrite (ud_out _ _ _ _ U0); reflexivity). split; [rewrite Eb; exact Bg|]. split; [exact Nf|]. apply still_marks; auto.
  - split; [exact Bg|]. split; [discriminate|]. unfold DeltaFlowOn.marks_of. rewrite (shown_b _ _ c0 Bg eq_refl), (shown_b K (Str K q (Some c0) out gt RplyStream.Lost true false) c0 Bg eq_refl). cbn [st_fate cu_k]. unfold more_of. rewrite Nat.eqb_refl. cbn in Nf. destruct f; try reflexivity. destruct (Nf eq_refl).
  - assert (Eb : begun (Str K q (Some c0) z gt f false false) = begun (Str K q (Some c0) out gt f false false)) by (rewrite Bg; unfold DeltaFlow.begun in *; cbn [st_c st_out st_p] in *; apply Nat.leb_le in Bg; apply Nat.leb_le; lia). split; [rewrite Eb; exact Bg|]. split; [exact Nf|]. apply still_marks; auto.
  - split; [exact Bg|]. split; [exact Nf|]. apply still_marks; auto.
  - split; [exact Bg|]. split; [exact Nf|]. apply still_marks; auto.
  - split; [exact Bg|]. split; [exact Nf|]. apply still_marks; auto.
Qed.

(** ** When the response is not in the execution yet (IV983, IV-O436)

    HF-X.G's server begins a response when all before it is written.  Until
    then [begun] is false, and the steps of the program generate nothing in
    the execution. *)
Theorem unseen_step s s' c : FStep s s' -> st_c K s = Some c -> begun s = false ->
  (st_c K s' = None /\ marks_of s s' = []) \/
  exists c', st_c K s' = Some c' /\ (begun s' = false /\ marks_of s s' = [] \/
    begun s' = true /\ marks_of s s' = KStart (no_of K s') :: more_of K (at_t s') c' 0 (cu_k c') ++ closing (no_of K s') c' (st_fate K s')).
Proof.
  intros _ _ Bg. unfold DeltaFlowOn.marks_of. rewrite (shown_a K s Bg). unfold shown. destruct (st_c K s') as [c'|] eqn:Ec'.
  - right. exists c'. split; [reflexivity|]. destruct (begun s') eqn:Bg'; [right|left]; auto.
  - left. split; [reflexivity|]. destruct (begun s'); reflexivity.
Qed.
(** It was passed on whole and taken from the reader before that: it is then
    a response of the list whose first octet is not sent, and this step
    generates none in the execution.  By [flow_count] the execution has it
    when its first octet is sent, and then at once: no event of [marks_of]
    is for it. *)
Theorem done_unseen s s' c : FRun s -> FStep s s' -> Env2 (at_t s) -> Env2 (at_t s') -> st_c K s = Some c -> st_c K s' = None -> begun s = false ->
  st_out K s' = st_out K s /\ marks_of s s' = [] /\ made K s' = made K s /\ exists e, wrote (at_t s') = wrote (at_t s) ++ [e] /\ ev_fin e = true /\ st_out K s' < fst (ev_at e).
Proof.
  intros R S E E' Ec Ec' Bg. assert (R' : FRun s') by (eapply SRS; eassumption).
  destruct S as [q q' S|q a m0 h0 Rd Oh Lh Wh Sh Ch|q c0 out gt k0 Lk Fk Lu|q q' c0 out gt f sh ce S U0 Lo Lg Sh|q c0 out gt n q' Bd Ck Cp Sh Ch|q c0 out gt n Bd Lk Ef Ll|q c0 out gt Bd Ef Ll|q c0 out gt f Nf'|q Sh|q c0 out gt f z Lz Nf'|q o out gt f sh z Hf Lz|q c0 out gt f Hf Lz|q o out f Nf'];
    try discriminate Ec; try discriminate Ec'; try (cbn in Ec, Ec'; congruence).
  injection Ec as ->. pose proof (cp_out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cp) as Co. destruct (cp_wrote _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cp) as (e & Ew & Fe).
  assert (Ew' : wrote (pl_t K q') = wrote (pl_t K q) ++ [e]) by (rewrite Ew; unfold evs; rewrite map_app; reflexivity).
  assert (Ln : out < wr0 (pl_t K q)) by (unfold DeltaFlow.begun in Bg; cbn [st_c st_out st_p] in Bg; apply Nat.leb_gt in Bg; exact Bg).
  assert (Un : forall s0, FRun s0 -> PRun (st_p K s0)) by (intros s0 R0; eapply RplyStream.under; exact R0). assert (Rq : PRun q) by exact (Un _ R). assert (Rq' : PRun q') by exact (Un _ R').
  cbn [Whole st_p] in E, E'.
  assert (Pl : HapRelay.Run 0 (map ev_at (wrote (pl_t K q))) (wr0 (pl_t K q))) by (eapply places_of; [..|eapply forgets_run; exact Rq|exact E]; eassumption).
  assert (Pl' : HapRelay.Run 0 (map ev_at (wrote (pl_t K q'))) (wr0 (pl_t K q'))) by (eapply places_of; [..|eapply forgets_run; exact Rq'|exact E']; eassumption).
  assert (Ne : nth_error (wrote (pl_t K q')) (length (wrote (pl_t K q))) = Some e) by (rewrite Ew', nth_error_app2, Nat.sub_diag by lia; reflexivity).
  assert (Fr : fst (ev_at e) = wr0 (pl_t K q)) by (rewrite (run_start _ _ _ _ _ Pl' Ne), Ew', firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r; exact (run_stop _ _ _ Pl)).
  cbn [Whole st_out st_p]. split; [exact Co|]. split; [unfold DeltaFlowOn.marks_of; rewrite (shown_a K _ Bg), (shown_a K (Whole K q') eq_refl); reflexivity|]. split; [|exists e; split; [exact Ew'|split; [exact Fe|lia]]].
  unfold made. cbn [Whole st_out st_p]. rewrite Co. unfold started. rewrite Ew', filter_app. cbn [filter]. rewrite Fr, (proj2 (Nat.leb_gt _ _) Ln), app_nil_r. reflexivity.
Qed.
(** The connection to the client failed before that: it never is in the
    execution. *)
Theorem lost_unseen s s' : FStep s s' -> st_fate K s = RplyStream.Lost -> begun s = false -> st_fate K s' = RplyStream.Lost /\ begun s' = false /\ marks_of s s' = [] /\ st_out K s' = st_out K s.
Proof.
  intros S Ef Bg. assert (X : st_fate K s' = RplyStream.Lost /\ begun s' = false /\ st_out K s' = st_out K s).
  { destruct S as [q q' S|q a m0 h0 Rd Oh Lh Wh Sh Ch|q c0 out gt k0 Lk Fk Lu|q q' c0 out gt f sh ce S U0 Lo Lg Sh|q c0 out gt n q' Bd Ck Cp Sh Ch|q c0 out gt n Bd Lk Ef' Ll|q c0 out gt Bd Ef' Ll|q c0 out gt f Nf'|q Sh|q c0 out gt f z Lz Nf'|q o out gt f sh z Hf Lz|q c0 out gt f Hf Lz|q o out f Nf'];
      cbn [Whole st_fate] in *; try discriminate Ef; try congruence; try (destruct Hf; congruence); auto.
    split; [exact Ef|]. split; [|reflexivity]. unfold DeltaFlow.begun in *. cbn [st_c st_out st_p] in *. rewrite (ud_out _ _ _ _ U0). exact Bg. }
  destruct X as (X1 & X2 & X3). split; [exact X1|]. split; [exact X2|]. split; [|exact X3]. unfold DeltaFlowOn.marks_of. rewrite (shown_a K _ Bg), (shown_a K _ X2). reflexivity.
Qed.
(** How many responses the execution has, given at once or step by step:
    those of the list whose place was reached by what was sent, and the one
    on its way if it was begun. *)
Theorem flow_count h M J k : SDom h M -> SJRel h M J -> k <= M -> exists x, GRuns (client_exec J k) x /\
  length (igens (part_to (sj_client J) k)) + length (under (i_gen x)) = made K (h k) + if begun (h k) then 1 else 0.
Proof.
  intros D A L. pose proof (sdom_run _ _ D k L) as R. pose proof (sdom_env _ _ D k L) as E. destruct (sr_down _ _ _ A k L) as (x & es & W & Fl).
  assert (G : forall es' u m d, GrowAt hr ck sd rqs (head_size) es' x u (part_to (sj_client J) k) (st_shut K (h k)) (st_ceof K (h k)) (fcount K B (h k)) m d -> exists x, GRuns (client_exec J k) x /\
    length (igens (part_to (sj_client J) k)) + length (under (i_gen x)) = made K (h k) + if begun (h k) then 1 else 0).
  { intros es' u m d G. pose proof (v_g _ _ _ _ _ _ _ _ _ _ _ _ _ (ga_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ G)) as Lg. destruct (grow_shows _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as [(b & (Rn & _) & _) _ _ _ Q _].
    exists (mkIst b x). split; [exact Rn|]. apply (f_equal (@length _)) in Q. rewrite length_app, !length_map in Q. cbn [i_gen]. rewrite Q. unfold num. rewrite length_combine, length_seq, Nat.min_id, length_firstn. cbn [fcount cnt u_gen] in *. lia. }
  destruct (begun (h k)) eqn:Bg.
  - destruct Fl as (c & q & r & te & Ec & Op & [(op & U & _)|(_ & _ & -> & (m & d & Gr))]); [|exact (G _ _ _ _ Gr)].
    destruct U as (_ & _ & _ & _ & _ & _ & _ & u & m & _ & Gr). exact (G _ _ _ _ Gr).
  - destruct Fl as (-> & (m & d & Gr)). exact (G _ _ _ _ Gr).
Qed.

(** ** Lost is not the same as cut (IV986)

    The connection to the client failed: a response whose content was all
    passed on is finished in the execution, though what was not sent is
    dropped; any other one is given up. *)
Theorem way_lost h M J k c : SDom h M -> SJRel h M J -> k <= M -> st_c K (h k) = Some c -> begun (h k) = true -> st_fate K (h k) = RplyStream.Lost ->
  if whole_now c then exists b, GRuns (client_exec J k) (mkIst b Idle) else exists b op, GRuns (client_exec J k) (mkIst b (Stopped op)) /\ length (op_body op) = cu_k c.
Proof.
  intros D A L Ec Bg Fe. pose proof (sdom_run _ _ D k L) as R. pose proof (sdom_env _ _ D k L) as E. destruct (sr_down _ _ _ A k L) as (x & es & W & Fl). rewrite Bg in Fl. destruct Fl as (c0 & q & r & te & Ec0 & Op & Fl). rewrite Ec in Ec0. injection Ec0 as <-.
  rewrite (whole_is _ _ _ c _ q r te Op). destruct Fl as [(op & U & Ob & [(F1 & _)|(_ & -> & Lk)])|(_ & Ek & -> & (m & d & [T _ _ _ _]))]; [congruence| |].
  - rewrite (proj2 (Nat.leb_gt _ _) Lk). destruct U as (_ & _ & _ & _ & _ & _ & _ & u & m & _ & [T _ _ _ _]). destruct T as (b & Rn & _). exists b, op. split; [exact Rn|]. rewrite Ob, length_firstn. lia.
  - rewrite Ek, Nat.leb_refl. destruct T as (b & Rn & _). exists b. exact Rn.
Qed.
End GEN.
