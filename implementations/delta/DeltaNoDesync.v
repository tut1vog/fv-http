(** * IV1003, IV1007 (file DeltaNoDesync): HAProxy and nginx have no desync of
      SD 2.0 in the histories of the domain

    [haproxy_nginx_sd2_no_desync]: for every history of the domain [SDom],
    at rest or not, whole or broken off, the deeds of the history are no
    desync of [TRUnits.Desync_u].  The core, the backing, and that what is
    taken has a sender are proved for the history, and are no premises; the
    caller gives no joint execution.

    [IV_deeds], [IV_took] and [IV_unsent] are taken from the states of the
    programs ([DeltaSeen.Seen]) and not from the facts for the core.  That
    they leave nothing out: [deeds_octet], [deeds_took], [deeds_read],
    [deeds_behalf], [deeds_passed], [deeds_passing].  [took_request],
    [took_response]: what is taken, by the reader's own record.  [unsent_is]:
    unsent is what the sender did not write.

    The programs are function models, with the premises of the sections
    below.  This is no statement about deployed software.  No axiom. *)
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
From IVDelta Require Import DeltaLaid DeltaSeen DeltaOwn DeltaFactTR DeltaCore.
From IVDelta Require DeltaFinal.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.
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

Local Abbreviation SDom := (SDom K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs cx rp).
Local Abbreviation str := (str K).
(** ** What a history says and does

    All of it is read from the states of the client, HAProxy and nginx
    ([DeltaSeen.Seen]) up to the moment [M], whatever is still under way. *)
Local Abbreviation seen h M := (Seen_to K B qs h M).
Definition IV_facts (h : nat -> str) (M : nat) : @TRCommon.fact xid line -> Prop := Said (seen h M).
Definition IV_deeds (h : nat -> str) (M : nat) : TRDesync.deed line -> Prop := Did (seen h M).
Definition IV_took (h : nat -> str) (M : nat) : line -> nat -> xid -> Prop := Took_ (seen h M).
Definition IV_unsent (h : nat -> str) (M : nat) : line -> nat -> Prop := Unsent_ (seen h M).
Theorem iv_laid h M : SDom h M -> Laid (seen h M) M.
Proof. intros D. exact (seen_laid K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs cx HS rp DeltaFinal.cd0 DeltaFinal.cu0 DeltaFinal.sd0 DeltaFinal.su0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl hstd h M D). Qed.
(** *** The five clauses, and that with the octets that are taken *)
Theorem iv_core h M : SDom h M -> TRCommon.Core (IV_facts h M).
Proof. intros D. exact (core_of _ _ (iv_laid h M D)). Qed.
Theorem iv_core_units h M : SDom h M -> TRCommon.Core (TRUnits.With_units (IV_facts h M) (IV_took h M) (IV_unsent h M)).
Proof. intros D. exact (core_units _ _ (iv_laid h M D)). Qed.
Theorem iv_backed h M : SDom h M -> TRTwice.Backed (IV_facts h M) (IV_deeds h M).
Proof. intros D. exact (backed_of _ _ (iv_laid h M D)). Qed.
Theorem iv_sourced h M l x n : SDom h M -> IV_took h M l x n -> ~ IV_unsent h M l x.
Proof. intros D. exact (sourced_iv _ _ (iv_laid h M D) l x n). Qed.
(** ** The history has no desync in the sense of SD 2.0 *)
Theorem haproxy_nginx_sd2_no_desync h M : SDom h M -> ~ TRUnits.Desync_u (IV_deeds h M) (IV_took h M) (IV_unsent h M).
Proof. intros D. exact (TRHistMade.five_enough_u _ _ _ _ (iv_backed h M D) (iv_core_units h M D)). Qed.

(** The roles of HF-X do not matter; these are one choice. *)
Ltac choose_roles := first [eassumption|exact (eq_refl : c_persist DeltaFinal.cd0 = true)|exact (eq_refl : k_persist DeltaFinal.sd0 = true)|exact (eq_refl : k_lv DeltaFinal.sd0 = Must)|exact hstd].
Local Lemma octet_seen_ : forall h M k c w x, SDom h M -> k <= M -> x < length (line_out K c w (h k)) -> match w with
    | ToServer => exists i a n, Seen K B qs h M k (FPut c i a n) /\ a <= x < a + n
    | ToClient => (exists p i a t fin, Seen K B qs h M k (FGave c p i a t fin) /\ a <= x < a + length t) \/ exists g, c = Front /\ Seen K B qs h M k (FGoing g) /\ go_at g <= x < go_at g + length (go_text g)
    end.
Proof. intros; eapply octet_seen; try choose_roles. all: choose_roles. Unshelve. all: exact hstd. Qed.
Local Lemma asked_seen_ : forall h M k c, SDom h M -> k <= M -> (forall p i a t fin, Seen K B qs h M k (FGave c p i a t fin) -> Asked_of K B qs h M k c i) /\ (forall g, Seen K B qs h M k (FGoing g) -> Asked_of K B qs h M k Front (go_no g)).
Proof. intros; eapply asked_seen; try choose_roles. all: choose_roles. Unshelve. all: exact hstd. Qed.
Local Lemma read_seen_ : forall h M k p, SDom h M -> k <= M -> (p < length (c_log (t_k K (pl_t K (st_p K (h k))))) -> exists i a e fin, Seen K B qs h M k (FRead Front p i a e fin)) /\ (p < length (l_R (h_l K (t_e K (pl_t K (st_p K (h k)))))) -> exists i a e fin, Seen K B qs h M k (FRead Back p i a e fin)).
Proof. intros; eapply read_seen; try choose_roles. all: choose_roles. Unshelve. all: exact hstd. Qed.
Local Lemma fwd_seen_ : forall h M k j o, SDom h M -> k <= M -> nth_error (otexts K qs (pl_t K (st_p K (h k)))) j = Some o -> exists i, Seen K B qs h M k (FFwd i j).
Proof. intros; eapply fwd_seen; try choose_roles. all: choose_roles. Unshelve. all: exact hstd. Qed.
Local Lemma wrote_seen_ : forall h M k p x o, SDom h M -> k <= M -> nth_error (l_W (h_l K (t_e K (pl_t K (st_p K (h k)))))) p = Some (x, o) -> p < made K (h k) -> (exists a t, Seen K B qs h M k (FGave Front p (ev_no x) a t (ev_fin x))) /\ forall m, o = Some m -> exists rd md, Seen K B qs h M k (FFrom p m rd md).
Proof. intros; eapply wrote_seen; try choose_roles. all: choose_roles. Unshelve. all: exact hstd. Qed.
Local Lemma own_read_ : forall h M k c p i a e fin, SDom h M -> k <= M -> Seen K B qs h M k (FRead c p i a e fin) <-> nth_error (own_log K c (h k)) p = Some (RespEvents.Ev i fin (a, e)).
Proof. intros; eapply own_read; try choose_roles. all: choose_roles. Unshelve. all: exact hstd. Qed.
Local Lemma own_took_ : forall h M k c i a e, SDom h M -> k <= M -> Seen K B qs h M k (FTook c i a e) <-> nth_error (own_spans K K0 c (h k)) i = Some (a, e).
Proof. intros; eapply own_took; try choose_roles. all: choose_roles. Unshelve. all: exact hstd. Qed.
Local Lemma sent_grows_ : forall h M k c w z, SDom h M -> k <= M -> Seen K B qs h M k (FSent c w z) -> length z <= length (line_out K c w (h M)).
Proof. intros; eapply sent_grows; try choose_roles. all: choose_roles. Unshelve. all: exact hstd. Qed.
(** ** The deeds are all there (IV1007)

    From a state of the programs to the deeds of SD 2.0, without the facts
    for the core.  So [IV_deeds] is not empty where something was done, and
    what was left out would show here. *)
Local Abbreviation at_t s := (pl_t K (st_p K s)).
Local Abbreviation nx t := (h_n K (t_e K t)).
Local Abbreviation outl := (line_out K).
Lemma deed_put h M k c i a n : SDom h M -> k <= M -> Seen K B qs h M k (FPut c i a n) -> IV_deeds h M (TRDesync.Put (c, ToServer) a (Nat.min (a + n) (length (outl c ToServer (h k)))) (done_of (a + n) (length (outl c ToServer (h k))) false)) /\ IV_deeds h M (TRDesync.Asked ((c, ToServer), a) (who c i)).
Proof. intros D L P. split; [eapply D_put; (split; [exact L|]); [exact P|apply sent_seen]|eapply D_asked; split; [exact L|exact P]]. Qed.
Lemma stands_seen h M k c i : k <= M -> Asked_of K B qs h M k c i -> exists q, Stands (seen h M) c i q.
Proof. intros L [->|(j & a & e & -> & T)]; [exists 0; left; auto|]. exists e. right. exists k, j, a. split; [reflexivity|]. split; [exact L|exact T]. Qed.
(** Every octet that is on a line at some moment is in a message that was
    put there.  A request has its number; a response has its request. *)
Theorem deeds_octet h M k c w x : SDom h M -> k <= M -> x < length (outl c w (h k)) ->
  exists a z e, IV_deeds h M (TRDesync.Put (c, w) a z e) /\ a <= x < z /\
    match w with ToServer => exists i, IV_deeds h M (TRDesync.Asked ((c, w), a) (who c i)) | ToClient => exists q, IV_deeds h M (TRDesync.Made_at ((c, w), a) ((c, ToServer), q)) end.
Proof.
  intros D L Lx. pose proof (octet_seen_ h M k c w x D L Lx) as X. destruct w.
  - destruct (asked_seen_ h M k c D L) as (As & Ag). destruct X as [(p & i & a & t & fin & G & R)|(g & -> & G & R)].
    + destruct (stands_seen h M k c i L (As _ _ _ _ _ G)) as (q & Q). eexists a, _, _. split; [eapply D_gave; [split; [exact L|exact G]|split; [exact L|apply (sent_seen K B qs)]|lia]|]. split; [lia|]. exists q. eapply D_made; [split; [exact L|exact G]|exact Q].
    + destruct (stands_seen h M k Front _ L (Ag _ G)) as (q & Q). eexists (go_at g), _, _. split; [eapply D_going; [split; [exact L|exact G]|split; [exact L|apply (sent_seen K B qs)]|lia]|]. split; [lia|]. exists q. eapply D_made_on; [split; [exact L|exact G]|exact Q].
  - destruct X as (i & a & n & P & R). destruct (deed_put h M k c i a n D L P) as (A1 & A2). eexists a, _, _. split; [exact A1|]. split; [lia|]. exists i. exact A2.
Qed.
(** Each request that HAProxy or nginx has read whole was got, and all its
    octets were taken. *)
Theorem deeds_took h M k c i : k <= M -> i < match c with Front => u_done (down_count K B (at_t (h k))) | Back => length (j_lives (x_j (nx (at_t (h k))))) end ->
  exists a z, IV_deeds h M (TRDesync.Got (c, ToServer) a z true) /\ forall x, a <= x < z -> IV_took h M (c, ToServer) x (who c i).
Proof.
  intros L Li. assert (X : exists a e, Seen K B qs h M k (FTook c i a e)) by (destruct (took_seen K B qs h M k i) as (X1 & X2); destruct c; auto). destruct X as (a & e & T). exists a, e. split; [eapply D_took; split; [exact L|exact T]|]. intros x R. eapply T_took; [split; [exact L|exact T]|exact R].
Qed.
(** Each response that the client or HAProxy has read whole was got, used
    in each of its octets, and followed by what comes after it. *)
Theorem deeds_read h M k c p : SDom h M -> k <= M -> p < match c with Front => length (c_log (t_k K (at_t (h k)))) | Back => length (l_R (h_l K (t_e K (at_t (h k))))) end ->
  exists i a z f, IV_deeds h M (TRDesync.Got (c, ToClient) a z true) /\ IV_deeds h M (TRDesync.Then_ true ((c, ToClient), a) f) /\ f <> TRDesync.Leaves /\
    forall x, a <= x < z -> IV_deeds h M (TRDesync.Used ((c, ToClient), x) (who c i)) /\ IV_took h M (c, ToClient) x (who c i).
Proof.
  intros D L Lp. assert (X : exists i a e fin, Seen K B qs h M k (FRead c p i a e fin)) by (destruct (read_seen_ h M k p D L) as (X1 & X2); destruct c; auto). destruct X as (i & a & e & fin & T).
  exists i, a, e, (if fin then TRDesync.Ends_ else TRDesync.Goes_on). split; [eapply D_read; split; [exact L|exact T]|]. split; [destruct fin; [eapply D_read_over; (split; [exact L|]); [exact T|apply (http_seen K B qs)]|eapply D_read_on; split; [exact L|exact T]]|]. split; [destruct fin; discriminate|].
  intros x R. split; [eapply D_used; [split; [exact L|exact T]|exact R]|eapply T_read; [split; [exact L|exact T]|exact R]].
Qed.
(** Each message to nginx of which an octet was sent was sent for a request
    of the client; HAProxy asks nothing of its own. *)
Theorem deeds_behalf h M k j a n : SDom h M -> k <= M -> Seen K B qs h M k (FPut Back j a n) -> exists i, Seen K B qs h M k (FFwd i j) /\
  forall q, Stands (seen h M) Front i q -> IV_deeds h M (TRDesync.Behalf ((Back, ToServer), a) ((Front, ToServer), q)).
Proof.
  intros D L P. destruct (put_text K B qs h M k j a n P) as (o & Eo). destruct (fwd_seen_ h M k j o D L Eo) as (i & F). exists i. split; [exact F|]. intros q Q. eapply D_behalf; [split; [exact L|exact F]|split; [exact L|exact P]|exact Q].
Qed.
(** Each response that HAProxy wrote of one of nginx is passed on: at its
    place, from the place of that one, for its request. *)
Theorem deeds_passed h M k p x m te : SDom h M -> k <= M -> nth_error (l_W (h_l K (t_e K (at_t (h k))))) p = Some (x, Some m) -> p < made K (h k) -> nth_error (x_e (nx (at_t (h k)))) m = Some te ->
  exists a a' q, IV_deeds h M (TRDesync.Passed ((Front, ToClient), a) ((Back, ToClient), a') ((Front, ToServer), q)).
Proof.
  intros D L E Lp Et. destruct (wrote_seen_ h M k p x (Some m) D L E Lp) as ((a & t & G) & Fr). destruct (Fr m eq_refl) as (rd & md & F). destruct (gave_seen K B qs h M k m te Et) as (a' & U). destruct (asked_seen_ h M k Front D L) as (As & _). destruct (stands_seen h M k Front _ L (As _ _ _ _ _ G)) as (q & Q).
  exists a, a', q. eapply D_passed; [split; [exact L|exact F]|split; [exact L|exact G]|split; [exact L|exact U]|exact Q].
Qed.
(** The response that HAProxy is passing on: what it took of it is taken for
    a part of a message, octet by octet. *)
Theorem deeds_passing h M k c : k <= M -> st_c K (h k) = Some c -> exists j a z, IV_deeds h M (TRDesync.Got (Back, ToClient) a z false) /\ oh_len (cu_h c) + cu_k c = z - a /\
  forall x, a <= x < z -> IV_deeds h M (TRDesync.Used ((Back, ToClient), x) (who Back j)) /\ IV_took h M (Back, ToClient) x (who Back j).
Proof.
  intros L Ec. pose proof (SE_framed K B qs h M k c Ec) as F. eexists _, _, _. split; [eapply D_reads; split; [exact L|exact F]|]. split; [lia|]. intros x R. split; [eapply D_uses; [split; [exact L|exact F]|exact R]|eapply T_pass; [split; [exact L|exact F]|exact R]].
Qed.
(** An octet is unsent when the sender never wrote it, and only then. *)
Theorem unsent_is h M c w x : SDom h M -> IV_unsent h M (c, w) x <-> length (outl c w (h M)) <= x.
Proof.
  intros D. split.
  - intros N. destruct (Nat.le_gt_cases (length (outl c w (h M))) x) as [Q|Q]; [exact Q|exfalso]. destruct (deeds_octet h M M c w x D (le_n _) Q) as (a & z & e & P & R & _). exact (N _ _ _ P R).
  - intros Lx a z e P R. assert (X : exists k s, k <= M /\ Seen K B qs h M k (FSent c w s) /\ z <= length s).
    { inversion P; subst; match goal with H : Seen_to _ _ _ _ _ ?k0 (FSent _ _ ?s0) |- _ => exists k0, s0; split; [exact (proj1 H)|split; [exact (proj2 H)|lia]] end. }
    destruct X as (k & s & L & Z & Lz). pose proof (sent_grows_ h M k c w s D L Z). lia.
Qed.
(** *** Taken: by the reader's own account

    An octet of a request is taken when it lies in a request that the reader
    itself counts as read whole; an octet of a response, when it lies in a
    response in the reader's own log, or in what HAProxy has consumed of the
    response that it is passing on.  Nothing of the sender is in it. *)
Theorem took_request h M c x n : SDom h M -> IV_took h M (c, ToServer) x n <-> exists k i a e, k <= M /\ nth_error (own_spans K K0 c (h k)) i = Some (a, e) /\ a <= x < e /\ n = who c i.
Proof.
  intros D. split.
  - intros T. inversion T as [| |k c0 i a e x0 F R]; subst. destruct F as (L & F). exists k, i, a, e. split; [exact L|]. split; [|auto]. apply (own_took_ h M k c i a e D L). exact F.
  - intros (k & i & a & e & L & E & R & ->). apply (own_took_ h M k c i a e D L) in E. eapply T_took; [split; [exact L|exact E]|exact R].
Qed.
Theorem took_response h M c x n : SDom h M -> IV_took h M (c, ToClient) x n <->
  (exists k p i a e fin, k <= M /\ nth_error (own_log K c (h k)) p = Some (RespEvents.Ev i fin (a, e)) /\ a <= x < e /\ n = who c i) \/
  (c = Back /\ exists k u, k <= M /\ st_c K (h k) = Some u /\ (let q := p_of K (h_s K (t_e K (at_t (h k)))) in p_pos q <= x < p_pos q + oh_len (cu_h u) + cu_k u /\ n = who Back (now_up q))).
Proof.
  intros D. split.
  - intros T. inversion T as [k c0 p i a e fin x0 F R|k m j a l b n0 x0 F R|]; subst; destruct F as (L & F).
    + left. exists k, p, i, a, e, fin. split; [exact L|]. split; [|auto]. apply (own_read_ h M k c p i a e fin D L). exact F.
    + right. split; [reflexivity|]. inversion F as [c0 f Vf| | | |u Eu|]; subst; [inversion Vf|]. exists k, u. split; [exact L|]. split; [exact Eu|]. cbn zeta. split; [exact R|reflexivity].
  - intros [(k & p & i & a & e & fin & L & E & R & ->)|(-> & k & u & L & Eu & R & ->)].
    + apply (own_read_ h M k c p i a e fin D L) in E. eapply T_read; [split; [exact L|exact E]|exact R].
    + eapply T_pass; [split; [exact L|exact (SE_framed K B qs h M k u Eu)]|exact R].
Qed.
End GEN.
