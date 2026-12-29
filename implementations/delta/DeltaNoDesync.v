(** * IV1003, IV1007, IV1011, IV1012 (file DeltaNoDesync): HAProxy and nginx have no desync of
      SD 2.0 in the histories of the domain

    [haproxy_nginx_sd2_no_desync]: for every history of the domain [SDom],
    at rest or not, whole or broken off, the deeds of the history are no
    desync of [TRUnits.Desync_u].  The core, the backing, and that what is
    taken has a sender are proved for the history, and are no premises; the
    caller gives no joint execution.

    [IV_deeds], [IV_took] and [IV_unsent] are taken from the states of the
    programs ([DeltaSeen.Seen], [DeltaPartial.Halfway]) and not from the facts
    for the core.  That they leave nothing out:
    - [deeds_octet]: what is on a line; [deeds_took], [deeds_read]: what was
      read whole; [deeds_behalf]: what was forwarded;
    - IV1011: [deeds_passed], [deeds_passed_on]: which response was made of
      which, for which request, by their numbers; [passed_only],
      [passed_apart]: of two responses with the same text also;
      [way_decided], [way_waiting], [passed_begun]: decided, waiting, begun;
    - IV1012: [deeds_halfway], [halfway_agrees]: a message of which only a
      part is read; [deeds_all_read]: no octet that a reader has read is
      missing.
    [took_request], [took_response]: what is taken, by the reader's own
    record.  [unsent_is]: unsent is what the sender did not write.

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
From IVDelta Require Import DeltaLaid DeltaSeen DeltaOwn DeltaPartial DeltaPlaces DeltaFactTR DeltaCore DeltaHalf.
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
    ([DeltaSeen.Seen]) up to the moment [M], whatever is still under way.
    A message of which its reader has only a part is there too ([part_of]),
    with the exchange that the reader takes it for. *)
Local Abbreviation seen h M := (Seen_to K B qs h M).
Local Abbreviation Halfway := (Halfway K qs rp).
Definition part_of (h : nat -> str) (M k : nat) (c : conn) (w : dir) (i a z : nat) : Prop := k <= M /\ Halfway (h k) c w i a z.
Definition IV_facts (h : nat -> str) (M : nat) : @TRCommon.fact xid line -> Prop := Said_h (seen h M) (part_of h M).
Definition IV_deeds (h : nat -> str) (M : nat) : TRDesync.deed line -> Prop := Did_h (seen h M) (part_of h M).
Definition IV_took (h : nat -> str) (M : nat) : line -> nat -> xid -> Prop := Took_h (seen h M) (part_of h M).
Definition IV_unsent (h : nat -> str) (M : nat) : line -> nat -> Prop := Unsent_h (seen h M) (part_of h M).
Theorem iv_laid h M : SDom h M -> Laid (seen h M) M.
Proof. intros D. exact (seen_laid K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs cx HS rp DeltaFinal.cd0 DeltaFinal.cu0 DeltaFinal.sd0 DeltaFinal.su0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl hstd h M D). Qed.
(** The roles of HF-X do not matter; these are one choice. *)
Ltac choose_roles := first [eassumption|exact (eq_refl : c_persist DeltaFinal.cd0 = true)|exact (eq_refl : k_persist DeltaFinal.sd0 = true)|exact (eq_refl : k_lv DeltaFinal.sd0 = Must)|exact hstd].
Local Lemma halfway_gave_ : forall h M k c i a z, SDom h M -> k <= M -> Halfway (h k) c ToClient i a z -> a < z /\ z <= length (line_out K c ToClient (h k)) /\
  ((exists p t fin, Seen K B qs h M k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ Seen K B qs h M k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g)).
Proof. intros; eapply halfway_gave; try choose_roles. all: choose_roles. Unshelve. all: exact hstd. Qed.
(** What a reader has a part of, its peer has put on the line. *)
Local Lemma part_ask h M : SDom h M -> forall k c i a z, part_of h M k c ToServer i a z -> exists n s, seen h M k (FPut c i a n) /\ seen h M k (FSent c ToServer s) /\ a < z <= a + n /\ z <= length s.
Proof.
  intros D k c i a z (L & H). assert (X : exists n, Seen K B qs h M k (FPut c i a n) /\ a < z <= a + n /\ z <= length (line_out K c ToServer (h k))) by (eapply halfway_put; eassumption).
  destruct X as (n & P & R & Lz). exists n, (line_out K c ToServer (h k)). split; [split; [exact L|exact P]|]. split; [split; [exact L|apply sent_seen]|]. split; assumption.
Qed.
Local Lemma part_rsp h M : SDom h M -> forall k c i a z, part_of h M k c ToClient i a z -> exists s, seen h M k (FSent c ToClient s) /\ a < z <= length s /\
  ((exists p t fin, seen h M k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ seen h M k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g)).
Proof.
  intros D k c i a z (L & H). assert (X : a < z /\ z <= length (line_out K c ToClient (h k)) /\
    ((exists p t fin, Seen K B qs h M k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ Seen K B qs h M k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g))) by (apply halfway_gave_; assumption).
  destruct X as (La & Lz & X). exists (line_out K c ToClient (h k)). split; [split; [exact L|apply sent_seen]|]. split; [split; assumption|].
  destruct X as [(p & t & fin & G & Q)|(g & Ec & G & Q)]; [left; exists p, t, fin; split; [split; [exact L|exact G]|exact Q]|right; exists g; split; [exact Ec|]; split; [split; [exact L|exact G]|exact Q]].
Qed.
(** *** The five clauses, and that with the octets that are taken *)
Theorem iv_core h M : SDom h M -> TRCommon.Core (IV_facts h M).
Proof. intros D. exact (core_half _ _ (iv_laid h M D) _ (part_ask h M D) (part_rsp h M D)). Qed.
Theorem iv_core_units h M : SDom h M -> TRCommon.Core (TRUnits.With_units (IV_facts h M) (IV_took h M) (IV_unsent h M)).
Proof. intros D. exact (units_half _ _ (iv_laid h M D) _ (part_ask h M D) (part_rsp h M D)). Qed.
Theorem iv_backed h M : SDom h M -> TRTwice.Backed (IV_facts h M) (IV_deeds h M).
Proof. intros D. exact (backed_half _ _ (iv_laid h M D) _ (part_ask h M D) (part_rsp h M D)). Qed.
Theorem iv_sourced h M l x n : SDom h M -> IV_took h M l x n -> ~ IV_unsent h M l x.
Proof. intros D. exact (sourced_half _ _ (iv_laid h M D) _ (part_ask h M D) (part_rsp h M D) l x n). Qed.
(** ** The history has no desync in the sense of SD 2.0 *)
Theorem haproxy_nginx_sd2_no_desync h M : SDom h M -> ~ TRUnits.Desync_u (IV_deeds h M) (IV_took h M) (IV_unsent h M).
Proof. intros D. exact (TRHistMade.five_enough_u _ _ _ _ (iv_backed h M D) (iv_core_units h M D)). Qed.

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
Proof. intros D L P. split; [eapply DH_did, D_put; (split; [exact L|]); [exact P|apply sent_seen]|eapply DH_did, D_asked; split; [exact L|exact P]]. Qed.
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
    + destruct (stands_seen h M k c i L (As _ _ _ _ _ G)) as (q & Q). eexists a, _, _. split; [eapply DH_did, D_gave; [split; [exact L|exact G]|split; [exact L|apply (sent_seen K B qs)]|lia]|]. split; [lia|]. exists q. eapply DH_did, D_made; [split; [exact L|exact G]|exact Q].
    + destruct (stands_seen h M k Front _ L (Ag _ G)) as (q & Q). eexists (go_at g), _, _. split; [eapply DH_did, D_going; [split; [exact L|exact G]|split; [exact L|apply (sent_seen K B qs)]|lia]|]. split; [lia|]. exists q. eapply DH_did, D_made_on; [split; [exact L|exact G]|exact Q].
  - destruct X as (i & a & n & P & R). destruct (deed_put h M k c i a n D L P) as (A1 & A2). eexists a, _, _. split; [exact A1|]. split; [lia|]. exists i. exact A2.
Qed.
(** Each request that HAProxy or nginx has read whole was got, and all its
    octets were taken. *)
Theorem deeds_took h M k c i : k <= M -> i < match c with Front => u_done (down_count K B (at_t (h k))) | Back => length (j_lives (x_j (nx (at_t (h k))))) end ->
  exists a z, IV_deeds h M (TRDesync.Got (c, ToServer) a z true) /\ forall x, a <= x < z -> IV_took h M (c, ToServer) x (who c i).
Proof.
  intros L Li. assert (X : exists a e, Seen K B qs h M k (FTook c i a e)) by (destruct (took_seen K B qs h M k i) as (X1 & X2); destruct c; auto). destruct X as (a & e & T). exists a, e. split; [eapply DH_did, D_took; split; [exact L|exact T]|]. intros x R. eapply TH_took, T_took; [split; [exact L|exact T]|exact R].
Qed.
(** Each response that the client or HAProxy has read whole was got, used
    in each of its octets, and followed by what comes after it. *)
Theorem deeds_read h M k c p : SDom h M -> k <= M -> p < match c with Front => length (c_log (t_k K (at_t (h k)))) | Back => length (l_R (h_l K (t_e K (at_t (h k))))) end ->
  exists i a z f, IV_deeds h M (TRDesync.Got (c, ToClient) a z true) /\ IV_deeds h M (TRDesync.Then_ true ((c, ToClient), a) f) /\ f <> TRDesync.Leaves /\
    forall x, a <= x < z -> IV_deeds h M (TRDesync.Used ((c, ToClient), x) (who c i)) /\ IV_took h M (c, ToClient) x (who c i).
Proof.
  intros D L Lp. assert (X : exists i a e fin, Seen K B qs h M k (FRead c p i a e fin)) by (destruct (read_seen_ h M k p D L) as (X1 & X2); destruct c; auto). destruct X as (i & a & e & fin & T).
  exists i, a, e, (if fin then TRDesync.Ends_ else TRDesync.Goes_on). split; [eapply DH_did, D_read; split; [exact L|exact T]|]. split; [destruct fin; [eapply DH_did, D_read_over; (split; [exact L|]); [exact T|apply (http_seen K B qs)]|eapply DH_did, D_read_on; split; [exact L|exact T]]|]. split; [destruct fin; discriminate|].
  intros x R. split; [eapply DH_did, D_used; [split; [exact L|exact T]|exact R]|eapply TH_took, T_read; [split; [exact L|exact T]|exact R]].
Qed.
(** Each message to nginx of which an octet was sent was sent for a request
    of the client; HAProxy asks nothing of its own. *)
Theorem deeds_behalf h M k j a n : SDom h M -> k <= M -> Seen K B qs h M k (FPut Back j a n) -> exists i, Seen K B qs h M k (FFwd i j) /\
  forall q, Stands (seen h M) Front i q -> IV_deeds h M (TRDesync.Behalf ((Back, ToServer), a) ((Front, ToServer), q)).
Proof.
  intros D L P. destruct (put_text K B qs h M k j a n P) as (o & Eo). destruct (fwd_seen_ h M k j o D L Eo) as (i & F). exists i. split; [exact F|]. intros q Q. eapply DH_did, D_behalf; [split; [exact L|exact F]|split; [exact L|exact P]|exact Q].
Qed.
(** *** Which response, made of which, for which request (IV1011)

    [asks c s i]: where the request number [i] begins; [resp c s p]: where
    the response number [p] begins, of all on that connection.  Both are
    computed from the state [s] ([DeltaPlaces.ask_at], [rsp_at]).  So what
    follows names the messages by their numbers, and not by their text. *)
Local Abbreviation asks c s i := ((c, ToServer) : line, ask_at K qs c s i).
Local Abbreviation resp c s p := ((c, ToClient) : line, rsp_at K c s p).
Lemma stands_ask h M k c i q : SDom h M -> k <= M -> Asked_of K B qs h M k c i -> (Stands (seen h M) c i (ask_at K qs c (h k) i)) /\ (Stands (seen h M) c i q -> q = ask_at K qs c (h k) i).
Proof.
  intros D L A. assert (S : Stands (seen h M) c i (ask_at K qs c (h k) i)) by (destruct (asked_at K cap B qs h M k c i A) as [X|(j & a & E & T)]; [left; exact X|right; exists k, j, a; split; [exact E|split; [exact L|exact T]]]).
  split; [exact S|]. intros S'. exact (stands_one _ _ (iv_laid h M D) _ _ _ _ S' S).
Qed.
Local Lemma passed_from_ : forall h M k p x m, SDom h M -> k <= M -> nth_error (l_W (h_l K (t_e K (at_t (h k))))) p = Some (x, Some m) -> exists te rd md,
  nth_error (x_e (nx (at_t (h k)))) m = Some te /\ Seen K B qs h M k (FFrom p m rd md) /\ Seen K B qs h M k (FFwd (ev_no x) (t_no te)) /\ ev_fin x = t_fin te.
Proof. intros; eapply passed_from; try choose_roles. all: choose_roles. Unshelve. all: exact hstd. Qed.
Local Lemma passing_from_ : forall h M k c, SDom h M -> k <= M -> st_c K (h k) = Some c -> exists te rd md,
  nth_error (x_e (nx (at_t (h k)))) (length (l_R (h_l K (t_e K (at_t (h k)))))) = Some te /\ Seen K B qs h M k (FFrom (length (evs (l_W (h_l K (t_e K (at_t (h k))))))) (length (l_R (h_l K (t_e K (at_t (h k)))))) rd md) /\
  Seen K B qs h M k (FFwd (no_of K (h k)) (t_no te)) /\ t_no te = now_up (p_of K (h_s K (t_e K (at_t (h k))))) /\ t_fin te = true.
Proof. intros; eapply passing_from; try choose_roles. all: choose_roles. Unshelve. all: exact hstd. Qed.
Local Lemma from_one_ : forall h M k k' p m m' rd rd' md md', SDom h M -> k <= M -> k' <= M -> Seen K B qs h M k (FFrom p m rd md) -> Seen K B qs h M k' (FFrom p m' rd' md') -> m = m'.
Proof. intros h M k k' p m m' rd rd' md md' D L L' F F'. revert F F'. eapply from_one; try choose_roles. all: choose_roles. Unshelve. all: exact hstd. Qed.
(** The request at that place is the client's request of that number, and no
    other: each octet of the client's that begins a request there is its. *)
Theorem request_there h M k i j : SDom h M -> k <= M -> Seen K B qs h M k (FFwd i j) -> IV_deeds h M (TRDesync.Asked (asks Front (h k) i) (who Front i)) /\ forall n, IV_deeds h M (TRDesync.Asked (asks Front (h k) i) n) -> n = who Front i.
Proof.
  intros D L F. assert (X : exists n, Seen K B qs h M k (FPut Front i (ask_at K qs Front (h k) i) n)) by (eapply fwd_asked; eassumption). destruct X as (n & P).
  split; [eapply DH_did, D_asked; split; [exact L|exact P]|]. intros n' A. inversion A as [d A'| |]; subst. inversion A'; subst. match goal with H : seen _ _ ?k0 (FPut Front ?i0 _ _) |- _ => destruct (put_at _ _ (iv_laid h M D) _ _ _ _ _ _ _ _ _ H (conj L P) eq_refl) as (-> & _) end. reflexivity.
Qed.
(** Each response that HAProxy wrote of one of nginx, once its turn has come:
    the response number [p] of HAProxy was made of the number [m] of nginx,
    for the request that HAProxy's record has for it, and that request is the
    one for which nginx was asked. *)
Theorem deeds_passed h M k p x m : SDom h M -> k <= M -> nth_error (l_W (h_l K (t_e K (at_t (h k))))) p = Some (x, Some m) -> p < made K (h k) ->
  let s := h k in let i := ev_no x in
  IV_deeds h M (TRDesync.Passed (resp Front s p) (resp Back s m) (asks Front s i)) /\ IV_deeds h M (TRDesync.Made_at (resp Front s p) (asks Front s i)) /\ IV_deeds h M (TRDesync.Asked (asks Front s i) (who Front i)) /\
  exists te, nth_error (x_e (nx (at_t s))) m = Some te /\ IV_deeds h M (TRDesync.Made_at (resp Back s m) (asks Back s (t_no te))) /\
    forall n, Seen K B qs h M k (FPut Back (t_no te) (ask_at K qs Back s (t_no te)) n) -> IV_deeds h M (TRDesync.Behalf (asks Back s (t_no te)) (asks Front s i)).
Proof.
  intros D L E Lp s i. destruct (passed_from_ h M k p x m D L E) as (te & rd & md & Et & F & W & _). assert (Ex : nth_error (evs (l_W (h_l K (t_e K (at_t (h k)))))) p = Some x) by exact (map_nth_error fst _ _ E).
  assert (G : Seen K B qs h M k (FGave Front p (ev_no x) (rsp_at K Front (h k) p) (at_place (p_out (p_of K (h_s K (t_e K (at_t (h k)))))) (ev_at x)) (ev_fin x))) by (eapply wrote_at; eassumption).
  pose proof (gave_at K B qs h M k m te Et) as U. destruct (asked_seen_ h M k Front D L) as (As & _). destruct (asked_seen_ h M k Back D L) as (Bs & _).
  destruct (stands_ask h M k Front _ 0 D L (As _ _ _ _ _ G)) as (Q & _). destruct (stands_ask h M k Back _ 0 D L (Bs _ _ _ _ _ U)) as (Q' & _).
  split; [eapply DH_did, D_passed; [split; [exact L|exact F]|split; [exact L|exact G]|split; [exact L|exact U]|exact Q]|]. split; [eapply DH_did, D_made; [split; [exact L|exact G]|exact Q]|].
  split; [exact (proj1 (request_there h M k _ _ D L W))|]. exists te. split; [exact Et|]. split; [eapply DH_did, D_made; [split; [exact L|exact U]|exact Q']|].
  intros n P. eapply DH_did, D_behalf; [split; [exact L|exact W]|split; [exact L|exact P]|exact Q].
Qed.
(** The same for the response that is being passed on, from the moment at
    which the octets before it are sent.  Its place is the end of what HAProxy
    has written, and that of its origin is the end of what it has read. *)
Theorem deeds_passed_on h M k c : SDom h M -> k <= M -> st_c K (h k) = Some c -> begun K (h k) = true ->
  let s := h k in let t := at_t s in let p := length (evs (l_W (h_l K (t_e K t)))) in let m := length (l_R (h_l K (t_e K t))) in let i := no_of K s in
  IV_deeds h M (TRDesync.Passed (resp Front s p) (resp Back s m) (asks Front s i)) /\ IV_deeds h M (TRDesync.Made_at (resp Front s p) (asks Front s i)) /\ IV_deeds h M (TRDesync.Asked (asks Front s i) (who Front i)) /\
  IV_deeds h M (TRDesync.Made_at (resp Back s m) (asks Back s (now_up (p_of K (h_s K (t_e K t)))))) /\
  rsp_at K Front s p = length (p_out (p_of K (h_s K (t_e K t)))) /\ rsp_at K Back s m = p_pos (p_of K (h_s K (t_e K t))).
Proof.
  intros D L Ec Bg s t p m i. destruct (passing_from_ h M k c D L Ec) as (te & rd & md & Et & F & W & No & _). pose proof (gave_at K B qs h M k _ te Et) as U.
  assert (X : rsp_at K Front (h k) p = length (p_out (p_of K (h_s K (t_e K (at_t (h k)))))) /\ rsp_at K Back (h k) m = p_pos (p_of K (h_s K (t_e K (at_t (h k)))))) by (eapply rsp_way; eassumption). destruct X as (X1 & X2).
  assert (Y : (exists g, Seen K B qs h M k (FGoing g) /\ go_nth g = p /\ go_no g = no_of K (h k) /\ go_at g = length (p_out (p_of K (h_s K (t_e K (at_t (h k)))))) /\ go_text g = the_part K (st_p K (h k)) c /\ go_up g = (match st_fate K (h k) with RplyStream.Runs => false | _ => true end)) \/
    (Seen K B qs h M k (FGave Front p (no_of K (h k)) (length (p_out (p_of K (h_s K (t_e K (at_t (h k))))))) (the_part K (st_p K (h k)) c) true) /\ st_fate K (h k) = RplyStream.Lost)) by (eapply way_at; eassumption).
  destruct (asked_seen_ h M k Front D L) as (As & Ag). destruct (asked_seen_ h M k Back D L) as (Bs & _). destruct (stands_ask h M k Back _ 0 D L (Bs _ _ _ _ _ U)) as (Q' & _).
  assert (Z : IV_deeds h M (TRDesync.Passed (resp Front s p) (resp Back s m) (asks Front s i)) /\ IV_deeds h M (TRDesync.Made_at (resp Front s p) (asks Front s i))).
  { unfold s in *. rewrite X1. destruct Y as [(g & G & N1 & N2 & N3 & _)|(G & _)].
    - unfold i, s. rewrite <- N3, <- N2. destruct (stands_ask h M k Front _ 0 D L (Ag _ G)) as (Q & _). assert (F' : Seen K B qs h M k (FFrom (go_nth g) m rd md)) by (rewrite N1; exact F).
      split; [eapply DH_did, D_passed_on; [split; [exact L|exact F']|split; [exact L|exact G]|split; [exact L|exact U]|exact Q]|eapply DH_did, D_made_on; [split; [exact L|exact G]|exact Q]].
    - destruct (stands_ask h M k Front _ 0 D L (As _ _ _ _ _ G)) as (Q & _).
      split; [eapply DH_did, D_passed; [split; [exact L|exact F]|split; [exact L|exact G]|split; [exact L|exact U]|exact Q]|eapply DH_did, D_made; [split; [exact L|exact G]|exact Q]]. }
  destruct Z as (Z1 & Z2). split; [exact Z1|]. split; [exact Z2|]. split; [exact (proj1 (request_there h M k _ _ D L W))|]. split; [|split; [exact X1|exact X2]].
  unfold t, s. rewrite <- No. eapply DH_did, D_made; [split; [exact L|exact U]|exact Q'].
Qed.
(** Nothing else is said of these places.  A deed that names the response
    number [p] of HAProxy as passed on has the same origin and request. *)
Theorem passed_only h M k p x m r q : SDom h M -> k <= M -> nth_error (l_W (h_l K (t_e K (at_t (h k))))) p = Some (x, Some m) -> p < made K (h k) ->
  IV_deeds h M (TRDesync.Passed (resp Front (h k) p) r q) -> r = resp Back (h k) m /\ q = asks Front (h k) (ev_no x).
Proof.
  intros D L E Lp P. destruct (passed_from_ h M k p x m D L E) as (te & rd & md & Et & F & W & _). assert (Ex : nth_error (evs (l_W (h_l K (t_e K (at_t (h k)))))) p = Some x) by exact (map_nth_error fst _ _ E).
  assert (G : Seen K B qs h M k (FGave Front p (ev_no x) (rsp_at K Front (h k) p) (at_place (p_out (p_of K (h_s K (t_e K (at_t (h k)))))) (ev_at x)) (ev_fin x))) by (eapply wrote_at; eassumption).
  pose proof (gave_at K B qs h M k m te Et) as U. destruct (asked_seen_ h M k Front D L) as (As & _). pose proof (As _ _ _ _ _ G) as Ak. pose proof (iv_laid h M D) as La.
  assert (Fin : forall k0 k'' p0 m0 rd0 md0 i0 fin0 j a' t' fin' q0, seen h M k0 (FFrom p0 m0 rd0 md0) -> seen h M k'' (FGave Back m0 j a' t' fin') -> Stands (seen h M) Front i0 q0 -> Reply (seen h M) Front p0 i0 (rsp_at K Front (h k) p) fin0 ->
    ((Back, ToClient) : line, a') = resp Back (h k) m /\ ((Front, ToServer) : line, q0) = asks Front (h k) (ev_no x)).
  { intros k0 k'' p0 m0 rd0 md0 i0 fin0 j a' t' fin' q0 (L0 & F0) G0 S0 R0. destruct (reply_one _ _ La _ _ _ _ _ _ _ _ _ R0 (R_whole _ _ _ _ _ _ _ _ (conj L G)) (or_introl eq_refl)) as (-> & -> & _).
    pose proof (from_one_ h M k0 k p m0 m _ _ _ _ D L0 L F0 F) as ->. pose proof (proj2 (stands_ask h M k Front _ q0 D L Ak) S0) as ->.
    destruct (reply_one _ _ La _ _ _ _ _ _ _ _ _ (R_whole _ _ _ _ _ _ _ _ G0) (R_whole _ _ _ _ _ _ _ _ (conj L U)) (or_intror eq_refl)) as (_ & _ & -> & _). split; reflexivity. }
  inversion P as [d P'| |]; subst. inversion P'; subst.
  - eapply Fin; [eassumption|eassumption|eassumption|eapply R_whole; eassumption].
  - eapply Fin; [eassumption|eassumption|eassumption|eapply R_way; eauto].
Qed.
(** Two responses of HAProxy have two places, two origins at two places, in
    the same order.  Their texts may be the same. *)
Theorem passed_apart h M k p p' x x' m m' : SDom h M -> k <= M -> nth_error (l_W (h_l K (t_e K (at_t (h k))))) p = Some (x, Some m) -> nth_error (l_W (h_l K (t_e K (at_t (h k))))) p' = Some (x', Some m') -> p < p' -> p' < made K (h k) ->
  rsp_at K Front (h k) p < rsp_at K Front (h k) p' /\ m < m' /\ rsp_at K Back (h k) m < rsp_at K Back (h k) m'.
Proof.
  intros D L E E' Q Lp. pose proof (iv_laid h M D) as La. destruct (passed_from_ h M k p x m D L E) as (te & _ & _ & Et & _). destruct (passed_from_ h M k p' x' m' D L E') as (te' & _ & _ & Et' & _).
  assert (Lm : m < m') by (eapply from_apart; eassumption).
  assert (G : forall p0 x0 m0, nth_error (l_W (h_l K (t_e K (at_t (h k))))) p0 = Some (x0, Some m0) -> p0 < made K (h k) -> seen h M k (FGave Front p0 (ev_no x0) (rsp_at K Front (h k) p0) (at_place (p_out (p_of K (h_s K (t_e K (at_t (h k)))))) (ev_at x0)) (ev_fin x0))).
  { intros p0 x0 m0 E0 L0. split; [exact L|]. assert (Ex : nth_error (evs (l_W (h_l K (t_e K (at_t (h k)))))) p0 = Some x0) by exact (map_nth_error fst _ _ E0). eapply wrote_at; eassumption. }
  destruct (ld_rsp _ _ La _ _ _ _ _ _ _ _ _ _ _ _ _ (G _ _ _ E ltac:(lia)) (G _ _ _ E' Lp)) as (N1 & [(X & _)|O1]); [lia|].
  destruct (ld_rsp _ _ La _ _ _ _ _ _ _ _ _ _ _ _ _ (conj L (gave_at K B qs h M k _ _ Et)) (conj L (gave_at K B qs h M k _ _ Et'))) as (N2 & [(X & _)|O2]); [lia|].
  split; [destruct O1; lia|]. split; [exact Lm|]. destruct O2; lia.
Qed.
(** A response is said to be passed on only when its turn has come: all
    octets before it are sent.  So one that HAProxy has decided on, and keeps
    in its buffer behind others, has no such deed yet. *)
Theorem passed_begun h M a r q : SDom h M -> IV_deeds h M (TRDesync.Passed ((Front, ToClient), a) r q) -> a <= length (outl Front ToClient (h M)).
Proof.
  intros D P. assert (Y : forall k, k <= M -> length (outl Front ToClient (h k)) <= length (outl Front ToClient (h M))) by (intros k L; exact (sent_grows_ h M k _ _ _ D L (sent_seen K B qs h M k Front ToClient))).
  assert (Z : forall k, k <= M -> (forall p i a t fin, Seen K B qs h M k (FGave Front p i a t fin) -> a <= length (line_out K Front ToClient (h k))) /\ (forall g, Seen K B qs h M k (FGoing g) -> go_at g <= length (line_out K Front ToClient (h k)))) by (intros k L; eapply begun_at; eassumption).
  inversion P as [d P'| |]; subst. inversion P'; subst.
  - match goal with G : seen _ _ ?k0 (FGave Front _ _ _ _ _) |- _ => destruct G as (L & G); pose proof (proj1 (Z k0 L) _ _ _ _ _ G); pose proof (Y k0 L) end. lia.
  - match goal with G : seen _ _ ?k0 (FGoing _) |- _ => destruct G as (L & G); pose proof (proj2 (Z k0 L) _ G); pose proof (Y k0 L) end. lia.
Qed.
(** *** The three stages of a response that is being passed on

    Decided: HAProxy has its origin and its request, and what it consumed of
    it is got, used and taken, whether or not its turn has come.  Waiting: its
    turn has not come; no octet of it is sent, and nothing says that it is
    passed on.  Begun: [deeds_passed_on]. *)
Theorem way_decided h M k c : SDom h M -> k <= M -> st_c K (h k) = Some c -> let t := at_t (h k) in let m := length (l_R (h_l K (t_e K t))) in let u := now_up (p_of K (h_s K (t_e K t))) in
  (exists rd md, Seen K B qs h M k (FFrom (length (evs (l_W (h_l K (t_e K t))))) m rd md)) /\ Seen K B qs h M k (FFwd (no_of K (h k)) u) /\
  IV_deeds h M (TRDesync.Got (Back, ToClient) (rsp_at K Back (h k) m) (rsp_at K Back (h k) m + oh_len (cu_h c) + cu_k c) false) /\
  forall x, rsp_at K Back (h k) m <= x < rsp_at K Back (h k) m + oh_len (cu_h c) + cu_k c -> IV_deeds h M (TRDesync.Used ((Back, ToClient), x) (who Back u)) /\ IV_took h M (Back, ToClient) x (who Back u).
Proof.
  intros D L Ec t m u. destruct (passing_from_ h M k c D L Ec) as (te & rd & md & _ & F & W & No & _). rewrite No in W. split; [exists rd, md; exact F|]. split; [exact W|].
  assert (X : rsp_at K Front (h k) (length (evs (l_W (h_l K (t_e K t))))) = length (p_out (p_of K (h_s K (t_e K (at_t (h k)))))) /\ rsp_at K Back (h k) m = p_pos (p_of K (h_s K (t_e K (at_t (h k)))))) by (eapply rsp_way; eassumption). destruct X as (_ & ->).
  pose proof (conj L (SE_framed K B qs h M k c Ec)) as Fr. split; [eapply DH_did, D_reads; exact Fr|]. intros x R. split; [eapply DH_did, D_uses; [exact Fr|exact R]|eapply TH_took, T_pass; [exact Fr|exact R]].
Qed.
Theorem way_waiting h M c : SDom h M -> st_c K (h M) = Some c -> begun K (h M) = false -> let a := rsp_at K Front (h M) (length (evs (l_W (h_l K (t_e K (at_t (h M))))))) in
  length (outl Front ToClient (h M)) < a /\ forall r q, ~ IV_deeds h M (TRDesync.Passed ((Front, ToClient), a) r q).
Proof.
  intros D Ec Bg a. assert (X : a = length (p_out (p_of K (h_s K (t_e K (at_t (h M)))))) /\ rsp_at K Back (h M) (length (l_R (h_l K (t_e K (at_t (h M)))))) = p_pos (p_of K (h_s K (t_e K (at_t (h M)))))) by (eapply rsp_way; [..|exact D|apply le_n|exact Ec]; eassumption).
  assert (Lo : length (outl Front ToClient (h M)) < a) by (rewrite (proj1 X); unfold DeltaFlow.begun in Bg; rewrite Ec in Bg; apply Nat.leb_gt in Bg; cbn [line_out]; rewrite length_firstn; lia).
  split; [exact Lo|]. intros r q P. pose proof (passed_begun h M a r q D P). lia.
Qed.
(** The response that HAProxy is passing on: what it took of it is taken for
    a part of a message, octet by octet. *)
Theorem deeds_passing h M k c : k <= M -> st_c K (h k) = Some c -> exists j a z, IV_deeds h M (TRDesync.Got (Back, ToClient) a z false) /\ oh_len (cu_h c) + cu_k c = z - a /\
  forall x, a <= x < z -> IV_deeds h M (TRDesync.Used ((Back, ToClient), x) (who Back j)) /\ IV_took h M (Back, ToClient) x (who Back j).
Proof.
  intros L Ec. pose proof (SE_framed K B qs h M k c Ec) as F. eexists _, _, _. split; [eapply DH_did, D_reads; split; [exact L|exact F]|]. split; [lia|]. intros x R. split; [eapply DH_did, D_uses; [split; [exact L|exact F]|exact R]|eapply TH_took, T_pass; [split; [exact L|exact F]|exact R]].
Qed.
(** An octet is unsent when the sender never wrote it, and only then. *)
Theorem unsent_is h M c w x : SDom h M -> IV_unsent h M (c, w) x <-> length (outl c w (h M)) <= x.
Proof.
  intros D. split.
  - intros N. destruct (Nat.le_gt_cases (length (outl c w (h M))) x) as [Q|Q]; [exact Q|exfalso]. destruct (deeds_octet h M M c w x D (le_n _) Q) as (a & z & e & P & R & _). exact (N _ _ _ P R).
  - intros Lx a z e P R. assert (X : exists k s, k <= M /\ Seen K B qs h M k (FSent c w s) /\ z <= length s).
    { inversion P as [d P'| |]; subst. inversion P'; subst; match goal with H : Seen_to _ _ _ _ _ ?k0 (FSent _ _ ?s0) |- _ => exists k0, s0; split; [exact (proj1 H)|split; [exact (proj2 H)|lia]] end. }
    destruct X as (k & s & L & Z & Lz). pose proof (sent_grows_ h M k c w s D L Z). lia.
Qed.
(** *** A message of which its reader has only a part (IV1012)

    [Halfway] is read from the reader's own state.  Each such part is got,
    as the first part of one message; it is taken octet by octet; and of a
    response it is used for the request that the reader has in hand. *)
Theorem deeds_halfway h M k c w i a z : k <= M -> Halfway (h k) c w i a z ->
  IV_deeds h M (TRDesync.Got (c, w) a z false) /\ (forall x, a <= x < z -> IV_took h M (c, w) x (who c i)) /\ (w = ToClient -> forall x, a <= x < z -> IV_deeds h M (TRDesync.Used ((c, w), x) (who c i))).
Proof.
  intros L H. pose proof (conj L H : part_of h M k c w i a z) as P. split; [exact (DH_got _ _ _ _ _ _ _ _ P)|]. split; [intros x R; exact (TH_half _ _ _ _ _ _ _ _ _ P R)|]. intros -> x R. exact (DH_used _ _ _ _ _ _ _ _ P R).
Qed.
(** The look of the client that the model has as a step of its own. *)
Theorem deeds_look h M k q : SDom h M -> k <= M -> let kk := t_k K (at_t (h k)) in nth_error qs (c_here kk) = Some q -> 0 < pl_cli K (st_p K (h k)) ->
  IV_deeds h M (TRDesync.Got (Front, ToClient) (c_pos kk) (c_pos kk + pl_cli K (st_p K (h k))) false) /\
  forall x, c_pos kk <= x < c_pos kk + pl_cli K (st_p K (h k)) -> IV_deeds h M (TRDesync.Used ((Front, ToClient), x) (who Front (c_here kk))) /\ IV_took h M (Front, ToClient) x (who Front (c_here kk)).
Proof.
  intros D L kk Eq Lo. assert (H : Halfway (h k) Front ToClient (c_here kk) (c_pos kk) (c_pos kk + pl_cli K (st_p K (h k)))) by (eapply client_look; eassumption).
  destruct (deeds_halfway h M k _ _ _ _ _ L H) as (A & B0 & C0). split; [exact A|]. intros x R. split; [exact (C0 eq_refl x R)|exact (B0 x R)].
Qed.
(** The two sides agree where such a part begins, and whose it is: the peer
    put a message there, for the same exchange, that is at least so long. *)
Theorem halfway_agrees h M k c w i a z : SDom h M -> k <= M -> Halfway (h k) c w i a z -> exists z' e, IV_deeds h M (TRDesync.Put (c, w) a z' e) /\ a < z <= z' /\
  match w with ToServer => IV_deeds h M (TRDesync.Asked ((c, w), a) (who c i)) | ToClient => IV_deeds h M (TRDesync.Made_at ((c, w), a) (asks c (h k) i)) end.
Proof.
  intros D L H. destruct w.
  - destruct (part_rsp h M D k c i a z (conj L H)) as (s & S & R & X). destruct (asked_seen_ h M k c D L) as (As & Ag). destruct X as [(p & t & fin & G & Q)|(g & -> & G & <- & <- & Q)].
    + eexists _, _. split; [eapply DH_did, D_gave; [exact G|exact S|lia]|]. split; [lia|]. eapply DH_did, D_made; [exact G|]. exact (proj1 (stands_ask h M k c _ 0 D L (As _ _ _ _ _ (proj2 G)))).
    + eexists _, _. split; [eapply DH_did, D_going; [exact G|exact S|lia]|]. split; [lia|]. eapply DH_did, D_made_on; [exact G|]. exact (proj1 (stands_ask h M k Front _ 0 D L (Ag _ (proj2 G)))).
  - destruct (part_ask h M D k c i a z (conj L H)) as (n & s & P & S & R & Lz). eexists _, _. split; [exact (DH_did _ _ _ (D_put _ _ _ _ _ _ _ P S))|]. split; [lia|]. exact (DH_did _ _ _ (D_asked _ _ _ _ _ _ P)).
Qed.
(** *** Nothing that a reader has read is left out (IV1012)

    [read_to] is the place that the reader itself has come to, whole messages
    and the part of the one in hand together ([DeltaPlaces.read_to]).  Every
    octet before it is taken, in a message that the reader got; one of a
    response is also used.  What lies beyond it waits in a buffer: no
    decision was made on it. *)
Theorem deeds_all_read h M k c w x : SDom h M -> k <= M -> x < read_to K qs c w (h k) ->
  exists i a z v, IV_deeds h M (TRDesync.Got (c, w) a z v) /\ a <= x < z /\ IV_took h M (c, w) x (who c i) /\ (w = ToClient -> IV_deeds h M (TRDesync.Used ((c, w), x) (who c i))).
Proof.
  intros D L Lx. assert (X : match w with
    | ToServer => exists i a e, Seen K B qs h M k (FTook c i a e) /\ a <= x < e
    | ToClient => (exists p i a e fin, Seen K B qs h M k (FRead c p i a e fin) /\ a <= x < e) \/ exists m j a l b n, c = Back /\ Seen K B qs h M k (FFramed m j a l b n) /\ a <= x < a + l + n
    end \/ exists i a z, Halfway (h k) c w i a z /\ a <= x < z) by (eapply read_all; eassumption).
  destruct X as [X|(i & a & z & H & R)]; [|destruct (deeds_halfway h M k _ _ _ _ _ L H) as (A1 & A2 & A3); exists i, a, z, false; repeat split; auto; lia].
  destruct w; [destruct X as [(p & i & a & e & fin & F & R)|(m & j & a & l & b & n & -> & F & R)]|destruct X as (i & a & e & F & R)]; pose proof (conj L F) as F'.
  - exists i, a, e, true. split; [exact (DH_did _ _ _ (D_read _ _ _ _ _ _ _ _ F'))|]. split; [exact R|]. split; [exact (TH_took _ _ _ _ _ (T_read _ _ _ _ _ _ _ _ _ F' R))|]. intros _. exact (DH_did _ _ _ (D_used _ _ _ _ _ _ _ _ _ F' R)).
  - exists j, a, (a + l + n), false. split; [exact (DH_did _ _ _ (D_reads _ _ _ _ _ _ _ _ F'))|]. split; [exact R|]. split; [exact (TH_took _ _ _ _ _ (T_pass _ _ _ _ _ _ _ _ _ F' R))|]. intros _. exact (DH_did _ _ _ (D_uses _ _ _ _ _ _ _ _ _ F' R)).
  - exists i, a, e, true. split; [exact (DH_did _ _ _ (D_took _ _ _ _ _ _ F'))|]. split; [exact R|]. split; [exact (TH_took _ _ _ _ _ (T_took _ _ _ _ _ _ _ F' R))|]. intros Q. discriminate Q.
Qed.
(** *** Taken: by the reader's own account

    An octet is taken when it lies in a request that the reader itself counts
    as read whole, or in a response of the reader's own log, or in what
    HAProxy has consumed of the response that it is passing on, or in the
    part of a message that the reader is at.  Nothing of the sender is in it. *)
Theorem took_request h M c x n : SDom h M -> IV_took h M (c, ToServer) x n <->
  (exists k i a e, k <= M /\ nth_error (own_spans K K0 c (h k)) i = Some (a, e) /\ a <= x < e /\ n = who c i) \/
  exists k i a z, k <= M /\ Halfway (h k) c ToServer i a z /\ a <= x < z /\ n = who c i.
Proof.
  intros D. split.
  - intros T0. inversion T0 as [l1 x1 n1 T|k c0 w0 i a z x0 (L & H) R]; subst; [left|right; exists k, i, a, z; auto]. inversion T as [| |k c0 i a e x0 F R]; subst. destruct F as (L & F). exists k, i, a, e. split; [exact L|]. split; [|auto]. apply (own_took_ h M k c i a e D L). exact F.
  - intros [(k & i & a & e & L & E & R & ->)|(k & i & a & z & L & H & R & ->)]; [|exact (TH_half _ _ _ _ _ _ _ _ _ (conj L H) R)]. apply (own_took_ h M k c i a e D L) in E. eapply TH_took, T_took; [split; [exact L|exact E]|exact R].
Qed.
Theorem took_response h M c x n : SDom h M -> IV_took h M (c, ToClient) x n <->
  (exists k p i a e fin, k <= M /\ nth_error (own_log K c (h k)) p = Some (RespEvents.Ev i fin (a, e)) /\ a <= x < e /\ n = who c i) \/
  (c = Back /\ exists k u, k <= M /\ st_c K (h k) = Some u /\ (let q := p_of K (h_s K (t_e K (at_t (h k)))) in p_pos q <= x < p_pos q + oh_len (cu_h u) + cu_k u /\ n = who Back (now_up q))) \/
  exists k i a z, k <= M /\ Halfway (h k) c ToClient i a z /\ a <= x < z /\ n = who c i.
Proof.
  intros D. split.
  - intros T0. inversion T0 as [l1 x1 n1 T|k c0 w0 i a z x0 (L & H) R]; subst; [|right; right; exists k, i, a, z; auto]. inversion T as [k c0 p i a e fin x0 F R|k m j a l b n0 x0 F R|]; subst; destruct F as (L & F).
    + left. exists k, p, i, a, e, fin. split; [exact L|]. split; [|auto]. apply (own_read_ h M k c p i a e fin D L). exact F.
    + right. left. split; [reflexivity|]. inversion F as [c0 f Vf| | | |u Eu|]; subst; [inversion Vf|]. exists k, u. split; [exact L|]. split; [exact Eu|]. cbn zeta. split; [exact R|reflexivity].
  - intros [(k & p & i & a & e & fin & L & E & R & ->)|[(-> & k & u & L & Eu & R & ->)|(k & i & a & z & L & H & R & ->)]]; [..|exact (TH_half _ _ _ _ _ _ _ _ _ (conj L H) R)].
    + apply (own_read_ h M k c p i a e fin D L) in E. eapply TH_took, T_read; [split; [exact L|exact E]|exact R].
    + eapply TH_took, T_pass; [split; [exact L|exact (SE_framed K B qs h M k u Eu)]|exact R].
Qed.
End GEN.
