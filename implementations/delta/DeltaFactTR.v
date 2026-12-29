(** * IV992 to IV998 (file DeltaFactTR): the facts of an implementation
      history in the words of SD 2.0

    The only file here, with its witness, that names SD 2.0
    ([TRCommon.fact], [TRDesync.deed]); no other file depends on it.

    - [Facts_IV h M J]: the facts for the core.  [Deeds_IV h M J]: the deeds
      for the desync that is defined by itself.  Both are taken from
      [DeltaFact.FactAt], each on its own.
    - [facts_iv_free]: they are the same for every joint execution of the
      history.  [facts_iv_kept]: a longer history keeps them.
    - [answers_there], [answers_going]: each response has the request that it
      answers among them.  [over_there]: a final one ends its exchange within
      HTTP.
    - [empty_core]: who claims a message without an octet changes no clause.

    No claim is made that they satisfy the core, or that a history is safe.
    What is missing is in docs/iv-xii-f.md.  No axiom. *)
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
From FvHttp Require TRCommon TRDesync.

(** ** The names

    A line is one way of one connection, a unit is an octet, and a message
    is where its first octet lies.  An exchange is a connection and the
    number of the request on it, as one number. *)
Definition line : Type := conn * dir.
Definition xid : Type := nat.
Definition who (c : conn) (i : nat) : xid := match c with Front => 2 * i | Back => 2 * i + 1 end.
Lemma who_one c i c' i' : who c i = who c' i' -> c = c' /\ i = i'.
Proof. destruct c, c'; cbn; intros E; (split; [first [reflexivity|exfalso; lia]|lia]). Qed.
Local Abbreviation tfact := (@TRCommon.fact xid line).
Local Abbreviation tdeed := (TRDesync.deed line).
Local Abbreviation req c := ((c, ToServer) : line).
Local Abbreviation rsp c := ((c, ToClient) : line).

Section OF.
(** [F k f]: at the moment [k], [f] is seen. *)
Variable F : nat -> ifact -> Prop.
(** Where the server has request [i] begin: behind the one before, as it read
    that. *)
Definition Stands (c : conn) (i a : nat) : Prop := i = 0 /\ a = 0 \/ exists k j a0, i = S j /\ F k (FTook c j a0 a).

(** *** For the core of SD 2.0 (IV992 to IV995)

    What a sender says of its message goes no farther than what was sent
    ([Nat.min]), and it is the whole only when all of it was. *)
Definition said_ext (z s : nat) (up : bool) : TRCommon.ext := if z <=? s then TRCommon.Whole else if up then TRCommon.Broken else TRCommon.Part.
Inductive Said : tfact -> Prop :=
| S_put k c i a n z : F k (FPut c i a n) -> F k (FSent c ToServer z) -> Said (TRCommon.Says (TRCommon.Claim (Some (who c i)) (req c) a (Nat.min (a + n) (length z)) (said_ext (a + n) (length z) false) true))
| S_took k c i a e : F k (FTook c i a e) -> Said (TRCommon.Says (TRCommon.Claim None (req c) a e TRCommon.Whole true))
| S_gave k c p i a t fin z : F k (FGave c p i a t fin) -> F k (FSent c ToClient z) -> a < length z ->
    Said (TRCommon.Says (TRCommon.Claim (Some (who c i)) (rsp c) a (Nat.min (a + length t) (length z)) (said_ext (a + length t) (length z) false) fin))
(** Closed before all of it was sent: it is broken, and that is for good. *)
| S_cut k c p i a t fin z : F k (FGave c p i a t fin) -> F k (FSent c ToClient z) -> F k (FShut c) -> a < length z -> length z < a + length t ->
    Said (TRCommon.Says (TRCommon.Claim (Some (who c i)) (rsp c) a (length z) TRCommon.Broken fin))
| S_going k g z : F k (FGoing g) -> F k (FSent Front ToClient z) -> go_at g < length z ->
    Said (TRCommon.Says (TRCommon.Claim (Some (who Front (go_no g))) (rsp Front) (go_at g) (Nat.min (go_at g + length (go_text g)) (length z)) (if go_up g then TRCommon.Broken else TRCommon.Part) (go_fin g)))
| S_read k c p i a e fin : F k (FRead c p i a e fin) -> Said (TRCommon.Says (TRCommon.Claim (Some (who c i)) (rsp c) a e TRCommon.Whole fin))
| S_reads k m j a l b n : F k (FFramed m j a l b n) -> Said (TRCommon.Says (TRCommon.Claim (Some (who Back j)) (rsp Back) a (a + l + n) TRCommon.Part true))
| S_answer k c p i a t fin q : F k (FGave c p i a t fin) -> Stands c i q -> Said (TRCommon.Answers (rsp c, a) (req c, q))
| S_answer_on k g q : F k (FGoing g) -> Stands Front (go_no g) q -> Said (TRCommon.Answers (rsp Front, go_at g) (req Front, q))
| S_over k c p i a t : F k (FGave c p i a t true) -> F k (FHttp c) -> Said (TRCommon.Exits (rsp c, a) false)
| S_over_read k c p i a e : F k (FRead c p i a e true) -> F k (FHttp c) -> Said (TRCommon.Exits (rsp c, a) false)
| S_relay k k' k'' p m rd md i a t fin j a' t' fin' : F k (FFrom p m rd md) -> F k' (FGave Front p i a t fin) -> F k'' (FGave Back m j a' t' fin') -> Said (TRCommon.Relays (rsp Front, a) (rsp Back, a'))
| S_relay_on k k' k'' g m rd md j a' t' fin' : F k (FFrom (go_nth g) m rd md) -> F k' (FGoing g) -> F k'' (FGave Back m j a' t' fin') -> Said (TRCommon.Relays (rsp Front, go_at g) (rsp Back, a'))
| S_fwd k k' i j a n q : F k (FFwd i j) -> F k' (FPut Back j a n) -> Stands Front i q -> Said (TRCommon.Relays (req Back, a) (req Front, q)).

(** *** For the desync that is defined by itself

    Taken from the same facts, and not from [Said]. *)
Definition done_of (z s : nat) (up : bool) : TRDesync.extent := if z <=? s then TRDesync.Over else if up then TRDesync.Cut else TRDesync.Open_.
Inductive Did : tdeed -> Prop :=
| D_put k c i a n z : F k (FPut c i a n) -> F k (FSent c ToServer z) -> Did (TRDesync.Put (req c) a (Nat.min (a + n) (length z)) (done_of (a + n) (length z) false))
| D_asked k c i a n : F k (FPut c i a n) -> Did (TRDesync.Asked (req c, a) (who c i))
| D_took k c i a e : F k (FTook c i a e) -> Did (TRDesync.Got (req c) a e true)
| D_gave k c p i a t fin z : F k (FGave c p i a t fin) -> F k (FSent c ToClient z) -> a < length z -> Did (TRDesync.Put (rsp c) a (Nat.min (a + length t) (length z)) (done_of (a + length t) (length z) false))
| D_cut k c p i a t fin z : F k (FGave c p i a t fin) -> F k (FSent c ToClient z) -> F k (FShut c) -> a < length z -> length z < a + length t -> Did (TRDesync.Put (rsp c) a (length z) TRDesync.Cut)
| D_going k g z : F k (FGoing g) -> F k (FSent Front ToClient z) -> go_at g < length z -> Did (TRDesync.Put (rsp Front) (go_at g) (Nat.min (go_at g + length (go_text g)) (length z)) (if go_up g then TRDesync.Cut else TRDesync.Open_))
| D_gave_on k c p i a t z : F k (FGave c p i a t false) -> F k (FSent c ToClient z) -> a < length z -> Did (TRDesync.Then_ false (rsp c, a) TRDesync.Goes_on)
| D_gave_over k c p i a t z : F k (FGave c p i a t true) -> F k (FSent c ToClient z) -> a < length z -> F k (FHttp c) -> Did (TRDesync.Then_ false (rsp c, a) TRDesync.Ends_)
| D_read k c p i a e fin : F k (FRead c p i a e fin) -> Did (TRDesync.Got (rsp c) a e true)
| D_read_on k c p i a e : F k (FRead c p i a e false) -> Did (TRDesync.Then_ true (rsp c, a) TRDesync.Goes_on)
| D_read_over k c p i a e : F k (FRead c p i a e true) -> F k (FHttp c) -> Did (TRDesync.Then_ true (rsp c, a) TRDesync.Ends_)
| D_used k c p i a e fin x : F k (FRead c p i a e fin) -> a <= x < e -> Did (TRDesync.Used (rsp c, x) (who c i))
| D_reads k m j a l b n : F k (FFramed m j a l b n) -> Did (TRDesync.Got (rsp Back) a (a + l + n) false)
| D_uses k m j a l b n x : F k (FFramed m j a l b n) -> a <= x < a + l + n -> Did (TRDesync.Used (rsp Back, x) (who Back j))
| D_made k c p i a t fin q : F k (FGave c p i a t fin) -> Stands c i q -> Did (TRDesync.Made_at (rsp c, a) (req c, q))
| D_made_on k g q : F k (FGoing g) -> Stands Front (go_no g) q -> Did (TRDesync.Made_at (rsp Front, go_at g) (req Front, q))
| D_passed k k' k'' p m rd md i a t fin j a' t' fin' q : F k (FFrom p m rd md) -> F k' (FGave Front p i a t fin) -> F k'' (FGave Back m j a' t' fin') -> Stands Front i q -> Did (TRDesync.Passed (rsp Front, a) (rsp Back, a') (req Front, q))
| D_passed_on k k' k'' g m rd md j a' t' fin' q : F k (FFrom (go_nth g) m rd md) -> F k' (FGoing g) -> F k'' (FGave Back m j a' t' fin') -> Stands Front (go_no g) q -> Did (TRDesync.Passed (rsp Front, go_at g) (rsp Back, a') (req Front, q))
| D_behalf k k' i j a n q : F k (FFwd i j) -> F k' (FPut Back j a n) -> Stands Front i q -> Did (TRDesync.Behalf (req Back, a) (req Front, q)).
(** Who claims a whole response: its sender, when it was generated to its
    end, or its receiver, when it read it whole. *)
Lemma whole_from x c0 : Said x -> forall c, x = TRCommon.Says c -> TRCommon.c_line c = (c0, ToClient) -> TRCommon.c_ext c = TRCommon.Whole ->
  (exists k p i t fin, F k (FGave c0 p i (TRCommon.c_from c) t fin)) \/ exists k p i e fin, F k (FRead c0 p i (TRCommon.c_from c) e fin).
Proof.
  intros S c Ec El Ew. destruct S; try discriminate Ec; injection Ec as <-; cbn in El, Ew |- *; try discriminate El; try discriminate Ew.
  - injection El as ->. left. eauto 8.
  - destruct (go_up g); discriminate Ew.
  - injection El as ->. right. eauto 8.
Qed.
End OF.

(** *** A message without an octet changes no clause of the core

    So nothing is lost by leaving out the requests that an execution has
    begun and of which no octet was sent ([DeltaFact.start_choice]): whoever
    claims such a message, the core holds or fails as before. *)
Definition With_empty (P : tfact -> Prop) (f : tfact) : Prop := P f \/ exists c, f = TRCommon.Says c /\ TRCommon.c_to c <= TRCommon.c_from c.
Theorem empty_core P : TRCommon.Core (With_empty P) <-> TRCommon.Core P.
Proof.
  assert (S0 : forall c, With_empty P (TRCommon.Says c) -> TRCommon.c_from c < TRCommon.c_to c -> P (TRCommon.Says c)) by (intros c [H|(d & Q & L)] Lc; [exact H|injection Q as <-; lia]).
  assert (N : forall f, (forall c, f <> TRCommon.Says c) -> With_empty P f -> P f) by (intros f Nf [H|(d & Q & _)]; [exact H|destruct (Nf _ Q)]).
  split; [intros H; eapply TRCommon.core_less; [|exact H]; intros f X; left; exact X|]. intros H. destruct H as [H1 H2 H3 H4 H5]. constructor.
  - intros c d A B (Li & M). apply H1; [apply S0; [exact A|lia]|apply S0; [exact B|lia]|split; assumption].
  - intros m q c d x y A B D Ec Ed Sc Sd. apply (H2 m q c d x y); auto. apply N; [discriminate|exact A].
  - intros m q r A R. destruct (H3 m q r) as (K1 & K2); [apply N; [discriminate|exact A]|apply N; [discriminate|exact R]|]. split; [intros X; apply K1; apply N; [discriminate|exact X]|].
    intros q' A'. destruct (K2 q') as (K3 & K4); [apply N; [discriminate|exact A']|]. split; [intros X; apply K3; apply N; [discriminate|exact X]|]. intros q0 X. apply K4. apply N; [discriminate|exact X].
  - intros m c X A Em Sc. apply (H4 m c); auto. apply N; [discriminate|exact X].
  - intros m b b' A B. apply (H5 m); apply N; try discriminate; assumption.
Qed.


(** More facts, more of these. *)
Lemma stands_more (F F' : nat -> ifact -> Prop) c i a : (forall k f, F k f -> F' k f) -> Stands F c i a -> Stands F' c i a.
Proof. intros H [X|(k & j & a0 & E & X)]; [left; exact X|right; exists k, j, a0; auto]. Qed.
Theorem said_more (F F' : nat -> ifact -> Prop) x : (forall k f, F k f -> F' k f) -> Said F x -> Said F' x.
Proof. intros H S. destruct S; [eapply S_put|eapply S_took|eapply S_gave|eapply S_cut|eapply S_going|eapply S_read|eapply S_reads|eapply S_answer|eapply S_answer_on|eapply S_over|eapply S_over_read|eapply S_relay|eapply S_relay_on|eapply S_fwd]; eauto using stands_more. Qed.
Theorem did_more (F F' : nat -> ifact -> Prop) x : (forall k f, F k f -> F' k f) -> Did F x -> Did F' x.
Proof. intros H S. destruct S; [eapply D_put|eapply D_asked|eapply D_took|eapply D_gave|eapply D_cut|eapply D_going|eapply D_gave_on|eapply D_gave_over|eapply D_read|eapply D_read_on|eapply D_read_over|eapply D_used|eapply D_reads|eapply D_uses|eapply D_made|eapply D_made_on|eapply D_passed|eapply D_passed_on|eapply D_behalf]; eauto using stands_more. Qed.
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

(** ** Of an implementation history *)
Definition Upto (h : nat -> str) (J : sjoint) (M k : nat) (f : ifact) : Prop := k <= M /\ FactAt K qs h J k f.
Definition Facts_IV (h : nat -> str) (M : nat) (J : sjoint) : tfact -> Prop := Said (Upto h J M).
Definition Deeds_IV (h : nat -> str) (M : nat) (J : sjoint) : tdeed -> Prop := Did (Upto h J M).
Lemma upto_free h M J1 J2 k f : SDom h M -> SJRel h M J1 -> SJRel h M J2 -> Upto h J1 M k f -> Upto h J2 M k f.
Proof. intros D A1 A2 (L & X). split; [exact L|]. assert (Q : FactAt K qs h J1 k f <-> FactAt K qs h J2 k f) by (eapply facts_free; eassumption). apply Q. exact X. Qed.
(** Whichever execution is chosen for the history, the facts are the same
    (IV998). *)
Theorem facts_iv_free h M J1 J2 : SDom h M -> SJRel h M J1 -> SJRel h M J2 -> (forall x, Facts_IV h M J1 x <-> Facts_IV h M J2 x) /\ forall x, Deeds_IV h M J1 x <-> Deeds_IV h M J2 x.
Proof.
  intros D A1 A2. split; intros x; split; first [apply said_more|apply did_more]; intros k f; apply upto_free; assumption.
Qed.
(** As the history goes on there are more of them, and none is gone. *)
Theorem facts_iv_kept h M J h' M' J' : SDom h M -> SJRel h M J -> SDom h' M' -> SJRel h' M' J' -> Same_hist K h h' M -> M <= M' ->
  (forall x, Facts_IV h M J x -> Facts_IV h' M' J' x) /\ forall x, Deeds_IV h M J x -> Deeds_IV h' M' J' x.
Proof.
  intros D A D' A' Sp L. assert (X : exists J1, SExtends J J1 /\ SJRel h' M' J1) by (eapply sjoint_on; eassumption). destruct X as (J1 & X1 & A1).
  assert (H : forall k f, Upto h J M k f -> Upto h' J' M' k f).
  { intros k f (Lk & X). apply (upto_free h' M' J1 J'); auto. split; [lia|]. assert (Q : FactAt K qs h' J1 k f <-> FactAt K qs h J k f) by (eapply facts_kept; eassumption). apply Q. exact X. }
  split; intros x; [apply said_more|apply did_more]; exact H.
Qed.
(** The exchange of each final response is over within HTTP. *)
Theorem over_there h M J k c p i a t : SDom h M -> SJRel h M J -> Upto h J M k (FGave c p i a t true) -> Facts_IV h M J (TRCommon.Exits (rsp c, a) false).
Proof.
  intros D A (L & F). assert (X : FactAt K qs h J k (FHttp c)) by (eapply stays_http; eassumption). eapply S_over; (split; [exact L|]); [exact F|exact X].
Qed.
(** *** Every response has its request, and what is not there

    Each response that is generated or under way, on both connections, is an
    answer to a request that begins at a place the facts give. *)
Theorem answers_there h M J k c p i a t fin : SDom h M -> SJRel h M J -> Upto h J M k (FGave c p i a t fin) -> exists q, Facts_IV h M J (TRCommon.Answers (rsp c, a) (req c, q)).
Proof.
  intros D A (L & F). assert (X : Asked_by K qs h J k c i) by (eapply gave_asked; eassumption). destruct X as [->|(j & a0 & e & -> & X)].
  - exists 0. eapply S_answer; [split; [exact L|exact F]|left; auto].
  - exists e. eapply S_answer; [split; [exact L|exact F]|right; exists k, j, a0; split; [reflexivity|split; [exact L|exact X]]].
Qed.
Theorem answers_going h M J k g : SDom h M -> SJRel h M J -> Upto h J M k (FGoing g) -> exists q, Facts_IV h M J (TRCommon.Answers (rsp Front, go_at g) (req Front, q)).
Proof.
  intros D A (L & F). assert (X : Asked_by K qs h J k Front (go_no g)) by (eapply going_asked; eassumption). destruct X as [E|(j & a0 & e & E & X)].
  - exists 0. eapply S_answer_on; [split; [exact L|exact F]|left; auto].
  - exists e. eapply S_answer_on; [split; [exact L|exact F]|right; exists k, j, a0; split; [exact E|split; [exact L|exact X]]].
Qed.
End GEN.
