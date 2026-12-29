(** * IV1005 to IV1008 (file DeltaLaid): how the facts of a history lie

    [Laid F M] says of facts [DeltaFact.ifact] at the moments up to [M]:
    messages with different numbers do not share an octet, a message that is
    read is one that was generated, from the first octet to the last, what
    HAProxy passes on is a part of a response of nginx, a forwarded request
    has one origin, and every octet that was sent or has come is in a message
    ([ld_all]).

    [laid]: the facts of every history of the domain, with any joint
    execution of it, lie so.  No fact is taken away for that, and nothing of
    a security definition is named here.  No axiom. *)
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
(** ** The order of the messages

    [F k f]: at the moment [k], [f] is seen; [M] is the last moment.  Two
    messages of one direction are one or lie apart, in the order of their
    numbers; what is read was generated, or sent, and with the same ends; and
    each message that was forwarded has one origin.  All of it is about the
    facts of an implementation history, and no word of it is from SD 2.0. *)
Section REC.
Variables (F : nat -> ifact -> Prop) (M : nat).
Definition Order (p a l p' a' l' : nat) : Prop := p < p' /\ a + l <= a' \/ p' < p /\ a' + l' <= a.
Record Laid : Prop := mkLaid {
  ld_ask : forall k k' c i a n i' a' n', F k (FPut c i a n) -> F k' (FPut c i' a' n') -> 0 < n /\ (i = i' /\ a = a' /\ n = n' \/ Order i a n i' a' n');
  ld_first : forall k c a n, F k (FPut c 0 a n) -> a = 0;
  ld_low : forall k c i j a n, F k (FPut c i a n) -> j < i -> exists a' n', F k (FPut c j a' n');
  ld_next : forall k k' c i a e a' n, F k (FTook c i a e) -> F k' (FPut c (S i) a' n) -> a' = e;
  ld_took : forall k c i a e, F k (FTook c i a e) -> a < e /\ F k (FPut c i a (e - a)) /\ exists z, F k (FSent c ToServer z) /\ e <= length z;
  ld_out : forall k c i a n, F k (FPut c i a n) -> exists z, F k (FSent c ToServer z) /\ a < length z;
  ld_rsp : forall k k' c p i a t fin p' i' a' t' fin', F k (FGave c p i a t fin) -> F k' (FGave c p' i' a' t' fin') ->
    0 < length t /\ (p = p' /\ i = i' /\ a = a' /\ t = t' /\ fin = fin' \/ Order p a (length t) p' a' (length t'));
  ld_way : forall k k' g p i a t fin, F k (FGoing g) -> F k' (FGave Front p i a t fin) ->
    0 < length (go_text g) /\ (p = go_nth g /\ i = go_no g /\ a = go_at g /\ fin = go_fin g /\ length (go_text g) <= length t /\ go_up g = false \/ Order p a (length t) (go_nth g) (go_at g) (length (go_text g)));
  ld_ways : forall k k' g g', F k (FGoing g) -> F k' (FGoing g') ->
    0 < length (go_text g) /\ (go_nth g = go_nth g' /\ go_no g = go_no g' /\ go_at g = go_at g' /\ go_fin g = go_fin g' \/ Order (go_nth g) (go_at g) (length (go_text g)) (go_nth g') (go_at g') (length (go_text g')));
  ld_read : forall k c p i a e fin, F k (FRead c p i a e fin) -> exists t, F k (FGave c p i a t fin) /\ e = a + length t;
  ld_framed : forall k m j a l b n, F k (FFramed m j a l b n) -> 0 < l /\ exists t, F k (FGave Back m j a t true) /\ l + n <= length t;
  ld_fwd : forall k k' i i' j, F k (FFwd i j) -> F k' (FFwd i' j) -> i = i';
  ld_from : forall k k' k'' p m rd md i a t fin j a' t' fin', F k (FFrom p m rd md) -> F k' (FGave Front p i a t fin) -> F k'' (FGave Back m j a' t' fin') -> exists k0, F k0 (FFwd i j);
  ld_from_way : forall k k' k'' g m rd md j a' t' fin', F k (FFrom (go_nth g) m rd md) -> F k' (FGoing g) -> F k'' (FGave Back m j a' t' fin') -> exists k0, F k0 (FFwd (go_no g) j);
  ld_stays : forall k c p i a t fin, F k (FGave c p i a t fin) -> F M (FGave c p i a t fin);
  ld_come : exists zf zb, F M (FSent Front ToClient zf) /\ F M (FSent Back ToClient zb) /\
    (forall k p i a e fin, F k (FRead Front p i a e fin) -> e <= length zf) /\ (forall k p i a e fin, F k (FRead Back p i a e fin) -> e <= length zb) /\
    forall k m j a l b n, F k (FFramed m j a l b n) -> a + l + n <= length zb;
  ld_shut : forall k k' c z z', F k (FShut c) -> F k (FSent c ToClient z) -> F k' (FSent c ToClient z') -> length z' <= length z;
  ld_all : forall k c w z, F k (FCame c w z) -> exists z', F k (FSent c w z') /\ length z <= length z' /\ forall x, x < length z' ->
    match w with
    | ToServer => exists i a n, F k (FPut c i a n) /\ a <= x < a + n
    | ToClient => (exists p i a t fin, F k (FGave c p i a t fin) /\ a <= x < a + length t) \/ exists g, c = Front /\ F k (FGoing g) /\ go_at g <= x < go_at g + length (go_text g)
    end }.
End REC.
Lemma laid_same (F G : nat -> ifact -> Prop) M : (forall k f, G k f <-> F k f) -> Laid F M -> Laid G M.
Proof. intros E [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l18 l17]. assert (U : forall k f, G k f -> F k f) by (intros k f; apply E). assert (V : forall k f, F k f -> G k f) by (intros k f; apply E). clear E. constructor.
  - eauto.
  - eauto.
  - intros k c i j a n P Lj. destruct (l3 _ _ _ _ _ _ (U _ _ P) Lj) as (a' & n' & X). eauto.
  - eauto.
  - intros k c i a e T. destruct (l5 _ _ _ _ _ (U _ _ T)) as (X & Y & z & Z & Lz). eauto 8.
  - intros k c i a n P. destruct (l6 _ _ _ _ _ (U _ _ P)) as (z & Z & Lz). eauto.
  - eauto.
  - eauto.
  - eauto.
  - intros k c p i a e fin R. destruct (l10 _ _ _ _ _ _ _ (U _ _ R)) as (t & X & Y). eauto.
  - intros k m j a l b n R. destruct (l11 _ _ _ _ _ _ _ (U _ _ R)) as (X & t & Y & Z). eauto 8.
  - eauto.
  - intros k k' k'' p m rd md i a t fin j a' t' fin' R S T. destruct (l13 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (U _ _ R) (U _ _ S) (U _ _ T)) as (k0 & X). eauto.
  - intros k k' k'' g m rd md j a' t' fin' R S T. destruct (l14 _ _ _ _ _ _ _ _ _ _ _ (U _ _ R) (U _ _ S) (U _ _ T)) as (k0 & X). eauto.
  - intros k c p i a t fin R. apply V. exact (l15 _ _ _ _ _ _ _ (U _ _ R)).
  - destruct l16 as (zf & zb & A1 & A2 & A3 & A4 & A5). exists zf, zb. repeat split; eauto.
  - eauto.
  - intros k c w z R. destruct (l17 _ _ _ _ (U _ _ R)) as (z' & A1 & A2 & A3). exists z'. split; [auto|]. split; [exact A2|]. intros x Lx. specialize (A3 x Lx). destruct w.
    + destruct A3 as [(p & i & a & t & fin & X & Y)|(g & X & Y & Z)]; [left; exists p, i, a, t, fin; auto|right; exists g; auto].
    + destruct A3 as (i & a & n & X & Y). exists i, a, n. auto.
Qed.
Lemma order_nth us i j u v : nth_error us i = Some u -> nth_error us j = Some v -> i = j \/ Order i (at_us us i) (length u) j (at_us us j) (length v).
Proof.
  intros A B. unfold Order. destruct (Nat.lt_trichotomy i j) as [Q|[Q|Q]]; [right; left|left; exact Q|right; right]; (split; [exact Q|]); [rewrite <- (at_us_S _ _ _ A)|rewrite <- (at_us_S _ _ _ B)]; apply at_mono; exact Q.
Qed.
Lemma put_from us s i a n : In (i, a, n) (put_ us s) -> exists u, nth_error us i = Some u /\ a = at_us us i /\ n = length u /\ a < s.
Proof.
  unfold put_. intros I. apply filter_In in I as (I & Lo). cbn [fst snd] in Lo. apply Nat.ltb_lt in Lo. apply in_map_iff in I as ((j & u) & Q & I). injection Q as <- <- <-. cbn [fst snd] in *. exists u.
  apply In_nth_error in I as (k & Ek). assert (Lk : k < length us) by (apply nth_lt in Ek; rewrite num_len in Ek; exact Ek). destruct (nth_some _ _ Lk) as (v & Ev). pose proof (eq_trans (eq_sym Ek) (num_nth us k v Ev)) as Q. injection Q as -> ->. auto.
Qed.
Lemma put_there us s i u : nth_error us i = Some u -> at_us us i < s -> In (i, at_us us i, length u) (put_ us s).
Proof. intros E Lo. unfold put_. apply filter_In. split; [|apply Nat.ltb_lt; exact Lo]. apply in_map_iff. exists (i, u). split; [reflexivity|]. exact (nth_error_In _ _ (num_nth _ _ _ E)). Qed.
(** Each place of the first octets is within a text. *)
Lemma at_find us x : x < length (concat us) -> exists i u, nth_error us i = Some u /\ at_us us i <= x < at_us us i + length u.
Proof.
  induction us as [|u us IH] using rev_ind; intros Lx; [cbn in Lx; lia|]. rewrite concat_app, length_app in Lx. cbn [concat] in Lx. rewrite app_nil_r in Lx. destruct (Nat.lt_ge_cases x (length (concat us))) as [Lo|Hi].
  - destruct (IH Lo) as (i & v & E & R). exists i, v. split; [exact (nth_old _ _ _ _ E)|]. rewrite at_us_old by (apply Nat.lt_le_incl; exact (nth_lt _ _ _ E)). exact R.
  - exists (length us), u. split; [rewrite nth_error_app2, Nat.sub_diag by apply le_n; reflexivity|]. rewrite at_us_old by apply le_n. unfold at_us. rewrite firstn_all. split; [exact Hi|exact Lx].
Qed.
(** *** The trace of the execution to the client: a response under way stays
        that one, until it is finished; one that was given up stays so *)
Definition Goes_to (x x' : gen) (t : list iev) : Prop :=
  match x with
  | Idle => True
  | Stopped op => x' = Stopped op /\ igens t = []
  | Open op => exists op', op_num op' = op_num op /\ op_at op' = op_at op /\ rsp_status (op_rsp op') = rsp_status (op_rsp op) /\ (exists v, op_text op' = op_text op ++ v) /\
      ((x' = Open op' \/ x' = Stopped op') /\ igens t = [] \/ exists l, igens t = op_inst op' [] :: l)
  end.
Lemma goes_on hd g c d t0 y : HXGrow.IRun hd g c d t0 y -> forall t z, HXGrow.IRun hd g c d (t0 ++ t) z -> Goes_to (i_gen y) (i_gen z) t.
Proof.
  intros R0 t. induction t as [|e t IH] using rev_ind; intros z R.
  - rewrite app_nil_r in R. pose proof (run_gen _ _ _ _ _ _ R0) as E1. pose proof (run_gen _ _ _ _ _ _ R) as E2. rewrite E1 in E2. rewrite <- E2. destruct (i_gen y) as [|op|op]; cbn; [exact Logic.I| |auto]. exists op. do 3 (split; [reflexivity|]). split; [exists []; symmetry; apply app_nil_r|]. left. auto.
  - rewrite app_assoc in R. destruct (HXGrow.irun_last _ _ _ _ _ _ _ R) as (w & Rw & S). specialize (IH w Rw).
    destruct (i_gen y) as [|op|op]; cbn [Goes_to] in *; [exact Logic.I| |].
    + destruct IH as (op' & N1 & N2 & N3 & (v & Tx) & [(X & Ig)|(l & Ig)]).
      * assert (Ie : igens (t ++ [e]) = igens [e]) by (unfold igens in *; rewrite flat_map_app, Ig; reflexivity).
        inversion S as [b x e0 b' Go _|k s op0 u _ _|k s op0 v0 u _|k s op0 _|b op0 _]; subst; cbn [i_gen] in *.
        -- exists op'. do 3 (split; [assumption|]). split; [eauto|]. left. split; [exact X|]. rewrite Ie. unfold igens. cbn [flat_map ev_igens]. rewrite app_nil_r. destruct X as [-> | ->]; cbn [HXGrow.Goes] in Go; [destruct Go as (Go & _)|]; destruct e0; try reflexivity; try discriminate Go; match goal with e : xev |- _ => destruct e end; try reflexivity; discriminate Go.
        -- destruct X; discriminate.
        -- destruct X as [X|X]; [|discriminate X]. injection X as ->. exists (grown op' v0). do 3 (split; [assumption|]). split; [exists (v ++ v0); unfold op_text in *; cbn [grown op_head op_body]; rewrite !app_assoc, Tx; reflexivity|]. left. split; [left; reflexivity|]. rewrite Ie. reflexivity.
        -- destruct X as [X|X]; [|discriminate X]. injection X as ->. exists op'. do 3 (split; [assumption|]). split; [eauto|]. right. exists []. rewrite Ie. reflexivity.
        -- destruct X as [X|X]; [|discriminate X]. injection X as ->. exists op'. do 3 (split; [assumption|]). split; [eauto|]. left. split; [right; reflexivity|]. rewrite Ie. reflexivity.
      * exists op'. do 3 (split; [assumption|]). split; [eauto|]. right. unfold igens in *. rewrite flat_map_app, Ig. eexists. reflexivity.
    + destruct IH as (X & Ig). assert (Ie : igens (t ++ [e]) = igens [e]) by (unfold igens in *; rewrite flat_map_app, Ig; reflexivity).
      inversion S as [b x e0 b' Go _|k s op0 u _ _|k s op0 v0 u _|k s op0 _|b op0 _]; subst; cbn [i_gen] in *; try discriminate X. split; [exact X|]. rewrite Ie. unfold igens. cbn [flat_map ev_igens]. rewrite app_nil_r. rewrite X in Go. cbn [HXGrow.Goes] in Go. destruct e0; try reflexivity; try discriminate Go; match goal with e : xev |- _ => destruct e end; try reflexivity; discriminate Go.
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
Local Abbreviation FA := (FactAt K qs).
Lemma parts_at h M k : SDom h M -> k <= M -> FRun (h k) /\ Env2 (at_t (h k)) /\ TRun (at_t (h k)).
Proof. intros D L. assert (R : FRun (h k)) by (eapply sdom_run; eassumption). split; [exact R|]. split; [eapply sdom_env; eassumption|]. eapply forgets_run. eapply RplyStream.under. exact R. Qed.
(** *** The texts on each connection *)
Definition ask_l (c : conn) (s : str) : list bytes := match c with Front => map ser qs | Back => otexts K qs (at_t s) end.
Definition ask_n (c : conn) (s : str) : nat := match c with Front => length (h_c K (t_e K (at_t s))) | Back => length (sent_of K (h_s K (t_e K (at_t s)))) end.
Definition rsp_l (c : conn) (s : str) : list (nat * bool * bytes) := match c with Front => firstn (made s + if dropped K s then 1 else 0) (out_items K s ++ last_item K s) | Back => up_items K (at_t s) end.
Lemma put_is h M J k c i a n : SDom h M -> SJRel h M J -> k <= M -> FA h J k (FPut c i a n) <-> exists u, nth_error (ask_l c (h k)) i = Some u /\ a = at_us (ask_l c (h k)) i /\ n = length u /\ a < ask_n c (h k).
Proof.
  intros D A L. assert (E : v_put (match c with Front => down_view J k | Back => up_view J k end) = put_ (ask_l c (h k)) (ask_n c (h k))).
  { destruct c; [assert (Q : down_view J k = down_state K B qs (h k)) by (eapply down_view_is; eassumption)|assert (Q : up_view J k = up_state K qs (h k)) by (eapply up_view_is; eassumption)]; rewrite Q; reflexivity. }
  split.
  - intros F. inversion F as [c0 f Vf| | | | |]; subst. inversion Vf as [| | | |i0 a0 n0 I| | | | | |]; subst. rewrite E in I. exact (put_from _ _ _ _ _ I).
  - intros (u & Eu & -> & -> & Lo). apply (FA_view _ _ _ _ _ c). apply VF_put. rewrite E. exact (put_there _ _ _ _ Eu Lo).
Qed.
Lemma gave_is h M J k c p i a t fin : SDom h M -> SJRel h M J -> k <= M -> FA h J k (FGave c p i a t fin) <-> nth_error (rsp_l c (h k)) p = Some (i, fin, t) /\ a = at_us (txs (rsp_l c (h k))) p.
Proof.
  intros D A L. assert (E : v_gave (match c with Front => down_view J k | Back => up_view J k end) = gave_ (rsp_l c (h k)) (length (rsp_l c (h k)))).
  { destruct c; [assert (Q : down_view J k = down_state K B qs (h k)) by (eapply down_view_is; eassumption)|assert (Q : up_view J k = up_state K qs (h k)) by (eapply up_view_is; eassumption)]; rewrite Q; [|reflexivity]. cbn [down_state v_gave rsp_l].
    set (l := out_items K (h k) ++ last_item K (h k)). set (n := made (h k) + _). unfold gave_. rewrite firstn_all. unfold txs. apply map_ext_in. intros (j & x) I. cbn [fst snd]. f_equal. f_equal. f_equal. rewrite <- firstn_map. apply num_low in I. cbn [fst] in I. unfold at_us. rewrite firstn_firstn, Nat.min_l; [reflexivity|]. rewrite length_firstn in I. lia. }
  split.
  - intros F. inversion F as [c0 f Vf| | | | |]; subst. inversion Vf as [| | | | | |p0 i0 a0 t0 f0 N| | | |]; subst. rewrite E in N. apply gave_from in N as (_ & (((x1 & x2) & x3) & Ex & Q)). cbn [fst snd] in Q. injection Q as -> -> -> ->. auto.
  - intros (Eu & ->). apply (FA_view _ _ _ _ _ c). apply VF_gave. rewrite E. exact (gave_nth _ _ _ _ (nth_lt _ _ _ Eu) Eu).
Qed.
Lemma ask_full h M J k c u : SDom h M -> SJRel h M J -> k <= M -> In u (ask_l c (h k)) -> 0 < length u.
Proof.
  intros D A L I. destruct (parts_at h M k D L) as (R & E0 & Rt). assert (N : u <> []); [|destruct u; [congruence|cbn; lia]]. destruct c.
  - cbn [ask_l] in I. assert (Hq : DeltaDuo.Asks sd rqs head_size) by (eapply asks_d; eassumption). apply in_map_iff in I as (q & <- & I). destruct (Hq (q, ser q)) as (O & _); [unfold asks_of; apply in_map_iff; exists q; auto|]. exact (proj1 O).
  - destruct (sr_up _ _ _ _ _ _ _ _ _ _ _ A k L) as (ps & es & Ls & _). cbn [ask_l] in I. rewrite <- (ls_text _ _ _ _ _ Ls) in I. apply in_map_iff in I as (p & <- & I). destruct (ls_req _ _ _ _ _ Ls p I) as (O & _). exact (proj1 O).
Qed.
Lemma head_some ka h0 b : 0 < length (head_text ka h0 ++ b).
Proof. unfold head_text, hap_text, resp_text. cbn. lia. Qed.
Lemma rsp_full h M J k c x : SDom h M -> SJRel h M J -> k <= M -> In x (rsp_l c (h k)) -> 0 < length (snd x).
Proof.
  intros D A L I. destruct (parts_at h M k D L) as (R & E0 & Rt). assert (Sy : forall ps es j it, DeltaDuo.Says ps es -> nth_error es j = Some it -> 0 < length (i_txt it)).
  { intros ps es j it Hs Ei. destruct (Hs j it Ei) as (_ & (q & _ & O) & _). apply HFExpect.rspoctets_nonempty in O. destruct (i_txt it); [congruence|cbn; lia]. }
  destruct c.
  - cbn [rsp_l] in I. assert (I' : In x (out_items K (h k) ++ last_item K (h k))) by (rewrite <- (firstn_skipn (made (h k) + if dropped K (h k) then 1 else 0)); apply in_or_app; left; exact I). clear I. apply in_app_or in I' as [I|I].
    + assert (W : exists es, Wa (at_t (h k)) es) by (eapply wrote_there; eassumption). destruct W as (es & W). assert (Hs : DeltaDuo.Says rqs es) by (eapply says_d; [..|exact W]; eassumption). assert (Oi : map itx es = out_items K (h k)) by (eapply out_is; eassumption).
      rewrite <- Oi in I. apply in_map_iff in I as (it & <- & I). apply In_nth_error in I as (j & Ej). exact (Sy _ _ _ _ Hs Ej).
    + unfold last_item in I. destruct (st_c K (h k)) as [c|]; [|destruct I]. destruct I as [<-|[]]. cbn [snd]. apply head_some.
  - destruct (sr_up _ _ _ _ _ _ _ _ _ _ _ A k L) as (ps & es & Ls & _). assert (Hs : DeltaDuo.Says ps es) by (eapply says_t; eassumption). cbn [rsp_l] in I. unfold up_items in I. apply in_map_iff in I as (te & <- & I). apply In_nth_error in I as (j & Ej). cbn [snd].
    destruct (forall2_fwd _ _ _ (ls_item _ _ _ _ _ Ls) j te Ej) as (it & Ei & (_ & _ & T & _)). rewrite <- T. exact (Sy _ _ _ _ Hs Ei).
Qed.
(** What came was sent. *)
Lemma came_sent h M J k c w z : SDom h M -> SJRel h M J -> k <= M -> FA h J k (FCame c w z) -> exists z', FA h J k (FSent c w z') /\ length z <= length z'.
Proof.
  intros D A L F. destruct (parts_at h M k D L) as (R & E0 & Rt). inversion F as [c0 f Vf| | | | |]; subst.
  assert (Ed : down_view J k = down_state K B qs (h k)) by (eapply down_view_is; eassumption). assert (Eu : up_view J k = up_state K qs (h k)) by (eapply up_view_is; eassumption).
  assert (W : exists es, Wa (at_t (h k)) es) by (eapply wrote_there; eassumption). destruct W as (es & W). assert (Fd : DeltaDuo.Fits rqs head_size es (down_count K B (at_t (h k)))) by (eapply fits_d; eassumption).
  destruct (sr_up _ _ _ _ _ _ _ _ _ _ _ A k L) as (ps & eu & Ls & _). assert (Fu : DeltaDuo.Fits ps head_size eu (up_count K qs (at_t (h k)))) by (eapply fits_t; [..|exact Rt|exact E0|exact Ls]; eassumption).
  destruct Fd as [(F1 & _) _ _ _ _ _ _]. destruct Fu as [(G1 & _) _ _ _ _ _ ((_ & G2) & _)]. cbn [up_count down_count u_in u_sent u_ar u_wr] in *.
  inversion Vf; subst; destruct c; rewrite ?Ed, ?Eu.
  - eexists. split; [apply (FA_view _ _ _ _ _ Front); cbn iota; rewrite Ed; apply VF_ask|]. exact F1.
  - eexists. split; [apply (FA_view _ _ _ _ _ Back); cbn iota; rewrite Eu; apply VF_ask|]. cbn [up_state v_asked v_ask]. rewrite length_firstn. refine (Nat.le_trans _ _ _ (Nat.le_min_l _ _) _). exact G1.
  - eexists. split; [apply (FA_view _ _ _ _ _ Front); cbn iota; rewrite Ed; apply VF_rsp|]. cbn [down_state v_got v_rsp]. assert (O : length (c_got (t_k K (at_t (h k)))) <= st_got K (h k) <= st_out K (h k) /\ st_out K (h k) <= length (text (h k)) /\ (st_shut K (h k) = true -> st_c K (h k) <> None -> st_fate K (h k) <> RplyStream.Runs) /\ (st_ceof K (h k) = true -> st_shut K (h k) = true /\ st_got K (h k) = st_out K (h k))) by (eapply outs_s; exact R).
    destruct O as (O1 & _). rewrite !length_firstn. lia.
  - eexists. split; [apply (FA_view _ _ _ _ _ Back); cbn iota; rewrite Eu; apply VF_rsp|]. exact G2.
Qed.
(** What was sent stays, and more may come behind it. *)
Lemma sent_on h J k k' c w z : k <= k' -> FA h J k (FSent c w z) -> exists z', FA h J k' (FSent c w z') /\ length z <= length z'.
Proof.
  intros L F. inversion F as [c0 f Vf| | | | |]; subst. assert (O : forall l y, exists v, outs w (l ++ y) = outs w l ++ v) by (intros l y; unfold HFXOctets.outs; rewrite flat_map_app; eauto).
  destruct c.
  - destruct (part_more cap (sj_client J) k k' L) as (y & Ey). destruct (O (wire (part_to (sj_client J) k)) (wire y)) as (v & Ev). exists (outs w (wire (part_to (sj_client J) k')) ). split; [apply (FA_view _ _ _ _ _ Front); cbn iota; unfold down_view, view_x; destruct w; [eapply VF_rsp|eapply VF_ask]|].
    rewrite Ey, wire_app, Ev, length_app. inversion Vf; subst; cbn [down_view view_x v_ask v_rsp]; lia.
  - destruct (part_more cap (sj_origin J) k k' L) as (y & Ey). destruct (O (part_to (sj_origin J) k) y) as (v & Ev). exists (outs w (part_to (sj_origin J) k')). split; [apply (FA_view _ _ _ _ _ Back); cbn iota; unfold up_view, view_x; destruct w; [eapply VF_rsp|eapply VF_ask]|].
    rewrite Ey, Ev, length_app. inversion Vf; subst; cbn [up_view view_x v_ask v_rsp]; lia.
Qed.
(** *** One moment for all *)
Lemma late h M J k f : k <= M -> Lasting f -> FA h J k f -> FA h J M f.
Proof. intros L La F. apply (done_stays K cap qs h J k M f); assumption. Qed.
Lemma way_state h M J k g : SDom h M -> SJRel h M J -> k <= M -> FA h J k (FGoing g) -> exists c, st_c K (h k) = Some c /\ begun (h k) = true /\ dropped K (h k) = false /\
  g = Going_ (made (h k)) (no_of K (h k)) (wr0 (at_t (h k))) (the_part K (st_p K (h k)) c) true (match st_fate K (h k) with RplyStream.Runs => false | _ => true end).
Proof.
  intros D A L F. inversion F as [c0 f Vf|g0 G| | | |]; subst; [inversion Vf|]. assert (Q : going_view J k = going_state K (h k)) by (eapply going_view_is; eassumption). rewrite Q in G. unfold going_state in G. destruct (st_c K (h k)) as [c|]; [|discriminate G].
  destruct (begun (h k)); [|discriminate G]. destruct (dropped K (h k)) eqn:Dr; [discriminate G|]. injection G as <-. eauto.
Qed.
(** The octets of the responses that HAProxy finished lie before those of
    the one under way. *)
Lemma whole_items s : FRun s -> Env2 (at_t s) -> length (concat (txs (out_items K s))) = wr0 (at_t s).
Proof.
  intros R E. assert (W : exists es, Wa (at_t s) es) by (eapply wrote_there; [..|eapply forgets_run; eapply RplyStream.under; exact R|exact E]; eassumption). destruct W as (es & W).
  assert (Oi : map itx es = out_items K s) by (eapply out_is; eassumption). assert (Ao : RR es = p_out (hp (at_t s))) by (eapply all_out_; eassumption). rewrite <- Oi, txs_itx. fold (RR es). rewrite Ao. reflexivity.
Qed.
Lemma made_low s : made s <= length (out_items K s).
Proof. unfold out_items. rewrite length_map. apply started_le. Qed.
Lemma begun_made s : FRun s -> Env2 (at_t s) -> begun s = true -> made s = length (out_items K s).
Proof.
  intros R E Bg. unfold out_items. rewrite length_map. eapply started_all; [..|eapply forgets_run; eapply RplyStream.under; exact R|exact E|eapply is_begun; exact Bg]; eassumption.
Qed.
Lemma way_on h M J k g : SDom h M -> SJRel h M J -> k <= M -> FA h J k (FGoing g) ->
  (exists g', FA h J M (FGoing g') /\ go_nth g' = go_nth g /\ go_no g' = go_no g /\ go_at g' = go_at g /\ go_fin g' = go_fin g /\ length (go_text g) <= length (go_text g')) \/
  go_up g = false /\ exists t, FA h J M (FGave Front (go_nth g) (go_no g) (go_at g) t (go_fin g)) /\ length (go_text g) <= length t.
Proof.
  intros D A L F. inversion F as [c0 f Vf|g0 G| | | |]; subst; [inversion Vf|]. unfold going_view in G. cbv zeta in G.
  assert (Rn : forall j, j <= M -> exists y, HXGrow.IRun hr (ghf ck sd) ck sd (part_to (sj_client J) j) y).
  { intros j Lj. destruct (parts_at h M j D Lj) as (R & E0 & _). pose proof (sr_down _ _ _ _ _ _ _ _ _ _ _ A j Lj) as Fw. destruct Fw as (x & Fw). assert (Sh : FShown (h j) (part_to (sj_client J) j)) by (eapply flow_shows; eassumption). destruct Sh as [(b & y & (Rp & _) & _) _ _ _ _]. eauto. }
  destruct (Rn k L) as (y & Ry). destruct (Rn M (le_n _)) as (z & Rz). destruct (part_more cap (sj_client J) k M L) as (t & Et). rewrite Et in Rz. pose proof (goes_on _ _ _ _ _ _ Ry t z Rz) as Go.
  rewrite <- Et in Rz. rewrite (run_gen _ _ _ _ _ _ Ry) in G. pose proof (run_gen _ _ _ _ _ _ Rz) as Ez. assert (Ig : igens (part_to (sj_client J) M) = igens (part_to (sj_client J) k) ++ igens t) by (rewrite Et; unfold igens; apply flat_map_app).
  destruct (i_gen y) as [|op|op]; [discriminate G| |]; cbn [way_view] in G; injection G as <-; cbn [go_nth go_no go_at go_text go_fin go_up]; cbn [Goes_to] in Go.
  - destruct Go as (op' & N1 & N2 & N3 & (v & Tx) & [(X & Ie)|(l & Ie)]).
    + left. rewrite Ie, app_nil_r in Ig. destruct X as [X|X]; (eexists; split; [apply FA_going; unfold going_view; cbv zeta; rewrite Ez, X, Ig; reflexivity|]; cbn [go_nth go_no go_at go_text go_fin]; rewrite N1, N2, N3, Tx, length_app; repeat split; apply Nat.le_add_r).
    + right. split; [reflexivity|]. exists (op_text op' ++ []). split; [|rewrite app_nil_r, Tx, length_app; apply Nat.le_add_r]. apply (FA_view _ _ _ _ _ Front). cbn iota. apply VF_gave. unfold down_view, view_x. cbv zeta. cbn [v_gave]. rewrite Ig, Ie, map_app, nth_error_app2 by (rewrite length_map; apply le_n).
      rewrite length_map, Nat.sub_diag. cbn [map nth_error]. unfold of_gen, op_inst. cbn [ri_group ri_at ri_text ri_rsp with_body rsp_status]. rewrite N1, N2, N3. reflexivity.
  - destruct Go as (X & Ie). left. rewrite Ie, app_nil_r in Ig. eexists. split; [apply FA_going; unfold going_view; cbv zeta; rewrite Ez, X, Ig; reflexivity|]. cbn. auto 8.
Qed.
(** At the last moment: what is finished lies before what is under way. *)
Lemma way_last h M J g p i a t fin : SDom h M -> SJRel h M J -> FA h J M (FGoing g) -> FA h J M (FGave Front p i a t fin) -> p < go_nth g /\ a + length t <= go_at g.
Proof.
  intros D A F G. destruct (parts_at h M M D (le_n _)) as (R & E0 & _). assert (Lp : p < go_nth g) by (eapply going_last; [..|exact D|exact A|apply le_n|exact F|exact G]; eassumption). split; [exact Lp|].
  destruct (way_state h M J M g D A (le_n _) F) as (c & _ & Bg & Dr & ->). cbn [go_nth go_at] in *. apply (gave_is h M J M Front) in G as (N & ->); auto. cbn [rsp_l] in *. rewrite Dr, Nat.add_0_r in *. pose proof (made_low (h M)) as Lm. rewrite firstn_app, (proj2 (Nat.sub_0_le _ _) Lm), firstn_O, app_nil_r in *.
  rewrite (begun_made _ R E0 Bg), firstn_all in *. pose proof (at_us_S (txs (out_items K (h M))) p t (map_nth_error snd _ _ N)) as Q. rewrite <- Q, <- (whole_items _ R E0). apply at_le.
Qed.
Lemma way_full h M J k g : SDom h M -> SJRel h M J -> k <= M -> FA h J k (FGoing g) -> 0 < length (go_text g).
Proof. intros D A L F. destruct (way_state h M J k g D A L F) as (c & _ & _ & _ & ->). cbn [go_text]. apply head_some. Qed.
Lemma gave_two h M J c p i a t fin p' i' a' t' fin' : SDom h M -> SJRel h M J -> FA h J M (FGave c p i a t fin) -> FA h J M (FGave c p' i' a' t' fin') ->
  0 < length t /\ (p = p' /\ i = i' /\ a = a' /\ t = t' /\ fin = fin' \/ Order p a (length t) p' a' (length t')).
Proof.
  intros D A G G'. apply (gave_is h M J M c) in G as (N & ->); auto. apply (gave_is h M J M c) in G' as (N' & ->); auto. split; [exact (rsp_full h M J M c _ D A (le_n _) (nth_error_In _ _ N))|].
  destruct (order_nth _ _ _ _ _ (map_nth_error snd _ _ N) (map_nth_error snd _ _ N')) as [<-|O]; [left|right; exact O]. rewrite N in N'. injection N' as <- <- <-. auto.
Qed.
Lemma way_gave h M J k k' g p i a t fin : SDom h M -> SJRel h M J -> k <= M -> k' <= M -> FA h J k (FGoing g) -> FA h J k' (FGave Front p i a t fin) ->
    0 < length (go_text g) /\ (p = go_nth g /\ i = go_no g /\ a = go_at g /\ fin = go_fin g /\ length (go_text g) <= length t /\ go_up g = false \/ Order p a (length t) (go_nth g) (go_at g) (length (go_text g))).
Proof.
  intros D A L L' F G. split; [exact (way_full h M J k g D A L F)|]. apply (late h M J) in G; [|exact L'|exact Logic.I]. destruct (way_on h M J k g D A L F) as [(g' & F' & <- & <- & <- & <- & Ln)|(Up & t' & G' & Ln)].
  - right. left. exact (way_last h M J g' p i a t fin D A F' G).
  - destruct (gave_two h M J Front _ _ _ _ _ _ _ _ _ _ D A G G') as (_ & [(-> & -> & -> & -> & ->)|O]); [left; auto 8|right]. unfold Order in *. lia.
Qed.
Lemma way_way h M J k k' g g' : SDom h M -> SJRel h M J -> k <= M -> k' <= M -> FA h J k (FGoing g) -> FA h J k' (FGoing g') ->
    0 < length (go_text g) /\ (go_nth g = go_nth g' /\ go_no g = go_no g' /\ go_at g = go_at g' /\ go_fin g = go_fin g' \/ Order (go_nth g) (go_at g) (length (go_text g)) (go_nth g') (go_at g') (length (go_text g'))).
Proof.
  intros D A L L' F F'. split; [exact (way_full h M J k g D A L F)|]. destruct (way_on h M J k g D A L F) as [(g1 & F1 & <- & <- & <- & <- & Ln)|(Up & t' & G' & Ln)].
  - destruct (way_on h M J k' g' D A L' F') as [(g2 & F2 & <- & <- & <- & <- & Ln')|(Up & t' & G' & Ln')].
    + left. assert (Q : g1 = g2); [|rewrite Q; auto]. inversion F1 as [c0 f Vf|g0 G1| | | |]; subst; [inversion Vf|]. inversion F2 as [c0 f Vf|g0 G2| | | |]; subst; [inversion Vf|]. congruence.
    + right. right. destruct (way_last h M J g1 _ _ _ _ _ D A F1 G') as (X1 & X2). split; [exact X1|]. unfold bytes in *. lia.
  - destruct (way_gave h M J k' M g' _ _ _ _ _ D A L' (le_n _) F' G') as (_ & [(E1 & E2 & E3 & E4 & _)|O]); [left; auto|right]. unfold Order in *. lia.
Qed.
Lemma read_there h M J k c p i a e fin : SDom h M -> SJRel h M J -> k <= M -> FA h J k (FRead c p i a e fin) -> exists t, FA h J k (FGave c p i a t fin) /\ e = a + length t.
Proof. intros D A L F. assert (X : exists t z, FA h J k (FGave c p i a t fin) /\ e = a + length t /\ FA h J k (FCame c ToClient z) /\ e <= length z) by (eapply read_gave; eassumption). destruct X as (t & z & G & Q & _). eauto. Qed.
(** *** What HAProxy has decided on is a response of nginx, and no more of
        it is passed on than it has *)
Lemma framed_there h M J k m j a l b n : SDom h M -> SJRel h M J -> k <= M -> FA h J k (FFramed m j a l b n) ->
  0 < l /\ (exists t, FA h J k (FGave Back m j a t true) /\ l + n <= length t) /\ exists z, FA h J k (FCame Back ToClient z) /\ a + l + n <= length z.
Proof.
  intros D A L F. destruct (parts_at h M k D L) as (R & E0 & Rt). inversion F as [c0 f Vf| | | |c Ec|]; subst; [inversion Vf|]. destruct (under_way_ K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp _ _ R Ec) as [Rd Op (Fi & Fb) _ _ _].
  destruct (opens_more _ _ _ [] Op) as (_ & Lh & _). assert (Fw : exists te, nth_error (x_e (nx (at_t (h k)))) (nR (at_t (h k))) = Some te /\ t_fin te = true /\ t_no te = now_up (hp (at_t (h k))) /\ HccWhose.Forwarded K qs (gof K (t_e K (at_t (h k)))) (t_n K (at_t (h k))) (length (finals (wrote (at_t (h k))))) (t_no te)) by (eapply open_fwd; eassumption).
  destruct Fw as (te & Et & Ft & Nt & _). assert (O : exists q r te, Opened K B qs (at_t (h k)) (cu_m c) (cu_h c) q r te) by (eapply opened; eassumption). destruct O as (q & r & te' & [(Et' & _ & Tx) _ _ (Bd & Ln) _ _ _]). rewrite Et in Et'. injection Et' as <-. rewrite Bd in Fb.
  split; [lia|]. split.
  - exists (t_txt te). split; [|rewrite Tx, <- Ln; lia]. apply (gave_is h M J k Back); auto. cbn [rsp_l]. split; [unfold up_items; rewrite (map_nth_error _ _ _ Et), Nt, Ft; reflexivity|].
    pose proof (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp _ Rt) as Nl. destruct (read_places _ _ _ _ _ _ _ _ Nl) as (Rp & _). fold (hp (at_t (h k))) in Rp.
    assert (Rr : egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 (t_e K (at_t (h k)))) by (eapply t_run; exact Rt). pose proof (e2_env _ _ _ _ _ _ _ E0) as Ev.
    assert (Pt : exists aa n, Parts K Kq C kf cap B qs (t_e K (at_t (h k))) aa n) by (eapply parts; eassumption). destruct Pt as (aa & n1 & Pa).
    assert (Mt : lr (at_t (h k)) = firstn (nR (at_t (h k))) (NgxInterim.put 0 (x_e (nx (at_t (h k))))) /\ forall m0 r, nth_error (lr (at_t (h k))) m0 = Some r -> exists te, nth_error (x_e (nx (at_t (h k)))) m0 = Some te /\ ev_no r = t_no te /\ ev_fin r = t_fin te /\ at_place (p_in (hp (at_t (h k)))) (ev_at r) = t_txt te) by (eapply matches; eassumption).
    destruct Mt as (Mt & _). rewrite NgxInterim.put_firstn in Mt. set (nr := nR (at_t (h k))) in *. rewrite Mt in Rp. pose proof (put_end _ _ Rp) as Ps. refine (eq_trans Ps _). unfold at_us, txs, up_items, NgxInterim.texts. rewrite map_map, firstn_map. reflexivity.
  - assert (Eu : up_view J k = up_state K qs (h k)) by (eapply up_view_is; eassumption). eexists. split; [apply (FA_view _ _ _ _ _ Back); cbn iota; rewrite Eu; apply VF_got|]. cbn [up_state v_got]. unfold content, waits in Fi. rewrite !length_skipn in Fi. unfold waits in Lh. rewrite length_skipn in Lh. lia.
Qed.
(** *** A message to nginx is forwarded for one request, once and for all *)
Lemma waits_all h M i j : SDom h M -> i <= j <= M -> wait_on (at_t (h i)) (at_t (h j)).
Proof.
  intros D (L & Lj). induction L as [|j L IH]; [apply W_here|]. eapply wait_trans; [exact (IH ltac:(lia))|]. eapply sd_wait; [exact D|exact Lj].
Qed.
Lemma fwd_late h M J k i j : SDom h M -> SJRel h M J -> k <= M -> FA h J k (FFwd i j) -> nth_error (n_att (t_n K (at_t (h M)))) j = Some i.
Proof.
  intros D A L F. inversion F as [c0 f Vf| | |i0 j0 W| |]; subst; [inversion Vf|]. destruct W as (W & _). destruct (parts_at h M k D L) as (R & E0 & Rt).
  assert (X : (exists a, alog K (at_t (h M)) = alog K (at_t (h k)) ++ a) /\ exists o, otexts K qs (at_t (h M)) = otexts K qs (at_t (h k)) ++ o) by (eapply texts_on; [..|eapply waits_all; [exact D|split; [exact L|apply le_n]]]; eassumption).
  destruct X as ((a & Ea) & _). unfold alog in Ea. rewrite Ea. exact (nth_more _ _ _ _ W).
Qed.
Lemma fwd_two h M J k k' i i' j : SDom h M -> SJRel h M J -> k <= M -> k' <= M -> FA h J k (FFwd i j) -> FA h J k' (FFwd i' j) -> i = i'.
Proof. intros D A L L' F F'. pose proof (fwd_late h M J k i j D A L F) as Q. pose proof (fwd_late h M J k' i' j D A L' F') as Q'. congruence. Qed.
(** The cause of a response and its place agree on the request. *)
Lemma from_gave h M J k k' k'' p m rd md i a t fin j a' t' fin' : SDom h M -> SJRel h M J -> k <= M -> k' <= M -> k'' <= M -> FA h J k (FFrom p m rd md) -> FA h J k' (FGave Front p i a t fin) -> FA h J k'' (FGave Back m j a' t' fin') -> FA h J M (FFwd i j).
Proof.
  intros D A L L' L'' F G U. apply (late h M J) in F; [|exact L|exact Logic.I]. apply (late h M J) in G; [|exact L'|exact Logic.I]. apply (late h M J) in U; [|exact L''|exact Logic.I].
  assert (X : exists i j a' t' fin, FA h J M (FGave Back m j a' t' fin) /\ FA h J M (FFwd i j) /\
    ((exists a t, FA h J M (FGave Front p i a t fin)) \/ (exists g, FA h J M (FGoing g) /\ go_nth g = p /\ go_no g = i /\ go_fin g = fin) \/ made (h M) + (if begun (h M) then 1 else 0) <= p)) by (eapply facts_linked; [..|exact D|exact A|apply le_n|exact F]; eassumption).
  destruct X as (i1 & j1 & a1 & t1 & f1 & U1 & W & Cs). apply (gave_is h M J M Back) in U as (N & _); auto. apply (gave_is h M J M Back) in U1 as (N1 & _); auto. rewrite N in N1. injection N1 as <- _ _.
  destruct Cs as [(a2 & t2 & G2)|[(g & Gg & E1 & <- & _)|Lp]].
  - apply (gave_is h M J M Front) in G as (N2 & _); auto. apply (gave_is h M J M Front) in G2 as (N3 & _); auto. rewrite N2 in N3. injection N3 as <- _ _. exact W.
  - destruct (way_last h M J g p i a t fin D A Gg G) as (X1 & _). lia.
  - exfalso. apply (gave_is h M J M Front) in G as (N2 & _); auto. apply nth_lt in N2. cbn [rsp_l] in N2. rewrite length_firstn in N2. unfold dropped in N2. destruct (begun (h M)); [destruct (st_c K (h M)); [destruct (_ && _)|]; lia|destruct (st_c K (h M)); cbn [andb] in N2; lia].
Qed.
Lemma from_way h M J k k' k'' g m rd md j a' t' fin' : SDom h M -> SJRel h M J -> k <= M -> k' <= M -> k'' <= M -> FA h J k (FFrom (go_nth g) m rd md) -> FA h J k' (FGoing g) -> FA h J k'' (FGave Back m j a' t' fin') -> FA h J M (FFwd (go_no g) j).
Proof.
  intros D A L L' L'' F G U. destruct (way_on h M J k' g D A L' G) as [(g1 & G1 & E1 & E2 & _)|(_ & t1 & G1 & _)].
  2: exact (from_gave h M J k M k'' _ m rd md _ _ _ _ j a' t' fin' D A L (le_n _) L'' F G1 U).
  apply (late h M J) in F; [|exact L|exact Logic.I]. apply (late h M J) in U; [|exact L''|exact Logic.I].
  assert (X : exists i j a' t' fin, FA h J M (FGave Back m j a' t' fin) /\ FA h J M (FFwd i j) /\
    ((exists a t, FA h J M (FGave Front (go_nth g) i a t fin)) \/ (exists g0, FA h J M (FGoing g0) /\ go_nth g0 = go_nth g /\ go_no g0 = i /\ go_fin g0 = fin) \/ made (h M) + (if begun (h M) then 1 else 0) <= go_nth g)) by (eapply facts_linked; [..|exact D|exact A|apply le_n|exact F]; eassumption).
  destruct X as (i1 & j1 & a1 & t2 & f1 & U1 & W & Cs). apply (gave_is h M J M Back) in U as (N & _); auto. apply (gave_is h M J M Back) in U1 as (N1 & _); auto. rewrite N in N1. injection N1 as <- _ _.
  destruct Cs as [(a2 & t3 & G2)|[(g0 & Gg & _ & <- & _)|Lp]].
  - destruct (way_last h M J g1 _ _ _ _ _ D A G1 G2) as (X1 & _). lia.
  - rewrite <- E2. assert (Q : g1 = g0); [|rewrite Q; exact W]. inversion G1 as [c0 f Vf|g2 H1| | | |]; subst; [inversion Vf|]. inversion Gg as [c0 f Vf|g2 H2| | | |]; subst; [inversion Vf|]. congruence.
  - exfalso. destruct (way_state h M J M g1 D A (le_n _) G1) as (c & _ & Bg & _ & Q). rewrite Bg in Lp. rewrite Q in E1. cbn [go_nth] in E1. lia.
Qed.
(** *** The requests *)
Lemma took_is h M J k c i a e : SDom h M -> SJRel h M J -> k <= M -> FA h J k (FTook c i a e) -> exists u, nth_error (ask_l c (h k)) i = Some u /\ a = at_us (ask_l c (h k)) i /\ e = a + length u.
Proof.
  intros D A L F. destruct (parts_at h M k D L) as (R & E0 & Rt). inversion F as [c0 f Vf| | | | |]; subst. inversion Vf as [| | | | |i0 a0 e0 I| | | | |]; subst.
  assert (X : exists n, n <= length (ask_l c (h k)) /\ In (i, (a, e)) (took_ (ask_l c (h k)) n)).
  { destruct c.
    - assert (Ed : down_view J k = down_state K B qs (h k)) by (eapply down_view_is; eassumption). rewrite Ed in I. eexists. split; [|exact I]. assert (W : exists es, Wa (at_t (h k)) es) by (eapply wrote_there; eassumption). destruct W as (es & W).
      assert (Fd : DeltaDuo.Fits rqs head_size es (down_count K B (at_t (h k)))) by (eapply fits_d; eassumption). destruct Fd as [_ (F1 & _) _ _ _ _ _]. cbn [ask_l]. rewrite length_map. unfold asks_of in F1. rewrite length_map in F1. exact F1.
    - assert (Eu : up_view J k = up_state K qs (h k)) by (eapply up_view_is; eassumption). rewrite Eu in I. eexists. split; [|exact I]. destruct (sr_up _ _ _ _ _ _ _ _ _ _ _ A k L) as (ps & eu & Ls & _).
      assert (Fu : DeltaDuo.Fits ps head_size eu (up_count K qs (at_t (h k)))) by (eapply fits_t; [..|exact Rt|exact E0|exact Ls]; eassumption). destruct Fu as [_ (F1 & _) _ _ _ _ _]. cbn [ask_l]. rewrite <- (ls_text _ _ _ _ _ Ls), length_map. exact F1. }
  destruct X as (n & Ln & I'). apply (took_from cap) in I' as (Li & -> & ->). pose proof (Nat.lt_le_trans _ _ _ Li Ln) as Lu. destruct (nth_some _ _ Lu) as (u & Eu). exists u. split; [exact Eu|]. split; [reflexivity|]. exact (at_us_S _ _ _ Eu).
Qed.
Lemma took_sent h M J k c i a e : SDom h M -> SJRel h M J -> k <= M -> FA h J k (FTook c i a e) -> a < e /\ FA h J k (FPut c i a (e - a)) /\ exists z, FA h J k (FSent c ToServer z) /\ e <= length z.
Proof.
  intros D A L F. destruct (took_is h M J k c i a e D A L F) as (u & Eu & _ & Q). pose proof (ask_full h M J k c u D A L (nth_error_In _ _ Eu)) as N. assert (La : a < e) by lia. split; [exact La|].
  assert (X : FA h J k (FPut c i a (e - a)) /\ exists z, FA h J k (FCame c ToServer z) /\ e <= length z) by (eapply took_put; eassumption). destruct X as (X & z & Z & Lz). split; [exact X|]. destruct (came_sent h M J k c ToServer z D A L Z) as (z' & Z' & Lz'). exists z'. split; [exact Z'|lia].
Qed.
Lemma put_two h M J c i a n i' a' n' : SDom h M -> SJRel h M J -> FA h J M (FPut c i a n) -> FA h J M (FPut c i' a' n') -> 0 < n /\ (i = i' /\ a = a' /\ n = n' \/ Order i a n i' a' n').
Proof.
  intros D A P P'. apply (put_is h M J M) in P as (u & Eu & -> & -> & _); auto. apply (put_is h M J M) in P' as (u' & Eu' & -> & -> & _); auto. split; [exact (ask_full h M J M c u D A (le_n _) (nth_error_In _ _ Eu))|].
  destruct (order_nth _ _ _ _ _ Eu Eu') as [<-|O]; [left|right; exact O]. rewrite Eu in Eu'. injection Eu' as <-. auto.
Qed.
(** *** Every octet on a line is in a message of these facts (IV1007) *)
Lemma sent_is h M J k c w z : SDom h M -> SJRel h M J -> k <= M -> FA h J k (FSent c w z) -> z = match w, c with ToServer, Front => h_c K (t_e K (at_t (h k))) | ToServer, Back => sent_of K (h_s K (t_e K (at_t (h k)))) | ToClient, Front => firstn (st_out K (h k)) (text (h k)) | ToClient, Back => i_wire (x_i (nx (at_t (h k)))) end.
Proof.
  intros D A L F. assert (Ed : down_view J k = down_state K B qs (h k)) by (eapply down_view_is; eassumption). assert (Eu : up_view J k = up_state K qs (h k)) by (eapply up_view_is; eassumption).
  inversion F as [c0 f Vf| | | | |]; subst. destruct c; [rewrite Ed in Vf|rewrite Eu in Vf]; inversion Vf; subst; reflexivity.
Qed.
Lemma all_told h M J k c w z x : SDom h M -> SJRel h M J -> k <= M -> FA h J k (FSent c w z) -> x < length z ->
    match w with
    | ToServer => exists i a n, FA h J k (FPut c i a n) /\ a <= x < a + n
    | ToClient => (exists p i a t fin, FA h J k (FGave c p i a t fin) /\ a <= x < a + length t) \/ exists g, c = Front /\ FA h J k (FGoing g) /\ go_at g <= x < go_at g + length (go_text g)
    end.
Proof.
  intros D A L F Lx. pose proof (sent_is h M J k c w z D A L F) as Q. destruct (parts_at h M k D L) as (R & E0 & Rt).
  assert (Wp : exists es, Wa (at_t (h k)) es) by (eapply wrote_there; eassumption). destruct Wp as (es & W). assert (Fd : DeltaDuo.Fits rqs head_size es (down_count K B (at_t (h k)))) by (eapply fits_d; eassumption).
  destruct (sr_up _ _ _ _ _ _ _ _ _ _ _ A k L) as (ps & eu & Ls & _). assert (Fu : DeltaDuo.Fits ps head_size eu (up_count K qs (at_t (h k)))) by (eapply fits_t; [..|exact Rt|exact E0|exact Ls]; eassumption).
  destruct Fd as [(_ & F1) _ _ _ _ _ _]. destruct Fu as [(_ & G1) _ _ _ _ (G2 & _) _]. cbn [up_count down_count u_in u_sent u_ar u_wr u_gen] in *.
  assert (Ask : w = ToServer -> length z = ask_n c (h k) /\ x < length (concat (ask_l c (h k)))).
  { intros ->. destruct c; rewrite Q in Lx |- *; (split; [reflexivity|]); cbn [ask_l]; [rewrite <- tt_asks|rewrite <- (ls_text _ _ _ _ _ Ls)]; unfold DeltaDuo.TT in *; first [exact (Nat.lt_le_trans _ _ _ Lx F1)|exact (Nat.lt_le_trans _ _ _ Lx G1)]. }
  destruct w.
  2:{ destruct (Ask eq_refl) as (Lz & Lc). destruct (at_find _ _ Lc) as (i & u & Eu & Rg). exists i, (at_us (ask_l c (h k)) i), (length u). split; [|exact Rg]. apply (put_is h M J k); auto. exists u. do 3 (split; [auto|]). lia. }
  destruct c.
  - rewrite Q in Lx. rewrite length_firstn in Lx. assert (Lo : x < st_out K (h k)) by lia. assert (Lt : x < length (text (h k))) by lia. pose proof (whole_items _ R E0) as Wi. destruct (Nat.lt_ge_cases x (wr0 (at_t (h k)))) as [Lw0|Lw0].
    + left. rewrite <- Wi in Lw0. destruct (at_find _ _ Lw0) as (p & t & Et & Rg). unfold txs in Et. rewrite nth_error_map in Et. destruct (nth_error (out_items K (h k)) p) as [((i & fin) & t0)|] eqn:Ex; [|discriminate Et]. injection Et as <-.
      exists p, i, (at_us (txs (out_items K (h k))) p), t0, fin. split; [|exact Rg].
      assert (Lp : p < made (h k)).
      { unfold out_items in Ex. rewrite nth_error_map in Ex. destruct (nth_error (wrote (at_t (h k))) p) as [e|] eqn:Ee; [|discriminate Ex]. assert (X : p < started (wrote (at_t (h k))) (st_out K (h k)) <-> DeltaDuo.W es p <= st_out K (h k)) by (eapply w_started; eassumption). apply X.
        assert (Oi : map itx es = out_items K (h k)) by (eapply out_is; eassumption). unfold DeltaDuo.W. rewrite <- txs_itx, Oi. unfold at_us in Rg. unfold DeltaDuo.at_. lia. }
      apply (gave_is h M J k Front); auto. cbn [rsp_l]. pose proof (made_low (h k)) as Ml. split.
      * rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _)) by lia. exact (nth_more _ _ _ _ Ex).
      * unfold at_us, txs. rewrite <- !firstn_map, firstn_firstn, Nat.min_l, map_app, firstn_app by lia. rewrite (proj2 (Nat.sub_0_le p _)), firstn_O, app_nil_r by (rewrite length_map; lia). reflexivity.
    + unfold RplyStream.text in Lt. rewrite length_app in Lt. destruct (st_c K (h k)) as [c|] eqn:Ec; [|cbn in Lt; lia]. assert (Bg : begun (h k) = true) by (unfold DeltaFlow.begun; rewrite Ec; apply Nat.leb_le; lia). pose proof (begun_made _ R E0 Bg) as Md.
      destruct (dropped K (h k)) eqn:Dr.
      * left. exists (made (h k)), (no_of K (h k)), (wr0 (at_t (h k))), (the_part K (st_p K (h k)) c), true. split; [|split; [exact Lw0|exact Lt]]. apply (gave_is h M J k Front); auto. cbn [rsp_l]. rewrite Dr, Md. split.
        -- rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _)) by lia. rewrite nth_error_app2, Nat.sub_diag by apply le_n. unfold last_item. rewrite Ec. reflexivity.
        -- rewrite <- Wi. unfold at_us, txs. rewrite <- !firstn_map, firstn_firstn, Nat.min_l, map_app, firstn_app by lia. rewrite (firstn_all2 (map snd (out_items K (h k)))) by (rewrite length_map; apply le_n). rewrite (proj2 (Nat.sub_0_le _ _)) by (rewrite length_map; apply le_n). rewrite firstn_O, app_nil_r. reflexivity.
      * right. eexists. split; [reflexivity|]. split; [apply FA_going; assert (X : going_view J k = going_state K (h k)) by (eapply going_view_is; eassumption); rewrite X; unfold going_state; rewrite Ec, Bg, Dr; reflexivity|]. cbn [go_at go_text]. split; [exact Lw0|exact Lt].
  - left. rewrite Q in Lx. assert (Et : map i_txt eu = txs (up_items K (at_t (h k)))).
    { unfold txs, up_items. rewrite map_map. symmetry. apply (nums_same cap); [exact (Forall2_length (ls_item _ _ _ _ _ Ls))|]. intros j x0 y Ex0 Ey. destruct (forall2_at _ _ _ (ls_item _ _ _ _ _ Ls) j y Ey) as (te & Em & (_ & _ & T & _)). rewrite Ex0 in Em. injection Em as <-. symmetry. exact T. }
    unfold DeltaDuo.W in G2. rewrite Et in G2. assert (Lc : x < length (concat (txs (up_items K (at_t (h k)))))) by exact (Nat.lt_le_trans _ _ _ (Nat.lt_le_trans _ _ _ Lx G2) (at_le _ _)).
    destruct (at_find _ _ Lc) as (p & t & Ep & Rg). unfold txs in Ep. rewrite nth_error_map in Ep. destruct (nth_error (up_items K (at_t (h k))) p) as [((i & fin) & t0)|] eqn:Ex; [|discriminate Ep]. injection Ep as <-.
    exists p, i, (at_us (txs (up_items K (at_t (h k)))) p), t0, fin. split; [|exact Rg]. apply (gave_is h M J k Back); auto.
Qed.
Lemma closed_wire t t' : TRun t -> TStep t t' -> closed_n (nx t) = true -> closed_n (nx t') = true /\ i_wire (x_i (nx t')) = i_wire (x_i (nx t)).
Proof.
  intros R S D. assert (Er : egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 (t_e K t)) by (eapply t_run; exact R).
  destruct S as [e e' n k S|e n k x S|e n k k' S]; cbn [t_e] in *; auto. destruct S as [c s l r n0 x P0|c s l r n0 s' l' S P3 P4|c s l r n0 x P0|c s l r n0 n' S P3 P4]; cbn [h_n] in *; auto.
  assert (Xr : xrun Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects true n0) by (change n0 with (h_n K (Est K c s l r n0)); eapply early_order; eassumption).
  assert (X : length (j_lives (x_j n')) = length (j_lives (x_j n0)) /\ NgxFate.working (x_j n') = NgxFate.working (x_j n0) /\ x_e n' = x_e n0 /\ i_wire (x_i n') = i_wire (x_i n0) /\ closed_n n' = true) by (eapply closed_still; [..|exact S|exact D]; eassumption). tauto.
Qed.
Lemma closed_waits t t' : wait_on t t' -> TRun t -> Env2 t -> closed_n (nx t) = true -> i_wire (x_i (nx t')) = i_wire (x_i (nx t)).
Proof.
  intros W R E D. enough (X : closed_n (nx t') = true /\ i_wire (x_i (nx t')) = i_wire (x_i (nx t))) by exact (proj2 X). induction W as [|t1 t2 W (C1 & I1) S E2]; [auto|].
  assert (R1 : TRun t1 /\ Env2 t1) by (eapply wait_run; eassumption). destruct (closed_wire t1 t2 (proj1 R1) S C1) as (C2 & I2). split; [exact C2|congruence].
Qed.
(** *** Where the server closed, no octet more is sent *)
Lemma shut_sent h M J k k' c z z' : SDom h M -> SJRel h M J -> k <= M -> k' <= M -> FA h J k (FShut c) -> FA h J k (FSent c ToClient z) -> FA h J k' (FSent c ToClient z') -> length z' <= length z.
Proof.
  intros D A L L' Sh Z Z'. destruct (Nat.le_gt_cases k' k) as [Q|Q].
  { destruct (sent_on h J k' k c ToClient z' Q Z') as (z1 & Z1 & L1). rewrite (sent_is h M J k c ToClient z D A L Z). rewrite (sent_is h M J k c ToClient z1 D A L Z1) in L1. destruct c; exact L1. }
  assert (Eq : z = z'); [|rewrite Eq; apply le_n]. rewrite (sent_is h M J k c ToClient z D A L Z), (sent_is h M J k' c ToClient z' D A L' Z').
  assert (Ed : down_view J k = down_state K B qs (h k)) by (eapply down_view_is; eassumption). assert (Eu : up_view J k = up_state K qs (h k)) by (eapply up_view_is; eassumption).
  inversion Sh as [c0 f Vf| | | | |]; subst. inversion Vf as [| | | | | | | |Vs| |]; subst. destruct c.
  - rewrite Ed in Vs. cbn [down_state v_shut] in Vs. assert (Fs : fsteps K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs (h k) (h k')).
    { assert (H : forall j, k <= j -> j <= M -> fsteps K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs (h k) (h j)); [|apply H; [lia|exact L']]. intros j Lj. induction Lj as [|j Lj IH]; intros Lm; [apply FS0|]. eapply FSS; [apply IH; lia|]. eapply sd_steps; [exact D|exact Lm]. }
    assert (Lt : Later K (h k) (h k')) by (eapply delivered_stays; [..|exact Fs]; first [eassumption|eapply sdom_run; eassumption]).
    destruct Lt as [(y & Ty & _) (_ & Eo) _ _ _]. rewrite (Eo Vs), Ty. assert (O : length (c_got (t_k K (at_t (h k)))) <= st_got K (h k) <= st_out K (h k) /\ st_out K (h k) <= length (text (h k)) /\ (st_shut K (h k) = true -> st_c K (h k) <> None -> st_fate K (h k) <> RplyStream.Runs) /\ (st_ceof K (h k) = true -> st_shut K (h k) = true /\ st_got K (h k) = st_out K (h k))) by (eapply outs_s; eapply sdom_run; eassumption).
    destruct O as (_ & Lo & _). rewrite firstn_app, (proj2 (Nat.sub_0_le _ _) Lo), firstn_O, app_nil_r. reflexivity.
  - rewrite Eu in Vs. cbn [up_state v_shut] in Vs. assert (W : wait_on (at_t (h k)) (at_t (h k'))) by (eapply waits_all; [exact D|lia]). destruct (parts_at h M k D L) as (_ & E0 & Rt).
    symmetry. exact (closed_waits _ _ W Rt E0 Vs).
Qed.
(** *** The facts of every history of the domain lie so *)
Theorem laid h M J : SDom h M -> SJRel h M J -> Laid (fun k f => k <= M /\ FA h J k f) M.
Proof.
  intros D A. constructor.
  - intros k k' c i a n i' a' n' (L & P) (L' & P'). apply (late h M J) in P; [|exact L|exact Logic.I]. apply (late h M J) in P'; [|exact L'|exact Logic.I]. exact (put_two h M J c i a n i' a' n' D A P P').
  - intros k c a n (L & P). apply (put_is h M J k) in P as (u & _ & -> & _); auto.
  - intros k c i j a n (L & P) Lj. apply (put_is h M J k) in P as (u & Eu & -> & _ & Lo); auto. destruct (nth_some _ _ (Nat.lt_trans _ _ _ Lj (nth_lt _ _ _ Eu))) as (v & Ev). exists (at_us (ask_l c (h k)) j), (length v). split; [exact L|]. apply (put_is h M J k); auto. exists v. do 3 (split; [auto|]).
    refine (Nat.le_lt_trans _ _ _ _ Lo). apply at_mono. lia.
  - intros k k' c i a e a' n (L & T) (L' & P). apply (late h M J) in T; [|exact L|exact Logic.I]. apply (late h M J) in P; [|exact L'|exact Logic.I]. destruct (took_is h M J M c i a e D A (le_n _) T) as (u & Eu & -> & ->). apply (put_is h M J M) in P as (v & _ & -> & _); auto. exact (at_us_S _ _ _ Eu).
  - intros k c i a e (L & T). destruct (took_sent h M J k c i a e D A L T) as (La & P & z & Z & Lz). eauto 10.
  - intros k c i a n (L & P). apply (put_is h M J k) in P as (u & _ & -> & _ & Lo); auto.
    assert (Z : exists z, FA h J k (FSent c ToServer z)) by (eexists; apply (FA_view _ _ _ _ _ c); apply VF_ask). destruct Z as (z & Z). exists z. split; [auto|]. rewrite (sent_is h M J k c ToServer z D A L Z). destruct c; exact Lo.
  - intros k k' c p i a t fin p' i' a' t' fin' (L & G) (L' & G'). apply (late h M J) in G; [|exact L|exact Logic.I]. apply (late h M J) in G'; [|exact L'|exact Logic.I]. exact (gave_two h M J c _ _ _ _ _ _ _ _ _ _ D A G G').
  - intros k k' g p i a t fin (L & F) (L' & G). exact (way_gave h M J k k' g p i a t fin D A L L' F G).
  - intros k k' g g' (L & F) (L' & F'). exact (way_way h M J k k' g g' D A L L' F F').
  - intros k c p i a e fin (L & F). destruct (read_there h M J k c p i a e fin D A L F) as (t & G & Q). eauto.
  - intros k m j a l b n (L & F). destruct (framed_there h M J k m j a l b n D A L F) as (Ll & (t & G & Q) & _). eauto 8.
  - intros k k' i i' j (L & F) (L' & F'). exact (fwd_two h M J k k' i i' j D A L L' F F').
  - intros k k' k'' p m rd md i a t fin j a' t' fin' (L & F) (L' & G) (L'' & U). exists M. split; [apply le_n|]. exact (from_gave h M J k k' k'' p m rd md i a t fin j a' t' fin' D A L L' L'' F G U).
  - intros k k' k'' g m rd md j a' t' fin' (L & F) (L' & G) (L'' & U). exists M. split; [apply le_n|]. exact (from_way h M J k k' k'' g m rd md j a' t' fin' D A L L' L'' F G U).
  - intros k c p i a t fin (L & G). split; [apply le_n|]. apply (late h M J) in G; [exact G|exact L|exact Logic.I].
  - assert (Z : forall c, exists z, FA h J M (FSent c ToClient z)) by (intros c; eexists; apply (FA_view _ _ _ _ _ c); apply VF_rsp). destruct (Z Front) as (zf & Zf). destruct (Z Back) as (zb & Zb). exists zf, zb. split; [auto|]. split; [auto|].
    assert (Rd : forall c z, FA h J M (FSent c ToClient z) -> forall k p i a e fin, k <= M /\ FA h J k (FRead c p i a e fin) -> e <= length z).
    { intros c z Hz k p i a e fin (L & F). apply (late h M J) in F; [|exact L|exact Logic.I]. assert (X : exists t z, FA h J M (FGave c p i a t fin) /\ e = a + length t /\ FA h J M (FCame c ToClient z) /\ e <= length z) by (eapply read_gave; [..|exact D|exact A|apply le_n|exact F]; eassumption).
      destruct X as (t & z1 & _ & _ & Cm & Lz). destruct (came_sent h M J M c ToClient z1 D A (le_n _) Cm) as (z2 & Hz2 & Lz2). rewrite (sent_is h M J M c ToClient z D A (le_n _) Hz). rewrite (sent_is h M J M c ToClient z2 D A (le_n _) Hz2) in Lz2. destruct c; unfold bytes in *; lia. }
    split; [exact (Rd Front zf Zf)|]. split; [exact (Rd Back zb Zb)|]. intros k m j a l b n (L & F). destruct (framed_there h M J k m j a l b n D A L F) as (_ & _ & z1 & Cm & Lz). destruct (came_sent h M J k Back ToClient z1 D A L Cm) as (z2 & Hz2 & Lz2). destruct (sent_on h J k M Back ToClient z2 L Hz2) as (z3 & Hz3 & Lz3).
    rewrite (sent_is h M J M Back ToClient zb D A (le_n _) Zb). rewrite (sent_is h M J M Back ToClient z3 D A (le_n _) Hz3) in Lz3. unfold bytes in *; lia.
  - intros k k' c z z' (L & F) (_ & Z) (L' & Z'). exact (shut_sent h M J k k' c z z' D A L L' F Z Z').
  - intros k c w z (L & F). destruct (came_sent h M J k c w z D A L F) as (z' & Z & Lz). exists z'. split; [auto|]. split; [exact Lz|]. intros x Lx. pose proof (all_told h M J k c w z' x D A L Z Lx) as X. destruct w.
    + destruct X as [(p & i & a & t & fin & G & Rg)|(g & Ec & G & Rg)]; [left; exists p, i, a, t, fin; auto|right; exists g; auto].
    + destruct X as (i & a & n & P & Rg). exists i, a, n. auto.
Qed.
End GEN.
