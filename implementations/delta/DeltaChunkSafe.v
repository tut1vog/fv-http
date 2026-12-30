(** * IV1059, IV1060, second part (file DeltaChunkSafe): no desync while
      HAProxy passes on a chunked request

    [Cwide h M]: [h 0], ..., [h M] are states of a run of [DeltaChunkRun.cstp],
    in which the client may write any octets, and HAProxy may come to a
    chunked request and pass it on while it comes.  [Here_c] is asked of each.

    - [c_laid]: the facts of its tables, with the request under way
      ([DeltaPend.Under]), lie as [Laid_g] says.  So what [lg_took] asks, that
      a request which nginx has read whole had its end decided by HAProxy, at
      that place, is proved from the steps of the two programs;
    - [c_ask], [c_rsp]: what a reader has in part; [c_stop]: a sender that has
      closed sends no more;
    - [chunk_no_desync]: there is no desync in the sense of SD 2.0;
    - [c_embeds], [c_deeds_before]: the runs of IV-XIV-B are a case, with the same
      deeds.

    As in IV-XIV-B nothing is said of what the client meant by its octets,
    and a request that HAProxy has read in part has no deed on the client's
    side.  No axiom. *)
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
From IVDelta Require Import DeltaPend DeltaPendTab DeltaAnyRefuse DeltaAnySafe DeltaChunkRun.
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
Record Cwide (h : nat -> chst) (M : nat) : Prop := mkCwide {
  cw_start : crun_ (h 0); cw_step : forall k, k < M -> cstp (h k) (h (S k));
  cw_here : forall k, k <= M -> Here_c (h k) }.
Definition c_dec (h : nat -> chst) (M : nat) : nat -> cause -> Prop := DeltaFlowJoint.Decided K (fun k => cbase (h k)) M.
Definition C_facts (h : nat -> chst) (M : nat) : nat -> gfact -> Prop := TabFact_g (fun k => tab_c (h k)) (fun k => way_c (h k)) M (c_dec h M).
(** What a reader has in part: as before, or of the chunked request. *)
Definition c_part (h : nat -> chst) (M k : nat) (c : conn) (w : dir) (i a z : nat) : Prop := k <= M /\ (Halfway_a K (cbase (h k)) c w i a z \/
  exists p x, h k = C_ch p x /\ ch_rd x = false /\ 0 < ch_see x /\ c = Back /\ w = ToServer /\ i = length (asks_t (pl_t K p)) /\ a = length (concat (asks_t (pl_t K p))) /\ z = a + ch_see x).
Definition c_shut (h : nat -> chst) (k : nat) (c : conn) : Prop := c = Back /\ exists p x, h k = C_ch p x /\ ch_cl x = true.
Section HIST.
Variables (h : nat -> chst) (M : nat).
Hypothesis A : Cwide h M.
Lemma cw_run k : k <= M -> crun_ (h k).
Proof. induction k as [|k IH]; intros Lk; [exact (cw_start _ _ A)|]. eapply CR_S; [apply IH; lia|apply (cw_step _ _ A); lia]. Qed.
Lemma cw_ok k : k <= M -> Cok K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp (h k).
Proof. intros Lk. exact (cok K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ (cw_run k Lk)). Qed.
Lemma cw_sound k : k <= M -> Sound_w (tab_c (h k)) (way_c (h k)).
Proof. intros Lk. exact (sound_c K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp _ (cw_ok k Lk) (cw_here _ _ A k Lk)). Qed.
Lemma cw_on1 k : k < M -> On_w (tab_c (h k)) (way_c (h k)) (tab_c (h (S k))) (way_c (h (S k))).
Proof. intros Lk. exact (on_c K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp _ _ (cw_ok k ltac:(lia)) (cw_step _ _ A k Lk) (cw_here _ _ A k ltac:(lia)) (cw_here _ _ A (S k) Lk)). Qed.
Lemma cw_on k k' : k <= k' -> k' <= M -> On_w (tab_c (h k)) (way_c (h k)) (tab_c (h k')) (way_c (h k')).
Proof. intros L. induction L as [|k' L IH]; intros Lk; [apply on_w_refl|]. eapply on_w_trans; [apply IH; lia|apply cw_on1; lia]. Qed.
Lemma c_dec_ok p c : c_dec h M p c -> ca_made c <= M /\ nth_error (t_src (tab_c (h (ca_made c)))) p = Some (Some (ca_src c)).
Proof. intros (E1 & Lm & _). split; [exact Lm|]. destruct (h (ca_made c)) as [w|q x]; [|exact E1]. exact (src_more K B _ _ _ E1). Qed.
Theorem c_laid : Laid_g (C_facts h M) M.
Proof. exact (table_laid_g _ _ M _ cw_sound cw_on c_dec_ok). Qed.

(** ** What a reader has in part *)
Lemma back_c c : exists us z, a_us (tab_c c) Back = a_us (tab_of (cbase c)) Back ++ us /\ a_z (tab_c c) Back = a_z (tab_of (cbase c)) Back ++ z /\ r_l (tab_c c) Back = r_l (tab_of (cbase c)) Back /\ r_z (tab_c c) Back = r_z (tab_of (cbase c)) Back.
Proof. destruct c as [w|p x]; [|do 2 eexists; repeat split]. exists [], []. rewrite !app_nil_r. exact (back_same K B w). Qed.
Lemma cbase_run c : Cok K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp c -> FRun (cbase c).
Proof. destruct c as [w|p x]; intros H; [exact (proj1 (wrun_ok K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ H))|exact (proj1 H)]. Qed.
Lemma cbase_here c : Here_c c -> Here (at_t (cbase c)).
Proof. destruct c as [w|p x]; intros H; [exact H|exact (proj1 H)]. Qed.
Local Abbreviation G := (C_facts h M).
Lemma c_sent k : k <= M -> old G k (FSent Back ToServer (a_z (tab_c (h k)) Back)).
Proof. intros Lk. split; [exact Lk|]. apply tsent. reflexivity. Qed.
Theorem c_ask k c i a z : c_part h M k c ToServer i a z -> exists m b s, Ask_ G k c i a m b /\ old G k (FSent c ToServer s) /\ a < z <= a + m /\ z <= length s.
Proof.
  intros (Lk & [H|(p & x & E & Rd & Ls & -> & _ & -> & -> & ->)]).
  - destruct (half_ask K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp _ _ _ _ _ (cbase_run _ (cw_ok k Lk)) (cbase_here _ (cw_here _ _ A k Lk)) H) as (-> & u & Eu & Ea & Lz & Le).
    destruct (back_c (h k)) as (us & zz & B1 & B2 & _). exists (length u), true, (a_z (tab_c (h k)) Back). split; [|split; [exact (c_sent k Lk)|split; [exact Lz|rewrite B2, length_app; lia]]].
    apply K_all. split; [exact Lk|]. apply tput. exists u. rewrite B1, B2. split; [exact (nth_old _ _ _ _ Eu)|]. rewrite at_us_old by (apply Nat.lt_le_incl; exact (nth_lt _ _ _ Eu)). split; [exact Ea|]. split; [reflexivity|]. rewrite length_app. lia.
  - pose proof (cw_ok k Lk) as O. rewrite E in O. destruct O as (_ & O). pose proof (co_len _ _ _ _ _ _ _ _ _ _ O) as (L1 & L2). destruct (co_rests _ _ _ _ _ _ _ _ _ _ O) as ((_ & L3 & _) & _).
    exists (length (ch_text x)), (ended x), (a_z (tab_c (h k)) Back). split; [|split; [exact (c_sent k Lk)|split; [lia|rewrite E; cbn [DeltaChunkRun.tab_c a_z]; rewrite length_app, length_firstn; unfold bytes in *; lia]]].
    destruct (ended x) eqn:Ex.
    + apply K_all. split; [exact Lk|]. apply tput. rewrite E. cbn [DeltaChunkRun.tab_c a_us a_z]. unfold of_text. rewrite Ex. exists (ch_text x). split; [apply nth_new|]. rewrite at_us_old by apply le_n. rewrite <- us_all. do 2 (split; [reflexivity|]). rewrite length_app, length_firstn. unfold bytes in *. lia.
    + apply (K_part _ _ _ _ _ _ (ch_up x)). split; [exact Lk|]. cbn [pn_c pn_no pn_at pn_len pn_up]. rewrite E. cbn [DeltaChunkRun.way_c DeltaChunkRun.tab_c a_us]. unfold DeltaPendTab.base. cbn [a_us]. unfold of_text. rewrite Ex, app_nil_r. destruct (Nat.eqb_spec (ch_out x) 0); [lia|]. auto.
Qed.
Theorem c_rsp k c i a z : c_part h M k c ToClient i a z -> exists s, old G k (FSent c ToClient s) /\ a < z <= length s /\
  ((exists p t fin, old G k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ old G k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g)).
Proof.
  intros (Lk & [H|(p & x & _ & _ & _ & _ & Q & _)]); [|discriminate Q].
  destruct (half_rsp K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp _ _ _ _ _ (cbase_run _ (cw_ok k Lk)) (cbase_here _ (cw_here _ _ A k Lk)) H) as (-> & p & t & fin & Et & Ea & (Lz & Lt) & Ls).
  destruct (back_c (h k)) as (_ & _ & _ & _ & B1 & B2). rewrite <- B1 in Et, Ea. rewrite <- B2 in Ls. exists (r_z (tab_c (h k)) Back).
  split; [split; [exact Lk|]; apply tsent; reflexivity|]. split; [split; assumption|]. left. exists p, t, fin. split; [|exact Lt]. split; [exact Lk|]. apply tgave. split; assumption.
Qed.

(** ** Closed *)
Lemma ch_later k k' p x : k <= k' -> k' <= M -> h k = C_ch p x -> ch_cl x = true -> exists p' x', h k' = C_ch p' x' /\ ch_cl x' = true /\ ch_out x' = ch_out x /\ sent (pl_t K p') = sent (pl_t K p).
Proof.
  intros L. induction L as [|k' L IH]; intros Lk E Cx; [exists p, x; auto|]. destruct (IH ltac:(lia) E Cx) as (p1 & x1 & E1 & C1 & O1 & S1). pose proof (cw_step _ _ A k' Lk) as S. rewrite E1 in S.
  destruct (h (Datatypes.S k')) as [w|p2 x2]; [inversion S|]. destruct (gs_shut _ _ (step_goes K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ _ _ _ S) C1) as (C2 & O2). exists p2, x2. split; [reflexivity|]. split; [exact C2|]. split; [congruence|]. rewrite <- S1.
  inversion S; subst; try reflexivity. match goal with X : Reader_only _ _ _ |- _ => destruct X as (Q & _) end. unfold sent_of, p_of. rewrite Q. reflexivity.
Qed.
Theorem c_stop k k' c z z' : c_shut h k c -> old G k (FSent c ToServer z) -> old G k' (FSent c ToServer z') -> length z' <= length z.
Proof.
  intros (-> & p & x & E & Cx) (Lk & Z) (Lk' & Z'). apply tsent in Z, Z'. subst z z'. destruct (Nat.le_ge_cases k k') as [L|L].
  - destruct (ch_later k k' p x L Lk' E Cx) as (p' & x' & E' & _ & O' & S'). pose proof (cw_ok k Lk) as O. rewrite E in O. pose proof (co_len _ _ _ _ _ _ _ _ _ _ (proj2 O)) as (_ & L2). pose proof (cw_ok k' Lk') as O2. rewrite E' in O2. pose proof (co_len _ _ _ _ _ _ _ _ _ _ (proj2 O2)) as (_ & L3).
    rewrite E, E'. cbn [DeltaChunkRun.tab_c a_z]. rewrite S', !length_app, !length_firstn. unfold bytes in *. lia.
  - exact (ow_z _ _ _ _ (cw_on k' k L Lk) Back).
Qed.

(** ** What the programs did, and no desync *)
Local Abbreviation asks_line := ((Front, ToServer) : line_t).
Definition c_all : TRDesync.deed line_t -> Prop := Did_g G (c_part h M) (c_shut h).
Definition C_deeds (d : TRDesync.deed line_t) : Prop := c_all d /\ ~ Of_client d.
Definition C_took (l : line_t) (x : nat) (n : xid) : Prop := Took_g G (c_part h M) l x n /\ l <> asks_line.
Definition C_unsent (l : line_t) (x : nat) : Prop := TRHistMade.Nowhere C_deeds l x /\ l <> asks_line.
Lemma c_unsent l x : C_unsent l x -> Unsent_g G (c_part h M) (c_shut h) l x.
Proof. intros (N & Nl) a z e D. apply (N a z e). split; [exact D|]. exact Nl. Qed.
Theorem chunk_no_desync : ~ TRUnits.Desync_u C_deeds C_took C_unsent.
Proof.
  intros D. apply (no_desync_g G M (c_part h M) (c_shut h) c_laid c_ask c_rsp c_stop). fold c_all.
  assert (Le : forall d, C_deeds d -> c_all d) by (intros d (X & _); exact X). apply TRUnits.desync_u_is in D. apply TRUnits.desync_u_is.
  destruct D as [D|(l & x & n & (T & _) & U)]; [left; exact (TRDesync.desync_more _ _ Le D)|right]. exists l, x, n. split; [exact T|exact (c_unsent _ _ U)].
Qed.
(** The four places, of the request under way or at its end. *)
Theorem c_places k c i a m b y : k <= M -> Ask_ G k c i a m b -> c_part h M k c ToServer i a y -> y <= length (a_z (tab_c (h k)) c) /\ y <= a + m /\ (b = false -> length (a_z (tab_c (h k)) c) <= a + m) /\ forall k' n, old G k' (FPut c i a n) -> m <= n.
Proof. exact (places _ _ M _ cw_sound cw_on c_dec_ok (c_part h M) c_ask k c i a m b y). Qed.
End HIST.

(** ** The runs of IV-XIV-B (first and third condition of the extension) *)
Section OLD.
Variables (h : nat -> wst) (M : nat).
Definition wide_c (k : nat) : chst := C_run (h k).
Theorem c_embeds : Wide K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp h M -> Cwide wide_c M.
Proof.
  intros A. constructor.
  - assert (X : forall w, wrun w -> crun_ (C_run w)) by (induction 1 as [|w w' _ IH S]; [exact (CR_0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)|eapply CR_S; [exact IH|apply CS_run; exact S]]). exact (X _ (wd_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A)).
  - intros k Lk. apply CS_run. exact (wd_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A k Lk).
  - exact (wd_here _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A).
Qed.
Lemma facts_before k g : C_facts wide_c M k g <-> embed (Any_facts K B h M) k g.
Proof. destruct g as [f|u]; cbn [embed]; [reflexivity|]. split; [intros (_ & E & _); discriminate E|intros []]. Qed.
Lemma part_before k c w i a z : c_part wide_c M k c w i a z <-> any_part K h M k c w i a z.
Proof. split; [intros (Lk & [H|(p & x & E & _)]); [split; assumption|discriminate E]|intros (Lk & H); split; [exact Lk|left; exact H]]. Qed.
Lemma shut_before k c : ~ c_shut wide_c k c.
Proof. intros (_ & p & x & E & _). discriminate E. Qed.
Theorem c_deeds_before d : C_deeds wide_c M d <-> Any_deeds K B h M d.
Proof.
  unfold C_deeds, Any_deeds, c_all, any_all. rewrite <- did_embeds_h. split; intros (D & N); (split; [|exact N]); revert D; apply did_g_more; intros.
  1: apply facts_before; assumption. 1: apply part_before; assumption. 1: eapply shut_before; eassumption. 1: apply facts_before; assumption. 1: apply part_before; assumption. contradiction.
Qed.
Theorem c_took_before l x n : C_took wide_c M l x n <-> Any_took K B h M l x n.
Proof.
  unfold C_took, Any_took. assert (E : Took_g (C_facts wide_c M) (c_part wide_c M) l x n <-> Took_h (Any_facts K B h M) (any_part K h M) l x n); [|rewrite E; reflexivity].
  unfold Took_g. split; intros [l0 x0 n0 T|k c w i a z x0 P R].
  1, 3: apply TH_took; destruct T; [eapply T_read|eapply T_pass|eapply T_took]; try eassumption; first [exact (proj1 (facts_before _ (Fixed _)) H)|exact H].
  - eapply TH_half; [apply part_before; exact P|exact R].
  - eapply TH_half; [apply part_before; exact P|exact R].
Qed.
Theorem c_unsent_before l x : C_unsent wide_c M l x <-> Any_unsent K B h M l x.
Proof. unfold C_unsent, Any_unsent, TRHistMade.Nowhere. split; intros (N & Nl); (split; [|exact Nl]); intros a z e D; apply (N a z e), c_deeds_before; exact D. Qed.
End OLD.
End GEN.
