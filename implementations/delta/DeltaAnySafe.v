(** * IV1035 (file DeltaAnySafe): no desync between HAProxy and nginx, whatever
      octets the client wrote, while HAProxy accepts them

    [Accepts h M]: the states [h 0], ..., [h M] of a run in which the client
    may write any octets.  No list of requests is given, and none is said to
    be well-formed.  What is asked of each state is in [DeltaAnyState.Here].

    [Any_facts]: what is read of the states, by the tables of DeltaAnyTab.
    [Halfway_a]: a message of which nginx, or HAProxy, has read a part.

    What the client meant by its octets is not known, so nothing is said of
    it: [Any_deeds] has no request that the client put or asked, and
    [Any_took], [Any_unsent] have none of its octets.  What HAProxy read of
    them it got, and that is all.  So the result is about

    - each request that HAProxy wrote and nginx read,
    - each response that nginx wrote and HAProxy read,
    - which request HAProxy forwarded for which that it had read, and which
      response it passed on for which.

    It is not about whether the client meant the same requests.

    [any_no_desync]: there is no desync in the sense of SD 2.0.  No axiom. *)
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
From IVDelta Require Import DeltaJoint DeltaFlowJoint DeltaFact DeltaTable DeltaAnyRead DeltaAnyText DeltaAnyLog DeltaAnySpans DeltaAnyState DeltaAnyTab DeltaAnyOn.
From IVDelta Require Import DeltaLaid DeltaFactTR DeltaCore DeltaHalf DeltaReuse.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.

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

Local Abbreviation line_t := (conn * dir)%type.
Local Abbreviation wire t := (i_wire (x_i (nx t))).

(** ** A message of which its reader has a part *)
Inductive Halfway_a (s : str) : conn -> dir -> nat -> nat -> nat -> Prop :=
| HA_ngx_ask sp : NgxPartial.ngx_ip (x_j (nx (at_t s))) = Some sp -> Halfway_a s Back ToServer (length (j_lives (x_j (nx (at_t s))))) (fst sp) (snd sp)
| HA_hap_rsp m : reading (hp (at_t s)) = Some m -> 0 < pl_up K (st_p K s) ->
    Halfway_a s Back ToClient (now_up (hp (at_t s))) (p_pos (hp (at_t s))) (p_pos (hp (at_t s)) + pl_up K (st_p K s)).
Section ONE.
Variable t : two_st K.
Hypotheses (Rn : TRun t) (He : Here t).
Lemma next_any m : reading (hp t) = Some m -> waits (hp t) <> [] -> exists te, nth_error (E t) (nR t) = Some te /\ t_no te = now_up (hp t) /\ forall rest, done m (t_txt te ++ rest) = Some (length (t_txt te)).
Proof.
  intros Rd Nw. destruct (wire_all K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 BRm BRi CRm Xf rp t Rn) as (zw & z3 & W6 & W3). destruct (read_in K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp t Rn He) as (_ & Ps & Lp). destruct (same_ev K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp t Rn He) as (Mt & _).
  pose proof (any_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp t Rn) as Nl. pose proof (any_elog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp t Rn) as El. destruct (owned _ _ _ _ _ _ _ _ Nl) as (Pp & _).
  assert (Lr : nR t < length (E t)).
  { destruct (Nat.lt_ge_cases (nR t) (length (E t))) as [Q|Q]; [exact Q|exfalso]. rewrite firstn_all2 in Ps by exact Q. rewrite W3, W6, !length_app in Ps. apply Nw. unfold waits. apply skipn_all2. lia. }
  destruct (nth_some _ _ Lr) as (te & Ek). exists te. split; [exact Ek|]. unfold reading in Rd. destruct (p_bcur (hp t)) as [a|] eqn:Eb; [|discriminate Rd]. destruct (HapBack.b_cur (p_back (hp t))) as [st|] eqn:Es; [|discriminate Rd]. destruct (p_res (hp t)) eqn:Rs; [discriminate Rd|]. injection Rd as <-.
  destruct (pt_back _ _ _ _ _ _ Pp a Eb) as (_ & _ & Nr). rewrite Rs in Nr. pose proof (pt_st _ _ _ _ _ _ Pp st Es) as Lg.
  assert (Tn : t_no te = now_up (hp t)).
  { set (k := nR t) in *. rewrite (early_counted _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ El k te Ek), <- Nr. unfold finals. rewrite Mt, NgxInterim.put_firstn. generalize (firstn k (E t)) 0. induction l as [|x l IH]; intros b; [reflexivity|]. unfold NgxInterim.tfin in *. cbn [NgxInterim.put filter ev_fin]. destruct (t_fin x); cbn [length]; rewrite <- (IH (b + length (t_txt x))); reflexivity. }
  split; [exact Tn|]. rewrite <- Tn in Lg. pose proof (answers K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp t Rn He _ te _ Ek Lg) as Tx. cbn [snd] in Tx. intros rest. destruct (t_fin te).
  - destruct Tx as (r & Ok & -> & Nc). destruct (done_reads1 _ _ _ _ _ (ngx_reads true _ r [] Ok Nc)) as (D & _). exact (proj1 (done_more _ _ _ rest D)).
  - rewrite Tx. destruct (done_reads100 (meth_of (HapBack.s_h st)) _ _ _ (reads_s100 [])) as (D & _). exact (proj1 (done_more _ _ _ rest D)).
Qed.
End ONE.

(** ** What is read of the states *)
Definition Any_facts (h : nat -> str) (M k : nat) (f : ifact) : Prop := k <= M /\ TabFact (fun k => tab_of (h k)) (DeltaFlowJoint.Decided K h M) k f.
Definition any_part (h : nat -> str) (M k : nat) (c : conn) (w : dir) (i a z : nat) : Prop := k <= M /\ Halfway_a (h k) c w i a z.
Record Accepts (h : nat -> str) (M : nat) : Prop := mkAccepts {
  ac_start : FRun (h 0); ac_step : forall k, k < M -> FStep (h k) (h (S k));
  ac_here : forall k, k <= M -> Here (at_t (h k)) }.
Section HIST.
Variables (h : nat -> str) (M : nat).
Hypothesis A : Accepts h M.
Lemma ac_run k : k <= M -> FRun (h k).
Proof. induction k as [|k IH]; intros Lk; [exact (ac_start _ _ A)|]. eapply SRS; [apply IH; lia|apply (ac_step _ _ A); lia]. Qed.
Theorem any_laid : Laid (Any_facts h M) M.
Proof.
  apply table_laid.
  - intros k Lk. exact (sound_tab K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp (h k) (ac_run k Lk) (ac_here _ _ A k Lk)).
  - intros k k' L Lk. exact (on_any K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp h M (ac_start _ _ A) (ac_step _ _ A) (ac_here _ _ A) k k' L Lk).
  - intros p c (E1 & Lm & _). split; [exact Lm|exact E1].
Qed.
Lemma any_ask k c i a z : any_part h M k c ToServer i a z -> exists n s, Any_facts h M k (FPut c i a n) /\ Any_facts h M k (FSent c ToServer s) /\ a < z <= a + n /\ z <= length s.
Proof.
  intros (Lk & H). inversion H as [sp Ip|]; subst. pose proof (ac_run k Lk) as R. pose proof (f_trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R) as Rt. pose proof (ac_here _ _ A k Lk) as Hk. set (t := at_t (h k)) in *.
  destruct (asks_are K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp t Rt Hk) as (aa & zg & Fa & Eg & _). pose proof (any_elog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp t Rt) as El.
  assert (X : let n := length (j_lives (x_j (nx t))) in n < length (asks_t t) /\ fst sp = fst (HapFwdObs.place (asks_t t) n) /\ fst sp < snd sp /\ snd sp <= snd (HapFwdObs.place (asks_t t) n) /\ snd sp <= length (j_got (x_j (nx t)))) by (eapply ip_place; [..|exact Fa|exact (he_short _ _ _ _ Hk)|exact El|exact Eg|exact (he_going _ _ _ _ Hk)|exact Ip]; eassumption).
  cbv zeta in X. destruct X as (Lq & F & L1 & L2 & L3). destruct (nth_some _ _ Lq) as (u & Eu). unfold HapFwdObs.place in F, L2. cbn [fst snd] in F, L2. rewrite !DeltaPartial.xlen_us in *. rewrite (at_us_S _ _ _ Eu) in L2.
  destruct (came_len K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp t Rt) as (C1 & C2). exists (length u), (sent_of K (hs t)). split; [split; [exact Lk|]|split; [split; [exact Lk|]|split; lia]].
  - apply tput. exists u. split; [exact Eu|]. split; [exact F|]. split; [reflexivity|]. cbn [DeltaAnyTab.tab_of a_z]. fold t. lia.
  - apply tsent. reflexivity.
Qed.
Lemma any_rsp k c i a z : any_part h M k c ToClient i a z -> exists s, Any_facts h M k (FSent c ToClient s) /\ a < z <= length s /\
  ((exists p t fin, Any_facts h M k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ Any_facts h M k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g)).
Proof.
  intros (Lk & H). inversion H as [|m Rd Lu0]; subst. pose proof (ac_run k Lk) as R. pose proof (f_trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp _ R) as Rt. pose proof (ac_here _ _ A k Lk) as Hk. set (p := st_p K (h k)) in *. set (t := pl_t K p) in *.
  assert (Ap : Ahead K rp [] p) by (eapply ahead; eapply RplyStream.under; exact R). pose proof (ah_up _ _ _ _ Ap) as Lu. pose proof (ah_first _ _ _ _ Ap m Rd) as Lf. fold t in Lu, Lf.
  assert (Nw : waits (hp t) <> []) by (intros Q; rewrite Q in Lu; cbn in Lu; lia). destruct (next_any t Rt Hk m Rd Nw) as (te & Ek & No & Dn).
  destruct (wire_all K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 BRm BRi CRm Xf rp t Rt) as (zw & z3 & W6 & W3). destruct (read_in K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp t Rt Hk) as (_ & Ps & Lp).
  assert (Wx : exists y, waits (hp t) ++ zw ++ z3 = t_txt te ++ y).
  { exists (NgxInterim.texts (skipn (S (nR t)) (E t))). assert (X : skipn (p_pos (hp t)) (NgxInterim.texts (E t)) = waits (hp t) ++ zw ++ z3) by (rewrite W3, W6, <- app_assoc; unfold waits; apply skipn_less; exact Lp). rewrite <- X, Ps.
    rewrite <- (firstn_skipn (nR t) (E t)) at 2. rewrite NgxInterim.texts_app, skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. rewrite (skipn_nth _ _ _ Ek). reflexivity. }
  destruct Wx as (y & Wx). assert (Le : pl_up K p <= length (t_txt te)).
  { destruct (Nat.le_gt_cases (pl_up K p) (length (t_txt te))) as [Q|Q]; [exact Q|exfalso]. destruct (DeltaReply.front_of cap _ _ _ _ (pred (pl_up K p)) Wx ltac:(lia)) as (r & Fr). rewrite Fr, Dn in Lf. discriminate Lf. }
  assert (Lw : length (p_in (hp t)) <= length (wire t)) by (rewrite W6, length_app; lia). assert (Lz : p_pos (hp t) + pl_up K p <= length (p_in (hp t))) by (unfold waits in Lu; rewrite length_skipn in Lu; lia).
  exists (wire t). split; [split; [exact Lk|]; apply tsent; reflexivity|]. split; [lia|]. left. exists (nR t), (t_txt te), (t_fin te). split; [|lia]. split; [exact Lk|]. apply tgave. cbn [DeltaAnyTab.tab_of r_l]. fold p t. split; [rewrite <- No; exact (up_nth K (h k) _ _ Ek)|].
  assert (Tx : txs (up_items t) = map t_txt (E t)) by exact (up_texts K (h k)). rewrite Tx, Ps. unfold at_us, NgxInterim.texts. rewrite firstn_map. reflexivity.
Qed.

(** ** What the programs did, and what is not said of the client *)
Local Abbreviation asks_line := ((Front, ToServer) : line_t).
Definition any_all : TRDesync.deed line_t -> Prop := Did_h (Any_facts h M) (any_part h M).
Definition Of_client (d : TRDesync.deed line_t) : Prop := match d with TRDesync.Put l _ _ _ => l = asks_line | TRDesync.Asked q _ => fst q = asks_line | _ => False end.
Definition Any_deeds (d : TRDesync.deed line_t) : Prop := any_all d /\ ~ Of_client d.
Definition Any_took (l : line_t) (x : nat) (n : xid) : Prop := Took_h (Any_facts h M) (any_part h M) l x n /\ l <> asks_line.
Definition Any_unsent (l : line_t) (x : nat) : Prop := TRHistMade.Nowhere Any_deeds l x /\ l <> asks_line.
Lemma any_unsent l x : Any_unsent l x -> Unsent_h (Any_facts h M) (any_part h M) l x.
Proof. intros (N & Nl) a z e D. apply (N a z e). split; [exact D|]. exact Nl. Qed.
Theorem any_no_desync : ~ TRUnits.Desync_u Any_deeds Any_took Any_unsent.
Proof.
  intros D. apply (no_desync_any _ _ (any_part h M) any_laid any_ask any_rsp). fold any_all.
  assert (Le : forall d, Any_deeds d -> any_all d) by (intros d (X & _); exact X).
  destruct D as [[D|(l & x & n & (T & _) & U)]|[D|[D|D]]].
  - left. left. destruct D; [eapply TRDesync.DM_inside|eapply TRDesync.DM_across|eapply TRDesync.DM_short|eapply TRDesync.DM_long|eapply TRDesync.DM_cut]; eauto.
  - left. right. exists l, x, n. split; [exact T|exact (any_unsent _ _ U)].
  - right. left. destruct D as (l & a & z & e & x & q & n & n' & D1 & D2 & D3 & D4 & D5 & D6). exists l, a, z, e, x, q, n, n'. auto 10.
  - right. right. left. destruct D; [eapply TRDesync.DA_other|eapply TRDesync.DA_none|eapply TRDesync.DA_passed|eapply TRDesync.DA_own|eapply TRDesync.DA_passed_none]; eauto.
  - right. right. right. destruct D as (m & x & y & D1 & D2 & D3). exists m, x, y. auto.
Qed.
End HIST.
End GEN.
