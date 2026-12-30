(** * IV1059, third part (file DeltaChunkAll): nothing that HAProxy and
      nginx did is left out of the deeds, with a chunked request under way

    [DeltaChunkSafe.chunk_no_desync] says that there is no desync among
    [C_deeds].  That says nothing if something is missing there.

    [low]: the same history without the chunked request; it is a history of
    IV-XIV-B ([low_wide]).
    - [deeds_up], [took_up]: every deed of it is one of the whole.  So what
      [DeltaAnyAll] says of its states, the responses and the refusal
      included, holds here;
    - [chunk_put]: what HAProxy wrote of the chunked request is one message,
      begun at one place, with its number, open, over or cut;
    - [chunk_took], [chunk_half]: what nginx read of it, whole or in part;
    - [chunk_behalf]: the request of the client that it is passed on for;
    - [c_octet]: each octet on the line to nginx, and on the two lines of
      responses, is in a message that was put there.

    Each statement begins at a state of the programs.  Not there, as in
    IV-XIV-B: what the client meant by its octets.  No axiom. *)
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
From IVDelta Require Import DeltaPend DeltaPendTab DeltaAnyRefuse DeltaAnySafe DeltaChunkRun DeltaChunkSafe.
From IVDelta Require Import DeltaAnyAll.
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
Local Abbreviation Cwide := (Cwide K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).
Local Abbreviation Wide := (Wide K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp).

(** ** The run below, without the chunked request *)
Definition lower (c : chst) : wst := match c with DeltaChunkRun.C_run _ w => w | DeltaChunkRun.C_ch _ p _ => W_run K (Whole p) end.
Lemma lower_step c c' : cstp c c' -> wstep (lower c) (lower c').
Proof. intros S. destruct S; cbn [lower]; try apply WS_stay; [assumption|]. apply WS_run, SWhole. assumption. Qed.
Lemma lower_run c : crun_ c -> wrun (lower c).
Proof. induction 1 as [|c c' _ IH S]; [apply WR0|]. eapply WRS; [exact IH|apply lower_step; exact S]. Qed.
Lemma lower_here c : Here_c c -> Here_w (lower c).
Proof. destruct c as [w|p x]; intros H; [exact H|exact (proj1 H)]. Qed.
Section HIST.
Variables (h : nat -> chst) (M : nat).
Hypothesis A : Cwide h M.
Definition low (k : nat) : wst := lower (h k).
Theorem low_wide : Wide low M.
Proof.
  constructor; [apply lower_run; exact (cw_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A)| |].
  - intros k L. apply lower_step. exact (cw_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A k L).
  - intros k L. apply lower_here. exact (cw_here _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A k L).
Qed.
Lemma low_base k : bases K low k = cbase (h k). Proof. unfold bases, low. destruct (h k); reflexivity. Qed.
Local Abbreviation F0 := (Any_facts K B low M).
Local Abbreviation F1 := (old (C_facts K B h M)).
Lemma ch_oks k p x : k <= M -> h k = C_ch p x -> Rests K (pl_t K p) /\ Ch_ok K cap V Call Disp PCall KR B p x.
Proof. intros L E0. pose proof (cw_ok K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp h M A k L) as O. rewrite E0 in O. destruct O as (_ & O). split; [exact (proj1 (co_rests _ _ _ _ _ _ _ _ _ _ O))|exact O]. Qed.
(** What is a fact of the run below is one here, but for the octets towards
    nginx so far: there are more of them. *)
Lemma fact_up k f : F0 k f -> (forall z, f <> FSent Back ToServer z) -> (forall z, f <> FCame Back ToServer z) -> F1 k f.
Proof.
  intros (L & F) N1 N2. split; [exact L|]. destruct F as [c f Vf|g G|p c D Lc|i j W|f G].
  - refine (TF_view _ _ k c f _). unfold low in Vf. destruct (h k) as [w|p x] eqn:Ek; [exact Vf|]. cbn [lower DeltaAnyRefuse.tab_w] in Vf. destruct c.
    + destruct Vf; constructor; assumption.
    + destruct (ch_oks k p x L Ek) as ((R1 & R2 & R3) & _). destruct Vf as [| | | |i a n I|i a e I|p0 i a t fin N|p0 i a e fin N|S|S|S]; try (destruct (N1 _ eq_refl)); try (destruct (N2 _ eq_refl)); try (constructor; assumption); try exact (VF_rsp Back (view_t Back (tab_c (C_ch p x)))); try exact (VF_got Back (view_t Back (tab_c (C_ch p x)))).
      * apply put_from in I as (u & Eu & -> & -> & Lo). cbn [view_t DeltaAnyTab.tab_of a_us a_z] in Eu, Lo |- *. pose proof (nth_lt _ _ _ Eu) as Li.
        change (at_t (Whole p)) with (pl_t K p) in *. rewrite <- (at_us_old (asks_t (pl_t K p)) (of_text x) i) by lia. apply VF_put. apply put_there; [exact (nth_old _ _ _ _ Eu)|]. cbn [DeltaChunkRun.tab_c a_us a_z]. rewrite at_us_old by lia. rewrite length_app. unfold bytes in *. lia.
      * cbn [view_t v_took DeltaAnyTab.tab_of a_us a_n] in I. unfold took_ in I. apply in_map_iff in I as (j & Q & I). injection Q as <- <- <-. apply in_seq in I as (_ & I). apply VF_took. cbn [view_t v_took DeltaChunkRun.tab_c a_us a_n].
        change (at_t (Whole p)) with (pl_t K p) in *. rewrite <- (at_us_old (asks_t (pl_t K p)) (of_text x) j) by lia. rewrite <- (at_us_old (asks_t (pl_t K p)) (of_text x) (S j)) by lia. apply took_in. lia.
  - apply TF_going. unfold low in G. destruct (h k); exact G.
  - apply TF_from; [|exact Lc]. unfold c_dec. assert (Sh : Same_hist K (bases K low) (fun k => cbase (h k)) M) by (intros i _; symmetry; apply low_base). eapply decided_on; [exact cap|exact Sh|apply le_n|exact D].
  - apply TF_fwd. unfold low in W. destruct (h k) as [w|p x]; [exact W|]. exact (nth_old _ _ _ _ W).
  - apply TF_framed. unfold low in G. destruct (h k); exact G.
Qed.
Lemma fact_same k f w : h k = C_run w -> F0 k f -> F1 k f.
Proof.
  intros Ek (L & F). split; [exact L|]. destruct F as [c f Vf|g G|p c D Lc|i j W|f G].
  - refine (TF_view _ _ k c f _). unfold low in Vf. rewrite Ek in Vf |- *. exact Vf.
  - apply TF_going. unfold low in G. rewrite Ek in G |- *. exact G.
  - refine (proj2 (fact_up k _ _ _ _)); [split; [exact L|apply TF_from; assumption]|discriminate|discriminate].
  - apply TF_fwd. unfold low in W. rewrite Ek in W |- *. exact W.
  - apply TF_framed. unfold low in G. rewrite Ek in G |- *. exact G.
Qed.
Lemma stands_up c i q : Stands F0 c i q -> Stands F1 c i q.
Proof. intros [E0|(k & j & a & E0 & F)]; [left; exact E0|right; exists k, j, a; split; [exact E0|]]. apply fact_up; [exact F|discriminate|discriminate]. Qed.
Lemma done_same a n (z z' : bytes) : a + n <= length z -> length z <= length z' -> TRDesync.Put (Back, ToServer) a (Nat.min (a + n) (length z)) (done_of (a + n) (length z) false) = TRDesync.Put (Back, ToServer) a (Nat.min (a + n) (length z')) (done_of (a + n) (length z') false).
Proof. intros L L'. unfold done_of. rewrite !Nat.min_l by lia. rewrite !(proj2 (Nat.leb_le _ _)) by lia. reflexivity. Qed.
Local Ltac up := first [apply fact_up; [eassumption|discriminate|discriminate]|apply stands_up; eassumption|eassumption].
Lemma did_up d : Did F0 d -> Did F1 d.
Proof.
  intros D. destruct D.
  2-19: solve [econstructor; up].
  destruct c; [econstructor; up|]. pose proof H as (L & _). destruct (h k) as [w|p x] eqn:Ek; [econstructor; eapply fact_same; eassumption|].
  destruct (ch_oks k p x L Ek) as ((_ & Rs & _) & _). pose proof H as (_ & P). pose proof H0 as (_ & Z). apply tput in P as (u & Eu & -> & -> & _). apply tsent in Z. subst z. unfold low in *. rewrite Ek in *. cbn [lower DeltaAnyRefuse.tab_w DeltaAnyTab.tab_of a_us a_z] in *. change (at_t (Whole p)) with (pl_t K p) in *.
  rewrite (done_same _ _ _ (sent (pl_t K p) ++ firstn (ch_out x) (ch_text x))).
  - eapply D_put; [apply fact_up; [exact H|discriminate|discriminate]|]. split; [exact L|]. apply tsent. rewrite Ek. reflexivity.
  - rewrite <- (at_us_S _ _ _ Eu). unfold bytes in *. rewrite Rs. apply at_le.
  - rewrite length_app. lia.
Qed.
Lemma part_up k c w i a z : any_part K low M k c w i a z -> c_part K h M k c w i a z.
Proof. intros (L & H). split; [exact L|]. left. rewrite <- low_base. exact H. Qed.
(** Every deed of the run below is one of this run.  So [DeltaAnyAll], which
    begins at the states, says of [low] what is here for all but the chunked
    request itself. *)
Theorem deeds_up d : Any_deeds K B low M d -> C_deeds K B h M d.
Proof.
  intros (D & N). split; [|exact N]. apply DG_old, DA_did. destruct D as [d D|k c w i a z P|k c i a z x P R]; [apply DH_did, did_up; exact D|eapply DH_got, part_up; exact P|eapply DH_used; [apply part_up; exact P|exact R]].
Qed.
Theorem took_up l x n : Any_took K B low M l x n -> C_took K B h M l x n.
Proof.
  intros (T & N). split; [|exact N]. destruct T as [l x n T|k c w i a z x P R].
  - apply TH_took. destruct T; [eapply T_read|eapply T_pass|eapply T_took]; try eassumption; (apply fact_up; [eassumption|discriminate|discriminate]).
  - eapply TH_half; [apply part_up; exact P|exact R].
Qed.

(** ** The chunked request *)
Local Abbreviation Deed := (C_deeds K B h M).
Section AT.
Variables (k : nat) (p : plus K) (x : ch).
Hypotheses (L : k <= M) (Ek : h k = C_ch p x).
Local Abbreviation j0 := (length (asks_t (pl_t K p))).
Local Abbreviation a0 := (length (concat (asks_t (pl_t K p)))).
Lemma sent_c : F1 k (FSent Back ToServer (sent (pl_t K p) ++ firstn (ch_out x) (ch_text x))).
Proof. split; [exact L|]. apply tsent. rewrite Ek. reflexivity. Qed.
Lemma sent_len : length (sent (pl_t K p) ++ firstn (ch_out x) (ch_text x)) = a0 + ch_out x.
Proof. destruct (ch_oks k p x L Ek) as ((_ & Rs & _) & O). pose proof (proj2 (co_len _ _ _ _ _ _ _ _ _ _ O)) as Lo. rewrite length_app, length_firstn, Rs. unfold bytes in *. lia. Qed.
Lemma put_c : ended x = true -> 0 < ch_out x -> F1 k (FPut Back j0 a0 (length (ch_text x))).
Proof.
  intros En Lo. pose proof sent_len as Ls. split; [exact L|]. apply tput. rewrite Ek. cbn [tab_c a_us a_z]. unfold of_text. rewrite En. exists (ch_text x). split; [apply nth_new|]. split; [|split; [reflexivity|unfold bytes in *; lia]].
  rewrite at_us_old by (apply le_n). symmetry. symmetry. apply us_all.
Qed.
Lemma under_c : ended x = false -> 0 < ch_out x -> C_facts K B h M k (Under (Pend Back j0 a0 (length (ch_text x)) (ch_up x))).
Proof.
  intros En Lo. split; [exact L|]. rewrite Ek. cbn [way_c pn_c pn_no pn_at pn_len pn_up]. unfold DeltaPendTab.base. cbn [tab_c a_us]. unfold of_text. rewrite En. destruct (Nat.eqb_spec (ch_out x) 0) as [Q|_]; [lia|]. rewrite app_nil_r. repeat split.
Qed.
(** Each octet of it that HAProxy wrote is in it: one message, begun at one
    place, with its number, whether its end is decided or not. *)
Theorem chunk_put : 0 < ch_out x -> Deed (TRDesync.Put (Back, ToServer) a0 (a0 + ch_out x) (if ended x then done_of (length (ch_text x)) (ch_out x) false else if ch_up x then TRDesync.Cut else TRDesync.Open_)) /\
  Deed (TRDesync.Asked ((Back, ToServer), a0) (who Back j0)).
Proof.
  intros Lo. pose proof sent_len as Ls. pose proof sent_c as Z. pose proof (proj2 (co_len _ _ _ _ _ _ _ _ _ _ (proj2 (ch_oks k p x L Ek)))) as Lt. destruct (ended x) eqn:En.
  - pose proof (put_c En Lo) as P. split; (split; [apply DG_old, DA_did, DH_did|intros Q; discriminate Q]).
    + pose proof (D_put _ _ _ _ _ _ _ P Z) as D. rewrite Ls in D. replace (Nat.min (a0 + length (ch_text x)) (a0 + ch_out x)) with (a0 + ch_out x) in D by (unfold bytes in *; lia).
      replace (done_of (length (ch_text x)) (ch_out x) false) with (done_of (a0 + length (ch_text x)) (a0 + ch_out x) false); [exact D|]. unfold done_of. destruct (Nat.leb_spec (length (ch_text x)) (ch_out x)); [rewrite (proj2 (Nat.leb_le _ _)) by lia|rewrite (proj2 (Nat.leb_gt _ _)) by lia]; reflexivity.
    + exact (D_asked _ _ _ _ _ _ P).
  - pose proof (under_c En Lo) as P. split; (split; [|intros Q; discriminate Q]).
    + pose proof (DG_put _ (c_part K h M) (c_shut K h) _ _ _ _ _ _ _ P Z) as D. rewrite Ls in D. replace (Nat.min (a0 + length (ch_text x)) (a0 + ch_out x)) with (a0 + ch_out x) in D by (unfold bytes in *; lia). exact D.
    + exact (DG_asked _ _ _ _ _ _ _ _ _ P).
Qed.
(** What nginx read of it: whole, and then HAProxy had decided its end there. *)
Theorem chunk_took : ch_rd x = true -> ended x = true /\ Deed (TRDesync.Got (Back, ToServer) a0 (a0 + length (ch_text x)) true) /\ forall y, a0 <= y < a0 + length (ch_text x) -> C_took K B h M (Back, ToServer) y (who Back j0).
Proof.
  intros Rd. destruct (ch_oks k p x L Ek) as ((R1 & _) & O). pose proof (cw_here _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A k L) as He. rewrite Ek in He.
  destruct (read_whole K cap on V Call Disp PCall KR B CS p x O He Rd) as (Ed & _). assert (En : ended x = true) by (unfold ended; rewrite Ed; reflexivity). split; [exact En|].
  assert (F : F1 k (FTook Back j0 a0 (a0 + length (ch_text x)))).
  { split; [exact L|]. refine (TF_view _ _ k Back _ _). rewrite Ek. apply VF_took. cbn [view_t v_took tab_c a_us a_n]. unfold of_text. rewrite En, Rd.
    assert (Q1 : at_us (asks_t (pl_t K p) ++ [ch_text x]) j0 = a0) by (rewrite at_us_old by (apply le_n); symmetry; apply us_all).
    pose proof (at_us_S (asks_t (pl_t K p) ++ [ch_text x]) j0 (ch_text x) (nth_new _ _)) as Q2. rewrite Q1 in Q2. rewrite <- Q2, <- Q1. apply took_in. lia. }
  split; [split; [apply DG_old, DA_did, DH_did; exact (D_took _ _ _ _ _ _ F)|intros Q; exact Q]|]. intros y Ly. split; [eapply TH_took, T_took; [exact F|exact Ly]|discriminate].
Qed.
(** Or a part of it. *)
Theorem chunk_half : ch_rd x = false -> 0 < ch_see x -> Deed (TRDesync.Got (Back, ToServer) a0 (a0 + ch_see x) false) /\ forall y, a0 <= y < a0 + ch_see x -> C_took K B h M (Back, ToServer) y (who Back j0).
Proof.
  intros Rd Ls. assert (P : c_part K h M k Back ToServer j0 a0 (a0 + ch_see x)) by (split; [exact L|]; right; exists p, x; repeat split; assumption).
  split; [split; [apply DG_old, DA_did; exact (DH_got _ _ _ _ _ _ _ _ P)|intros Q; exact Q]|]. intros y Ly. split; [eapply TH_half; [exact P|exact Ly]|discriminate].
Qed.
(** It is passed on for the request at which HAProxy's reader of the client
    is, and that one begins where the ones before it end. *)
Theorem chunk_behalf : 0 < ch_out x -> let i := HapFeed.nreq K (s_f K (hs (pl_t K p))) in
  exists q, Stands F1 Front i q /\ Deed (TRDesync.Behalf ((Back, ToServer), a0) ((Front, ToServer), q)).
Proof.
  intros Lo i. destruct (ch_oks k p x L Ek) as ((R1 & R2 & R3) & O).
  assert (St : exists q, Stands F1 Front i q).
  { apply (stands_low cap F1 k Front i (a_us (tab_of (Whole p)) Front) (a_n (tab_of (Whole p)) Front)); [|exact (asks_c_n K cap B (pl_t K p))].
    intros j Lj. split; [exact L|]. refine (TF_view _ _ k Front _ _). rewrite Ek. apply VF_took. exact (took_in (a_us (tab_of (Whole p)) Front) _ _ Lj). }
  destruct St as (q & St). exists q. split; [exact St|]. split; [|intros Q; exact Q].
  assert (Lat : length (att (pl_t K p)) = j0).
  { pose proof (any_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp (pl_t K p) (f_trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp (Whole p) ltac:(pose proof (cw_ok K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp h M A k L) as Q; rewrite Ek in Q; exact (proj1 Q)))) as N.
    destruct (forwarded _ _ _ _ _ _ _ _ N) as (Ln & _). rewrite Ln. symmetry. apply asks_len. }
  assert (Fw : F1 k (FFwd i j0)) by (split; [exact L|]; apply TF_fwd; rewrite Ek; cbn [tab_c t_fw]; rewrite <- Lat; apply nth_new).
  destruct (ended x) eqn:En.
  - apply DG_old, DA_did, DH_did. exact (D_behalf _ _ _ _ _ _ _ _ Fw (put_c En Lo) St).
  - exact (DG_behalf _ _ _ _ _ _ _ _ _ _ _ Fw (under_c En Lo) St).
Qed.
End AT.

(** ** Each octet on the lines *)
Definition out_c (c : chst) (l : line_t) : bytes := match c, l with
  | DeltaChunkRun.C_ch _ p x, (Back, ToServer) => sent (pl_t K p) ++ firstn (ch_out x) (ch_text x)
  | _, _ => out_w K (lower c) l end.
Theorem c_octet k c w y : k <= M -> (c, w) <> (Front, ToServer) -> y < length (out_c (h k) (c, w)) ->
  exists a z e, Deed (TRDesync.Put (c, w) a z e) /\ a <= y < z /\
    match w with ToServer => exists i, Deed (TRDesync.Asked ((c, w), a) (who c i)) | ToClient => exists q, Deed (TRDesync.Made_at ((c, w), a) ((c, ToServer), q)) end.
Proof.
  intros L N Ly. pose proof (all_octet K Kok Kq C kf cap OK QOK IO HR HM Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS rp low M low_wide k c w y L N) as X.
  assert (Up : y < length (out_w K (low k) (c, w)) -> exists a z e, Deed (TRDesync.Put (c, w) a z e) /\ a <= y < z /\
    match w with ToServer => exists i, Deed (TRDesync.Asked ((c, w), a) (who c i)) | ToClient => exists q, Deed (TRDesync.Made_at ((c, w), a) ((c, ToServer), q)) end).
  { intros Lw. destruct (X Lw) as (a & z & e & D & R & T). exists a, z, e. split; [apply deeds_up; exact D|]. split; [exact R|]. destruct w; destruct T as (i & T); exists i; apply deeds_up; exact T. }
  destruct (h k) as [w0|p x] eqn:Ek; [apply Up; unfold low; rewrite Ek; exact Ly|]. destruct c, w; try (apply Up; unfold low; rewrite Ek; exact Ly).
  destruct (Nat.lt_ge_cases y (length (sent (pl_t K p)))) as [Lw|Lw]; [apply Up; unfold low; rewrite Ek; exact Lw|]. cbn [out_c] in Ly. rewrite (sent_len k p x L Ek) in Ly. destruct (ch_oks k p x L Ek) as ((_ & R2 & _) & _). unfold bytes in *.
  destruct (chunk_put k p x L Ek ltac:(lia)) as (D1 & D2). do 3 eexists. split; [exact D1|]. split; [lia|]. eexists. exact D2.
Qed.
End HIST.
End GEN.
