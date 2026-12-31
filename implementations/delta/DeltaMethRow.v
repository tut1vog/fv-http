(** * IV1107 (file DeltaMethRow): the method of the client's request is the
      method that HAProxy writes on

    For a client whose octets are a [Row] of requests of the strict grammar,
    each by length or in chunks, and then anything:

    - [line_named]: past the header section of request number [i], the method
      that HAProxy holds is that of the client's request [i] - in the middle
      of its body, and after HAProxy gave up on it, too;
    - [row_tells]: each message that HAProxy wrote on begins with the method
      of the client's request that it is for ([DeltaCliSaid.Tells]);
    - [row_env]: so what [DeltaCliRead] asks of a run ([Env]) is a fact, but
      for the answers that are HAProxy's own; and of those only [Own_row] is
      asked: the text is a message of the configuration, cut for the method
      that HAProxy read, or, from the connection itself, not cut, and then
      the client's request is not HEAD (IV-F43 is that case).
    Nothing is assumed about how the octets arrive.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser HFOctets.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From NginxFV Require SpecChunked.
From FvNgxBridge Require ReqLineStep IVNgxTarget ImplDecide.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import HapFeedOut HapFeed.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxPartial.
From DMJoint Require Import NgxCorr NgxReadsAs ChunkReads RespAgree.
From DMHaproxy Require Import HapProxy.
From DMHaproxy Require HapFacts.
From FvHttp Require Import RRole HFSeq HFXOctets.
From IVLife Require Import RplyLook RplyPart RespEvents.
From IVDelta Require Import DeltaCover DeltaWhose DeltaDuo DeltaJoint DeltaFact DeltaLaid DeltaTable DeltaPend DeltaPendTab.
From IVDelta Require Import DeltaAnySpans DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkRead DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqNow DeltaSeqHead DeltaSeqNgx DeltaSeqRead DeltaSeqJoint DeltaSeqAns DeltaSeqCut DeltaSeqTab DeltaSeqHalf.
From DMJoint Require PartRead.
From IVDelta Require Import DeltaSeqSafe DeltaMixHap DeltaMixJoint DeltaMixTab DeltaMixSafe DeltaMixRead DeltaRespText DeltaCliText DeltaCliRow DeltaCliWalk DeltaCliSaid DeltaRecv DeltaCliRead.
From IVDelta Require Import DeltaClientChunk DeltaClientRow DeltaMixHap DeltaCliEnv DeltaOwnText DeltaMeth.
From HapFV Require Import HapObs.
From IVHF Require Import HapHF HapCap.
From IVLife Require Import HapSafe HapFeed.
From IVLife Require HapRespOut RespText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation at_place := HapFwdObs.at_place.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := (map (@length byte)).


(** ** One request *)
Lemma inv_head T s x : RqInv T s x -> (forall k, q_state s <> MHdr k) -> exists c d st len l, x = c ++ d /\ HHead T c st (q_flags s) len l (q_hdrs s) /\ q_line s = Some l.
Proof.
  intros I N. unfold RqInv in I. destruct (q_state s) as [k| | | | |] eqn:Es; [destruct (N k eq_refl)|..]; destruct I as (c & st & len & l & Hh & El & I);
    (assert (X : exists d, x = c ++ d); [|destruct X as (d & Ex); exists c, d, st, len, l; auto]);
    destruct st; cbn in I; repeat match goal with H : _ /\ _ |- _ => destruct H | H : exists _, _ |- _ => destruct H | H : _ \/ _ |- _ => destruct H end; subst; try congruence; first [eexists; reflexivity|exists []; symmetry; apply app_nil_r].
Qed.

Section ROW.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)) (HT : TlrReads (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variable B : octs.
Hypothesis LB : length B <= cap.
Local Abbreviation Ds := (DStep K Q (no_undo K) cap).
Local Abbreviation Run := (DRun K Q (no_undo K) cap).
Local Abbreviation seq := (seq_run K Kq C kf cap B).
Local Abbreviation cur c := (snd (c_at c)).
Lemma past_dec w : Past K w \/ exists k, d_st K w = MHdr k.
Proof. unfold Past. destruct (d_st K w) eqn:E; [right; eauto|left..]; intros k; congruence. Qed.
(** The step that ends the header section goes on. *)
Lemma past_live x v y k : Ds x v y -> d_st K (snd x) = MHdr k -> Past K (snd y) -> LocOk K x -> Live K (snd y).
Proof.
  intros S E P Go. unfold Past, Live, LocOk in *. destruct S; cbn [fst snd set_buf set_eos set_stat set_body set_tlr set_req set_hdr set_sc d_stat d_st] in *; try (exfalso; eapply P; eassumption); try (exfalso; eapply P; reflexivity); try congruence;
    try (exfalso; rewrite E in P; eapply P; exact E);
    try (left; exact Go); exfalso; unfold inbody in *; repeat match goal with H : _ \/ _ |- _ => destruct H end; congruence.
Qed.
Variables (row : bytes) (us : list bytes) (qs : list request).
Hypothesis RW : Row row us qs.
Definition Is_meth (i : nat) (m : bytes) : Prop := forall q, nth_error qs i = Some q -> m = req_method q.
Local Abbreviation Got := (Row_got K row).
Lemma got_back x x' : hxstep K Q kf cap x x' -> Got x' -> Got x.
Proof.
  assert (Bs : forall s s', hstep K Q kf cap s s' -> (exists z, c_had (h_c s') ++ z = row) -> exists z, c_had (h_c s) ++ z = row).
  { intros s s' S (z & Ez). destruct S; cbn [h_c feed c_had] in *; eauto; rewrite <- app_assoc in Ez; eauto. }
  intros S G. unfold Row_got in *. destruct S; cbn [hx_b with_back h_c] in *; try exact G; eapply Bs; eassumption.
Qed.
Lemma live_named x : seq x -> Got x -> Live K (cur (h_c (hx_b K x))) -> Named K Is_meth x.
Proof.
  intros R O G l N El q Eq. set (c := h_c (hx_b K x)) in *. pose proof (Forall2_length (rw_msgs _ _ _ RW)) as Ln2.
  assert (Ln : c_n c < length us) by (rewrite Ln2; apply nth_error_Some; congruence). destruct (nth_error us (c_n c)) as [u|] eqn:Eu; [|apply nth_error_None in Eu; lia].
  destruct (row_run K Kok Kq C kf OK QOK IO HR HT cap Hcap B LB row us qs RW x R O ltac:(fold c; lia)) as [(B1 & tr1 & R1 & Eh) _ _]. fold c in R1, Eh.
  destruct O as (z & Ez). fold c in Ez. destruct (c_at c) as [o w] eqn:Ec. cbn [snd] in *.
  destruct (now_used K Kok Kq C OK QOK cap _ _ _ _ R1 G N) as (y & Ey & I). destruct (inv_head _ _ _ I N) as (c0 & d & st & len & l0 & -> & Hh & El0). cbn [q_line q_flags q_hdrs d_view] in *. assert (l0 = l) as -> by congruence.
  rewrite <- app_assoc in Ey. pose proof (head_within K Kok Kq C cap OK QOK _ _ _ _ _ _ _ _ _ _ _ R1 N Ey Hh) as Lc.
  destruct (msg_at _ _ _ RW _ _ _ Eu Eq) as ((cl & (_ & Oc)) & _ & _). destruct (rw_all _ _ _ RW) as (rest & Er). rewrite Eh, Ey, Er, (concat_cut _ _ _ Eu), <- !app_assoc in Ez. apply app_inv_head in Ez.
  specialize (Oc (concat (skipn (S (c_n c)) us) ++ rest)). rewrite <- Ez in Oc. destruct Hh as (a & Hh).
  exact (head_method _ _ _ _ _ _ _ _ _ _ _ _ _ HR Hh ltac:(clear - Lc Hcap; unfold octs, bytes in *; lia) Oc).
Qed.
Lemma loc_seq x : seq x -> LocOk K (c_at (h_c (hx_b K x))).
Proof.
  assert (Bs : forall s s', hstep K Q kf cap s s' -> LocOk K (c_at (h_c s)) -> LocOk K (c_at (h_c s'))).
  { intros s s' S L. destruct S; cbn [h_c feed c_at] in *; try exact L; try (eapply loc_step; eassumption). }
  induction 1 as [|x x' _ IH S _]; [exact I|]. destruct S; cbn [hx_b with_back h_c] in *; try exact IH; eapply Bs; eassumption.
Qed.
(** And it stays when the reading was given up. *)
Theorem line_named x : seq x -> Got x -> Named K Is_meth x.
Proof.
  intros R. induction R as [|x x' R IH S St]; intros G; [intros l N _; exfalso; eapply N; reflexivity|].
  specialize (IH (got_back _ _ S G)). destruct (seq_inv K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB x R) as (_ & I). pose proof (inv_behind K Kok Kq C kf OK QOK IO cap B LB _ _ _ _ I) as Bh.
  pose proof (SRS _ _ _ _ _ _ _ _ R S St) as R'.
  pose proof (loc_seq x R) as Lo.
  assert (Bs : forall s s', hstep K Q kf cap s s' -> h_c s = h_c (hx_b K x) -> h_c s' = h_c (hx_b K x') -> Named K Is_meth x').
  { intros s s' S0 E E'. assert (Fd : forall c v y, h_c (hx_b K x) = c -> Ds (c_at c) v y -> feed K c v y = h_c (hx_b K x') -> Named K Is_meth x').
    { intros c v y Ec Sd Ey. destruct (past_dec (cur c)) as [Ps|(k & Ps)].
      - intros l N El. rewrite <- Ey in *. cbn [feed c_at c_n] in *. rewrite Ec in Bh. rewrite (ke_line _ _ _ (const_step K Kq C cap _ _ _ Sd Ps Bh)) in El. unfold Named in IH. rewrite Ec in IH. exact (IH l Ps El).
      - intros l N El. refine (live_named x' R' G _ l N El). rewrite <- Ey in *. cbn [feed c_at] in *. rewrite Ec in Lo. exact (past_live _ _ _ _ Sd Ps N Lo). }
    destruct S0; cbn [h_c] in E, E'; try (unfold Named in *; rewrite <- E', E; exact IH); try (eapply Fd; [symmetry; exact E|eassumption|exact E']).
    intros l N _. exfalso. rewrite <- E' in N. cbn [c_at snd] in N. assert (IO' : InitOk K Q kf) by (destruct IO; constructor; assumption). destruct (next_start K Q kf IO' cap _ _ _ _ _ _ H2 H3 H4) as (_ & _ & _ & _ & ->). destruct e; eapply N; reflexivity. }
  destruct S; cbn [hx_b] in *; try (eapply Bs; [eassumption|reflexivity|reflexivity]); exact IH.
Qed.
Theorem row_meth x k i : seq x -> Got x -> nth_error (g_for (h_log (hx_b K x))) k = Some i -> exists m, Is_meth i m /\ Front m (skipn (plc (hx_t K x) k) (b_put (p_back (h_p (hx_b K x))))).
Proof. intros R G. exact (meth_all K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB _ x k i R (meth_run K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB _ Got x got_back line_named R G)). Qed.
End ROW.

Section MIX.

Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)) (HT : TlrReads (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KA : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KA.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Local Abbreviation cd := (ocd V Call Disp PCall KA IR BR CR K0 Expects).
Variables (Cl : bytes -> bytes -> bytes -> Prop) (B : octs).
Hypothesis LB : length B <= cap.
Local Abbreviation rjs := (rj K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation jof := (rj_j K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation comes := (come K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation Wide := (Rwide K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B).
Local Abbreviation facts := (R_facts K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation parts := (r_part K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation shuts := (r_shut_ K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation asks_line := ((Front, ToServer) : conn * dir).
Local Abbreviation J := (jo_client (P := mix_proxy K Kq C kf cap B) (O := sq_origin cd)).
Variables (row : bytes) (us : list bytes) (qs : list request).
Hypothesis RW : Row row us qs.
Local Abbreviation ms := (map req_method qs).
Local Abbreviation Run := (jo_run (mix_proxy K Kq C kf cap B) (sq_origin cd) Any_client B).
Local Abbreviation xx j := (fx_x K (jo_px j)).
(** What the client wrote so far is of the row. *)
Definition Writes_row (j : Compose.joint (mix_proxy K Kq C kf cap B) (sq_origin cd)) : Prop := exists v, jo_client j ++ v = row.
Lemma row_words : Forall (fun m => ~ In SP m) ms.
Proof.
  apply Forall_forall. intros m I. apply in_map_iff in I as (q & <- & I). apply In_nth_error in I as (n & Eq). pose proof (Forall2_length (rw_msgs _ _ _ RW)) as Ln.
  destruct (nth_error us n) as [u|] eqn:Eu; [|apply nth_error_None in Eu; assert (n < length qs) by (apply nth_error_Some; congruence); unfold bytes in *; lia].
  destruct (msg_at _ _ _ RW _ _ _ Eu Eq) as ((cl & O) & Nc & _). exact (proj1 (proj2 (first_word (req_method q) u (ex_intro _ q (ex_intro _ cl (conj O (conj eq_refl Nc))))))).
Qed.
Lemma row_got j : Run j -> Writes_row j -> Row_got K row (xx j).
Proof.
  intros R (v & <-). destruct (low_of K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB _ R) as (I1 & _). exact (joint_got K Kq C kf cap B cd Any_client _ I1 v).
Qed.
Theorem row_tells j : Run j -> Writes_row j -> Tells K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B ms j.
Proof.
  intros R W. split; [exact row_words|]. intros k i m Ek Em. pose proof (low_seq K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB _ R) as R1.
  destruct (row_meth K Kok Kq C kf OK QOK IO HR HM HT cap Hcap B LB row us qs RW _ _ _ R1 (row_got j R W) Ek) as (m' & Im & F). rewrite nth_error_map in Em. destruct (nth_error qs i) as [q|] eqn:Eq; [|discriminate Em]. injection Em as <-. rewrite (Im q Eq) in F. exact F.
Qed.
(** [Read_as i m]: in some state of the program, with octets of the row,
    HAProxy held the request line of request [i], with the method [m]. *)
Definition Read_as (i : nat) (m : bytes) : Prop := exists x l, seq_run K Kq C kf cap B x /\ Row_got K row x /\ c_n (h_c (hx_b K x)) = i /\ Past K (snd (c_at (h_c (hx_b K x)))) /\ d_line K (snd (c_at (h_c (hx_b K x)))) = Some l /\ hl_m l = m.
Theorem read_same i m m' : Read_as i m' -> nth_error ms i = Some m -> m' = m.
Proof.
  intros (x & l & R & G & <- & N & El & <-) Em. rewrite nth_error_map in Em. destruct (nth_error qs _) as [q|] eqn:Eq; [|discriminate Em]. injection Em as <-. exact (line_named K Kok Kq C kf OK QOK IO HR HM HT cap Hcap B LB row us qs RW x R G l N El q Eq).
Qed.
Definition Own_one (i : nat) (t : bytes) : Prop := exists h c s, Err_of h c s /\ ((exists m, Read_as i m /\ t = cut_for m h c) \/ t = h ++ c /\ nth_error ms i <> Some s_HEAD).
Definition Own_row (j : Compose.joint (mix_proxy K Kq C kf cap B) (sq_origin cd)) : Prop :=
  (forall w, In w (g_wr (h_log (hx_b K (xx j)))) -> wv_fin w = true -> wv_src w = None -> Own_one (wv_no w) (at_place (p_out (h_p (hx_b K (xx j)))) (wv_at w))) /\
  match fx_tail K (jo_px j) with TOwn i e => Own_one i e | _ => Logic.True end.
Lemma own_one i t : Own_one i t -> forall m, nth_error ms i = Some m -> exists s, 200 <= s /\ Strict m t s.
Proof.
  intros (h & c & s & Er & D) m Em. exists s. split; [pose proof (er_code _ _ _ Er); lia|]. destruct D as [(m' & Rd & ->)|(-> & Nh)]; [rewrite (read_same _ _ _ Rd Em); exact (cut_strict m h c s Er)|].
  apply strict_meth; [exact (er_all _ _ _ Er)|exact (er_code _ _ _ Er)|exact (er_not _ _ _ Er)|congruence].
Qed.
Theorem row_own j : Own_row j -> Own_ok K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B ms j.
Proof. intros (A1 & A2). split; [intros w Iw Fw Sw; exact (own_one _ _ (A1 w Iw Fw Sw))|]. destruct (fx_tail K (jo_px j)); try exact Logic.I. exact (own_one _ _ A2). Qed.
Theorem row_env h M : Wide h M -> Writes_row (jof (h M)) -> Own_row (jof (h M)) -> Env K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B ms h M.
Proof.
  intros W Wr O. refine (env_last K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB ms h M W _ (row_own _ O)).
  destruct (rw_at K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB h M W M ltac:(lia)) as (R & _). exact (row_tells _ R Wr).
Qed.
End MIX.
