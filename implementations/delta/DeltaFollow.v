(** * QA-IV (file DeltaFollow): one execution of the base for a run of the
      programs, whether it is at rest or not

    [DeltaFinal.state_cover] and [DeltaAwait.await_cover] give an execution
    of the base for one state.  Here is one execution that is continued
    while HAProxy and nginx run on, for the requests on the connection from
    the client to HAProxy.  No state is asked to be at rest.

    - [count_of]: where HAProxy is, by [HapTaken]'s functions of its state:
      requests read, place examined in the header section, place consumed
      after it;
    - [Follows t g]: [g] is an execution with progress that has the counts
      of [t] ([DeltaLead.At]);
    - [follow_start]: each state of the domain has one;
    - [follow_on]: and when the programs run on, that same execution goes
      on ([g ++ d]) to one of the later state;
    - [follow_shows]: what it shows is what [HapTaken] says.

    The domain: IV-X's ([Env2]), where the client writes nothing but the
    requests [qs], as far as it likes ([us = []]).  Responses are not
    events of [g].  No axiom. *)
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
From IVDelta Require Import DeltaExact DeltaHop DeltaHopSafe DeltaTwo DeltaPath DeltaSerial DeltaObs DeltaPict.
From IVDelta Require Import DeltaRows DeltaSem DeltaText DeltaEvs DeltaLife DeltaCover DeltaPart DeltaOnward DeltaLead.
From FvHttp Require Import HFPersist TREnds TRBook QAFrame QAPace.
From FvHttp Require UClose UCand UCand2 UConvR UConvR4 UConvR5 UV02 UV02U HFXFate.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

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
Local Abbreviation Run := (egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0).
Hypothesis HS : HeadStop.HeadStops K C Kq.                                      (* IV-O411 *)
Variable rp : RProfile.
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).

Local Abbreviation Env2 := (Env2 K cap B qs [] cx).
(** The programs run on. *)
Inductive later (t : two_st K) : two_st K -> Prop :=
| L_here : later t t
| L_step t1 t2 : later t t1 -> tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs t1 t2 -> later t t2.
Local Abbreviation fr t := (s_f K (h_s K (t_e K t))).
Local Abbreviation U := (upto_ qs ser).

Lemma up_place k : fst (place (map ser qs) k) = U k /\ snd (place (map ser qs) k) = U (S k).
Proof. unfold place, xlen, upto_. cbn [fst snd]. rewrite !xs_concat. split; reflexivity. Qed.
Theorem later_run t t' : TRun t -> later t t' -> TRun t'.
Proof. intros R L. induction L as [|t1 t2 L IH S]; [exact R|eapply TRS; [exact IH|exact S]]. Qed.
Lemma t_log t : TRun t -> slog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) (h_s K (t_e K t)) (h_l K (t_e K t)).
Proof. intros Rn. assert (R : Run (t_e K t)) by exact (bs_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (beside _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rn)). destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as ([H1 _ _ _ _ _] & _). exact H1. Qed.

(** ** Where HAProxy is *)
Definition count_of (t : two_st K) : cnt :=
  Cnt (length (h_c K (t_e K t))) (length (had K B (h_s K (t_e K t)))) (done_count K (fr t)) (phase (HapDemux.d_st K (cur K (fr t))) =? 1) (upto K (fr t)).
Theorem steps_ahead (LB : length B <= cap) t t' : TRun t -> later t t' -> Live K (cur K (fr t')) ->
  Live K (cur K (fr t)) /\ ahead_ K (fr t) (fr t') /\ length (h_c K (t_e K t)) <= length (h_c K (t_e K t')).
Proof.
  intros R L. induction L as [|t1 t2 L IH S]; intros Lv; [split; [exact Lv|]; split; [apply ahead_refl|lia]|].
  assert (R1 : TRun t1) by exact (later_run _ _ R L).
  assert (X : Live K (cur K (fr t1)) /\ ahead_ K (fr t1) (fr t2) /\ length (h_c K (t_e K t1)) <= length (h_c K (t_e K t2))).
  { pose proof (t_log _ R1) as Lg. destruct S as [e e' n k S|e n k x S|e n k k' S]; cbn [t_e] in *; try (split; [exact Lv|]; split; [apply ahead_refl|lia]).
    destruct S; cbn [h_s h_l h_c] in *; try (split; [exact Lv|]; split; [apply ahead_refl|try rewrite length_app; lia]).
    match goal with S : sstep _ _ _ _ _ _ _ _ |- _ => destruct (front_ahead K Kok Kq C kf OK IO cap B LB _ _ _ _ Lg S Lv) as (L1 & A1) end. auto. }
  destruct X as (L1 & A1 & C1). destruct (IH L1) as (L2 & A2 & C2). split; [exact L2|]. split; [exact (ahead_trans _ _ _ _ A2 A1)|lia].
Qed.

Section STATE.
Variable t : two_st K.
Hypotheses (Rn : TRun t) (En : Env2 t).
Local Abbreviation f := (fr t).
Local Abbreviation w := (cur K f).
Definition head_len (q : request) : nat := length (ser q) - length (req_body q).
Lemma up_q k q : nth_error qs k = Some q -> U (S k) = U k + length (ser q). Proof. apply (up_next qs ser). Qed.
Lemma place_now : exists q, nth_error qs (nreq K f) = Some q /\ here K f = U (nreq K f) /\ upto K f <= length (had K B (h_s K (t_e K t))) /\ Live K w /\
  (phase (HapDemux.d_st K w) = 2 -> upto K f = U (S (nreq K f))) /\ (0 < phase (HapDemux.d_st K w) -> U (nreq K f) < upto K f) /\ U (nreq K f) <= upto K f <= U (S (nreq K f)) /\
  (phase (HapDemux.d_st K w) = 1 -> U (nreq K f) + head_len q <= length (had K B (h_s K (t_e K t)))).
Proof.
  pose proof (en_scene _ _ _ _ _ _ _ (e2_env _ _ _ _ _ _ _ En)) as [S1 S2 S3 S4 S5 S6 S7 S8 S9]. pose proof (t_log _ Rn) as Lg.
  assert (Wr : exists z, had K B (h_s K (t_e K t)) ++ z = xs (map ser qs) ++ xs []) by (eapply t_wr; eassumption). destruct Wr as (z & Wr).
  destruct (now_place K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 Lg Wr S4 S6) as (q & Eq & Le & Dn & Up). pose proof (proj2 (kept_places K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 Lg Wr S4)) as Hr.
  assert (Hu : here K f = U (nreq K f)) by (etransitivity; [exact Hr|exact (proj1 (up_place _))]). pose proof (up_q _ _ Eq) as Un.
  exists q. split; [exact Eq|]. split; [exact Hu|]. split; [exact Le|]. split; [exact S6|]. split; [|split; [|split]].
  - intros P. rewrite Un, <- Hu. apply Dn. destruct (HapDemux.d_st K w); try discriminate P. reflexivity.
  - intros P. rewrite <- Hu. apply Up. intros k E. rewrite E in P. cbn in P. lia.
  - assert (Dc : (exists k, HapDemux.d_st K w = HapState.MHdr k) \/ forall k, HapDemux.d_st K w <> HapState.MHdr k) by (destruct (HapDemux.d_st K w); [left; eauto|right; discriminate..]). destruct Dc as [(k & E)|N]; [|specialize (Up N); lia].
    assert (L1 : here K f <= upto K f) by (unfold upto; rewrite E; lia). split; [lia|]. destruct (Nat.le_gt_cases (upto K f) (here K f)) as [L|L]; [lia|].
    assert (T : HapTaken.taking K f = Some (here K f, upto K f)) by (unfold HapTaken.taking, is_done; rewrite E, (proj2 (Nat.ltb_lt _ _) L); reflexivity).
    destruct (taking_at K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 Lg Wr S4 S6 HS _ T) as (_ & q1 & _ & _ & _ & A & _). rewrite (proj2 (up_place _)) in A. exact A.
  - intros P. rewrite <- Hu. exact (head_there K Kok Kq C kf OK QOK IO cap B S2 HR Hcap qs _ _ z _ S1 Lg Wr S4 S6 q Eq P).
Qed.
Lemma done_phase : done_count K f = nreq K f + (if phase (HapDemux.d_st K w) =? 2 then 1 else 0).
Proof. unfold done_count, is_done. destruct (HapDemux.d_st K w); reflexivity. Qed.
Theorem count_fits : Fits qs ser head_len (count_of t).
Proof.
  destruct place_now as (q & Eq & H1 & H2 & _ & H3 & H4 & H5 & H6). assert (Lq : nreq K f < length qs) by (apply nth_error_Some; congruence).
  assert (Hs : length (had K B (h_s K (t_e K t))) <= length (h_c K (t_e K t))) by (eapply had_sent; eassumption).
  assert (Hc : length (h_c K (t_e K t)) <= length (concat (map ser qs))).
  { destruct (sc_writes _ _ _ _ _ _ (en_scene _ _ _ _ _ _ _ (e2_env _ _ _ _ _ _ _ En))) as (z & Wr). apply (f_equal (@length _)) in Wr. rewrite app_nil_r, xs_concat in Wr. rewrite Wr, length_app. cbn [gof g_c]. lia. }
  split; cbn [count_of n_sent n_in n_done n_body n_at]; rewrite ?done_phase; [lia|..].
  - destruct (Nat.eqb_spec (phase (HapDemux.d_st K w)) 2) as [P|P]; [rewrite Nat.add_1_r, (H3 P); specialize (H3 P); lia|rewrite Nat.add_0_r; lia].
  - destruct (Nat.eqb_spec (phase (HapDemux.d_st K w)) 2) as [P|P]; [rewrite Nat.add_1_r; pose proof (up_mono qs ser (S (nreq K f)) (S (S (nreq K f))) ltac:(lia)); lia|rewrite Nat.add_0_r; lia].
  - intros P. apply Nat.eqb_eq in P. rewrite P, Nat.add_0_r. exists q. auto.
Qed.
End STATE.
Theorem count_before t t' : TRun t -> Env2 t -> later t t' -> Env2 t' -> Before (count_of t) (count_of t').
Proof.
  intros R E L E'. pose proof (later_run _ _ R L) as R'. destruct (place_now t R E) as (q & Eq & H1 & H2 & _ & H3 & H4 & H5 & _). destruct (place_now t' R' E') as (q' & Eq' & H1' & H2' & Lv & H3' & H4' & H5' & _).
  destruct (steps_ahead (sc_fit _ _ _ _ _ _ (en_scene _ _ _ _ _ _ _ (e2_env _ _ _ _ _ _ _ E))) t t' R L Lv) as (_ & (A1 & A2) & A3).
  rewrite (got_all _ _ _ _ _ _ _ _ (t_log _ R)), (got_all _ _ _ _ _ _ _ _ (t_log _ R')) in A1. split; [exact A3|]. split; [exact A1|]. cbn [count_of n_done n_body n_at]. rewrite !done_phase.
  assert (P2 : forall m, phase m <= 2) by (intros []; cbn; lia). pose proof (P2 (HapDemux.d_st K (cur K (fr t)))) as Q1. pose proof (P2 (HapDemux.d_st K (cur K (fr t')))) as Q2.
  destruct A2 as [A2|(A2 & _ & A3' & A4 & A5)].
  - destruct (Nat.eqb_spec (phase (HapDemux.d_st K (cur K (fr t)))) 2) as [P|P]; [|left; lia].
    destruct (Nat.eqb_spec (phase (HapDemux.d_st K (cur K (fr t')))) 2) as [P'|P']; [left; lia|]. destruct (Nat.eq_dec (S (nreq K (fr t))) (nreq K (fr t'))) as [Es|Es]; [|left; lia]. right. split; [lia|]. rewrite P. rewrite (H3 P), Es.
    destruct (Nat.eqb_spec (phase (HapDemux.d_st K (cur K (fr t')))) 1) as [O|O]; [right; auto|left; split; [reflexivity|lia]].
  - rewrite A2 in *. destruct (Nat.eqb_spec (phase (HapDemux.d_st K (cur K (fr t)))) 2) as [P|P].
    + assert (P' : phase (HapDemux.d_st K (cur K (fr t'))) = 2) by lia. rewrite P', P. right. split; [reflexivity|]. left. split; [reflexivity|]. rewrite (H3 P), (H3' P'). lia.
    + destruct (Nat.eqb_spec (phase (HapDemux.d_st K (cur K (fr t')))) 2) as [P'|P']; [left; lia|]. right. split; [reflexivity|].
      destruct (Nat.eqb_spec (phase (HapDemux.d_st K (cur K (fr t)))) 1) as [O|O], (Nat.eqb_spec (phase (HapDemux.d_st K (cur K (fr t')))) 1) as [O'|O']; try lia; left; (split; [reflexivity|]).
      * revert A5 O O'. unfold used, upto. destruct (HapDemux.d_st K (cur K (fr t))), (HapDemux.d_st K (cur K (fr t'))); cbn [phase]; try discriminate; intros A5 _ _; exact A5.
      * assert (Z : phase (HapDemux.d_st K (cur K (fr t'))) = 0) by lia. specialize (A4 Z). revert A4. unfold upto. rewrite H1, H1'. destruct (HapDemux.d_st K (cur K (fr t))), (HapDemux.d_st K (cur K (fr t'))); cbn [phase] in *; try lia.
Qed.

(** ** One execution for a run *)
Variables (cd : ccfg) (sd : scfg).
Hypothesis P1 : c_persist cd = true.
Definition Follows (t : two_st K) (g : list gev) (b : cconn * sconn) (x y : nat) : Prop := At cd sd qs ser g b x y (count_of t).
Lemma head_in q : ser_ok q = true -> HeadOf (firstn (head_len q) (ser q)) q.
Proof.
  intros Ok. destruct (HapForward.ser_parts q Ok) as (NT & _). pose proof (Mono.Req_mono _ _ (Mono.profile_le_strict lenient_req) _ _ _ _ (ser_roundtrip q [] Ok)) as R. rewrite app_nil_r in R.
  inversion R as [x m tg maj minor fs x1 body tr x' forced close H Em Tg Ho Cn Bd _ E1 E2 E3 E4]; subst. cbn [req_fields req_body] in *.
  assert (L : exists u, ser (mkRequest m tg (1, minor) fs body tr) = u ++ x1 /\ length x1 = length body /\ forall z, Head lenient_req (u ++ z) (m, tg, (1, minor)) fs z).
  { destruct (HFOctets.head_cut _ _ _ _ _ H) as (u & Eu & _ & G). exists u. split; [exact Eu|]. split; [|exact G]. unfold ReqBody in Bd. destruct (bytes_eqb m s_CONNECT); [destruct Bd as (-> & _ & <- & _); reflexivity|].
    inversion Bd; subst; [contradiction|rewrite app_nil_r; reflexivity|reflexivity]. }
  destruct L as (u & Eu & L1 & G). unfold head_len. cbn [req_body]. rewrite Eu, length_app, <- L1. replace (length u + length x1 - length x1) with (length u) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O.
  exists []. cbn [req_method req_target req_version req_fields fst snd]. split; [apply G|auto].
Qed.
Lemma dom_ok t : Env2 t -> forall q, In q qs -> ReqOctets strict (ser q) q false /\ ReqPersists (k_proxy sd) q /\ says_close (req_fields q) = false /\ HeadOf (firstn (head_len q) (ser q)) q.
Proof.
  intros E q I. pose proof (e2_env _ _ _ _ _ _ _ E) as [Sc D]. rewrite Forall_forall in D. specialize (D q I). pose proof (sc_plain _ _ _ _ _ _ Sc) as Pl. rewrite Forall_forall in Pl. destruct (Pl q I) as (Ok & _).
  destruct (dom_reads cx q D Ok) as (O & Ps). split; [exact O|]. split; [exact (persists_any _ q Ok Ps)|]. split; [|exact (head_in q Ok)].
  pose proof (dom_open cx q D Ok) as P. unfold persistent in P. apply andb_true_iff in P as (P & _). apply negb_true_iff in P. exact P.
Qed.
Theorem follow_start t : TRun t -> Env2 t -> exists g b x y, Follows t g b x y.
Proof.
  intros R E. destruct (lead cd sd qs ser head_len P1 (dom_ok t E) [] jf 0 0 (Cnt 0 0 0 false 0) (count_of t)) as (d & b & x & y & A).
  - apply lead_start.
  - split; cbn; [lia|split; [lia|cbn; lia]|lia|discriminate].
  - exact (count_fits t R E).
  - split; [cbn; lia|]. split; [cbn; lia|]. cbn [n_done n_body n_at]. destruct (n_done (count_of t)); [|left; lia]. right. split; [reflexivity|]. destruct (n_body (count_of t)); [right; auto|left; split; [reflexivity|lia]].
  - exists d, b, x, y. exact A.
Qed.
Theorem follow_on t t' g b x y : TRun t -> Env2 t -> Follows t g b x y -> later t t' -> Env2 t' -> exists d b' x' y', Follows t' (g ++ d) b' x' y'.
Proof.
  intros R E A L E'. exact (lead cd sd qs ser head_len P1 (dom_ok t E) _ _ _ _ _ _ A (count_fits t R E) (count_fits t' (later_run _ _ R L) E') (count_before t t' R E L E')).
Qed.
(** *** It has HAProxy's progress *)
Lemma front_text (x : bytes) (z : bytes) y : x ++ z = y -> firstn (length x) y = x. Proof. intros <-. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O. apply app_nil_r. Qed.
Theorem follow_shows t g b x y : TRun t -> Env2 t -> Follows t g b x y ->
  Paced (QARead.std sd) by_text cd sd g b x y /\ outs ToServer (erase g) = h_c K (t_e K t) /\ ins ToServer (erase g) = had K B (h_s K (t_e K t)) /\
  map (fun a => (tk_from a, tk_to a)) (takes (erase g)) = HapTaken.taken K (fr t) /\ at_hand (snd b) x y = HapTaken.taking K (fr t).
Proof.
  intros R E A. split; [exact (proj1 (at_run _ _ _ _ _ _ _ _ _ A))|]. destruct (at_shows cd sd qs ser head_len g b x y _ A (count_fits t R E)) as (S1 & S2 & S3 & _ & S5).
  assert (Wr : exists z, had K B (h_s K (t_e K t)) ++ z = xs (map ser qs) ++ xs []) by (eapply t_wr; eassumption). destruct Wr as (z & Wr). rewrite app_nil_r, xs_concat in Wr.
  destruct (sc_writes _ _ _ _ _ _ (en_scene _ _ _ _ _ _ _ (e2_env _ _ _ _ _ _ _ E))) as (z' & Wr'). rewrite app_nil_r, xs_concat in Wr'.
  split; [rewrite S1; exact (front_text _ _ _ (eq_sym Wr'))|]. split; [rewrite S2; exact (front_text _ _ _ Wr)|]. split.
  - rewrite S3. assert (T : HapTaken.taken K (fr t) = map (place (map ser qs)) (seq 0 (done_count K (fr t)))) by (eapply taken_is; eassumption). rewrite T. apply map_ext. intros k. destruct (up_place k) as (<- & <-). destruct (place _ k); reflexivity.
  - rewrite S5. destruct (place_now t R E) as (q & _ & H1 & _ & _ & H3 & _). cbn [count_of n_done n_at]. rewrite done_phase. unfold HapTaken.taking, is_done. destruct (HapDemux.d_st K (cur K (fr t))); cbn [phase Nat.eqb] in *; rewrite ?Nat.add_0_r, ?H1; try reflexivity.
    rewrite Nat.add_1_r, (H3 eq_refl), Nat.ltb_irrefl. reflexivity.
Qed.

(** ** SD-2.0's facts, and what follows for the program *)
(** The three conditions of a connection ([TRPairs.DownE]); and its account
    of the requests is HAProxy's own. *)
Theorem follow_facts t g b x y : TRun t -> Env2 t -> Follows t g b x y ->
  (BoundaryB (erase g) /\ HopB (erase g) /\ Level (erase g)) /\
  bk_got (book_of (erase g)) = map (fun s => (fst s, snd s - fst s, true)) (HapTaken.taken K (fr t)) ++ (if phase (HapDemux.d_st K (cur K (fr t))) =? 1 then [(here K (fr t), 0, false)] else []).
Proof.
  intros R E A. destruct (follow_shows _ _ _ _ _ R E A) as (_ & _ & _ & T & _). pose proof (at_run _ _ _ _ _ _ _ _ _ A) as (P & O). pose proof (pace_run _ _ _ _ _ _ P) as X.
  split; [exact (own_down cd sd qs ser head_len (dom_ok t E) _ _ X O)|]. destruct (own_book cd sd qs ser head_len (dom_ok t E) _ _ X O) as (_ & _ & _ & G & _). rewrite G, <- T, map_map. f_equal.
  destruct (at_base _ _ _ _ _ _ _ _ _ A) as (m & md & -> & _ & _ & Md). cbn [count_of n_body n_done n_in] in Md. cbn [snd]. unfold begins_. cbn [sv s_mode].
  destruct (Nat.eqb_spec (phase (HapDemux.d_st K (cur K (fr t)))) 1) as [Q|Q]; [|rewrite Md; reflexivity]. destruct Md as (q & _ & ->). destruct (count_fits t R E) as [F1 F2 _ _]. unfold count_of in *. cbn [n_done n_in n_sent n_at] in *. rewrite sv_pos by lia.
  destruct (place_now t R E) as (_ & _ & H1 & _). rewrite done_phase, Q, Nat.add_0_r, H1. reflexivity.
Qed.
(** Said of the program alone.  At every moment, at rest or not, each
    span that HAProxy has read holds, octet for octet, the text of a request
    of the client's; and what it has gone over since is a front part of the
    text of one.  The first half is about contents: which request it is, by
    number, is not said here but by [HapTaken.taken_at]. *)
Definition Cut_right (t : two_st K) : Prop :=
  (forall a z, In (a, z) (HapTaken.taken K (fr t)) -> exists q, In q qs /\ at_place (had K B (h_s K (t_e K t))) (a, z) = ser q) /\
  (forall a z, HapTaken.taking K (fr t) = Some (a, z) -> exists i q, nth_error qs i = Some q /\ a = U i /\ at_place (had K B (h_s K (t_e K t))) (a, z) = firstn (z - a) (ser q) /\ z - a <= length (ser q)).
Theorem hap_cuts t : TRun t -> Env2 t -> Cut_right t.
Proof.
  intros R E. destruct (follow_start t R E) as (g & b & x & y & A). destruct (follow_shows _ _ _ _ _ R E A) as (P & _ & In_ & T & H). destruct (follow_facts _ _ _ _ _ R E A) as ((Bd & _) & Bk). pose proof (at_run _ _ _ _ _ _ _ _ _ A) as (_ & O). pose proof (pace_run _ _ _ _ _ _ P) as X.
  split; intros a z I.
  - assert (J : In (a, z - a, true) (bk_got (book_of (erase g)))) by (rewrite Bk; apply in_or_app; left; apply in_map_iff; exists (a, z); auto). destruct (Bd _ _ _ J) as (v & Iv & Av & _ & Lv). specialize (Lv eq_refl).
    destruct (own_begun qs ser _ O v Iv) as (q & Eq & Tq & _). exists q. split; [exact (nth_error_In _ _ Eq)|]. rewrite <- T in I. apply in_map_iff in I as (k & [= Ka Kz] & I). apply In_nth_error in I as (n & I). destruct b as [kk ss].
    destruct (proj2 (takes_log _ _ _ _ _ X) _ _ I) as (_ & L1 & L2). pose proof (ins_state ToServer _ _ _ _ X) as Es. cbn [r_side snd] in Es. rewrite Es, Kz in L2. rewrite Ka, Kz in L1.
    pose proof (begun_lies cd sd _ _ v (length (qi_text v)) X Iv (le_n _) ltac:(lia)) as Oc. rewrite firstn_all, Tq in Oc. unfold at_place. cbn [fst snd]. rewrite Lv, <- In_, Tq, <- Av. exact Oc.
  - rewrite <- H in I. destruct (hand_place cd sd _ _ _ _ _ _ P I) as (v & Iv & Av & L1 & L2). destruct (own_begun qs ser _ O v Iv) as (q & Eq & Tq & Uq). exists (qi_num v), q. split; [exact Eq|]. split; [congruence|].
    rewrite <- Tq. split; [|lia]. unfold at_place. cbn [fst snd]. rewrite <- In_, <- Av. apply (begun_lies cd sd _ _ v _ X Iv); [lia|]. destruct (Nat.le_gt_cases (qi_at v) z); [lia|].
    unfold at_hand in I. destruct (Nat.ltb_spec (spos (snd b)) (match s_mode (snd b) with Bodying _ => y | _ => x end)); [|discriminate I]. injection I as Ia Iz. lia.
Qed.
(** What is decided stays; and what was gone over before a request is taken
    is taken with it.  Of two moments of one run. *)
Theorem hap_keeps t t' : TRun t -> Env2 t -> later t t' -> Env2 t' -> (exists l, HapTaken.taken K (fr t') = HapTaken.taken K (fr t) ++ l) /\
  forall a z, HapTaken.taking K (fr t) = Some (a, z) -> length (HapTaken.taken K (fr t)) < length (HapTaken.taken K (fr t')) -> exists z', nth_error (HapTaken.taken K (fr t')) (length (HapTaken.taken K (fr t))) = Some (a, z') /\ z <= z'.
Proof.
  intros R E L E'. destruct (follow_start t R E) as (g & b & x & y & A). destruct (follow_on _ _ _ _ _ _ R E A L E') as (d & b' & x' & y' & A'). pose proof (later_run _ _ R L) as R'.
  destruct (follow_shows _ _ _ _ _ R E A) as (P & _ & _ & T & H). destruct (follow_shows _ _ _ _ _ R' E' A') as (P' & _ & _ & T' & _). rewrite erase_app in T'. unfold takes in T, T'. rewrite flat_map_app, map_app, T in T'. split; [eexists; symmetry; exact T'|].
  intros a z I Lt. assert (Tk : forall t0, TRun t0 -> Env2 t0 -> HapTaken.taken K (fr t0) = map (place (map ser qs)) (seq 0 (done_count K (fr t0)))) by (intros t0 R0 E0; eapply taken_is; eassumption).
  rewrite (Tk t R E), (Tk t' R' E'), !length_map, !length_seq in *. rewrite <- H in I. destruct (at_shows cd sd qs ser head_len g b x y _ A (count_fits t R E)) as (_ & _ & _ & _ & S5). rewrite S5 in I.
  destruct (_ <? _); [|discriminate I]. injection I as <- <-. exists (U (S (done_count K (fr t)))). split; [|exact (ft_low _ _ _ _ (count_fits t R E))].
  rewrite nth_error_map, (nth_error_nth' _ 0) by (rewrite length_seq; exact Lt). rewrite List.seq_nth by exact Lt. cbn [option_map plus]. destruct (up_place (done_count K (fr t))) as (E1 & E2). cbn [count_of n_done]. rewrite <- E1, <- E2. destruct (place _ _); reflexivity.
Qed.
End GEN.
