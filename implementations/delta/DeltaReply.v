(** * IV958 (file DeltaReply): the places of [RplyPlus] in the executions of
      HF-X

    [DeltaBoth.Pair] has, for a state of the run of IV-X, an execution of
    HF-X for each connection.  [RplyPlus.plus] knows more of such a state:
    how far each reader has looked, and who has closed.  Here is where that
    lies in the two executions.

    - [up_places], [down_places]: the reader is, in HF-X, where the program
      is; what it looked at lies between that and what has arrived;
    - [up_looks], [down_looks]: while it is in a response, that is the one of
      HF-X that starts there, and it has not looked past the end that the
      sender generated ([DeltaEnds.generated_end]).  Where its parser finds
      an end, it is that end;
    - [up_shut], [down_shut]: a side that closed for writing can be given
      [XsShut] at the end of the execution, and a reader that saw the end can
      be given [XcEnd] after it.  For nginx this is a close that was made; a
      close that was only declared ([DeltaNgx.closing_last]) is not used.

    HF-X has one place for its client where a program has two: [read_place]
    is that of whole responses taken, and what was looked at has no event.
    The octets that HAProxy generated count as written in [DeltaDown.DRel];
    what the kernel accepted of them ([pl_out]) lies between that and what
    the client has ([out_between]).  The two events of closing come at the
    end of the execution of one state; that the executions grow on past them
    is not claimed.  No verdict of IV-X or of SD is used.  No axiom. *)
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
Local Abbreviation Run := (egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0).
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation TStep := (tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation Env2 := (Env2 K cap B qs [] cx).
Local Abbreviation wait_on := (wait_on K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs [] cx rp).
Variables (ck cd : ccfg) (sd su : scfg).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist su = true) (Lv : k_lv su = Must).
Hypotheses (Q1 : c_persist ck = true) (Q2 : k_persist sd = true) (Lw : k_lv sd = Must).
Local Abbreviation Up t := (Rel K qs cd su t).
Local Abbreviation Dn t := (DRel K B qs ck sd t).
Local Abbreviation hp t := (p_of K (h_s K (t_e K t))).
Local Abbreviation wrote t := (evs (l_W (h_l K (t_e K t)))).
Local Abbreviation plus := (plus K).
Local Abbreviation PRun := (plrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation asks t := (asks K qs t).
Local Abbreviation cwaits t := (cwaits K t).

(** ** Texts at a place *)
Lemma gen_at c d l b n g : XRun c d l b -> nth_error (gens l) n = Some g -> ri_at g = length (concat (map ri_text (firstn n (gens l)))).
Proof.
  intros R N. pose proof (tiles_nth 0 _ n (IRsp g) (proj1 (mades_tile ToClient _ _ _ _ R)) ltac:(rewrite mades_gens; exact (map_nth_error IRsp _ _ N))) as Q. cbn [mi_at] in Q. rewrite Q, mades_gens, firstn_map. unfold HFXOctets.texts. rewrite map_map. reflexivity.
Qed.
(** Of octets that begin with [u], a front part as long as [u] begins with
    it. *)
Lemma front_of (u y w z : bytes) n : w ++ z = u ++ y -> length u <= n <= length w -> exists r, firstn n w = u ++ r.
Proof.
  intros E L. exists (firstn (n - length u) y). assert (F : firstn n (w ++ z) = firstn n (u ++ y)) by (rewrite E; reflexivity). rewrite !firstn_app in F. replace (n - length w) with 0 in F by lia. rewrite firstn_O, app_nil_r, (firstn_all2 u) in F by lia. exact F.
Qed.
Lemma less_front (x y : bytes) n : n <= length x -> firstn n (x ++ y) = firstn n x.
Proof. intros L. rewrite firstn_app. replace (n - length x) with 0 by lia. apply app_nil_r. Qed.

(** ** Where HAProxy is in what nginx generated *)
Local Abbreviation ngen t := (x_e (h_n K (t_e K t))).
Local Abbreviation nread t := (length (l_R (h_l K (t_e K t)))).
Lemma up_next t : TRun t -> Env2 t -> p_pos (hp t) = length (NgxInterim.texts (firstn (nread t) (ngen t))) /\ (exists z, NgxInterim.texts (ngen t) = p_in (hp t) ++ z) /\
  forall m, reading (hp t) = Some m -> waits (hp t) <> [] -> exists te, nth_error (ngen t) (nread t) = Some te /\ t_no te = now_up (hp t) /\ forall rest, done m (t_txt te ++ rest) = Some (length (t_txt te)).
Proof.
  intros R E. assert (Rn : Run (t_e K t)) by (eapply DeltaTexts.t_run; exact R). assert (En : Env K cap B qs [] cx (t_e K t)) by exact (e2_env _ _ _ _ _ _ _ E).
  edestruct parts_t as (a0 & n & Pa); [..|exact R|exact E|]; try eassumption. edestruct matches as (Mt & _); [..|exact Pa|]; try eassumption.
  destruct (read_places _ _ _ _ _ _ _ _ (pa_log _ _ _ _ _ _ _ _ _ _ Pa)) as (Rr & Lp & _).
  assert (Ps : p_pos (hp t) = length (NgxInterim.texts (firstn (nread t) (ngen t)))).
  { pose proof Mt as Mt'. rewrite put_firstn in Mt'. pose proof Rr as Rr'. rewrite Mt' in Rr'. exact (put_end _ _ Rr'). }
  split; [exact Ps|].
  assert (Tz : exists z, NgxInterim.texts (ngen t) = p_in (hp t) ++ z).
  { destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rn) as (Od & _). destruct (eo_wire _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Od) as (zw & W6). cbn [gof g_s g_n] in W6.
    destruct (texts_out V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ (elog_t K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp t R)) as (p & Tx & _). exists (zw ++ p). rewrite Tx, app_assoc. f_equal. exact W6. }
  split; [exact Tz|]. destruct Tz as (z & Tz). intros m Rd Nw.
  assert (Lr : nread t < length (ngen t)).
  { destruct (Nat.lt_ge_cases (nread t) (length (ngen t))) as [Q|Q]; [exact Q|exfalso]. rewrite firstn_all2 in Ps by exact Q. rewrite Tz, length_app in Ps. apply Nw. unfold waits. apply skipn_all2. lia. }
  destruct (nth_some _ _ Lr) as (te & Em). exists te. split; [exact Em|].
  (* the request that it answers *)
  unfold reading in Rd. destruct (p_bcur (hp t)) as [ob|] eqn:Eb; [|discriminate Rd]. destruct (HB.b_cur (p_back (hp t))) as [st|] eqn:Es; [|discriminate Rd]. destruct (p_res (hp t)) eqn:Er; [discriminate Rd|]. injection Rd as <-.
  destruct (owned _ _ _ _ _ _ _ _ (pa_log _ _ _ _ _ _ _ _ _ _ Pa)) as (Pt & _ & _). destruct (pt_back _ _ _ _ _ _ Pt ob Eb) as (_ & _ & Nr). rewrite Er in Nr. pose proof (pt_st _ _ _ _ _ _ Pt st Es) as Lg.
  assert (No : t_no te = now_up (hp t)).
  { assert (Ec : TCounted (ngen t)) by (eapply ev_counts; eassumption). pose proof (f_equal (fun l => length (finals l)) Mt) as Q. cbv beta in Q. rewrite put_firstn, fins_put in Q. rewrite (Ec _ _ Em), <- Nr. symmetry. exact Q. }
  split; [exact No|]. rewrite <- No in Lg. pose proof (ans_text K Kq C kf cap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs [] cx (t_e K t) Rn En a0 n Pa _ te _ Em Lg) as Tx. cbn [snd] in Tx.
  intros rest. destruct (t_fin te).
  - destruct Tx as (r & Ok & -> & Nc). destruct (done_reads1 _ _ _ _ _ (ngx_reads true _ r [] Ok Nc)) as (D & _). exact (proj1 (done_more _ _ _ rest D)).
  - rewrite Tx. destruct (done_reads100 (meth_of (HB.s_h st)) _ _ _ (reads_s100 [])) as (D & _). exact (proj1 (done_more _ _ _ rest D)).
Qed.

(** ** The executions, with the state at their end *)
Lemma up_exec t g : TRun t -> Env2 t -> Up t g -> exists b, XRun cd su (erase g) b /\ c_out (fst b) = sent_of K (h_s K (t_e K t)) /\ s_out (snd b) = i_wire (x_i (h_n K (t_e K t))) /\ c_all (fst b) = p_in (hp t) /\
  HFClientConn.c_end (fst b) = EOpen /\ s_write (snd b) <> WGone /\ kpos (fst b) = p_pos (hp t) /\ map ri_text (gens (erase g)) = map t_txt (ngen t) /\ map ri_group (gens (erase g)) = map t_no (ngen t).
Proof.
  intros R E Re. edestruct up_shows as (b & x & y & P & S1 & _ & S3 & S4 & _ & S6 & _); [..|exact R|exact E|exact Re|]; try eassumption.
  apply pace_erase, QARead.run_std in P. exists b. do 4 (split; [assumption|]). pose proof Re as (ps & es & b' & x' & y' & Ls & (m & d & Eb & Iv & (P' & _) & _)). apply pace_erase, QARead.run_std in P'.
  rewrite (xrun_state _ _ _ _ P') in Eb. rewrite <- (xrun_state _ _ _ _ P) in Eb. pose proof (v_ar _ _ _ _ _ _ _ _ _ _ _ _ _ Iv) as V1. pose proof (v_w _ _ _ _ _ _ _ _ _ _ _ _ _ Iv) as V2.
  split; [subst b; reflexivity|]. split; [subst b; unfold DeltaDuo.sst; cbn [snd s_write]; match goal with |- context [if ?x then _ else _] => destruct x end; discriminate|]. split.
  - assert (Kp : kpos (fst b) = W es (nread t)).
    { subst b. cbn [fst] in *. unfold kpos, DeltaDuo.kst in *. cbn [c_all c_in up_count u_sent u_in u_wr u_ar u_rd u_gen u_done u_body] in *. rewrite S4, length_skipn. lia. }
    rewrite Kp, (w_is K qs t ps es Ls). symmetry. exact (proj1 (up_next t R E)).
  - split; [apply (f_equal (map snd)) in S6|apply (f_equal (map fst)) in S6]; rewrite !map_map in S6; exact S6.
Qed.

(** ** HAProxy as the reader (IV952, IV953) *)
Theorem up_places p gu : PRun p -> Env2 (pl_t K p) -> Up (pl_t K p) gu ->
  read_place ToClient (erase gu) = p_pos (hp (pl_t K p)) /\ p_pos (hp (pl_t K p)) + pl_up K p <= length (ins ToClient (erase gu)) <= length (outs ToClient (erase gu)).
Proof.
  intros R E Re. pose proof (forgets_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as Rt. destruct (up_exec _ _ Rt E Re) as (b & X & _ & So & Sc & _ & _ & Kp & _).
  unfold read_place. rewrite <- (xrun_state _ _ _ _ X). split; [exact Kp|]. split; [|exact (begins_le _ _ (ins_outs ToClient _ _ _ _ X))]. rewrite <- (ins_state ToClient _ _ _ _ X). cbn [r_side]. rewrite Sc.
  assert (A : Ahead K rp qs p) by (eapply ahead; eassumption). pose proof (ah_up _ _ _ _ A) as L. unfold waits in L. rewrite length_skipn in L.
  assert (Lp : p_pos (hp (pl_t K p)) <= length (p_in (hp (pl_t K p)))) by (eapply places; eassumption). lia.
Qed.
Theorem up_looks p gu m : PRun p -> Env2 (pl_t K p) -> Up (pl_t K p) gu -> reading (hp (pl_t K p)) = Some m -> waits (hp (pl_t K p)) <> [] -> exists ru,
  nth_error (gens (erase gu)) (nread (pl_t K p)) = Some ru /\ ri_group ru = now_up (hp (pl_t K p)) /\ ri_at ru = p_pos (hp (pl_t K p)) /\
  p_pos (hp (pl_t K p)) + pl_up K p <= generated_end (IRsp ru) /\
  forall k, done m (firstn (pl_up K p) (waits (hp (pl_t K p)))) = Some k <-> (k = pl_up K p /\ p_pos (hp (pl_t K p)) + k = generated_end (IRsp ru)).
Proof.
  intros R E Re Rd Nw. pose proof (forgets_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as Rt. destruct (up_exec _ _ Rt E Re) as (b & X & _ & _ & _ & _ & _ & _ & T1 & T2).
  destruct (up_next _ Rt E) as (Ps & (z & Tz) & Nx). destruct (Nx m Rd Nw) as (te & Em & No & Dn). set (t := pl_t K p) in *.
  assert (A : Ahead K rp qs p) by (eapply ahead; eassumption). pose proof (ah_up _ _ _ _ A) as Lu. pose proof (ah_first _ _ _ _ A m Rd) as Lf. fold t in Lu, Lf.
  pose proof (map_nth_error t_txt _ _ Em) as E1. pose proof (map_nth_error t_no _ _ Em) as E2. rewrite <- T1, nth_error_map in E1. rewrite <- T2, nth_error_map in E2. destruct (nth_error (gens (erase gu)) (nread t)) as [ru|] eqn:Eg; [|discriminate E1]. injection E1 as E1. injection E2 as E2.
  assert (At : ri_at ru = p_pos (hp t)) by (rewrite (gen_at _ _ _ _ _ _ X Eg), <- firstn_map, T1, firstn_map; symmetry; exact Ps).
  exists ru. split; [reflexivity|]. split; [congruence|]. split; [exact At|]. unfold generated_end, mi_end. cbn [mi_at mi_text]. rewrite At, E1.
  (* what waits begins with the text *)
  assert (Wx : exists y, waits (hp t) ++ z = t_txt te ++ y).
  { exists (NgxInterim.texts (skipn (S (nread t)) (ngen t))). assert (Lp : p_pos (hp t) <= length (p_in (hp t))) by (eapply places; eassumption). unfold waits. rewrite <- skipn_less, <- Tz by exact Lp. rewrite Ps.
    rewrite <- (firstn_skipn (nread t) (ngen t)) at 2. rewrite NgxInterim.texts_app, skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. rewrite (skipn_nth _ _ _ Em). reflexivity. }
  destruct Wx as (y & Wx).
  assert (Le : pl_up K p <= length (t_txt te)).
  { destruct (Nat.le_gt_cases (pl_up K p) (length (t_txt te))) as [Q|Q]; [exact Q|exfalso]. destruct (front_of _ _ _ _ (pred (pl_up K p)) Wx ltac:(lia)) as (r & Fr). rewrite Fr, Dn in Lf. discriminate Lf. }
  split; [lia|]. intros k. split.
  - intros D. destruct (done_more _ _ _ (skipn (pl_up K p) (waits (hp t)) ++ z) D) as (D' & Lk). rewrite app_assoc, firstn_skipn, Wx, Dn in D'. injection D' as <-. rewrite length_firstn in Lk. lia.
  - intros (-> & Ek). destruct (front_of _ _ _ _ (pl_up K p) Wx ltac:(lia)) as (r & Fr). rewrite Fr, Dn. f_equal. lia.
Qed.
(** Taken out of the buffer, as far as that is known, is not more. *)
Theorem up_took p m k : took m (firstn (pl_up K p) (waits (hp (pl_t K p)))) = Some k -> k <= pl_up K p.
Proof. intros T. pose proof (took_more _ _ [] _ _ T ltac:(rewrite app_nil_r; exact T)) as (_ & L). rewrite length_firstn in L. lia. Qed.

(** ** The client as the reader (IV954) *)
Lemma down_exec t g : TRun t -> Env2 t -> Dn t g -> exists b, XRun ck sd (erase g) b /\ s_out (snd b) = p_out (hp t) /\ c_all (fst b) = c_got (t_k K t) /\
  HFClientConn.c_end (fst b) = EOpen /\ s_write (snd b) <> WGone /\ kpos (fst b) = c_pos (t_k K t) /\
  map ri_text (gens (erase g)) = map (fun x => at_place (p_out (hp t)) (ev_at x)) (wrote t) /\ map ri_group (gens (erase g)) = map ev_no (wrote t).
Proof.
  intros R E Re. edestruct down_shows as (b & x & y & P & _ & _ & S3 & S4 & _ & S6 & _); [..|exact R|exact E|exact Re|]; try eassumption.
  apply pace_erase, QARead.run_std in P. exists b. do 3 (split; [assumption|]). pose proof Re as (es & b' & x' & y' & Wa & (m & d & Eb & Iv & (P' & _) & _)). apply pace_erase, QARead.run_std in P'.
  rewrite (xrun_state _ _ _ _ P') in Eb. rewrite <- (xrun_state _ _ _ _ P) in Eb. pose proof (v_ar _ _ _ _ _ _ _ _ _ _ _ _ _ Iv) as V1. pose proof (v_w _ _ _ _ _ _ _ _ _ _ _ _ _ Iv) as V2.
  split; [subst b; reflexivity|]. split; [subst b; unfold DeltaDuo.sst; cbn [snd s_write]; match goal with |- context [if ?x then _ else _] => destruct x end; discriminate|]. split.
  - assert (Kp : kpos (fst b) = W es (length (c_log (t_k K t)))).
    { subst b. cbn [fst] in *. unfold kpos, DeltaDuo.kst in *. cbn [c_all c_in down_count u_sent u_in u_wr u_ar u_rd u_gen u_done u_body] in *. rewrite S4, length_skipn. lia. }
    rewrite Kp. edestruct reads_t as (Q & _); [..|exact R|exact E|]; try eassumption. unfold c_pos. rewrite Q. eapply dw_is; eassumption.
  - split; [apply (f_equal (map snd)) in S6|apply (f_equal (map fst)) in S6]; rewrite !map_map in S6; exact S6.
Qed.
Theorem down_places p gd : PRun p -> Env2 (pl_t K p) -> Dn (pl_t K p) gd ->
  read_place ToClient (erase gd) = c_pos (t_k K (pl_t K p)) /\ c_pos (t_k K (pl_t K p)) + pl_cli K p <= length (ins ToClient (erase gd)) <= length (outs ToClient (erase gd)).
Proof.
  intros R E Re. pose proof (forgets_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as Rt. destruct (down_exec _ _ Rt E Re) as (b & X & So & Sc & _ & _ & Kp & _).
  unfold read_place. rewrite <- (xrun_state _ _ _ _ X). split; [exact Kp|]. split; [|exact (begins_le _ _ (ins_outs ToClient _ _ _ _ X))]. rewrite <- (ins_state ToClient _ _ _ _ X). cbn [r_side]. rewrite Sc.
  assert (A : Ahead K rp qs p) by (eapply ahead; eassumption). pose proof (ah_cli _ _ _ _ A) as L. unfold RplyPlus.cwaits in L. rewrite length_skipn in L.
  assert (Lp : c_pos (t_k K (pl_t K p)) <= length (c_got (t_k K (pl_t K p)))) by (eapply places; eassumption). lia.
Qed.
(** What the kernel took from HAProxy for the client. *)
Theorem out_between p gd : PRun p -> Env2 (pl_t K p) -> Dn (pl_t K p) gd -> length (ins ToClient (erase gd)) <= pl_out K p <= length (outs ToClient (erase gd)).
Proof.
  intros R E Re. pose proof (forgets_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as Rt. destruct (down_exec _ _ Rt E Re) as (b & X & So & Sc & _).
  rewrite <- (ins_state ToClient _ _ _ _ X), <- (outs_state ToClient _ _ _ _ X). cbn [r_side s_side]. rewrite So, Sc. assert (A : Ahead K rp qs p) by (eapply ahead; eassumption). exact (ah_out _ _ _ _ A).
Qed.
Theorem down_looks p gd m : PRun p -> Env2 (pl_t K p) -> Dn (pl_t K p) gd -> asks (pl_t K p) = Some m -> cwaits (pl_t K p) <> [] -> exists rd,
  nth_error (gens (erase gd)) (length (c_evs (t_k K (pl_t K p)))) = Some rd /\ ri_group rd = c_here (t_k K (pl_t K p)) /\ ri_at rd = c_pos (t_k K (pl_t K p)) /\
  c_pos (t_k K (pl_t K p)) + pl_cli K p <= generated_end (IRsp rd) /\
  forall k, RplyPlus.c_end rp m (firstn (pl_cli K p) (cwaits (pl_t K p))) k <-> (k = pl_cli K p /\ c_pos (t_k K (pl_t K p)) + k = generated_end (IRsp rd)).
Proof.
  intros R E Re As Nw. pose proof (forgets_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as Rt. destruct (down_exec _ _ Rt E Re) as (b & X & _ & _ & _ & _ & _ & T1 & T2). set (t := pl_t K p) in *.
  assert (A : Ahead K rp qs p) by (eapply ahead; eassumption). pose proof (ah_cli _ _ _ _ A) as Lu. pose proof (ah_cfirst _ _ _ _ A m As) as Lf. fold t in Lu, Lf.
  assert (Sk : Speaks qs (p_out (hp t)) (wrote t)) by (eapply speaks; eassumption). assert (Ce : c_evs (t_k K t) = firstn (length (c_evs (t_k K t))) (wrote t)) by (eapply HccTwoFirst.client_events; eassumption).
  assert (Gt : starts (c_got (t_k K t)) (p_out (hp t))) by (eapply HccTwoFirst.t_got; eassumption). destruct Gt as (z & Gt). assert (Lp : c_pos (t_k K t) <= length (c_got (t_k K t))) by (eapply places; eassumption).
  destruct Sk as [S1 S2 S3]. set (n := length (c_evs (t_k K t))) in *.
  assert (Lr : n < length (wrote t)).
  { destruct (Nat.lt_ge_cases n (length (wrote t))) as [Q|Q]; [exact Q|exfalso]. rewrite firstn_all2 in Ce by exact Q. apply Nw. unfold RplyPlus.cwaits. apply skipn_all2. unfold c_pos. rewrite Ce, (run_stop _ _ _ S1), Gt, length_app. lia. }
  destruct (nth_some _ _ Lr) as (x & Ex). assert (Nx : ev_no x = c_here (t_k K t)) by (rewrite (S2 n x Ex), <- Ce; reflexivity).
  unfold RplyPlus.asks in As. destruct (nth_error qs (c_here (t_k K t))) as [q|] eqn:Eq; [|discriminate As]. destruct (_ <? _) in As; [|discriminate As]. injection As as <-. rewrite <- Nx in Eq. destruct (S3 n x q Ex Eq) as (w & (c & Sy) & _).
  pose proof (run_start _ _ _ _ _ S1 Ex) as Sa. rewrite <- Ce in Sa. fold (c_pos (t_k K t)) in Sa. pose proof (run_le _ _ _ S1 (ev_at x) (in_map ev_at _ _ (nth_error_In _ _ Ex))) as Bx.
  set (u := at_place (p_out (hp t)) (ev_at x)) in *.
  assert (Dn : forall rest, RplyPlus.c_end rp (req_method q) (u ++ rest) (length u)).
  { intros rest. exists w, rest, c. split; [exact (Resp_mono _ rp (rprofile_le_strict rp) _ _ _ _ _ _ (Sy rest))|rewrite length_app; reflexivity]. }
  assert (Nu : u <> []) by (intros Q; specialize (Sy []); rewrite Q in Sy; exact (resp_some _ _ _ _ _ Sy)).
  pose proof (map_nth_error (fun x => at_place (p_out (hp t)) (ev_at x)) _ _ Ex) as E1. pose proof (map_nth_error ev_no _ _ Ex) as E2. rewrite <- T1, nth_error_map in E1. rewrite <- T2, nth_error_map in E2. destruct (nth_error (gens (erase gd)) n) as [rd|] eqn:Eg; [|discriminate E1]. injection E1 as E1. injection E2 as E2. fold u in E1.
  assert (At : ri_at rd = c_pos (t_k K t)).
  { rewrite (gen_at _ _ _ _ _ _ X Eg), <- firstn_map, T1. unfold c_pos. rewrite Ce. symmetry. apply (run_stop_at (wrote t) 0 _ (map (fun x => at_place (p_out (hp t)) (ev_at x)) (wrote t)) S1).
    apply forall2_nth; [rewrite length_map; reflexivity|]. intros k0 x0 E0. eexists. split; [exact (map_nth_error _ _ _ E0)|]. cbv beta. apply place_length. pose proof (run_le _ _ _ S1 (ev_at x0) (in_map ev_at _ _ (nth_error_In _ _ E0))). lia. }
  exists rd. split; [reflexivity|]. split; [congruence|]. split; [exact At|]. unfold generated_end, mi_end. cbn [mi_at mi_text]. rewrite At, E1.
  assert (Wx : cwaits t ++ z = u ++ skipn (snd (ev_at x)) (p_out (hp t))).
  { unfold RplyPlus.cwaits. rewrite <- skipn_less, <- Gt, <- Sa by exact Lp. unfold u, at_place. rewrite <- (firstn_skipn (snd (ev_at x) - fst (ev_at x)) (skipn (fst (ev_at x)) (p_out (hp t)))) at 1. f_equal. rewrite List.skipn_skipn. f_equal. lia. }
  assert (Le : pl_cli K p <= length u).
  { destruct (Nat.le_gt_cases (pl_cli K p) (length u)) as [Q|Q]; [exact Q|exfalso]. destruct (front_of _ _ _ _ (pred (pl_cli K p)) Wx ltac:(lia)) as (r & Fr). apply (Lf (length u)). rewrite Fr. apply Dn. }
  split; [lia|]. intros k. split.
  - intros D. destruct (c_end_more _ _ _ (skipn (pl_cli K p) (cwaits t) ++ z) _ D) as (D' & Lk). rewrite app_assoc, firstn_skipn, Wx in D'. pose proof (c_end_one _ _ _ _ _ D' (Dn _)). subst k. rewrite length_firstn in Lk. lia.
  - intros (-> & Ek). destruct (front_of _ _ _ _ (pl_cli K p) Wx ltac:(lia)) as (r & Fr). rewrite Fr. replace (pl_cli K p) with (length u) by lia. apply Dn.
Qed.

(** ** The end of a connection (IV955) *)
Lemma shut_after c d l b : XRun c d l b -> s_write (snd b) <> WGone -> XRun c d (l ++ [XsShut]) (xapply XsShut b) /\ Shut (l ++ [XsShut]).
Proof.
  intros R N. split; [|left; rewrite replay_snoc; reflexivity]. eapply XR_step; [exact R|]. split; [|split; [reflexivity|exact Logic.I]]. cbn [server_ev]. split; [exact N|].
  pose proof (ins_outs ToServer _ _ _ _ R) as Q. rewrite <- (ins_state ToServer _ _ _ _ R), <- (outs_state ToServer _ _ _ _ R) in Q. split; [exact Q|]. intros A B1. cbn in *. congruence.
Qed.
Lemma end_after c d l b : XRun c d l b -> s_write (snd b) = WShut -> HFClientConn.c_end (fst b) = EOpen -> c_all (fst b) = s_out (snd b) -> XRun c d (l ++ [XcEnd EFin]) (xapply (XcEnd EFin) b).
Proof.
  intros R W O Q. eapply XR_step; [exact R|]. split; [|split; [reflexivity|exact Logic.I]]. cbn [server_ev]. split; [split; [exact O|discriminate]|]. split; [exists []; cbn; rewrite app_nil_r; congruence|]. intros _ _. split; [left; exact W|exact Q].
Qed.
(** nginx closed; and HAProxy saw it. *)
Theorem up_shut p gu : PRun p -> Env2 (pl_t K p) -> Up (pl_t K p) gu -> Closed_w (h_n K (t_e K (pl_t K p))) ->
  exists b, XRun cd su (erase gu ++ [XsShut]) b /\ Shut (erase gu ++ [XsShut]) /\ (pl_eof K p = true -> exists b', XRun cd su ((erase gu ++ [XsShut]) ++ [XcEnd EFin]) b').
Proof.
  intros R E Re Cw. pose proof (forgets_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as Rt. destruct (up_exec _ _ Rt E Re) as (b & X & _ & So & Sc & Oe & Nw & _).
  destruct (shut_after _ _ _ _ X Nw) as (X1 & Sh). eexists. split; [exact X1|]. split; [exact Sh|]. intros Q. eexists. eapply end_after; [exact X1|reflexivity|exact Oe|]. cbn. rewrite Sc, So. eapply eof_closed; eassumption.
Qed.
(** HAProxy closed; and the client saw it. *)
Theorem down_shut p gd : PRun p -> Env2 (pl_t K p) -> Dn (pl_t K p) gd -> pl_shut K p = true ->
  exists b, XRun ck sd (erase gd ++ [XsShut]) b /\ Shut (erase gd ++ [XsShut]) /\ (pl_ceof K p = true -> exists b', XRun ck sd ((erase gd ++ [XsShut]) ++ [XcEnd EFin]) b').
Proof.
  intros R E Re Cw. pose proof (forgets_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as Rt. destruct (down_exec _ _ Rt E Re) as (b & X & So & Sc & Oe & Nw & _).
  destruct (shut_after _ _ _ _ X Nw) as (X1 & Sh). eexists. split; [exact X1|]. split; [exact Sh|]. intros Q. eexists. eapply end_after; [exact X1|reflexivity|exact Oe|]. cbn. rewrite Sc, So. eapply ceof_closed; eassumption.
Qed.
End GEN.
