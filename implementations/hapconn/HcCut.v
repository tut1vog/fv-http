(** * DELTA-IV-C (file HcCut): where a client that keeps the grammar ends its requests

    [HcCli.Cut_same] says that HAProxy and the client cut the client's octets
    into the same requests.  It is a premise of [HcHop].  Here it is proved
    of each client that writes requests as RFC 9112 has them, one behind the
    other ([DeltaClientRow.Row]: no CONNECT, one Host), up to any octet of
    the last one: [row_cut].

    [strict_client]: so for a client that writes and reads as RFC 9112 has
    it, only one thing is asked: that each response that is HAProxy's own is
    a message of its configuration, cut for the method that it read, or, if
    the connection itself refused the request, that this was not a HEAD
    ([DeltaMethRow.Own_row]).  Without it there is IV-F43 ([HcHop.head_hop]).

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFOctets.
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
From IVDelta Require Import DeltaGiveUp DeltaFactTR DeltaCore DeltaHalf DeltaReuse DeltaAnySafe.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.
From DMJoint Require PartRead.
From IVDelta Require Import DeltaSeqSafe DeltaMixHap DeltaMixJoint DeltaMixTab.
From DMSource Require Import EarlyConn EarlyFacts.
From DMAttr Require Import LineCuts ConnRun ConnSide ConnBook ConnUnits ConnReal.
From FvHttp Require TRSpots TRRelay TRLinkReal.
From DMAttr Require Import ConnDuty.
From IVDelta Require Import DeltaRespText DeltaRespPart.
From IVHapConn Require Import HcUnits HcHap HcNgx.
From IVDelta Require Import DeltaCliText DeltaCliRow DeltaCliWalk DeltaCliSaid.
From IVHapConn Require Import HcUp HcGot HcRow HcLink.
From FvHttp Require Import TRLink TRLinkReal.
From DMAttr Require Import ConnSafe ConnEngine.
From IVHapConn Require Import HcCli.
From FvHttp Require Import Response.
From IVLife Require HccClient RplyPlus.
From IVHapConn Require Import HcHop.
From IVDelta Require Import DeltaClientChunk DeltaClientRow.
From IVDelta Require DeltaMethRow.
From IVDelta Require DeltaClientWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := (map (@length byte)).

Lemma cmsg_two u q : Cmsg u q -> 2 <= length u.
Proof. intros ((cl & (_ & O)) & _). specialize (O []). rewrite app_nil_r in O. inversion O; subst. match goal with H : Head _ _ _ _ _ |- _ => apply head_two in H end. lia. Qed.
Lemma one_msg : exists u q, Cmsg u q.
Proof. pose proof (rw_msgs _ _ _ DeltaClientWit.hello_row) as F. inversion F; subst. eauto. Qed.
Lemma row_more us qs u q n : Forall2 Cmsg us qs -> Cmsg u q -> Forall2 Cmsg (us ++ repeat u n) (qs ++ repeat q n).
Proof. intros F H. apply Forall2_app; [exact F|]. induction n; cbn; constructor; assumption. Qed.
Lemma short_front (a : bytes) : forall v c w, a ++ v = c ++ w -> length a <= length c -> starts a c.
Proof. induction a as [|x a IH]; intros v [|y c] w E L; cbn in *; try lia; try (eexists; reflexivity). injection E as -> E. destruct (IH v c w E ltac:(lia)) as (z & ->). exists z. reflexivity. Qed.
Lemma total_low m (a c : list nat) : m <= length a -> total (firstn m (a ++ c)) = total (firstn m a).
Proof. intros L. rewrite firstn_app, (proj2 (Nat.sub_0_le _ _) L). cbn [firstn]. rewrite app_nil_r. reflexivity. Qed.
(** Cut at where the messages end, a text is in parts as long as these. *)
Lemma cuts_len l : forall a (h : bytes) ls, DeltaSeqCut.Asc a l (length h) -> length l <= length ls -> (forall n e, nth_error l n = Some e -> e = a + total (firstn (S n) ls)) -> len (DeltaSeqCut.cuts a l h) = firstn (length l) ls.
Proof.
  induction l as [|e l IH]; intros a h ls A L H; [reflexivity|]. destruct ls as [|u ls]; [cbn in L; lia|]. destruct A as (Q & A). pose proof (H 0 e eq_refl) as E. unfold total in E. cbn in E. pose proof (asc_le _ _ _ A) as Le.
  cbn [DeltaSeqCut.cuts map length firstn]. f_equal; [rewrite DeltaCover.place_length by (cbn; lia); cbn; lia|]. apply IH; [exact A|cbn in L; lia|]. intros n e' N. rewrite (H (S n) e' N), E. unfold total. cbn. lia.
Qed.
Lemma asc_in l : forall a z e, DeltaSeqCut.Asc a l z -> In e l -> e <= z.
Proof. induction l as [|x l IH]; intros a z e A I; [destruct I|]. destruct A as (_ & A). destruct I as [<-|I]; [exact (asc_le _ _ _ A)|exact (IH _ _ _ A I)]. Qed.
Lemma nth_bounds us n k e : nth_error (bounds us n) k = Some e -> k < n /\ e = total (firstn (S k) (len us)).
Proof.
  unfold bounds. rewrite nth_error_map. destruct (nth_error (seq 0 n) k) as [i|] eqn:E; [|discriminate]. intros [= <-]. assert (L : k < n) by (apply nth_low in E; rewrite length_seq in E; exact E). split; [exact L|].
  rewrite nth_error_nth' with (d := 0) in E by (rewrite length_seq; exact L). rewrite seq_nth in E by exact L. injection E as <-. cbn [Nat.add]. rewrite firstn_map, total_len. reflexivity.
Qed.

Section UP.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (HT : TlrReads (whole0 K C)).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)).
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
Local Abbreviation SeqP := (seq_proxy K Kq C kf cap B).
Local Abbreviation MixP := (mix_proxy K Kq C kf cap B).
Local Abbreviation J := (Compose.joint MixP (sq_origin cd)).
Local Abbreviation Run := (jo_run MixP (sq_origin cd) Cl B).
Local Abbreviation Step := (jo_step MixP (sq_origin cd) Cl).
Local Abbreviation px := (@jo_px MixP (sq_origin cd)).
Local Abbreviation ng := (@jo_or MixP (sq_origin cd)).
Local Abbreviation lowr := (low K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation RunS := (jo_run SeqP (sq_origin cd) Any_client B).
Local Abbreviation StepS := (jo_step SeqP (sq_origin cd) Any_client).
Local Abbreviation tab_l := (tab_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation way_l := (way_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation xp j := (h_p (hx_b K (fx_x K (px j)))).
Local Abbreviation xg j := (h_log (hx_b K (fx_x K (px j)))).
Local Abbreviation hx j := (fx_x K (px j)).
Local Abbreviation rds j := (g_rd (xg j)).
Local Abbreviation bk j := (p_back (xp j)).
Local Abbreviation asks j := (len (hx_t K (hx j))).
Local Abbreviation resps j := (own_rsps (ng j)).
Local Abbreviation lens j := (own_lens K0 (ng j)).
Local Abbreviation lives j := (D.s_lives (ng j)).
Local Abbreviation wrs j := (g_wr (xg j)).
(** Of HAProxy alone: it ends each request where the client did, and no more
    of them than the client wrote. *)
Theorem seq_cut x us qs : seq_run K Kq C kf cap B x -> Forall2 Cmsg us qs -> starts (c_had (h_c (hx_b K x))) (concat us) ->
  length (reqs K x) <= length us /\ len (reqs K x) = firstn (length (reqs K x)) (len us).
Proof.
  intros R1 F (z & Ez). destruct one_msg as (u0 & q0 & M0).
  set (n := S (c_n (h_c (hx_b K x)))). set (us' := us ++ repeat u0 n). set (qs' := qs ++ repeat q0 n).
  assert (RW : Row (concat us') us' qs') by (split; [apply row_more; assumption|exists []; symmetry; apply app_nil_r]).
  assert (Gt : Row_got K (concat us') x). { exists (z ++ concat (repeat u0 n)). unfold us'. rewrite concat_app, Ez, <- app_assoc. reflexivity. }
  assert (Lu : length us' = length us + n) by (unfold us'; rewrite length_app, repeat_length; reflexivity).
  pose proof (row_ends K Kok Kq C kf OK QOK IO HR HT cap Hcap B LB _ us' qs' RW x R1 Gt ltac:(fold n; lia)) as Ee. pose proof (ends_run K Kok Kq C kf OK QOK IO cap B LB _ R1) as Asc_.
  assert (Lh : length (c_had (h_c (hx_b K x))) <= total (len us)). { rewrite total_len, Ez, length_app. unfold octs, bytes in *. lia. }
  assert (Po' : Forall (le 2) (len us')) by (apply Forall_map; destruct RW as [F' _]; clear - F'; induction F'; constructor; eauto using cmsg_two).
  assert (Po : Forall (le 2) (len us)) by (unfold us' in Po'; rewrite map_app in Po'; apply Forall_app in Po'; apply Po').
  assert (Le : length (ends K x) <= length us).
  { destruct (Nat.le_gt_cases (length (ends K x)) (length us)) as [L|L]; [exact L|exfalso]. destruct (nth_error (ends K x) (length us)) as [e|] eqn:E; [|apply nth_error_None in E; lia].
    pose proof (asc_in _ _ _ _ Asc_ (nth_error_In _ _ E)) as Q. rewrite Ee in E. apply nth_bounds in E as (_ & ->). unfold us', n in Q. rewrite map_app, firstn_app, firstn_all2, length_map in Q by (rewrite length_map; lia). replace (S (length us) - length us) with 1 in Q by lia.
    cbn [repeat map firstn] in Q. rewrite total_app in Q. unfold total at 2 in Q. cbn in Q. pose proof (cmsg_two _ _ M0). unfold octs, bytes in *. lia. }
  assert (Ec : len (reqs K x) = firstn (length (ends K x)) (len us)).
  { unfold reqs. apply cuts_len; [exact Asc_|rewrite length_map; exact Le|]. intros k e E. assert (Lk : k < length us) by (apply nth_low in E; lia). rewrite Ee in E. apply nth_bounds in E as (_ & ->). unfold us'. rewrite map_app. cbn [Nat.add]. apply total_low. rewrite length_map. exact Lk. }
  assert (Lr : length (reqs K x) = length (ends K x)) by (unfold reqs; apply DeltaSeqCut.cuts_length).
  rewrite Lr. split; [exact Le|exact Ec].
Qed.
Theorem row_cut j us qs v : Run j -> Row (@jo_client MixP (sq_origin cd) j ++ v) us qs -> length (@jo_client MixP (sq_origin cd) j) <= length (concat us) ->
  Cut_same K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (len us) j.
Proof.
  intros R [F (w & Ew)] Lc. destruct (low_of K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ R) as (R0 & _).
  pose proof (low_seq K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ R) as R1. destruct (short_front _ _ _ _ Ew Lc) as (y & Ey).
  destruct (joint_got K Kq C kf cap B cd Any_client _ R0 []) as (z & Ez). cbn [low jo_client jo_px] in Ez. rewrite app_nil_r in Ez.
  assert (Pre : starts (c_had (h_c (hx_b K (hx j)))) (concat us)) by (exists (z ++ y); rewrite Ey, app_assoc; f_equal; symmetry; exact Ez).
  destruct (seq_cut _ us qs R1 F Pre) as (_ & Ec). assert (Po : Forall (le 2) (len us)) by (apply Forall_map; clear - F; induction F; constructor; eauto using cmsg_two).
  split; [eapply Forall_impl; [|exact Po]; cbn; lia|]. split; [exact Ec|]. intros u E. apply nth_error_In in E. rewrite Forall_forall in Po. exact (Po _ E).
Qed.
End UP.
Section ALL.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (HT : TlrReads (whole0 K C)).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KA : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KA.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Local Abbreviation cd := (ocd V Call Disp PCall KA IR BR CR K0 Expects).
Variable B : octs.
Hypothesis LB : length B <= cap.
Local Abbreviation SeqP := (seq_proxy K Kq C kf cap B).
Local Abbreviation MixP := (mix_proxy K Kq C kf cap B).
Local Abbreviation J := (Compose.joint MixP (sq_origin cd)).
Local Abbreviation px := (@jo_px MixP (sq_origin cd)).
Local Abbreviation ng := (@jo_or MixP (sq_origin cd)).
Local Abbreviation lowr := (low K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation RunS := (jo_run SeqP (sq_origin cd) Any_client B).
Local Abbreviation StepS := (jo_step SeqP (sq_origin cd) Any_client).
Local Abbreviation tab_l := (tab_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation way_l := (way_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation xp j := (h_p (hx_b K (fx_x K (px j)))).
Local Abbreviation xg j := (h_log (hx_b K (fx_x K (px j)))).
Local Abbreviation hx j := (fx_x K (px j)).
Local Abbreviation rds j := (g_rd (xg j)).
Local Abbreviation bk j := (p_back (xp j)).
Local Abbreviation asks j := (len (hx_t K (hx j))).
Local Abbreviation resps j := (own_rsps (ng j)).
Local Abbreviation lens j := (own_lens K0 (ng j)).
Local Abbreviation lives j := (D.s_lives (ng j)).
Local Abbreviation wrs j := (g_wr (xg j)).
(** Nothing is asked of when the client writes. *)
Theorem strict_client j us qs v rp gs lf : jo_run MixP (sq_origin cd) Any_client B j -> Row (@jo_client MixP (sq_origin cd) j ++ v) us qs -> length (@jo_client MixP (sq_origin cd) j) <= length (concat us) ->
  DeltaMethRow.Own_row K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (@jo_client MixP (sq_origin cd) j ++ v) qs j ->
  length gs <= length (fx_out K (px j)) -> (exists n, Reads_to rp (map req_method qs) (firstn n (fx_out K (px j))) gs) ->
  ~ Hop_desync K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (len us) gs lf j /\ Right_sources K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (len us) gs lf j.
Proof.
  intros R W Lc Ow Lg Rd.
  assert (Tl : DeltaCliSaid.Tells K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (map req_method qs) j).
  { eapply (DeltaMethRow.row_tells K Kok Kq C kf OK QOK IO HR HM HT cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB _ us qs W j R). exists v. reflexivity. }
  assert (Oo : DeltaCliSaid.Own_ok K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (map req_method qs) j) by exact (DeltaMethRow.row_own K Kok Kq C kf OK QOK IO HR HM HT cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB _ us qs W j Ow).
  exact (strict_safe K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB (len us) gs lf j R (row_cut K Kok Kq C kf HT OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB j us qs v R W Lc) Lg rp _ Tl Oo Rd).
Qed.
End ALL.
Print Assumptions row_cut.
Print Assumptions strict_client.
