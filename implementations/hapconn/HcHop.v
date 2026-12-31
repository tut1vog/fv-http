(** * DELTA-IV-C (file HcHop): from the client to nginx, by SD 2.1

    [Real_desync] of [TRLinkReal] is said of HAProxy itself: of its two
    connections as its own records and those of nginx show them, of which
    request each of its requests was sent for, and of what each octet that
    it gave was taken from.

    - [hop_link]: these are on record in an execution of [TRLink.JRun]
      ([Registers]), in each state that can be reached;
    - [hop_only]: a desync is always one of the responses to the client:
      the client ends a message where HAProxy did not;
    - [strict_safe]: a client that reads as RFC 9112 has it, for the methods
      of its own requests, ends them where HAProxy did, if each response
      that is HAProxy's own is one message for the method of its request
      ([Own_ok]).  Then there is no desync;
    - [head_hop] (IV-F43): where HAProxy refused a HEAD request before there
      was a stream, it writes a head and a body.  The client ends the
      message behind the head.  There is a desync, of the bound of that
      message; there is none of what belongs to what: each octet that the
      client uses is of the answer to the request that it uses it for.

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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := (map (@length byte)).

(** ** Where a reader is in the row *)
Lemma nth_first {T} (l : list T) n m x : nth_error (firstn n l) m = Some x -> nth_error l m = Some x.
Proof. rewrite nth_error_firstn. destruct (m <? n); [auto|discriminate]. Qed.
Lemma cut_fit (w r : list kind) n q : length r <= n -> Fit (finals w) (finals r) True -> Fit (finals (firstn n w)) (finals r) q.
Proof.
  intros L F m Lm. destruct (F m Lm) as [A B]. unfold finals in *. rewrite length_map in Lm. rewrite <- firstn_map, nth_error_firstn. destruct (Nat.ltb_spec m n) as [_|X]; [|lia]. split; [intros R _; exact (A R (or_intror Logic.I))|exact B].
Qed.
(** Some of the messages whole, and [z] octets of the next, where the reader
    has found no end. *)
Lemma part_fit l e0 y z q : (forall x, In x (l ++ e0 :: y) -> 0 < r_len x) -> z <= r_len e0 -> Fit (finals (kinds_e (l ++ e0 :: y))) (finals (kinds_e l ++ repeat Part z)) q.
Proof.
  intros Po Lz. destruct z as [|z].
  - cbn [repeat]. pose proof (read_fit l (l ++ e0 :: y) None q) as H. unfold read_k in H. apply H. split; [now exists (e0 :: y)|discriminate].
  - destruct (r_fin e0) eqn:F.
    + pose proof (read_fit l (l ++ e0 :: y) (Some (false, S z)) q) as H. unfold read_k in H. cbn [part_k] in H. apply H. split; [now exists (e0 :: y)|]. intros f z' [= <- <-]. split; [lia|]. exists e0. split; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|]. split; [exact F|]. split; [exact Lz|discriminate].
    + apply fit_same_marks. intros m b N. rewrite kinds_app_e. unfold finals in *. rewrite nth_error_map in *. destruct (Nat.lt_ge_cases m (length (kinds_e l))) as [L|L]; [rewrite nth_error_app1 in N |- * by exact L; exact N|]. rewrite nth_error_app2 in N |- * by exact L. set (t := m - length (kinds_e l)) in *.
      assert (Lt : t < S z) by (destruct (nth_error (repeat Part (S z)) t) eqn:E; [pose proof (nth_low _ _ _ E) as X; now rewrite repeat_length in X|discriminate N]). rewrite nth_error_repeat in N by exact Lt. injection N as <-.
      unfold kinds_e. cbn [flat_map]. rewrite F. cbn [kind_e]. rewrite nth_error_app1 by (rewrite repeat_length; lia). rewrite nth_error_repeat by lia. reflexivity.
Qed.
(** The reader ends a message behind [h] octets where it has more: up to
    each octet before that place it counts as many ends as there are. *)
Lemma early_counts l e0 y h m : r_fin e0 = true -> h < r_len e0 -> m < length (kinds_e l ++ msg_k h) -> fins (firstn m (kinds_e l ++ msg_k h)) = fins (firstn m (kinds_e (l ++ e0 :: y))).
Proof.
  intros F L Lm. rewrite length_app, msg_k_len in Lm. rewrite kinds_app_e, !(firstn_app m), !fins_app. f_equal. set (t := m - length (kinds_e l)) in *. unfold kinds_e. cbn [flat_map]. rewrite F. cbn [kind_e]. rewrite firstn_app, fins_app, msg_k_len. replace (t - r_len e0) with 0 by lia. cbn [firstn].
  destruct h as [|h]; [replace t with 0 by lia; reflexivity|]. change (msg_k (S h)) with (kind_e true (S h)). change (msg_k (r_len e0)) with (kind_e true (r_len e0)). rewrite !kind_front by lia. reflexivity.
Qed.
Lemma early_apart l e0 y h n q : r_fin e0 = true -> 0 < h < r_len e0 -> length (kinds_e l) + h < n -> ~ Fit (finals (firstn n (kinds_e (l ++ e0 :: y)))) (finals (kinds_e l ++ msg_k h)) q.
Proof.
  intros F L Ln H. destruct h as [|h]; [lia|]. set (m := length (kinds_e l) + h) in *. assert (Lr : m < length (finals (kinds_e l ++ msg_k (S h)))) by (unfold finals, m; rewrite length_map, length_app, msg_k_len; lia). destruct (H m Lr) as [A _].
  assert (R : nth_error (finals (kinds_e l ++ msg_k (S h))) m = Some true).
  { unfold finals. rewrite nth_error_map, nth_error_app2 by (unfold m; lia). replace (m - length (kinds_e l)) with h by (unfold m; lia). rewrite msg_k_snoc, nth_error_app2, repeat_length, Nat.sub_diag by (rewrite repeat_length; lia). reflexivity. }
  assert (Lk : length (kinds_e (l ++ e0 :: y)) = length (kinds_e l) + r_len e0 + length (kinds_e y)) by (rewrite kinds_app_e, length_app; unfold kinds_e at 2; cbn [flat_map]; rewrite length_app, kind_len; fold (kinds_e y); lia).
  specialize (A R ltac:(left; unfold finals; rewrite length_map, length_firstn, Lk; unfold m; lia)). unfold finals in A. rewrite <- firstn_map in A. apply nth_first in A. rewrite nth_error_map, kinds_app_e, nth_error_app2 in A by (unfold m; lia). replace (m - length (kinds_e l)) with h in A by (unfold m; lia).
  unfold kinds_e in A. cbn [flat_map] in A. rewrite F in A. cbn [kind_e] in A. destruct (r_len e0) as [|z] eqn:Ez; [lia|]. rewrite msg_k_snoc, <- app_assoc, nth_error_app1 in A by (rewrite repeat_length; lia). rewrite nth_error_repeat in A by lia. discriminate A.
Qed.

(** ** A client that reads by the grammar *)
Section READER.
Variables (rp : RProfile) (ms : list bytes).
(** [ks]: its own marks on what it has read of [x] so far. *)
Inductive Reads (x : bytes) : nat -> nat -> nat -> list kind -> Prop :=
| R_none : Reads x 0 0 0 []
| R_one e i a ks m v rest c : Reads x e i a ks -> nth_error ms i = Some m -> Response.Resp rp false m (skipn a x) v rest c ->
    Reads x (S e) (if 200 <=? rsp_status v then S i else i) (length x - length rest) (ks ++ kind_e (200 <=? rsp_status v) (length x - length rest - a)).
(** And of the next message, where it has no end yet, any part. *)
Inductive Reads_to (x : bytes) : list kind -> Prop :=
| RT_all e i a ks : Reads x e i a ks -> Reads_to x ks
| RT_part e i a ks m z : Reads x e i a ks -> nth_error ms i = Some m -> a < z <= length x -> (forall n, ~ RplyPlus.c_end rp m (firstn (pred (z - a)) (skipn a x)) n) -> Reads_to x (ks ++ repeat Part (z - a)).
Lemma reads_walk x e i a ks : Reads x e i a ks -> Walk rp ms x e i a.
Proof. induction 1; [constructor|econstructor; eassumption]. Qed.
Variables (L : list DeltaTable.item) (x : bytes).
Hypotheses (T : Told ms L) (F : starts x (concat (txs L))).
Lemma at_far p : at_us (txs L) p = far_e (map cl_rsp L) p.
Proof. unfold at_us, far_e, txs. rewrite !firstn_map, map_map, <- total_len, map_map. reflexivity. Qed.
Theorem reads_row e i a ks : Reads x e i a ks -> ks = kinds_e (firstn e (map cl_rsp L)) /\ a = far_e (map cl_rsp L) e /\ a <= length x.
Proof.
  intros R. destruct (walk_row _ _ _ _ T F _ _ _ (reads_walk _ _ _ _ _ R)) as (_ & _ & Ea & La). rewrite at_far in Ea. split; [|auto]. clear Ea La.
  induction R as [|e i a ks m v rest c R IH Em Rs]; [reflexivity|]. destruct (whole_row _ _ _ _ T F _ _ _ _ _ _ _ (reads_walk _ _ _ _ _ R) Em Rs) as (t & N & _ & E & _).
  assert (Nr : nth_error (map cl_rsp L) e = Some (i, 200 <=? rsp_status v, length t)) by (now rewrite nth_error_map, N). rewrite (firstn_next _ _ _ Nr), kinds_app_e, <- IH. f_equal. unfold kinds_e. cbn [flat_map]. rewrite app_nil_r. cbn [r_fin r_len fst snd]. f_equal. lia.
Qed.
Theorem reads_fit gs n q : Reads_to x gs -> length gs <= n -> Fit (finals (firstn n (kinds_e (map cl_rsp L)))) (finals gs) q.
Proof.
  intros R Ln. apply cut_fit; [exact Ln|].
  assert (Po : forall y, In y (map cl_rsp L) -> 0 < r_len y).
  { intros y I. apply in_map_iff in I as (((i, f), t) & <- & I). apply In_nth_error in I as (k & N). destruct (to_no _ _ T _ _ _ _ N) as (_ & Ne). cbn. destruct t; [contradiction|cbn; lia]. }
  destruct R as [e i a ks R|e i a ks m z R Em Lz No].
  - destruct (reads_row _ _ _ _ R) as (-> & _). pose proof (read_fit (firstn e (map cl_rsp L)) (map cl_rsp L) None True) as H. unfold read_k in H. rewrite app_nil_r in H. apply H. split; [exists (skipn e (map cl_rsp L)); symmetry; apply firstn_skipn|discriminate].
  - destruct (reads_row _ _ _ _ R) as (-> & Ea & _). destruct (half_row rp _ _ _ T F i a z) as (p & f & t & N & Ep & Lt); [exists e, m; split; [exact (reads_walk _ _ _ _ _ R)|auto]|]. rewrite at_far in Ep. set (rs := map cl_rsp L) in *.
    assert (Nr : nth_error rs p = Some (i, f, length t)) by (unfold rs; now rewrite nth_error_map, N).
    assert (e = p) as ->.
    { assert (Li : Lies rs a p (i, f, length t)) by (split; [exact Nr|cbn [r_len snd]; lia]). destruct (nth_error rs e) as [y|] eqn:Ne.
      - pose proof (Po y (nth_error_In _ _ Ne)). assert (Li' : Lies rs a e y) by (split; [exact Ne|lia]). exact (proj1 (lies_one _ _ _ _ _ _ Li' Li)).
      - exfalso. apply nth_error_None in Ne. pose proof (far_next _ _ _ Nr) as X. pose proof (nth_low _ _ _ Nr). pose proof (far_mono rs (S p) e ltac:(lia)). cbn [r_len snd] in X. lia. }
    destruct (nth_error_split _ _ Nr) as (l1 & l2 & El & Ll). rewrite El in Po |- *. rewrite <- Ll, firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r. apply part_fit; [exact Po|cbn [r_len snd]; lia].
Qed.
End READER.

Section UP.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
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
Local Abbreviation up_snap := (up_snap K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation up_side := (up_side K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation L_of := (L_of K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation cl_rsps := (cl_rsps K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation hap_src := (hap_src K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation hap_fwd := (hap_fwd K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Variables (cl : list nat) (gs : list kind) (lf : bool).
Local Abbreviation cli_snap := (cli_snap K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B cl gs lf).
Local Abbreviation Cut_same := (Cut_same K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B cl).
Local Abbreviation P j := (ConnRun.px (told_as (cli_snap j))).
Local Abbreviation S_ j := (sc (told_as (cli_snap j))).
(** HAProxy itself, beside any record. *)
Definition hap_itself (j : J) : real wide (conn_engine turned made_once) := itself (cli_snap j) (up_snap j) (hap_src j) (hap_fwd j) (up_side j).
Definition Hop_desync (j : J) : Prop := Real_desync wide (conn_engine turned made_once) (hap_itself j).
Section STATE.
Variable j : J.
Hypotheses (R : Run j) (Cut : Cut_same j) (Lg : length gs <= length (fx_out K (px j))).
Lemma hop_joined : Joined (cli_snap j) (up_snap j) (hap_src j) (hap_fwd j).
Proof. exact (cli_joined K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB cl gs lf j R Cut Lg). Qed.
Lemma hop_up : exists w, crun turned made_once w /\ shows w (up_snap j) /\ ~ Conn_desync (ConnRun.px w) (sc w) /\ Same_side (up_side j) (conn_side (ConnRun.px w) (sc w)).
Proof.
  destruct (up_conn K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB j R) as (w & Rw & Sw & Sd & N). exists w. split; [exact Rw|]. split; [exact Sw|]. split; [|exact Sd].
  intros D. apply N. destruct Sd as [_ Bk]. unfold Conn_desync, TRRelay.Desync_on, TRSpots.Spot_desync in *. rewrite TRUnits.desync_u_is in *. destruct D as [D|(l & p & n & T & _)]; [left|unfold TRSpots.Took_up in T; cbn in T; repeat match type of T with context [match ?z with _ => _ end] => destruct z end; contradiction].
  refine (TRDesync.desync_more _ _ _ D). intros d A. exact (acts_within _ _ Bk _ A).
Qed.
Theorem hop_link : exists t, JRun wide (conn_engine turned made_once) t /\ On_record wide (conn_engine turned made_once) t /\ Registers wide (conn_engine turned made_once) t (hap_itself j) /\
  dn wide (conn_engine turned made_once) t = told_as (cli_snap j) /\ shows (ups wide (conn_engine turned made_once) 0 t) (up_snap j).
Proof.
  destruct hop_up as (w & Rw & Sw & Nw & Sd). exists (HcLink.link (cli_snap j) (hap_src j) (hap_fwd j) w). split; [exact (HcLink.link_run _ _ _ _ _ hop_joined Rw Sw)|]. split; [exact (HcLink.link_record _ _ _ _ _ hop_joined Rw Sw)|]. split; [exact (HcLink.real_registers _ _ _ _ _ hop_joined Rw Sw _ Sd)|].
  split; [apply HcLink.link_dn|rewrite HcLink.link_up; exact Sw].
Qed.
Theorem hop_only : Hop_desync j <-> line_desync (P j) (S_ j) false.
Proof. destruct hop_up as (w & Rw & Sw & Nw & Sd). exact (HcLink.real_is _ _ _ _ _ hop_joined Rw Sw Nw _ Sd). Qed.
(** What belongs to what, as long as the client counts the ends right. *)
Definition Right_sources : Prop := attributed (P j) (S_ j) /\ forall p n, used_for (P j) tt p n -> p < length (fx_out K (px j)) /\
  forall m, In m (hap_src j p) -> exists i k, nth_error (n_emit (up_snap j)) m = Some i /\ i_cause i = Some k /\ hap_fwd j k = n.
Theorem hop_apart : Counts (cli_snap j) -> Right_sources.
Proof.
  intros Co. destruct hop_up as (w & Rw & Sw & Nw & Sd). destruct (HcLink.link_apart _ _ _ _ _ hop_joined Rw Sw Nw Co) as (A & H). split; [exact A|]. intros p n U. destruct (H p n U) as (Re & Fr). split.
  - apply (HcLink.link_rec _ _ _ _ _ hop_joined Rw Sw) in Re as (Lp & _). rewrite (cl_len K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB cl gs lf j R) in Lp. exact Lp.
  - intros m I. destruct (Fr m I) as (i & k & H1 & H2 & H3 & _). eauto.
Qed.
Lemma marks_down : finals (map i_kind (n_emit (cli_snap j))) = finals (firstn (length (fx_out K (px j))) (kinds_e (cl_rsps j))).
Proof. cbn [HcCli.cli_snap n_emit]. now rewrite <- firstn_map, items_kinds_e. Qed.
Lemma line_down : (Fit (finals (firstn (length (fx_out K (px j))) (kinds_e (cl_rsps j)))) (finals gs) (In Shut (S_ j))) <-> ~ line_desync (P j) (S_ j) false.
Proof.
  pose proof (dn_sound _ _ _ _ hop_joined) as So. rewrite <- (ok_line _ _ false So). unfold line_ok. cbn [wrote read gone]. unfold made_marks, used_marks. rewrite (td_emit _ (told_is _)), (td_got _ (told_is _)), marks_down. reflexivity.
Qed.

(** ** A client that reads by the grammar *)
Theorem strict_safe rp ms : Tells K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B ms j -> Own_ok K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B ms j ->
  (exists n, Reads_to rp ms (firstn n (fx_out K (px j))) gs) -> ~ Hop_desync j /\ Right_sources.
Proof.
  intros Tl Ow (n & Rd). pose proof (told K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB ms j R Tl Ow) as T.
  assert (F : starts (firstn n (fx_out K (px j))) (concat (txs (L_of j)))).
  { destruct (DeltaCliSaid.row_front K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB j R) as (z & E). exists (skipn n (fx_out K (px j)) ++ z). rewrite E, app_assoc, firstn_skipn. reflexivity. }
  pose proof (reads_fit rp ms (L_of j) _ T F gs (length (fx_out K (px j))) (In Shut (S_ j)) Rd Lg) as Ft. apply line_down in Ft. split; [rewrite hop_only; exact Ft|]. apply hop_apart.
  apply (ok_counts _ _ _ _ hop_joined). apply (ok_line _ _ false (dn_sound _ _ _ _ hop_joined)). exact Ft.
Qed.

(** ** IV-F43 *)
Section HEAD.
Variables (i : nat) (h c : bytes).
Hypothesis Tl : fx_tail K (px j) = TOwn i (h ++ c).
(** It read the responses before, and then the head as the whole message. *)
Hypothesis Rd : gs = kinds_e (map cl_rsp (map (down_item (p_out (xp j))) (wrs j))) ++ msg_k (length h).
Lemma head_row : cl_rsps j = map cl_rsp (map (down_item (p_out (xp j))) (wrs j)) ++ [(i, true, length (h ++ c))].
Proof. unfold HcCli.cl_rsps, DeltaCliSaid.L_of. rewrite Tl, map_app. reflexivity. Qed.
Lemma head_total : length (fx_out K (px j)) = length (kinds_e (map cl_rsp (map (down_item (p_out (xp j))) (wrs j)))) + length (h ++ c).
Proof.
  unfold fx_out, h_out. rewrite Tl, length_app. cbn [tail_text]. f_equal. rewrite <- (base_text K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB j R) at 1. rewrite kinds_len_e, map_map. unfold txs. rewrite <- total_len, map_map. reflexivity.
Qed.
Lemma head_counts : c <> [] -> Counts (cli_snap j).
Proof.
  intros Nc m Lm. cbn [HcCli.cli_snap n_got n_emit] in *. rewrite <- firstn_map, items_kinds_e, firstn_firstn, Nat.min_l by lia. rewrite Rd in Lm |- *. rewrite head_row. apply early_counts; [reflexivity|cbn; rewrite length_app; destruct c; [contradiction|cbn; lia]|exact Lm].
Qed.
Theorem head_hop : h <> [] -> c <> [] ->
  Hop_desync j /\                                                (* there is a desync *)
  line_desync (P j) (S_ j) false /\ ~ line_desync (P j) (S_ j) true /\      (* of the bound of a response, and of no request *)
  Right_sources.                                                 (* and not of what belongs to what *)
Proof.
  intros Nh Nc. assert (D : line_desync (P j) (S_ j) false).
  { destruct (ok_or _ _ false (dn_sound _ _ _ _ hop_joined)) as [O|D]; [exfalso|exact D]. apply (ok_line _ _ false (dn_sound _ _ _ _ hop_joined)), line_down in O. revert O. rewrite Rd, head_row. apply early_apart; [reflexivity| |].
    - cbn. rewrite length_app. destruct h; [contradiction|]. destruct c; [contradiction|]. cbn. lia.
    - rewrite head_total, length_app. destruct c; [contradiction|]. cbn. lia. }
  split; [apply hop_only; exact D|]. split; [exact D|]. split; [apply (ok_line _ _ true (dn_sound _ _ _ _ hop_joined)); exact (dn_requests _ _ _ _ hop_joined)|]. apply hop_apart, head_counts. exact Nc.
Qed.
End HEAD.
End STATE.
End UP.
Print Assumptions hop_link.
Print Assumptions strict_safe.
Print Assumptions head_hop.
