(** * DELTA-IV-C (file HcCli): the client's connection with HAProxy, and the
      link from the client to nginx

    Everything here is said of one state that can be reached, from the
    records of the programs in it:
    - [cl_rsps]: the responses that HAProxy gives its client: those that it
      wrote whole, the one that it passes on now, or its own error where the
      parser refused the request before there was a stream (IV-F43);
    - [hap_src]: of which octets of nginx each octet that HAProxy wrote was
      taken: all those of that response that HAProxy had read;
    - [hap_fwd]: for which request of the client each request to nginx is.
    The client is not a program here.  Three things are left open for it: in
    which places it cut its own requests ([cl]), what it read ([gs]: for
    each octet, whether an end of a message is there), and whether it left.
    [Cut_same]: HAProxy ends the requests where the client did.  Nothing is
    asked of how the client reads the responses.
    - [cli_joined]: the two connections are joined as [HcLink.Joined] asks;
    - [hop_only], [hop_apart], [hop_from]: so [HcLink] holds of them.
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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := (map (@length byte)).

(** ** The message of an octet *)
Fixpoint at_msg (ls : list nat) (p : nat) : option nat := match ls with [] => None | z :: ls => if p <? z then Some 0 else option_map S (at_msg ls (p - z)) end.
Lemma at_msg_is ls : forall p k, at_msg ls p = Some k -> exists z, nth_error ls k = Some z /\ total (firstn k ls) <= p < total (firstn k ls) + z.
Proof.
  induction ls as [|z ls IH]; intros p k E; cbn [at_msg] in E; [discriminate E|]. destruct (Nat.ltb_spec p z) as [L|L]; [injection E as <-; exists z; cbn; split; [reflexivity|lia]|].
  destruct (at_msg ls (p - z)) as [k0|] eqn:E0; [|discriminate E]. injection E as <-. destruct (IH _ _ E0) as (y & N & R). exists y. split; [exact N|]. cbn [firstn]. change (total (z :: firstn k0 ls)) with (z + total (firstn k0 ls)). lia.
Qed.
Lemma placed_front a : forall l, placed 0 (a ++ l) = true -> placed 0 a = true.
Proof. intros l H. rewrite placed_app in H. now apply andb_true_iff in H as (H & _). Qed.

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
Local Abbreviation up_got := (up_got K).
Local Abbreviation L_of := (L_of K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).

(** ** What HAProxy gives, takes and sends on *)
Definition cl_rsp (y : DeltaTable.item) : rsp := (fst (fst y), snd (fst y), length (snd y)).
Definition cl_rsps (j : J) : list rsp := map cl_rsp (L_of j).
Definition cl_srcs (j : J) : list (option nat) := map wv_src (wrs j) ++ tail_src (fx_tail K (px j)).
Definition read_of (j : J) (m : nat) : list nat := seq (far_e (resps j) m) (Nat.min (match nth_error (resps j) m with Some e => r_len e | None => 0 end) (length (up_got (px j)) - far_e (resps j) m)).
Definition hap_src (j : J) (p : nat) : list nat := match at_msg (map r_len (cl_rsps j)) p with
  | Some k => match nth_error (cl_srcs j) k with Some (Some m) => read_of j m | _ => [] end
  | None => [] end.
Definition hap_fwd (j : J) (k : nat) : nat := nth k (g_for (xg j)) 0.
Variables (cl : list nat) (gs : list kind) (lf : bool).
Definition cli_snap (j : J) : snap := Snap (units cl (length (jo_client j))) (got_units K (hx j)) (firstn (length (fx_out K (px j))) (items_e (cl_rsps j))) gs lf (p_fend (xp j)).
(** The requests that HAProxy has read to their ends are as many of the
    client's, with the same ends; the one behind them is more than one octet
    long. *)
Definition Cut_same (j : J) : Prop := Forall (lt 0) cl /\ len (reqs K (hx j)) = firstn (length (reqs K (hx j))) cl /\ forall u, nth_error cl (length (reqs K (hx j))) = Some u -> 2 <= u.

(** *** The octets of the client *)
Lemma cli_covers j : Run j -> length (c_had (h_c (hx_b K (hx j)))) <= length (jo_client j).
Proof.
  assert (H : Run j -> starts (c_had (h_c (hx_b K (hx j)))) (jo_client j)).
  { induction 1 as [p o Ip Io Co|j0 j' R IH S]; [exact Co|]. destruct S as [c p r o x H|c p r o p' H H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_client jo_px] in *; [|exact H1|exact IH|exact IH]. destruct IH as (z & E). exists (z ++ x). now rewrite E, app_assoc. }
  intros R. destruct (H R) as (z & E). rewrite E, length_app. apply Nat.le_add_r.
Qed.
Lemma seq_r j : Run j -> seq_run K Kq C kf cap B (hx j).
Proof. exact (low_seq K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB j). Qed.
Local Abbreviation Beg j := (Begun_h K (hx j)).
Lemma beg_got j i : Run j -> i < p_got (xp j) -> Beg j i.
Proof. intros R. exact (got_begun K Kok Kq C kf OK QOK IO cap B LB (hx j) i (seq_r j R)). Qed.

(** *** The response under way *)
Definition Tail_beg (j : J) : Prop := match fx_tail K (px j) with TNone => Logic.True | TNow n => Beg j (n_for n) /\ n_rd n <= length (rds j) | TOwn i _ => Beg j i end.
Theorem tail_beg j : Run j -> Tail_beg j.
Proof.
  induction 1 as [p o -> Io Co|j j' R I S]; [exact Logic.I|]. assert (R' : Run j') by (eapply JoStep; eassumption). pose proof (seq_r j R) as R1. pose proof (seq_r j' R') as R2.
  assert (Mo : forall i, hxstep K Q kf cap (hx j) (hx j') -> Beg j i -> Beg j' i) by (intros i Sx; exact (begun_on K Kok Kq C kf OK QOK IO cap B LB _ _ i R1 Sx R2)).
  assert (Rd : hxstep K Q kf cap (hx j) (hx j') -> length (rds j) <= length (rds j')).
  { intros Sx. destruct (in_on K Q kf cap _ _ Sx) as (_ & _ & (y & E) & _). rewrite E, length_app. apply Nat.le_add_r. }
  assert (Op : forall a m, Ready (xp j') a m -> Beg j' (pred (p_got (xp j')))).
  { intros a m Rdy. apply beg_got; [exact R'|]. destruct Rdy as [_ _ _ (F0 & _) _]. pose proof (nos_run K Kq C kf cap B LB _ R2) as N. pose proof (no_busy _ _ N ltac:(rewrite F0; discriminate)) as X. pose proof (HapFacts.pa_down _ _ (pair_seq K Kq C kf cap B _ R2) a F0) as (s & _ & G). lia. }
  destruct S as [c p r o x H|c p r o p' (H & Dm') H1 H2|c p r o x H|c p r o o' H H1]; unfold Tail_beg in *; cbn [jo_client jo_px jo_net jo_or] in *; auto.
  destruct H; cbn [fx_tail fx_x n_for n_rd given took gave stopped] in *; auto;
    try (split; [eapply Op; eassumption|apply le_n]);
    try (destruct I as (I1 & I2); split; [apply Mo; assumption|etransitivity; [exact I2|apply Rd; assumption]]).
  destruct H as (G & _ & _ & N). apply Mo; [assumption|]. exact (refused_some K Kok Kq C kf OK QOK IO cap B LB _ R1 N G).
Qed.

(** *** The responses *)
Lemma told_row j : Run j -> Told [] (L_of j).
Proof.
  intros R. refine (told K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB [] j R _ _).
  - split; [constructor|]. intros k i m _ E. destruct i; discriminate E.
  - split; [intros w _ _ _ m E; destruct (wv_no w); discriminate E|]. destruct (fx_tail K (px j)); try exact Logic.I. intros m E. destruct i; discriminate E.
Qed.
Lemma cl_turn j : Run j -> In_turn (cl_rsps j).
Proof.
  intros R. destruct (told_row j R) as [T1 _]. unfold cl_rsps. split.
  - intros k x E. rewrite nth_error_map in E. destruct (nth_error (L_of j) k) as [((i, f), t)|] eqn:N; [|discriminate E]. injection E as <-. destruct (T1 _ _ _ _ N) as (-> & _). cbn [cl_rsp r_no fst]. rewrite firstn_map. generalize (firstn k (L_of j)). clear. intros l.
    unfold ends_, ends_e. induction l as [|((i, f), t) l IH]; [reflexivity|]. cbn. destruct f; cbn; now rewrite IH.
  - intros x I. apply in_map_iff in I as (((i, f), t) & <- & I). apply In_nth_error in I as (k & N). destruct (T1 _ _ _ _ N) as (_ & Ne). cbn. destruct t; [contradiction|cbn; lia].
Qed.
Lemma cl_total j : Run j -> length (fx_out K (px j)) <= total (map r_len (cl_rsps j)).
Proof.
  intros R. destruct (DeltaCliSaid.row_front K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB j R) as (z & E). apply (f_equal (@length _)) in E. rewrite length_app in E. unfold cl_rsps. rewrite map_map.
  assert (Q0 : total (map (fun y => r_len (cl_rsp y)) (L_of j)) = length (concat (txs (L_of j)))); [|rewrite Q0; unfold bytes in *; lia]. unfold txs. rewrite <- total_len, map_map. reflexivity.
Qed.
Lemma cl_len j : Run j -> length (n_emit (cli_snap j)) = length (fx_out K (px j)).
Proof. intros R. cbn [cli_snap n_emit]. rewrite length_firstn, items_len_e. apply Nat.min_l. exact (cl_total j R). Qed.
Lemma cl_item j p i : Run j -> nth_error (n_emit (cli_snap j)) p = Some i -> exists k e, Lies (cl_rsps j) p k e /\ i_cause i = Some (r_no e).
Proof.
  intros R N. cbn [cli_snap n_emit] in N. rewrite nth_error_firstn in N. destruct (p <? _); [|discriminate N]. pose proof (nth_low _ _ _ N) as L. rewrite items_len_e in L. destruct (lies_there _ _ L) as (k & e & Li). exists k, e. split; [exact Li|]. destruct (lies_item _ _ _ _ Li) as (i' & N' & C0). congruence.
Qed.
(** Which response it is: one that was written, or the last. *)
Lemma cl_which j k e : nth_error (cl_rsps j) k = Some e -> (exists w, nth_error (wrs j) k = Some w /\ r_no e = wv_no w) \/
  k = length (wrs j) /\ match fx_tail K (px j) with TNone => False | TNow n => r_no e = n_for n | TOwn i _ => r_no e = i end.
Proof.
  intros N. unfold cl_rsps, DeltaCliSaid.L_of in N. rewrite map_app, map_map in N. destruct (Nat.lt_ge_cases k (length (wrs j))) as [L|L].
  - left. rewrite nth_error_app1 in N by (rewrite length_map; exact L). rewrite nth_error_map in N. destruct (nth_error (wrs j) k) as [w|]; [|discriminate N]. injection N as <-. exists w. auto.
  - right. rewrite nth_error_app2, length_map in N by (rewrite length_map; exact L). destruct (fx_tail K (px j)) as [|n|i t]; cbn [last_item map] in N; (destruct (k - length (wrs j)) as [|q] eqn:Q0; [|destruct q; discriminate N]); [discriminate N| |]; injection N as <-; (split; [lia|reflexivity]).
Qed.
Lemma cl_begun j k e : Run j -> nth_error (cl_rsps j) k = Some e -> Beg j (r_no e).
Proof.
  intros R N. pose proof (tail_beg j R) as T. unfold Tail_beg in T. destruct (cl_which j k e N) as [(w & Nw & ->)|(_ & H)].
  - apply beg_got; [exact R|]. exact (lo_wr _ _ (low_run K Kq C kf cap B LB _ (seq_r j R)) w (nth_error_In _ _ Nw)).
  - destruct (fx_tail K (px j)); [destruct H|rewrite H; exact (proj1 T)|rewrite H; exact T].
Qed.

(** *** Where it was taken from *)
Lemma nth_fwd j k i : nth_error (g_for (xg j)) k = Some i -> hap_fwd j k = i.
Proof. intros N. unfold hap_fwd. exact (nth_error_nth _ _ _ N). Qed.
Lemma src_msg j k e m : Run j -> nth_error (cl_rsps j) k = Some e -> nth_error (cl_srcs j) k = Some (Some m) -> exists x, nth_error (resps j) m = Some x /\ r_no e = hap_fwd j (r_no x).
Proof.
  intros R N M. unfold cl_srcs in M. destruct (cl_which j k e N) as [(w & Nw & En)|(-> & H)].
  - rewrite nth_error_app1 in M by (rewrite length_map; exact (nth_low _ _ _ Nw)). rewrite nth_error_map, Nw in M. injection M as M. destruct (HapFacts.pa_wr _ _ (pair_seq K Kq C kf cap B _ (seq_r j R)) w m (nth_error_In _ _ Nw) M) as (r & N1 & _ & N2).
    destruct (an_ev _ _ _ (answers_r K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB j R) m r N1) as (ev & Ev & E1 & _). exists (own_rsp ev). split; [unfold own_rsps; rewrite nth_error_map, Ev; reflexivity|].
    rewrite En. symmetry. apply nth_fwd. cbn. rewrite <- E1. exact N2.
  - rewrite nth_error_app2, length_map, Nat.sub_diag in M by (rewrite length_map; lia). destruct (low_of K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB j R) as (_ & T & _). unfold Tail_ok in T.
    destruct (fx_tail K (px j)) as [|n|i t] eqn:Et; [destruct H| |discriminate M]. injection M as <-. destruct (now_all K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB j n R Et) as (ev & Ev & _ & E1 & _).
    exists (own_rsp ev). split; [unfold own_rsps; rewrite nth_error_map, Ev; reflexivity|]. rewrite H. symmetry. apply nth_fwd. cbn. rewrite E1. exact (nk_for _ _ _ T).
Qed.
Lemma read_of_in j m q : In q (read_of j m) -> q < length (up_got (px j)) /\ exists x, Lies (resps j) q m x.
Proof.
  unfold read_of. intros I. apply in_seq in I. destruct (nth_error (resps j) m) as [x|] eqn:N; [|cbn in I; lia]. split; [lia|]. exists x. split; [exact N|]. lia.
Qed.

(** ** The two connections are joined *)
Theorem cli_joined j : Run j -> Cut_same j -> length gs <= length (fx_out K (px j)) -> Joined (cli_snap j) (up_snap j) (hap_src j) (hap_fwd j).
Proof.
  intros R (Po & Cut & Nxt) Lg. pose proof (seq_r j R) as R1. destruct (ends_sum K Kok Kq C kf OK QOK IO cap B LB _ R1) as (_ & Se). pose proof (cli_covers j R) as Lc.
  assert (Sz : got_size K (hx j) <= length (jo_client j)).
  { unfold got_size. destruct (had_now K (hx j)) eqn:H; [|lia]. unfold had_now in H. apply andb_true_iff in H as (_ & H). apply Nat.ltb_lt in H. lia. }
  assert (Tk : got_units K (hx j) = firstn (got_size K (hx j)) (units cl (length (jo_client j)))).
  { unfold got_units. rewrite Cut at 1. rewrite <- (firstn_skipn (length (reqs K (hx j))) cl) at 2. apply units_grow; [exact Sz|]. destruct (skipn (length (reqs K (hx j))) cl) as [|u y] eqn:E; [auto|right].
    assert (Nu : nth_error cl (length (reqs K (hx j))) = Some u) by (rewrite <- (Nat.add_0_r (length (reqs K (hx j)))), <- nth_error_skipn, E; reflexivity). pose proof (Nxt u Nu). rewrite <- Cut, total_len. unfold got_size, had_ends. destruct (had_now K (hx j)); lia. }
  assert (Lt : length (got_units K (hx j)) = got_size K (hx j)) by apply units_len.
  assert (Bg : forall i, Beg j i -> exists p, In p (got_units K (hx j)) /\ p_no p = i).
  { intros i Bi. destruct (begun_h K Kok Kq C kf OK QOK IO cap B LB _ i R1 Bi) as (L1 & L2). apply units_there; [|exact L1|exact L2].
    apply Forall_forall. intros z I. apply in_map_iff in I as (u & <- & I). exact (reqs_some K Kok Kq C kf OK QOK IO cap B LB _ u R1 I). }
  constructor.
  - constructor; cbn [cli_snap n_put n_take n_got].
    + apply units_row. exact Po.
    + apply units_row. apply Forall_forall. intros z I. apply in_map_iff in I as (u & <- & I). exact (reqs_some K Kok Kq C kf OK QOK IO cap B LB _ u R1 I).
    + rewrite Lt, units_len. exact Sz.
    + rewrite (cl_len j R). exact Lg.
  - cbn [cli_snap n_put n_take]. rewrite Lt. exact Tk.
  - intros i I. apply In_nth_error in I as (p & N). destruct (cl_item j p i R N) as (k & e & (Ne & _) & Ci). destruct (Bg _ (cl_begun j k e R Ne)) as (q & Iq & Eq). exists q. split; [exact Iq|congruence].
  - cbn [cli_snap n_emit]. pose proof (items_placed_e _ (cl_turn j R)) as Pl. rewrite <- (firstn_skipn (length (fx_out K (px j))) (items_e (cl_rsps j))) in Pl. exact (placed_front _ _ Pl).
  - intros p q Lp I. destruct (nth_in _ _ Lp) as (i & N). destruct (cl_item j p i R N) as (k & e & Li & Ci). unfold hap_src in I. destruct (at_msg (map r_len (cl_rsps j)) p) as [k'|] eqn:Ek; [|destruct I]. destruct (at_msg_is _ _ _ Ek) as (z & Nz & Rz).
    assert (k' = k /\ exists e', nth_error (cl_rsps j) k' = Some e' /\ e' = e) as (-> & _).
    { rewrite nth_error_map in Nz. destruct (nth_error (cl_rsps j) k') as [e'|] eqn:Ne'; [|discriminate Nz]. injection Nz as <-. assert (Li' : Lies (cl_rsps j) p k' e') by (split; [exact Ne'|]; unfold far_e; rewrite <- firstn_map; exact Rz). destruct (lies_one _ _ _ _ _ _ Li' Li) as (-> & ->). eauto. }
    destruct (nth_error (cl_srcs j) k) as [[m|]|] eqn:Es; [|destruct I|destruct I]. destruct (src_msg j k e m R (proj1 Li) Es) as (x & Nx & En). destruct (read_of_in j m q I) as (Lq & x' & Lx). split; [exact Lq|].
    destruct (lies_item _ _ _ _ Lx) as (i' & N' & C'). exists i, i', (r_no x'). split; [exact N|]. split; [exact N'|]. split; [exact C'|]. rewrite Ci, En. do 2 f_equal. destruct Lx as (Nx' & _). congruence.
  - intros p I. cbn [HcUp.up_snap n_put] in I. pose proof (units_low _ _ _ I) as (Ln & Ll). rewrite length_map in Ln. destruct (put_of_run K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB _ R1) as (Lx & w & P). pose proof (sent_put K Kq C kf cap B LB _ R1) as Ls.
    pose proof (begun_log K cap B LB _ _ _ _ _ _ P Ln ltac:(eapply Nat.lt_le_trans; [exact Ll|exact Ls])) as Lb. rewrite <- (HapFacts.pa_len _ _ (pair_seq K Kq C kf cap B _ R1)) in Lb. destruct (nth_in _ _ Lb) as (i & N).
    destruct (Bg i (beg_got j i R (lo_for _ _ (low_run K Kq C kf cap B LB _ R1) i (nth_error_In _ _ N)))) as (q & Iq & Eq). exists q. split; [|rewrite (nth_fwd _ _ _ N); exact Eq]. cbn [cli_snap n_put]. rewrite Tk in Iq. exact (in_front _ _ _ Iq).
Qed.
End UP.
Print Assumptions cli_joined.
