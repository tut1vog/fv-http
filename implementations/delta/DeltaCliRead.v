(** * IV1092 (file DeltaCliRead): the client reads what has come, and there
      is no desync

    The runs are those of [DeltaRecv]: what HAProxy made, what left it, what
    came to the client and what the client acknowledged are four places, and
    either end may be closed at any time.  Here the client also reads: of
    the octets that have come it finds the responses by its own parser
    ([DeltaCliWalk.Walk]), and what it has of the next one it has consumed in
    part ([DeltaCliWalk.Half]).  These parts are entered as the client's own
    deeds: [Got] of the octets, not whole, and [Used] of each.  This is what
    [TRPart1.part_side] enters for the first part of a response.

    - [cli_part]: such a part is a part of one text of the row, and is for
      the request that the client counts;
    - [cli_no_desync]: also with these deeds there is no desync;
    - [cli_more], [cli_split]: all deeds of [DeltaRecv] are among them, and
      the others are the client's reading.
    What is asked of the client's side is [DeltaCliSaid.Tells] and
    [DeltaCliSaid.Own_ok], in each state.  No axiom. *)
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
From IVDelta Require Import DeltaGiveUp DeltaFactTR DeltaCore DeltaHalf DeltaReuse DeltaAnySafe.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.
From DMJoint Require PartRead.
From IVDelta Require Import DeltaSeqSafe DeltaMixHap DeltaMixJoint DeltaMixTab DeltaMixSafe DeltaMixRead DeltaRespText DeltaCliText DeltaCliRow DeltaCliWalk DeltaCliSaid DeltaRecv.
From IVLife Require HapRespOut RespText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation at_place := HapFwdObs.at_place.
Local Abbreviation texts := NgxFacts.texts.

Section MIX.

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
Local Abbreviation rjs := (rj K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation jof := (rj_j K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation comes := (come K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation Wide := (Rwide K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B).
Local Abbreviation facts := (R_facts K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation parts := (r_part K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation shuts := (r_shut_ K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation asks_line := ((Front, ToServer) : conn * dir).
Variables (rp : RProfile) (ms : list bytes).
(** What a reader has in part: nginx and HAProxy as before, and the client. *)
Definition c_part (h : nat -> rjs) (M k : nat) (c : conn) (w : dir) (i a z : nat) : Prop :=
  parts h M k c w i a z \/ (k <= M /\ c = Front /\ w = ToClient) /\ Half rp ms (comes (h k)) i a z.
Definition Env (h : nat -> rjs) (M : nat) : Prop := forall k, k <= M -> Tells K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B ms (jof (h k)) /\ Own_ok K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B ms (jof (h k)).
Section HIST.
Variables (h : nat -> rjs) (M : nat).
Hypotheses (A : Wide h M) (En : Env h M).
Local Abbreviation G := (facts h M).
Theorem cli_part k i a z : k <= M -> Half rp ms (comes (h k)) i a z -> exists s, old G k (FSent Front ToClient s) /\ a < z <= length s /\
  ((exists p t fin, old G k (FGave Front p i a t fin) /\ z <= a + length t) \/ exists g, Front = Front /\ old G k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g)).
Proof.
  intros Lk Hf. destruct (rw_at K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB h M A k Lk) as (R & Eo). destruct (En k Lk) as (T1 & T2).
  pose proof (told K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB ms _ R T1 T2) as T. pose proof (row_front K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB _ R) as Rf.
  set (out := fx_out K (jo_px (jof (h k)))) in *. set (e := rj_e K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (h k)) in *. destruct Eo as [_ E2 E3 _]. change (e_got e <= e_sent e) in E2. change (e_sent e <= length out) in E3.
  assert (Ec : comes (h k) = firstn (e_got e) out) by reflexivity.
  assert (Fr : starts (comes (h k)) (concat (txs (L_of K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (jof (h k)))))).
  { destruct Rf as (y & ->). rewrite Ec. exists (skipn (e_got e) out ++ y). rewrite app_assoc, firstn_skipn. reflexivity. }
  destruct (half_row rp ms _ _ T Fr _ _ _ Hf) as (p & f & t & Ep & Ea & Lz). destruct Hf as (_ & _ & _ & _ & Lc & _). rewrite Ec, length_firstn, Nat.min_l in Lc by lia.
  exists (firstn (e_sent e) out). split; [split; [exact Lk|]; apply tsent; reflexivity|]. split; [rewrite length_firstn; lia|].
  set (j := jof (h k)) in *. set (T0 := tab_m K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B j).
  set (base := map (down_item (p_out (h_p (hx_b K (fx_x K (jo_px j)))))) (g_wr (h_log (hx_b K (fx_x K (jo_px j)))))) in *.
  assert (Lo : L_of K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B j = base ++ last_item (fx_tail K (jo_px j))) by reflexivity. rewrite Lo in *.
  assert (Rl : r_l T0 Front = base ++ tail_items (fx_tail K (jo_px j))) by reflexivity.
  destruct (fx_tail K (jo_px j)) as [|n|i0 x] eqn:Et; cbn [last_item tail_items] in *.
  - left. exists p, t, f. split; [|exact (proj2 Lz)]. split; [exact Lk|]. apply tgave. change (r_l (tab_r K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (h k)) Front) with (r_l T0 Front). rewrite Rl. auto.
  - destruct (Nat.lt_ge_cases p (length base)) as [Lp|Lp].
    + left. exists p, t, f. split; [|exact (proj2 Lz)]. split; [exact Lk|]. apply tgave. change (r_l (tab_r K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (h k)) Front) with (r_l T0 Front). rewrite Rl, app_nil_r. rewrite nth_error_app1 in Ep by exact Lp. split; [exact Ep|]. rewrite Ea. unfold at_us, txs. rewrite map_app, firstn_app, length_map, (proj2 (Nat.sub_0_le p _)) by lia. cbn [firstn]. rewrite app_nil_r. reflexivity.
    + right. rewrite nth_error_app2 in Ep by exact Lp. destruct (p - length base) as [|q] eqn:Q0; [|destruct q; discriminate Ep]. injection Ep as <- <- <-.
      assert (Eb : a = length (p_out (h_p (hx_b K (fx_x K (jo_px j)))))).
      { rewrite Ea. replace p with (length base) by lia. unfold at_us, txs. rewrite map_app, firstn_app, length_map, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r, firstn_all2 by (rewrite length_map; apply le_n). exact (f_equal (@length _) (base_text K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB j R)). }
      exists (Going_ (length (g_wr (h_log (hx_b K (fx_x K (jo_px j)))))) (n_for n) (length (p_out (h_p (hx_b K (fx_x K (jo_px j)))))) (n_t n) true (n_up n)). split; [reflexivity|]. split.
      * split; [exact Lk|]. apply tgoing. change (r_go (tab_r K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (h k))) with (tail_go (tab_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (low K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B j)) (fx_tail K (jo_px j))). rewrite Et. cbn [tail_go]. do 2 f_equal. cbn. apply length_map.
      * cbn [go_at go_no go_text]. split; [symmetry; exact Eb|]. split; [reflexivity|]. rewrite Eb. assert (Lt : length out = length (p_out (h_p (hx_b K (fx_x K (jo_px j))))) + length (n_t n)) by (unfold out, fx_out; rewrite Et; apply length_app). lia.
  - left. exists p, t, f. split; [|exact (proj2 Lz)]. split; [exact Lk|]. apply tgave. change (r_l (tab_r K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (h k)) Front) with (r_l T0 Front). rewrite Rl. auto.
Qed.

(** ** What the programs and the client did, and no desync *)
Definition c_all : TRDesync.deed (conn * dir) -> Prop := Did_g G (c_part h M) (shuts h).
Definition C_deeds (d : TRDesync.deed (conn * dir)) : Prop := c_all d /\ ~ Of_client d.
Definition C_took (l : conn * dir) (x : nat) (n : xid) : Prop := Took_g G (c_part h M) l x n /\ l <> asks_line.
Definition C_unsent (l : conn * dir) (x : nat) : Prop := TRHistMade.Nowhere C_deeds l x /\ l <> asks_line.
Lemma c_unsent l x : C_unsent l x -> Unsent_g G (c_part h M) (shuts h) l x.
Proof. intros (N & Nl) a z e D. apply (N a z e). split; [exact D|]. exact Nl. Qed.
Theorem cli_no_desync : ~ TRUnits.Desync_u C_deeds C_took C_unsent.
Proof.
  intros D. apply (no_desync_g G M (c_part h M) (shuts h)).
  - exact (r_laid K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB h M A).
  - intros k c i a z [P|((_ & _ & X) & _)]; [|discriminate X]. exact (r_ask K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB h M A k c i a z P).
  - intros k c i a z [P|((Lk & -> & _) & P)]; [exact (r_rsp K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB h M A k c i a z P)|exact (cli_part k i a z Lk P)].
  - exact (r_stop K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB h M A).
  - fold c_all. assert (Le : forall d, C_deeds d -> c_all d) by (intros d (X & _); exact X). apply TRUnits.desync_u_is in D. apply TRUnits.desync_u_is.
    destruct D as [D|(l & x & n & (T & _) & U)]; [left; exact (TRDesync.desync_more _ _ Le D)|right]. exists l, x, n. split; [exact T|exact (c_unsent _ _ U)].
Qed.
(** The deeds of [DeltaRecv] are among them, and so are the client's own. *)
Theorem cli_more d : R_deeds K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M d -> C_deeds d.
Proof. intros (D & N). split; [|exact N]. revert D. apply did_g_more; intros; try assumption. left. assumption. Qed.
Theorem cli_got k i a z : k <= M -> Half rp ms (comes (h k)) i a z -> C_deeds (TRDesync.Got (Front, ToClient) a z false) /\ forall x, a <= x < z -> C_deeds (TRDesync.Used ((Front, ToClient), x) (who Front i)) /\ C_took (Front, ToClient) x (who Front i).
Proof.
  intros Lk Hf. assert (P : c_part h M k Front ToClient i a z) by (right; auto). split; [split; [|exact (fun X => X)]|].
  - apply DG_old, DA_did. exact (DH_got _ _ _ _ _ _ _ _ P).
  - intros x Lx. split; [split; [|exact (fun X => X)]|split; [|discriminate]].
    + apply DG_old, DA_did. eapply DH_used; [exact P|exact Lx].
    + eapply TH_half; [exact P|exact Lx].
Qed.
(** What is new is the client's reading, and nothing else.  (IV-F39 asks for
    this comparison when what is told of a run grows.) *)
Theorem cli_split d : C_deeds d <-> R_deeds K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M d \/ exists k i a z, k <= M /\ Half rp ms (comes (h k)) i a z /\
  (d = TRDesync.Got (Front, ToClient) a z false \/ exists x, a <= x < z /\ d = TRDesync.Used ((Front, ToClient), x) (who Front i)).
Proof.
  split; [|intros [D|(k & i & a & z & Lk & P & [->|(x & Lx & ->)])]; [exact (cli_more _ D)|exact (proj1 (cli_got _ _ _ _ Lk P))|exact (proj1 (proj2 (cli_got _ _ _ _ Lk P) x Lx))]].
  intros (D & N). destruct D as [d [d0 [d1 D|k c w i a z P0|k c i a z x P0 R]|c i a e U]|k c i a m u z U Z0|k c i a m u U|k k' i j a m u q W U Sq].
  - left. split; [apply DG_old, DA_did, DH_did; exact D|exact N].
  - destruct P0 as [P0|((Lk & -> & ->) & P0)]; [left; split; [apply DG_old, DA_did; exact (DH_got _ _ _ _ _ _ _ _ P0)|exact N]|right]. exists k, i, a, z. auto.
  - destruct P0 as [P0|((Lk & -> & _) & P0)]; [left; split; [apply DG_old, DA_did; eapply DH_used; eassumption|exact N]|right]. exists k, i, a, z. split; [exact Lk|]. split; [exact P0|]. right. exists x. auto.
  - left. split; [apply DG_old; exact (DA_up _ _ _ _ _ _ _ U)|exact N].
  - left. split; [exact (DG_put _ _ _ _ _ _ _ _ _ _ U Z0)|exact N].
  - left. split; [exact (DG_asked _ _ _ _ _ _ _ _ _ U)|exact N].
  - left. split; [exact (DG_behalf _ _ _ _ _ _ _ _ _ _ _ W U Sq)|exact N].
Qed.
End HIST.
End MIX.
