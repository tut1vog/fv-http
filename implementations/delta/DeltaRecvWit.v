(** * IV1087 (file DeltaRecvWit): a response that stops half way, behind one
      that came whole

    HAProxy before nginx, as in [DeltaMixWit], with the places of
    [DeltaRecv].  [stops_half_way]: one history of [Rwide].  The client's
    first request, in chunks, was answered, and all of the answer has come.
    Of the answer to its second request, three moments:

    - HAProxy has made 40 octets of it, written 17, and 7 have come;
    - the client is gone, and HAProxy has stopped making more ([FStop]).  The
      server side goes on by itself: the rest of nginx's answer has come to
      HAProxy.  Nothing more is written yet, and the socket is not closed;
    - ten octets more of what was made were written after that, and then the
      socket was closed.  13 of the 40 are never written, 20 were written and
      never came.

    So made, written and come are three places in a reachable run, and to
    stop making is neither to stop writing nor to close.  [all_at_once]: in
    the runs of [DeltaMixSafe.Mwide] what is made is written, so this history is
    none of them.  Runs of function models: no octet was sent to a real
    program.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer HFXOctets.
From FvHttp Require TRCommon TRDesync TRUnits.
From HapFV Require Import HapOct HapInc HapDemuxSem.
From FvHapBridge Require Import HapNext HapHtx HapEmit HapBack.
From NginxFV Require SpecChunked.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require HapHFWitness NgxHFWitness.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxContent NgxChunk NgxNormal.
From DMHaproxy Require Import HapProxy.
From DMJoint Require NgxReadsAs PairRun ChunkRun.
From IVDelta Require Import DeltaFact DeltaFactTR DeltaLaid DeltaPend DeltaAnyStage DeltaSeqHap DeltaSeqNgx DeltaSeqJoint DeltaSeqTab DeltaSeqSafe DeltaMixHap DeltaMixJoint DeltaMixTab DeltaMixSafe.
From IVDelta Require DeltaPendWit DeltaSeqWitHap DeltaSeqWitNgx DeltaMixWitHap DeltaAnyWit DeltaPendTab DeltaTable.
From DMJoint Require PartRead.
From IVLife Require Import RplyPart.
From IVDelta Require DeltaAnySafe DeltaHalf DeltaGiveUp.
From IVDelta Require Import DeltaMixWit DeltaRecv.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module HW := DeltaSeqWitHap.
Module NW := DeltaSeqWitNgx.
Module FW := DeltaMixWitHap.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation top := IVHF.HapHFWitness.top.
Local Abbreviation kf := IVLife.HapServerWit.kf.
Local Abbreviation p_one := DeltaPendWit.p_one.
Local Abbreviation e_now := DeltaPendWit.e_now.
(** The client may write anything at any time. *)
Definition any_ (_ _ _ : bytes) : Prop := True.
Local Abbreviation MixP := (mix_proxy unit top CM kf 1024 p_one).
Local Abbreviation ORG := (sq_origin (DMJoint.NgxReadsAs.ocd gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs)).
Local Abbreviation J := (Compose.joint MixP ORG).
Local Abbreviation Run := (jo_run MixP ORG any_ p_one).
Local Abbreviation Step := (jo_step MixP ORG any_).
Local Abbreviation mk := (@Joint MixP ORG).
Local Abbreviation px j := (@jo_px MixP ORG j).
Local Abbreviation ng j := (@jo_or MixP ORG j).
Local Abbreviation xb j := (hx_b unit (fx_x unit (px j))).
Local Abbreviation down_line := (DeltaFact.Front, HFXOctets.ToClient).
Local Abbreviation Rj := (rj unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation RStep := (rstp unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs any_ p_one).
Local Abbreviation RW := (Rwide unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs any_ p_one).
Local Abbreviation rk := (RJ unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation jof := (rj_j unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation eof := (rj_e unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation FACT := (R_facts unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation DEED := (R_deeds unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation TOOK := (DeltaRecv.R_took unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation UNSENT := (R_unsent unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation TAB := (tab_r unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation made j := (length (fx_out unit (px j))).
Local Abbreviation over j := (p_fend (h_p (xb j))).

(** ** Runs *)
Inductive RGoes (a : Rj) : Rj -> Prop := Rg0 : RGoes a a | RgS b c : RGoes a b -> RStep b c -> RGoes a c.
Lemma rgoes_app a b c : RGoes a b -> RGoes b c -> RGoes a c. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma cl_more a b : JGoes a b -> exists y, @jo_client MixP ORG b = @jo_client MixP ORG a ++ y.
Proof. induction 1 as [|b c _ (y & E) S]; [exists []; symmetry; apply app_nil_r|]. destruct S; cbn [jo_client] in *; [exists (y ++ x); rewrite E; apply app_assoc_reverse|eauto..]. Qed.
(** The programs run on, and nothing happens on the way to the client. *)
Lemma go_still e a b : JGoes a b -> e_gone e = false \/ @jo_client MixP ORG b = @jo_client MixP ORG a -> RGoes (rk a e) (rk b e).
Proof.
  induction 1 as [|b c A IH S]; intros H; [apply Rg0|]. destruct (cl_more _ _ A) as (y & Ey).
  assert (Hb : (e_gone e = false \/ @jo_client MixP ORG b = @jo_client MixP ORG a) /\ (e_gone e = false \/ @jo_client MixP ORG c = @jo_client MixP ORG b)).
  { destruct H as [H|H]; [auto|]. destruct S; cbn [jo_client] in *; auto. subst c. rewrite <- app_assoc in H. rewrite <- (app_nil_r (jo_client a)) in H at 2. apply app_inv_head in H. apply app_eq_nil in H as (-> & ->). rewrite !app_nil_r. auto. }
  destruct Hb as (H1 & H2). eapply RgS; [exact (IH H1)|]. split; [cbn [rj_j]|apply En0]. destruct S as [c p r o x X|c p r o p' X X1 X2|c p r o x X|c p r o o' X X1]; cbn [jo_client] in *.
  - destruct H2 as [H2|H2]; [exact (Jp_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rk _ e) _ x H2 Logic.I eq_refl)|]. apply Jp_prog; [apply JoClient; exact Logic.I|exact H2].
  - apply Jp_prog; [apply JoProxy; assumption|reflexivity].
  - apply Jp_prog; [apply JoNet; assumption|reflexivity].
  - apply Jp_prog; [apply JoOrigin; assumption|reflexivity].
Qed.
(** Only that. *)
Lemma go_ends j e e' : ends (made j) (over j) e e' -> RGoes (rk j e) (rk j e').
Proof. intros H. eapply RgS; [apply Rg0|]. split; [apply Jp_none; reflexivity|exact H]. Qed.
Lemma hist a b : jo_run MixP ORG Any_client p_one (jof a) -> End_ok (made (jof a)) (over (jof a)) (eof a) -> RGoes a b -> exists h M, h 0 = a /\ h M = b /\ RW h M.
Proof.
  intros R E. induction 1 as [|b c _ (h & M & E0 & EM & [W1 W2 W3]) S].
  - exists (fun _ => a), 0. split; [reflexivity|]. split; [reflexivity|]. split; [exact R|exact E|intros k L; lia].
  - exists (fun k => if k <=? M then h k else c), (Datatypes.S M). assert (N : (Datatypes.S M <=? M) = false) by (apply Nat.leb_gt; lia). split; [exact E0|]. split; [rewrite N; reflexivity|]. split; [exact W1|exact W2|].
    intros k L. destruct (Nat.leb_spec k M) as [Lk|]; [|lia]. destruct (Nat.leb_spec (Datatypes.S k) M); [apply W3; lia|]. replace k with M by lia. rewrite EM. exact S.
Qed.
Lemma hist_on h M b : RW h M -> RGoes (h M) b -> exists h' M', M <= M' /\ (forall k, k <= M -> h' k = h k) /\ h' M' = b /\ RW h' M'.
Proof.
  intros W. induction 1 as [|b c _ (h' & M' & L & Eq & EM & [W1 W2 W3]) S].
  - exists h, M. auto.
  - exists (fun k => if k <=? M' then h' k else c), (Datatypes.S M'). assert (N : (Datatypes.S M' <=? M') = false) by (apply Nat.leb_gt; lia). split; [lia|]. split; [intros k Lk; rewrite (proj2 (Nat.leb_le k M') ltac:(lia)); exact (Eq k Lk)|]. split; [rewrite N; reflexivity|]. split; [exact W1|exact W2|].
    intros k Lk. destruct (Nat.leb_spec k M') as [L1|]; [|lia]. destruct (Nat.leb_spec (Datatypes.S k) M'); [apply W3; lia|]. replace k with M' by lia. rewrite EM. exact S.
Qed.
Lemma cap_ok : (Z.of_nat 1024 <= 2147483647)%Z. Proof. lia. Qed.
Lemma first_fits : length p_one <= 1024. Proof. vm_compute. lia. Qed.
Local Ltac facts := first [eassumption|exact cm_ok|exact cm_quiet|exact cm_init|exact cm_reads|exact cm_marks|exact cap_ok|exact first_fits|exact NgxHFWitness.calls|exact (fun i X => X)|exact (fun x X => proj1 (NW.s_kept_ok x X))|exact (fun x X => proj2 (NW.s_kept_ok x X))|intros ? ->; exact NW.s_cop_ok].
Lemma no_desync h M : RW h M -> ~ TRUnits.Desync_u (DEED h M) (TOOK h M) (UNSENT h M).
Proof. intros W. eapply recv_no_desync; [..|exact W]; facts. Qed.

(** ** The run *)
Local Abbreviation In2 := ((p_one ++ e_now) ++ HW.p_two).
Local Abbreviation Two := (HW.d_one ++ FW.d_front).
Theorem the_run : exists a c1 c2 n, jo_run MixP ORG Any_client p_one a /\ made a = 0 /\ JGoes a c1 /\ JGoes c1 c2 /\
  (@jo_client MixP ORG c1 = In2 /\ FW.Mix_shows (px c1) In2 (HW.a_one ++ FW.a_front) (HW.u_one ++ HW.u_two) Two [HW.u_one; HW.u_two] 1 1 /\ fx_tail unit (px c1) = TNow n /\ p_out (h_p (xb c1)) = HW.d_one /\ over c1 = false) /\
  (n_t n = FW.d_front /\ n_up n = false /\ n_rd n = 1 /\ n_no n = 1 /\ n_for n = 1) /\
  (@jo_client MixP ORG c2 = In2 /\ FW.Mix_shows (px c2) In2 (HW.a_one ++ HW.a_one) (HW.u_one ++ HW.u_two) Two [HW.u_one; HW.u_two] 1 1 /\ fx_tail unit (px c2) = TNow (stopped n) /\ p_out (h_p (xb c2)) = HW.d_one /\ over c2 = true) /\
  (g_for (h_log (xb c2)) = [0; 1] /\ map wv_src (g_wr (h_log (xb c2))) = [Some 0] /\ b_put (p_back (h_p (xb c2))) = HW.u_one ++ HW.u_two) /\
  s_wire (ng c1) = HW.a_one ++ HW.a_one /\ ng c2 = ng c1.
Proof.
  destruct FW.mix_ways as (x1 & f2 & f3 & f4 & X1 & V1 & X2 & V2 & T2 & X3 & V3 & T3 & _ & _ & _ & _ & _ & g1 & g2 & n & Y1 & U1 & Z1 & Nn & O1 & F1 & Y2 & U2 & Z2 & O2 & F2 & G1 & G2 & G3).
  destruct NW.part_read as (m0 & q & lh & tr & F & N1 & L1 & Ch & Sm & Mt). cbv zeta in N1. destruct (NW.one_served m0 q lh tr F L1 Ch Sm Mt) as (l & Fb & N2 & L2 & _). destruct (NW.two_served l Fb L2) as (l2 & Fc & N3 & L3 & _).
  set (nB := NW.one_over l Fb) in *. set (nC := NW.two_over l l2 Fc) in *.
  assert (CB : covers_down nB HW.u_one) by (apply cov; [vm_compute; reflexivity|exact L2]).
  assert (CC : covers_down nC (HW.u_one ++ HW.u_two)) by (apply cov; [vm_compute; reflexivity|exact L3]).
  assert (St : forall a c : bytes, c = a -> starts a c) by (intros a c ->; exists []; symmetry; apply app_nil_r).
  assert (Sn : forall c : bytes, starts [] c) by (intros c; exists c; reflexivity).
  exists (mk p_one (FX unit HW.start_ TNone) [] s0), (mk In2 g1 (HW.u_one ++ HW.u_two) nC), (mk In2 g2 (HW.u_one ++ HW.u_two) nC), n.
  split; [apply JoInit; [reflexivity|reflexivity|apply St; reflexivity]|]. split; [reflexivity|]. split; [|split].
  - eapply jgoes_app; [apply (go_cl _ _ _ e_now)|].
    eapply jgoes_app; [apply (go_px _ _ (FX unit x1 TNone) _ _ (FW.goes_f _ _ X1)); [rewrite (FW.mh_had _ _ _ _ _ _ _ _ V1); apply St; reflexivity|rewrite (FW.mh_in _ _ _ _ _ _ _ _ V1); apply Sn]|].
    eapply jgoes_app; [apply (go_net _ (FX unit x1 TNone) [] HW.u_one); apply St; exact (FW.mh_sent _ _ _ _ _ _ _ _ V1)|].
    eapply jgoes_app; [exact (go_ng _ _ _ _ _ (NW.ngoes_app _ _ _ N1 N2) CB)|].
    eapply jgoes_app; [apply (go_px _ _ f2 _ _ X2); [rewrite (FW.mh_had _ _ _ _ _ _ _ _ V2); apply St; reflexivity|rewrite (FW.mh_in _ _ _ _ _ _ _ _ V2); exists FW.a_rest; vm_compute; reflexivity]|].
    eapply jgoes_app; [apply (go_cl _ _ _ HW.p_two)|].
    eapply jgoes_app; [apply (go_px _ _ f3 _ _ X3); [rewrite (FW.mh_had _ _ _ _ _ _ _ _ V3); apply St; reflexivity|rewrite (FW.mh_in _ _ _ _ _ _ _ _ V3); apply St; reflexivity]|].
    eapply jgoes_app; [apply (go_net _ f3 _ HW.u_two); apply St; exact (FW.mh_sent _ _ _ _ _ _ _ _ V3)|].
    eapply jgoes_app; [exact (go_ng _ _ _ _ _ N3 CC)|].
    apply (go_px _ _ g1 _ _ Y1); [rewrite (FW.mh_had _ _ _ _ _ _ _ _ U1); apply St; reflexivity|rewrite (FW.mh_in _ _ _ _ _ _ _ _ U1); exists FW.a_rest; vm_compute; reflexivity].
  - apply (go_px _ _ g2 _ _ Y2); [rewrite (FW.mh_had _ _ _ _ _ _ _ _ U2); apply St; reflexivity|rewrite (FW.mh_in _ _ _ _ _ _ _ _ U2); apply St; reflexivity].
  - cbn [jo_client jo_px jo_or]. auto 12.
Qed.

(** ** What SD 2.0 is told of it *)
Definition At (r : Rj) (s g k : nat) (sh go up : bool) : Prop := eof r = CE s g k sh go /\ made (jof r) = 83 /\ over (jof r) = up /\ @jo_client MixP ORG (jof r) = In2.
Lemma deed h M d : Did (old (FACT h M)) d -> ~ DeltaAnySafe.Of_client d -> DEED h M d.
Proof. intros D N. split; [apply DG_old, DeltaGiveUp.DA_did, DeltaHalf.DH_did; exact D|exact N]. Qed.
Lemma told h M k n up s g a sh go : k <= M -> fx_tail unit (px (jof (h k))) = TNow n -> n_t n = FW.d_front -> n_up n = up -> n_for n = 1 -> p_out (h_p (xb (jof (h k)))) = HW.d_one -> length (g_wr (h_log (xb (jof (h k))))) = 1 -> eof (h k) = CE s g a sh go -> s <= 83 -> g <= s ->
  FACT h M k (Fixed (FGoing (Going_ 1 1 43 FW.d_front true up))) /\ FACT h M k (Fixed (FSent DeltaFact.Front HFXOctets.ToClient (firstn s Two))) /\ FACT h M k (Fixed (FCame DeltaFact.Front HFXOctets.ToClient (firstn g Two))) /\
  (43 < s -> DEED h M (TRDesync.Put down_line 43 s (if up then TRDesync.Cut else TRDesync.Open_))).
Proof.
  intros L Et Ex Eu Ef Eo Lw Ee Ls Lg.
  assert (G0 : FACT h M k (Fixed (FGoing (Going_ 1 1 43 FW.d_front true up)))).
  { split; [exact L|]. apply DeltaTable.tgoing. unfold tab_r, tab_m. rewrite Et. cbn [cut_to ext DeltaTable.r_go tail_go]. rewrite Ex, Eu, Ef. cbn [low jo_px tab_s DeltaTable.r_l DeltaTable.r_z]. rewrite length_map, Lw, Eo. reflexivity. }
  assert (Er : DeltaTable.r_z (TAB (h k)) DeltaFact.Front = firstn s Two) by (unfold tab_r, tab_m; rewrite Et, Ee; cbn [cut_to ext DeltaTable.r_z tail_text low jo_px tab_s e_sent]; rewrite Ex, Eo; reflexivity).
  assert (Ec : DeltaTable.r_c (TAB (h k)) DeltaFact.Front = firstn g Two) by (unfold tab_r, tab_m; rewrite Et, Ee; cbn [cut_to ext DeltaTable.r_z DeltaTable.r_c tail_text low jo_px tab_s e_got]; rewrite Ex, Eo; reflexivity).
  assert (S0 : FACT h M k (Fixed (FSent DeltaFact.Front HFXOctets.ToClient (firstn s Two)))) by (split; [exact L|]; apply DeltaTable.tsent; symmetry; exact Er).
  split; [exact G0|]. split; [exact S0|]. split.
  - split; [exact L|]. rewrite <- Ec. apply (DeltaTable.TF_view _ _ _ DeltaFact.Front). exact (VF_got DeltaFact.Front (DeltaTable.view_t DeltaFact.Front (TAB (h k)))).
  - intros Lt. assert (Ln : length (firstn s Two) = s) by (rewrite length_firstn; change (length Two) with 83; lia). assert (Lt0 : 43 < length (firstn s Two)) by (rewrite Ln; exact Lt). pose proof (D_going (old (FACT h M)) _ _ _ G0 S0 Lt0) as D. rewrite Ln in D. cbn [go_at go_text go_up go_no go_fin] in D.
    change (43 + length FW.d_front) with 83 in D. rewrite Nat.min_r in D by exact Ls. apply deed; [exact D|discriminate].
Qed.
Record Under_way (h : nat -> Rj) (M k : nat) : Prop := mkUnderWay {
  uw_at : At (h k) 60 50 43 false false false;
  uw_told : FACT h M k (Fixed (FGoing (Going_ 1 1 43 FW.d_front true false))) /\ DEED h M (TRDesync.Put down_line 43 60 TRDesync.Open_);
  uw_come : FACT h M k (Fixed (FCame DeltaFact.Front HFXOctets.ToClient (firstn 50 Two))) }.
(** No more is made; the socket is open, and what was made is there. *)
Record Halted (h : nat -> Rj) (M k : nat) : Prop := mkHalted {
  ha_at : At (h k) 60 50 43 false true true;
  ha_told : FACT h M k (Fixed (FGoing (Going_ 1 1 43 FW.d_front true true)));
  ha_open : ~ FACT h M k (Fixed (FShut DeltaFact.Front));
  ha_server : p_in (h_p (xb (jof (h k)))) = HW.a_one ++ HW.a_one /\ s_wire (ng (jof (h k))) = HW.a_one ++ HW.a_one }.
Record Closed (h : nat -> Rj) (M : nat) : Prop := mkClosed {
  cl_at : At (h M) 70 50 43 true true true;
  cl_told : FACT h M M (Fixed (FShut DeltaFact.Front)) /\ DEED h M (TRDesync.Put down_line 43 70 TRDesync.Cut);
  cl_come : FACT h M M (Fixed (FCame DeltaFact.Front HFXOctets.ToClient (firstn 50 Two))) }.
Lemma shut_is h M k : FACT h M k (Fixed (FShut DeltaFact.Front)) <-> k <= M /\ e_shut (eof (h k)) = true.
Proof.
  split.
  - intros (L & X). split; [exact L|]. inversion X as [c f V| | | |]; subst. inversion V; subst; assumption.
  - intros (L & X). split; [exact L|]. apply (DeltaTable.TF_view _ _ _ DeltaFact.Front). apply VF_shut. exact X.
Qed.
(** The last state: what HAProxy sent on, for whom, and what it wrote. *)
Definition Last (j : J) : Prop := g_for (h_log (xb j)) = [0; 1] /\ map wv_src (g_wr (h_log (xb j))) = [Some 0] /\ b_put (p_back (h_p (xb j))) = HW.u_one ++ HW.u_two /\ hx_t unit (fx_x unit (px j)) = [HW.u_one; HW.u_two] /\ fx_out unit (px j) = Two /\ exists n, fx_tail unit (px j) = TNow n.
Theorem stops_half_way : exists h k k' M, k <= k' /\ k' <= M /\ RW h M /\ Under_way h M k /\ Halted h M k' /\ Closed h M /\ ~ TRUnits.Desync_u (DEED h M) (TOOK h M) (UNSENT h M) /\ Last (jof (h M)).
Proof.
  destruct the_run as (a & c1 & c2 & n & R & Ma & A & B0 & (P1 & P2 & P3 & P4 & P5) & (N1 & N2 & N3 & N4 & N5) & (Q1 & Q2 & Q3 & Q4 & Q5) & (I1 & I2 & I3) & (S1 & S2)).
  pose proof (f_equal (@length _) (FW.mh_out _ _ _ _ _ _ _ _ P2)) as L1. pose proof (f_equal (@length _) (FW.mh_out _ _ _ _ _ _ _ _ Q2)) as L2. change (length Two) with 83 in L1, L2.
  assert (G1 : RGoes (rk a end0) (rk c1 (CE 60 50 43 false false))).
  { eapply rgoes_app; [apply (go_still end0 _ _ A); left; reflexivity|]. apply go_ends. rewrite L1.
    eapply EnS; [eapply EnS; [eapply EnS; [apply En0|]|]|]; [apply (EvSend _ _ _ _ _ _ 60); lia|apply (EvCome _ _ _ _ _ _ 50); lia|apply (EvAck _ _ _ _ _ _ _ 43); lia]. }
  assert (G2 : RGoes (rk c1 (CE 60 50 43 false false)) (rk c2 (CE 60 50 43 false true))).
  { eapply rgoes_app; [apply (go_ends _ _ (CE 60 50 43 false true)); eapply EnS; [apply En0|apply EvGone]|]. apply (go_still _ _ _ B0). right. rewrite P1. exact Q1. }
  assert (G3 : RGoes (rk c2 (CE 60 50 43 false true)) (rk c2 (CE 70 50 43 true true))).
  { apply go_ends. rewrite L2, Q5. eapply EnS; [eapply EnS; [apply En0|]|]; [apply (EvSend _ _ _ _ _ _ 70); lia|apply EvShut; reflexivity]. }
  destruct (hist (rk a end0) _ R ltac:(split; cbn [rj_e rj_j end0 e_sent e_got e_ack e_shut]; rewrite ?Ma; auto; discriminate) G1) as (h1 & k & _ & E1 & W1). rewrite <- E1 in G2. destruct (hist_on _ _ _ W1 G2) as (h2 & k' & L & Eq2 & E2 & W2). rewrite <- E2 in G3. destruct (hist_on _ _ _ W2 G3) as (h & M & L' & Eq3 & E3 & W).
  assert (K1 : h k = rk c1 (CE 60 50 43 false false)) by (rewrite (Eq3 k L), (Eq2 k (le_n _)); exact E1). assert (K2 : h k' = rk c2 (CE 60 50 43 false true)) by (rewrite (Eq3 k' (le_n _)); exact E2).
  exists h, k, k', M. split; [exact L|]. split; [exact L'|]. split; [exact W|].
  destruct (told h M k n false 60 50 43 false false ltac:(lia)) as (X1 & _ & X3 & X4); [rewrite ?K1; first [exact P3|exact N1|exact N2|exact N5|exact P4|exact (FW.mh_wr _ _ _ _ _ _ _ _ P2)|reflexivity]..|lia|lia|].
  destruct (told h M k' (stopped n) true 60 50 43 false true ltac:(lia)) as (Y1 & _); [rewrite ?K2; first [exact Q3|exact N1|exact N5|exact Q4|exact (FW.mh_wr _ _ _ _ _ _ _ _ Q2)|reflexivity]..|lia|lia|].
  destruct (told h M M (stopped n) true 70 50 43 true true (le_n _)) as (_ & _ & Z3 & Z4); [rewrite ?E3; first [exact Q3|exact N1|exact N5|exact Q4|exact (FW.mh_wr _ _ _ _ _ _ _ _ Q2)|reflexivity]..|lia|lia|].
  split; [|split; [|split; [|split; [exact (no_desync h M W)|rewrite E3; split; [exact I1|]; split; [exact I2|]; split; [exact I3|]; split; [exact (FW.mh_t _ _ _ _ _ _ _ _ Q2)|]; split; [exact (FW.mh_out _ _ _ _ _ _ _ _ Q2)|eauto]]]]].
  - split; [rewrite K1; repeat split; assumption|split; [exact X1|apply X4; lia]|exact X3].
  - split; [rewrite K2; repeat split; assumption|exact Y1|rewrite shut_is, K2; intros (_ & X); discriminate X|rewrite K2; split; [exact (FW.mh_in _ _ _ _ _ _ _ _ Q2)|cbn [rj_j]; rewrite S2; exact S1]].
  - split; [rewrite E3; repeat split; assumption|split; [apply shut_is; rewrite E3; auto|apply Z4; lia]|exact Z3].
Qed.

(** ** Where all is delivered at once there is no such moment *)
Theorem all_at_once K Kq C kf0 cap V Call Disp PCall KA IR BR CR K0 Expects B h M k z : M_facts K Kq C kf0 cap V Call Disp PCall KA IR BR CR K0 Expects B h M k (Fixed (FSent DeltaFact.Front HFXOctets.ToClient z)) -> z = fx_out K (@jo_px (mix_proxy K Kq C kf0 cap B) (sq_origin (DMJoint.NgxReadsAs.ocd V Call Disp PCall KA IR BR CR K0 Expects)) (h k)).
Proof. intros (_ & X). apply DeltaTable.tsent in X. exact X. Qed.
