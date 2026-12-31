(** * IV1081 (file DeltaMixWit): one run with a chunked request, a response
      under way, a next request, and a refusal

    HAProxy before nginx, both as in [DeltaMixJoint], on one server
    connection.  The runs of [DeltaMixWitHap] and [DeltaSeqWitNgx] together:

    - [three_moments]: one history of the domain [Mwide].  The client's first
      request is in chunks.  At the first moment nginx has answered it whole;
      HAProxy has read 64 octets of the 67 of that answer, and has written 40
      octets of its own to the client: the head and two octets of the content.
      At the second moment both are over, and a second request was made and
      sent on the same connection.  At the last moment nginx has answered it,
      it was passed on, and HAProxy has refused the client's next octets with
      a response of its own;
    - [new_here]: no history of [DeltaSeqSafe.Swide] has a fact [FGoing], so
      this one is outside that domain.  In the domain of IV-XIV-D2-A nothing
      follows a chunked request ([DeltaSeqWit.last_before]).

    Two requests and a refusal show that the domain is not empty.  The
    theorems of [DeltaMixSafe] are for any finite number.  Runs of function
    models: no octet was sent to a real program.  No axiom. *)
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
Inductive JGoes (a : J) : J -> Prop := Jg0 : JGoes a a | JgS b c : JGoes a b -> Step b c -> JGoes a c.
Lemma jgoes_app a b c : JGoes a b -> JGoes b c -> JGoes a c. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.

(** ** Each role by itself, in the two together *)
Lemma front_of_more (a b c : bytes) : (exists y, b = a ++ y) -> starts b c -> starts a c.
Proof. intros (y & ->) (z & ->). exists (y ++ z). apply app_assoc_reverse. Qed.
Lemma f_onward f f' : fxstep unit (quiet_stages unit top CM) kf 1024 f f' -> starts (c_had (h_c (hx_b unit (fx_x unit f)))) (c_had (h_c (hx_b unit (fx_x unit f')))) /\ starts (p_in (h_p (hx_b unit (fx_x unit f)))) (p_in (h_p (hx_b unit (fx_x unit f')))).
Proof.
  intros S.
  assert (On : forall x x', hxstep unit (quiet_stages unit top CM) kf 1024 x x' -> starts (c_had (h_c (hx_b unit x))) (c_had (h_c (hx_b unit x'))) /\ starts (p_in (h_p (hx_b unit x))) (p_in (h_p (hx_b unit x')))) by (intros x x' X; pose proof (hx_onward unit top CM kf 1024 _ _ X) as O; exact (conj (xo_had _ _ _ O) (xo_in _ _ _ O))).
  assert (Id : forall a : bytes, starts a a) by (intros a; exists []; symmetry; apply app_nil_r).
  destruct S; cbn [fx_x]; first [apply On; assumption|split; apply Id].
Qed.
Lemma go_px c x x' r o : FW.FGoes x x' -> starts (c_had (h_c (hx_b unit (fx_x unit x')))) c -> starts (p_in (h_p (hx_b unit (fx_x unit x')))) (s_wire o) -> JGoes (mk c x r o) (mk c x' r o).
Proof.
  induction 1 as [|y z _ IH S D]; intros Hc Hu; [apply Jg0|]. pose proof (f_onward _ _ S) as (O1 & O2).
  eapply JgS; [apply IH; [exact (front_of_more _ _ _ O1 Hc)|exact (front_of_more _ _ _ O2 Hu)]|]. apply (JoProxy MixP ORG any_ c y r o z (conj S D) Hc Hu).
Qed.
Lemma sq_less a b r : sq_step NW.cds a b -> covers_down b r -> covers_down a r.
Proof.
  intros S C. destruct S as [S|S|h t m w o A _ _ _ _ _ _ _ _|x y _ _ _ L E ->|h t m w o c A _ _ _ _ _ _ _ _].
  - exact (DMJoint.ChunkRun.cless _ _ _ _ (or_introl S) C).
  - exact (DMJoint.ChunkRun.cless _ _ _ _ (or_intror S) C).
  - destruct A. exact C.
  - destruct C as (C1 & C2). split; [exact C1|]. unfold read_to in *. cbn [s_got s_octs] in C2. rewrite DMJoint.PairRun.lost_app in C2. cbn in C2. lia.
  - destruct A. exact C.
Qed.
Lemma go_ng c x r a b : NW.NGoes a b -> covers_down b r -> JGoes (mk c x r a) (mk c x r b).
Proof. induction 1 as [|b d _ IH S]; intros C; [apply Jg0|]. eapply JgS; [exact (IH (sq_less _ _ _ S C))|]. exact (JoOrigin MixP ORG any_ c x r b d S C). Qed.
Lemma go_net c x r y o : starts (r ++ y) (h_sent unit (hx_b unit (fx_x unit x))) -> JGoes (mk c x r o) (mk c x (r ++ y) o).
Proof. intros S. eapply JgS; [apply Jg0|]. exact (JoNet MixP ORG any_ c x r o y S). Qed.
Lemma go_cl c x r y o : JGoes (mk c x r o) (mk (c ++ y) x r o).
Proof. eapply JgS; [apply Jg0|]. exact (JoClient MixP ORG any_ c x r o y Logic.I). Qed.
Lemma cov s r : s_got s = zs r -> lost (s_octs s) = 0%Z -> covers_down s r.
Proof. intros E Lo. split; [exists []; rewrite app_nil_r, E; reflexivity|]. unfold read_to. rewrite E, Lo. unfold ReqLineStep.zs. rewrite length_map. lia. Qed.

(** ** Histories *)
Local Abbreviation Wide := (Mwide unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs any_ p_one).
Lemma hist a b : Run a -> JGoes a b -> exists h M, h 0 = a /\ h M = b /\ Wide h M.
Proof.
  intros R. induction 1 as [|b c _ (h & M & E0 & EM & [W1 W2]) S].
  - exists (fun _ => a), 0. split; [reflexivity|]. split; [reflexivity|]. split; [exact R|intros k L; lia].
  - exists (fun k => if k <=? M then h k else c), (Datatypes.S M). assert (N : (Datatypes.S M <=? M) = false) by (apply Nat.leb_gt; lia). split; [exact E0|]. split; [rewrite N; reflexivity|]. split; [exact W1|].
    intros k L. destruct (Nat.leb_spec k M) as [Lk|]; [|lia]. destruct (Nat.leb_spec (Datatypes.S k) M); [apply W2; lia|]. replace k with M by lia. rewrite EM. exact S.
Qed.
Lemma hist_two a b c : Run a -> JGoes a b -> JGoes b c -> exists h k M, k <= M /\ h 0 = a /\ h k = b /\ h M = c /\ Wide h M.
Proof.
  intros R A. induction 1 as [|c d _ (h & k & M & Lk & E0 & Ek & EM & [W1 W2]) S].
  - destruct (hist a b R A) as (h & M & E0 & EM & W). exists h, M, M. auto.
  - exists (fun k => if k <=? M then h k else d), k, (Datatypes.S M). assert (N : (Datatypes.S M <=? M) = false) by (apply Nat.leb_gt; lia). split; [lia|]. split; [exact E0|]. split; [rewrite (proj2 (Nat.leb_le k M) Lk); exact Ek|]. split; [rewrite N; reflexivity|]. split; [exact W1|].
    intros k' L. destruct (Nat.leb_spec k' M) as [Lk'|]; [|lia]. destruct (Nat.leb_spec (Datatypes.S k') M); [apply W2; lia|]. replace k' with M by lia. rewrite EM. exact S.
Qed.

Lemma hist_three a b c d : Run a -> JGoes a b -> JGoes b c -> JGoes c d -> exists h k k' M, k <= k' /\ k' <= M /\ h k = b /\ h k' = c /\ h M = d /\ Wide h M.
Proof.
  intros R A B0. induction 1 as [|d e _ (h & k & k' & M & Lk & Lk2 & E0 & Ek & EM & [W1 W2]) S].
  - destruct (hist_two a b c R A B0) as (h & k & M & L & _ & Ek & EM & W). exists h, k, M, M. auto 8.
  - exists (fun k => if k <=? M then h k else e), k, k', (Datatypes.S M). assert (N : (Datatypes.S M <=? M) = false) by (apply Nat.leb_gt; lia). split; [lia|]. split; [lia|]. split; [rewrite (proj2 (Nat.leb_le k M) ltac:(lia)); exact E0|]. split; [rewrite (proj2 (Nat.leb_le k' M) Lk2); exact Ek|]. split; [rewrite N; reflexivity|]. split; [exact W1|].
    intros q L. destruct (Nat.leb_spec q M) as [Lq|]; [|lia]. destruct (Nat.leb_spec (Datatypes.S q) M); [apply W2; lia|]. replace q with M by lia. rewrite EM. exact S.
Qed.

(** ** What SD 2.0 is told of such a history *)
Local Abbreviation FACT := (M_facts unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation DEED := (M_deeds unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation TOOK := (DeltaMixSafe.M_took unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation UNSENT := (M_unsent unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation px j := (@jo_px MixP ORG j).
Local Abbreviation ng j := (@jo_or MixP ORG j).
Local Abbreviation xb j := (hx_b unit (fx_x unit (px j))).
Local Abbreviation srv j := (p_back (h_p (xb j))).
Local Abbreviation up_line := (DeltaFact.Back, HFXOctets.ToClient).
Local Abbreviation down_line := (DeltaFact.Front, HFXOctets.ToClient).
Local Abbreviation TAB := (tab_m unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Lemma cap_ok : (Z.of_nat 1024 <= 2147483647)%Z. Proof. lia. Qed.
Lemma first_fits : length p_one <= 1024. Proof. vm_compute. lia. Qed.
Local Ltac facts := first [eassumption|exact cm_ok|exact cm_quiet|exact cm_init|exact cm_reads|exact cm_marks|exact cap_ok|exact first_fits|exact NgxHFWitness.calls|exact (fun i X => X)|exact (fun x X => proj1 (NW.s_kept_ok x X))|exact (fun x X => proj2 (NW.s_kept_ok x X))|intros ? ->; exact NW.s_cop_ok].
Lemma no_desync h M : Wide h M -> ~ TRUnits.Desync_u (DEED h M) (TOOK h M) (UNSENT h M).
Proof. intros W. eapply mix_no_desync; [..|exact W]; facts. Qed.
Lemma the_run h M k : Wide h M -> k <= M -> Run (h k).
Proof. intros W L. eapply mw_run; [..|exact W|exact L]; facts. Qed.

(** ** The run *)
Local Abbreviation In3 := (((p_one ++ e_now) ++ HW.p_two) ++ DeltaAnyWit.bad).
Theorem the_moments : exists a b c d, Run a /\ JGoes a b /\ JGoes b c /\ JGoes c d /\
  (@jo_client MixP ORG b = p_one ++ e_now /\ FW.Mix_shows (px b) (p_one ++ e_now) FW.a_front HW.u_one FW.d_front [HW.u_one] 0 0 /\
    (exists n, fx_tail unit (px b) = TNow n /\ n_t n = FW.d_front /\ p_out (h_p (xb b)) = [] /\ n_k n = 2 /\ n_up n = false /\ n_rd n = 0 /\ n_no n = 0 /\ n_at n = 0 /\ oh_len (n_h n) = 62 /\ n_for n = 0) /\
    s_wire (ng b) = HW.a_one /\ length (s_lives (ng b)) = 1) /\
  (FW.Mix_shows (px c) ((p_one ++ e_now) ++ HW.p_two) HW.a_one (HW.u_one ++ HW.u_two) HW.d_one [HW.u_one; HW.u_two] 1 1 /\ fx_tail unit (px c) = TNone) /\
  (@jo_client MixP ORG d = In3 /\ FW.Mix_shows (px d) In3 (HW.a_one ++ HW.a_one) (HW.u_one ++ HW.u_two) ((HW.d_one ++ HW.d_one) ++ DeltaAnyWit.r400) [HW.u_one; HW.u_two] 2 2 /\ fx_tail unit (px d) = TOwn 2 DeltaAnyWit.r400 /\ p_out (h_p (xb d)) = HW.d_one ++ HW.d_one /\ length (b_log (srv d)) = 2 /\
    NgxSide.s_shut (ng d) = false /\ length (s_lives (ng d)) = 2 /\ s_wire (ng d) = HW.a_one ++ HW.a_one).
Proof.
  destruct FW.mix_ways as (x1 & f2 & f3 & f4 & X1 & V1 & X2 & V2 & T2 & X3 & V3 & T3 & X4 & V4 & T4 & O4 & Lg & _).
  destruct NW.part_read as (m0 & q & lh & tr & F & N1 & L1 & Ch & Sm & Mt). cbv zeta in N1. destruct (NW.one_served m0 q lh tr F L1 Ch Sm Mt) as (l & F1 & N2 & L2 & _). destruct (NW.two_served l F1 L2) as (l2 & F2 & N3 & L3 & _).
  set (nB := NW.one_over l F1) in *. set (nC := NW.two_over l l2 F2) in *.
  assert (CB : covers_down nB HW.u_one) by (apply cov; [vm_compute; reflexivity|exact L2]).
  assert (CC : covers_down nC (HW.u_one ++ HW.u_two)) by (apply cov; [vm_compute; reflexivity|exact L3]).
  assert (St : forall a c : bytes, c = a -> starts a c) by (intros a c ->; exists []; symmetry; apply app_nil_r).
  assert (Sn : forall c : bytes, starts [] c) by (intros c; exists c; reflexivity).
  exists (mk p_one (FX unit HW.start_ TNone) [] s0), (mk (p_one ++ e_now) f2 HW.u_one nB), (mk ((p_one ++ e_now) ++ HW.p_two) f3 HW.u_one nB), (mk In3 f4 (HW.u_one ++ HW.u_two) nC).
  split; [apply JoInit; [reflexivity|reflexivity|apply St; reflexivity]|]. split; [|split; [|split]].
  - eapply jgoes_app; [apply (go_cl _ _ _ e_now)|].
    eapply jgoes_app; [apply (go_px _ _ (FX unit x1 TNone) _ _ (FW.goes_f _ _ X1)); [rewrite (FW.mh_had _ _ _ _ _ _ _ _ V1); apply St; reflexivity|rewrite (FW.mh_in _ _ _ _ _ _ _ _ V1); apply Sn]|].
    eapply jgoes_app; [apply (go_net _ (FX unit x1 TNone) [] HW.u_one); apply St; exact (FW.mh_sent _ _ _ _ _ _ _ _ V1)|].
    eapply jgoes_app; [exact (go_ng _ _ _ _ _ (NW.ngoes_app _ _ _ N1 N2) CB)|].
    apply (go_px _ _ f2 _ _ X2); [rewrite (FW.mh_had _ _ _ _ _ _ _ _ V2); apply St; reflexivity|rewrite (FW.mh_in _ _ _ _ _ _ _ _ V2); exists FW.a_rest; vm_compute; reflexivity].
  - eapply jgoes_app; [apply (go_cl _ _ _ HW.p_two)|].
    apply (go_px _ _ f3 _ _ X3); [rewrite (FW.mh_had _ _ _ _ _ _ _ _ V3); apply St; reflexivity|rewrite (FW.mh_in _ _ _ _ _ _ _ _ V3); apply St; reflexivity].
  - eapply jgoes_app; [apply (go_net _ f3 _ HW.u_two); apply St; exact (FW.mh_sent _ _ _ _ _ _ _ _ V3)|].
    eapply jgoes_app; [exact (go_ng _ _ _ _ _ N3 CC)|]. eapply jgoes_app; [apply (go_cl _ _ _ DeltaAnyWit.bad)|].
    apply (go_px _ _ f4 _ _ X4); [rewrite (FW.mh_had _ _ _ _ _ _ _ _ V4); apply St; reflexivity|rewrite (FW.mh_in _ _ _ _ _ _ _ _ V4); apply St; reflexivity].
  - split; [|split].
    + split; [reflexivity|]. split; [exact V2|]. split; [exact T2|]. split; reflexivity.
    + split; [exact V3|exact T3].
    + split; [reflexivity|]. split; [exact V4|]. split; [exact T4|]. split; [exact O4|]. split; [exact Lg|]. repeat split; reflexivity.
Qed.

(** ** What SD 2.0 is told of it *)
Record Passing (h : nat -> J) (M k : nat) : Prop := mkPassing {
  pa_nginx : s_wire (ng (h k)) = HW.a_one /\ length (s_lives (ng (h k))) = 1;          (* nginx has answered the chunked request *)
  pa_text : p_in (h_p (xb (h k))) = FW.a_front /\ fx_out unit (px (h k)) = FW.d_front;
  pa_part : DEED h M (TRDesync.Got up_line 0 64 false) /\ forall y, y < 64 -> TOOK h M up_line y (who DeltaFact.Back 0);
  pa_told : FACT h M k (Fixed (FGoing (Going_ 0 0 0 FW.d_front true false))) /\ DEED h M (TRDesync.Put down_line 0 40 TRDesync.Open_) }.
Record Refused (h : nat -> J) (M : nat) : Prop := mkRefused {
  re_client : @jo_client MixP ORG (h M) = In3;
  re_texts : hx_t unit (fx_x unit (px (h M))) = [HW.u_one; HW.u_two] /\ length (b_log (srv (h M))) = 2;     (* one connection, two streams *)
  re_nginx : length (s_lives (ng (h M))) = 2 /\ s_wire (ng (h M)) = HW.a_one ++ HW.a_one;
  re_out : fx_out unit (px (h M)) = (HW.d_one ++ HW.d_one) ++ DeltaAnyWit.r400;
  re_told : FACT h M M (Fixed (FGave DeltaFact.Front 2 2 86 DeltaAnyWit.r400 true)) /\ DEED h M (TRDesync.Put down_line 86 293 TRDesync.Over) /\ nth_error (DeltaTable.t_src (TAB (h M))) 2 = Some None }.
Lemma deed h M d : Did (old (FACT h M)) d -> ~ DeltaAnySafe.Of_client d -> DEED h M d.
Proof. intros D N. split; [apply DG_old, DeltaGiveUp.DA_did, DeltaHalf.DH_did; exact D|exact N]. Qed.
Lemma sent_f h M k c w : k <= M -> old (FACT h M) k (FSent c w (match w with ToServer => DeltaTable.a_z (TAB (h k)) c | ToClient => DeltaTable.r_z (TAB (h k)) c end)).
Proof. intros L. split; [exact L|]. apply DeltaTable.tsent. reflexivity. Qed.
Lemma passing_at h M k n : Wide h M -> k <= M -> fx_tail unit (px (h k)) = TNow n -> n_t n = FW.d_front -> p_out (h_p (xb (h k))) = [] -> n_k n = 2 -> n_up n = false -> n_rd n = 0 -> n_no n = 0 -> n_at n = 0 -> oh_len (n_h n) = 62 -> n_for n = 0 -> length (g_wr (h_log (xb (h k)))) = 0 ->
  (DEED h M (TRDesync.Got up_line 0 64 false) /\ forall y, y < 64 -> TOOK h M up_line y (who DeltaFact.Back 0)) /\ FACT h M k (Fixed (FGoing (Going_ 0 0 0 FW.d_front true false))) /\ DEED h M (TRDesync.Put down_line 0 40 TRDesync.Open_).
Proof.
  intros W L Et Ex Eo Ek Eu Er En Ea El Ef Lw.
  assert (P0 : m_part unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one h M k DeltaFact.Back HFXOctets.ToClient 0 0 64) by (split; [exact L|]; split; [reflexivity|]; exists n; rewrite El, Ek, En, Ea; auto).
  assert (G0 : FACT h M k (Fixed (FGoing (Going_ 0 0 0 FW.d_front true false)))).
  { split; [exact L|]. apply DeltaTable.tgoing. unfold tab_m. rewrite Et. cbn [ext DeltaTable.r_go tail_go]. rewrite Ex, Eu, Ef. cbn [low jo_px tab_s DeltaTable.r_l DeltaTable.r_z]. rewrite length_map, Lw, Eo. reflexivity. }
  split; [split|split; [exact G0|]].
  - split; [apply DG_old, DeltaGiveUp.DA_did; exact (DeltaHalf.DH_got _ _ _ _ _ _ _ _ P0)|exact (fun X => X)].
  - intros y Ly. split; [eapply DeltaHalf.TH_half; [exact P0|lia]|discriminate].
  - pose proof (sent_f h M k DeltaFact.Front HFXOctets.ToClient L) as S0. cbv iota beta in S0.
    assert (Ez : length (DeltaTable.r_z (TAB (h k)) DeltaFact.Front) = 40) by (unfold tab_m; rewrite Et; cbn [ext DeltaTable.r_z tail_text low jo_px tab_s]; rewrite Ex, Eo; reflexivity).
    apply deed; [|discriminate]. pose proof (D_going _ _ _ _ G0 S0 ltac:(rewrite Ez; cbn; lia)) as D. rewrite Ez in D. exact D.
Qed.
Lemma refused_at h M : Wide h M -> fx_tail unit (px (h M)) = TOwn 2 DeltaAnyWit.r400 -> p_out (h_p (xb (h M))) = HW.d_one ++ HW.d_one -> length (g_wr (h_log (xb (h M)))) = 2 ->
  FACT h M M (Fixed (FGave DeltaFact.Front 2 2 86 DeltaAnyWit.r400 true)) /\ DEED h M (TRDesync.Put down_line 86 293 TRDesync.Over) /\ nth_error (DeltaTable.t_src (TAB (h M))) 2 = Some None.
Proof.
  intros W Et Eo Lw.
  assert (Pl : length (p_out (h_p (xb (h M)))) = length (concat (DeltaFact.txs (map (down_item (p_out (h_p (xb (h M))))) (g_wr (h_log (xb (h M)))))))).
  { pose proof (the_run h M M W (le_n M)) as R. edestruct plain_l as [_ Z0 _]; [..|exact R|exact Z0]; facts. }
  assert (G0 : FACT h M M (Fixed (FGave DeltaFact.Front 2 2 86 DeltaAnyWit.r400 true))).
  { split; [exact (le_n M)|]. apply DeltaTable.tgave. unfold tab_m. rewrite Et. cbn [ext DeltaTable.r_l tail_items low jo_px tab_s].
    assert (Lm : length (map (down_item (p_out (h_p (xb (h M))))) (g_wr (h_log (xb (h M))))) = 2) by (rewrite length_map; exact Lw).
    split; [rewrite nth_error_app2 by (rewrite Lm; apply le_n); rewrite Lm; reflexivity|].
    unfold DeltaFact.txs in *. rewrite map_app. unfold DeltaFact.at_us. rewrite firstn_app, firstn_all2 by (rewrite length_map, Lm; lia). rewrite length_map, Lm. cbn [Nat.sub firstn]. rewrite app_nil_r. exact (eq_trans (eq_sym (f_equal (@length _) Eo)) Pl). }
  split; [exact G0|]. split.
  - pose proof (sent_f h M M DeltaFact.Front HFXOctets.ToClient (le_n M)) as S0. cbv iota beta in S0.
    assert (Ez : length (DeltaTable.r_z (TAB (h M)) DeltaFact.Front) = 293) by (unfold tab_m; rewrite Et; cbn [ext DeltaTable.r_z tail_text low jo_px tab_s]; rewrite Eo; reflexivity).
    apply deed; [|discriminate]. pose proof (D_gave _ _ _ _ _ _ _ _ _ G0 S0 ltac:(rewrite Ez; lia)) as D. rewrite Ez in D. exact D.
  - unfold tab_m. rewrite Et. cbn [ext DeltaTable.t_src tail_src low jo_px tab_s]. rewrite nth_error_app2 by (rewrite length_map, Lw; apply le_n). rewrite length_map, Lw. reflexivity.
Qed.
Theorem three_moments : exists h k k' M, k <= k' /\ k' <= M /\ Wide h M /\ Passing h M k /\ (fx_tail unit (px (h k')) = TNone /\ hx_t unit (fx_x unit (px (h k'))) = [HW.u_one; HW.u_two]) /\ Refused h M /\ ~ TRUnits.Desync_u (DEED h M) (TOOK h M) (UNSENT h M).
Proof.
  destruct the_moments as (a & b & c & d & R & A & B0 & C & (P1 & P2 & (n & Et & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9) & P4 & P5) & (Q1 & Q2) & (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8)).
  destruct (hist_three a b c d R A B0 C) as (h & k & k' & M & L & L' & Ek & Ek' & EM & W). exists h, k, k', M. subst b c d. split; [exact L|]. split; [exact L'|]. split; [exact W|]. split; [|split; [|split; [|exact (no_desync h M W)]]].
  - destruct (passing_at h M k n W ltac:(lia) Et E1 E2 E3 E4 E5 E6 E7 E8 E9 (FW.mh_wr _ _ _ _ _ _ _ _ P2)) as (X1 & X2 & X3).
    split; [auto|exact (conj (FW.mh_in _ _ _ _ _ _ _ _ P2) (FW.mh_out _ _ _ _ _ _ _ _ P2))|exact X1|auto].
  - split; [exact Q2|exact (FW.mh_t _ _ _ _ _ _ _ _ Q1)].
  - split; [exact S1|exact (conj (FW.mh_t _ _ _ _ _ _ _ _ S2) S5)|auto|exact (FW.mh_out _ _ _ _ _ _ _ _ S2)|exact (refused_at h M W S3 S4 (FW.mh_wr _ _ _ _ _ _ _ _ S2))].
Qed.

(** ** The domain of consecutive requests has no such fact *)
Theorem new_here K Kq C kf0 cap V Call Disp PCall KA IR BR CR K0 Expects B h M k g : ~ S_facts K Kq C kf0 cap V Call Disp PCall KA IR BR CR K0 Expects B h M k (Fixed (FGoing g)).
Proof. intros (_ & X). apply DeltaTable.tgoing in X. discriminate X. Qed.
