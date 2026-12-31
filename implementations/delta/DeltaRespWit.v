(** * IV1099 (file DeltaRespWit): one run in which a response in chunks is
      passed on, whole, or as far as it came

    HAProxy before nginx, both as in [DeltaMixJoint].  The client's request is
    in chunks; nginx answers it in chunks, by the step
    [DeltaSeqNgx.SqChunked].

    - [chunk_served]: nginx reads the request to its end and writes the
      answer as one chunk of five octets and the last chunk;
    - [chunks_whole]: one history of the domain [Mwide].  At its first moment
      HAProxy has the head, the size, and two octets of that chunk, and has
      written its head and those two octets, as a chunk of its own; at the
      last one it has read and written all of it;
    - [chunks_cut]: another history from that moment: the client's side ends.
      What was written stays, and is told as given up;
    - in both there is no desync, by [DeltaMixSafe.mix_no_desync].

    So the steps for chunks can be reached, and a chunk of HAProxy is not one
    of nginx.  That these histories were not there before: [DeltaRespWide].
    Runs of function models: no octet was sent to a real program.  No axiom. *)
From Stdlib Require String.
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
From IVDelta Require Import DeltaChunkOut DeltaRespText DeltaRespPart DeltaMixWit DeltaMixAll DeltaCover.
From IVDelta Require DeltaRespWitHap DeltaMixTab.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module CW := DeltaRespWitHap.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation top := IVHF.HapHFWitness.top.
Local Abbreviation kf := IVLife.HapServerWit.kf.
Local Abbreviation p_one := DeltaPendWit.p_one.
Local Abbreviation e_now := DeltaPendWit.e_now.
Local Abbreviation MixP := (mix_proxy unit top CM kf 1024 p_one).
Local Abbreviation ORG := (sq_origin (DMJoint.NgxReadsAs.ocd gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs)).
Local Abbreviation J := (Compose.joint MixP ORG).
Local Abbreviation Run := (jo_run MixP ORG any_ p_one).
Local Abbreviation mk := (@Joint MixP ORG).
Local Abbreviation Wide := (Mwide unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs any_ p_one).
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
Local Ltac facts := first [eassumption|exact cm_ok|exact cm_quiet|exact cm_init|exact cm_reads|exact cm_marks|exact cap_ok|exact first_fits|exact NgxHFWitness.calls|exact (fun i X => X)|exact (fun x X => proj1 (NW.s_kept_ok x X))|exact (fun x X => proj2 (NW.s_kept_ok x X))|intros ? ->; exact NW.s_cop_ok].

(** ** nginx: the answer in chunks *)
Lemma five_resp m : m = wpost -> Chk_resp m wresp CW.o_five.
Proof. intros ->. constructor; [vm_compute; discriminate|reflexivity|exact CW.five_run]. Qed.
Definition ev_chk : out_ev := OutEv 0 true CW.a_chk Whole.
Definition chk_over (l : life) (F : list oct_ev) := N None (Some NW.first_kept) [] false NW.z_one CW.a_chk false c0 [l] [ev_chk] F.
Lemma answers_chk s bg m0 tb nx g ls F : NgxSide.whole s -> NgxSide.Meth s wpost ->
  NW.NGoes (N (Some (Obj s true false false [] false true bg (Some m0) tb)) nx [] false g [] false NW.done_ ls [] F)
        (N (Some (Obj s true false true [] false true bg (Some m0) tb)) nx [] false g CW.a_chk false (final NW.done_ false (k_open NW.done_)) ls [OutEv (pred (List.length ls)) true CW.a_chk Whole] F).
Proof.
  intros (w0 & p & x & Ew) Mt. eapply NW.ngoes_app; [eapply NW.ngoes_app|].
  - eapply NW.NgS; [apply NW.Ng0|]. refine (SqChunked NW.cds _ _ CW.a_chk [] wpost wresp _ CW.o_five (NAnswer CW.a_chk [] false s false true bg (Some m0) tb nx [] g [] false NW.done_ ls [] F ltac:(discriminate)) wresp_ok (five_resp _ eq_refl) _ eq_refl Mt eq_refl _ _).
    + vm_compute. reflexivity.
    + intros _. do 3 eexists. exact Ew.
    + intros e Pe. cbn [o_c] in Pe. rewrite Ew in Pe. injection Pe as <-. exact Logic.I.
  - apply NW.ng_side. pose proof (NSend NW.cds (Obj s true false true [] false true bg (Some m0) tb) nx CW.a_chk [] g [] false NW.done_ ls [OutEv (pred (List.length ls)) true CW.a_chk Whole] F ltac:(discriminate)) as X. rewrite app_nil_r in X. rewrite !app_nil_l, app_nil_r. exact X.
  - apply NW.ng_side. apply (NFinResp NW.cds); [reflexivity|discriminate|discriminate].
Qed.
Theorem chunk_served m0 q lh tr F : lost F = 0%Z -> Q.rq_ch (c_rq m0) = 1%Z -> stands m0 = 68%Z -> (forall p, Meth (St p q lh tr) wpost) -> exists l F1,
  NW.NGoes (NW.n_one (NW.o_one m0 (PChunk NW.kc2) q lh tr true) NW.z_way NW.reads_ [] F) (chk_over l F1) /\ lost F1 = 0%Z.
Proof.
  intros Lo Ch Sm Mt. set (s1 := St (PEnd (EAcc NW.z_one 83 NW.five)) q lh tr). exists (Life NW.beg_one m0 s1 NW.z_way NW.z_one). eexists. split.
  - eapply NW.ngoes_app; [apply NW.ng_chunk|].
    { pose proof (CBody NW.cds (St (PChunk NW.kc2) q lh tr) (St (PChunk NW.kc3) q lh tr) false [] false true NW.beg_one m0 NW.z_way None [] NW.z_way [] false NW.reads_ [] [] F NW.z_rest) as X.
      refine (X (SChunk _ _ _ _ _ _ _ _ _ _ _ NW.to_3) eq_refl _ _ _ NW.reads_work); [eexists; reflexivity|left; eexists; reflexivity|intros _; left; reflexivity]. }
    eapply NW.ngoes_app; [apply NW.ng_chunk|].
    { match goal with |- chunk _ (N _ _ _ _ _ _ _ _ _ _ ?f) _ => pose proof (CBody NW.cds (St (PChunk NW.kc3) q lh tr) s1 false [] false true NW.beg_one m0 NW.z_way None [] NW.z_one [] false NW.reads_ [] [] f []) as X end.
      refine (X _ eq_refl _ _ _ NW.reads_work); [refine (SChunkEnd _ _ _ _ _ _ NW.kc3 82 0 q lh tr _); vm_compute; reflexivity|eexists; reflexivity|right; do 3 eexists; reflexivity|].
      intros _. unfold s1; cbn [c_ph]. rewrite Sm. vm_compute. discriminate. }
    eapply NW.ngoes_app; [apply NW.ng_side|].
    { match goal with |- side _ (N _ _ _ _ _ _ _ _ _ _ ?f) _ => exact (NBodyEnd NW.cds s1 false [] false true NW.beg_one m0 NW.z_way None [] NW.z_one [] false NW.reads_ [] [] f ltac:(do 3 eexists; reflexivity) NW.reads_work) end. }
    eapply NW.ngoes_app; [exact (answers_chk s1 NW.beg_one m0 NW.z_way None NW.z_one _ _ ltac:(do 3 eexists; reflexivity) (Mt _))|].
    apply NW.ng_chunk. eapply (CKeep NW.cds s1 NW.beg_one m0 NW.z_way None NW.z_one CW.a_chk false _ _ _ _ NW.first_kept); try reflexivity; [exact Ch|]. exists NW.s_cop. split; [reflexivity|]. split; [reflexivity|]. vm_compute. reflexivity.
  - rewrite !DMJoint.PairRun.lost_app, Lo. vm_compute. reflexivity.
Qed.

(** ** The two together *)
Definition half_way (n : now) : Prop := n_c n = Some (Chp (String.list_byte_of_string "he") (ROct 3) (String.list_byte_of_string "2" ++ DeltaPendWit.crlf ++ String.list_byte_of_string "he" ++ DeltaPendWit.crlf) (String.list_byte_of_string "he") XSize) /\
  n_k n = 5 /\ n_up n = false /\ n_rd n = 0 /\ n_no n = 0 /\ n_at n = 0 /\ oh_len (n_h n) = CW.h_len /\ n_for n = 0.
Theorem chunk_moments : exists a b c c' n l F, Run a /\ JGoes a b /\ JGoes b c /\ JGoes b c' /\
  (ng b = chk_over l F /\ FW.Mix_shows (px b) (p_one ++ e_now) CW.a_first HW.u_one CW.d_first [HW.u_one] 0 0 /\ fx_tail unit (px b) = TNow n /\ p_out (h_p (xb b)) = [] /\ half_way n) /\
  (ng c = chk_over l F /\ FW.Mix_shows (px c) (p_one ++ e_now) CW.a_chk HW.u_one CW.d_chk [HW.u_one] 1 1 /\ fx_tail unit (px c) = TNone /\ g_wr (h_log (xb c)) = [WrEv 0 true (0, length CW.d_chk) (Some 0)]) /\
  (ng c' = chk_over l F /\ FW.Mix_shows (px c') (p_one ++ e_now) CW.a_chk HW.u_one CW.d_first [HW.u_one] 0 0 /\ fx_tail unit (px c') = TNow (stopped n)).
Proof.
  destruct CW.chunk_ways as (x1 & f2 & f3 & g2 & n & X1 & V1 & X2 & V2 & T2 & O2 & N2 & X3 & V3 & T3 & W3 & X4 & V4 & T4 & _).
  destruct NW.part_read as (m0 & q & lh & tr & F & N1 & L1 & Ch & Sm & Mt). cbv zeta in N1. destruct (chunk_served m0 q lh tr F L1 Ch Sm Mt) as (l & F1 & N3 & L2).
  set (nB := chk_over l F1) in *. assert (CB : covers_down nB HW.u_one) by (apply cov; [vm_compute; reflexivity|exact L2]).
  assert (St : forall a c : bytes, c = a -> starts a c) by (intros a c ->; exists []; symmetry; apply app_nil_r).
  assert (Sn : forall c : bytes, starts [] c) by (intros c; exists c; reflexivity).
  exists (mk p_one (FX unit HW.start_ TNone) [] s0), (mk (p_one ++ e_now) f2 HW.u_one nB), (mk (p_one ++ e_now) f3 HW.u_one nB), (mk (p_one ++ e_now) g2 HW.u_one nB), n, l, F1.
  split; [apply JoInit; [reflexivity|reflexivity|apply St; reflexivity]|]. split; [|split; [|split]].
  - eapply jgoes_app; [apply (go_cl _ _ _ e_now)|].
    eapply jgoes_app; [apply (go_px _ _ (FX unit x1 TNone) _ _ (FW.goes_f _ _ X1)); [rewrite (FW.mh_had _ _ _ _ _ _ _ _ V1); apply St; reflexivity|rewrite (FW.mh_in _ _ _ _ _ _ _ _ V1); apply Sn]|].
    eapply jgoes_app; [apply (go_net _ (FX unit x1 TNone) [] HW.u_one); apply St; exact (FW.mh_sent _ _ _ _ _ _ _ _ V1)|].
    eapply jgoes_app; [exact (go_ng _ _ _ _ _ (NW.ngoes_app _ _ _ N1 N3) CB)|].
    apply (go_px _ _ f2 _ _ X2); [rewrite (FW.mh_had _ _ _ _ _ _ _ _ V2); apply St; reflexivity|rewrite (FW.mh_in _ _ _ _ _ _ _ _ V2); exists CW.a_later; vm_compute; reflexivity].
  - apply (go_px _ _ f3 _ _ X3); [rewrite (FW.mh_had _ _ _ _ _ _ _ _ V3); apply St; reflexivity|rewrite (FW.mh_in _ _ _ _ _ _ _ _ V3); apply St; reflexivity].
  - apply (go_px _ _ g2 _ _ X4); [rewrite (FW.mh_had _ _ _ _ _ _ _ _ V4); apply St; reflexivity|rewrite (FW.mh_in _ _ _ _ _ _ _ _ V4); apply St; reflexivity].
  - split; [|split].
    + split; [reflexivity|]. split; [exact V2|]. split; [exact T2|]. split; [exact O2|exact N2].
    + split; [reflexivity|]. split; [exact V3|]. split; [exact T3|exact W3].
    + split; [reflexivity|]. split; [exact V4|exact T4].
Qed.

(** ** What SD 2.0 is told of it *)
Lemma told_now h M k n : Wide h M -> k <= M -> fx_tail unit (px (h k)) = TNow n -> p_out (h_p (xb (h k))) = [] -> n_at n = 0 -> oh_len (n_h n) = CW.h_len -> n_k n = 5 -> n_no n = 0 ->
  (DEED h M (TRDesync.Got up_line 0 (CW.h_len + 5) false) /\ forall y, y < CW.h_len + 5 -> TOOK h M up_line y (who DeltaFact.Back 0)) /\ DEED h M (TRDesync.Put down_line 0 (length (n_t n)) (if n_up n then TRDesync.Cut else TRDesync.Open_)).
Proof.
  intros W L Et Eo Ea El Ek En.
  edestruct (mix_going unit) as (D1 & D2 & _ & _ & D3 & _); [..|exact W|exact L|exact Et|]; [facts..|]. rewrite Eo, Ea, El, Ek, En in *. cbn [length] in *. split; [split; [exact D1|]|exact D3].
  intros y Ly. exact (proj2 (D2 y ltac:(lia))).
Qed.
Record Halfway (h : nat -> J) (M k : nat) : Prop := mkHalfway {
  hw_nginx : s_wire (ng (h k)) = CW.a_chk;                       (* nginx has written all of its answer *)
  hw_text : p_in (h_p (xb (h k))) = CW.a_first /\ fx_out unit (px (h k)) = CW.d_first;
  hw_read : DEED h M (TRDesync.Got up_line 0 (CW.h_len + 5) false) /\ forall y, y < CW.h_len + 5 -> TOOK h M up_line y (who DeltaFact.Back 0);
  hw_told : DEED h M (TRDesync.Put down_line 0 (length CW.d_first) TRDesync.Open_) }.

Lemma halfway_at h M k n l F : Wide h M -> k <= M -> ng (h k) = chk_over l F -> FW.Mix_shows (px (h k)) (p_one ++ e_now) CW.a_first HW.u_one CW.d_first [HW.u_one] 0 0 -> fx_tail unit (px (h k)) = TNow n -> p_out (h_p (xb (h k))) = [] -> half_way n -> Halfway h M k.
Proof.
  intros W L En V Et Eo (_ & Ek & Eu & _ & E1 & E2 & E3 & _). destruct (told_now h M k n W L Et Eo E2 E3 Ek E1) as (D1 & D2). rewrite Eu in D2.
  assert (Nt : n_t n = CW.d_first) by (pose proof (FW.mh_out _ _ _ _ _ _ _ _ V) as X; unfold fx_out, h_out in X; rewrite Et in X; cbn [tail_text] in X; rewrite Eo in X; exact X). rewrite Nt in D2.
  constructor; [rewrite En; reflexivity|exact (conj (FW.mh_in _ _ _ _ _ _ _ _ V) (FW.mh_out _ _ _ _ _ _ _ _ V))|exact D1|exact D2].
Qed.
Theorem chunks_whole : exists h k M, k <= M /\ Wide h M /\ Halfway h M k /\
  (p_in (h_p (xb (h M))) = CW.a_chk /\ fx_out unit (px (h M)) = CW.d_chk /\ DEED h M (TRDesync.Put down_line 0 (length CW.d_chk) TRDesync.Over)) /\ ~ TRUnits.Desync_u (DEED h M) (TOOK h M) (UNSENT h M).
Proof.
  destruct chunk_moments as (a & b & c & _ & n & l & F & R & A & B0 & _ & (N1 & V1 & T1 & O1 & Hw) & (N2 & V2 & T2 & W2) & _).
  destruct (hist_two a b c R A B0) as (h & k & M & L & _ & <- & <- & W). exists h, k, M. split; [exact L|]. split; [exact W|]. split; [exact (halfway_at _ _ _ _ _ _ W L N1 V1 T1 O1 Hw)|]. split; [|exact (no_desync h M W)].
  split; [exact (FW.mh_in _ _ _ _ _ _ _ _ V2)|]. split; [exact (FW.mh_out _ _ _ _ _ _ _ _ V2)|].
  assert (Eo : p_out (h_p (xb (h M))) = CW.d_chk) by (pose proof (FW.mh_out _ _ _ _ _ _ _ _ V2) as X; unfold fx_out, h_out in X; rewrite T2 in X; cbn [tail_text] in X; rewrite app_nil_r in X; exact X).
  assert (G0 : old (FACT h M) M (FGave DeltaFact.Front 0 0 0 CW.d_chk true)).
  { split; [exact (le_n M)|]. apply DeltaTable.tgave. unfold tab_m. rewrite T2. cbn [ext DeltaTable.r_l tail_items low jo_px tab_s]. rewrite W2, Eo. split; reflexivity. }
  pose proof (sent_f h M M DeltaFact.Front HFXOctets.ToClient (le_n M)) as S0. cbv iota beta in S0.
  assert (Ez : DeltaTable.r_z (TAB (h M)) DeltaFact.Front = CW.d_chk) by (unfold tab_m; rewrite T2; cbn [ext DeltaTable.r_z tail_text low jo_px tab_s]; rewrite Eo; apply app_nil_r).
  rewrite Ez in S0. apply deed; [|discriminate]. pose proof (D_gave _ _ _ _ _ _ _ _ _ G0 S0 ltac:(vm_compute; lia)) as D. rewrite Nat.min_id in D. unfold done_of in D. rewrite Nat.leb_refl in D. exact D.
Qed.
Theorem chunks_cut : exists h k M, k <= M /\ Wide h M /\ Halfway h M k /\
  (p_in (h_p (xb (h M))) = CW.a_chk /\ fx_out unit (px (h M)) = CW.d_first /\ DEED h M (TRDesync.Put down_line 0 (length CW.d_first) TRDesync.Cut)) /\ ~ TRUnits.Desync_u (DEED h M) (TOOK h M) (UNSENT h M).
Proof.
  destruct chunk_moments as (a & b & _ & c & n & l & F & R & A & _ & B0 & (N1 & V1 & T1 & O1 & Hw) & _ & (N2 & V2 & T2)).
  destruct (hist_two a b c R A B0) as (h & k & M & L & _ & <- & <- & W). exists h, k, M. split; [exact L|]. split; [exact W|]. split; [exact (halfway_at _ _ _ _ _ _ W L N1 V1 T1 O1 Hw)|]. split; [|exact (no_desync h M W)].
  split; [exact (FW.mh_in _ _ _ _ _ _ _ _ V2)|]. split; [exact (FW.mh_out _ _ _ _ _ _ _ _ V2)|].
  assert (Nt : n_t n = CW.d_first) by (pose proof (FW.mh_out _ _ _ _ _ _ _ _ V1) as X; unfold fx_out, h_out in X; rewrite T1 in X; cbn [tail_text] in X; rewrite O1 in X; exact X).
  assert (Eo : p_out (h_p (xb (h M))) = []) by (pose proof (f_equal (@length _) (FW.mh_out _ _ _ _ _ _ _ _ V2)) as X; unfold fx_out, h_out in X; rewrite T2 in X; cbn [tail_text stopped n_t] in X; rewrite Nt, length_app in X; destruct (p_out (h_p (xb (h M)))); [reflexivity|cbn [length] in X; lia]).
  destruct Hw as (_ & Ek & _ & _ & E1 & E2 & E3 & _). destruct (told_now h M M (stopped n) W (le_n _) T2 Eo E2 E3 Ek E1) as (_ & D). cbn [stopped n_t n_up] in D. rewrite Nt in D. exact D.
Qed.
