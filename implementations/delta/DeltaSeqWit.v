(** * IV1071 (file DeltaSeqWit): the wider domain is there, consecutive
      requests, one under way, and one given up

    HAProxy before nginx, both as in [DeltaSeqJoint], on one server
    connection.  The runs of [DeltaSeqWitHap] and [DeltaSeqWitNgx] together:

    - [three_moments]: one history of the domain [Swide].  At its first
      moment a chunked request is under way: the client has not written its
      end, HAProxy holds octets that are not sent, and nginx's handler has
      read a part of the body.  At the last moment that request and a second
      one, by length, were read whole by nginx on the same connection, each
      where HAProxy had begun it, and both were answered;
    - [told_new]: at the first moment, the reading in part inside the body is a
      fact that D2-B, as it was closed, did not tell;
    - [and_given_up]: from the first moment on, HAProxy can also end the
      stream.  It still sends what waits ([Cut] is not told yet), and then no
      more: [Cut] is told at the place where it stopped sending.  nginx never
      has a request;
    - [last_before]: in the domain of IV-XIV-D2-A a chunked request is the
      last thing on the server connection, so the first history is not in it.

    Two requests show that the domain is not empty.  The theorems of
    [DeltaSeqSafe] and [DeltaSeqAll] are for any finite number.  Runs of
    function models: no octet was sent to a real program.  No axiom. *)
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
From IVDelta Require Import DeltaFact DeltaFactTR DeltaLaid DeltaPend DeltaAnyStage DeltaSeqHap DeltaSeqNgx DeltaSeqJoint DeltaSeqTab DeltaSeqSafe DeltaSeqAll.
From IVDelta Require DeltaPendWit DeltaSeqWitHap DeltaSeqWitNgx DeltaChunkRun DeltaSeqBefore.
From DMJoint Require PartRead.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module HW := DeltaSeqWitHap.
Module NW := DeltaSeqWitNgx.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation top := IVHF.HapHFWitness.top.
Local Abbreviation kf := IVLife.HapServerWit.kf.
Local Abbreviation p_one := DeltaPendWit.p_one.
Local Abbreviation e_now := DeltaPendWit.e_now.
(** The client may write anything at any time. *)
Definition any_ (_ _ _ : bytes) : Prop := True.
Local Abbreviation SeqP := (seq_proxy unit top CM kf 1024 p_one).
Local Abbreviation ORG := (sq_origin (DMJoint.NgxReadsAs.ocd gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs)).
Local Abbreviation J := (Compose.joint SeqP ORG).
Local Abbreviation Run := (jo_run SeqP ORG any_ p_one).
Local Abbreviation Step := (jo_step SeqP ORG any_).
Local Abbreviation mk := (@Joint SeqP ORG).
Inductive JGoes (a : J) : J -> Prop := Jg0 : JGoes a a | JgS b c : JGoes a b -> Step b c -> JGoes a c.
Lemma jgoes_app a b c : JGoes a b -> JGoes b c -> JGoes a c. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.

(** ** Each role by itself, in the two together *)
Lemma front_of_more (a b c : bytes) : (exists y, b = a ++ y) -> starts b c -> starts a c.
Proof. intros (y & ->) (z & ->). exists (y ++ z). apply app_assoc_reverse. Qed.
Lemma go_px c x x' r o : HW.Goes x x' -> starts (c_had (h_c (hx_b unit x'))) c -> starts (p_in (h_p (hx_b unit x'))) (s_wire o) -> JGoes (mk c x r o) (mk c x' r o).
Proof.
  induction 1 as [|y z _ IH S D]; intros Hc Hu; [apply Jg0|]. pose proof (hx_onward unit top CM kf 1024 _ _ S) as On.
  eapply JgS; [apply IH; [exact (front_of_more _ _ _ (xo_had _ _ _ On) Hc)|exact (front_of_more _ _ _ (xo_in _ _ _ On) Hu)]|]. apply (JoProxy SeqP ORG any_ c y r o z (conj S D) Hc Hu).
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
Proof. induction 1 as [|b d _ IH S]; intros C; [apply Jg0|]. eapply JgS; [exact (IH (sq_less _ _ _ S C))|]. exact (JoOrigin SeqP ORG any_ c x r b d S C). Qed.
Lemma go_net c x r y o : starts (r ++ y) (h_sent unit (hx_b unit x)) -> JGoes (mk c x r o) (mk c x (r ++ y) o).
Proof. intros S. eapply JgS; [apply Jg0|]. exact (JoNet SeqP ORG any_ c x r o y S). Qed.
Lemma go_cl c x r y o : JGoes (mk c x r o) (mk (c ++ y) x r o).
Proof. eapply JgS; [apply Jg0|]. exact (JoClient SeqP ORG any_ c x r o y Logic.I). Qed.
Lemma cov s r : s_got s = zs r -> lost (s_octs s) = 0%Z -> covers_down s r.
Proof. intros E Lo. split; [exists []; rewrite app_nil_r, E; reflexivity|]. unfold read_to. rewrite E, Lo. unfold ReqLineStep.zs. rewrite length_map. lia. Qed.

(** ** Histories *)
Local Abbreviation Wide := (Swide unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs any_ p_one).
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

(** ** What SD 2.0 is told of such a history *)
Local Abbreviation FACT := (S_facts unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation DEED := (S_deeds unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation TOOK := (DeltaSeqSafe.S_took unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation UNSENT := (S_unsent unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one).
Local Abbreviation line := (DeltaFact.Back, HFXOctets.ToServer).
Local Abbreviation px j := (@jo_px SeqP ORG j).
Local Abbreviation ng j := (@jo_or SeqP ORG j).
Local Abbreviation srv j := (p_back (h_p (hx_b unit (px j)))).
Lemma cap_ok : (Z.of_nat 1024 <= 2147483647)%Z. Proof. lia. Qed.
Lemma first_fits : length p_one <= 1024. Proof. vm_compute. lia. Qed.
Local Ltac facts := first [eassumption|exact cm_ok|exact cm_quiet|exact cm_init|exact cm_reads|exact cm_marks|exact cap_ok|exact first_fits|exact NgxHFWitness.calls|exact (fun i X => X)|exact (fun x X => proj1 (NW.s_kept_ok x X))|exact (fun x X => proj2 (NW.s_kept_ok x X))|intros ? ->; exact NW.s_cop_ok].
Lemma no_desync h M : Wide h M -> ~ TRUnits.Desync_u (DEED h M) (TOOK h M) (UNSENT h M).
Proof. intros W. eapply seq_no_desync; [..|exact W]; facts. Qed.
Lemma whole_at h M n l : Wide h M -> nth_error (s_lives (ng (h M))) n = Some l -> let a := behind (hx_t unit (px (h M))) n in exists t, nth_error (hx_t unit (px (h M))) n = Some t /\
  DEED h M (TRDesync.Put line a (a + length t) TRDesync.Over) /\ DEED h M (TRDesync.Got line a (a + length t) true) /\ old (FACT h M) M (FTook DeltaFact.Back n a (a + length t)) /\ forall y, a <= y < a + length t -> TOOK h M line y (who DeltaFact.Back n).
Proof.
  intros W E a. edestruct seq_took as (t & Et & Lt & _ & _ & D1 & D2 & Be & Ty); [..|exact W|exact (le_n M)|exact E|]; try facts. exists t. split; [exact Et|]. split; [exact D1|]. split; [exact D2|]. split; [|exact Ty].
  assert (Ln : n < length (s_lives (ng (h M)))) by (apply nth_error_Some; congruence).
  pose proof (took_f unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one h M M DeltaFact.Back n (le_n M) Ln) as F.
  refine (eq_ind _ (fun z => old (FACT h M) M (FTook DeltaFact.Back n a z)) F _ Be).
Qed.

(** ** The history *)
(** nginx is inside a chunked body: it has taken 76 octets of the message, and
    the five octets of the first chunk. *)
Definition Inside (s : NgxSide.st) : Prop := PartRead.half s = Some (0, 76) /\ exists o c, s_cur s = Some o /\ o_hand o = true /\ o_left o = true /\ c_ph (o_c o) = PChunk c /\ BSC.k_out c = NW.five.
Record Under_way (h : nat -> J) (M k : nat) : Prop := mkUnderWay {
  uw_client : @jo_client SeqP ORG (h k) = p_one;                                     (* no end yet *)
  uw_waits : length (b_sent (srv (h k))) = 76 /\ length (b_put (srv (h k))) = 78;     (* octets wait in HAProxy *)
  uw_nginx : Inside (ng (h k)) /\ s_lives (ng (h k)) = [];
  uw_part : DEED h M (TRDesync.Got line 0 76 false) /\ forall y, y < 76 -> TOOK h M line y (who DeltaFact.Back 0);   (* read in part, inside the body *)
  uw_told : FACT h M k (Under (Pend DeltaFact.Back 0 0 78 false)) /\ DEED h M (TRDesync.Put line 0 76 TRDesync.Open_) }.
Record Both_done (h : nat -> J) (M : nat) : Prop := mkBothDone {
  bd_client : @jo_client SeqP ORG (h M) = (p_one ++ e_now) ++ HW.p_two;
  bd_texts : hx_t unit (px (h M)) = [HW.u_one; HW.u_two];
  bd_same : length (b_log (srv (h M))) = 2 /\ b_sent (srv (h M)) = HW.u_one ++ HW.u_two;   (* one connection, two streams *)
  bd_nginx : s_cur (ng (h M)) = None /\ NgxSide.s_shut (ng (h M)) = false /\ length (s_lives (ng (h M))) = 2 /\ s_wire (ng (h M)) = HW.a_one ++ HW.a_one;
  bd_out : h_out unit (hx_b unit (px (h M))) = HW.d_one ++ HW.d_one;
  bd_first : DEED h M (TRDesync.Put line 0 83 TRDesync.Over) /\ DEED h M (TRDesync.Got line 0 83 true) /\ old (FACT h M) M (FTook DeltaFact.Back 0 0 83);
  bd_second : DEED h M (TRDesync.Put line 83 118 TRDesync.Over) /\ DEED h M (TRDesync.Got line 83 118 true) /\ old (FACT h M) M (FTook DeltaFact.Back 1 83 118) /\ forall y, 83 <= y < 118 -> TOOK h M line y (who DeltaFact.Back 1) }.
Record Given_up (h : nat -> J) (M : nat) : Prop := mkGivenUp {
  gu_sent : b_sent (srv (h M)) = HW.u_part /\ dead (srv (h M)) = true;
  gu_none : s_lives (ng (h M)) = [] /\ hx_t unit (px (h M)) = [];
  gu_told : DEED h M (TRDesync.Put line 0 78 TRDesync.Cut) /\ FACT h M M (Under (Pend DeltaFact.Back 0 0 78 true)) }.

Lemma u_len : length HW.u_one = 83 /\ length HW.u_two = 35 /\ length HW.u_part = 78 /\ length HW.on_way = 76. Proof. vm_compute. auto. Qed.
Lemma HW_whole : HW.u_one = HW.on_way ++ skipn 76 HW.u_one. Proof. vm_compute. reflexivity. Qed.
Theorem the_moments : exists a b1 c d,
  Run a /\ JGoes a b1 /\ JGoes b1 c /\ JGoes b1 d /\
  (@jo_client SeqP ORG b1 = p_one /\ HW.Shows (px b1) p_one [] HW.u_part HW.on_way [] [] false /\ Inside (ng b1) /\ s_lives (ng b1) = []) /\
  (@jo_client SeqP ORG c = (p_one ++ e_now) ++ HW.p_two /\ HW.Shows (px c) ((p_one ++ e_now) ++ HW.p_two) (HW.a_one ++ HW.a_one) (HW.u_one ++ HW.u_two) (HW.u_one ++ HW.u_two) (HW.d_one ++ HW.d_one) [HW.u_one; HW.u_two] false /\ length (b_log (srv c)) = 2 /\
    s_cur (ng c) = None /\ NgxSide.s_shut (ng c) = false /\ length (s_lives (ng c)) = 2 /\ s_wire (ng c) = HW.a_one ++ HW.a_one) /\
  (HW.Shows (px d) p_one [] HW.u_part HW.u_part [] [] true /\ s_lives (ng d) = []).
Proof.
  destruct HW.two_ways as (x1 & x2 & x3 & x4 & y1 & y2 & (X1 & V1 & _) & X2 & V2 & X3 & V3 & X4 & V4 & (Lg & _) & Y1 & W1 & _ & Y2 & W2).
  destruct NW.part_read as (m0 & q & lh & tr & F & N1 & L1 & Ch & Sm & Mt). cbv zeta in N1. destruct (NW.one_served m0 q lh tr F L1 Ch Sm Mt) as (l & F1 & N2 & L2 & _). destruct (NW.two_served l F1 L2) as (l2 & F2 & N3 & L3 & _).
  set (nA := NW.n_one (NW.o_one m0 (PChunk NW.kc2) q lh tr true) NW.z_way NW.reads_ [] F) in *.
  set (nB := NW.one_over l F1) in *. set (nC := NW.two_over l l2 F2) in *.
  assert (CA : covers_down nA HW.on_way) by (apply cov; [vm_compute; reflexivity|exact L1]).
  assert (CB : covers_down nB (HW.on_way ++ skipn 76 HW.u_one)) by (apply cov; [vm_compute; reflexivity|exact L2]).
  assert (CC : covers_down nC ((HW.on_way ++ skipn 76 HW.u_one) ++ HW.u_two)) by (apply cov; [vm_compute; reflexivity|exact L3]).
  assert (St : forall a c : bytes, c = a -> starts a c) by (intros a c ->; exists []; symmetry; apply app_nil_r).
  assert (Sn : forall c : bytes, starts [] c) by (intros c; exists c; reflexivity).
  exists (mk p_one HW.start_ [] s0), (mk p_one x1 HW.on_way nA), (mk ((p_one ++ e_now) ++ HW.p_two) x4 ((HW.on_way ++ skipn 76 HW.u_one) ++ HW.u_two) nC), (mk p_one y2 HW.on_way nA).
  split; [apply JoInit; [reflexivity|reflexivity|apply St; reflexivity]|]. split; [|split; [|split]].
  - eapply jgoes_app; [apply (go_px p_one _ x1 [] s0 X1); [rewrite (HW.sh_had _ _ _ _ _ _ _ _ V1); apply St; reflexivity|rewrite (HW.sh_in _ _ _ _ _ _ _ _ V1); apply Sn]|].
    eapply jgoes_app; [apply (go_net p_one x1 [] HW.on_way); apply St; exact (HW.sh_sent _ _ _ _ _ _ _ _ V1)|]. exact (go_ng _ _ _ _ _ N1 CA).
  - eapply jgoes_app; [apply (go_cl _ _ _ e_now)|].
    eapply jgoes_app; [apply (go_px _ _ x2 _ _ X2); [rewrite (HW.sh_had _ _ _ _ _ _ _ _ V2); apply St; reflexivity|rewrite (HW.sh_in _ _ _ _ _ _ _ _ V2); apply Sn]|].
    eapply jgoes_app; [apply (go_net _ x2 _ (skipn 76 HW.u_one)); apply St; rewrite <- HW_whole; exact (HW.sh_sent _ _ _ _ _ _ _ _ V2)|].
    eapply jgoes_app; [exact (go_ng _ _ _ _ _ N2 CB)|]. eapply jgoes_app; [apply (go_cl _ _ _ HW.p_two)|].
    eapply jgoes_app; [apply (go_px _ _ x3 _ _ X3); [rewrite (HW.sh_had _ _ _ _ _ _ _ _ V3); apply St; reflexivity|rewrite (HW.sh_in _ _ _ _ _ _ _ _ V3); apply St; reflexivity]|].
    eapply jgoes_app; [apply (go_net _ x3 _ HW.u_two); apply St; rewrite <- HW_whole; exact (HW.sh_sent _ _ _ _ _ _ _ _ V3)|].
    eapply jgoes_app; [exact (go_ng _ _ _ _ _ N3 CC)|].
    apply (go_px _ _ x4 _ _ X4); [rewrite (HW.sh_had _ _ _ _ _ _ _ _ V4); apply St; reflexivity|rewrite (HW.sh_in _ _ _ _ _ _ _ _ V4); apply St; reflexivity].
  - eapply jgoes_app; [apply (go_px _ _ y1 _ _ Y1); [rewrite (HW.sh_had _ _ _ _ _ _ _ _ W1); apply St; reflexivity|rewrite (HW.sh_in _ _ _ _ _ _ _ _ W1); apply Sn]|].
    apply (go_px _ _ y2 _ _ Y2); [rewrite (HW.sh_had _ _ _ _ _ _ _ _ W2); apply St; reflexivity|rewrite (HW.sh_in _ _ _ _ _ _ _ _ W2); apply Sn].
  - split; [|split; [|split; [exact W2|reflexivity]]].
    + split; [reflexivity|]. split; [exact V1|]. split; [|reflexivity]. split; [vm_compute; reflexivity|]. do 2 eexists. repeat split; reflexivity.
    + split; [reflexivity|]. split; [exact V4|]. split; [exact Lg|]. repeat split; reflexivity.
Qed.
Lemma under_at h M k n x (d : bool) : Wide h M -> k <= M -> hx_t unit (px (h k)) = [] -> length (b_sent (srv (h k))) = x -> 0 < x -> length (b_put (srv (h k))) = n -> dead (srv (h k)) = d ->
  FACT h M k (Under (Pend DeltaFact.Back 0 0 n d)) /\ DEED h M (TRDesync.Put line 0 x (if d then TRDesync.Cut else TRDesync.Open_)).
Proof.
  intros W L Et Es Lx Ep Ed. edestruct seq_under as (U & P & _); [..|exact W|exact L| |]; try facts; [rewrite Et; cbn; lia|]. rewrite Et, ?Es, ?Ep, ?Ed in *. cbn [concat length] in *. rewrite Nat.sub_0_r in U. auto.
Qed.
Lemma inside_at h M k : Wide h M -> k <= M -> Inside (ng (h k)) -> s_lives (ng (h k)) = [] -> DEED h M (TRDesync.Got line 0 76 false) /\ forall y, y < 76 -> TOOK h M line y (who DeltaFact.Back 0).
Proof.
  intros W L (Eh & _) El. edestruct seq_half as (_ & D & T); [..|exact W|exact L|exact Eh|]; try facts. rewrite El in T. split; [exact D|]. intros y Ly. apply T. lia.
Qed.
Theorem three_moments : exists h k M, k <= M /\ Wide h M /\ Under_way h M k /\ Both_done h M /\ ~ TRUnits.Desync_u (DEED h M) (TOOK h M) (UNSENT h M).
Proof.
  destruct the_moments as (a & x & c & _ & R & A & C & _ & (P1 & P2 & P3 & P4) & (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7) & _). destruct u_len as (U1 & U2 & U3 & U4).
  destruct (hist_two a x c R A C) as (h & k & M & L & _ & Ek & EM & W). exists h, k, M. subst x c. split; [exact L|]. split; [exact W|]. split; [|split; [|exact (no_desync h M W)]].
  - pose proof (f_equal (@length _) (HW.sh_sent _ _ _ _ _ _ _ _ P2)) as Ls. pose proof (f_equal (@length _) (HW.sh_put _ _ _ _ _ _ _ _ P2)) as Lp. rewrite U4 in Ls. rewrite U3 in Lp.
    split; [exact P1|auto|auto|exact (inside_at h M k W L P3 P4)|]. exact (under_at h M k 78 76 false W L (HW.sh_t _ _ _ _ _ _ _ _ P2) Ls ltac:(lia) Lp (HW.sh_dead _ _ _ _ _ _ _ _ P2)).
  - pose proof (HW.sh_t _ _ _ _ _ _ _ _ Q2) as Et. destruct (s_lives (ng (h M))) as [|l [|l2 [|]]] eqn:El; try discriminate Q6.
    destruct (whole_at h M 0 l W ltac:(rewrite El; reflexivity)) as (t & E1 & D1 & D2 & D3 & _). destruct (whole_at h M 1 l2 W ltac:(rewrite El; reflexivity)) as (t2 & E2 & D4 & D5 & D6 & D7).
    rewrite Et in *. injection E1 as <-. injection E2 as <-. unfold behind in *. cbn [firstn concat] in *. rewrite ?app_nil_r, ?U1, ?U2 in *. cbn [length Nat.add] in *.
    split; [exact Q1|exact Et|exact (conj Q3 (HW.sh_sent _ _ _ _ _ _ _ _ Q2))|rewrite El; auto|exact (HW.sh_out _ _ _ _ _ _ _ _ Q2)|auto|auto].
Qed.
(** At the first moment D2-B told no reading in part; now there is one
    ([DeltaSeqBefore], IV-F39). *)
Theorem told_new : exists h k M, k <= M /\ Wide h M /\ DeltaSeqBefore.In_chunks unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one h M k 0 0 76 /\
  forall i a z, ~ DeltaSeqBefore.part_b unit top CM kf 1024 gHost (gCall 1001) (gDisp gT) gPrh gKeep NW.IRs NW.BRs NW.CRs [] NW.Exs p_one h M k DeltaFact.Back HFXOctets.ToServer i a z.
Proof.
  destruct three_moments as (h & k & M & L & W & U & _). exists h, k, M. split; [exact L|]. split; [exact W|]. destruct (uw_nginx _ _ _ U) as ((Eh & o & c & Eo & _ & _ & Ec & _) & El).
  split; [split; [split; [exact L|]; split; [reflexivity|]; split; [reflexivity|]; rewrite El; split; [reflexivity|exact Eh]|exists o, c; auto]|].
  intros i a z (_ & _ & _ & Pl & _). specialize (Pl o Eo). rewrite Ec in Pl. exact Pl.
Qed.
Theorem and_given_up : exists h k M, k <= M /\ Wide h M /\ Under_way h M k /\ Given_up h M /\ ~ TRUnits.Desync_u (DEED h M) (TOOK h M) (UNSENT h M).
Proof.
  destruct the_moments as (a & x & _ & d & R & A & _ & D & (P1 & P2 & P3 & P4) & _ & (Q1 & Q2)). destruct u_len as (U1 & U2 & U3 & U4).
  destruct (hist_two a x d R A D) as (h & k & M & L & _ & Ek & EM & W). exists h, k, M. subst x d. split; [exact L|]. split; [exact W|]. split; [|split; [|exact (no_desync h M W)]].
  - pose proof (f_equal (@length _) (HW.sh_sent _ _ _ _ _ _ _ _ P2)) as Ls. pose proof (f_equal (@length _) (HW.sh_put _ _ _ _ _ _ _ _ P2)) as Lp. rewrite U4 in Ls. rewrite U3 in Lp.
    split; [exact P1|auto|auto|exact (inside_at h M k W L P3 P4)|]. exact (under_at h M k 78 76 false W L (HW.sh_t _ _ _ _ _ _ _ _ P2) Ls ltac:(lia) Lp (HW.sh_dead _ _ _ _ _ _ _ _ P2)).
  - pose proof (HW.sh_t _ _ _ _ _ _ _ _ Q1) as Et. pose proof (HW.sh_sent _ _ _ _ _ _ _ _ Q1) as Es. pose proof (HW.sh_dead _ _ _ _ _ _ _ _ Q1) as Ed. pose proof (f_equal (@length _) Es) as Ls. pose proof (f_equal (@length _) (HW.sh_put _ _ _ _ _ _ _ _ Q1)) as Lp. rewrite U3 in Ls, Lp.
    destruct (under_at h M M 78 78 true W (le_n M) Et Ls ltac:(lia) Lp Ed) as (F1 & F2). split; [exact (conj Es Ed)|exact (conj Q2 Et)|exact (conj F2 F1)].
Qed.


(** ** In the domain of before a chunked request is the last *)
Theorem last_before K Kq C kf0 cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp p x c :
  DeltaChunkRun.cstp K Kq C kf0 cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp (DeltaChunkRun.C_ch K p x) c -> exists p' x', c = DeltaChunkRun.C_ch K p' x'.
Proof. intros S. inversion S; subst; eauto. Qed.
