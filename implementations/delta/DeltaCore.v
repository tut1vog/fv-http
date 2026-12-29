(** * IV1003, IV1005, IV1006, IV1008 (file DeltaCore): facts that lie in order
      satisfy the core of SD 2.0

    For any facts with [DeltaLaid.Laid]:
    - [core_of]: the five clauses of [TRCommon.Core].  Two of them are not
      earned here: [k_stray] holds because no response without a request is
      ever registered (each has one, [DeltaNoDesync.deeds_octet]), and
      [k_out] because no message of the domain leaves HTTP;
    - [backed_of]: [TRTwice.Backed], the eleven duties of the deeds;
    - [Took_], [Unsent_]: which octets a reader took and for which exchange;
      which octets no message of the sender has.  [sourced_iv]: no octet is
      both; [come_sourced]: nor is any octet that came, taken or not;
    - [core_units]: the core with these two added.

    No clause is a premise.  No axiom. *)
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

From IVDelta Require Import DeltaPast DeltaShut DeltaSide DeltaSent.
From IVLife Require Import RplyPart RplyStream.
From FvHttp Require Import HXWrite HXReply HXPledge HXGrow HXGrowFact HXGrowFrame.
From IVDelta Require Import DeltaOpen DeltaGrow DeltaFlow DeltaFlowOn.
From IVDelta Require Import DeltaJoint DeltaFlowJoint.
From IVDelta Require Import DeltaFact.
From FvHttp Require HFExpect.
From IVDelta Require Import DeltaLaid DeltaFactTR.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.

Local Abbreviation tfact := (@TRCommon.fact xid line).
Local Abbreviation tdeed := (TRDesync.deed line).
Local Abbreviation req c := ((c, ToServer) : line).
Local Abbreviation rsp c := ((c, ToClient) : line).

Section OF.
Variables (F : nat -> ifact -> Prop) (M : nat).
Hypothesis L : Laid F M.
Local Abbreviation Sd := (Said F).
Local Abbreviation Dd := (Did F).
(** All octets before [e] were sent; the server closed before that. *)
Definition Whole_at (b : conn) (e : nat) : Prop := exists k z, F k (FSent b ToClient z) /\ e <= length z.
Definition Cut_at (b : conn) (e : nat) : Prop := exists k z, F k (FShut b) /\ F k (FSent b ToClient z) /\ length z < e.
Lemma cut_whole b e : Whole_at b e -> Cut_at b e -> False.
Proof. intros (k & z & Z & Lz) (k' & z' & Sh & Z' & Lz'). pose proof (ld_shut _ _ L _ _ _ _ _ Sh Z' Z). lia. Qed.
(** Every claim is about a request that was sent, a response that was
    generated to its end, or one that is under way. *)
Inductive About (c : TRCommon.claim) : Prop :=
| A_ask k b i a n : F k (FPut b i a n) -> TRCommon.c_line c = req b -> TRCommon.c_from c = a -> TRCommon.c_to c <= a + n -> TRCommon.c_last c = true ->
    (forall x, TRCommon.c_who c = Some x -> x = who b i) -> (TRCommon.c_ext c = TRCommon.Whole -> TRCommon.c_to c = a + n) -> TRCommon.c_ext c <> TRCommon.Broken -> About c
| A_rsp k b p i a t fin : F k (FGave b p i a t fin) -> TRCommon.c_line c = rsp b -> TRCommon.c_from c = a -> TRCommon.c_to c <= a + length t -> TRCommon.c_last c = fin ->
    TRCommon.c_who c = Some (who b i) -> (TRCommon.c_ext c = TRCommon.Whole -> TRCommon.c_to c = a + length t /\ Whole_at b (a + length t)) -> (TRCommon.c_ext c = TRCommon.Broken -> Cut_at b (a + length t)) -> About c
| A_way k g : F k (FGoing g) -> TRCommon.c_line c = rsp Front -> TRCommon.c_from c = go_at g -> TRCommon.c_to c <= go_at g + length (go_text g) -> TRCommon.c_last c = go_fin g ->
    TRCommon.c_who c = Some (who Front (go_no g)) -> TRCommon.c_ext c <> TRCommon.Whole -> (TRCommon.c_ext c = TRCommon.Broken -> go_up g = true) -> About c.
Lemma ext_sent z s : (said_ext z s false = TRCommon.Whole -> Nat.min z s = z /\ z <= s) /\ said_ext z s false <> TRCommon.Broken.
Proof. unfold said_ext. destruct (z <=? s) eqn:E; [apply Nat.leb_le in E; split; [lia|discriminate]|split; discriminate]. Qed.
Lemma says_about c : Sd (TRCommon.Says c) -> About c.
Proof.
  intros S. remember (TRCommon.Says c) as x eqn:Ex. destruct S; try discriminate Ex; injection Ex as <-.
  - destruct (ext_sent (a + n) (length z)) as (E1 & E2). eapply A_ask; cbn; eauto; [lia|congruence|intros Q; exact (proj1 (E1 Q))].
  - destruct (ld_took _ _ L _ _ _ _ _ H) as (La & P & _). eapply A_ask; cbn; eauto; try lia; discriminate.
  - destruct (ext_sent (a + length t) (length z)) as (E1 & E2). eapply A_rsp; cbn; eauto; [lia| |intros Q; contradiction]. intros Q. destruct (E1 Q) as (E3 & E4). split; [exact E3|]. exists k, z. auto.
  - eapply A_rsp; cbn; eauto; [lia|discriminate|]. intros _. exists k, z. auto.
  - eapply A_way; cbn; eauto; [lia|destruct (go_up g); discriminate|destruct (go_up g); [reflexivity|discriminate]].
  - destruct (ld_read _ _ L _ _ _ _ _ _ _ H) as (t & G & ->). eapply A_rsp; cbn; eauto; [|discriminate]. intros _. split; [reflexivity|]. destruct (ld_come _ _ L) as (zf & zb & Sf & Sb & Cf & Cb & _).
    match goal with |- Whole_at ?b _ => destruct b end; [exists M, zf; split; [exact Sf|exact (Cf _ _ _ _ _ _ H)]|exists M, zb; split; [exact Sb|exact (Cb _ _ _ _ _ _ H)]].
  - destruct (ld_framed _ _ L _ _ _ _ _ _ _ H) as (_ & t & G & Ln). eapply A_rsp; cbn; eauto; [lia|discriminate|discriminate].
Qed.
Ltac fin_ := match goal with H : _ /\ Whole_at ?b ?e, K : Cut_at ?b ?e |- _ => exact (cut_whole b e (proj2 H) K) | H : _ /\ Whole_at _ _ |- _ => destruct H as (H & _); lia end.
Ltac wrap := repeat split; intros; try (let Q := fresh in intros Q); repeat match goal with H : TRCommon.c_ext ?c = _, E : TRCommon.c_ext ?c = _ -> _ |- _ => specialize (E H) end; try contradiction; try congruence; try lia; try fin_.
(** *** One message at one place, and one account of it *)
Theorem line_iv : forall c d, Sd (TRCommon.Says c) -> Sd (TRCommon.Says d) -> TRCommon.Meet c d -> TRCommon.Agree c d.
Proof.
  intros c d C D (El & Mt). apply says_about in C, D. unfold TRCommon.Agree, TRCommon.Within.
  destruct C as [k b i a n P L1 F1 T1 K1 W1 E1 B1|k b p i a t fin P L1 F1 T1 K1 W1 E1 B1|k g P L1 F1 T1 K1 W1 E1 B1];
  destruct D as [k' b' i' a' n' P' L2 F2 T2 K2 W2 E2 B2|k' b' p' i' a' t' fin' P' L2 F2 T2 K2 W2 E2 B2|k' g' P' L2 F2 T2 K2 W2 E2 B2];
  rewrite L1, L2 in El; try discriminate El.
  - injection El as <-. destruct (ld_ask _ _ L _ _ _ _ _ _ _ _ _ P P') as (_ & [(<- & <- & <-)|[]]); [|lia..]. split; [intros x y X Y; rewrite (W1 _ X), (W2 _ Y); reflexivity|]. wrap.
  - injection El as <-. destruct (ld_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ P P') as (_ & [(<- & <- & <- & <- & <-)|[]]); [|lia..]. split; [intros x y X Y; congruence|]. wrap.
  - injection El as ->. destruct (ld_way _ _ L _ _ _ _ _ _ _ _ P' P) as (_ & [(-> & -> & -> & -> & Ln & Up)|[]]); [|lia..]. split; [intros x y X Y; congruence|]. wrap.
  - injection El as <-. destruct (ld_way _ _ L _ _ _ _ _ _ _ _ P P') as (_ & [(-> & -> & -> & -> & Ln & Up)|[]]); [|lia..]. split; [intros x y X Y; congruence|]. wrap.
  - destruct (ld_ways _ _ L _ _ _ _ P P') as (_ & [(E3 & E4 & E5 & E6)|[]]); [|lia..]. split; [intros x y X Y; congruence|]. wrap.
Qed.
(** *** Which request stands where *)
Lemma put_at b k k' i a n i' a' n' : F k (FPut b i a n) -> F k' (FPut b i' a' n') -> a = a' -> i = i' /\ n = n'.
Proof. intros P P' ->. destruct (ld_ask _ _ L _ _ _ _ _ _ _ _ _ P P') as (N & [(A & _ & B)|O]); [auto|]. destruct (ld_ask _ _ L _ _ _ _ _ _ _ _ _ P' P) as (N' & _). destruct O; lia. Qed.
Lemma stands_put b i k i' a n : Stands F b i a -> F k (FPut b i' a n) -> i' = i.
Proof.
  intros [(-> & ->)|(k0 & j & a0 & -> & T)] P.
  - destruct i' as [|i']; [reflexivity|exfalso]. destruct (ld_low _ _ L _ _ _ 0 _ _ P ltac:(lia)) as (a' & n' & P0). pose proof (ld_first _ _ L _ _ _ _ P0) as ->. destruct (ld_ask _ _ L _ _ _ _ _ _ _ _ _ P0 P) as (N & [(Q & _)|[]]); lia.
  - destruct (ld_took _ _ L _ _ _ _ _ T) as (La & Pj & _). destruct (ld_ask _ _ L _ _ _ _ _ _ _ _ _ Pj P) as (_ & [(_ & Q & _)|[(Lt & _)|(_ & Q)]]); [lia| |lia].
    destruct (Nat.eq_dec i' (S j)) as [->|N]; [reflexivity|exfalso]. destruct (ld_low _ _ L _ _ _ (S j) _ _ P ltac:(lia)) as (a' & n' & Ps). pose proof (ld_next _ _ L _ _ _ _ _ _ _ _ T Ps) as ->. destruct (ld_ask _ _ L _ _ _ _ _ _ _ _ _ Ps P) as (N' & [(Q & _)|[]]); lia.
Qed.
Lemma stands_one b i a a' : Stands F b i a -> Stands F b i a' -> a = a'.
Proof.
  intros [(-> & ->)|(k0 & j & a0 & -> & T)] [(E & ->)|(k1 & j' & a1 & E & T')]; try discriminate E; [reflexivity|]. injection E as <-. destruct (ld_took _ _ L _ _ _ _ _ T) as (La & P & _). destruct (ld_took _ _ L _ _ _ _ _ T') as (La' & P' & _).
  destruct (ld_ask _ _ L _ _ _ _ _ _ _ _ _ P P') as (_ & [(_ & Q & R)|[]]); lia.
Qed.
(** The response that begins at a place, whether it is whole or under way. *)
Inductive Reply (b : conn) (p i a : nat) (fin : bool) : Prop :=
| R_whole k t : F k (FGave b p i a t fin) -> Reply b p i a fin
| R_way k g : b = Front -> F k (FGoing g) -> p = go_nth g -> i = go_no g -> a = go_at g -> fin = go_fin g -> Reply b p i a fin.
Lemma reply_one b p i a fin p' i' a' fin' : Reply b p i a fin -> Reply b p' i' a' fin' -> a = a' \/ p = p' -> p = p' /\ i = i' /\ a = a' /\ fin = fin'.
Proof.
  intros [k t G|k g -> G -> -> -> ->] [k' t' G'|k' g' E' G' -> -> -> ->] Q.
  - destruct (ld_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ G G') as (N & [(-> & -> & -> & _ & ->)|O]); [auto|]. destruct (ld_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ G' G) as (N' & _). destruct O; lia.
  - subst b. destruct (ld_way _ _ L _ _ _ _ _ _ _ _ G' G) as (N & [(-> & -> & -> & -> & _)|O]); [auto|]. destruct (ld_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ G G) as (N' & _). destruct O; lia.
  - destruct (ld_way _ _ L _ _ _ _ _ _ _ _ G G') as (N & [(-> & -> & -> & -> & _)|O]); [auto|]. destruct (ld_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ G' G') as (N' & _). destruct O; lia.
  - destruct (ld_ways _ _ L _ _ _ _ G G') as (N & [(-> & -> & -> & ->)|O]); [auto|]. destruct (ld_ways _ _ L _ _ _ _ G' G) as (N' & _). destruct O; lia.
Qed.
Lemma answers_reply m q : Sd (TRCommon.Answers m q) -> exists b p i a fin s, m = (rsp b, a) /\ q = (req b, s) /\ Reply b p i a fin /\ Stands F b i s.
Proof.
  intros S. remember (TRCommon.Answers m q) as x eqn:Ex. destruct S; try discriminate Ex; injection Ex as <- <-.
  - exists c, p, i, a, fin, q0. repeat split; auto. eapply R_whole. eassumption.
  - exists Front, (go_nth g), (go_no g), (go_at g), (go_fin g), q0. repeat split; auto. eapply R_way; eauto.
Qed.
Lemma says_reply c b : Sd (TRCommon.Says c) -> TRCommon.c_line c = rsp b -> exists p i fin, Reply b p i (TRCommon.c_from c) fin /\ TRCommon.c_who c = Some (who b i).
Proof.
  intros S E. apply says_about in S. destruct S as [k b' i a n P L1|k b' p i a t fin P L1 F1 T1 K1 W1|k g P L1 F1 T1 K1 W1]; rewrite L1 in E; [discriminate E| |]; injection E as <-; rewrite F1.
  - exists p, i, fin. split; [eapply R_whole; eassumption|exact W1].
  - exists (go_nth g), (go_no g), (go_fin g). split; [eapply R_way; eauto|exact W1].
Qed.
(** *** Who gives a response to a request, and who asked it, name one exchange *)
Theorem answer_iv : forall m q c d x y, Sd (TRCommon.Answers m q) -> Sd (TRCommon.Says c) -> Sd (TRCommon.Says d) -> TRCommon.c_at c = m -> TRCommon.c_at d = q -> TRCommon.Some_unit c -> TRCommon.Some_unit d ->
  TRCommon.c_who c = Some x -> TRCommon.c_who d = Some y -> x = y.
Proof.
  intros m q c d x y A C D Ec Ed _ _ Wc Wd. destruct (answers_reply _ _ A) as (b & p & i & a & fin & s & -> & -> & R & St). unfold TRCommon.c_at in Ec, Ed. injection Ec as Lc Fc. injection Ed as Ld Fd.
  destruct (says_reply c b C Lc) as (p' & i' & fin' & R' & W). rewrite Fc in R'. destruct (reply_one _ _ _ _ _ _ _ _ _ R R' (or_introl eq_refl)) as (_ & <- & _). apply says_about in D.
  destruct D as [k b' i1 a1 n P L1 F1 _ _ W1|k b' p1 i1 a1 t fin1 P L1|k g P L1]; rewrite L1 in Ld; try discriminate Ld. injection Ld as ->. rewrite Fd in F1. subst a1. pose proof (stands_put _ _ _ _ _ _ St P) as ->. rewrite (W1 _ Wd). congruence.
Qed.
(** *** Across HAProxy *)
Lemma relays_reply m r b a : Sd (TRCommon.Relays m r) -> m = (rsp b, a) -> exists i j p a' m0 fin fin' k, b = Front /\ r = (rsp Back, a') /\ Reply Front p i a fin /\ Reply Back m0 j a' fin' /\ F k (FFwd i j).
Proof.
  intros S E. remember (TRCommon.Relays m r) as x eqn:Ex. destruct S; try discriminate Ex; injection Ex as <- <-; try discriminate E.
  - injection E as <- <-. destruct (ld_from _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H0 H1) as (k0 & W). exists i, j, p, a', m0, fin, fin', k0. repeat split; auto; eapply R_whole; eassumption.
  - injection E as <- <-. destruct (ld_from_way _ _ L _ _ _ _ _ _ _ _ _ _ _ H H0 H1) as (k0 & W). exists (go_no g), j, (go_nth g), a', m0, (go_fin g), fin', k0. repeat split; auto; [eapply R_way; eauto|eapply R_whole; eassumption].
Qed.
Lemma relays_ask m r a : Sd (TRCommon.Relays m r) -> m = (req Back, a) -> exists k k' i j n q, r = (req Front, q) /\ F k (FFwd i j) /\ F k' (FPut Back j a n) /\ Stands F Front i q.
Proof. intros S E. remember (TRCommon.Relays m r) as x eqn:Ex. destruct S; try discriminate Ex; injection Ex as <- <-; try discriminate E. injection E as ->. exists k, k', i, j, n, q. auto. Qed.
Lemma no_stray r : ~ Sd (TRCommon.Stray r). Proof. intros S. inversion S. Qed.
Lemma no_own r : ~ Sd (TRCommon.Own r). Proof. intros S. inversion S. Qed.
Lemma exits_no m b : Sd (TRCommon.Exits m b) -> b = false. Proof. intros S. inversion S; reflexivity. Qed.
Theorem cross_iv : forall m q r, Sd (TRCommon.Answers m q) -> Sd (TRCommon.Relays m r) -> ~ Sd (TRCommon.Stray r) /\ forall q', Sd (TRCommon.Answers r q') -> ~ Sd (TRCommon.Own q') /\ forall q0, Sd (TRCommon.Relays q' q0) -> q0 = q.
Proof.
  intros m q r A Rl. split; [apply no_stray|]. intros q' A'. split; [apply no_own|]. intros q0 Rq.
  destruct (answers_reply _ _ A) as (b & p & i & a & fin & s & -> & -> & R & St). destruct (relays_reply _ _ _ _ Rl eq_refl) as (i1 & j & p1 & a1 & m0 & fin1 & fin' & k & -> & -> & R1 & R2 & W).
  destruct (reply_one _ _ _ _ _ _ _ _ _ R R1 (or_introl eq_refl)) as (_ & <- & _). destruct (answers_reply _ _ A') as (b & p2 & j2 & a2 & fin2 & s2 & E & -> & R' & St'). injection E as <- <-.
  destruct (reply_one _ _ _ _ _ _ _ _ _ R2 R' (or_introl eq_refl)) as (_ & <- & _). destruct (relays_ask _ _ _ Rq eq_refl) as (k1 & k2 & i3 & j3 & n & q3 & -> & W' & P & St3).
  pose proof (stands_put _ _ _ _ _ _ St' P) as ->. pose proof (ld_fwd _ _ L _ _ _ _ _ W W') as <-. rewrite (stands_one _ _ _ _ St St3). reflexivity.
Qed.
Theorem core_of : TRCommon.Core Sd.
Proof.
  constructor; [exact line_iv|exact answer_iv|exact cross_iv| |].
  - intros m c S. destruct (no_stray _ S).
  - intros m b b' H1 H2. rewrite (exits_no _ _ H1), (exits_no _ _ H2). reflexivity.
Qed.

(** ** IV-O440: the deeds are backed by the facts *)
Lemma min_gt a n z : 0 < n -> a < z -> a < Nat.min (a + n) z. Proof. lia. Qed.
Lemma used_gave l x n : Dd (TRDesync.Used (l, x) n) -> exists b p i a t fin z, l = rsp b /\ F M (FGave b p i a t fin) /\ F M (FSent b ToClient z) /\ a <= x < a + length t /\ x < length z /\ n = who b i.
Proof.
  intros U. destruct (ld_come _ _ L) as (zf & zb & Sf & Sb & Cf & Cb & Cn). remember (TRDesync.Used (l, x) n) as y eqn:Ey. destruct U; try discriminate Ey; injection Ey as <- <- <-.
  - destruct (ld_read _ _ L _ _ _ _ _ _ _ H) as (t & G & Q). apply (ld_stays _ _ L) in G. destruct c.
    + specialize (Cf _ _ _ _ _ _ H). exists Front, p, i, a, t, fin, zf. repeat split; auto; lia.
    + specialize (Cb _ _ _ _ _ _ H). exists Back, p, i, a, t, fin, zb. repeat split; auto; lia.
  - specialize (Cn _ _ _ _ _ _ _ H). destruct (ld_framed _ _ L _ _ _ _ _ _ _ H) as (_ & t & G & Ln). apply (ld_stays _ _ L) in G. exists Back, m, j, a, t, true, zb. repeat split; auto; lia.
Qed.
Lemma made_reply b a q : Dd (TRDesync.Made_at (rsp b, a) q) -> exists p i fin, Reply b p i a fin.
Proof. intros S. remember (TRDesync.Made_at (rsp b, a) q) as x eqn:Ex. destruct S; try discriminate Ex; injection Ex as <- <-; subst; [exists p, i, fin; eapply R_whole; eassumption|exists (go_nth g), (go_no g), (go_fin g); eapply R_way; eauto]. Qed.
(** No message begins within another. *)
Lemma reply_there b p i a fin k p' i' a' t' fin' : Reply b p i a fin -> F k (FGave b p' i' a' t' fin') -> a' <= a < a' + length t' -> a' = a.
Proof.
  intros [k0 t G|k0 g -> G -> -> -> ->] G' Q.
  - destruct (ld_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ G G') as (N & [(_ & _ & E & _)|[]]); [auto|lia..].
  - destruct (ld_way _ _ L _ _ _ _ _ _ _ _ G G') as (N & [(_ & _ & E & _)|[]]); [auto|lia..].
Qed.
Lemma done_ext z s : (done_of z s false = TRDesync.Over -> said_ext z s false = TRCommon.Whole) /\ done_of z s false <> TRDesync.Cut.
Proof. unfold done_of, said_ext. destruct (z <=? s); split; intros; try discriminate; reflexivity. Qed.
Theorem backed_of : TRTwice.Backed Sd Dd.
Proof.
  constructor.
  - intros l a z e D. remember (TRDesync.Put l a z e) as y eqn:Ey. destruct D; try discriminate Ey; injection Ey as <- <- <- <-.
    + destruct (done_ext (a0 + n) (length z0)) as (E1 & E2). eexists. split; [eapply S_put; eassumption|]. cbn. repeat split; auto. intros Q. contradiction.
    + destruct (done_ext (a0 + length t) (length z0)) as (E1 & E2). eexists. split; [eapply S_gave; eassumption|]. cbn. repeat split; auto. intros Q. contradiction.
    + eexists. split; [eapply S_cut; eassumption|]. cbn. repeat split. discriminate.
    + eexists. split; [eapply S_going; eassumption|]. cbn. repeat split; destruct (go_up g); intros Q; first [discriminate Q|reflexivity].
  - intros l a z v D. remember (TRDesync.Got l a z v) as y eqn:Ey. destruct D; try discriminate Ey; injection Ey as <- <- <- <-.
    + destruct (ld_took _ _ L _ _ _ _ _ H) as (La & _). eexists. split; [eapply S_took; eassumption|]. cbn. auto 8.
    + destruct (ld_read _ _ L _ _ _ _ _ _ _ H) as (t & G & ->). destruct (ld_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ G G) as (N & _). eexists. split; [eapply S_read; eassumption|]. cbn. repeat split; auto; lia.
    + destruct (ld_framed _ _ L _ _ _ _ _ _ _ H) as (Ll & _). eexists. split; [eapply S_reads; eassumption|]. cbn. repeat split; first [discriminate|lia].
  - intros r m x D. remember (TRDesync.Then_ r m x) as y eqn:Ey. destruct D; try discriminate Ey; injection Ey as <- <- <-.
    + destruct (ld_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ H H) as (N & _). split; [|discriminate]. eexists. split; [eapply S_gave; eassumption|]. split; [reflexivity|]. split; [exact (min_gt _ _ _ N H1)|reflexivity].
    + destruct (ld_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ H H) as (N & _). split; [|intros _; eapply S_over; eassumption]. eexists. split; [eapply S_gave; eassumption|]. split; [reflexivity|]. split; [exact (min_gt _ _ _ N H1)|reflexivity].
    + destruct (ld_read _ _ L _ _ _ _ _ _ _ H) as (t & G & ->). destruct (ld_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ G G) as (N & _). split; [|discriminate]. eexists. split; [eapply S_read; eassumption|]. split; [reflexivity|]. split; [unfold TRCommon.Some_unit; cbn; lia|reflexivity].
    + destruct (ld_read _ _ L _ _ _ _ _ _ _ H) as (t & G & Q). destruct (ld_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ G G) as (N & _). split; [|intros _; eapply S_over_read; eassumption]. eexists. split; [eapply S_read; eassumption|]. split; [reflexivity|]. split; [unfold TRCommon.Some_unit; cbn; lia|reflexivity].
  - intros q n D. remember (TRDesync.Asked q n) as y eqn:Ey. destruct D; try discriminate Ey; injection Ey as <- <-. destruct (ld_out _ _ L _ _ _ _ _ H) as (z & Z & La). destruct (ld_ask _ _ L _ _ _ _ _ _ _ _ _ H H) as (N & _).
    eexists. split; [eapply S_put; eassumption|]. split; [reflexivity|]. split; [exact (min_gt _ _ _ N La)|reflexivity].
  - intros m q D. remember (TRDesync.Made_at m q) as y eqn:Ey. destruct D; try discriminate Ey; injection Ey as <- <-; [eapply S_answer|eapply S_answer_on]; eassumption.
  - intros m D. inversion D.
  - intros l p n D. remember (TRDesync.Used (l, p) n) as y eqn:Ey. destruct D; try discriminate Ey; injection Ey as <- <- <-.
    + eexists. split; [eapply S_read; eassumption|]. cbn. auto.
    + eexists. split; [eapply S_reads; eassumption|]. cbn. auto.
  - intros m r q D. remember (TRDesync.Passed m r q) as y eqn:Ey. destruct D; try discriminate Ey; injection Ey as <- <- <-; (split; [first [eapply S_answer; eassumption|eapply S_answer_on; eassumption]|first [eapply S_relay; eassumption|eapply S_relay_on; eassumption]]).
  - intros q' q D. remember (TRDesync.Behalf q' q) as y eqn:Ey. destruct D; try discriminate Ey; injection Ey as <- <-. eapply S_fwd; eassumption.
  - intros q D. inversion D.
  - intros l a q n Dm Du. destruct (used_gave _ _ _ Du) as (b & p & i & a0 & t & fin & z & -> & G & Z & (La & Lt) & Lz & _).
    assert (Q : a0 = a).
    { destruct (made_reply _ _ _ Dm) as (p' & i' & fin' & R). exact (reply_there _ _ _ _ _ _ _ _ _ _ _ R G (conj La Lt)). }
    subst a0. exists (Nat.min (a + length t) (length z)). eexists. split; [eapply D_gave; try eassumption; lia|lia].
Qed.
(** ** What is taken, and what no one sent (SD2-F54)

    [Took_IV]: the octet [x] of a line was read as a part of the message of
    exchange [n]: by a client in a response that it read whole; by HAProxy
    also in one that it passes on; by a server in a request that it read
    whole.  [Unsent_IV]: the octet is in no message that the sender put on
    the line.  They are of the implementation's facts, not of the core. *)
Inductive Took_ : line -> nat -> xid -> Prop :=
| T_read k c p i a e fin x : F k (FRead c p i a e fin) -> a <= x < e -> Took_ (rsp c) x (who c i)
| T_pass k m j a l b n x : F k (FFramed m j a l b n) -> a <= x < a + l + n -> Took_ (rsp Back) x (who Back j)
| T_took k c i a e x : F k (FTook c i a e) -> a <= x < e -> Took_ (req c) x (who c i).
Definition Unsent_ (l : line) (x : nat) : Prop := TRHistMade.Nowhere Dd l x.
Lemma took_used l x n : Took_ l x n -> Dd (TRDesync.Used (l, x) n) \/ exists k c i a e, l = req c /\ n = who c i /\ F k (FTook c i a e) /\ a <= x < e.
Proof. intros T. destruct T; [left; eapply D_used; eassumption|left; eapply D_uses; eassumption|right; eauto 10]. Qed.
(** An octet is taken for one exchange. *)
Lemma took_one l x n n' : Took_ l x n -> Took_ l x n' -> n = n'.
Proof.
  intros T T'. destruct (took_used _ _ _ T) as [U|(k & c & i & a & e & El & -> & H & R)], (took_used _ _ _ T') as [U'|(k' & c' & i' & a' & e' & El' & -> & H' & R')].
  - destruct (used_gave _ _ _ U) as (b & p & i & a & t & fin & z & El & G & _ & R & _ & ->), (used_gave _ _ _ U') as (b' & p' & i' & a' & t' & fin' & z' & El' & G' & _ & R' & _ & ->). rewrite El in El'. injection El' as <-.
    destruct (ld_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ G G') as (_ & [(_ & -> & _)|[]]); [reflexivity|lia..].
  - destruct (used_gave _ _ _ U) as (b & p & i & a & t & fin & z & El & _). rewrite El in El'. discriminate El'.
  - destruct (used_gave _ _ _ U') as (b & p & i' & a' & t & fin & z & El' & _). rewrite El in El'. discriminate El'.
  - rewrite El in El'. injection El' as <-. destruct (ld_took _ _ L _ _ _ _ _ H) as (_ & P & _), (ld_took _ _ L _ _ _ _ _ H') as (_ & P' & _). destruct (ld_ask _ _ L _ _ _ _ _ _ _ _ _ P P') as (_ & [(-> & _)|[]]); [reflexivity|lia..].
Qed.
(** No octet is taken that its peer has in no message. *)
Theorem sourced_iv l x n : Took_ l x n -> ~ Unsent_ l x.
Proof.
  intros T N. destruct (took_used _ _ _ T) as [U|(k & c & i & a & e & -> & -> & H & R)].
  - destruct (used_gave _ _ _ U) as (b & p & i & a & t & fin & z & -> & G & Z & R & Lz & _). eapply N; [eapply D_gave; [exact G|exact Z|lia]|lia].
  - destruct (ld_took _ _ L _ _ _ _ _ H) as (La & P & (z & Z & Lz)). eapply N; [eapply D_put; [exact P|exact Z]|lia].
Qed.
(** The same for each octet that has come, whatever became of it: also for
    one of a message that is not read to its end. *)
Theorem come_sourced k c w z x : F k (FCame c w z) -> x < length z -> ~ Unsent_ (c, w) x.
Proof.
  intros H Lx N. destruct (ld_all _ _ L _ _ _ _ H) as (z' & Z & Lz & A). specialize (A x ltac:(lia)). destruct w.
  - destruct A as [(p & i & a & t & fin & G & R)|(g & -> & G & R)]; (eapply N; [first [eapply D_gave; [exact G|exact Z|lia]|eapply D_going; [exact G|exact Z|lia]]|lia]).
  - destruct A as (i & a & n & P & R). eapply N; [eapply D_put; [exact P|exact Z]|lia].
Qed.
Theorem core_units : TRCommon.Core (TRUnits.With_units Sd Took_ Unsent_).
Proof.
  pose proof (TRTwice.five_enough _ _ backed_of core_of) as N. apply (TRUnits.units_core Sd Dd Took_ Unsent_ took_one); [split; intros _; [exact N|exact core_of]|].
  rewrite TRUnits.desync_u_is. intros [X|(l & p & n & T & U)]; [exact (N X)|exact (sourced_iv _ _ _ T U)].
Qed.
Theorem no_desync_of : ~ TRUnits.Desync_u Dd Took_ Unsent_.
Proof. exact (TRHistMade.five_enough_u _ _ _ _ backed_of core_units). Qed.
End OF.
