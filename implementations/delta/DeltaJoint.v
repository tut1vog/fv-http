(** * IV962, IV963, IV965, IV967 and IV968 (file DeltaJoint): one execution of
      both connections, for a given history

    [PHist g M] is a given history of the run of [RplyPlus]: the state [g k]
    before step [k].  [plain]: it is one of [DeltaPast.Hist] with the new
    steps between; which state is which is a function of the step.
    [Goes] is the same from any reachable state on.  What was before is then
    all of moment 0, and its order is not told.

    A [joint] is the execution of the connection to the client, that of the
    connection to nginx, both cut into the parts that belong to the steps,
    and for each response that HAProxy generated the message of nginx that
    it was made from, with the step that read this one and the step that
    generated it ([cause]).

    [JointRel g M J]: at each moment [k] the parts up to [k] are executions
    of HF-X for the state [g k] ([DeltaSent.DSide], [USide]), and each
    [cause] is what happened in this history ([Caused]).

    - [Dom]: the domain.  It is that of IV-X ([Env2]) at each state, and what
      HF-X can say of each step ([DFol], [UFol]);
    - [joint_there]: each history in the domain has a joint execution;
    - [joint_on]: from every joint execution of a history, each longer
      history is reached by more parts and more causes.  Nothing that was
      there changes ([Extends], [kept_events], [kept_order]);
    - [caused_past], [joint_past_origins]: in a history from the start the
      cause is what [DeltaPast] finds: the step that read the message into a
      stream object, the step that took it out of the same object, and
      between them [Kept] or [Queued], which do not mention the record of
      what was generated.  [caused_from]: so also for a
      later beginning, if the message is read after it;
    - [Prec]: the order of the events, across the connections too: by the
      step, and within one step only along one connection.  Two events of
      one step on different connections are not ordered ([same_step_open]);
    - [source_first], [sent_later], [client_ends], [proxy_ends]: at what
      moment what was there.  A response is generated after the message that
      it comes from was read; an octet is sent after its response was
      generated; and who sees an end has every octet, and there are no more;
    - [cause_one]: a history has one cause for each response.

    HAProxy reads a response whole before it generates it: that is how the
    model of IV-X is made (IV-O433), not how each run of HAProxy goes.

    These are facts about time and origin.  Whether they are enough for a
    judgement of SD is not said here, and no verdict of IV-X or of SD is
    used.  No axiom. *)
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

(** ** Two executions in parts, and the causes *)
Record cause := Cause { ca_src : nat; ca_read : nat; ca_made : nat }.
Record joint := Joint { j_parts : list (list xev * list xev); j_causes : list cause }.
Inductive side := Client | Origin.
Definition of_side (s : side) (x : list xev * list xev) : list xev := match s with Client => fst x | Origin => snd x end.
(** The execution of a connection when the step before moment [k] is done. *)
Definition upto_k (s : side) (J : joint) (k : nat) : list xev := concat (map (of_side s) (firstn (S k) (j_parts J))).
Definition Extends (J J' : joint) : Prop := exists x c, j_parts J' = j_parts J ++ x /\ j_causes J' = j_causes J ++ c.
Lemma extends_refl J : Extends J J. Proof. exists [], []. rewrite !app_nil_r. auto. Qed.
Lemma extends_trans J J1 J2 : Extends J J1 -> Extends J1 J2 -> Extends J J2.
Proof. intros (x & c & E1 & E2) (y & d & F1 & F2). exists (x ++ y), (c ++ d). rewrite F1, F2, E1, E2, !app_assoc. auto. Qed.
Lemma upto_kept s J J' k : Extends J J' -> k < length (j_parts J) -> upto_k s J' k = upto_k s J k.
Proof. intros (x & c & E & _) L. unfold upto_k. rewrite E, firstn_app. replace (S k - length (j_parts J)) with 0 by lia. rewrite firstn_O, app_nil_r. reflexivity. Qed.
Lemma upto_next s J k x : nth_error (j_parts J) (S k) = Some x -> upto_k s J (S k) = upto_k s J k ++ of_side s x.
Proof. intros E. unfold upto_k. rewrite (next_firstn _ _ _ E), map_app, concat_app. cbn [map concat]. rewrite app_nil_r. reflexivity. Qed.

(** ** The order of the events
    An event is on a connection, in the part of a step, at a place there. *)
Record place := Place { pc_side : side; pc_part : nat; pc_no : nat }.
Definition Occurs_at (J : joint) (a : place) (e : xev) : Prop := exists x, nth_error (j_parts J) (pc_part a) = Some x /\ nth_error (of_side (pc_side a) x) (pc_no a) = Some e.
Definition Prec (a b : place) : Prop := pc_part a < pc_part b \/ pc_part a = pc_part b /\ pc_side a = pc_side b /\ pc_no a < pc_no b.
Theorem prec_order : (forall a, ~ Prec a a) /\ (forall a b c, Prec a b -> Prec b c -> Prec a c).
Proof. unfold Prec. split; [intros a; lia|]. intros a b c [A|(A & B & C)] [D|(D & E & F)]; try (left; lia). right. split; [lia|]. split; [congruence|lia]. Qed.
(** Events of one connection are all ordered. *)
Theorem prec_total a b : pc_side a = pc_side b -> a = b \/ Prec a b \/ Prec b a.
Proof. destruct a as [s k i], b as [s' k' i']. cbn. intros ->. unfold Prec. cbn. destruct (Nat.lt_trichotomy k k') as [|[->|]]; auto. destruct (Nat.lt_trichotomy i i') as [|[->|]]; auto 6. Qed.
Theorem same_step_open a b : pc_part a = pc_part b -> pc_side a <> pc_side b -> ~ Prec a b /\ ~ Prec b a.
Proof. unfold Prec. intros E N. split; intros [L|(_ & Q & _)]; try lia; congruence. Qed.
(** A longer joint execution has the events of the shorter one where they
    were, and no new one before an old one. *)
Theorem kept_events J J' a e : Extends J J' -> Occurs_at J a e -> Occurs_at J' a e.
Proof. intros (x & c & E & _) (y & A & B). exists y. split; [|exact B]. rewrite E. apply nth_old. exact A. Qed.
Theorem kept_order J J' a b e e' : Extends J J' -> Occurs_at J a e -> Occurs_at J' b e' -> Occurs_at J b e' \/ Prec a b.
Proof.
  intros (x & c & E & _) (y & A & _) (z & B & C). destruct (Nat.lt_ge_cases (pc_part b) (length (j_parts J))) as [L|L].
  - left. exists z. split; [|exact C]. rewrite E, nth_error_app1 in B by exact L. exact B.
  - right. left. pose proof (nth_lt _ _ _ A). lia.
Qed.
(** What is counted along a connection, at the step where the count passes
    [m]: the event is in the part of this step. *)
Lemma in_part {T : Type} (f : xev -> list T) s J k m r : nth_error (flat_map f (upto_k s J k)) m = Some r -> (forall i, i < k -> length (flat_map f (upto_k s J i)) <= m) -> k < length (j_parts J) ->
  exists i e, Occurs_at J (Place s k i) e /\ In r (f e).
Proof.
  intros E L Lk. destruct (nth_some _ _ Lk) as (x & Ex). assert (X : In r (flat_map f (of_side s x))).
  { destruct k as [|k]; [|rewrite (upto_next s _ _ _ Ex), flat_map_app, nth_error_app2 in E by (apply L; lia); exact (nth_error_In _ _ E)]. unfold upto_k in E. destruct (j_parts J) as [|x0 l]; [discriminate Ex|]. injection Ex as ->. cbn [firstn map concat] in E. rewrite app_nil_r in E. exact (nth_error_In _ _ E). }
  apply in_flat_map in X as (e & I & Ie). apply In_nth_error in I as (i & Ei). exists i, e. split; [exists x; auto|exact Ie].
Qed.

(** ** One step of HAProxy writes one event at most into one record *)
Lemma base_logs (K0 : Type) rq (p p' : HapPtr.pst) (l : lst) : HapPtr.pstep true K0 rq p p' -> (l_W (base_l p p' l) = l_W l /\ (l_R (base_l p p' l) = l_R l \/ exists e, l_R (base_l p p' l) = l_R l ++ [e])) \/
  l_R (base_l p p' l) = l_R l /\ exists y, l_W (base_l p p' l) = l_W l ++ [y].
Proof.
  assert (A : p_out p' = p_out p \/ p_pos p' = p_pos p -> (l_W (base_l p p' l) = l_W l /\ (l_R (base_l p p' l) = l_R l \/ exists e, l_R (base_l p p' l) = l_R l ++ [e])) \/ l_R (base_l p p' l) = l_R l /\ exists y, l_W (base_l p p' l) = l_W l ++ [y]).
  { intros [E|E]; cbn [base_l l_R l_W]; rewrite E, Nat.eqb_refl, app_nil_r; [left; split; [reflexivity|]; destruct (p_pos p' =? p_pos p); [left; apply app_nil_r|eauto]|].
    destruct (length (p_out p') =? length (p_out p)); [left; rewrite app_nil_r; auto|right; eauto]. }
  intros S. apply A. destruct S; cbn; auto.
Qed.

(** ** Places one after another *)
Lemma run_owner l : forall a b z, HapRelay.Run a (map ev_at l) b -> a <= z < b -> exists p x, nth_error l p = Some x /\ fst (ev_at x) <= z < snd (ev_at x) /\ forall p' x', nth_error l p' = Some x' -> fst (ev_at x') <= z < snd (ev_at x') -> p' = p.
Proof.
  induction l as [|y l IH]; intros a b z R L; cbn [map HapRelay.Run] in R; [lia|]. pose proof R as R0. destruct (ev_at y) as [a1 b1] eqn:Ey. destruct R as (-> & L1 & R). destruct (Nat.lt_ge_cases z b1) as [Q|Q].
  - exists 0, y. split; [reflexivity|]. rewrite Ey. split; [cbn; lia|]. intros [|p'] x' E L'; [reflexivity|]. pose proof (run_from _ _ _ R x' (nth_error_In l p' E)). lia.
  - destruct (IH _ _ z R ltac:(lia)) as (p & x & E & Lx & Un). exists (S p), x. split; [exact E|]. split; [exact Lx|]. intros [|p'] x' E' L'; [injection E' as <-; rewrite Ey in L'; cbn in L'; lia|]. f_equal. exact (Un p' x' E' L').
Qed.
Lemma all_texts l (o : bytes) : forall us a z, HapRelay.Run a (map ev_at l) z -> z <= length o -> Forall2 (fun x u => u = at_place o (ev_at x)) l us -> concat us = skipn a (firstn z o).
Proof.
  induction l as [|x l IH]; intros us a z R L F; inversion F as [|x1 u l0 us0 Eu F']; subst; [cbn in R; subst z; symmetry; apply cut_none|]. cbn [map HapRelay.Run] in R. destruct (ev_at x) as [a1 b1] eqn:Ea. destruct R as (E1 & E2 & R). cbn [concat]. rewrite (IH _ _ _ R L F').
  pose proof (run_order_ _ _ _ R). rewrite (cut_at o a b1 z) by lia. f_equal. unfold at_place. cbn [fst snd]. rewrite skipn_firstn_comm. subst a1. reflexivity.
Qed.
Lemma all_written l (o : bytes) es : HapRelay.Run 0 (map ev_at l) (length o) -> Forall2 (fun x u => u = at_place o (ev_at x)) l (map i_txt es) -> RR es = o.
Proof. intros R F. unfold RR. rewrite (all_texts l o _ 0 _ R (le_n _) F). cbn [skipn]. apply firstn_all. Qed.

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


Local Abbreviation nx t := (h_n K (t_e K t)).
Local Abbreviation lr t := (l_R (h_l K (t_e K t))).
Local Abbreviation lw t := (l_W (h_l K (t_e K t))).
Local Abbreviation rqs := (asks_of qs).
Local Abbreviation PStp := (pstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation Hist := (Hist K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation DSide := (DSide K B qs ck sd).
Local Abbreviation USide := (USide K qs cd su).
Local Abbreviation gen_out := (gen_out K).

(** ** A given history of the bigger run (IV962) *)
Definition PHist (g : nat -> plus) (M : nat) : Prop := g 0 = plus0 K Kq C B /\ forall k, k < M -> PStp (g k) (g (S k)).
(** The same from any state of the run on; what was before is not told. *)
Definition Goes (g : nat -> plus) (M : nat) : Prop := PRun (g 0) /\ forall k, k < M -> PStp (g k) (g (S k)).
Lemma phist_goes g M : PHist g M -> Goes g M. Proof. intros (G0 & S0). split; [rewrite G0; constructor|exact S0]. Qed.
Lemma goes_run g M : Goes g M -> forall k, k <= M -> PRun (g k).
Proof. intros (G0 & S0). induction k as [|k IH]; intros L; [exact G0|]. eapply PLS; [apply IH; lia|apply S0; lia]. Qed.
(** [h] is that history without the new fields; its state [phi k] is the one
    of [g k]. *)
Definition Shadow (g : nat -> plus) (M : nat) (h : nat -> two_st K) (N : nat) (phi : nat -> nat) : Prop :=
  Hist h N /\ phi 0 = 0 /\ phi M = N /\ (forall k, k <= M -> phi k <= N /\ h (phi k) = pl_t K (g k)) /\ forall k, k < M -> phi (S k) = phi k \/ phi (S k) = S (phi k).
Theorem plain g M : PHist g M -> exists h N phi, Shadow g M h N phi.
Proof.
  induction M as [|M IH]; intros (G0 & S0).
  - exists (fun _ => two0 K Kq C B), 0, (fun _ => 0). split; [split; [reflexivity|intros; lia]|]. do 2 (split; [reflexivity|]). split; [intros k L; assert (k = 0) as -> by lia; rewrite G0; auto|intros; lia].
  - destruct IH as (h & N & phi & (H0 & Hs) & P0 & PM & Pk & Pn); [split; [exact G0|intros; apply S0; lia]|]. destruct (Pk M (le_n _)) as (_ & Eh). rewrite PM in Eh.
    destruct (forgets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (S0 M (Nat.lt_succ_diag_r M))) as [St|Eq].
    + exists (upto h N (pl_t K (g (S M)))), (S N), (upto phi M (S N)). split; [split; [rewrite upto_in by lia; exact H0|]|].
      { intros i Li. destruct (Nat.eq_dec i N) as [->|Ne]; [rewrite upto_out, (upto_in _ _ _ N), Eh by lia; exact St|rewrite !upto_in by lia; apply Hs; lia]. }
      split; [rewrite upto_in by lia; exact P0|]. split; [apply upto_out|]. split.
      * intros k L. destruct (Nat.eq_dec k (S M)) as [->|Ne]; [rewrite !upto_out; auto|]. rewrite (upto_in phi) by lia. destruct (Pk k ltac:(lia)) as (Q1' & Q2'). rewrite upto_in by exact Q1'. auto.
      * intros k L. destruct (Nat.eq_dec k M) as [->|Ne]; [rewrite upto_out, (upto_in _ _ _ M), PM by lia; auto|rewrite !upto_in by lia; apply Pn; lia].
    + exists h, N, (upto phi M N). split; [split; assumption|]. split; [rewrite upto_in by lia; exact P0|]. split; [apply upto_out|]. split.
      * intros k L. destruct (Nat.eq_dec k (S M)) as [->|Ne]; [rewrite upto_out, Eq, Eh; auto|rewrite upto_in by lia; apply Pk; lia].
      * intros k L. destruct (Nat.eq_dec k M) as [->|Ne]; [rewrite upto_out, (upto_in _ _ _ M), PM by lia; auto|rewrite !upto_in by lia; apply Pn; lia].
Qed.
(** What a step adds to the two records: one event, in one of them. *)
Lemma step_logs p p' : PStp p p' -> (lw (pl_t K p') = lw (pl_t K p) /\ (lr (pl_t K p') = lr (pl_t K p) \/ exists e, lr (pl_t K p') = lr (pl_t K p) ++ [e])) \/
  (lr (pl_t K p') = lr (pl_t K p) /\ exists y, lw (pl_t K p') = lw (pl_t K p) ++ [y]) /\ pl_out K p' = pl_out K p.
Proof.
  intros S. destruct (forgets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S) as [X|E]; [|rewrite E; auto].
  assert (Eo : TStep (pl_t K p) (pl_t K p') -> pl_out K p' = pl_out K p \/ pl_t K p' = pl_t K p) by (intros _; destruct S; cbn; auto).
  destruct (Eo X) as [Eo'|E]; [|rewrite E; auto]. clear Eo. destruct (step_hap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X) as [(_ & E)|Ss]; [rewrite E; auto|].
  destruct Ss; try (match goal with H : HapPtr.pstep _ _ _ ?p0 ?p1 |- context [base_l ?p0 ?p1 ?l0] => destruct (base_logs _ _ _ _ l0 H) as [(-> & [->|(e & ->)])|(-> & (y & ->))]; eauto 8 end);
    cbn [read_l write_l l_R l_W]; eauto 8. unfold base_l. cbn. rewrite !Nat.eqb_refl, !app_nil_r. auto.
Qed.
Lemma logs_mono g M i j : Goes g M -> i <= j <= M -> (exists y, lw (pl_t K (g j)) = lw (pl_t K (g i)) ++ y) /\ exists y, lr (pl_t K (g j)) = lr (pl_t K (g i)) ++ y.
Proof.
  intros (_ & S0) (L & Lj). induction L as [|j L IH]; [split; exists []; symmetry; apply app_nil_r|]. destruct (IH ltac:(lia)) as ((y & Y) & (z & Z)).
  destruct (step_logs _ _ (S0 j ltac:(lia))) as [(-> & [->|(e & ->)])|((-> & (e & ->)) & _)]; split; rewrite ?Y, ?Z, <- ?app_assoc; eauto.
Qed.
Lemma lens_mono g M i j : Goes g M -> i <= j <= M -> length (lw (pl_t K (g i))) <= length (lw (pl_t K (g j))) /\ length (lr (pl_t K (g i))) <= length (lr (pl_t K (g j))).
Proof. intros H L. destruct (logs_mono g M i j H L) as ((y & ->) & (z & ->)). rewrite !length_app. lia. Qed.
(** When a record got longer than [m]. *)
Definition First (f : nat -> nat) (m k : nat) : Prop := m < f k /\ forall i, i < k -> f i <= m.
Lemma first_there (f : nat -> nat) m M : m < f M -> exists k, k <= M /\ First f m k.
Proof.
  induction M as [M IH] using lt_wf_ind. intros L. assert (D : (forall n, n < M -> f n <= m) \/ exists n, n < M /\ m < f n).
  { clear. induction M as [|M [H|(n & Ln & H)]]; [left; intros; lia| |right; exists n; split; [lia|exact H]]. destruct (Nat.le_gt_cases (f M) m) as [Q|Q]; [left; intros n Ln; destruct (Nat.eq_dec n M) as [->|N]; [exact Q|apply H; lia]|right; exists M; auto]. }
  destruct D as [D|(n & Ln & D)]; [exists M; split; [apply le_n|split; assumption]|]. destruct (IH n Ln D) as (k & Lk & X). exists k. split; [lia|exact X].
Qed.
Lemma first_one f m k k' : First f m k -> First f m k' -> k = k'.
Proof. intros (A & A') (D & D'). destruct (Nat.lt_trichotomy k k') as [Q|[Q|Q]]; [specialize (D' k Q)|exact Q|specialize (A' k' Q)]; lia. Qed.
Lemma src_read t p x m : TRun t -> nth_error (lw t) p = Some (x, Some m) -> m < length (lr t).
Proof. intros R E. destruct (relayed_unfinished _ _ _ _ _ _ _ _ _ _ _ (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp t R) E) as (r & Er & _). exact (nth_lt _ _ _ Er). Qed.

(** ** The domain, and what a joint execution is one of *)
Record Dom (g : nat -> plus) (M : nat) : Prop := mkDom {
  dm_hist : Goes g M;
  dm_env : forall k, k <= M -> Env2 (pl_t K (g k));
  dm_stays : Stays K qs (pl_t K (g 0));
  dm_down : forall k, k < M -> DFol K B qs (g k) (g (S k));
  dm_up : forall k, k < M -> UFol K qs (g k) (g (S k)) }.
(** How the [p]-th response that HAProxy generated came to be: at moment
    [ca_made c] it was there first, made from the message [ca_src c] of nginx,
    and this was taken as read first at the moment [ca_read c], which is an
    earlier one.  Moment 0 is the start: what was there then has no earlier
    moment, and if the start is that of the program there was nothing. *)
Definition Caused (g : nat -> plus) (M p : nat) (c : cause) : Prop := (exists x, nth_error (lw (pl_t K (g (ca_made c)))) p = Some (x, Some (ca_src c))) /\ ca_made c <= M /\
  First (fun k => length (lw (pl_t K (g k)))) p (ca_made c) /\ First (fun k => length (lr (pl_t K (g k)))) (ca_src c) (ca_read c) /\ (ca_read c < ca_made c \/ ca_made c = 0 /\ ca_read c = 0).
Lemma read_made g M p c : Caused g M p c -> ca_read c <= ca_made c /\ ca_read c <= M. Proof. intros (_ & A & _ & _ & B0). lia. Qed.

(** ** The causes are the steps that [DeltaPast] finds (IV956, IV957) *)
Lemma shadow_up g M h N phi : Shadow g M h N phi -> forall i j, i <= j <= M -> phi i <= phi j.
Proof. intros (_ & _ & _ & _ & Pn) i j (L & Lj). induction L as [|j L IH]; [apply le_n|]. specialize (IH ltac:(lia)). destruct (Pn j Lj); lia. Qed.
(** The step of [h] at which a count passes [m] is the one of [g] at which
    it is first above [m]. *)
Lemma step_found g M h N phi (f : two_st K -> nat) m i k : Shadow g M h N phi -> (forall a b, a <= b <= N -> f (h a) <= f (h b)) -> f (h 0) <= m -> i < N -> f (h i) = m -> f (h (S i)) = S m ->
  k <= M -> First (fun k => f (pl_t K (g k))) m k -> exists k', k = S k' /\ phi k' = i /\ phi k = S i.
Proof.
  intros Sh Mo F0 Li Fi Fs Lk (A & A'). pose proof Sh as (_ & P0 & _ & Pk & Pn). destruct k as [|k]; [exfalso; destruct (Pk 0 Lk) as (_ & E); rewrite P0 in E; rewrite <- E in A; lia|].
  exists k. split; [reflexivity|]. destruct (Pk k ltac:(lia)) as (L1 & E1), (Pk (S k) Lk) as (L2 & E2). specialize (A' k (Nat.lt_succ_diag_r k)). cbv beta in *. rewrite <- E1 in A'. rewrite <- E2 in A.
  assert (Q1' : phi k <= i) by (destruct (Nat.le_gt_cases (phi k) i) as [|Q]; [assumption|]; pose proof (Mo (S i) (phi k) ltac:(lia)); lia).
  assert (Q2' : i < phi (S k)) by (destruct (Nat.le_gt_cases (phi (S k)) i) as [Q|]; [|assumption]; pose proof (Mo (phi (S k)) i ltac:(lia)); lia).
  destruct (Pn k Lk); lia.
Qed.
Local Abbreviation Read_at := (Read_at K).
Local Abbreviation Read1_at := (Read1_at K).
Local Abbreviation Wrote_at := (Wrote_at K).
Local Abbreviation Kept := (Kept K).
Local Abbreviation Queued := (Queued K).
(** In a history from the start: the [p]-th response of HAProxy, with the
    cause [c], was put into its output by step [i] of [h], which is the step
    of [g] to moment [ca_made c]; its content was read into the same stream
    object by step [j], which is the step to moment [ca_read c], as message
    [ca_src c]; and between them the object had it. *)
Theorem caused_past g M h N phi p c : PHist g M -> Shadow g M h N phi -> Caused g M p c -> exists x i j a,
  nth_error (lw (pl_t K (g M))) p = Some (x, Some (ca_src c)) /\ j < i < N /\
  (exists k, ca_made c = S k /\ phi k = i /\ phi (S k) = S i) /\ (exists k, ca_read c = S k /\ phi k = j /\ phi (S k) = S j) /\ ca_read c < ca_made c /\
  if ev_fin x then exists r why, Read_at h j a (ca_src c) (r, why) /\ Kept h j i a (r, why) /\ Wrote_at h i p a x (Some (ca_src c)) (hap_text (p_keep (hp (h i))) why r)
  else exists why d, Read1_at h j a (ca_src c) why /\ Queued h j i a why d /\ d i = 0 /\ Wrote_at h i p a x (Some (ca_src c)) (text100 why).
Proof.
  intros G Sh Ca. pose proof (phist_goes g M G) as Go. pose proof Sh as (H & P0 & PM & Pk & _). pose proof (read_made _ _ _ _ Ca) as (_ & LrM). destruct Ca as ((x & Ex) & Lm & Fm & Fr & _).
  assert (Em : nth_error (lw (pl_t K (g M))) p = Some (x, Some (ca_src c))) by (destruct (logs_mono g M (ca_made c) M Go ltac:(lia)) as ((y & ->) & _); apply nth_old; exact Ex).
  assert (EN : h N = pl_t K (g M)) by (rewrite <- PM; apply Pk; lia).
  assert (Mo : forall a b, a <= b <= N -> length (lw (h a)) <= length (lw (h b)) /\ length (lr (h a)) <= length (lr (h b))) by (intros a b L; assert (X : (exists y, lr (h b) = lr (h a) ++ y) /\ exists y, lw (h b) = lw (h a) ++ y) by (eapply logs_on; [exact H|exact L]); destruct X as ((y & ->) & (z & ->)); rewrite !length_app; lia).
  assert (Z : lw (h 0) = [] /\ lr (h 0) = []) by (destruct H as (-> & _); split; reflexivity). destruct Z as (Zw & Zr).
  assert (Fin : forall i j a t, j < i < N -> length (lr (h j)) = ca_src c -> length (lr (h (S j))) = S (ca_src c) -> Wrote_at h i p a x (Some (ca_src c)) t ->
    (exists k, ca_made c = S k /\ phi k = i /\ phi (S k) = S i) /\ (exists k, ca_read c = S k /\ phi k = j /\ phi (S k) = S j) /\ ca_read c < ca_made c).
  { intros i j a t L Rj Rs (_ & Wp & Ws & _).
    destruct (step_found g M h N phi (fun t => length (lw t)) p i (ca_made c) Sh (fun a b L => proj1 (Mo a b L)) ltac:(cbv beta; rewrite Zw; cbn; lia) ltac:(lia) (eq_sym Wp) ltac:(cbv beta; rewrite Ws, length_app; cbn; lia) Lm Fm) as (k1 & K1 & K2 & K3).
    destruct (step_found g M h N phi (fun t => length (lr t)) (ca_src c) j (ca_read c) Sh (fun a b L => proj2 (Mo a b L)) ltac:(cbv beta; rewrite Zr; cbn; lia) ltac:(lia) Rj Rs LrM Fr) as (k2 & J1 & J2 & J3).
    split; [exists k1; rewrite <- K1; auto|]. split; [exists k2; rewrite <- J1; auto|]. destruct (Nat.lt_ge_cases (ca_read c) (ca_made c)) as [|Q]; [assumption|exfalso]. pose proof (shadow_up _ _ _ _ _ Sh (ca_made c) (ca_read c) ltac:(lia)). lia. }
  assert (E0 : nth_error (lw (h N)) p = Some (x, Some (ca_src c))) by (rewrite EN; exact Em). destruct (ev_fin x) eqn:Fx.
  - assert (X : exists i j a r why, j < i < N /\ Read_at h j a (ca_src c) (r, why) /\ Kept h j i a (r, why) /\ Wrote_at h i p a x (Some (ca_src c)) (hap_text (p_keep (hp (h i))) why r)) by (eapply final_past; eassumption).
    destruct X as (i & j & a & r & why & L & Rd & Kp & W). pose proof Rd as (z & _ & R1 & R2 & _). destruct (Fin i j a _ L (eq_sym R1) ltac:(rewrite R2, length_app; cbn; lia) W) as (F1 & F2 & F3). exists x, i, j, a. rewrite Fx. eauto 12.
  - assert (X : exists m i j a why d, Some (ca_src c) = Some m /\ j < i < N /\ Read1_at h j a m why /\ Queued h j i a why d /\ d i = 0 /\ Wrote_at h i p a x (Some m) (text100 why)) by (eapply interim_past; eassumption).
    destruct X as (m & i & j & a & why & d & [= <-] & L & Rd & Qd & D0 & W). pose proof Rd as (z & _ & R1 & R2 & _). destruct (Fin i j a _ L (eq_sym R1) ltac:(rewrite R2, length_app; cbn; lia) W) as (F1 & F2 & F3). exists x, i, j, a. rewrite Fx. eauto 14.
Qed.
Record JointRel (g : nat -> plus) (M : nat) (J : joint) : Prop := mkJointRel {
  jr_parts : length (j_parts J) = S M;
  jr_down : forall k, k <= M -> DSide (g k) (upto_k Client J k);
  jr_up : forall k, k <= M -> USide (g k) (upto_k Origin J k);
  jr_all : length (j_causes J) = length (lw (pl_t K (g M)));
  jr_cause : forall p c, nth_error (j_causes J) p = Some c -> Caused g M p c }.
Definition Same_past (g g' : nat -> plus) (M : nat) : Prop := forall k, k <= M -> g' k = g k.
Lemma dom_front g M M' : Dom g M' -> M <= M' -> Dom g M.
Proof. intros [(H0 & Hs) E St D U] L. split; [split; [exact H0|intros; apply Hs; lia]|intros; apply E; lia|exact St|intros; apply D; lia|intros; apply U; lia]. Qed.
Lemma caused_on g g' M M' p c : Same_past g g' M -> M <= M' -> Caused g M p c -> Caused g' M' p c.
Proof.
  intros Sp L A. pose proof (read_made _ _ _ _ A) as (Lr0 & _). destruct A as ((x & A1) & A2 & (A3 & A4) & (A5 & A6) & A7). split; [exists x; rewrite Sp by lia; exact A1|]. split; [lia|].
  split; [split; [rewrite Sp by lia; exact A3|intros i Li; rewrite Sp by lia; apply A4; exact Li]|]. split; [|exact A7]. split; [rewrite Sp by lia; exact A5|intros i Li; rewrite Sp by lia; apply A6; exact Li].
Qed.
Lemma joint_past g g' M J : Same_past g g' M -> JointRel g M J -> JointRel g' M J.
Proof.
  intros Sp [A B0 C0 D E]. split; [exact A|intros; rewrite Sp by lia; auto|intros; rewrite Sp by lia; auto|rewrite Sp by lia; exact D|]. intros p c Ec. exact (caused_on _ _ _ _ _ _ Sp (le_n _) (E p c Ec)).
Qed.
Lemma dom_run g M k : Dom g M -> k <= M -> PRun (g k). Proof. intros [H _ _ _ _]. exact (goes_run g M H k). Qed.

Lemma src_first g M p x m : Dom g M -> nth_error (lw (pl_t K (g M))) p = Some (x, Some m) -> exists k, k <= M /\ First (fun k => length (lr (pl_t K (g k)))) m k.
Proof. intros D E. apply (first_there (fun k => length (lr (pl_t K (g k))))). eapply src_read; [|exact E]. eapply trun_p. exact (dom_run _ _ M D (le_n _)). Qed.
Lemma has_src t p y : Env2 t -> nth_error (lw t) p = Some y -> exists x m, y = (x, Some m).
Proof. intros E Ny. destruct y as (x & [m|]); [eauto|]. exfalso. exact (e2_src _ _ _ _ _ _ _ E x (nth_error_In _ _ Ny)). Qed.
Lemma joint_first g : Dom g 0 -> exists J, JointRel g 0 J.
Proof.
  intros D. pose proof (dom_run _ _ 0 D (le_n _)) as R. pose proof (dm_env _ _ D 0 (le_n _)) as E.
  assert (Dd : exists l, DSide (g 0) l) by (eapply d_starts; eassumption). destruct Dd as (l & Dd). assert (Uu : exists l, USide (g 0) l) by (eapply u_starts; [..|exact (dm_stays _ _ D)]; eassumption). destruct Uu as (l' & Uu).
  assert (Cs : exists cs, length cs = length (lw (pl_t K (g 0))) /\ forall p c, nth_error cs p = Some c -> Caused g 0 p c).
  { assert (H : forall p y, nth_error (lw (pl_t K (g 0))) p = Some y -> exists c, Caused g 0 p c).
    { intros p y Ey. destruct (has_src _ _ _ E Ey) as (x & m & ->). destruct (src_first g 0 p x m D Ey) as (k & Lk & Fk). assert (k = 0) as -> by lia. exists (Cause m 0 0). split; [exists x; exact Ey|]. cbn [ca_made ca_src ca_read]. split; [apply le_n|]. split; [|split; [exact Fk|lia]]. split; [exact (nth_lt _ _ _ Ey)|intros; lia]. }
    enough (X : forall n, n <= length (lw (pl_t K (g 0))) -> exists cs, length cs = n /\ forall p c, nth_error cs p = Some c -> Caused g 0 p c) by exact (X _ (le_n _)).
    induction n as [|n IH]; intros L; [exists []; split; [reflexivity|intros [|p] c X; discriminate X]|]. destruct (IH ltac:(lia)) as (cs & C1 & C2). destruct (nth_some _ n L) as (y & Ey). destruct (H n y Ey) as (c0 & X0).
    exists (cs ++ [c0]). split; [rewrite length_app, C1; cbn; lia|]. intros p c Ec. destruct (nth_snoc _ _ _ _ Ec) as [X|(-> & ->)]; [exact (C2 _ _ X)|]. rewrite C1. exact X0. }
  destruct Cs as (cs & Lc & Hc). exists (Joint [(l, l')] cs). split; cbn [j_parts j_causes]; [reflexivity| | |exact Lc|exact Hc]; intros k L; assert (k = 0) as -> by lia; unfold upto_k; cbn; rewrite app_nil_r; assumption.
Qed.
Lemma joint_step g M J : Dom g (S M) -> JointRel g M J -> exists J', Extends J J' /\ JointRel g (S M) J'.
Proof.
  intros D [A1 A2 A3 A4 A5]. pose proof (dom_run _ _ M D ltac:(lia)) as R. pose proof (dm_hist _ _ D) as H. pose proof (proj2 H M (Nat.lt_succ_diag_r M)) as S0.
  pose proof (dm_env _ _ D M ltac:(lia)) as E. pose proof (dm_env _ _ D (S M) (le_n _)) as E'.
  assert (X : exists l, DSide (g (S M)) (upto_k Client J M ++ l)) by (eapply d_step; [..|exact R|exact S0|exact E|exact E'|exact (A2 M (le_n _))|exact (dm_down _ _ D M (Nat.lt_succ_diag_r M))]; eassumption). destruct X as (l1 & X1).
  assert (X : exists l, USide (g (S M)) (upto_k Origin J M ++ l)) by (eapply u_step; [..|exact R|exact S0|exact E|exact E'|exact (A3 M (le_n _))|exact (dm_up _ _ D M (Nat.lt_succ_diag_r M))]; eassumption). destruct X as (l2 & X2).
  assert (Cs : exists cs, length (j_causes J ++ cs) = length (lw (pl_t K (g (S M)))) /\ forall p c, nth_error (j_causes J ++ cs) p = Some c -> Caused g (S M) p c).
  { assert (Old : forall p c, nth_error (j_causes J) p = Some c -> Caused g (S M) p c) by (intros p c Ec; apply (caused_on g g M (S M)); [intros k _; reflexivity|lia|exact (A5 p c Ec)]).
    destruct (step_logs _ _ S0) as [(Ew & _)|((Er & (y & Ew)) & _)].
    - exists []. rewrite app_nil_r, Ew. auto.
    - assert (Ny : nth_error (lw (pl_t K (g (S M)))) (length (lw (pl_t K (g M)))) = Some y) by (rewrite Ew, nth_error_app2, Nat.sub_diag by lia; reflexivity).
      destruct (has_src _ _ _ E' Ny) as (x & m & ->). destruct (src_first g (S M) _ x m D Ny) as (j & Lj & Fj).
      assert (Lj' : j <= M). { destruct (Nat.eq_dec j (S M)) as [->|N]; [|lia]. exfalso. destruct Fj as (F1 & F2). specialize (F2 M ltac:(lia)). rewrite Er in F1. lia. }
      exists [Cause m j (S M)]. split; [rewrite Ew, !length_app, A4; reflexivity|]. intros p c Ec. destruct (nth_snoc _ _ _ _ Ec) as [X|(-> & ->)]; [exact (Old _ _ X)|]. split; [exists x; cbn [ca_made ca_src]; rewrite A4; exact Ny|]. cbn [ca_made ca_src ca_read]. split; [apply le_n|]. split; [|split; [exact Fj|lia]].
      split; [rewrite A4; exact (nth_lt _ _ _ Ny)|]. intros i Li. rewrite A4. exact (proj1 (lens_mono g (S M) i M H ltac:(lia))). }
  destruct Cs as (cs & C1 & C2). exists (Joint (j_parts J ++ [(l1, l2)]) (j_causes J ++ cs)). assert (Ex : Extends J (Joint (j_parts J ++ [(l1, l2)]) (j_causes J ++ cs))) by (exists [(l1, l2)], cs; auto). split; [exact Ex|].
  assert (Nw : forall s, upto_k s (Joint (j_parts J ++ [(l1, l2)]) (j_causes J ++ cs)) (S M) = upto_k s J M ++ of_side s (l1, l2)).
  { intros s. rewrite (upto_next s _ M (l1, l2)) by (cbn [j_parts]; rewrite nth_error_app2, A1, Nat.sub_diag by lia; reflexivity). f_equal. apply (upto_kept s _ _ _ Ex). lia. }
  split; cbn [j_parts j_causes]; [rewrite length_app, A1; cbn; lia| | |exact C1|exact C2].
  - intros k L. destruct (Nat.eq_dec k (S M)) as [->|N]; [rewrite Nw; exact X1|rewrite (upto_kept _ _ _ _ Ex) by lia; apply A2; lia].
  - intros k L. destruct (Nat.eq_dec k (S M)) as [->|N]; [rewrite Nw; exact X2|rewrite (upto_kept _ _ _ _ Ex) by lia; apply A3; lia].
Qed.
(** From every joint execution of a history, each longer one is reached by
    going on (IV968). *)
Theorem joint_on g M J g' M' : JointRel g M J -> Dom g' M' -> Same_past g g' M -> M <= M' -> exists J', Extends J J' /\ JointRel g' M' J'.
Proof.
  intros A D Sp L. apply (joint_past _ _ _ _ Sp) in A. clear Sp. induction L as [|M' L IH]; [exists J; split; [apply extends_refl|exact A]|].
  destruct (IH (dom_front _ _ _ D (Nat.le_succ_diag_r M'))) as (J1 & X1 & A1). destruct (joint_step g' M' J1 D A1) as (J2 & X2 & A2). exists J2. split; [exact (extends_trans _ _ _ X1 X2)|exact A2].
Qed.
(** Each history of the domain has one (IV967). *)
Theorem joint_there g M : Dom g M -> exists J, JointRel g M J.
Proof.
  intros D. destruct (joint_first g (dom_front _ _ _ D (Nat.le_0_l M))) as (J & A). destruct (joint_on g 0 J g M A D (fun k _ => eq_refl) (Nat.le_0_l M)) as (J' & _ & A'). eauto.
Qed.
(** Two futures of one history go on from one joint execution of it. *)
Corollary joint_fork g M J g1 M1 g2 M2 : JointRel g M J -> Dom g1 M1 -> Same_past g g1 M -> M <= M1 -> Dom g2 M2 -> Same_past g g2 M -> M <= M2 ->
  exists J1 J2, Extends J J1 /\ Extends J J2 /\ JointRel g1 M1 J1 /\ JointRel g2 M2 J2.
Proof. intros A D1 S1 L1 D2 S2 L2. destruct (joint_on _ _ _ _ _ A D1 S1 L1) as (J1 & X1 & Y1), (joint_on _ _ _ _ _ A D2 S2 L2) as (J2 & X2 & Y2). eauto 7. Qed.
(** The part of it up to a moment is a joint execution of the history up to
    there. *)
Theorem joint_front g M J k : JointRel g M J -> Dom g M -> k <= M -> exists J0, JointRel g k J0 /\ Extends J0 J.
Proof.
  intros [A1 A2 A3 A4 A5] D L. pose proof (dm_hist _ _ D) as H. destruct (lens_mono g M k M H ltac:(lia)) as (Lwn & _). set (n := length (lw (pl_t K (g k)))) in *.
  exists (Joint (firstn (S k) (j_parts J)) (firstn n (j_causes J))). split; [|exists (skipn (S k) (j_parts J)), (skipn n (j_causes J)); cbn [j_parts j_causes]; rewrite !firstn_skipn; auto].
  assert (Up : forall s i, i <= k -> upto_k s (Joint (firstn (S k) (j_parts J)) (firstn n (j_causes J))) i = upto_k s J i) by (intros s i Li; unfold upto_k; cbn [j_parts]; rewrite firstn_firstn, Nat.min_l by lia; reflexivity).
  split; cbn [j_parts j_causes]; [rewrite length_firstn; lia|intros; rewrite Up by lia; apply A2; lia|intros; rewrite Up by lia; apply A3; lia|rewrite length_firstn; lia|].
  intros p c Ec. rewrite nth_error_firstn in Ec. destruct (Nat.ltb_spec p n) as [Lp|]; [|discriminate Ec]. destruct (A5 p c Ec) as (B1 & B2 & B3 & B4). split; [exact B1|]. split; [|auto].
  destruct (Nat.le_gt_cases (ca_made c) k) as [|Q]; [assumption|]. pose proof (proj2 B3 k Q) as X. cbv beta in X. lia.
Qed.
(** One cause for each response: a joint execution that names another is none
    of this history. *)
Theorem cause_one g M p c c' : Goes g M -> Caused g M p c -> Caused g M p c' -> c = c'.
Proof.
  intros _ ((x & A1) & _ & A3 & A4 & _) ((x' & B1) & _ & B3 & B4 & _). pose proof (first_one _ _ _ _ A3 B3) as E1. rewrite E1, B1 in A1. injection A1 as _ E2. rewrite <- E2 in A4. pose proof (first_one _ _ _ _ A4 B4) as E3. destruct c, c'. cbn in *. congruence.
Qed.
Corollary causes_same g M J J' : Goes g M -> JointRel g M J -> JointRel g M J' -> j_causes J = j_causes J'.
Proof.
  intros H [_ _ _ A4 A5] [_ _ _ B4 B5]. apply nth_error_ext. intros p. destruct (nth_error (j_causes J) p) as [c|] eqn:E, (nth_error (j_causes J') p) as [c'|] eqn:E'; auto.
  - f_equal. exact (cause_one g M p c c' H (A5 _ _ E) (B5 _ _ E')).
  - apply nth_error_None in E'. pose proof (nth_lt _ _ _ E). lia.
  - apply nth_error_None in E. pose proof (nth_lt _ _ _ E'). lia.
Qed.

(** The same for a joint execution of a history from the start: each response
    has a cause, and that is the origin of [DeltaPast]. *)
Theorem joint_past_origins g M J h N phi p c : PHist g M -> Shadow g M h N phi -> JointRel g M J -> nth_error (j_causes J) p = Some c -> 0 < ca_read c < ca_made c /\ ca_made c <= M /\ exists x i j a,
  nth_error (lw (pl_t K (g M))) p = Some (x, Some (ca_src c)) /\ j < i < N /\ phi (ca_made c) = S i /\ phi (ca_read c) = S j /\ Wrote_at h i p a x (Some (ca_src c)) (at_place (p_out (hp (h (S i)))) (ev_at x)) /\
  if ev_fin x then exists r why, Read_at h j a (ca_src c) (r, why) /\ Kept h j i a (r, why) else exists why d, Read1_at h j a (ca_src c) why /\ Queued h j i a why d /\ d i = 0.
Proof.
  intros G Sh [_ _ _ _ A] Ec. pose proof (A p c Ec) as Ca. destruct (caused_past g M h N phi p c G Sh Ca) as (x & i & j & a & E & L & (k & K1 & K2 & K3) & (k' & J1 & J2 & J3) & Lt & X). destruct Ca as (_ & Lm & _).
  split; [lia|]. split; [exact Lm|]. exists x, i, j, a. split; [exact E|]. split; [exact L|]. split; [rewrite K1; exact K3|]. split; [rewrite J1; exact J3|].
  assert (T : forall t, Wrote_at h i p a x (Some (ca_src c)) t -> Wrote_at h i p a x (Some (ca_src c)) (at_place (p_out (hp (h (S i)))) (ev_at x))).
  { intros t W. pose proof W as (_ & _ & _ & W1 & W2). replace (at_place (p_out (hp (h (S i)))) (ev_at x)) with t; [exact W|]. rewrite W1, W2. unfold at_place. cbn [fst snd]. rewrite skipn_app, skipn_all, Nat.sub_diag, length_app. cbn [app skipn]. symmetry. apply firstn_all2. lia. }
  destruct (ev_fin x).
  - destruct X as (r & why & Rd & Kp & W). split; [exact (T _ W)|]. eauto.
  - destruct X as (why & d & Rd & Qd & D0 & W). split; [exact (T _ W)|]. eauto.
Qed.

(** A history that begins later is the end of one from the start; and a
    response that is read in it has the same cause there, [n] steps on.  So
    [caused_past] is about it too. *)
Lemma goes_from g M : Goes g M -> exists G n, PHist G (n + M) /\ forall k, k <= M -> G (n + k) = g k.
Proof.
  intros (R & St). assert (X : exists G n, PHist G n /\ G n = g 0).
  { clear St M. induction R as [|p p' _ (G & n & (G0 & Gs) & En) Sp]; [exists (fun _ => plus0 K Kq C B), 0; split; [split; [reflexivity|intros; lia]|reflexivity]|].
    exists (upto G n p'), (S n). split; [split; [rewrite upto_in by lia; exact G0|]|apply upto_out]. intros k L. destruct (Nat.eq_dec k n) as [->|Ne]; [rewrite upto_out, upto_in, En by lia; exact Sp|rewrite !upto_in by lia; apply Gs; lia]. }
  destruct X as (G & n & (G0 & Gs) & En). exists (fun i => if i <=? n then G i else g (i - n)), n. split; [split; [exact G0|]|].
  - intros k L. destruct (Nat.leb_spec k n) as [Q|Q], (Nat.leb_spec (S k) n) as [Q'|Q']; try lia; [apply Gs; lia| |].
    + assert (k = n) as -> by lia. rewrite En. replace (S n - n) with 1 by lia. apply St. lia.
    + replace (S k - n) with (S (k - n)) by lia. apply St. lia.
  - intros k L. destruct (Nat.leb_spec (n + k) n) as [Q|Q]; [assert (k = 0) as -> by lia; rewrite Nat.add_0_r; exact En|f_equal; lia].
Qed.
Theorem caused_from g M p c : Goes g M -> Caused g M p c -> 0 < ca_read c -> exists G n, PHist G (n + M) /\ (forall k, k <= M -> G (n + k) = g k) /\ Caused G (n + M) p (Cause (ca_src c) (n + ca_read c) (n + ca_made c)).
Proof.
  intros H (E & Lm & (A & A') & (D & D') & O) Z. destruct (goes_from g M H) as (G & n & PH & Eq). exists G, n. split; [exact PH|]. split; [exact Eq|]. pose proof (phist_goes _ _ PH) as Go.
  assert (Lt : ca_read c < ca_made c) by lia. unfold Caused, First. cbn [ca_src ca_read ca_made]. rewrite (Eq (ca_made c)), (Eq (ca_read c)) by lia. split; [exact E|]. split; [lia|]. split; [split; [exact A|]|split; [split; [exact D|]|lia]]; intros i Li.
  - destruct (Nat.le_gt_cases n i) as [Q|Q]; [replace i with (n + (i - n)) by lia; rewrite Eq by lia; apply A'; lia|]. pose proof (proj1 (lens_mono G (n + M) i (n + 0) Go ltac:(lia))) as Y. rewrite Eq in Y by lia. specialize (A' 0 ltac:(lia)). cbv beta in A'. lia.
  - destruct (Nat.le_gt_cases n i) as [Q|Q]; [replace i with (n + (i - n)) by lia; rewrite Eq by lia; apply D'; lia|]. pose proof (proj2 (lens_mono G (n + M) i (n + 0) Go ltac:(lia))) as Y. rewrite Eq in Y by lia. specialize (D' 0 ltac:(lia)). cbv beta in D'. lia.
Qed.

(** ** What was there at which moment (IV963, IV964, IV965)
    [DShown p l]: what the execution [l] of the connection to the client says
    is what the state [p] has; [UShown]: the same for nginx. *)
Record DShown (p : plus) (l : list xev) : Prop := mkDShown {
  ds_run : XRun ck sd l (replay l);
  ds_sent : outs ToClient l = firstn (pl_out K p) (p_out (hp (pl_t K p)));        (* of what HAProxy generated: what it sent *)
  ds_here : ins ToClient l = c_got (t_k K (pl_t K p));
  ds_asked : outs ToServer l = h_c K (t_e K (pl_t K p));
  ds_gens : length (gens l) = gen_out p;
  ds_gen : forall q rd, nth_error (gens l) q = Some rd -> exists x, nth_error (wrote (pl_t K p)) q = Some x /\ ri_group rd = ev_no x /\ ri_text rd = at_place (p_out (hp (pl_t K p))) (ev_at x) /\ ri_at rd = fst (ev_at x);
  ds_reads : length (reads_in l) = length (c_log (t_k K (pl_t K p)));
  ds_shut : Closes l <-> pl_shut K p = true;
  ds_end : Sees l <-> pl_ceof K p = true }.
Record UShown (p : plus) (l : list xev) : Prop := mkUShown {
  us_run : XRun cd su l (replay l);
  us_sent : outs ToClient l = i_wire (x_i (nx (pl_t K p)));
  us_here : ins ToClient l = p_in (hp (pl_t K p));
  us_asked : outs ToServer l = sent_of K (h_s K (t_e K (pl_t K p)));
  us_gens : map (fun r => (ri_group r, ri_text r)) (gens l) = map (fun te => (t_no te, t_txt te)) (x_e (nx (pl_t K p)));
  us_reads : length (reads_in l) = length (lr (pl_t K p));
  us_shut : Closes l <-> Closed_w (nx (pl_t K p));
  us_end : Sees l <-> pl_eof K p = true }.
Lemma num_len {A : Type} (l : list A) : length (num l) = length l. Proof. unfold num. rewrite length_combine, length_seq. apply Nat.min_id. Qed.
Theorem d_shows p l : PRun p -> Env2 (pl_t K p) -> DSide p l -> DShown p l.
Proof.
  intros R E (es & Wa & A). pose proof (trun_p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as Rt. pose proof (side_shows ck sd rqs head_size es _ _ l _ A) as (S1 & (S2 & _) & (S4 & S5) & (_ & S7 & S8) & S9 & S10).
  assert (F : Fits rqs head_size es (sent_count K B p)) by (eapply fits_s; [..|exact R|exact E|exact Wa]; eassumption).
  assert (Le : length es = length (wrote (pl_t K p))) by (eapply des_len; eassumption). assert (Pl : HapRelay.Run 0 (map ev_at (wrote (pl_t K p))) (length (p_out (hp (pl_t K p))))) by (eapply places_p; eassumption).
  assert (Tx : forall k it, nth_error es k = Some it -> exists x, nth_error (wrote (pl_t K p)) k = Some x /\ i_no it = ev_no x /\ i_txt it = at_place (p_out (hp (pl_t K p))) (ev_at x)) by (intros k it Ek; destruct (forall2_at _ _ _ Wa k it Ek) as (x & Ex & (N & _ & T & _)); eauto).
  assert (Rr : RR es = p_out (hp (pl_t K p))) by (eapply all_written; [exact Pl|]; apply forall2_nth; [rewrite length_map; exact Le|]; intros k x Ex; destruct (forall2_fwd _ _ _ Wa k x Ex) as (it & Ek & (_ & _ & T & _)); exists (i_txt it); split; [exact (map_nth_error i_txt _ _ Ek)|exact T]).
  destruct (sc_writes _ _ _ _ _ _ (en_scene _ _ _ _ _ _ _ (e2_env _ _ _ _ _ _ _ E))) as (z' & Wr'). rewrite app_nil_r, xs_concat in Wr'. cbn [gof g_c] in Wr'.
  assert (Gt : starts (c_got (t_k K (pl_t K p))) (p_out (hp (pl_t K p)))) by (eapply t_got; eassumption). destruct Gt as (zg & Gt).
  destruct F as [_ _ _ _ [Lg _] _ [_ Lr]]. cbn [sent_count down_count u_sent u_wr u_ar u_gen u_rd] in *. rewrite Rr in S4, S5. rewrite tt_asks in S2.
  split; [exact S1|exact S4|rewrite S5; exact (front_is_ _ _ _ Gt)|rewrite S2; exact (front_is_ _ _ _ Wr')| | | |exact S9|].
  - rewrite S7, length_map, num_len, length_firstn. lia.
  - intros q rd Eq. rewrite S7, nth_error_map in Eq. destruct (nth_error (num (firstn (gen_out p) es)) q) as [(q', it)|] eqn:Ei; [|discriminate Eq]. injection Eq as <-.
    assert (Lq : q < length (firstn (gen_out p) es)) by (rewrite <- num_len; exact (nth_lt _ _ _ Ei)). destruct (nth_some _ _ Lq) as (it' & Eit). rewrite (num_nth _ _ _ Eit) in Ei. injection Ei as <- <-.
    rewrite nth_error_firstn in Eit. destruct (q <? gen_out p); [|discriminate Eit]. destruct (Tx q it' Eit) as (x & Ex & N & T). exists x. split; [exact Ex|]. cbn [ri_ ri_group ri_text ri_at fst snd]. split; [exact N|]. split; [exact T|].
    assert (Wi : DeltaDuo.W es q = stop 0 (firstn q (wrote (pl_t K p)))) by (eapply dw_is; [exact Rt|exact Wa]). rewrite Wi. symmetry. exact (run_start _ _ _ _ _ Pl Ex).
  - rewrite S8, length_map, num_len, length_firstn. lia.
  - rewrite S10. split; [intros (_ & Q); exact Q|]. intros Q. split; [|exact Q]. exact (proj1 (ah_ceof _ _ _ _ (ltac:(eapply ahead; eassumption) : Ahead K rp qs p) Q)).
Qed.
Theorem u_shows p l : PRun p -> Env2 (pl_t K p) -> USide p l -> UShown p l.
Proof.
  intros R E (ps & es & Ls & A). pose proof (trun_p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as Rt. pose proof (side_shows cd su ps head_size es _ _ l _ A) as (S1 & (S2 & _) & (S4 & S5) & (_ & S7 & S8) & S9 & S10).
  assert (F : Fits ps head_size es (up_count K qs (pl_t K p))) by (eapply fits_t; [..|exact Rt|exact E|exact Ls]; eassumption). pose proof (es_len K qs (pl_t K p) ps es Ls) as Le.
  assert (Rn : Run (t_e K (pl_t K p))) by (eapply DeltaTexts.t_run; exact Rt).
  destruct (texts_out V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ (elog_t K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp (pl_t K p) Rt)) as (y & Tx & _).
  destruct (eo_wire _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rn))) as (zw & W6). cbn [gof g_s g_n] in W6.
  assert (Rr : RR es = NgxInterim.texts (x_e (nx (pl_t K p)))) by (unfold RR; rewrite (items_texts _ _ _ (ls_item _ _ _ _ _ Ls)); reflexivity). assert (Tt : TT ps = concat (otexts K qs (pl_t K p))) by (unfold TT; rewrite (ls_text _ _ _ _ _ Ls); reflexivity).
  assert (Sf : exists y, concat (otexts K qs (pl_t K p)) = sent_of K (h_s K (t_e K (pl_t K p))) ++ y) by (eapply sent_front; eassumption). destruct Sf as (ys & Ys).
  destruct F as [_ _ _ _ [Lg _] _ [_ Lr]]. cbn [up_count u_sent u_wr u_ar u_gen u_rd] in *. rewrite Rr in S4, S5. rewrite Tt in S2.
  split; [exact S1|rewrite S4; exact (front_is_ _ _ _ Tx)|rewrite S5; rewrite W6, <- app_assoc in Tx; exact (front_is_ _ _ _ Tx)|rewrite S2; exact (front_is_ _ _ _ Ys)| | |rewrite closed_is; exact S9|].
  - rewrite S7, <- Le, firstn_all, map_map. apply nums_map; [exact Le|]. intros k it te Ei Em. destruct (forall2_at _ _ _ (ls_item _ _ _ _ _ Ls) k it Ei) as (te' & Em' & (N & _ & T & _)). rewrite Em in Em'. injection Em' as <-. cbn [ri_ ri_group ri_text snd fst]. rewrite N, T. reflexivity.
  - rewrite S8, length_map, num_len, length_firstn. lia.
  - rewrite S10. split; [intros (_ & Q); exact Q|]. intros Q. split; [|exact Q]. apply closed_is. eapply eof_closed; eassumption.
Qed.
Theorem joint_shows g M J k : Dom g M -> JointRel g M J -> k <= M -> DShown (g k) (upto_k Client J k) /\ UShown (g k) (upto_k Origin J k).
Proof. intros D A L. pose proof (dom_run _ _ k D L) as R. pose proof (dm_env _ _ D k L) as E. split; [apply d_shows; [exact R|exact E|exact (jr_down _ _ _ A k L)]|apply u_shows; [exact R|exact E|exact (jr_up _ _ _ A k L)]]. Qed.

(** *** Generated after its source was read *)
Lemma gens_most g M k : Dom g M -> k <= M -> gen_out (g k) <= length (lw (pl_t K (g k))).
Proof. intros D L. unfold DeltaSent.gen_out. eapply Nat.le_trans; [apply started_le|]. unfold evs. rewrite length_map. apply le_n. Qed.
Lemma made_by g M p c k : Goes g M -> Caused g M p c -> k <= M -> p < length (lw (pl_t K (g k))) -> ca_made c <= k.
Proof. intros _ (_ & _ & (_ & A) & _) L Lp. destruct (Nat.le_gt_cases (ca_made c) k) as [|Q]; [assumption|]. specialize (A k Q). cbv beta in A. lia. Qed.
Theorem source_first g M J a e rd : Dom g M -> JointRel g M J -> Occurs_at J a e -> pc_side a = Client -> 0 < pc_part a -> In rd (ev_gens e) -> exists p c b e' r,
  nth_error (gens (upto_k Client J (pc_part a))) p = Some rd /\ nth_error (j_causes J) p = Some c /\ ca_made c <= pc_part a /\ (0 < ca_made c -> ca_read c < ca_made c) /\
  Occurs_at J b e' /\ pc_side b = Origin /\ pc_part b = ca_read c /\ In r (ev_reads e') /\ nth_error (reads_in (upto_k Origin J (ca_read c))) (ca_src c) = Some r /\ Prec b a.
Proof.
  intros D A (x & Ex & Ee) Sa Pk Ig. destruct a as [s k i]. cbn [pc_side pc_part pc_no] in *. subst s. pose proof (dm_hist _ _ D) as H. pose proof (jr_parts _ _ _ A) as Lp. pose proof (nth_lt _ _ _ Ex) as Lk. assert (Lk' : k <= M) by lia.
  assert (Kp : exists p, nth_error (gens (upto_k Client J k)) p = Some rd).
  { apply In_nth_error. unfold gens. apply in_flat_map. exists e. split; [|exact Ig]. unfold upto_k. apply in_concat. exists (fst x). split; [|exact (nth_error_In _ _ Ee)]. apply (in_map (of_side Client)). apply (nth_error_In _ k). rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r k)). exact Ex. }
  destruct Kp as (p & Ep). destruct (joint_shows g M J k D A Lk') as ([_ _ _ _ Lg _ _ _ _] & _). pose proof (nth_lt _ _ _ Ep) as L1. rewrite Lg in L1. pose proof (gens_most g M k D Lk') as L2.
  destruct (lens_mono g M k M H ltac:(lia)) as (L3 & _). pose proof (jr_all _ _ _ A) as Lc. destruct (nth_some (j_causes J) p ltac:(lia)) as (c & Ec). pose proof (jr_cause _ _ _ A p c Ec) as Cc. pose proof (made_by g M p c k H Cc Lk' ltac:(lia)) as Li.
  destruct Cc as (_ & _ & _ & (A4 & A5) & A6). cbv beta in A4, A5. assert (Rs : forall i, i <= M -> length (reads_in (upto_k Origin J i)) = length (lr (pl_t K (g i)))) by (intros i0 Li0; destruct (joint_shows g M J i0 D A Li0) as (_ & [_ _ _ _ _ X _ _]); exact X).
  destruct (nth_some (reads_in (upto_k Origin J (ca_read c))) (ca_src c) ltac:(rewrite Rs by lia; exact A4)) as (r & Er).
  destruct (in_part ev_reads Origin J (ca_read c) (ca_src c) r Er) as (n & e' & Oc & Ir); [intros i0 Li0; change (length (reads_in (upto_k Origin J i0)) <= ca_src c); rewrite Rs by lia; exact (A5 i0 Li0)|lia|].
  exists p, c, (Place Origin (ca_read c) n), e', r. split; [exact Ep|]. split; [exact Ec|]. split; [exact Li|]. split; [lia|]. split; [exact Oc|]. do 4 (split; [assumption || reflexivity|]). left. cbn. lia.
Qed.
(** From the start there is no response before the first step, and each one
    is read before it is generated, by the program too. *)
Corollary source_first_start g M J a e rd : PHist g M -> Dom g M -> JointRel g M J -> Occurs_at J a e -> pc_side a = Client -> In rd (ev_gens e) -> exists p c b e' r,
  nth_error (gens (upto_k Client J (pc_part a))) p = Some rd /\ nth_error (j_causes J) p = Some c /\ 0 < ca_read c < ca_made c /\ ca_made c <= pc_part a /\
  Occurs_at J b e' /\ pc_side b = Origin /\ pc_part b = ca_read c /\ In r (ev_reads e') /\ nth_error (reads_in (upto_k Origin J (ca_read c))) (ca_src c) = Some r /\ Prec b a.
Proof.
  intros G D A O Sa I. assert (Lp : 0 < pc_part a).
  { destruct (pc_part a) as [|k] eqn:Ep; [exfalso|lia]. destruct (joint_shows g M J 0 D A ltac:(lia)) as ([_ _ _ _ X _ _ _ _] & _). assert (Y : gen_out (g 0) = 0) by (rewrite (proj1 G); reflexivity). rewrite Y in X. destruct O as (z & Ez & Ee). rewrite Ep in Ez. rewrite Sa in Ee. unfold upto_k in X. destruct (j_parts J) as [|z0 zs]; [discriminate Ez|]. injection Ez as ->. cbn [firstn map concat] in X. rewrite app_nil_r in X.
    apply nth_error_In in Ee. assert (Q : In rd (gens (of_side Client z))) by (apply in_flat_map; eauto). change (fst z) with (of_side Client z) in X. destruct (gens (of_side Client z)); [destruct Q|discriminate X]. }
  destruct (source_first g M J a e rd D A O Sa Lp I) as (p & c & b & e' & r & X1 & X2 & X3 & _ & X). destruct (plain g M G) as (h & N & phi & Sh). destruct (joint_past_origins g M J h N phi p c G Sh A X2) as (Y & _). exists p, c, b, e', r. auto.
Qed.
(** *** Sent after it was generated (IV964, IV965)
    Each octet that a step sends belongs to one response; an earlier step
    generated this, from a message that was read before that. *)
Lemma sends_alone p p' : PStp p p' -> pl_out K p < pl_out K p' -> pl_t K p' = pl_t K p. Proof. intros S L. destruct S; cbn in *; auto; lia. Qed.
Theorem sent_later g M J k z : Dom g M -> JointRel g M J -> k < M -> length (outs ToClient (upto_k Client J k)) <= z < length (outs ToClient (upto_k Client J (S k))) -> exists p rd c,
  nth_error (gens (upto_k Client J (S k))) p = Some rd /\ ri_at rd <= z < ri_at rd + length (ri_text rd) /\ nth_error (outs ToClient (upto_k Client J (S k))) z = nth_error (ri_text rd) (z - ri_at rd) /\
  nth_error (j_causes J) p = Some c /\ ca_read c <= ca_made c <= k /\
  forall p' rd', nth_error (gens (upto_k Client J (S k))) p' = Some rd' -> ri_at rd' <= z < ri_at rd' + length (ri_text rd') -> p' = p.
Proof.
  intros D A Lk Lz. pose proof (dm_hist _ _ D) as H. destruct (joint_shows g M J k D A ltac:(lia)) as ([_ O1 _ _ _ _ _ _ _] & _). destruct (joint_shows g M J (S k) D A Lk) as ([_ O2 _ _ G2 G3 _ _ _] & _).
  pose proof (dom_run _ _ k D ltac:(lia)) as R1. pose proof (dom_run _ _ (S k) D Lk) as R2.
  assert (Lo1 : pl_out K (g k) <= length (p_out (hp (pl_t K (g k))))) by (apply (ah_out _ _ _ _ (ltac:(eapply ahead; eassumption) : Ahead K rp qs (g k)))). assert (Lo2 : pl_out K (g (S k)) <= length (p_out (hp (pl_t K (g (S k)))))) by (apply (ah_out _ _ _ _ (ltac:(eapply ahead; eassumption) : Ahead K rp qs (g (S k))))).
  rewrite O1, O2, !length_firstn in Lz. pose proof (sends_alone _ _ (proj2 H k Lk) ltac:(lia)) as Et.
  assert (Pl : HapRelay.Run 0 (map ev_at (wrote (pl_t K (g (S k))))) (length (p_out (hp (pl_t K (g (S k))))))) by (eapply places_p; eassumption).
  destruct (run_owner _ _ _ z Pl ltac:(lia)) as (p & x & Ex & Lx & Un). pose proof (proj2 (started_is _ (pl_out K (g (S k))) _ _ Pl p x Ex) ltac:(lia)) as Lp. fold (gen_out (g (S k))) in Lp. rewrite <- G2 in Lp.
  destruct (nth_some _ _ Lp) as (rd & Er). destruct (G3 p rd Er) as (x' & Ex' & _ & T & At). rewrite Ex in Ex'. injection Ex' as <-.
  pose proof (HapInterim.run_le _ _ _ Pl (ev_at x) (in_map ev_at _ _ (nth_error_In _ _ Ex))) as Lx2.
  assert (Tl : length (ri_text rd) = snd (ev_at x) - fst (ev_at x)) by (rewrite T; apply place_length; lia).
  assert (Lc : p < length (lw (pl_t K (g k)))) by (rewrite <- Et; unfold evs in Ex; pose proof (nth_lt _ _ _ Ex) as Q; rewrite length_map in Q; exact Q).
  destruct (lens_mono g M k M H ltac:(lia)) as (L3 & _). pose proof (jr_all _ _ _ A) as La. destruct (nth_some (j_causes J) p ltac:(lia)) as (c & Ec). pose proof (jr_cause _ _ _ A p c Ec) as Cc. pose proof (made_by g M p c k H Cc ltac:(lia) Lc) as Li. pose proof (proj1 (read_made _ _ _ _ Cc)) as Li'.
  exists p, rd, c. split; [exact Er|]. split; [lia|]. split; [|split; [exact Ec|split; [lia|]]].
  - rewrite O2, T, At. unfold at_place. rewrite !nth_error_firstn, nth_error_skipn. rewrite (proj2 (Nat.ltb_lt _ _)), (proj2 (Nat.ltb_lt _ _)) by lia. f_equal. lia.
  - intros p' rd' Er' Lr. destruct (G3 p' rd' Er') as (x' & Ex' & _ & T' & At'). apply (Un p' x' Ex'). pose proof (HapInterim.run_le _ _ _ Pl (ev_at x') (in_map ev_at _ _ (nth_error_In _ _ Ex'))). rewrite T', place_length in Lr by lia. lia.
Qed.
(** *** Whose it is (IV965) *)
Theorem joint_linked g M J k p rd c : Dom g M -> JointRel g M J -> k <= M -> nth_error (gens (upto_k Client J k)) p = Some rd -> nth_error (j_causes J) p = Some c -> exists ru x te,
  nth_error (gens (upto_k Origin J k)) (ca_src c) = Some ru /\ nth_error (lw (pl_t K (g k))) p = Some (x, Some (ca_src c)) /\ nth_error (x_e (nx (pl_t K (g k)))) (ca_src c) = Some te /\ ev_fin x = t_fin te /\
  ri_group rd = ev_no x /\ ri_group ru = t_no te /\ ri_text ru = t_txt te /\ HccWhose.Forwarded K qs (gof K (t_e K (pl_t K (g k)))) (t_n K (pl_t K (g k))) (ri_group rd) (ri_group ru).
Proof.
  intros D A L Er Ec. pose proof (dm_hist _ _ D) as H. destruct (joint_shows g M J k D A L) as ([_ _ _ _ G2 G3 _ _ _] & [_ _ _ _ U5 _ _ _]). pose proof (trun_p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dom_run _ _ k D L)) as Rt. pose proof (dm_env _ _ D k L) as E.
  destruct (G3 p rd Er) as (x & Ex & N & _). apply evs_nth in Ex as (o & Ex). pose proof (jr_cause _ _ _ A p c Ec) as Cc. pose proof (made_by g M p c k H Cc L (nth_lt _ _ _ Ex)) as Li. destruct Cc as ((y & A5) & _).
  assert (Same : nth_error (lw (pl_t K (g k))) p = Some (y, Some (ca_src c))) by (destruct (logs_mono g M (ca_made c) k H ltac:(lia)) as ((z & Z) & _); rewrite Z; apply nth_old; exact A5).
  rewrite Ex in Same. injection Same as -> ->.
  destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (DeltaTexts.t_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp _ Rt)) as (Od & _). pose proof (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp _ Rt) as Nl.
  destruct (whose K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR on V Call Disp PCall KR Expects B K0 IRm BRm BRi CRm Xf CS qs [] (gof K (t_e K (pl_t K (g k)))) (t_n K (pl_t K (g k))) p y (ca_src c) Od Nl (en_scene _ _ _ _ _ _ _ (e2_env _ _ _ _ _ _ _ E)) Ex) as (n & Fw & (te & Em & Nk & _) & (_ & te' & r & Em' & _ & Fi & _)).
  rewrite Em in Em'. injection Em' as <-. pose proof (map_nth_error (fun te => (t_no te, t_txt te)) _ _ Em) as Eu. change (g_e K (gof K (t_e K (pl_t K (g k))))) with (x_e (nx (pl_t K (g k)))) in Eu. rewrite <- U5, nth_error_map in Eu.
  destruct (nth_error (gens (upto_k Origin J k)) (ca_src c)) as [ru|] eqn:Eq; [|discriminate Eu]. injection Eu as U1 U2. exists ru, y, te. split; [reflexivity|]. split; [exact Ex|]. split; [exact Em|]. split; [exact Fi|]. do 3 (split; [assumption|]). rewrite N, U1, Nk. exact Fw.
Qed.
(** *** Who sees an end has everything (IV966) *)
Theorem client_ends g M J k : Dom g M -> JointRel g M J -> k < M -> ~ Sees (upto_k Client J k) -> Sees (upto_k Client J (S k)) ->
  Closes (upto_k Client J k) /\ ins ToClient (upto_k Client J k) = outs ToClient (upto_k Client J k) /\ outs ToClient (upto_k Client J k) = p_out (hp (pl_t K (g k))) /\
  forall i, k <= i <= M -> outs ToClient (upto_k Client J i) = outs ToClient (upto_k Client J k) /\ p_out (hp (pl_t K (g i))) = p_out (hp (pl_t K (g k))).
Proof.
  intros D A Lk N1 N2. pose proof (dm_hist _ _ D) as H. destruct (joint_shows g M J k D A ltac:(lia)) as ([_ O1 I1 _ _ _ _ C1 E1] & _). destruct (joint_shows g M J (S k) D A Lk) as ([_ _ _ _ _ _ _ _ E2] & _). rewrite E1 in N1. apply E2 in N2.
  assert (Ah : Ahead K rp qs (g k)) by (eapply ahead; [..|exact (dom_run _ _ k D ltac:(lia))]; eassumption).
  assert (X : pl_shut K (g k) = true /\ c_got (t_k K (pl_t K (g k))) = p_out (hp (pl_t K (g k)))) by (pose proof (proj2 H k Lk) as S0; clear - S0 N1 N2; destruct S0; cbn in *; try (destruct (N1 N2)); auto). destruct X as (X1 & X2).
  destruct (ah_shut _ _ _ _ Ah X1) as (_ & X3). assert (O1' : outs ToClient (upto_k Client J k) = p_out (hp (pl_t K (g k)))) by (rewrite O1, X3; apply firstn_all).
  split; [apply C1; exact X1|]. split; [rewrite I1, X2; symmetry; exact O1'|]. split; [exact O1'|].
  assert (St : forall i, k <= i <= M -> pl_shut K (g i) = true /\ p_out (hp (pl_t K (g i))) = p_out (hp (pl_t K (g k))) /\ pl_out K (g i) = pl_out K (g k)).
  { intros i (Li & Lm). induction Li as [|i Li IH]; [auto|]. destruct (IH ltac:(lia)) as (B1 & B2 & B3). assert (Y : pl_shut K (g (S i)) = true /\ p_out (hp (pl_t K (g (S i)))) = p_out (hp (pl_t K (g i))) /\ pl_out K (g (S i)) = pl_out K (g i)) by (eapply shut_stays; [..|exact (dom_run _ _ i D ltac:(lia))|exact (proj2 H i ltac:(lia))|exact B1]; eassumption). destruct Y as (Y1 & -> & ->). auto. }
  intros i Li. destruct (St i Li) as (_ & B2 & B3). split; [|exact B2]. destruct (joint_shows g M J i D A ltac:(lia)) as ([_ -> _ _ _ _ _ _ _] & _). rewrite O1, B2, B3. reflexivity.
Qed.
Theorem proxy_ends g M J k : Dom g M -> JointRel g M J -> k < M -> ~ Sees (upto_k Origin J k) -> Sees (upto_k Origin J (S k)) ->
  Closes (upto_k Origin J k) /\ ins ToClient (upto_k Origin J k) = outs ToClient (upto_k Origin J k) /\ outs ToClient (upto_k Origin J k) = i_wire (x_i (nx (pl_t K (g k)))) /\
  forall i, k <= i <= M -> outs ToClient (upto_k Origin J i) = outs ToClient (upto_k Origin J k).
Proof.
  intros D A Lk N1 N2. pose proof (dm_hist _ _ D) as H. destruct (joint_shows g M J k D A ltac:(lia)) as (_ & [_ O1 I1 _ _ _ C1 E1]). destruct (joint_shows g M J (S k) D A Lk) as (_ & [_ O2 _ _ _ _ _ E2]). rewrite E1 in N1. apply E2 in N2.
  assert (X : Closed_w (nx (pl_t K (g k))) /\ p_in (hp (pl_t K (g k))) = i_wire (x_i (nx (pl_t K (g k)))) /\ pl_t K (g (S k)) = pl_t K (g k)) by (pose proof (proj2 H k Lk) as S0; clear - S0 N1 N2; destruct S0; cbn in *; try (destruct (N1 N2)); auto). destruct X as (X1 & X2 & X3).
  split; [apply C1; exact X1|]. split; [rewrite I1, O1; exact X2|]. split; [exact O1|].
  assert (St : forall i, S k <= i <= M -> pl_eof K (g i) = true /\ i_wire (x_i (nx (pl_t K (g i)))) = i_wire (x_i (nx (pl_t K (g k))))).
  { intros i (Li & Lm). induction Li as [|i Li IH]; [rewrite X3; auto|]. destruct (IH ltac:(lia)) as (B1 & B2). assert (Y : pl_eof K (g (S i)) = true /\ i_wire (x_i (nx (pl_t K (g (S i))))) = i_wire (x_i (nx (pl_t K (g i)))) /\ p_in (hp (pl_t K (g (S i)))) = p_in (hp (pl_t K (g i)))) by (eapply eof_stays; [..|exact (dom_run _ _ i D ltac:(lia))|exact (proj2 H i ltac:(lia))|exact B1]; eassumption). destruct Y as (Y1 & -> & _). auto. }
  intros i Li. destruct (Nat.eq_dec i k) as [->|Ne]; [reflexivity|]. destruct (St i ltac:(lia)) as (_ & B2). destruct (joint_shows g M J i D A ltac:(lia)) as (_ & [_ -> _ _ _ _ _ _]). rewrite O1. exact B2.
Qed.

(** ** A stretch without a new request
    The programs answer what they have; the client sends and reads nothing
    more, and neither server ends a request.  Then the domain asks nothing
    more of the steps.  (Used by [DeltaJointWit].) *)
Record Same (t t' : two_st K) : Prop := mkSame {
  sm_asked : length (h_c K (t_e K t')) = length (h_c K (t_e K t)); sm_sent : length (sent_of K (h_s K (t_e K t'))) = length (sent_of K (h_s K (t_e K t)));
  sm_done : u_done (down_count K B t') = u_done (down_count K B t) /\ u_body (down_count K B t') = u_body (down_count K B t);
  sm_lives : length (j_lives (nj K (t_e K t'))) = length (j_lives (nj K (t_e K t))) /\ NgxFate.working (nj K (t_e K t')) = NgxFate.working (nj K (t_e K t));
  sm_read : t_k K t' = t_k K t }.
Definition Unanswered (t : two_st K) : Prop := u_done (down_count K B t) = 0 /\ length (j_lives (nj K (t_e K t))) = 0.
Lemma calm_follows p p' : Same (pl_t K p) (pl_t K p') -> Unanswered (pl_t K p) -> Stays K qs (pl_t K p') -> DFol K B qs p p' /\ UFol K qs p p'.
Proof.
  intros [A1 A2 (A3 & A4) (A5 & A6) _] (U1 & U2) St. split; split; cbn [sent_count down_count u_done u_body] in *; auto; try lia; try (intros; lia).
  split; auto; intros; lia.
Qed.
Lemma grew_both {A : Type} (l l1 l2 : list A) : grew l l1 -> grew l1 l2 -> l2 = l -> l1 = l.
Proof. intros (a & ->) (b & ->) E. rewrite <- app_assoc in E. rewrite <- (app_nil_r l) in E at 2. apply app_inv_head, app_eq_nil in E as (-> & _). apply app_nil_r. Qed.
Lemma same_between t t1 t' : TRun t -> Env2 t -> wait_on t t1 -> wait_on t1 t' -> Same t t' -> Stays K qs t' -> Same t t1 /\ Stays K qs t1.
Proof.
  intros R E W1 W2 [A1 A2 (A3 & A4) (A5 & A6) A7] St. destruct (wait_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs [] cx rp _ _ R E W1) as (R1 & E1). destruct (wait_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs [] cx rp _ _ R1 E1 W2) as (R2 & E2).
  assert (St1 : Stays K qs t1).
  { assert (X : exists o, otexts K qs t' = otexts K qs t1 ++ o) by (eapply texts_on; eassumption). destruct X as (o & Eo). intros x a c I. apply St. rewrite Eo. apply in_or_app. now left. }
  split; [|exact St1].
  pose proof (goes_on K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR on V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf CS qs [] cx rp) as Go.
  pose proof (Go t t1 R E W1 St1) as (I1 & _ & _ & _ & _ & _ & I7 & _). pose proof (Go t1 t' R1 E1 W2 St) as (J1 & _ & _ & _ & _ & _ & J7 & _). cbv zeta in *. cbn [up_count u_sent u_done u_body u_at] in *. unfold Onward in I7, J7.
  assert (L1 : later K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp t t1) by (eapply wait_later; eassumption). assert (L2 : later K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp t1 t') by (eapply wait_later; eassumption).
  assert (C1 : DeltaLead.Before (count_of K B t) (count_of K B t1)) by (eapply count_before; eassumption). assert (C2 : DeltaLead.Before (count_of K B t1) (count_of K B t')) by (eapply count_before; eassumption).
  destruct C1 as (H1 & _ & H3), C2 as (G1 & _ & G3). cbn [down_count count_of DeltaLead.n_sent DeltaLead.n_in DeltaLead.n_done DeltaLead.n_body DeltaLead.n_at u_done u_body] in *.
  assert (Q1' : grew (c_got (t_k K t)) (c_got (t_k K t1)) /\ grew (c_log (t_k K t)) (c_log (t_k K t1))) by (assert (X : grew (p_out (hp t)) (p_out (hp t1)) /\ grew (wrote t) (wrote t1) /\ grew (c_got (t_k K t)) (c_got (t_k K t1)) /\ grew (c_log (t_k K t)) (c_log (t_k K t1))) by (eapply grows_d; eassumption); tauto).
  assert (Q2' : grew (c_got (t_k K t1)) (c_got (t_k K t')) /\ grew (c_log (t_k K t1)) (c_log (t_k K t'))) by (assert (X : grew (p_out (hp t1)) (p_out (hp t')) /\ grew (wrote t1) (wrote t') /\ grew (c_got (t_k K t1)) (c_got (t_k K t')) /\ grew (c_log (t_k K t1)) (c_log (t_k K t'))) by (eapply grows_d; eassumption); tauto).
  destruct Q1' as (Q3 & Q4), Q2' as (Q5 & Q6).
  split; [lia|lia| | |].
  - cbn [down_count u_done u_body]. destruct H3 as [|(X0 & [(X & _)|(X & X')])], G3 as [|(Y0 & [(Y & _)|(Y & Y')])]; try lia; split; try lia; congruence.
  - destruct I7 as [|(X0 & [(X & _)|(X & X')])], J7 as [|(Y0 & [(Y & _)|(Y & Y')])]; try lia; split; try lia; congruence.
  - pose proof (grew_both _ _ _ Q3 Q5 (f_equal c_got A7)) as E3. pose proof (grew_both _ _ _ Q4 Q6 (f_equal c_log A7)) as E4. destruct (t_k K t), (t_k K t1). cbn in *. congruence.
Qed.
(** A step of the smaller run, by one more look of HAProxy's parser at most. *)
Lemma step_carried p t' : PRun p -> TStep (pl_t K p) t' -> t_k K t' = t_k K (pl_t K p) -> exists p1 p', (p1 = p \/ PStp p p1) /\ pl_t K p1 = pl_t K p /\ PStp p1 p' /\ pl_t K p' = t' /\
  (pl_out K p1 = pl_out K p /\ pl_shut K p1 = pl_shut K p /\ pl_eof K p1 = pl_eof K p) /\ pl_out K p' = pl_out K p /\ pl_shut K p' = pl_shut K p /\ pl_eof K p' = pl_eof K p.
Proof.
  intros R S Ek. pose proof (trun_p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as Rt. pose proof (ah_out _ _ _ _ (ltac:(eapply ahead; eassumption) : Ahead K rp qs p)) as Lo. destruct p as [t up eof out sh cl ce]. cbn [pl_t pl_out pl_shut pl_eof] in *.
  assert (Mp : Moves (hp t) (hp t')) by (eapply prog_moves; eassumption). destruct Mp as [_ _ Mp]. assert (Lp : p_pos (hp t) <= length (p_in (hp t))) by (eapply places; eassumption).
  assert (A1 : exists up1, (up1 = up \/ PStp (Pl K t up eof out sh cl ce) (Pl K t up1 eof out sh cl ce)) /\ p_pos (hp t') <= p_pos (hp t) + up1).
  { destruct (Nat.le_gt_cases (p_pos (hp t')) (p_pos (hp t) + up)) as [Q|Q]; [exists up; auto|]. destruct Mp as [(E & _)|(m & u & rest & Rd & Eu & Dn0 & E & _)]; [lia|]. exists (length u). split; [right|lia].
    apply PLook with (m := m); [exact Rd|rewrite Eu, length_app; lia|]. rewrite Eu, firstn_app. replace (pred (length u) - length u) with 0 by lia. rewrite firstn_O, app_nil_r. apply (done_first _ _ _ _ Dn0). lia. }
  destruct A1 as (up1 & Q1' & L1). exists (Pl K t up1 eof out sh cl ce). eexists. split; [destruct Q1' as [->|Q1']; auto|]. split; [reflexivity|]. split; [apply PStep; [exact S|exact L1|rewrite Ek; lia|rewrite Ek; exact (proj1 Lo)]|]. cbn. auto 8.
Qed.
Lemma dom_snoc g M p : Dom g M -> PStp (g M) p -> Env2 (pl_t K p) -> DFol K B qs (g M) p -> UFol K qs (g M) p -> Dom (upto g M p) (S M) /\ Same_past g (upto g M p) M /\ upto g M p (S M) = p.
Proof.
  intros [(H0 & Hs) E St D U0] Sn E' F1 F2. assert (Sp : Same_past g (upto g M p) M) by (intros k L; apply upto_in; exact L). split; [|split; [exact Sp|apply upto_out]].
  assert (Lt : forall P : plus -> plus -> Prop, (forall k, k < M -> P (g k) (g (S k))) -> P (g M) p -> forall k, k < S M -> P (upto g M p k) (upto g M p (S k))).
  { intros P A1 A2 k L. destruct (Nat.eq_dec k M) as [->|N]; [rewrite upto_out, (upto_in g M p M) by lia; exact A2|rewrite !upto_in by lia; apply A1; lia]. }
  split; [split; [rewrite Sp by lia; exact H0|exact (Lt _ Hs Sn)]| |rewrite Sp by lia; exact St|exact (Lt _ D F1)|exact (Lt _ U0 F2)].
  intros k L. destruct (Nat.eq_dec k (S M)) as [->|N]; [rewrite upto_out; exact E'|rewrite Sp by lia; apply E; lia].
Qed.
Theorem calm_on g M t' : Dom g M -> wait_on (pl_t K (g M)) t' -> Same (pl_t K (g M)) t' -> Unanswered (pl_t K (g M)) -> Stays K qs t' -> exists g' M', M <= M' /\ Same_past g g' M /\ Dom g' M' /\ pl_t K (g' M') = t' /\
  pl_out K (g' M') = pl_out K (g M) /\ pl_shut K (g' M') = pl_shut K (g M) /\ pl_eof K (g' M') = pl_eof K (g M).
Proof.
  intros D W Sm Un St. set (t0 := pl_t K (g M)) in *. pose proof (trun_p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dom_run _ _ M D (le_n _))) as R0. pose proof (dm_env _ _ D M (le_n _)) as E0. fold t0 in R0, E0.
  assert (G : forall t1, wait_on t0 t1 -> wait_on t1 t' -> exists g' M', M <= M' /\ Same_past g g' M /\ Dom g' M' /\ pl_t K (g' M') = t1 /\ pl_out K (g' M') = pl_out K (g M) /\ pl_shut K (g' M') = pl_shut K (g M) /\ pl_eof K (g' M') = pl_eof K (g M)).
  2:{ apply (G t' W). apply W_here. }
  intros t1 W1. induction W1 as [|t1 t2 W1 IH Sx E2]; intros W2; [exists g, M; split; [apply le_n|]; split; [intros k _; reflexivity|auto 6]|].
  assert (W12 : wait_on t1 t') by (eapply wait_trans; [eapply W_step; [apply W_here|exact Sx|exact E2]|exact W2]). destruct (IH W12) as (g1 & M1 & L1 & Sp1 & D1 & T1 & O1 & O2 & O3). clear IH.
  destruct (same_between t0 t1 t' R0 E0 W1 W12 Sm St) as (Sm1 & St1). destruct (same_between t0 t2 t' R0 E0 (W_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W1 Sx E2) W2 Sm St) as (Sm2 & St2).
  assert (S12 : Same t1 t2) by (destruct Sm1 as [a1 a2 (a3 & a4) (a5 & a6) a7], Sm2 as [b1 b2 (b3 & b4) (b5 & b6) b7]; split; try split; congruence).
  assert (Un1 : Unanswered t1) by (destruct Un as (U1 & U2), Sm1 as [_ _ (a3 & _) (a5 & _) _]; split; congruence).
  assert (S11 : Same t1 t1) by (split; auto).
  pose proof (dom_run _ _ M1 D1 (le_n _)) as Rp. rewrite <- T1 in Sx. destruct (step_carried (g1 M1) t2 Rp Sx ltac:(rewrite T1; exact (sm_read _ _ S12))) as (p1 & p' & Q1' & Tp1 & Q2' & Tp' & (O4 & O5 & O6) & O7 & O8 & O9).
  assert (X : exists g2 M2, M1 <= M2 /\ Same_past g1 g2 M1 /\ Dom g2 M2 /\ g2 M2 = p1).
  { destruct Q1' as [->|Q1']; [exists g1, M1; split; [apply le_n|]; split; [intros k _; reflexivity|auto]|]. destruct (calm_follows (g1 M1) p1) as (F1 & F2); [rewrite Tp1, T1; exact S11|rewrite T1; exact Un1|rewrite Tp1, T1; exact St1|].
    destruct (dom_snoc g1 M1 p1 D1 Q1' ltac:(rewrite Tp1; exact (dm_env _ _ D1 M1 (le_n _))) F1 F2) as (Y1 & Y2 & Y3). exists (upto g1 M1 p1), (S M1). auto. }
  destruct X as (g2 & M2 & L2 & Sp2 & D2 & G2). subst p1. rewrite T1 in Tp1.
  destruct (calm_follows (g2 M2) p') as (F1 & F2); [rewrite Tp1, Tp'; exact S12|rewrite Tp1; exact Un1|rewrite Tp'; exact St2|].
  destruct (dom_snoc g2 M2 p' D2 Q2' ltac:(rewrite Tp'; exact E2) F1 F2) as (Y1 & Y2 & Y3). exists (upto g2 M2 p'), (S M2). split; [lia|]. split; [intros k L; rewrite Y2, Sp2, Sp1 by lia; reflexivity|]. split; [exact Y1|]. rewrite Y3. split; [exact Tp'|]. repeat split; congruence.
Qed.
End GEN.
