(** * SD-II-O, first round (file SOEvent): the events of a server run

    SD-II-N found ([SNConn.refuse_unconsumed], [SNConn.no_span_for],
    [SNConn.srun_refuse_wait_drain]) that an entry of the server's log and
    the octets it consumes are made in steps that need not coincide.  The
    representation here keeps them apart.  It is read off HF's own run
    ([HFServerConn.SRun]): each step is labelled by a function of the two
    states ([lab]), so a run and its trace are the same thing ([trun_srun],
    [srun_trun]) and nothing is assumed about the run.

    The records of a trace (SD352-A):
    - [procs]: the processing records, which are the server's log
      ([procs_log]);
    - [cons]: the consumption spans, octet offsets into what has come in;
      they are contiguous from 0 ([cons_contig]);
    - [mspans]: one span per processing record, its own consumption and
      the drain that follows it ([mstep]); [msgs]: the non-empty ones;
    - [answers]: the responses, by the index of the record they are for.

    What each kind of entry consumes (SD352-B to D), on every run from
    [HFServerConn.sfresh]:
    - [took_span]: a [Took] record consumes a non-empty span, and its
      octets are the request's ([HFOctets.ReqOctets]);
    - [refused_span]: a [Refused] record consumes nothing, or reads past
      the message at once and goes on reading;
    - [pass_span]: a drain consumes a non-empty span, makes no record, and
      follows a [Refused] record ([passing_refused]);
    - [idled_span]: an [Idled] record consumes nothing, is the last, and
      the server has halted.

    The responses (SD357-A): [answers_seq], they are for the records in
    the order of the log, 0, 1, 2, ...; [answer_after], each is for a record
    made before it. *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import Bytes Spec Exec HFContext HFOctets HFServerRead HFSeq HFServerConn HFConn.
From FvHttp Require Import SLHist SMCore SNSource.
Import ListNotations.

Local Abbreviation d0 := (0, 0).

(** ** SD352-A: events and traces *)
(* O-O1-6: [EvEarly i], a response written for request [i] before its
   record ([W_early], HF-R4): its own event, not [EvQuiet]. *)
Inductive sev := EvEntry (a : entry) (p q : nat) | EvPass (p q : nat) | EvAnswer (i : nat) | EvEarly (i : nat) | EvQuiet.

Definition pos (s : sconn) : nat := length (s_all s) - length (s_in s).

Definition lab (s s' : sconn) : sev :=
  match nth_error (s_log s') (length (s_log s)) with
  | Some a => EvEntry a (pos s) (pos s')
  | None => if pos s <? pos s' then EvPass (pos s) (pos s')
            else if s_done s <? s_done s' then EvAnswer (s_done s)
            else if length (s_pre s) <? length (s_pre s') then EvEarly (s_done s) else EvQuiet
  end.

Inductive TRun (c : scfg) (s : sconn) : list sev -> sconn -> Prop :=
| TR_here : TRun c s [] s
| TR_step l s1 s2 : TRun c s l s1 -> SStep c s1 s2 -> TRun c s (l ++ [lab s1 s2]) s2.

Theorem trun_srun c s l s' : TRun c s l s' -> SRun c s s'.
Proof. induction 1; [apply SR_here|eapply SR_step; eassumption]. Qed.

Theorem srun_trun c s s' : SRun c s s' -> exists l, TRun c s l s'.
Proof.
  induction 1 as [|s1 s2 _ [l IH] H]; [exists []; apply TR_here|].
  exists (l ++ [lab s1 s2]). exact (TR_step _ _ _ _ _ IH H).
Qed.

(** The records of a trace. *)
Definition pstep (m : list entry) (e : sev) : list entry := match e with EvEntry a _ _ => m ++ [a] | _ => m end.
Definition procs (l : list sev) : list entry := fold_left pstep l [].

Definition cstep (m : list (nat * nat)) (e : sev) : list (nat * nat) :=
  match e with EvEntry _ p q | EvPass p q => if p <? q then m ++ [(p, q)] else m | _ => m end.
Definition cons (l : list sev) : list (nat * nat) := fold_left cstep l [].

Definition upd_last (m : list (nat * nat)) (q : nat) : list (nat * nat) :=
  match rev m with [] => [] | (a, _) :: t => rev t ++ [(a, q)] end.
Definition mstep (m : list (nat * nat)) (e : sev) : list (nat * nat) :=
  match e with EvEntry _ p q => m ++ [(p, q)] | EvPass _ q => upd_last m q | _ => m end.
Definition mspans (l : list sev) : list (nat * nat) := fold_left mstep l [].
Definition msgs (l : list sev) : list (nat * nat) := filter (fun sp => fst sp <? snd sp) (mspans l).

Definition astep (m : list nat) (e : sev) : list nat := match e with EvAnswer i => m ++ [i] | _ => m end.
Definition answers (l : list sev) : list nat := fold_left astep l [].

Lemma procs_snoc l e : procs (l ++ [e]) = pstep (procs l) e.
Proof. unfold procs. rewrite fold_left_app. reflexivity. Qed.
Lemma cons_snoc l e : cons (l ++ [e]) = cstep (cons l) e.
Proof. unfold cons. rewrite fold_left_app. reflexivity. Qed.
Lemma mspans_snoc l e : mspans (l ++ [e]) = mstep (mspans l) e.
Proof. unfold mspans. rewrite fold_left_app. reflexivity. Qed.
Lemma answers_snoc l e : answers (l ++ [e]) = astep (answers l) e.
Proof. unfold answers. rewrite fold_left_app. reflexivity. Qed.

(** ** What a run keeps *)
Lemma sequence_suffix px lim lv x l m z : Sequence px lim lv x l m z -> exists u, x = u ++ z.
Proof.
  induction 1 as [x|x|x q r c l m z R _ _ [u IH]|x q r c R|x st a r l m z _ P _ [u IH]|x st a _|x st a _|x a|x q _].
  1,2,6,7,8,9: exists []; reflexivity.
  - apply req_octets in R as (v & -> & _). exists (v ++ u). rewrite IH, app_assoc. reflexivity.
  - apply req_octets in R as (v & -> & _). exists v. reflexivity.
  - destruct (passed_by_cut _ _ _ P) as (v & -> & _). exists (v ++ u). rewrite IH, app_assoc. reflexivity.
Qed.

Lemma reads1_suffix px lim lv m z o m' z' : Reads1 px lim lv m z o m' z' -> exists u, z = u ++ z'.
Proof.
  intros H. inversion H as [m0 z0|q r c m0 z0 R _|st a m0 z0 r F [[-> _]|[P _]]|z0 r P|z0 a _|q z0 _|q r c m0 z0 R _|q z0]; subst.
  - exists []; reflexivity.
  - apply req_octets in R as (v & -> & _). exists v. reflexivity.
  - exists []; reflexivity.
  - destruct (passed_by_cut _ _ _ P) as (v & -> & _). exists v. reflexivity.
  - destruct (passed_by_cut _ _ _ P) as (v & -> & _). exists v. reflexivity.
  - exists []; reflexivity.
  - exists []; reflexivity.
  - apply req_octets in R as (v & -> & _). exists v. reflexivity.
  - exists []; reflexivity.
Qed.

Lemma run_in c s : SRun c sfresh s -> exists u, s_all s = u ++ s_in s.
Proof. intros R. exact (sequence_suffix _ _ _ _ _ _ _ (si_reads _ _ (run_inv _ _ _ (fresh_inv c) R))). Qed.

Lemma pos_le s : (exists u, s_all s = u ++ s_in s) -> pos s + length (s_in s) = length (s_all s).
Proof. intros (u & E). unfold pos. rewrite E, length_app. lia. Qed.

Lemma nth_error_len {A : Type} (l : list A) : nth_error l (length l) = None.
Proof. apply nth_error_None. lia. Qed.

(** One step, by what it does to the records. *)
Inductive StepKind (c : scfg) (s1 s2 : sconn) : Prop :=
| SK_entry a b : s_log s2 = s_log s1 ++ [a] -> lab s1 s2 = EvEntry a (pos s1) (pos s2) ->
    Reads1 (k_proxy c) (k_lim c) (k_lv c) (s_mode s1) (s_in s1) (Some a) (s_mode s2) (s_in s2) ->
    Ends c (s_end s1) (s_in s1) a (s_mode s2) b -> s_all s2 = s_all s1 -> s_done s2 = s_done s1 -> StepKind c s1 s2
| SK_read : s_log s2 = s_log s1 -> Reads1 (k_proxy c) (k_lim c) (k_lv c) (s_mode s1) (s_in s1) None (s_mode s2) (s_in s2) ->
    s_all s2 = s_all s1 -> s_done s2 = s_done s1 ->
    (pos s1 < pos s2 /\ lab s1 s2 = EvPass (pos s1) (pos s2)) \/
    (pos s1 = pos s2 /\ lab s1 s2 = EvQuiet /\ (s_mode s2 = Halted \/ exists q, s_mode s2 = Bodying q)) -> StepKind c s1 s2
| SK_answer : s_log s2 = s_log s1 -> pos s2 = pos s1 -> s_done s2 = S (s_done s1) -> lab s1 s2 = EvAnswer (s_done s1) ->
    s_done s1 < length (s_log s1) -> (s_mode s2 = s_mode s1 \/ s_mode s2 = Halted) -> StepKind c s1 s2
| SK_other : s_log s2 = s_log s1 -> pos s2 = pos s1 -> s_done s2 = s_done s1 -> lab s1 s2 = EvQuiet ->
    (s_mode s2 = s_mode s1 \/ s_mode s2 = Halted) -> StepKind c s1 s2
| SK_early : s_log s2 = s_log s1 -> pos s2 = pos s1 -> s_done s2 = s_done s1 -> lab s1 s2 = EvEarly (s_done s1) ->
    (s_mode s2 = s_mode s1 \/ s_mode s2 = Halted) ->
    (exists q r t, s_mode s1 = Bodying q /\ s_done s1 = length (s_log s1) /\ s_pre s2 = s_pre s1 ++ [(r, t)]) -> StepKind c s1 s2.

Lemma lab_none s1 s2 : s_log s2 = s_log s1 -> nth_error (s_log s2) (length (s_log s1)) = None.
Proof. intros ->. apply nth_error_len. Qed.

Lemma lab_quiet s1 s2 : s_log s2 = s_log s1 -> pos s2 = pos s1 -> s_done s2 = s_done s1 -> s_pre s2 = s_pre s1 -> lab s1 s2 = EvQuiet.
Proof. intros L P D E. unfold lab. rewrite (lab_none _ _ L), P, D, E, !Nat.ltb_irrefl. reflexivity. Qed.
Lemma lab_early s1 s2 x : s_log s2 = s_log s1 -> pos s2 = pos s1 -> s_done s2 = s_done s1 -> s_pre s2 = s_pre s1 ++ [x] -> lab s1 s2 = EvEarly (s_done s1).
Proof.
  intros L P D E. unfold lab. rewrite (lab_none _ _ L), P, D, E, !Nat.ltb_irrefl, length_app.
  assert (X : length (s_pre s1) < length (s_pre s1) + length [x]) by (cbn; lia). apply Nat.ltb_lt in X. rewrite X. reflexivity.
Qed.
Lemma lab_answer s1 s2 : s_log s2 = s_log s1 -> pos s2 = pos s1 -> s_done s2 = S (s_done s1) -> lab s1 s2 = EvAnswer (s_done s1).
Proof.
  intros L P D. unfold lab. rewrite (lab_none _ _ L), P, D, Nat.ltb_irrefl.
  assert (X : s_done s1 < S (s_done s1)) by lia. apply Nat.ltb_lt in X. rewrite X. reflexivity.
Qed.

Theorem step_kind c s1 s2 : SRun c sfresh s1 -> SStep c s1 s2 -> StepKind c s1 s2.
Proof.
  intros R H. pose proof (pos_le _ (run_in _ _ R)) as P1.
  destruct H as [y E G|e E Ne|a m z b O Rd En|m z O Rd|a ws w k0 cl O L N Rp T Cc Cd To Sa|a ws w O L N Ls Rp Sw|q_ r_ t_ k_ cl O|v u L O|G|G].
  - assert (Pp : pos (mkSconn (s_all s1 ++ y) (s_in s1 ++ y) EOpen (s_log s1) (s_mode s1) (s_due s1) (s_done s1) (s_said s1) (s_out s1) (s_left s1) (s_write s1) (s_pre s1)) = pos s1)
      by (unfold pos in *; cbn; rewrite !length_app; lia).
    apply SK_other; cbn; try reflexivity; [exact Pp|apply lab_quiet; auto|left; reflexivity].
  - apply SK_other; cbn; try reflexivity; [apply lab_quiet; reflexivity|left; reflexivity].
  - apply (SK_entry c s1 _ a b); cbn; try reflexivity; [|exact Rd|exact En].
    unfold lab. cbn. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - apply SK_read; [reflexivity|exact Rd|reflexivity|reflexivity|].
    destruct (reads1_suffix _ _ _ _ _ _ _ _ Rd) as (u & Eu).
    set (s2 := mkSconn (s_all s1) z (s_end s1) (s_log s1) m (s_due s1) (s_done s1) (s_said s1) (s_out s1) (s_left s1) (s_write s1) (s_pre s1)).
    assert (Pz : pos s2 = pos s1 + length u) by (unfold pos in *; cbn; rewrite Eu, length_app in P1 |- *; lia).
    destruct u as [|b0 u].
    + right. cbn [length] in Pz. rewrite Nat.add_0_r in Pz. split; [lia|split; [apply lab_quiet; auto|]].
      cbn [app] in Eu. subst z. cbn [s_mode s2]. inversion Rd as [| | |z0 r0 P0 E1 E2 E3| | | |]; subst; [left; reflexivity| |right; eexists; reflexivity|left; reflexivity].
      destruct (passed_by_cut _ _ _ P0) as (v & Ev & Nv & _). destruct v as [|b1 v]; [contradiction|].
      apply (f_equal (@length byte)) in Ev. rewrite length_app in Ev. cbn [length] in Ev. lia.
    + left. cbn [length] in Pz. assert (X : pos s1 < pos s2) by lia. split; [exact X|].
      unfold lab. rewrite (lab_none s1 s2 eq_refl). apply Nat.ltb_lt in X. rewrite X. reflexivity.
  - apply SK_answer; cbn; try reflexivity; [apply lab_answer; reflexivity|apply nth_error_Some; rewrite N; discriminate|destruct cl; auto].
  - apply SK_answer; cbn; try reflexivity; [apply lab_answer; reflexivity|apply nth_error_Some; rewrite N; discriminate|auto].
  - (* HF-R4: an early response changes none of the three counts *)
    apply SK_early; cbn; try reflexivity; [eapply lab_early; reflexivity|destruct cl; auto|].
    exists q_, r_, t_. auto.
  - apply SK_other; cbn; try reflexivity; [apply lab_quiet; reflexivity|left; reflexivity].
  - apply SK_other; cbn; try reflexivity; [apply lab_quiet; reflexivity|right; reflexivity].
  - apply SK_other; cbn; try reflexivity; [apply lab_quiet; reflexivity|left; reflexivity].
Qed.

(** ** The processing records are the log *)
Theorem procs_log c l s : TRun c sfresh l s -> procs l = s_log s.
Proof.
  induction 1 as [|l s1 s2 T IH H]; [reflexivity|]. rewrite procs_snoc, IH.
  destruct (step_kind _ _ _ (trun_srun _ _ _ _ T) H) as [a b Lg Lb _ _ _ _|Lg _ _ _ [[_ Lb]|(_ & Lb & _)]|Lg _ _ Lb _ _|Lg _ _ Lb _|Lg _ _ Lb _ _]; rewrite Lb; cbn [pstep]; auto.
Qed.

(** ** The responses are for the records, in the order of the log *)
Theorem answers_seq c l s : TRun c sfresh l s -> answers l = seq 0 (s_done s).
Proof.
  induction 1 as [|l s1 s2 T IH H]; [reflexivity|]. rewrite answers_snoc, IH.
  destruct (step_kind _ _ _ (trun_srun _ _ _ _ T) H) as [a b _ Lb _ _ _ Dn|_ _ _ Dn [[_ Lb]|(_ & Lb & _)]|_ _ Dn Lb _ _|_ _ Dn Lb _|_ _ Dn Lb _ _]; rewrite Lb; cbn [astep]; rewrite ?Dn; auto.
  rewrite seq_S. reflexivity.
Qed.

Theorem answer_after c l1 i l2 s : TRun c sfresh (l1 ++ EvAnswer i :: l2) s -> i < length (procs l1).
Proof.
  intros T. remember (l1 ++ EvAnswer i :: l2) as l eqn:El. revert l1 l2 El.
  induction T as [|l s1 s2 T IH H]; intros l1 l2 El; [destruct l1; discriminate El|].
  destruct l2 as [|e l2] using rev_ind.
  - apply app_inj_tail in El as [-> E]. rewrite (procs_log _ _ _ T).
    destruct (step_kind _ _ _ (trun_srun _ _ _ _ T) H) as [a b _ Lb _ _ _ _|_ _ _ _ [[_ Lb]|(_ & Lb & _)]|_ _ _ Lb Lt _|_ _ _ Lb _|_ _ _ Lb _ _]; rewrite Lb in E; try discriminate E.
    injection E as <-. exact Lt.
  - rewrite app_comm_cons, app_assoc in El. apply app_inj_tail in El as [El _]. exact (IH _ _ El).
Qed.

(** ** Where an event sits in a run *)
Lemma trun_in c l s e : TRun c sfresh l s -> In e l ->
  exists l1 l2 s1 s2, l = l1 ++ e :: l2 /\ TRun c sfresh l1 s1 /\ SStep c s1 s2 /\ lab s1 s2 = e /\ SRun c s2 s.
Proof.
  induction 1 as [|l s1 s2 T IH H]; intros I; [destruct I|].
  apply in_app_or in I as [I|[E|[]]].
  - destruct (IH I) as (l1 & l2 & t1 & t2 & -> & T1 & H1 & L1 & R1). exists l1, (l2 ++ [lab s1 s2]), t1, t2.
    split; [rewrite <- app_assoc; reflexivity|]. split; [exact T1|]. split; [exact H1|]. split; [exact L1|]. exact (SR_step _ _ _ _ R1 H).
  - exists l, [], s1, s2. split; [rewrite E; reflexivity|]. split; [exact T|]. split; [exact H|]. split; [exact E|apply SR_here].
Qed.

Lemma srun_all c s s' : SRun c s s' -> exists t, s_all s' = s_all s ++ t.
Proof.
  induction 1 as [|s1 s2 _ [t IH] H]; [exists []; symmetry; apply app_nil_r|].
  destruct (sstep_out _ _ _ H) as [_ [t2 E]]. exists (t ++ t2). rewrite E, IH, app_assoc. reflexivity.
Qed.

(** The octets of [x] from [p], [n] of them. *)
Definition seg (x : bytes) (p n : nat) : bytes := firstn n (skipn p x).
Lemma seg_app x t p n : p + n <= length x -> seg (x ++ t) p n = seg x p n.
Proof.
  intros L. unfold seg. rewrite skipn_app. replace (p - length x) with 0 by lia. cbn [skipn].
  rewrite firstn_app, length_skipn. replace (n - (length x - p)) with 0 by lia. cbn [firstn]. apply app_nil_r.
Qed.
Lemma seg_mid v u z : seg (v ++ u ++ z) (length v) (length u) = u.
Proof. unfold seg. rewrite skipn_app, Nat.sub_diag, skipn_all. cbn [app skipn]. rewrite firstn_app, Nat.sub_diag, firstn_all. cbn [firstn]. apply app_nil_r. Qed.

(** A step that consumes [u] from [s_in s1]: its span, and its octets, in
    every later state. *)
Lemma consumed_seg c s1 s2 s u : SRun c sfresh s1 -> s_all s2 = s_all s1 -> s_in s1 = u ++ s_in s2 -> SRun c s2 s ->
  pos s2 = pos s1 + length u /\ pos s2 <= length (s_all s) /\ seg (s_all s) (pos s1) (length u) = u.
Proof.
  intros R1 A E R2. destruct (run_in _ _ R1) as (v & Ev). destruct (srun_all _ _ _ R2) as (t & Et).
  assert (P1 : pos s1 = length v) by (unfold pos; rewrite Ev, length_app; lia).
  assert (P2 : pos s2 = length v + length u) by (unfold pos; rewrite A, Ev, E, !length_app; lia).
  split; [lia|]. rewrite Et, A, Ev, E. split; [rewrite !length_app; lia|].
  rewrite P1, seg_app by (rewrite !length_app; lia). apply seg_mid.
Qed.

(** ** SD352-B: a [Took] record consumes the request's octets *)
Theorem took_span c l s q p p' : TRun c sfresh l s -> In (EvEntry (Took q) p p') l ->
  exists u cl, ReqOctets lenient_req u q cl /\ p < p' /\ p' = p + length u /\ p' <= length (s_all s) /\ seg (s_all s) p (length u) = u.
Proof.
  intros T I. destruct (trun_in _ _ _ _ T I) as (l1 & l2 & s1 & s2 & _ & T1 & H & Lb & R2).
  pose proof (trun_srun _ _ _ _ T1) as R1.
  destruct (step_kind _ _ _ R1 H) as [a b _ La Rd _ Al _|_ _ _ _ [[_ La]|(_ & La & _)]|_ _ _ La _ _|_ _ _ La _|_ _ _ La _ _]; rewrite Lb in La; try discriminate La.
  injection La as Ea Ep Eq; subst. inversion Rd as [|q0 r0 cl m0 z0 Rq _ E1 E2 E3 E4| | | | |q0 r0 cl m0 z0 Rq _ E1 E2 E3 E4|]; subst.
  (* HF-R4: the record is made from the start of the request, or once its
     content is in; either way the request's octets are consumed *)
  all: apply req_octets in Rq as (u & Eu & U); exists u, cl; split; [exact U|].
  all: destruct (consumed_seg _ _ _ _ _ R1 Al Eu R2) as (P & L & S); destruct U as [Nu _].
  all: assert (0 < length u) by (destruct u; [contradiction|cbn; lia]); split; [lia|]; auto.
Qed.

(** ** SD352-C: a [Refused] record consumes nothing, or the message at once *)
Theorem refused_span c l s st a p p' : TRun c sfresh l s -> In (EvEntry (Refused st a) p p') l ->
  p = p' \/ exists u, (forall z, PassedBy (k_proxy c) (u ++ z) z) /\ p < p' /\ p' = p + length u /\ p' <= length (s_all s) /\ seg (s_all s) p (length u) = u.
Proof.
  intros T I. destruct (trun_in _ _ _ _ T I) as (l1 & l2 & s1 & s2 & _ & T1 & H & Lb & R2).
  pose proof (trun_srun _ _ _ _ T1) as R1.
  destruct (step_kind _ _ _ R1 H) as [a0 b _ La Rd _ Al _|_ _ _ _ [[_ La]|(_ & La & _)]|_ _ _ La _ _|_ _ _ La _|_ _ _ La _ _]; rewrite Lb in La; try discriminate La.
  injection La as Ea Ep Eq; subst. inversion Rd as [|q0 r0 cl m0 z0 _ _|st0 a1 m0 z0 r0 F K E1 E2 E3 E4| | | | |]; subst.
  destruct K as [[E _]|[P _]].
  - left. unfold pos. rewrite E, Al. reflexivity.
  - right. destruct (passed_by_cut _ _ _ P) as (u & Eu & Nu & G). exists u. split; [exact G|].
    destruct (consumed_seg _ _ _ _ _ R1 Al Eu R2) as (Pp & L & S).
    assert (0 < length u) by (destruct u; [contradiction|cbn; lia]). split; [lia|]. auto.
Qed.

(** ** SD352-D: an [Idled] record consumes nothing *)
Theorem idled_span c l s m p p' : TRun c sfresh l s -> In (EvEntry (Idled m) p p') l -> p = p'.
Proof.
  intros T I. destruct (trun_in _ _ _ _ T I) as (l1 & l2 & s1 & s2 & _ & T1 & H & Lb & R2).
  pose proof (trun_srun _ _ _ _ T1) as R1.
  destruct (step_kind _ _ _ R1 H) as [a0 b _ La Rd _ Al _|_ _ _ _ [[_ La]|(_ & La & _)]|_ _ _ La _ _|_ _ _ La _|_ _ _ La _ _]; rewrite Lb in La; try discriminate La.
  injection La as Ea Ep Eq; subst. inversion Rd as [| | | |z0 a0 B| | |]; unfold pos; rewrite Al; congruence.
Qed.

(** ** SD352-C: a drain consumes a message and makes no record *)
Lemma passing_refused px lim lv x l z : Sequence px lim lv x l Passing z -> exists l0 st a, l = l0 ++ [Refused st a].
Proof.
  remember Passing as m eqn:Em. induction 1 as [x|x|x q r c l m z _ _ _ IH|x q r c _|x st a r l m z _ _ _ IH|x st a _|x st a _|x a|x q _]; try discriminate Em.
  - destruct (IH Em) as (l0 & st & a & ->). exists (Took q :: l0), st, a. reflexivity.
  - destruct (IH Em) as (l0 & st0 & a0 & ->). exists (Refused st a :: l0), st0, a0. reflexivity.
  - exists [], st, a. reflexivity.
Qed.

Theorem pass_span c l s p p' : TRun c sfresh l s -> In (EvPass p p') l ->
  (exists l1 l2 l0 st a, l = l1 ++ EvPass p p' :: l2 /\ procs l1 = l0 ++ [Refused st a]) /\
  exists u, (forall z, PassedBy (k_proxy c) (u ++ z) z) /\ p < p' /\ p' = p + length u /\ p' <= length (s_all s) /\ seg (s_all s) p (length u) = u.
Proof.
  intros T I. destruct (trun_in _ _ _ _ T I) as (k1 & k2 & s1 & s2 & Ek & T1 & H & Lb & R2).
  pose proof (trun_srun _ _ _ _ T1) as R1.
  destruct (step_kind _ _ _ R1 H) as [a0 b _ La Rd _ Al _|Lg Rd Al _ [[Lt La]|(_ & La & _)]|_ _ _ La _ _|_ _ _ La _|_ _ _ La _ _]; rewrite Lb in La; try discriminate La.
  injection La as Ep Eq; subst. inversion Rd as [m0 z0 E1 E2 E3|q0 r0 cl m0 z0 _ _|st0 a1 m0 z0 r0 _ _|z0 r0 P E1 E2| |q0 z0 _ E1 E2 E3| |q0 z0 E1 E2 E3].
  1,3,4: exfalso; unfold pos in Lt; rewrite Al in Lt; replace (s_in s2) with (s_in s1) in Lt by congruence; lia.
  split.
  - pose proof (si_reads _ _ (run_inv _ _ _ (fresh_inv c) R1)) as Sq. rewrite <- E1 in Sq.
    destruct (passing_refused _ _ _ _ _ _ Sq) as (l0 & st & a & El). exists k1, k2, l0, st, a. split; [reflexivity|].
    rewrite (procs_log _ _ _ T1). exact El.
  - destruct (passed_by_cut _ _ _ P) as (u & Eu & Nu & G). exists u. split; [exact G|].
    destruct (consumed_seg _ _ _ _ _ R1 Al Eu R2) as (Pp & L & S).
    assert (0 < length u) by (destruct u; [contradiction|cbn; lia]). split; [lia|]. auto.
Qed.

(** ** One message span per record *)
Lemma upd_last_snoc m a b q : upd_last (m ++ [(a, b)]) q = m ++ [(a, q)].
Proof. unfold upd_last. rewrite rev_app_distr. cbn [rev app]. rewrite rev_involutive. reflexivity. Qed.

Lemma nth_snoc_lt (m : list (nat * nat)) x j : j < length m -> nth j (m ++ [x]) d0 = nth j m d0.
Proof. intros L. apply app_nth1. exact L. Qed.
Lemma nth_snoc_eq (m : list (nat * nat)) x : nth (length m) (m ++ [x]) d0 = x.
Proof. rewrite app_nth2, Nat.sub_diag by lia. reflexivity. Qed.

Lemma contig_snoc m a b : Contig m -> (m = [] -> a = 0) -> (forall m' a' b', m = m' ++ [(a', b')] -> b' = a) -> Contig (m ++ [(a, b)]).
Proof.
  intros [C0 C] Z E. unfold Contig. rewrite length_app. cbn [length]. split.
  - intros _. destruct m as [|x m]; [cbn; exact (Z eq_refl)|]. cbn. apply C0. cbn. lia.
  - intros j L. destruct (Nat.lt_ge_cases (S j) (length m)) as [Lt|Ge].
    + rewrite !nth_snoc_lt by lia. exact (C j Lt).
    + assert (Ej : S j = length m) by lia. rewrite nth_snoc_lt by lia. rewrite Ej, nth_snoc_eq. cbn [fst].
      destruct (exists_last (l := m) ltac:(intros ->; cbn in Ej; lia)) as (m' & [a' b'] & Em).
      rewrite Em. rewrite Em, length_app in Ej. cbn [length] in Ej. replace j with (length m') by lia.
      rewrite nth_snoc_eq. exact (E _ _ _ Em).
Qed.

Lemma contig_upd m a b q : Contig (m ++ [(a, b)]) -> Contig (m ++ [(a, q)]).
Proof.
  intros [C0 C]. unfold Contig. rewrite length_app in *. cbn [length] in *. split.
  - intros L. specialize (C0 L). destruct m; exact C0.
  - intros j L. specialize (C j L). destruct (Nat.lt_ge_cases (S j) (length m)) as [Lt|Ge].
    + rewrite !nth_snoc_lt in * by lia. exact C.
    + assert (Ej : S j = length m) by lia. rewrite nth_snoc_lt in * by lia. rewrite Ej, nth_snoc_eq in *. exact C.
Qed.

Definition MInv (l : list sev) (s : sconn) : Prop :=
  length (mspans l) = length (s_log s) /\ Contig (mspans l) /\
  (forall j, S j < length (mspans l) -> fst (nth j (mspans l) d0) < snd (nth j (mspans l) d0)) /\
  (mspans l = [] -> pos s = 0) /\
  (forall m' a b, mspans l = m' ++ [(a, b)] -> a <= b /\ b = pos s /\ (a = b -> s_mode s = Passing \/ s_mode s = Halted)).

(** HF-R4: a record is made in [Reading], or in [Bodying q] *)
Lemma entry_live px lim lv m x a m' x' : Reads1 px lim lv m x (Some a) m' x' -> m = Reading \/ exists q, m = Bodying q.
Proof. intros H. inversion H; subst; eauto. Qed.

Lemma entry_empty px lim lv m x a m' : Reads1 px lim lv m x (Some a) m' x -> m' = Passing \/ m' = Halted.
Proof.
  intros H. inversion H as [|q r cl m0 z0 R _ E1 E2 E3 E4|st a0 m0 z0 r F [[_ N]|[P _]] E1 E2 E3 E4| |z0 a0 _ E1 E2 E3 E4| |q r cl m0 z0 R _ E1 E2 E3 E4|]; subst.
  1,5: apply req_octets in R as (u & Eu & Nu & _); destruct u as [|b u]; [contradiction|];
    apply (f_equal (@length byte)) in Eu; cbn [app length] in Eu; rewrite length_app in Eu; lia.
  - exact N.
  - destruct (passed_by_cut _ _ _ P) as (u & Eu & Nu & _). destruct u as [|b u]; [contradiction|].
    apply (f_equal (@length byte)) in Eu. cbn [app length] in Eu. rewrite length_app in Eu. lia.
  - right. reflexivity.
Qed.

Theorem minv_run c l s : TRun c sfresh l s -> MInv l s.
Proof.
  induction 1 as [|l s1 s2 T IH H].
  { split; [reflexivity|]. split; [split; [cbn; lia|cbn; lia]|]. split; [cbn; lia|]. split; [reflexivity|].
    intros m' a b E. destruct m'; discriminate E. }
  destruct IH as (Ln & Ct & Ne & Z & Lst). pose proof (trun_srun _ _ _ _ T) as R1.
  pose proof (pos_le _ (run_in _ _ R1)) as P1. pose proof (pos_le _ (run_in _ _ (SR_step _ _ _ _ R1 H))) as P2.
  unfold MInv. rewrite mspans_snoc.
  destruct (step_kind _ _ _ R1 H) as [a b Lg Lb Rd En Al Dn|Lg Rd Al Dn [[Lt Lb]|(Eq & Lb & M2)]|Lg Pp Dn Lb Lt M2|Lg Pp Dn Lb M2|Lg Pp Dn Lb M2 _]; rewrite Lb; cbn [mstep].
  - destruct (reads1_suffix _ _ _ _ _ _ _ _ Rd) as (u & Eu).
    assert (Ps : pos s2 = pos s1 + length u) by (unfold pos in *; rewrite Al, Eu, length_app in *; lia).
    pose proof (entry_live _ _ _ _ _ _ _ _ Rd) as Rm.
    assert (Ol : forall m' a' b', mspans l = m' ++ [(a', b')] -> a' < b').
    { intros m' a' b' E. destruct (Lst _ _ _ E) as (Le & _ & Nr). destruct (Nat.eq_dec a' b') as [->|N]; [|lia]. exfalso. destruct (Nr eq_refl) as [M|M]; destruct Rm as [Rm|[q Rm]]; congruence. }
    split; [rewrite Lg, !length_app, Ln; reflexivity|]. split.
    + apply contig_snoc; [exact Ct|intros E; exact (Z E)|intros m' a' b' E; exact (proj1 (proj2 (Lst _ _ _ E)))].
    + split; [|split; [intros E; destruct (mspans l); discriminate E|]].
      * intros j L. rewrite length_app in L. cbn [length] in L. rewrite nth_snoc_lt by lia.
        destruct (Nat.lt_ge_cases (S j) (length (mspans l))) as [L'|G]; [exact (Ne j L')|].
        destruct (exists_last (l := mspans l) ltac:(intros E; rewrite E in L; cbn in L; lia)) as (m' & [a' b'] & Em).
        pose proof (Ol _ _ _ Em) as O. rewrite Em in G, L |- *. rewrite length_app in G, L. cbn [length] in G, L.
        replace j with (length m') by lia. rewrite nth_snoc_eq. exact O.
      * intros m' a' b' E. apply app_inj_tail in E as [_ E]. injection E as <- <-. split; [lia|]. split; [reflexivity|].
        intros Eq. assert (u = []) by (destruct u; [reflexivity|cbn in Ps; lia]). subst u. cbn [app] in Eu. rewrite Eu in Rd.
        exact (entry_empty _ _ _ _ _ _ _ Rd).
  - inversion Rd as [m0 z0 E1 E2 E3|q0 r0 cl m0 z0 _ _|st0 a1 m0 z0 r0 _ _|z0 r0 P E1 E2| |q0 z0 _ E1 E2 E3| |q0 z0 E1 E2 E3].
    1,3,4: exfalso; unfold pos in Lt; rewrite Al in Lt; replace (s_in s2) with (s_in s1) in Lt by congruence; lia.
    assert (Nl : mspans l <> []).
    { pose proof (si_reads _ _ (run_inv _ _ _ (fresh_inv c) R1)) as Sq. replace (s_mode s1) with Passing in Sq by congruence.
      destruct (passing_refused _ _ _ _ _ _ Sq) as (l0 & st & a & El). intros E. rewrite E in Ln. rewrite El, length_app in Ln. cbn in Ln. lia. }
    destruct (exists_last Nl) as (m' & [a' b'] & Em). destruct (Lst _ _ _ Em) as (Le & Eb & _).
    rewrite Em, upd_last_snoc. rewrite Em in Ln, Ct, Ne. split; [rewrite Lg, <- Ln, !length_app; reflexivity|].
    split; [exact (contig_upd _ _ _ _ Ct)|]. split; [|split; [intros E; destruct m'; discriminate E|]].
    + intros j L. rewrite length_app in L. cbn [length] in L. rewrite nth_snoc_lt by lia. specialize (Ne j ltac:(rewrite length_app; cbn; lia)).
      rewrite nth_snoc_lt in Ne by lia. exact Ne.
    + intros m'' a0 b0 E. apply app_inj_tail in E as [_ E]. injection E as <- <-. split; [lia|]. split; [reflexivity|lia].
  - split; [rewrite Lg; exact Ln|]. split; [exact Ct|]. split; [exact Ne|]. split; [intros E; rewrite <- Eq; exact (Z E)|].
    intros m' a b E. destruct (Lst _ _ _ E) as (Le & Eb & Nr). split; [exact Le|]. split; [lia|].
    intros Eab. destruct M2 as [M|[q M]]; [right; exact M|]. exfalso. destruct (Nr Eab) as [M1|M1]; rewrite M1, M in Rd; inversion Rd.
  - split; [rewrite Lg; exact Ln|]. split; [exact Ct|]. split; [exact Ne|]. split; [intros E; rewrite Pp; exact (Z E)|].
    intros m' a b E. destruct (Lst _ _ _ E) as (Le & Eb & Nr). split; [exact Le|]. split; [lia|].
    intros Eab. destruct M2 as [M|M]; rewrite M; [exact (Nr Eab)|right; reflexivity].
  - split; [rewrite Lg; exact Ln|]. split; [exact Ct|]. split; [exact Ne|]. split; [intros E; rewrite Pp; exact (Z E)|].
    intros m' a b E. destruct (Lst _ _ _ E) as (Le & Eb & Nr). split; [exact Le|]. split; [lia|].
    intros Eab. destruct M2 as [M|M]; rewrite M; [exact (Nr Eab)|right; reflexivity].
  - split; [rewrite Lg; exact Ln|]. split; [exact Ct|]. split; [exact Ne|]. split; [intros E; rewrite Pp; exact (Z E)|].
    intros m' a b E. destruct (Lst _ _ _ E) as (Le & Eb & Nr). split; [exact Le|]. split; [lia|].
    intros Eab. destruct M2 as [M|M]; rewrite M; [exact (Nr Eab)|right; reflexivity].
Qed.

(** ** The messages: the non-empty spans, all but possibly the last *)
Lemma filter_id (f : nat * nat -> bool) m : (forall y, In y m -> f y = true) -> filter f m = m.
Proof. induction m as [|y m IH]; intros H; [reflexivity|]. cbn. rewrite (H y (or_introl eq_refl)), IH; [reflexivity|intros z I; exact (H z (or_intror I))]. Qed.

Theorem msgs_split c l s : TRun c sfresh l s ->
  (mspans l = [] /\ msgs l = []) \/
  exists m' x, mspans l = m' ++ [x] /\ ((msgs l = m' ++ [x] /\ fst x < snd x) \/ (msgs l = m' /\ fst x = snd x)).
Proof.
  intros T. destruct (minv_run _ _ _ T) as (_ & _ & Ne & _ & Lst). unfold msgs.
  destruct (mspans l) as [|y0 m0] eqn:E0; [left; split; reflexivity|]. right.
  destruct (exists_last (l := y0 :: m0) ltac:(discriminate)) as (m' & x & Ex). rewrite Ex in E0 |- *.
  exists m', x. split; [reflexivity|]. rewrite Ex in Ne.
  destruct x as [a b]. destruct (Lst m' a b Ex) as (Le & _ & _).
  assert (F : forall y, In y m' -> (fst y <? snd y) = true).
  { intros y I. apply Nat.ltb_lt. destruct (In_nth _ _ d0 I) as (j & Lj & <-).
    specialize (Ne j ltac:(rewrite length_app; cbn; lia)). rewrite nth_snoc_lt in Ne by exact Lj. exact Ne. }
  rewrite filter_app, (filter_id _ _ F). cbn [filter fst snd].
  destruct (Nat.eq_dec a b) as [->|N].
  - right. rewrite Nat.ltb_irrefl, app_nil_r. split; reflexivity.
  - left. assert (X : a < b) by lia. split; [|exact X]. apply Nat.ltb_lt in X. rewrite X. reflexivity.
Qed.

Lemma contig_prefix m x : Contig (m ++ [x]) -> Contig m.
Proof.
  intros [C0 C]. split.
  - intros L. specialize (C0 ltac:(rewrite length_app; cbn; lia)). rewrite nth_snoc_lt in C0 by exact L. exact C0.
  - intros j L. specialize (C j ltac:(rewrite length_app; cbn; lia)). rewrite !nth_snoc_lt in C by lia. exact C.
Qed.

(** What SD-II-N took as a premise of the record ([SNSource.WFrec], the
    reader's half) is a theorem here: on every run of HF the messages are
    contiguous from 0 and none is empty. *)
Theorem msgs_wf c l s : TRun c sfresh l s -> Contig (msgs l) /\ NonEmptyReads (msgs l).
Proof.
  intros T. pose proof (minv_run _ _ _ T) as (_ & Ct & Ne & _ & _).
  destruct (msgs_split _ _ _ T) as [[_ ->]|(m' & x & Em & [[-> Lt]|[-> _]])].
  - split; [split; cbn; lia|intros j L; cbn in L; lia].
  - rewrite Em in Ct, Ne. split; [exact Ct|]. intros j L. rewrite length_app in L. cbn [length] in L.
    destruct (Nat.lt_ge_cases (S j) (length (m' ++ [x]))) as [L'|G]; [exact (Ne j L')|].
    rewrite length_app in G. cbn [length] in G. replace j with (length m') by lia. rewrite nth_snoc_eq. exact Lt.
  - rewrite Em in Ct, Ne. split; [exact (contig_prefix _ _ Ct)|]. intros j L.
    specialize (Ne j ltac:(rewrite length_app; cbn; lia)). rewrite nth_snoc_lt in Ne by exact L. exact Ne.
Qed.

(** And the [j]-th message is the [j]-th record's. *)
Theorem msgs_records c l s j : TRun c sfresh l s -> j < length (msgs l) ->
  j < length (s_log s) /\ nth j (msgs l) d0 = nth j (mspans l) d0.
Proof.
  intros T L. pose proof (minv_run _ _ _ T) as (Ln & _). rewrite <- Ln.
  destruct (msgs_split _ _ _ T) as [[_ E]|(m' & x & Em & [[E _]|[E _]])]; rewrite E in L |- *; [cbn in L; lia| |]; rewrite Em.
  - split; [exact L|reflexivity].
  - rewrite length_app. split; [lia|]. rewrite nth_snoc_lt by exact L. reflexivity.
Qed.

(** ** SD359: the boundary candidate on the new records *)
Definition R1e (w : list (nat * nat)) (l : list sev) : Prop := R1p w (msgs l).

(** The records of SD-II-M and SD-II-N, read as processing records each
    with its own span. *)
Definition of_reads (a : entry) (r : list (nat * nat)) : list sev := map (fun x => EvEntry a (fst x) (snd x)) r.

Lemma mspans_of_reads a r acc : fold_left mstep (of_reads a r) acc = acc ++ r.
Proof.
  unfold of_reads. revert acc. induction r as [|[p q] r IH]; intros acc; [symmetry; apply app_nil_r|].
  cbn [map fold_left mstep fst snd]. rewrite (IH (acc ++ [(p, q)])), <- app_assoc. reflexivity.
Qed.

Theorem r1e_embed a w r : NonEmptyReads r -> (R1e w (of_reads a r) <-> R1p w r).
Proof.
  intros N. unfold R1e, msgs, mspans. rewrite mspans_of_reads. cbn [app].
  rewrite filter_id; [reflexivity|]. intros y I. apply Nat.ltb_lt. destruct (In_nth _ _ d0 I) as (j & Lj & <-). exact (N j Lj).
Qed.

(** Where a kept element of a list sits in its filter. *)
Lemma filter_keep (f : nat * nat -> bool) r j : j < length r -> f (nth j r d0) = true ->
  exists j', j' < length (filter f r) /\ nth j' (filter f r) d0 = nth j r d0 /\
    forall j1, j < j1 < length r -> f (nth j1 r d0) = true -> exists j1', j' < j1' < length (filter f r) /\ nth j1' (filter f r) d0 = nth j1 r d0.
Proof.
  revert j. induction r as [|x r IH]; intros j L F; [cbn in L; lia|].
  destruct j as [|j].
  - cbn in F |- *. rewrite F. exists 0. cbn. split; [lia|]. split; [reflexivity|].
    intros [|j1] L1 F1; [lia|]. cbn in L1, F1.
    assert (Ex : exists k, k < length (filter f r) /\ nth k (filter f r) d0 = nth j1 r d0).
    { destruct (IH j1 ltac:(lia) F1) as (k & Lk & Ek & _). exists k. auto. }
    destruct Ex as (k & Lk & Ek). exists (S k). cbn. split; [lia|exact Ek].
  - cbn in L, F. destruct (IH j ltac:(lia) F) as (j' & Lj & Ej & Mj). cbn [filter].
    destruct (f x) eqn:Fx.
    + exists (S j'). cbn [length nth]. split; [lia|]. split; [exact Ej|].
      intros [|j1] L1 F1; [lia|]. cbn in L1, F1. destruct (Mj j1 ltac:(lia) F1) as (k & Lk & Ek). exists (S k). cbn. split; [lia|exact Ek].
    + exists j'. split; [exact Lj|]. split; [exact Ej|].
      intros [|j1] L1 F1; [lia|]. cbn in L1, F1. exact (Mj j1 ltac:(lia) F1).
Qed.

Lemma r1e_of_reads a w r : R1e w (of_reads a r) <-> R1p w (filter (fun sp => fst sp <? snd sp) r).
Proof. unfold R1e, msgs, mspans. rewrite mspans_of_reads. reflexivity. Qed.

(** The historical units: PH-01, PH-09, PH-23 (requests) and PH-40
    (responses) carry over to the new records unchanged, with no premise
    on the record: each of the three facts names reads that are non-empty
    ([SLHist.inside] asks it of the inner span), and these survive the
    filter of [msgs]. *)
Theorem r1e_hist a w r : StartInside w r \/ TwoInOne w r \/ OneOverTwo w r -> ~ R1e w (of_reads a r).
Proof.
  intros H E0. pose proof (proj1 (r1e_of_reads a w r) E0) as E. clear E0. set (f := fun sp : nat * nat => fst sp <? snd sp) in E.
  destruct H as [(j & k & Lj & Lk & Nj & I)|[(k & j0 & j1 & (L0 & L1) & Lk & I0 & I1)|(j & k0 & k1 & Lk & Lj & I0 & I1)]].
  - destruct (filter_keep f r j Lj ltac:(apply Nat.ltb_lt; exact Nj)) as (j' & L' & E' & _).
    apply (start_inside_p w (filter f r)); [|exact E]. exists j', k. rewrite E'. auto.
  - destruct (filter_keep f r j0 ltac:(lia) ltac:(apply Nat.ltb_lt; exact (proj2 (proj2 I0)))) as (j0' & L0' & E0 & M).
    destruct (M j1 ltac:(lia) ltac:(apply Nat.ltb_lt; exact (proj2 (proj2 I1)))) as (j1' & L1' & E1).
    apply (two_in_one_p w (filter f r)); [|exact E]. exists k, j0', j1'. rewrite E0, E1. split; [lia|]. auto.
  - assert (Nj : fst (nth j r d0) < snd (nth j r d0)) by (destruct I0 as (A & B & C); lia).
    destruct (filter_keep f r j Lj ltac:(apply Nat.ltb_lt; exact Nj)) as (j' & L' & E' & _).
    apply (one_over_two_p w (filter f r)); [|exact E]. exists j', k0, k1. rewrite E'. auto.
Qed.

(** ** Spans are within what has been consumed *)
Lemma pos_step c s1 s2 : SRun c sfresh s1 -> SStep c s1 s2 -> pos s1 <= pos s2.
Proof.
  intros R H. destruct (step_kind _ _ _ R H) as [a b _ _ Rd _ Al _|_ _ _ _ [[Lt _]|(Eq & _ & _)]|_ Pp _ _ _ _|_ Pp _ _ _|_ Pp _ _ _ _]; try lia.
  destruct (reads1_suffix _ _ _ _ _ _ _ _ Rd) as (u & Eu). pose proof (pos_le _ (run_in _ _ R)) as P1.
  unfold pos in *. rewrite Al, Eu, length_app in *. lia.
Qed.

Theorem spans_le c l s : TRun c sfresh l s -> forall x, In x (mspans l) -> snd x <= pos s.
Proof.
  induction 1 as [|l s1 s2 T IH H]; [intros x []|]. intros x I. pose proof (trun_srun _ _ _ _ T) as R1.
  pose proof (pos_step _ _ _ R1 H) as Le. rewrite mspans_snoc in I.
  destruct (step_kind _ _ _ R1 H) as [a b _ Lb _ _ _ _|_ _ _ _ [[_ Lb]|(Eq & Lb & _)]|_ _ _ Lb _ _|_ _ _ Lb _|_ _ _ Lb _ _]; rewrite Lb in I; cbn [mstep] in I.
  - apply in_app_or in I as [I|[<-|[]]]; [specialize (IH x I); lia|cbn; lia].
  - destruct (exists_last (l := mspans l) ltac:(intros E; rewrite E in I; destruct I)) as (m' & [a' b'] & Em).
    rewrite Em, upd_last_snoc in I. apply in_app_or in I as [I|[<-|[]]]; [|cbn; lia].
    specialize (IH x ltac:(rewrite Em; apply in_or_app; left; exact I)). lia.
  - specialize (IH x I). lia.
  - specialize (IH x I). lia.
  - specialize (IH x I). lia.
  - specialize (IH x I). lia.
Qed.

(** Nothing has come: no message. *)
Corollary msgs_none c l s : TRun c sfresh l s -> s_all s = [] -> msgs l = [].
Proof.
  intros T E. destruct (msgs l) as [|x m] eqn:Em; [reflexivity|exfalso].
  destruct (msgs_wf _ _ _ T) as [_ N]. specialize (N 0 ltac:(rewrite Em; cbn; lia)). rewrite Em in N. cbn in N.
  assert (I : In x (mspans l)) by (assert (In x (msgs l)) as J by (rewrite Em; left; reflexivity); unfold msgs in J; apply filter_In in J; exact (proj1 J)).
  pose proof (spans_le _ _ _ T x I) as L. pose proof (pos_le _ (run_in _ _ (trun_srun _ _ _ _ T))) as P. rewrite E in P. cbn in P. lia.
Qed.

(** The server's half of a run of the whole connection. *)
Lemma jrun_srun cc d a b : JRun cc d a b -> SRun d (snd a) (snd b).
Proof. induction 1 as [|b1 b2 _ IH H]; [apply SR_here|]. destruct H; cbn in *; [exact IH|exact (SR_step _ _ _ _ IH H)]. Qed.
