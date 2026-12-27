(** * HS-V-C, HS581-HS585 (file HSSeam): the two seams, with the label prefixes kept

    HS-F241: [HSPair.split_both] hands back two states of one run and
    their order, but its statement keeps only the states - nothing says
    that the label lists of the two pieces are prefixes of the original
    run's.  Without that, later reasoning about the labels of one and the
    same execution cannot use the split.

    This file carries the prefix along.  [LPre a b] is "a is an initial
    segment of b"; [run_split_before_idle_pre] and
    [run_split_last_record_pre] are the two base splits of [HSBrief] and
    [HSSplit] with [LPre] added, proved by the same inductions, and
    [split_both_pre] is [HSPair.split_both] with
    [LPre lA lB /\ LPre lB l].

    HS-F242: [HSPair.inst_at_same] asks the two observations to agree at
    every index, which the connection's own 408 breaks at the last one.
    [inst_at_same_lt] asks it only below [i], which is where the
    judgement needs it. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop5 RResp5 HCCv1
  HSIdle HSClose HSFixed HSHccFix HSProjRead SORead HSBoth HSResolve HSSplit HSBrief HSPair HSAfter HSDomRun HSStatus HSFinal HSLow HSRegress HSLayout.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** Initial segments *)

Definition LPre {A} (a b : list A) : Prop := firstn (length a) b = a.

Lemma lpre_refl {A} (a : list A) : LPre a a.
Proof. unfold LPre. apply firstn_all. Qed.

Lemma lpre_snoc {A} (a : list A) (x : A) : LPre a (a ++ [x]).
Proof.
  unfold LPre. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. apply app_nil_r.
Qed.

Lemma lpre_len {A} (a b : list A) : LPre a b -> length a <= length b.
Proof.
  unfold LPre. intros H.
  pose proof (f_equal (@length A) H) as E. rewrite length_firstn in E. lia.
Qed.

Lemma lpre_trans {A} (a b c : list A) : LPre a b -> LPre b c -> LPre a c.
Proof.
  intros Hab Hbc. pose proof (lpre_len a b Hab) as Lab.
  unfold LPre in *.
  transitivity (firstn (length a) (firstn (length b) c)).
  - rewrite firstn_firstn.
    replace (Nat.min (length a) (length b)) with (length a) by lia. reflexivity.
  - rewrite Hbc. exact Hab.
Qed.

Lemma lpre_step {A} (a b : list A) (x : A) : LPre a b -> LPre a (b ++ [x]).
Proof. intros H. exact (lpre_trans a b (b ++ [x]) H (lpre_snoc b x)). Qed.

(** ** The two base splits, with the prefix kept *)

Theorem run_split_before_idle_pre c d l b (lg : list entry) (m : bytes) :
  STRun c d l b -> s_log (snd b) = lg ++ [Idled m] ->
  exists l0 b0, STRun c d l0 b0 /\ s_log (snd b0) = lg /\ JRun c d b0 b /\ LPre l0 l.
Proof.
  intros T. revert lg m.
  induction T as [|l b b' T IH H Dn]; intros lg m El.
  - cbn in El. destruct lg; discriminate El.
  - inversion H as [k0 k' s0 S1 B Fk|k0 s0 s' S1 B Fs]; subst; cbn [snd] in *.
    + destruct (IH lg m El) as (l1 & b1 & T1 & El1 & R1 & P1).
      exists l1, b1. split; [exact T1|]. split; [exact El1|].
      split; [exact (JR_step c d b1 (k0, s0) (k', s0) R1 H)|exact (lpre_step l1 l _ P1)].
    + destruct (HFLimits.sstep_log d s0 s' S1) as [E|(a & E)].
      * rewrite E in El. destruct (IH lg m El) as (l1 & b1 & T1 & El1 & R1 & P1).
        exists l1, b1. split; [exact T1|]. split; [exact El1|].
        split; [exact (JR_step c d b1 (k0, s0) (k0, s') R1 H)|exact (lpre_step l1 l _ P1)].
      * rewrite E in El. apply app_inj_tail in El. destruct El as (El & _).
        exists l, (k0, s0). split; [exact T|]. split; [exact El|].
        split; [exact (JR_step c d (k0, s0) (k0, s0) (k0, s') (JR_here c d (k0, s0)) H)
               |exact (lpre_snoc l _)].
Qed.

Theorem run_split_last_record_pre c d l b (cpre : list (nat * (nat * nat))) (i : nat) (sp : nat * nat) :
  STRun c d l b -> ic_ev l = cpre ++ [(i, sp)] ->
  exists l0 b0, STRun c d l0 b0 /\ ic_ev l0 = cpre /\ JRun c d b0 b /\ LPre l0 l.
Proof.
  intros T. revert cpre i sp.
  induction T as [|l b b' T IH H Dn]; intros cpre i sp Ec.
  - cbn in Ec. destruct cpre; discriminate Ec.
  - rewrite ic_ev_snoc in Ec. destruct (jlab b b') as [i0 a0 e0|] eqn:El.
    + apply app_inj_tail in Ec. destruct Ec as (<- & _).
      exists l, b. split; [exact T|]. split; [reflexivity|].
      split; [exact (JR_step c d b b b' (JR_here c d b) H)|exact (lpre_snoc l _)].
    + rewrite app_nil_r in Ec.
      destruct (IH cpre i sp Ec) as (l1 & b1 & T1 & Ec1 & R1 & P1).
      exists l1, b1. split; [exact T1|]. split; [exact Ec1|].
      split; [exact (JR_step c d b1 b b' R1 H)|exact (lpre_step l1 l _ P1)].
Qed.

(** ** Both seams at once, with both prefixes *)

Theorem split_both_pre c d l b (lg : list entry) (mm : bytes) (cpre : list (nat * (nat * nat))) (i : nat) (sp : nat * nat) :
  STRun c d l b -> s_log (snd b) = lg ++ [Idled mm] -> ic_ev l = cpre ++ [(i, sp)] ->
  exists lA bA lB bB,
    STRun c d lA bA /\ STRun c d lB bB /\ JRun c d bA bB /\ JRun c d bB b /\
    LPre lA lB /\ LPre lB l /\
    ((s_log (snd bA) = lg /\ ic_ev lB = cpre) \/ (ic_ev lA = cpre /\ s_log (snd bB) = lg)).
Proof.
  intros T. induction T as [|l b b' T IH H Dn]; intros El Ec.
  - cbn in El. destruct lg; discriminate El.
  - rewrite ic_ev_snoc in Ec. destruct (jlab b b') as [i0 a0 e0|] eqn:Ej.
    + apply app_inj_tail in Ec as (Ec & _).
      assert (Es : snd b' = snd b).
      { pose proof H as H0. destruct H0 as [k k' s S1 B1 F1|k s s' S1 B1 F1]; [reflexivity|].
        rewrite (jlab_same (k, s) (k, s') eq_refl) in Ej. discriminate Ej. }
      rewrite Es in El.
      destruct (run_split_before_idle_pre c d l b lg mm T El) as (l0 & b0 & T0 & E0 & R0 & P0).
      exists l0, b0, l, b. split; [exact T0|]. split; [exact T|]. split; [exact R0|].
      split; [exact (JR_step c d b b b' (JR_here c d b) H)|].
      split; [exact P0|]. split; [exact (lpre_snoc l _)|].
      left. split; [exact E0|exact Ec].
    + rewrite app_nil_r in Ec. pose proof H as H0.
      destruct H0 as [k k' s S1 B1 F1|k s s' S1 B1 F1]; cbn [fst snd] in *.
      * destruct (IH El Ec) as (lA & bA & lB & bB & TA & TB & RAB & RBe & PA & PB & D).
        exists lA, bA, lB, bB. split; [exact TA|]. split; [exact TB|]. split; [exact RAB|].
        split; [exact (JR_step c d bB (k, s) (k', s) RBe H)|].
        split; [exact PA|]. split; [exact (lpre_step lB l _ PB)|exact D].
      * destruct (HFLimits.sstep_log d s s' S1) as [Eq|(a & Ea)].
        { destruct (IH ltac:(cbn [snd]; rewrite <- Eq; exact El) Ec)
            as (lA & bA & lB & bB & TA & TB & RAB & RBe & PA & PB & D).
          exists lA, bA, lB, bB. split; [exact TA|]. split; [exact TB|]. split; [exact RAB|].
          split; [exact (JR_step c d bB (k, s) (k, s') RBe H)|].
          split; [exact PA|]. split; [exact (lpre_step lB l _ PB)|exact D]. }
        cbn [snd] in El. rewrite Ea in El. apply app_inj_tail in El as (El & _).
        destruct (run_split_last_record_pre c d l (k, s) cpre i sp T Ec) as (l1 & b1 & T1 & Ec1 & R1 & P1).
        exists l1, b1, l, (k, s). split; [exact T1|]. split; [exact T|]. split; [exact R1|].
        split; [exact (JR_step c d (k, s) (k, s) (k, s') (JR_here c d (k, s)) H)|].
        split; [exact P1|]. split; [exact (lpre_snoc l _)|].
        right. split; [exact Ec1|cbn [snd]; exact El].
Qed.

(** ** HS-F242: the index tables, with the premises only where they hold *)

Lemma recs_at_snoc_same (ce : list (nat * (nat * nat))) (i : nat) (sp : nat * nat) :
  RHccI.recs_at (ce ++ [(i, sp)]) i = RHccI.recs_at ce i ++ [sp].
Proof.
  unfold RHccI.recs_at. rewrite filter_app, map_app.
  cbn [filter fst]. rewrite Nat.eqb_refl. reflexivity.
Qed.

(** [HSPair.inst_at_same] asks the two tables to agree at every index.
    The connection's own 408 is filed at [i], and that is exactly where
    the agreement fails, so the premise cannot hold there.  Asking it
    only below [i] is enough for the conclusion the judgement uses. *)
Theorem inst_at_same_lt (g g0 : list ((nat * nat) * option nat)) (ce ce0 : list (nat * (nat * nat))) (i : nat) (sp : nat * nat) :
  (forall j, j < i -> RHccI.recs_at ce j = RHccI.inst_at g j) ->
  (forall j, j < i -> RHccI.recs_at ce0 j = RHccI.inst_at g0 j) ->
  ce = ce0 ++ [(i, sp)] ->
  forall j, j < i -> RHccI.inst_at g j = RHccI.inst_at g0 j.
Proof.
  intros Hg Hg0 Ece j L.
  rewrite <- (Hg j L), <- (Hg0 j L), Ece.
  exact (recs_at_snoc_other ce0 i j sp ltac:(lia)).
Qed.

(** And at [i] itself the difference is exactly the one new span, so the
    two tables are related there too, rather than simply unrelated. *)
Theorem inst_at_at_i (g g0 : list ((nat * nat) * option nat)) (ce ce0 : list (nat * (nat * nat))) (i : nat) (sp : nat * nat) :
  RHccI.recs_at ce i = RHccI.inst_at g i ->
  RHccI.recs_at ce0 i = RHccI.inst_at g0 i ->
  ce = ce0 ++ [(i, sp)] ->
  RHccI.inst_at g i = RHccI.inst_at g0 i ++ [sp].
Proof.
  intros Hg Hg0 Ece. rewrite <- Hg, <- Hg0, Ece. exact (recs_at_snoc_same ce0 i sp).
Qed.

(** The two together: below [i] the tables are equal, at [i] one has one
    span more, and that span is the connection's own response. *)
Corollary inst_at_seam (g g0 : list ((nat * nat) * option nat)) (ce ce0 : list (nat * (nat * nat))) (i : nat) (sp : nat * nat) :
  (forall j, j <= i -> RHccI.recs_at ce j = RHccI.inst_at g j) ->
  (forall j, j <= i -> RHccI.recs_at ce0 j = RHccI.inst_at g0 j) ->
  ce = ce0 ++ [(i, sp)] ->
  (forall j, j < i -> RHccI.inst_at g j = RHccI.inst_at g0 j)
  /\ RHccI.inst_at g i = RHccI.inst_at g0 i ++ [sp].
Proof.
  intros Hg Hg0 Ece. split.
  - exact (inst_at_same_lt g g0 ce ce0 i sp
             (fun j L => Hg j ltac:(lia)) (fun j L => Hg0 j ltac:(lia)) Ece).
  - exact (inst_at_at_i g g0 ce ce0 i sp (Hg i ltac:(lia)) (Hg0 i ltac:(lia)) Ece).
Qed.

(** ** HS-F228 and [RResolve.StatOK]: in a layout, a span determines its status

    [RResolve.StatOK rst sp] says every status recorded at the tail span
    is 408.  The "every" is where attribution used to come back in: two
    rows could in principle carry the same span with different statuses.
    In a layout they cannot, as long as no response is written as zero
    bytes - the spans start at strictly increasing offsets. *)

Lemma spans_from_start (ts : list bytes) : forall off n a e,
  nth_error (spans_from off ts) n = Some (a, e) -> off <= a.
Proof.
  intros off n a e E. destruct (spans_from_nth ts off n a e E) as (t & _ & Ea & _). lia.
Qed.

Lemma spans_from_start_inj (ts : list bytes) :
  Forall (fun t => t <> []) ts ->
  forall off n m a e a' e',
  nth_error (spans_from off ts) n = Some (a, e) ->
  nth_error (spans_from off ts) m = Some (a', e') ->
  a = a' -> n = m.
Proof.
  induction 1 as [|t ts Ht Hts IH]; intros off [|n] [|m] a e a' e' En Em Ea;
    cbn in En, Em; try discriminate.
  - reflexivity.
  - injection En as <- <-.
    pose proof (spans_from_start ts (off + length t) m a' e' Em) as L.
    destruct t as [|x t]; [destruct (Ht eq_refl)|cbn in L; lia].
  - injection Em as <- <-.
    pose proof (spans_from_start ts (off + length t) n a e En) as L.
    destruct t as [|x t]; [destruct (Ht eq_refl)|cbn in L; lia].
  - f_equal. exact (IH (off + length t) n m a e a' e' En Em Ea).
Qed.

Lemma nth_error_combine_rev {A B} (l : list A) (l' : list B) n a b :
  nth_error l n = Some a -> nth_error l' n = Some b ->
  nth_error (combine l l') n = Some (a, b).
Proof.
  revert l' n. induction l as [|x l IH]; intros [|y l'] [|n] Ea Eb; cbn in Ea, Eb;
    try discriminate; cbn.
  - injection Ea as <-. injection Eb as <-. reflexivity.
  - exact (IH l' n Ea Eb).
Qed.

Theorem layout_span_status meth k s ts sts (L : LayoutOk meth k s ts sts) :
  Forall (fun t => t <> []) ts ->
  forall n sp st0, nth_error sts n = Some (sp, st0) ->
  forall st, In (sp, st) sts -> st = st0.
Proof.
  intros Ne n sp st0 En st Hin.
  destruct L as (_ & _ & _ & _ & Es).
  destruct (In_nth_error _ _ Hin) as (m & Em).
  rewrite Es in En, Em.
  destruct sp as (a, e).
  destruct (nth_error_combine _ _ n (a, e) st0 En) as (Esn & Estn).
  destruct (nth_error_combine _ _ m (a, e) st Em) as (Esm & Estm).
  assert (Enm : n = m)
    by exact (spans_from_start_inj ts Ne 0 n m a e a e Esn Esm eq_refl).
  subst m. rewrite Estn in Estm. injection Estm as <-. reflexivity.
Qed.

(** So [RResolve.StatOK] on a layout table follows from the one row at the
    tail span being the connection's own 408 - no further condition on
    where records are filed. *)
Corollary layout_statok meth k s ts sts (L : LayoutOk meth k s ts sts) :
  Forall (fun t => t <> []) ts ->
  forall n sp, nth_error sts n = Some (sp, 408) -> StatOK sts sp.
Proof.
  intros Ne n sp En st Hin. exact (layout_span_status meth k s ts sts L Ne n sp 408 En st Hin).
Qed.

(** The two runs of this line, to show the corollary is not vacuous. *)

Corollary after_statok_layout (m : bytes) : StatOK sts_after sp408.
Proof.
  exact (layout_statok (B "GET") ak8 (as7 m) [ok3; HFMultiEx.t408] sts_after
           (after_layout m) ltac:(repeat constructor; vm_compute; discriminate)
           1 sp408 ltac:(vm_compute; reflexivity)).
Qed.

Corollary low42_statok (m : bytes) : StatOK (sts_low T42 R42) (spB T42).
Proof.
  exact (layout_statok (B "GET") (bk8 T42 R42) (bs7 T42 R42 m)
           [T42; HFMultiEx.t408] (sts_low T42 R42) (low42_layout m)
           ltac:(repeat constructor; vm_compute; discriminate)
           1 (spB T42) ltac:(vm_compute; reflexivity)).
Qed.
