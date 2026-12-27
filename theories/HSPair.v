(** * HS-V-C, HS556-HS560 (file HSPair): the two run splits, on one path

    [HSSplit.run_split_last_record] cuts a run before the client's last
    archived record; [HSBrief.run_split_before_idle] cuts it before the
    server logs its own 408.  Each is an existential of its own, so
    together they gave two states and no relation between them (HS-F237).

    [split_both] is one induction that produces both, in order: two states
    on the same run, the second reachable from the first and the end
    state reachable from the second, and the two properties assigned to
    them one way or the other.  Which way is a disjunction, and that is
    the honest answer: a client step archives a record and leaves the log
    alone, a server step writes the log and leaves [SORead.jlab] at
    [JNone], so the two events are different steps, but nothing proved
    here says which comes first.  Ruling the second order out needs the
    record at the end to be the record of that 408, which is attribution
    again.

    [split_both_order] reads the two cases out loud.  What stays open from
    HS-F237 is the fourth question, the server instance table being equal
    at each index between the two states; the segment adds one log entry
    and that entry is the connection's own, but the projection's [ig] is
    not treated here. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Response Server HFContext HFOctets HFSeq HFServerConn HFClientRead HFClientConn HFConn HFDuplex HFMulti HFLimits HSRefuse HSIdle SORead HSProjRead HSSplit RefRefusals HSBrief.
Import ListNotations.

(** ** Both cuts, in order *)

Theorem split_both c d l b (lg : list entry) (mm : bytes) (cpre : list (nat * (nat * nat))) (i : nat) (sp : nat * nat) :
  STRun c d l b -> s_log (snd b) = lg ++ [Idled mm] -> ic_ev l = cpre ++ [(i, sp)] ->
  exists lA bA lB bB,
    STRun c d lA bA /\ STRun c d lB bB /\ JRun c d bA bB /\ JRun c d bB b /\
    ((s_log (snd bA) = lg /\ ic_ev lB = cpre) \/ (ic_ev lA = cpre /\ s_log (snd bB) = lg)).
Proof.
  intros T. induction T as [|l b b' T IH H Dn]; intros El Ec.
  - cbn in El. destruct lg; discriminate El.
  - rewrite ic_ev_snoc in Ec. destruct (jlab b b') as [i0 a0 e0|] eqn:Ej.
    + (* the step archived a record, so it was the client's and the log stayed *)
      apply app_inj_tail in Ec as (Ec & _).
      assert (Es : snd b' = snd b).
      { pose proof H as H0. destruct H0 as [k k' s S1 B1 F1|k s s' S1 B1 F1]; [reflexivity|].
        rewrite (jlab_same (k, s) (k, s') eq_refl) in Ej. discriminate Ej. }
      rewrite Es in El.
      destruct (run_split_before_idle c d l b lg mm T El) as (l0 & b0 & T0 & E0 & R0).
      exists l0, b0, l, b. split; [exact T0|]. split; [exact T|]. split; [exact R0|].
      split; [exact (JR_step c d b b b' (JR_here c d b) H)|].
      left. split; [exact E0|exact Ec].
    + rewrite app_nil_r in Ec. pose proof H as H0.
      destruct H0 as [k k' s S1 B1 F1|k s s' S1 B1 F1]; cbn [fst snd] in *.
      * (* a client step: the log is the one before *)
        destruct (IH El Ec) as (lA & bA & lB & bB & TA & TB & RAB & RBe & D).
        exists lA, bA, lB, bB. split; [exact TA|]. split; [exact TB|]. split; [exact RAB|].
        split; [exact (JR_step c d bB (k, s) (k', s) RBe H)|exact D].
      * (* a server step: either the log stayed, or it gained the 408 *)
        destruct (sstep_log d s s' S1) as [Eq|(a & Ea)].
        { destruct (IH ltac:(cbn [snd]; rewrite <- Eq; exact El) Ec) as (lA & bA & lB & bB & TA & TB & RAB & RBe & D).
          exists lA, bA, lB, bB. split; [exact TA|]. split; [exact TB|]. split; [exact RAB|].
          split; [exact (JR_step c d bB (k, s) (k, s') RBe H)|exact D]. }
        cbn [snd] in El. rewrite Ea in El. apply app_inj_tail in El as (El & _).
        destruct (run_split_last_record c d l (k, s) cpre i sp T Ec) as (l1 & b1 & T1 & Ec1 & R1).
        exists l1, b1, l, (k, s). split; [exact T1|]. split; [exact T|]. split; [exact R1|].
        split; [exact (JR_step c d (k, s) (k, s) (k, s') (JR_here c d (k, s)) H)|].
        right. split; [exact Ec1|cbn [snd]; exact El].
Qed.

(** ** The two orders, read out *)

(** Either the server wrote its 408 first and the client archived the last
    record after it, or the other way round.  In both cases the two
    states are on one run and their order is fixed. *)
Corollary split_both_order c d l b (lg : list entry) (mm : bytes) (cpre : list (nat * (nat * nat))) (i : nat) (sp : nat * nat) :
  STRun c d l b -> s_log (snd b) = lg ++ [Idled mm] -> ic_ev l = cpre ++ [(i, sp)] ->
  (exists l0 b0 l1 b1, STRun c d l0 b0 /\ s_log (snd b0) = lg /\
      STRun c d l1 b1 /\ ic_ev l1 = cpre /\ JRun c d b0 b1 /\ JRun c d b1 b) \/
  (exists l1 b1 l0 b0, STRun c d l1 b1 /\ ic_ev l1 = cpre /\
      STRun c d l0 b0 /\ s_log (snd b0) = lg /\ JRun c d b1 b0 /\ JRun c d b0 b).
Proof.
  intros T El Ec. destruct (split_both c d l b lg mm cpre i sp T El Ec)
    as (lA & bA & lB & bB & TA & TB & RAB & RBe & [(E1 & E2)|(E1 & E2)]).
  - left. exists lA, bA, lB, bB. split; [exact TA|]. split; [exact E1|].
    split; [exact TB|]. split; [exact E2|]. split; [exact RAB|exact RBe].
  - right. exists lA, bA, lB, bB. split; [exact TA|]. split; [exact E1|].
    split; [exact TB|]. split; [exact E2|]. split; [exact RAB|exact RBe].
Qed.

(** ** What the earlier state carries

    On the first order, the state with the log [lg] is the one
    [HSBrief.idle_prefix_invs] speaks about, so the pair of invariants is
    available there without [HFMulti.Framings]; this corollary puts the
    two together. *)
Corollary split_both_invs c d l b (lg : list entry) (mm : bytes) (cpre : list (nat * (nat * nat))) (i : nat) (sp : nat * nat) :
  STRun c d l b -> s_log (snd b) = lg ++ [Idled mm] -> ic_ev l = cpre ++ [(i, sp)] ->
  plainly (snd b) -> NoIdled lg ->
  (exists l0 b0 l1 b1, STRun c d l0 b0 /\ s_log (snd b0) = lg /\ Attrib (fst b0) (snd b0) /\
      STRun c d l1 b1 /\ ic_ev l1 = cpre /\ JRun c d b0 b1 /\ JRun c d b1 b) \/
  (exists l1 b1 l0 b0, STRun c d l1 b1 /\ ic_ev l1 = cpre /\
      STRun c d l0 b0 /\ s_log (snd b0) = lg /\ Attrib (fst b0) (snd b0) /\ JRun c d b1 b0 /\ JRun c d b0 b).
Proof.
  intros T El Ec Pl N.
  assert (A : forall l0 b0, STRun c d l0 b0 -> s_log (snd b0) = lg -> JRun c d b0 b -> Attrib (fst b0) (snd b0)).
  { intros l0 b0 T0 E0 R0. apply (brief_attrib c d b0 (strun_steady c d l0 b0 T0)).
    - exact (plainly_run c d b0 b R0 Pl).
    - rewrite E0. exact N. }
  destruct (split_both_order c d l b lg mm cpre i sp T El Ec)
    as [(l0 & b0 & l1 & b1 & T0 & E0 & T1 & E1 & R01 & R1e)|(l1 & b1 & l0 & b0 & T1 & E1 & T0 & E0 & R10 & R0e)].
  - left. exists l0, b0, l1, b1.
    split; [exact T0|]. split; [exact E0|].
    split; [exact (A l0 b0 T0 E0 (jrun_trans c d b0 b1 b R01 R1e))|].
    split; [exact T1|]. split; [exact E1|]. split; [exact R01|exact R1e].
  - right. exists l1, b1, l0, b0.
    split; [exact T1|]. split; [exact E1|]. split; [exact T0|]. split; [exact E0|].
    split; [exact (A l0 b0 T0 E0 R0e)|]. split; [exact R10|exact R0e].
Qed.

(** ** HS-F237's fourth question: the server table at each index

    [HSSplit.strip_hcci] asks for [RHccI.inst_at] of the server's table to
    agree at every index between the two states.  Where each state's table
    agrees with that state's records -- which is what
    [HSProjSeq.tables_of_run] gives, and what still needs
    [HFMulti.Framings] or the source of [HSPath.recs_p_src] -- the
    question becomes one about the client's archive alone, and the archive
    gains exactly one record in the segment. *)

Lemma recs_at_snoc_other (ce : list (nat * (nat * nat))) (i j : nat) (sp : nat * nat) :
  j <> i -> RHccI.recs_at (ce ++ [(i, sp)]) j = RHccI.recs_at ce j.
Proof.
  intros Ne. unfold RHccI.recs_at. rewrite filter_app, map_app.
  cbn [filter fst]. destruct (Nat.eqb i j) eqn:E; [apply Nat.eqb_eq in E; lia|].
  cbn. apply app_nil_r.
Qed.

Theorem inst_at_same (g g0 : list ((nat * nat) * option nat)) (ce ce0 : list (nat * (nat * nat))) (i : nat) (sp : nat * nat) :
  (forall j, RHccI.recs_at ce j = RHccI.inst_at g j) ->
  (forall j, RHccI.recs_at ce0 j = RHccI.inst_at g0 j) ->
  ce = ce0 ++ [(i, sp)] ->
  forall j, j <> i -> RHccI.inst_at g j = RHccI.inst_at g0 j.
Proof.
  intros Hg Hg0 Ece j Ne.
  rewrite <- (Hg j), <- (Hg0 j), Ece. exact (recs_at_snoc_other ce0 i j sp Ne).
Qed.

(** At the index the connection's own response is filed under, the two
    tables need not agree: that index is exactly where the segment's one
    new record lands. *)
Corollary inst_at_same_below (g g0 : list ((nat * nat) * option nat)) (ce ce0 : list (nat * (nat * nat))) (i : nat) (sp : nat * nat) :
  (forall j, RHccI.recs_at ce j = RHccI.inst_at g j) ->
  (forall j, RHccI.recs_at ce0 j = RHccI.inst_at g0 j) ->
  ce = ce0 ++ [(i, sp)] ->
  forall j, j < i -> RHccI.inst_at g j = RHccI.inst_at g0 j.
Proof.
  intros Hg Hg0 Ece j L. exact (inst_at_same g g0 ce ce0 i sp Hg Hg0 Ece j ltac:(lia)).
Qed.
