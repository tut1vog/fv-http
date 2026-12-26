(** * HS-O52 settled: the server step asks only for the place it answers

    HF-O52 is closed on HF's side (#733): [HFMulti.server_step_at] keeps
    the joint invariant across a server transition asking agreement of
    framing **only at the reply index the step actually uses**, and only
    when that index moves.  [HSTimeout.ServerStepLocal] was stated as the
    interface to that result and carried as a hypothesis through
    [HSTimeout.locrun_minvc], [HSDrift.locrund_minvc] and the strict
    attribution theorems that follow them.

    Here it is proved, so those theorems hold outright.  The proof is the
    one handed over by the HF line, checked here against HF as merged:

    - with the write side shut the step keeps the invariant for free
      ([HSIdle.server_step_shut]);
    - with a request at the place being answered, HF's own
      [HFMulti.server_step_at] does it, and [HFMulti.minv_minvc] carries
      the result back (the conversion between [HFMulti.MInv] and
      [HSIdle.MInvC] is kept, as the review asked);
    - otherwise nothing was decided early there
      ([HSIdle.MInvC]'s second component), so the only record that can be
      answered is the connection's own, and the two constructors that can
      answer it ([HFServerConn.W_answer], [HFServerConn.W_switch]) are
      discharged by hand with [HSAhead.ahead_snoc_idle].

    What is **not** claimed: the local condition is still a condition.
    This file removes an interface assumption, not a proof obligation on
    the domains ([HSMinv.FramingsAt] at the reply index is exactly what
    [HSTimeout.ServerNeedsPre] asks for, and HS-F172's question about
    [HSIdle.MInvC] being too strong on [HSJudge.DomKeep] and
    [HSJudge.DomShould] is untouched).

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody HSGroups HSClient HSLocal.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Lemma step_local c d k s s' : JRun c d jfresh (k, s) -> SStep d s s' -> Begins (s_all s') (c_out k) ->
  FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) -> FramedAt (s_done s) k s' -> MInvC k s -> MInvC k s'.
Proof.
  intros R H B Fn F Mi.
  destruct (s_write s) eqn:O;
    [|exact (server_step_shut d k s s' H ltac:(rewrite O; discriminate) Mi)
     |exact (server_step_shut d k s s' H ltac:(rewrite O; discriminate) Mi)
     |exact (server_step_shut d k s s' H ltac:(rewrite O; discriminate) Mi)
     |exact (server_step_shut d k s s' H ltac:(rewrite O; discriminate) Mi)].
  pose proof (minvc_open_minv _ _ Mi O) as Mo.
  (* with a request in the place being answered, HF's own step *)
  destruct (nth_error (c_sent k) (s_done s)) as [q|] eqn:Q.
  { exact (minv_minvc _ _ (server_step_at c d k s s' R H B Fn (fun _ => ex_intro _ q Q) (fun _ => F) Mo)). }
  (* otherwise nothing was decided early there, and only the connection's own record can be answered *)
  assert (Pn : s_pre s = []).
  { destruct (s_pre s) as [|e l] eqn:X; [reflexivity|exfalso]. destruct (proj1 (proj2 Mo) ltac:(rewrite X; discriminate)) as (q0 & Q0 & _). congruence. }
  pose proof (JR_step _ _ _ _ _ R (J_server _ _ _ _ _ H B Fn)) as R'.
  destruct (conn_ends _ _ _ _ R) as (_ & R2 & _).
  pose proof (run_inv _ _ _ (fresh_inv d) R2) as [_ Dl (kx & ux & _ & Rs & _) _ _].
  pose proof (replies_length _ _ _ _ Rs) as Ls. rewrite length_firstn, Nat.min_l in Ls by exact Dl.
  pose proof Mo as (G & Po & Ob & P). unfold GotInv in G. rewrite (vgroups_nopre _ Pn) in G. rewrite (vdone_nopre _ Pn) in Ob.
  assert (Gok : forall l', Grows (s_said s) l' -> forall i, got_of i (c_got k) <> [] \/ i < c_owner k ->
    exists ws, nth_error l' i = Some ws /\ Forall2 SentAs (firstn (length (got_of i (c_got k))) ws) (got_of i (c_got k)) /\
      (i < c_owner k -> length (got_of i (c_got k)) = length ws)).
  { intros l' Gl i Hi. destruct (G i Hi) as (ws & N & F2 & L0). exists ws. split; [exact (grows_nth _ _ _ _ Gl N)|auto]. }
  pose proof H as H0. revert H0 F R'.
  destruct H as [y E G0|e E Ne|a m0 z b O0 R0 En|m0 z O0 R0|a ws w kk cl O0 L N Rp T0 Cc Cd To Sa Pf|a ws w O0 L N Ls' Rp Sa Sw Pf|q0 r t k0 cl O0 L Mq Dq Pf Ro T0 Ir Cc Cl|v u L O0|G0|G0];
    intros H0 F R';
    try (exact (minv_minvc _ _ (server_step_at c d k s _ R H0 B Fn (fun X => ltac:(cbn in X; lia)) (fun _ => F) Mo))).
  - (* W_answer: the connection's own record *)
    assert (Ai : exists m1, a = Idled m1).
    { destruct a as [q1|st m1|m1]; [| |exists m1; reflexivity];
        destruct (asked_has_request c d k s (s_done s) _ R N eq_refl) as (q2 & Q2); rewrite Q2 in Q; discriminate. }
    destruct Ai as (m1 & ->). rewrite Pn in Rp |- *. change (map fst [] ++ ws) with ws in Rp. change (pre_text [] ++ w) with w in Rp.
    destruct Rp as (r & dd & -> & St & Wr).
    assert (Ecl : cl = true) by exact (Cd (jrun_idle_due _ _ _ _ _ R (nth_error_In _ _ N)) (jrun_idle_last _ _ _ _ _ _ R N)).
    subst cl. cbn [map app].
    split; [unfold GotInv, vgroups; cbn [s_said s_pre]; rewrite app_nil_r; exact (Gok _ (grows_snoc _ _))|].
    split; [intros X; destruct (X eq_refl)|]. split; [unfold vdone; cbn; lia|].
    intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A).
    exists cons, (T ++ w). split; [exact E1|]. cbn [s_out s_left]. split.
    * rewrite L, app_nil_r in E2. rewrite E2, app_assoc. reflexivity.
    * apply aheadx1_aheadc. eapply ahead_snoc_idle;
        [exact A|exact Pn|reflexivity|exact O|cbn [s_write]; discriminate|reflexivity|reflexivity|exact Ls
        |cbn [s_log]; apply grows_refl|cbn [s_log]; exact N|exact Q|exact St|exact Wr].
  - (* W_switch: the same record, answered by a switch *)
    assert (Ai : exists m1, a = Idled m1).
    { destruct a as [q1|st m1|m1]; [| |exists m1; reflexivity];
        destruct (asked_has_request c d k s (s_done s) _ R N eq_refl) as (q2 & Q2); rewrite Q2 in Q; discriminate. }
    destruct Ai as (m1 & ->). rewrite Pn in Rp |- *. change (map fst [] ++ ws) with ws in Rp. change (pre_text [] ++ w) with w in Rp.
    destruct Rp as (r & dd & -> & St & Wr). cbn [map app].
    split; [unfold GotInv, vgroups; cbn [s_said s_pre]; rewrite app_nil_r; exact (Gok _ (grows_snoc _ _))|].
    split; [intros X; destruct (X eq_refl)|]. split; [unfold vdone; cbn; lia|].
    intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A).
    exists cons, (T ++ w). split; [exact E1|]. cbn [s_out s_left]. split.
    * rewrite L, app_nil_r in E2. rewrite E2, app_assoc. reflexivity.
    * apply aheadx1_aheadc. eapply ahead_snoc_idle;
        [exact A|exact Pn|reflexivity|exact O|cbn [s_write]; discriminate|reflexivity|reflexivity|exact Ls
        |cbn [s_log]; apply grows_refl|cbn [s_log]; exact N|exact Q|exact St|exact Wr].
Qed.

(** ** The interface is a theorem *)
Theorem server_step_local : ServerStepLocal.
Proof. exact step_local. Qed.

(** ** The theorems that carried it, now unconditional

    Same statements as [HSTimeout.locrun_minvc], [HSTimeout.locrun_strict],
    [HSDrift.locrund_minvc] and [HSDrift.locrund_strict], with the
    interface hypothesis discharged. *)
Theorem locrun_minvc_now c d b : obeys (c_lv c) Should -> LocRun c d b -> MInvC (fst b) (snd b).
Proof. exact (locrun_minvc c d b server_step_local). Qed.

Theorem locrun_strict_now c d k s : obeys (c_lv c) Should -> LocRun c d (k, s) -> StrictAttrib k s.
Proof. exact (locrun_strict c d k s server_step_local). Qed.

Theorem locrund_minvc_now c d b : LocRunD c d b -> MInvC (fst b) (snd b).
Proof. exact (locrund_minvc c d b server_step_local). Qed.

Theorem locrund_strict_now c d k s : LocRunD c d (k, s) -> StrictAttrib k s.
Proof. exact (locrund_strict c d k s server_step_local). Qed.

(** The client side of [HSDrift.LocRunD] asks no level at all, so this is
    the strongest form standing: strict attribution on a run whose client
    steps only have to stay undrifted and whose server steps only have to
    agree on framing at the index they answer. *)
Theorem strict_without_interface c d k s : LocRunD c d (k, s) -> StrictAttrib k s.
Proof. exact (locrund_strict_now c d k s). Qed.
