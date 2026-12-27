(** * HS438 to HS441: an idled record and an early response group at the
      same index cannot both be there

    #754 left a case split with a right side: the client files at the
    front index while [HFServerConn.s_pre] is not empty.  This file
    settles that side as a **pure server** statement, with no client
    condition and no [HFMulti.GotInv]:

      [SRun d sfresh s -> nth_error (s_log s) (s_done s) = Some (Idled m)
         -> s_pre s = []]

    The reason is in the reading rules.  [HFSeq.R1_idle] makes an [Idled]
    record only from [HFSeq.Reading]; [HFServerConn.W_early] fills
    [HFServerConn.s_pre] only from [HFSeq.Bodying], with
    [s_done = length s_log]; and out of [HFSeq.Bodying] the only steps
    that log anything are [HFSeq.R1_rest], which logs that very request as
    [HFSeq.Took].  So while an early group is open, the entry at the
    frontier is either not there yet or is a [HFSeq.Took]
    ([pre_entry_took]).

    [HS441]: with it the right side of #754's split is gone, and
    [HSIdleAnswer.idle_record_408] loses its [i < length (s_said s)]
    premise ([idle_record_408_any]).  Note what remains: that theorem
    still assumes [HFMulti.GotInv], and HS-F201 stands -- removing a case
    from a conditional analysis does not make it unconditional.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody HSGroups HSClient HSLocal HSFramed HSIdleHead HSIdleAnswer HSIdleFrozen.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** What the reading rules allow out of [Halted] and [Bodying] *)
Lemma reads1_halted_entry px lim lv z a m z' :
  Reads1 px lim lv Halted z (Some a) m z' -> False.
Proof. intros R. inversion R. Qed.

Lemma reads1_bodying_entry px lim lv q z a m z' :
  Reads1 px lim lv (Bodying q) z (Some a) m z' -> a = Took q.
Proof. intros R. inversion R; reflexivity. Qed.

Lemma reads1_bodying_none px lim lv q z m z' :
  Reads1 px lim lv (Bodying q) z None m z' -> m = Halted.
Proof. intros R. inversion R; reflexivity. Qed.

Lemma reads1_halted_none px lim lv z m z' :
  Reads1 px lim lv Halted z None m z' -> m = Halted.
Proof. intros R. inversion R; reflexivity. Qed.

(** ** HS438: the invariant

    While [s_pre] is not empty, the frontier entry is either still to come
    -- and then the server is reading that request's content or has
    stopped -- or it is the [HFSeq.Took] of that very request. *)
Definition PreAt (s : sconn) : Prop :=
  s_pre s <> [] ->
  (s_done s = length (s_log s) /\ ((exists q, s_mode s = Bodying q) \/ s_mode s = Halted))
  \/ (exists q, nth_error (s_log s) (s_done s) = Some (Took q)).

Lemma sstep_pre_at d s s' : PreAt s -> SStep d s s' -> PreAt s'.
Proof.
  intros Pi St.
  destruct St as [y E G|e E Ne2|a m z b O R En|m z O R
                 |a ws w k0 cl O L N Rp T Cc Cd To Sa|a ws w O L N Ls Rp Sa Sw
                 |q r t k0 cl O L Mq Dn F Ro T Ir Cc Cl|v u0 L O|G|G];
    intros Ne; cbn [s_pre s_log s_done s_mode] in Ne |- *.
  - exact (Pi Ne).
  - exact (Pi Ne).
  - destruct (Pi Ne) as [(Ed & Hm)|(q0 & Nq)].
    + destruct Hm as [(q0 & Hb)|Hh].
      * rewrite Hb in R. pose proof (reads1_bodying_entry _ _ _ _ _ _ _ _ R) as ->.
        right. exists q0. rewrite Ed, nth_error_app2 by lia.
        replace (length (s_log s) - length (s_log s)) with 0 by lia. reflexivity.
      * rewrite Hh in R. destruct (reads1_halted_entry _ _ _ _ _ _ _ R).
    + right. exists q0. rewrite nth_error_app1;
        [exact Nq|apply (proj1 (nth_error_Some (s_log s) (s_done s))); rewrite Nq; discriminate].
  - destruct (Pi Ne) as [(Ed & Hm)|(q0 & Nq)]; [|right; exists q0; exact Nq].
    left. split; [exact Ed|right].
    destruct Hm as [(q0 & Hb)|Hh];
      [rewrite Hb in R; exact (reads1_bodying_none _ _ _ _ _ _ _ R)
      |rewrite Hh in R; exact (reads1_halted_none _ _ _ _ _ _ R)].
  - destruct Ne. reflexivity.
  - destruct Ne. reflexivity.
  - left. split; [exact Dn|]. destruct cl; [right; reflexivity|left; exists q; exact Mq].
  - exact (Pi Ne).
  - destruct (Pi Ne) as [(Ed & _)|(q0 & Nq)];
      [left; split; [exact Ed|right; reflexivity]|right; exists q0; exact Nq].
  - exact (Pi Ne).
Qed.

Lemma srun_pre_at d s : SRun d sfresh s -> PreAt s.
Proof.
  induction 1 as [|s1 s2 _ IH St]; [intros Ne; exact (match Ne eq_refl with end)|].
  exact (sstep_pre_at d s1 s2 IH St).
Qed.

Theorem pre_entry_took d s a : SRun d sfresh s -> s_pre s <> [] ->
  nth_error (s_log s) (s_done s) = Some a -> exists q, a = Took q.
Proof.
  intros R Ne N. destruct (srun_pre_at d s R Ne) as [(Ed & _)|(q & Nq)].
  - exfalso. rewrite Ed in N.
    rewrite (proj2 (nth_error_None (s_log s) (length (s_log s))) (Nat.le_refl _)) in N.
    discriminate.
  - rewrite Nq in N. injection N as <-. exists q. reflexivity.
Qed.

(** ** HS439 and HS440: the two cannot coexist *)
Theorem idled_no_pre d s m : SRun d sfresh s ->
  nth_error (s_log s) (s_done s) = Some (Idled m) -> s_pre s = [].
Proof.
  intros R N. destruct (s_pre s) as [|p ps] eqn:Ep; [reflexivity|exfalso].
  destruct (pre_entry_took d s (Idled m) R ltac:(rewrite Ep; discriminate) N) as (q & E).
  discriminate E.
Qed.

(** The same said of the groups: at the frontier index of a run that has
    an idled record there, [HFServerConn.vgroups] is exactly
    [HFServerConn.s_said]. *)
Corollary idled_groups_said d s m : SRun d sfresh s ->
  nth_error (s_log s) (s_done s) = Some (Idled m) -> vgroups s = s_said s.
Proof. intros R N. exact (vgroups_nopre s (idled_no_pre d s m R N)). Qed.

(** ** HS441: the right side of #754's split is gone

    [HSIdleAnswer.idle_record_408] asked for [i < length (s_said s)].  At
    an idled index that premise is now free: a filed record forces a group
    at [i] ([HSIdleAnswer.filed_needs_group]), and the only way that group
    could sit past [s_said] is the early one, which [idled_no_pre]
    excludes. *)
Theorem idled_index_said d k s i m : SRun d sfresh s -> GotInv k s ->
  nth_error (s_log s) i = Some (Idled m) -> got_of i (c_got k) <> [] ->
  i < length (s_said s).
Proof.
  intros R Gi Nl Ne.
  destruct (filed_needs_group i k s Gi Ne) as (ws & Nw).
  destruct (Nat.lt_ge_cases i (length (s_said s))) as [Lt|Ge]; [exact Lt|exfalso].
  pose proof (vgroups_tail_one s i ws Ge Nw) as Ei.
  rewrite (said_done d s R) in Ei. rewrite Ei in Nl.
  rewrite (vgroups_nopre s (idled_no_pre d s m R Nl)), Ei, <- (said_done d s R) in Nw.
  rewrite (proj2 (nth_error_None (s_said s) (length (s_said s))) (Nat.le_refl _)) in Nw.
  discriminate.
Qed.

Theorem idle_record_408_any d k s i m r2 : SRun d sfresh s -> GotInv k s ->
  nth_error (s_log s) i = Some (Idled m) -> got_of i (c_got k) = [r2] ->
  rsp_status r2 = 408.
Proof.
  intros R Gi Nl Eg.
  assert (Ne : got_of i (c_got k) <> []) by (rewrite Eg; discriminate).
  exact (idle_record_408 d k s i m r2 R Nl (idled_index_said d k s i m R Gi Nl Ne) Gi Eg).
Qed.

(** And the split of #754 collapses to its left side. *)
Corollary idle_head_gap_closed d k s i m q r2 :
  SRun d sfresh s -> GotInv k s -> nth_error (s_log s) i = Some (Idled m) ->
  nth_error (c_sent k) i = Some q -> req_method q = s_HEAD ->
  got_of i (c_got k) = [r2] -> rsp_status r2 = 408.
Proof. intros R Gi Nl _ _ Eg. exact (idle_record_408_any d k s i m r2 R Gi Nl Eg). Qed.
