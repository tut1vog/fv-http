(** * HS442 to HS448: what keeps strict attribution along a run

    The branch's remaining work is on the client side, and this file says
    so with theorems rather than with a plan.  Two results, both
    unconditional -- no domain, no [HFMulti.GotInv], no invariant:

    - every server step keeps [HSParse.StrictAttrib] ([sstep_strict]), and
      so does every run of server steps ([srun_strict]).  The reason is
      that [HFServerConn.vgroups] only ever grows pointwise
      ([sstep_groups_grow]): [HFServerConn.W_answer] and
      [HFServerConn.W_switch] extend the front group and append, and
      [W_early] extends it too, while every other step leaves it alone.

    - every client step that files nothing keeps it as well
      ([kstep_strict_nofile]); the client's request list only grows, and
      the clause speaks of indices it already has.

    Put together with [HSClient.kstep_got_owner], which says a client step
    either files one record or none: **attribution can only be lost at a
    step that files** ([strict_lost_only_when_filing]).

    For [HSTimeout.IdleHead] this settles HS442, HS443 and HS448 in the
    only direction they can be settled without the byte-level
    correspondence: the idled record is made by server steps, so whatever
    attribution held before them still holds after ([idle_head_keeps]).
    What stays OPEN is exactly the filing steps -- HS444 to HS447 -- and
    with them HS449 and HS450.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody HSGroups HSClient HSLocal HSFramed HSIdleHead HSIdleAnswer HSIdleFrozen HSIdlePre.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** HS442: the groups only grow, pointwise

    This is [HSGroups.vgroups_grow_at] (HS412), stated for convenience in
    the form the rest of the file uses; HS-F204 asked that the proof not
    be repeated. *)
Theorem sstep_groups_grow d s s' : SStep d s s' ->
  forall i ws, nth_error (vgroups s) i = Some ws ->
    exists ext, nth_error (vgroups s') i = Some (ws ++ ext).
Proof. intros St i ws N. exact (vgroups_grow_at d s s' i ws St N). Qed.

Corollary sstep_respdecided d s s' i r : SStep d s s' -> RespDecided s i r -> RespDecided s' i r.
Proof.
  intros St (ws & N & I0). destruct (sstep_groups_grow d s s' St i ws N) as (ext & N').
  exists (ws ++ ext). split; [exact N'|apply in_or_app; left; exact I0].
Qed.

(** ** HS443: so every server step keeps strict attribution *)
Theorem sstep_strict d k s s' : SStep d s s' -> StrictAttrib k s -> StrictAttrib k s'.
Proof.
  intros St Sa i r' Rr. destruct (Sa i r' Rr) as (q & r & Q & Rd & V).
  exists q, r. split; [exact Q|]. split; [exact (sstep_respdecided d s s' i r St Rd)|exact V].
Qed.

Theorem srun_strict d k s s' : SRun d s s' -> StrictAttrib k s -> StrictAttrib k s'.
Proof.
  induction 1 as [|s1 s2 _ IH St]; [exact (fun H => H)|].
  intros Sa. exact (sstep_strict d k s1 s2 St (IH Sa)).
Qed.

(** ** A client step that files nothing keeps it too *)
Theorem kstep_strict_nofile c k k' s : KStep c k k' -> c_got k' = c_got k ->
  StrictAttrib k s -> StrictAttrib k' s.
Proof.
  intros St Eg Sa i r' Rr. unfold RespRead in Rr. rewrite Eg in Rr.
  destruct (Sa i r' Rr) as (q & r & Q & Rd & V).
  exists q, r. split; [exact (kstep_sent_at c k k' i q St Q)|]. split; [exact Rd|exact V].
Qed.

(** ** HS448: attribution can only be lost at a step that files

    [HSClient.kstep_got_owner] splits the client's steps into those that
    file one record and those that file none.  So a joint step that is a
    server step, or a client step of the second kind, cannot be where
    attribution fails. *)
Theorem strict_lost_only_when_filing c d k k' s s' :
  JStep c d (k, s) (k', s') -> (exists done, c_sent k = done ++ c_wait k) ->
  StrictAttrib k s -> ~ StrictAttrib k' s' ->
  exists r, c_got k' = c_got k ++ [(c_owner k, r)].
Proof.
  intros J Qu Sa Nsa.
  inversion J as [k0 k1 s0 Ks Bg Fn Ek Es|k0 s0 s1 Ws Bg Fn Ek Es]; subst.
  - destruct (kstep_got_owner c _ _ Ks Qu) as [(Eg & _)|[(r & Eg & _)|[(r & Eg & _)|(Eg & _)]]].
    + destruct (Nsa (kstep_strict_nofile c _ _ _ Ks Eg Sa)).
    + exists r. exact Eg.
    + exists r. exact Eg.
    + destruct (Nsa (kstep_strict_nofile c _ _ _ Ks Eg Sa)).
  - destruct (Nsa (sstep_strict d _ _ _ Ws Sa)).
Qed.

(** ** HS442 and HS443 for the idled branch

    The idled record is made by server steps, so it cannot be where
    attribution is lost: whatever held before them holds after.  That is
    the whole of what the server side of this branch costs, and it leaves
    the filing steps (HS444 to HS447) as the open part. *)
Theorem idle_head_keeps d k s s' : SRun d s s' ->
  StrictAttrib k s -> IdleHead k s' -> StrictAttrib k s'.
Proof. intros R Sa _. exact (srun_strict d k s s' R Sa). Qed.

(** ** HS448 proper: the whole run reduces to its filing steps

    [FileOk] asks of a configuration exactly one thing: whenever a client
    step files a record at the owner's index, that record is one the
    server had decided there.  Nothing else about the run is assumed -- no
    domain, no invariant, no framing condition.  [strict_run] then gives
    [HSParse.StrictAttrib] along every [HFConn.JRun] of that
    configuration.

    This is the reduction HS444 to HS447 were asking for, and it says
    where those tasks live: in the step that files, and nowhere else. *)
Definition FileOk (c : ccfg) (d : scfg) : Prop :=
  forall k1 s1 k2 r, JRun c d jfresh (k1, s1) -> JStep c d (k1, s1) (k2, s1) ->
    c_got k2 = c_got k1 ++ [(c_owner k1, r)] ->
    exists q r0, nth_error (c_sent k2) (c_owner k1) = Some q /\
      RespDecided s1 (c_owner k1) r0 /\ SentAs r0 r.

Lemma jstep_strict c d k1 s1 k2 s2 : FileOk c d -> JRun c d jfresh (k1, s1) ->
  JStep c d (k1, s1) (k2, s2) -> StrictAttrib k1 s1 -> StrictAttrib k2 s2.
Proof.
  intros Fo Rj J Sa.
  inversion J as [kk kk' ss Ks Bg Fn Ek Es|kk ss ss' Ws Bg Fn Ek Es]; subst.
  - destruct (kstep_got_owner c _ _ Ks (jrun_queue c d _ _ Rj))
      as [(Eg & _)|[(r & Eg & _)|[(r & Eg & _)|(Eg & _)]]].
    + exact (kstep_strict_nofile c _ _ _ Ks Eg Sa).
    + intros i r' Rr. unfold RespRead in Rr. rewrite Eg in Rr.
      destruct (in_app_or _ _ _ Rr) as [I0|[E0|[]]].
      * destruct (Sa i r' I0) as (q & r0 & Q & Rd & V).
        exists q, r0. split; [exact (kstep_sent_at c _ _ i q Ks Q)|]. split; [exact Rd|exact V].
      * injection E0 as <- <-. exact (Fo _ _ _ r Rj J Eg).
    + intros i r' Rr. unfold RespRead in Rr. rewrite Eg in Rr.
      destruct (in_app_or _ _ _ Rr) as [I0|[E0|[]]].
      * destruct (Sa i r' I0) as (q & r0 & Q & Rd & V).
        exists q, r0. split; [exact (kstep_sent_at c _ _ i q Ks Q)|]. split; [exact Rd|exact V].
      * injection E0 as <- <-. exact (Fo _ _ _ r Rj J Eg).
    + exact (kstep_strict_nofile c _ _ _ Ks Eg Sa).
  - exact (sstep_strict d _ _ _ Ws Sa).
Qed.

Theorem strict_run c d k s : FileOk c d -> JRun c d jfresh (k, s) -> StrictAttrib k s.
Proof.
  intros Fo R. remember (k, s) as b eqn:Eb. revert k s Eb.
  induction R as [|b1 b2 R IH St]; intros k s Eb.
  - injection Eb as <- <-. intros i r' Rr. unfold RespRead in Rr.
    cbn [c_got cfresh] in Rr. destruct Rr.
  - destruct b1 as (k1, s1). subst b2.
    exact (jstep_strict c d k1 s1 k s Fo R St (IH k1 s1 eq_refl)).
Qed.

(** And the reduction is exact: the filing condition is not merely
    sufficient, it is what attribution along every run of a configuration
    amounts to.  The converse is immediate -- the state after the filing
    step is itself a run, and the record just filed is in it. *)
Theorem strict_all_fileok c d :
  (forall k s, JRun c d jfresh (k, s) -> StrictAttrib k s) -> FileOk c d.
Proof.
  intros H k1 s1 k2 r Rj J Eg.
  apply (H k2 s1 (JR_step _ _ _ _ _ Rj J)).
  unfold RespRead. rewrite Eg. apply in_or_app. right. left. reflexivity.
Qed.

Corollary fileok_iff_strict c d :
  FileOk c d <-> (forall k s, JRun c d jfresh (k, s) -> StrictAttrib k s).
Proof.
  split; [intros Fo k s R; exact (strict_run c d k s Fo R)|exact (strict_all_fileok c d)].
Qed.

(** ** HS449 and HS450: the judgement, and what the equivalence does not say

    HS-F202.  [FileOk] quantifies over **every** [HFConn.JRun] of a
    configuration, while [HSFixed.DomKeep] and [HSFixed.DomShould] restrict
    the path ([HSClose.JPathG] with [HSLimits.NoDriftStep],
    [HFLimits.RefusalStep], [HFLimits.CloseOn408]).  So "the domain forces
    [FileOk]" is a **strictly stronger** statement than "the domain forces
    [HSParse.StrictAttrib]", and [fileok_iff_strict] does not reduce the
    second to the first.

    HS-F203.  The stronger statement is in fact false, and the witnesses
    for it are already in the repository.  [HSClose.idle_head_path] puts a
    run of [HSRefuse.cl_should] and [HSRefuse.origin_late] in both frozen
    domains; [HSLimit.rfc_desync_path] gives another run of that **same
    configuration** whose state fails strict attribution -- the one
    [HSJudge.rfc_desync_not_keep] explains is outside the domains.  By the
    equivalence, that configuration cannot satisfy [FileOk]. *)
Theorem not_fileok_cl_should : ~ FileOk cl_should origin_late.
Proof.
  intros Fo.
  destruct (jpathd_rfc cl_should origin_late ek6 es4 _ no_limits_ok rfc_desync_path)
    as (_ & _ & _ & J & _).
  assert (Rr : RespRead ek6 1 smug_r) by (cbn [RespRead c_got ek6 In]; tauto).
  destruct (strict_run cl_should origin_late ek6 es4 Fo J 1 smug_r Rr)
    as (q & r & _ & (ws & N & _) & _).
  vm_compute in N. discriminate N.
Qed.

Theorem dom_keep_not_fileok : exists c d b ss,
  DomShould c d b ss /\ DomKeep c d b ss /\ ~ FileOk c d.
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am).
  exists cl_should, origin_late, (dk3, ref_s2 m), [ref_s2 m; sfresh].
  assert (K : DomKeep cl_should origin_late (dk3, ref_s2 m) [ref_s2 m; sfresh])
    by (split; [cbn [k_lim origin_late]; exact no_limits_ok|exact (idle_head_path m Am)]).
  split; [split; [exact K|exact I]|]. split; [exact K|]. exact not_fileok_cl_should.
Qed.

(** So the single-step reduction is **not** available to the frozen
    domains in this form: both readings of "the domain forces [FileOk]" are
    NO. *)
Corollary dom_keep_fileok_no : ~ (forall c d b ss, DomKeep c d b ss -> FileOk c d).
Proof.
  intros H. destruct dom_keep_not_fileok as (c & d & b & ss & _ & K & Nf).
  exact (Nf (H c d b ss K)).
Qed.

Corollary dom_should_fileok_no : ~ (forall c d b ss, DomShould c d b ss -> FileOk c d).
Proof.
  intros H. destruct dom_keep_not_fileok as (c & d & b & ss & S0 & _ & Nf).
  exact (Nf (H c d b ss S0)).
Qed.

(** What stays OPEN is the original target, unchanged by any of this:
    [DomShould c d (k, s) ss -> StrictAttrib k s] and the same for
    [HSFixed.DomKeep], and with them the [HSTimeout.IdleHead] branch.  A
    single-step reduction for those would have to restrict the filing
    obligation to the steps the domain's own path allows; note also that
    [HSTimeout.IdleHead] is a condition on the final state and is not
    closed under taking prefixes of a run, so the configuration-wide
    induction above does not transfer to it. *)
