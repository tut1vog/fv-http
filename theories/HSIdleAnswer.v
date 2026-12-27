(** * HS421 to HS430: the Idled index, decided on both sides

    The review of #752 (HS-F195 to HS-F197) is right on all three counts,
    and this file does what it asks.

    - HS-F196.  [HSRHead.HeadOctets u r] says [u] **begins** with [r]'s
      header; it leaves [x'] over, so it says nothing about [r] having no
      body.  Any claim that a refusal carrying a body fails
      [HSIdleHead.HeadGroupSingle] is withdrawn, here and in the report.
    - HS-F195.  [HSIdleHead.idle_head_obligation_named] goes from
      [HSIdleHead.HeadReadAt] to [HeadGroupSingle], not back.  So the
      branch was never reduced to that one obligation, and the claim is
      withdrawn.  What is left of the branch is settled here instead, in
      the two halves the review named.
    - HS-F197.  Both halves are **decided**, not reduced:

      | question | answer |
      | --- | --- |
      | [HeadGroupSingle] at the idled index, unconditionally | NO ([head_group_single_not_necessary]) |
      | the group's shape once the server has answered there | YES: one response, a 408, written as a header ([replied_idle_group]) |
      | the client's record there, once the server has answered | a 408, and exactly one of them past the owner ([idle_record_408], [idle_record_single]) |
      | a record at an index with no group at all | impossible under the invariant ([filed_needs_group]) |

    HS-F193 is also discharged: [butrun_step_local_guarded] carries
    #748's guards into the localised server condition, and
    [groups_keep_owner_said_at] narrows the owner bound further -- it is
    wanted only when the step really does change the group at the
    frontier, not merely when an unfinished early group exists.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody HSGroups HSClient HSLocal HSFramed HSIdleHead.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** HS421 (HS-F193): the guards, carried into the localised condition *)
Lemma vgroups_tail_one s i ws : length (s_said s) <= i ->
  nth_error (vgroups s) i = Some ws -> i = length (s_said s).
Proof.
  intros Ge N. unfold vgroups in N. rewrite nth_error_app2 in N by exact Ge.
  destruct (i - length (s_said s)) as [|j] eqn:Ej; [lia|].
  destruct (s_pre s); [destruct j; discriminate N|destruct j; discriminate N].
Qed.

(** The bound is wanted only where the step really changes the group at
    the frontier. *)
Theorem groups_keep_owner_said_at d k s s' : SStep d s s' ->
  (nth_error (vgroups s') (length (s_said s)) <> nth_error (vgroups s) (length (s_said s)) ->
     c_owner k <= length (s_said s)) ->
  GroupsKeep k s s'.
Proof.
  intros St H i ws N.
  destruct (Nat.lt_ge_cases i (length (s_said s))) as [Lt|Ge].
  - exists []. rewrite app_nil_r.
    split; [rewrite (vgroups_keep_said d s s' i St Lt); exact N|reflexivity].
  - rewrite (vgroups_tail_one s i ws Ge N) in N |- *.
    destruct (vgroups_grow_at d s s' (length (s_said s)) ws St N) as (ext & N').
    destruct ext as [|e es].
    + exists []. split; [exact N'|reflexivity].
    + exists (e :: es). split; [exact N'|]. intros Lo. exfalso.
      assert (B : c_owner k <= length (s_said s)).
      { apply H. rewrite N', N. intros Eq. injection Eq as Eq.
        assert (L : length (ws ++ e :: es) = length ws) by (rewrite Eq; reflexivity).
        rewrite length_app in L. cbn [length] in L. lia. }
      lia.
Qed.

Theorem butrun_step_local_guarded c d n k k' s s' : ButRun c d n (k, s) ->
  JStep c d (k, s) (k', s') ->
  (SStep d s s' -> s_pre s <> [] -> pre_final (s_pre s) = false ->
     c_owner k <= length (s_said s)) ->
  ((c_got k' <> c_got k \/ c_owner k' <> c_owner k) ->
     c_owner k <> n -> GotAt (c_owner k) k' s') ->
  ButRun c d n (k', s').
Proof.
  intros Br St Ob Hn. apply (butrun_step c d n k k' s s' Br St); [|exact Hn].
  intros Ss. exact (sstep_groups_keep_local d k s s' Ss (Ob Ss)).
Qed.

(** ** HS423: the group is not necessary for the branch to be safe

    [HSClose]'s witness reaches a state whose log holds the idled entry at
    the index of a HEAD, and which has **no group at all**: nothing has
    been answered yet ([s_said] and [s_pre] are both empty).  Attribution
    holds there -- the client has filed nothing -- so
    [HSIdleHead.HeadGroupSingle] is not a necessary condition for the
    branch, and the reduction claimed in #752 is withdrawn. *)
Theorem head_group_single_not_necessary : exists c d k m,
  JRun c d jfresh (k, ref_s2 m) /\ IdleHead k (ref_s2 m) /\ StrictAttrib k (ref_s2 m) /\
  (forall i, ~ HeadGroupSingle i (ref_s2 m)).
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am).
  pose proof (idle_head_path m Am) as G.
  pose proof (jpathg_both_jpathd cl_should origin_late (dk3, ref_s2 m) [ref_s2 m; sfresh] G) as PD.
  destruct (jpathd_rfc cl_should origin_late dk3 (ref_s2 m) _
              ltac:(cbn [k_lim origin_late]; exact no_limits_ok) PD) as (_ & _ & _ & J & _).
  exists cl_should, origin_late, dk3, m. split; [exact J|].
  split.
  - exists 0, m, head_q. split; [reflexivity|].
    split; [vm_compute; reflexivity|vm_compute; reflexivity].
  - split.
    + intros i r R0. cbn [RespRead c_got dk3 In] in R0. destruct R0.
    + intros i (u & r & N & _). cbn [vgroups ref_s2 s_said s_pre app] in N.
      rewrite nth_error_nil in N. discriminate N.
Qed.

(** ** HS424 and HS425: once the server has answered there, the group's
       shape is HF's own

    [HFServerConn.Replied] of an [HFServerConn.Idled] entry **is** one
    response, of status 408, written for the framing method the entry
    records.  So on a reachable server state the group at an answered
    idled index is a single 408, and [HSRHead.wrote_single_head] gives its
    header octets. *)
Theorem replied_idle_group d s i m : SRun d sfresh s ->
  nth_error (s_log s) i = Some (Idled m) -> i < length (s_said s) ->
  exists r w, nth_error (vgroups s) i = Some [r] /\ rsp_status r = 408 /\ HeadOctets w r.
Proof.
  intros R Nl Lt.
  destruct (nth_error (s_said s) i) as [ws|] eqn:Ns;
    [|exfalso; apply nth_error_None in Ns; lia].
  destruct (server_reply d s i ws R Ns) as (a & w & kk & Nl' & Rp & _).
  rewrite Nl in Nl'. injection Nl' as <-.
  destruct Rp as (r & dd & -> & St & Wr).
  exists r, w. split; [|split; [exact St|exact (wrote_single_head m false r w dd kk Wr)]].
  unfold vgroups. rewrite nth_error_app1 by exact Lt. exact Ns.
Qed.

Corollary head_group_single_replied d s i m : SRun d sfresh s ->
  nth_error (s_log s) i = Some (Idled m) -> i < length (s_said s) ->
  HeadGroupSingle i s.
Proof.
  intros R Nl Lt. destruct (replied_idle_group d s i m R Nl Lt) as (r & w & N & _ & Ho).
  exists w, r. split; [exact N|exact Ho].
Qed.

(** ** HS426 to HS428: the client's record at such an index

    **Under [HFMulti.GotInv]** whatever the client filed there is a 408 as
    well -- not because of how the server framed it, but because
    [HFDuplex.SentAs] carries the status across.  And past the owner's
    index it has filed exactly one.

    HS-F198: the invariant is a premise of all three, and these proofs use
    its [HFDuplex.SentAs] correspondence, so they are conditional
    analyses, not an independent account of where the record came from.
    On the frozen domains the same statements are OPEN, and
    [HSIdle.gotinv_strict] shows why that is not a small gap: from
    [HFMulti.GotInv] the whole attribution goal already follows. *)
Theorem idle_record_408 d k s i m r2 : SRun d sfresh s ->
  nth_error (s_log s) i = Some (Idled m) -> i < length (s_said s) ->
  GotInv k s -> got_of i (c_got k) = [r2] -> rsp_status r2 = 408.
Proof.
  intros R Nl Lt Gi Eg.
  destruct (replied_idle_group d s i m R Nl Lt) as (r & w & N & St & _).
  destruct (gotinv_tail i k s Gi ltac:(left; rewrite Eg; discriminate)) as (ws & N' & F2 & _).
  rewrite N in N'. injection N' as <-.
  rewrite Eg in F2. cbn [length firstn] in F2.
  inversion F2 as [|r0 l0 r1 l1 V _ E0 E1]; subst.
  rewrite <- St. symmetry. exact (proj1 (proj2 V)).
Qed.

Theorem idle_record_single d k s i m : SRun d sfresh s ->
  nth_error (s_log s) i = Some (Idled m) -> i < length (s_said s) ->
  GotInv k s -> i < c_owner k ->
  exists r2, got_of i (c_got k) = [r2] /\ rsp_status r2 = 408.
Proof.
  intros R Nl Lt Gi Lo.
  destruct (replied_idle_group d s i m R Nl Lt) as (r & w & N & St & _).
  destruct (gotinv_tail i k s Gi ltac:(right; exact Lo)) as (ws & N' & F2 & L1).
  rewrite N in N'. injection N' as <-.
  destruct (got_of i (c_got k)) as [|r2 l2] eqn:Eg;
    [cbn [length] in L1; discriminate (L1 Lo)|].
  destruct l2 as [|r3 l3]; [|cbn [length] in L1; discriminate (L1 Lo)].
  exists r2. split; [reflexivity|].
  exact (idle_record_408 d k s i m r2 R Nl Lt Gi Eg).
Qed.

(** The strict clause at that index, with the server's own 408 as the
    record it was decided from. *)
Theorem idle_index_strict d k s i m q r2 : SRun d sfresh s ->
  nth_error (s_log s) i = Some (Idled m) -> i < length (s_said s) ->
  GotInv k s -> nth_error (c_sent k) i = Some q -> got_of i (c_got k) = [r2] ->
  exists r, RespDecided s i r /\ SentAs r r2 /\ rsp_status r = 408.
Proof.
  intros R Nl Lt Gi Q Eg.
  destruct (replied_idle_group d s i m R Nl Lt) as (r & w & N & St & _).
  destruct (gotinv_tail i k s Gi ltac:(left; rewrite Eg; discriminate)) as (ws & N' & F2 & _).
  rewrite N in N'. injection N' as <-.
  rewrite Eg in F2. cbn [length firstn] in F2.
  inversion F2 as [|r0 l0 r1 l1 V _ E0 E1]; subst.
  exists r. split; [exists [r]; split; [exact N|left; reflexivity]|].
  split; [exact V|exact St].
Qed.

(** ** HS429 and HS430: a record where the server has no group

    Under the invariant this cannot happen at all.  Only that: the
    implication below runs one way, from the invariant to the group, so it
    does not say that the two questions -- "could the client have filed at
    an index the server has not answered" and "does the run keep the
    invariant" -- are the same question (HS-F199). *)
Theorem filed_needs_group i k s : GotInv k s -> got_of i (c_got k) <> [] ->
  exists ws, nth_error (vgroups s) i = Some ws.
Proof.
  intros Gi Ne. destruct (gotinv_tail i k s Gi ltac:(left; exact Ne)) as (ws & N & _).
  exists ws. exact N.
Qed.

(** And the other direction of the same point, which is what HS-F195 said
    was missing: from the shape of the group alone nothing follows about
    the client, because the client may have filed nothing there.  In the
    state below there is no group at all, so it shows only that much;
    [group_single_without_filing] below is the witness that has the group
    **and** an empty record list (HS-F199). *)
Theorem group_says_nothing_of_the_client : exists c d m,
  JRun c d jfresh (dk3, ref_s2 m) /\ IdleHead dk3 (ref_s2 m) /\
  (forall i, got_of i (c_got dk3) = []).
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am).
  pose proof (idle_head_path m Am) as G.
  pose proof (jpathg_both_jpathd cl_should origin_late (dk3, ref_s2 m) [ref_s2 m; sfresh] G) as PD.
  destruct (jpathd_rfc cl_should origin_late dk3 (ref_s2 m) _
              ltac:(cbn [k_lim origin_late]; exact no_limits_ok) PD) as (_ & _ & _ & J & _).
  exists cl_should, origin_late, m. split; [exact J|].
  split.
  - exists 0, m, head_q. split; [reflexivity|].
    split; [vm_compute; reflexivity|vm_compute; reflexivity].
  - intros i. unfold got_of. cbn [c_got dk3 filter map]. reflexivity.
Qed.

(** ** HS-F199: a group whose index the client has not filed

    [group_says_nothing_of_the_client] above has no response group at all,
    so it cannot show a run where [HSIdleHead.HeadGroupSingle] holds while
    the client has filed nothing.  This one can: one more server step --
    the [HFServerConn.W_answer] of [HSRefuse.ref_run] -- decides the group,
    so index 0 has its single 408 and its head octets, while the client's
    record list is still empty and attribution holds vacuously. *)
Lemma idle_head_answered m : AnswersFor [] m ->
  JRun cl_should origin_late jfresh (dk3, ref_s3 m).
Proof.
  intros Am.
  pose proof (idle_head_path m Am) as G.
  pose proof (jpathg_both_jpathd cl_should origin_late (dk3, ref_s2 m) [ref_s2 m; sfresh] G) as PD.
  destruct (jpathd_rfc cl_should origin_late dk3 (ref_s2 m) _
              ltac:(cbn [k_lim origin_late]; exact no_limits_ok) PD) as (_ & _ & _ & J & _).
  refine (JR_step _ _ _ _ _ J (J_server cl_should origin_late dk3 (ref_s2 m) (ref_s3 m) _ _ _)).
  - refine (W_answer origin_late (ref_s2 m) (Idled m) [bare_answer 408] (rser (bare_answer 408)) CClose true
              eq_refl eq_refl eq_refl _ _ _ _ _ _ _).
    + exists (bare_answer 408), false. split; [reflexivity|]. split; [reflexivity|].
      apply bare_refusal. cbn [In]. tauto.
    + discriminate.
    + intros _. reflexivity.
    + intros _ _. reflexivity.
    + intros _ _. vm_compute. reflexivity.
    + intros D. discriminate D.
    + intros D. discriminate D.
  - exists (c_out dk3). reflexivity.
  - apply fin_same.
Qed.

Theorem group_single_without_filing : exists c d k s,
  JRun c d jfresh (k, s) /\ IdleHead k s /\ HeadGroupSingle 0 s /\
  got_of 0 (c_got k) = [] /\ StrictAttrib k s.
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am).
  pose proof (idle_head_answered m Am) as J.
  destruct (conn_ends _ _ _ _ J) as (_ & R2 & _).
  exists cl_should, origin_late, dk3, (ref_s3 m).
  split; [exact J|].
  split; [exists 0, m, head_q; split; [reflexivity|split; [vm_compute; reflexivity|vm_compute; reflexivity]]|].
  split; [exact (head_group_single_replied origin_late (ref_s3 m) 0 m R2 eq_refl
                   ltac:(cbn [s_said ref_s3 length]; lia))|].
  split; [unfold got_of; cbn [c_got dk3 filter map]; reflexivity|].
  intros i r' I0. cbn [RespRead c_got dk3 In] in I0. destruct I0.
Qed.
