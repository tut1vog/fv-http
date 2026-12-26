(** * HS-IV-T: HS-F187 and HS-F188, where the owner bound is really needed

    HS414 discharged [HSKeepBut.GroupsKeep] for every server transition
    under one premise, [c_owner k <= HFServerConn.vdone s], and under
    server reachability.  The review's reading of the classification was
    that the premise cannot be needed everywhere: the obligation is about
    the server *extending a group the client has already passed*, and most
    transitions do not extend any group at all.

    That reading is right, and this file proves it.  Of the four shapes a
    transition can have,

    - [s_said] and [s_pre] both unchanged,
    - a fresh group begun early,
    - a finished early group turned into a said group with nothing added,
    - an unfinished early group extended,

    only the last can break the clause, and the bound is needed only for
    it.  Two theorems carry that:

    - [groups_keep_pre_nil]: when nothing is begun early, the obligation
      holds **with no bound and no reachability**;
    - [groups_keep_pre_final]: when what is begun early is already
      finished, the same -- [W_early] and [W_switch] are barred by
      [HFServerConn.pre_final], and [W_answer] adds nothing to it (HF-R4).

    [sstep_groups_keep_local] puts them together: the bound is asked for
    only when [s_pre] is non-empty and unfinished.  Nothing here needs
    [HFServerConn.SRun] at all, which HS414 did.

    HS-F188 is the second half: the counterexample of HS413 refutes
    "[HFConn.JRun] gives the bound", and nothing more.  At that very
    state the obligation still holds, for every server step
    ([owner_bound_failure_is_not_keep_failure]), because its [s_pre] is
    empty.  So no result of ours says a server step can break
    attribution.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody HSGroups HSClient.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** The said groups only grow, and the ones below the frontier stay put *)
Lemma sstep_said_grow d s s' : SStep d s s' -> exists ext, s_said s' = s_said s ++ ext.
Proof.
  intros St. destruct (sstep_said_pre d s s' St) as [(Es & _)|[(Es & _)|(ws0 & Es & _)]].
  - exists []. rewrite Es, app_nil_r. reflexivity.
  - exists []. rewrite Es, app_nil_r. reflexivity.
  - exists [map fst (s_pre s) ++ ws0]. exact Es.
Qed.

Lemma vgroups_keep_said d s s' i : SStep d s s' -> i < length (s_said s) ->
  nth_error (vgroups s') i = nth_error (vgroups s) i.
Proof.
  intros St Lt. destruct (sstep_said_grow d s s' St) as (ext & Es).
  unfold vgroups. rewrite Es, <- app_assoc.
  rewrite !nth_error_app1 by exact Lt. reflexivity.
Qed.

(** ** HS-F187a: nothing begun early

    Then every group there is lies in [s_said], and a step cannot touch
    those.  No bound, no reachability. *)
Theorem groups_keep_pre_nil d k s s' : SStep d s s' -> s_pre s = [] -> GroupsKeep k s s'.
Proof.
  intros St E i ws N. exists []. rewrite app_nil_r.
  assert (Lt : i < length (s_said s)).
  { apply (proj1 (nth_error_Some (s_said s) i)).
    rewrite <- (vgroups_nopre s E), N. discriminate. }
  split; [rewrite (vgroups_keep_said d s s' i St Lt); exact N|reflexivity].
Qed.

(** ** HS-F187b: what is begun early is finished

    [HFServerConn.W_early] and [HFServerConn.W_switch] both ask for
    [pre_final (s_pre s) = false], so neither is available; and HF-R4
    makes [HFServerConn.W_answer] close the early group with nothing
    added to it.  So the groups are literally the same ones. *)
Lemma sstep_said_pre_final d s s' : SStep d s s' -> pre_final (s_pre s) = true ->
  (s_said s' = s_said s /\ s_pre s' = s_pre s) \/
  (s_said s' = s_said s ++ [map fst (s_pre s)] /\ s_pre s' = []).
Proof.
  intros H Pf. destruct H; cbn [s_said s_pre].
  - left; auto.
  - left; auto.
  - left; auto.
  - left; auto.
  - match goal with Hr : pre_final (s_pre s) = true -> _ |- _ =>
      destruct (Hr Pf) as (Ews & _); rewrite Ews end.
    right. rewrite app_nil_r. split; reflexivity.
  - exfalso. match goal with Hf : pre_final (s_pre s) = false |- _ =>
      rewrite Pf in Hf; discriminate Hf end.
  - exfalso. match goal with Hf : pre_final (s_pre s) = false |- _ =>
      rewrite Pf in Hf; discriminate Hf end.
  - left; auto.
  - left; auto.
  - left; auto.
Qed.

Theorem groups_keep_pre_final d k s s' : SStep d s s' -> pre_final (s_pre s) = true ->
  GroupsKeep k s s'.
Proof.
  intros St Pf i ws N. exists []. rewrite app_nil_r. split; [|reflexivity].
  assert (Ne : s_pre s <> []) by (intros E0; rewrite E0 in Pf; cbn in Pf; discriminate Pf).
  destruct (sstep_said_pre_final d s s' St Pf) as [(Es & Ep)|(Es & Ep)].
  - unfold vgroups. rewrite Es, Ep. exact N.
  - assert (Ev : vgroups s' = vgroups s).
    { rewrite (vgroups_nopre s' Ep), Es. unfold vgroups.
      destruct (s_pre s); [exfalso; apply Ne; reflexivity|reflexivity]. }
    rewrite Ev. exact N.
Qed.

(** ** The bound, where it is actually used

    Below the said groups a step changes nothing; at or above them the
    owner clause is vacuous as soon as the client has not passed them. *)
Theorem groups_keep_owner_said d k s s' : SStep d s s' ->
  c_owner k <= length (s_said s) -> GroupsKeep k s s'.
Proof.
  intros St Ob i ws N.
  destruct (Nat.lt_ge_cases i (length (s_said s))) as [Lt|Ge].
  - exists []. rewrite app_nil_r.
    split; [rewrite (vgroups_keep_said d s s' i St Lt); exact N|reflexivity].
  - destruct (vgroups_grow_at d s s' i ws St N) as (ext & N').
    exists ext. split; [exact N'|]. intros Lo. exfalso. lia.
Qed.

(** ** HS-F187: the obligation, localised

    The bound is asked for on one shape of transition only. *)
Theorem sstep_groups_keep_local d k s s' : SStep d s s' ->
  (s_pre s <> [] -> pre_final (s_pre s) = false -> c_owner k <= length (s_said s)) ->
  GroupsKeep k s s'.
Proof.
  intros St H.
  assert (D : s_pre s = [] \/ s_pre s <> [])
    by (destruct (s_pre s); [left; reflexivity|right; discriminate]).
  destruct D as [E0|Ne].
  - exact (groups_keep_pre_nil d k s s' St E0).
  - destruct (pre_final (s_pre s)) eqn:Pf.
    + exact (groups_keep_pre_final d k s s' St Pf).
    + exact (groups_keep_owner_said d k s s' St (H Ne eq_refl)).
Qed.

(** On a reachable server state the said groups are the answered ones,
    and an unfinished early group adds nothing to [vdone], so the premise
    is the old one -- but now asked for only in that one case. *)
Theorem sstep_groups_keep_sharp d k s s' : SRun d sfresh s -> SStep d s s' ->
  (s_pre s <> [] -> pre_final (s_pre s) = false -> c_owner k <= vdone s) ->
  GroupsKeep k s s'.
Proof.
  intros R St H. apply (sstep_groups_keep_local d k s s' St).
  intros Ne Pf. specialize (H Ne Pf). unfold vdone in H. rewrite Pf in H. cbn in H.
  rewrite (said_done d s R), <- (Nat.add_0_r (s_done s)). exact H.
Qed.

(** ** The same at the joint level, and in the induction

    Note what is gone: [jstep_groups_keep_local] asks for no run at all,
    where [HSGroups.jstep_server_groups_keep] asked for [HFConn.JRun] to
    get server reachability out of it. *)
Theorem jstep_groups_keep_local c d k s s' : JStep c d (k, s) (k, s') ->
  (s_pre s <> [] -> pre_final (s_pre s) = false -> c_owner k <= length (s_said s)) ->
  GroupsKeep k s s'.
Proof.
  intros St H. inversion St as [k0 k1 s0 Ks Bg Ff|k0 s0 s1 Ss Bg Ff]; subst.
  - apply groups_keep_quiet; reflexivity.
  - exact (sstep_groups_keep_local _ _ _ _ Ss H).
Qed.

Theorem butrun_server_step_local c d n k s s' : ButRun c d n (k, s) ->
  JStep c d (k, s) (k, s') ->
  (s_pre s <> [] -> pre_final (s_pre s) = false -> c_owner k <= length (s_said s)) ->
  ButRun c d n (k, s').
Proof.
  intros Br St H.
  exact (BR_server c d n k s s' Br St (jstep_groups_keep_local c d k s s' St H)).
Qed.

(** HS417 with the localised premise. *)
Theorem butrun_step_local c d n k k' s s' : ButRun c d n (k, s) ->
  JStep c d (k, s) (k', s') ->
  (s_pre s <> [] -> pre_final (s_pre s) = false -> c_owner k <= length (s_said s)) ->
  (c_owner k <> n -> GotAt (c_owner k) k' s') ->
  ButRun c d n (k', s').
Proof.
  intros Br St H Hn.
  inversion St as [k0 k1 s0 Ks Bg Ff|k0 s0 s1 Ss Bg Ff]; subst.
  - exact (butrun_client_step _ _ _ _ _ _ Br St Hn).
  - exact (butrun_server_step_local _ _ _ _ _ _ Br St H).
Qed.

(** ** HS-F188: what the counterexample does and does not say

    [HSGroups.owner_bound_not_free] refutes "[HFConn.JRun] gives the
    owner bound".  It does **not** exhibit a server step that breaks
    [HSKeepBut.GroupsKeep]: at that state nothing is begun early, so
    every server step keeps the groups, bound or no bound. *)
Theorem owner_bound_failure_is_not_keep_failure :
  vdone ds4 < c_owner dk6 /\
  (forall s', SStep srv_lim ds4 s' -> GroupsKeep dk6 ds4 s').
Proof.
  split; [exact (proj2 owner_bound_not_free)|].
  intros s' St.
  exact (groups_keep_pre_nil srv_lim dk6 ds4 s' St ltac:(vm_compute; reflexivity)).
Qed.

(** So the question HS-F188 asks to keep separate is open on its own
    terms: whether some reachable joint state has an unfinished early
    group that the client has already passed.  Nothing above answers it,
    and nothing above needs it answered except on that one shape. *)
Theorem keep_failure_needs_unfinished_early d k s s' :
  SStep d s s' -> ~ GroupsKeep k s s' ->
  s_pre s <> [] /\ pre_final (s_pre s) = false /\ length (s_said s) < c_owner k.
Proof.
  intros St Nk.
  assert (Ne : s_pre s <> [])
    by (intros E0; exact (Nk (groups_keep_pre_nil d k s s' St E0))).
  assert (Pf : pre_final (s_pre s) = false).
  { destruct (pre_final (s_pre s)) eqn:E1;
      [exfalso; exact (Nk (groups_keep_pre_final d k s s' St E1))|reflexivity]. }
  split; [exact Ne|]. split; [exact Pf|].
  destruct (Nat.lt_ge_cases (length (s_said s)) (c_owner k)) as [Lt|Ge].
  - exact Lt.
  - exfalso. exact (Nk (groups_keep_owner_said d k s s' St Ge)).
Qed.
