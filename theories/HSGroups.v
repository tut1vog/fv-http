(** * HS-IV-T (first batch): HS412 to HS414, the server step's obligation

    HS-F181 said it plainly: [HSInduct.ButRun] is a **conditional**
    induction.  Its server step asks for [HSKeepBut.GroupsKeep], and
    nothing so far derived that from an actual transition -- HS397 proved
    it for a server that writes nothing more and for one that answers what
    is already in [s_pre], and that was all.

    This batch discharges it for **every** [HFServerConn.SStep], with no
    condition beyond one the invariant in play already carries: that the
    client does not own an index past what the server has finished
    ([c_owner k <= vdone s], which is the third component of both
    [HFMulti.MInv] and [HSIdle.MInvC]).

    Two facts do the work, and neither is new:

    - [HFMulti.sstep_vstable]: on a reachable server state, a step leaves
      every group below [vdone] exactly as it was.
    - the shape of a step: it either changes neither [s_said] nor [s_pre],
      or appends one entry to [s_pre], or closes [s_pre] into one new
      [s_said] group.  In all three the groups only **grow**.

    Below [vdone] the first gives the clause with no extension at all;
    at or above it the owner clause is vacuous, and the second gives the
    extension.  So the obligation is a theorem about the transition, not
    an assumption about the run.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS412: the shape of a server step, in the two fields the groups are
    built from

    [HFServerConn.SStep] has ten constructors.  Seven of them touch
    neither [s_said] nor [s_pre].  [W_early] appends one entry to
    [s_pre].  [W_answer] and [W_switch] close [s_pre] into one new group
    of [s_said].  Nothing else happens to either field. *)
Lemma sstep_said_pre d s s' : SStep d s s' ->
  (s_said s' = s_said s /\ s_pre s' = s_pre s) \/
  (s_said s' = s_said s /\ exists e, s_pre s' = s_pre s ++ [e]) \/
  (exists ws, s_said s' = s_said s ++ [map fst (s_pre s) ++ ws] /\ s_pre s' = []).
Proof.
  intros H. destruct H; cbn [s_said s_pre].
  - left; auto.
  - left; auto.
  - left; auto.
  - left; auto.
  - right; right. exists ws. auto.
  - right; right. exists ws. auto.
  - right; left. split; [reflexivity|]. exists (r, t). reflexivity.
  - left; auto.
  - left; auto.
  - left; auto.
Qed.

(** ** HS412 (second half): the groups only grow

    Whatever the step, an index that names a group before the step names
    the same group, possibly with more responses after it, afterwards.
    No premise: this is true of every step from every state. *)
Lemma vgroups_grow_at d s s' i ws : SStep d s s' -> nth_error (vgroups s) i = Some ws ->
  exists ext, nth_error (vgroups s') i = Some (ws ++ ext).
Proof.
  intros H N. unfold vgroups in *.
  destruct (sstep_said_pre d s s' H) as [(Es & Ep)|[(Es & e & Ep)|(w0 & Es & Ep)]];
    rewrite Es, Ep.
  - exists []. rewrite app_nil_r. exact N.
  - destruct (Nat.lt_ge_cases i (length (s_said s))) as [Lt|Ge].
    + exists []. rewrite app_nil_r.
      destruct (s_pre s) as [|p ps]; rewrite nth_error_app1 by exact Lt;
        rewrite nth_error_app1 in N by exact Lt; exact N.
    + rewrite nth_error_app2 in N by exact Ge.
      destruct (s_pre s) as [|p ps].
      * destruct (i - length (s_said s)); discriminate N.
      * destruct (i - length (s_said s)) as [|j] eqn:Ed; [|destruct j; discriminate N].
        cbn in N. injection N as <-. exists [fst e].
        rewrite nth_error_app2 by exact Ge. rewrite Ed. cbn [nth_error].
        rewrite map_app. reflexivity.
  - rewrite app_nil_r.
    destruct (Nat.lt_ge_cases i (length (s_said s))) as [Lt|Ge].
    + exists []. rewrite app_nil_r, nth_error_app1 by exact Lt.
      destruct (s_pre s) as [|p ps]; rewrite nth_error_app1 in N by exact Lt; exact N.
    + rewrite nth_error_app2 in N by exact Ge.
      destruct (s_pre s) as [|p ps].
      * destruct (i - length (s_said s)); discriminate N.
      * destruct (i - length (s_said s)) as [|j] eqn:Ed; [|destruct j; discriminate N].
        cbn in N. injection N as <-. exists w0.
        rewrite nth_error_app2 by exact Ge. rewrite Ed. cbn [nth_error]. reflexivity.
Qed.

(** ** HS413: the obligation, discharged by the transition

    [HSKeepBut.GroupsKeep] asks two things of a step: that every group
    survives, extended, and that a group the client has already passed is
    not extended at all.  The first is HS407.  The second splits at
    [vdone]: below it [HFMulti.sstep_vstable] says the step changes
    nothing, and at or above it the client has not passed the index, so
    the clause is vacuous.

    The only premise is [c_owner k <= vdone s]. *)
Theorem sstep_groups_keep d k s s' : SRun d sfresh s -> SStep d s s' ->
  c_owner k <= vdone s -> GroupsKeep k s s'.
Proof.
  intros R St Ob i ws N.
  destruct (Nat.lt_ge_cases i (vdone s)) as [Lt|Ge].
  - exists []. rewrite app_nil_r.
    destruct (sstep_vstable d d s s' R St) as (_ & Fr).
    split; [rewrite (Fr i Lt); exact N|reflexivity].
  - destruct (vgroups_grow_at d s s' i ws St N) as (ext & N').
    exists ext. split; [exact N'|]. intros Lo. exfalso. lia.
Qed.

(** The premise is the invariant's own third component, so on a run that
    carries [HSIdle.MInvC] -- or [HFMulti.MInv] -- the obligation needs
    nothing at all. *)
Corollary minvc_groups_keep d k s s' : SRun d sfresh s -> SStep d s s' ->
  MInvC k s -> GroupsKeep k s s'.
Proof.
  intros R St (_ & _ & Ob & _). exact (sstep_groups_keep d k s s' R St Ob).
Qed.

Corollary minv_groups_keep d k s s' : SRun d sfresh s -> SStep d s s' ->
  MInv k s -> GroupsKeep k s s'.
Proof.
  intros R St (_ & _ & Ob & _). exact (sstep_groups_keep d k s s' R St Ob).
Qed.

(** ** HS413 (at the joint level)

    A [HFConn.JStep] that leaves the client where it is either is a server
    step or is a client step that changed nothing in the client either; in
    both cases the groups are kept. *)
Theorem jstep_server_groups_keep c d k s s' : JRun c d jfresh (k, s) ->
  JStep c d (k, s) (k, s') -> c_owner k <= vdone s -> GroupsKeep k s s'.
Proof.
  intros R St Ob. inversion St as [k0 k1 s0 Ks Bg Ff|k0 s0 s1 Ss Bg Ff]; subst.
  - apply groups_keep_quiet; reflexivity.
  - destruct (conn_ends c d k s R) as (_ & R2 & _).
    exact (sstep_groups_keep d k s s' R2 Ss Ob).
Qed.

(** ** HS414: the induction's server step, from the actual transition

    This is what HS-F181 asked for at this one constructor: [BR_server]'s
    obligation is no longer an assumption about the run, it is a theorem
    about the step.  What is still assumed is the owner bound, and that is
    a component of the invariant, not a new condition. *)
Theorem butrun_server_step c d n k s s' : ButRun c d n (k, s) ->
  JStep c d (k, s) (k, s') -> c_owner k <= vdone s -> ButRun c d n (k, s').
Proof.
  intros Br St Ob.
  exact (BR_server c d n k s s' Br St
           (jstep_server_groups_keep c d k s s' (butrun_jrun c d n (k, s) Br) St Ob)).
Qed.

Corollary butrun_server_step_minvc c d n k s s' : ButRun c d n (k, s) ->
  JStep c d (k, s) (k, s') -> MInvC k s -> ButRun c d n (k, s').
Proof.
  intros Br St (_ & _ & Ob & _). exact (butrun_server_step c d n k s s' Br St Ob).
Qed.

(** ** HS414 (what this does and does not settle)

    It settles one of [HSInduct.ButRun]'s six constructors, for every
    server transition, from the transition itself.  It does not settle:

    - the client constructors ([BR_file], [BR_advance], [BR_move]), whose
      obligation is the clause at the owner's index -- that is HS415 to
      HS417, and [HSBody.starts_at_gotat] supplies it only from a premise
      no domain is shown to give;
    - the owner bound [c_owner k <= vdone s] itself on a run that does not
      already carry [HFMulti.MInv] or [HSIdle.MInvC].  It does **not**
      follow from [HFConn.JRun] alone, and the witness is already in the
      development: see [owner_bound_not_free] below;
    - anything about [HSFixed.DomKeep] or [HSFixed.DomShould]. *)
Theorem server_obligation_settled d k s s' : SRun d sfresh s -> SStep d s s' ->
  c_owner k <= vdone s -> GroupsKeep k s s' /\
  (forall i ws, nth_error (vgroups s) i = Some ws -> i < c_owner k ->
     nth_error (vgroups s') i = Some ws).
Proof.
  intros R St Ob. split; [exact (sstep_groups_keep d k s s' R St Ob)|].
  intros i ws N Lo.
  destruct (sstep_groups_keep d k s s' R St Ob i ws N) as (ext & N' & E).
  rewrite (E Lo), app_nil_r in N'. exact N'.
Qed.

(** ** HS414 (the premise is not free)

    [HFConn.JRun] does not give the owner bound.  In [HSIdle]'s HEAD
    desync run the client has taken the 414's header as the answer to its
    HEAD and the 414's content as the answer to its pipelined GET, so it
    owns index 2, while the server has finished one group.  So the premise
    of [sstep_groups_keep] is a real premise on a general run, and this
    batch does **not** derive the server step's obligation from the
    transition with no premise at all -- it derives it **under that
    premise**.

    What the witness does not settle: [HSIdle.srv_lim] lies outside the
    frozen execution domain (HS-F172), so whether [HSFixed.DomKeep] or
    [HSFixed.DomShould] gives the bound is open in both directions. *)
Theorem owner_bound_not_free :
  JRun cl_should srv_lim jfresh (dk6, ds4) /\ vdone ds4 < c_owner dk6.
Proof. split; [exact head_desync_run|vm_compute; lia]. Qed.

(** So the honest form of HS414: the obligation is a theorem about the
    step **given** the bound, and the bound is supplied by the invariant,
    not by the run. *)
Corollary server_step_under_bound d k s s' : SRun d sfresh s -> SStep d s s' ->
  (c_owner k <= vdone s -> GroupsKeep k s s') /\
  (MInvC k s -> GroupsKeep k s s').
Proof.
  intros R St. split; [intros Ob|intros M].
  - exact (sstep_groups_keep d k s s' R St Ob).
  - exact (minvc_groups_keep d k s s' R St M).
Qed.
