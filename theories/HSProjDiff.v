(** * HS465: the differential regression

    HS464 showed the normal runs are judged safe.  This file does the other
    side on [HFMultiEx.idle_crosses]: a client sends a GET, the server
    answers 408 without ever reading it (its record is [HFSeq.Idled]), and
    the client files that 408 under its request.

    Projected faithfully, the 408 is a connection-level response -- the
    server read no request for it, so by HS462 the only honest tag is
    [None] -- while the client's record sits under request 0.  The fixed
    candidate then says no: [idle_not_hcci].  The same run has no chain
    smuggling ([idle_no_smuggling], [HSJoint.hs_conn_no]) and strict
    attribution ([idle_strict]), so [idle_joint] is the joint witness
    HS-V was asked for, on one formal execution.

    **What this is and is not.**  SD-II ruled (R-III-7) that this is the
    candidate misjudging the execution, not a protocol flaw, and has since
    frozen HCC v1, where the idle 408 is judged safe.  So this verdict is
    about the candidate HS451 fixed ([RHccI], #755), and **a counterexample
    there is not a counterexample to HCC v1** -- the user's ruling says so
    in as many words.  It is kept because HS was told not to reach a
    positive result by removing this execution from the domain: the
    execution stays, the verdict is reported, and the re-check against
    [HCCv1.Safe] is the next phase's first task, once that file is in main.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody HSGroups HSClient HSLocal HSFramed HSIdleHead HSIdleAnswer HSIdleFrozen HSIdlePre HSKeepStrict HSHccFix HSProjReq HSProjResp HSProjIg HSProjIc HSProjWf HSProjNone HSProjConn HSProjEx.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Import RHccI.

Lemma sent_as_same r : SentAs r r.
Proof.
  unfold SentAs. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [apply fs_sim_refl|exists []; rewrite app_nil_r; reflexivity].
Qed.

(** ** The idle run, projected: the joint witness *)
Theorem idle_joint : exists c d k s (o : hobs),
  JRun c d jfresh (k, s) /\ ~ ChainSmuggling (conn_obs k s) 0 /\
  GotInv k s /\ StrictAttrib k s /\
  iw o = Some (iw_of k) /\ ObsWF o /\ Known o (iw_of k) /\ IgTagOk s (ig o) /\
  inst_at (ig o) 0 = [] /\ recs_at (ic o) 0 <> [] /\ ~ HCCI hok o.
Proof.
  destruct idle_crosses as (k & s & m & Sy & F & Elog & Eall & Esaid & Eout & Ew & Esent & Eo & Ec & Egot & Em & Est & Eleft & Eend & Epre).
  pose proof (steady_run _ _ _ Sy) as R.
  assert (Gi : GotInv k s).
  { unfold GotInv, GI. intros i Hi.
    assert (Ev : vgroups s = [[r408]]) by (unfold vgroups; rewrite Esaid, Epre; reflexivity).
    pose proof (owner_le k) as Lo. rewrite Esent in Lo. cbn [length] in Lo.
    destruct i as [|i].
    - exists [r408]. rewrite Ev. split; [reflexivity|].
      rewrite Egot. unfold got_of. cbn [filter fst map snd Nat.eqb firstn length].
      split; [constructor; [exact (sent_as_same r408)|constructor]|intros _; reflexivity].
    - exfalso. destruct Hi as [Hne|Hlt].
      + apply Hne. rewrite Egot. unfold got_of. cbn [filter fst Nat.eqb map snd]. reflexivity.
      + lia. }
  pose (sp := (0, length t408)).
  pose (o := @IObs request (Some (iw_of k)) (ir_of k s) None [(sp, None)] [(0, sp)]).
  assert (Lt : 0 < length t408) by (vm_compute; lia).
  assert (Sq : Seq [sp]).
  { split; [intros i j L1 L2; cbn [length] in L2; lia|].
    intros [|j] L; cbn [length] in L; [cbn [nth fst snd]; unfold sp; cbn [fst snd]; exact Lt|lia]. }
  assert (Lw : 0 < length (iw_of k)) by (rewrite iw_of_length, Esent; cbn [length]; lia).
  assert (Wf : ObsWF o).
  { unfold ObsWF, o; cbn [iw ir ig ic].
    split; [intros w E; injection E as <-; exact (iw_of_seq _ _ _ _ R)|].
    split; [exact (ir_of_seq _ _ _ _ R)|].
    split; [cbn [map fst]; exact Sq|cbn [map snd]; exact Sq]. }
  assert (Kn : Known o (iw_of k)).
  { unfold Known, o; cbn [ig ic]. split.
    - intros sp0 j I. cbn [In] in I. destruct I as [E|[]]. discriminate E.
    - intros i sp0 I. cbn [In] in I. destruct I as [E|[]]. injection E as <- _. exact Lw. }
  assert (Tk : IgTagOk s (ig o)).
  { unfold o; cbn [ig]. intros sp0 i I. cbn [In] in I. destruct I as [E|[]]. discriminate E. }
  assert (Nr : recs_at (ic o) 0 <> []).
  { unfold o; cbn [ic]. unfold recs_at. cbn [filter fst map snd Nat.eqb]. discriminate. }
  exists cl2, origin_idle, k, s, o.
  split; [exact R|]. split; [exact (hs_conn_no _ _ _ _ R)|].
  split; [exact Gi|]. split; [exact (gotinv_strict _ _ _ _ R Gi)|].
  split; [reflexivity|]. split; [exact Wf|]. split; [exact Kn|]. split; [exact Tk|].
  split; [exact (idle_forces_none s (ig o) 0 m Tk ltac:(rewrite Elog; reflexivity))|].
  split; [exact Nr|].
  exact (idle_record_not_hcci cl2 origin_idle k s o (iw_of k) 0 m R eq_refl Wf Kn
           ltac:(rewrite Elog; reflexivity) Tk Nr Lw).
Qed.

(** The candidate's verdict, read off the joint witness. *)
Corollary idle_not_hcci : exists c d k s (o : hobs),
  JRun c d jfresh (k, s) /\ iw o = Some (iw_of k) /\ ObsWF o /\ ~ HCCI hok o.
Proof.
  destruct idle_joint as (c & d & k & s & o & R & _ & _ & _ & Ew & Wf & _ & _ & _ & _ & Nh).
  exists c, d, k, s, o. split; [exact R|]. split; [exact Ew|]. split; [exact Wf|exact Nh].
Qed.

(** The same execution has no chain smuggling and strict attribution, so
    the verdict is not a smuggling finding. *)
Corollary idle_no_smuggling : exists c d k s, JRun c d jfresh (k, s) /\
  ~ ChainSmuggling (conn_obs k s) 0 /\ StrictAttrib k s.
Proof.
  destruct idle_joint as (c & d & k & s & o & R & Ns & _ & St & _).
  exists c, d, k, s. split; [exact R|]. split; [exact Ns|exact St].
Qed.
