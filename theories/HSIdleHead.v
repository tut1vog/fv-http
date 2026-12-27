(** * HS418 to HS420: the Idled-HEAD branch at the run level

    [HSTimeout.keep400_cases] leaves three classes of run unsettled, and
    one of them is an [HFServerConn.Idled] entry at an index the client
    sent a HEAD at ([HSTimeout.IdleHead]).  HS-IV-S settled the **local**
    body obligation there; what was missing was the run-level
    attribution.

    This file supplies the run-level half that does not depend on the
    method-relative write condition.  The reason it can is HS-IV-R's
    [HSHeadTail.gotat_head_index]: at a HEAD's index the clause of
    [HSTail.GotAt] follows from the header alone -- the client's record
    has no body to disagree about ([HSHeadTail.head_no_body]), and the
    only way the framing could matter is a 101, which is excluded.

    So the branch reduces to one thing, stated here as [HeadReadAt]:
    the server's group at that index is a single response written as a
    header, and the client filed exactly one record there, parsed as a
    HEAD response that is not a 101.  Given that, the whole run is
    strictly attributed ([butrun_head_strict]), and a client step that
    files such a record extends the separated induction with **no**
    method-relative premise at all ([butrun_head_file]) -- which is what
    HS-F179 said was still missing for the general case.

    What is **not** settled: whether the frozen domains give [HeadReadAt]
    at the Idled index.  Two corrections to the first version of this
    header (HS-F195, HS-F196), both settled in [HSIdleAnswer]:

    - [HSRHead.HeadOctets u r] says [u] begins with [r]'s header and
      leaves the rest over, so it does **not** say [r] has no body; a
      refusal carrying a body is not excluded by it.
    - [HeadGroupSingle] is implied by [HeadReadAt], not the other way
      round, so the branch was never reduced to it.  It is not even
      necessary: [HSIdleAnswer.head_group_single_not_necessary] exhibits a
      reachable, strictly attributed run at an idled HEAD index with no
      group at all.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody HSGroups HSClient HSLocal HSFramed.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** The one thing the branch needs *)
Definition HeadReadAt (i : nat) (k : cconn) (s : sconn) : Prop :=
  exists u r r2 y rq eof x2 c2,
    nth_error (vgroups s) i = Some [r] /\ got_of i (c_got k) = [r2] /\
    HeadOctets u r /\ Resp rq eof s_HEAD (u ++ y) r2 x2 c2 /\ rsp_status r2 <> 101.

(** One part of it, named on its own: the server's group at that index is
    one response, and the octets it was written as begin with that
    response's header.  Nothing here says the response has no body --
    [HSRHead.HeadOctets] leaves the rest of the octets over (HS-F196). *)
Definition HeadGroupSingle (i : nat) (s : sconn) : Prop :=
  exists u r, nth_error (vgroups s) i = Some [r] /\ HeadOctets u r.

Theorem head_read_group i k s : HeadReadAt i k s -> HeadGroupSingle i s.
Proof.
  intros (u & r & r2 & y & rq & eof & x2 & c2 & Nw & _ & Ho & _ & _).
  exists u, r. split; [exact Nw|exact Ho].
Qed.

(** ** HS418: the clause at a HEAD's index, from the header alone *)
Theorem head_read_gotat i k s : HeadReadAt i k s -> GotAt i k s.
Proof.
  intros (u & r & r2 & y & rq & eof & x2 & c2 & Nw & Eg & Ho & H2 & N).
  exact (gotat_head_index i k s u r r2 y rq eof x2 c2 Nw Eg Ho H2 N).
Qed.

(** ** HS419: a filing step at a HEAD's index extends the induction

    No [HFDuplex.Wrote] for the client's method, no [HSBody.StartsAt], no
    alignment premise: the step is covered whether it leaves the index
    where it was or moves it on, because [HSClient.butrun_step] asks for
    the clause only, and the clause is header-only business here. *)
Theorem butrun_head_file c d n k k' s u r r2 y rq eof x2 c2 :
  ButRun c d n (k, s) -> JStep c d (k, s) (k', s) ->
  nth_error (vgroups s) (c_owner k) = Some [r] ->
  got_of (c_owner k) (c_got k) = [] ->
  c_got k' = c_got k ++ [(c_owner k, r2)] ->
  HeadOctets u r -> Resp rq eof s_HEAD (u ++ y) r2 x2 c2 -> rsp_status r2 <> 101 ->
  ButRun c d n (k', s).
Proof.
  intros Br St Nw Eg Eg' Ho H2 N.
  apply (butrun_step c d n k k' s s Br St).
  - intros _. apply groups_keep_quiet; reflexivity.
  - intros _ _. apply head_read_gotat.
    exists u, r, r2, y, rq, eof, x2, c2.
    split; [exact Nw|]. split; [exact (filed_once (c_owner k) k k' r2 Eg Eg')|].
    split; [exact Ho|]. split; [exact H2|exact N].
Qed.

(** ** HS420: the run-level conclusion

    With the exempt index being the HEAD's own, the separated induction
    closes into strict attribution outright. *)
Theorem butrun_head_strict c d n k s : ButRun c d n (k, s) -> HeadReadAt n k s ->
  StrictAttrib k s.
Proof.
  intros Br H. exact (butrun_strict c d n k s Br (fun _ => head_read_gotat n k s H)).
Qed.

(** And the same without the exemption carrying anything: if the client
    has filed nothing at the exempt index and does not own past it, the
    index needs no clause at all ([HSInduct.butrun_strict_quiet]), so the
    two together cover the branch whichever side of the index the run is
    on. *)
Theorem idle_head_run_strict c d n k s :
  ButRun c d n (k, s) ->
  (HeadReadAt n k s \/ (got_of n (c_got k) = [] /\ c_owner k <= n)) ->
  StrictAttrib k s.
Proof.
  intros Br [H|(Z & Le)].
  - exact (butrun_head_strict c d n k s Br H).
  - exact (butrun_strict_quiet c d n k s Br Z Le).
Qed.

(** ** What is left of the branch

    HS-F195: this theorem reads [HeadReadAt] into its two halves; it does
    **not** reduce the branch to [HeadGroupSingle], and the claim that it
    did is withdrawn.  [HeadReadAt] also asks that the client filed
    exactly one record there, parsed from the same header octets, and not
    a 101; [butrun_head_strict] asks for [HSInduct.ButRun] on top.  Those
    halves are taken up in [HSIdleAnswer]: the server's side is decided
    there (one response, a 408, its header octets), the client's record is
    decided to be a 408 as well, and what is left is the run-level
    induction. *)
Theorem idle_head_obligation_named i k s :
  HeadReadAt i k s -> HeadGroupSingle i s /\ GotAt i k s.
Proof.
  intros H. split; [exact (head_read_group i k s H)|exact (head_read_gotat i k s H)].
Qed.
