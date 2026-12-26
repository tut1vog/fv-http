(** * HS-IV-S (fifth batch): HS401 and HS402, the separated induction, and what it leaves

    The pieces of this round are a preservation statement for the
    separated clause ([HSKeepBut]), a reading of the client's read point
    ([HSStart]), a closure of one branch at the level of runs
    ([HSFiled]), and a predicate that decides the three classes
    ([HSCases]).  This batch puts them in one induction and says exactly
    what the induction still wants.

    It is not a verdict on [HSFixed.DomShould] or [HSFixed.DomKeep].  What
    it is: the shape of the proof those verdicts need, with every
    discharged obligation discharged and every remaining one named.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS401: the induction, in the separated form

    A run whose every step keeps the separated clause.  The server steps
    ask [HSKeepBut.GroupsKeep]; the client steps ask nothing of the index
    they file at when it is the exempt one, and the clause there
    otherwise.  Nothing asks for [HFMulti.Framings], for a level, or for
    an execution domain. *)
Lemma gotinvbut_fresh n : GotInvBut n (fst jfresh) (snd jfresh).
Proof.
  intros i _ Hi. exfalso. cbn [fst jfresh cfresh] in Hi.
  destruct Hi as [Ne|Lt]; [apply Ne; reflexivity|].
  unfold c_owner in Lt. cbn [c_sent c_wait cfresh length] in Lt. lia.
Qed.

Lemma gotinvbut_same n k k' s : GotInvBut n k s -> c_got k' = c_got k -> c_owner k' = c_owner k ->
  GotInvBut n k' s.
Proof.
  intros B Eg Eo i Ne Hi. rewrite Eg, Eo in Hi.
  destruct (B i Ne Hi) as (ws & N & F2 & L). exists ws. rewrite Eg, Eo.
  split; [exact N|]. split; [exact F2|exact L].
Qed.

Inductive ButRun (c : ccfg) (d : scfg) (n : nat) : cconn * sconn -> Prop :=
| BR_here : ButRun c d n jfresh
| BR_server k s s' : ButRun c d n (k, s) -> JStep c d (k, s) (k, s') -> GroupsKeep k s s' ->
    ButRun c d n (k, s')
| BR_quiet k k' s : ButRun c d n (k, s) -> JStep c d (k, s) (k', s) ->
    c_got k' = c_got k -> c_owner k' = c_owner k -> ButRun c d n (k', s)
| BR_file k k' s r : ButRun c d n (k, s) -> JStep c d (k, s) (k', s) ->
    c_got k' = c_got k ++ [(c_owner k, r)] -> c_owner k' = c_owner k ->
    (c_owner k <> n -> GotAt (c_owner k) k' s) -> ButRun c d n (k', s)
| BR_advance k k' s r : ButRun c d n (k, s) -> JStep c d (k, s) (k', s) ->
    c_got k' = c_got k ++ [(c_owner k, r)] -> c_owner k' = S (c_owner k) ->
    (c_owner k <> n -> GotAt (c_owner k) k' s) -> ButRun c d n (k', s)
| BR_move k k' s : ButRun c d n (k, s) -> JStep c d (k, s) (k', s) ->
    c_got k' = c_got k -> c_owner k' = S (c_owner k) ->
    (c_owner k <> n -> GotAt (c_owner k) k' s) -> ButRun c d n (k', s).

Theorem butrun_jrun c d n b : ButRun c d n b -> JRun c d jfresh b.
Proof.
  induction 1 as [|k s s' _ IH H _|k k' s _ IH H _ _|k k' s r _ IH H _ _ _
                 |k k' s r _ IH H _ _ _|k k' s _ IH H _ _ _];
    [apply JR_here|exact (JR_step _ _ _ _ _ IH H)..].
Qed.

Theorem butrun_gotinvbut c d n b : ButRun c d n b -> GotInvBut n (fst b) (snd b).
Proof.
  induction 1 as [|k s s' _ IH H Gk|k k' s _ IH H Eg Eo|k k' s r _ IH H Eg Eo Hn
                 |k k' s r _ IH H Eg Eo Hn|k k' s _ IH H Eg Eo Hn]; cbn [fst snd] in *.
  - exact (gotinvbut_fresh n).
  - exact (gotinvbut_server n k s s' IH Gk).
  - exact (gotinvbut_same n k k' s IH Eg Eo).
  - exact (gotinvbut_file n k k' s r IH Eg Eo Hn).
  - exact (gotinvbut_file_advance n k k' s r IH Eg Eo Hn).
  - exact (gotinvbut_advance n k k' s IH Eg Eo Hn).
Qed.

(** With the clause at the exempt index, the whole invariant -- and so
    attribution. *)
Corollary butrun_gotinv c d n k s : ButRun c d n (k, s) ->
  (got_of n (c_got k) <> [] \/ n < c_owner k -> GotAt n k s) -> GotInv k s.
Proof.
  intros Br T. exact (gotinv_of_but n k s (butrun_gotinvbut c d n (k, s) Br) T).
Qed.

Corollary butrun_strict c d n k s : ButRun c d n (k, s) ->
  (got_of n (c_got k) <> [] \/ n < c_owner k -> GotAt n k s) -> StrictAttrib k s.
Proof.
  intros Br T.
  exact (gotinv_strict c d k s (butrun_jrun c d n (k, s) Br) (butrun_gotinv c d n k s Br T)).
Qed.

(** And where nothing is filed at the exempt index and the client has not
    passed it, the clause there is vacuous
    ([HSTail.gotinv_of_but_quiet]): the induction alone settles it. *)
Corollary butrun_strict_quiet c d n k s : ButRun c d n (k, s) ->
  got_of n (c_got k) = [] -> c_owner k <= n -> StrictAttrib k s.
Proof.
  intros Br Z Le.
  exact (gotinv_strict c d k s (butrun_jrun c d n (k, s) Br)
           (gotinv_of_but_quiet n k s (butrun_gotinvbut c d n (k, s) Br) Z Le)).
Qed.

(** HS-F178: a step that files a **final** response is a [BR_advance], and
    its obligation is discharged by the same argument as the step that
    stays.  [HFClientConn.K_final] moves the owner index on by one
    ([HSFiled.owner_advance]), so this -- not [BR_file] -- is the
    constructor a 400 or a 408 takes.

    This is one constructor's obligation at one index, not the induction's
    coverage: it says what to supply, not that a domain supplies it. *)
Theorem butrun_final_step c d n k k' s q r r2 rq eof m2 x2 c2 :
  ButRun c d n (k, s) -> JStep c d (k, s) (k', s) ->
  got_of (c_owner k) (c_got k) = [] ->
  c_got k' = c_got k ++ [(c_owner k, r2)] -> c_owner k' = S (c_owner k) ->
  nth_error (vgroups s) (c_owner k) = Some [r] ->
  (exists w dd kk z, Wrote (req_method q) (offers_upgrade q) [r] w dd kk /\ c_in k = w ++ z) ->
  Resp rq eof m2 (c_in k) r2 x2 c2 -> HeadDecides m2 (rsp_status r2) ->
  ButRun c d n (k', s).
Proof.
  intros Br St Eg Eg' Eo Nw Hin H2 (Nt & Nb).
  refine (BR_advance c d n k k' s r2 Br St Eg' Eo (fun _ => _)).
  exact (run_start_gotat_advance k s k' q r r2 rq eof m2 x2 c2 Nw Hin H2 Nt Nb
           (filed_once (c_owner k) k k' r2 Eg Eg') Eo).
Qed.

(** ** HS402: where [HSFixed.DomShould] stands

    [HSTimeout.keep400_cases] covers [HSAlign.DomKeep400] in three: strict
    attribution outright, a terminal 408, or an [Idled] entry at a HEAD's
    index.  [HSCases] decides the last of those: the method there is a
    HEAD, so the head of the response settles the whole clause. *)
Theorem idle_head_decides k s i m q st : nth_error (s_log s) i = Some (Idled m) ->
  nth_error (c_sent k) i = Some q -> req_method q = s_HEAD -> st <> 101 ->
  HeadDecides (req_method q) st.
Proof. intros _ _ Eq N. rewrite Eq. exact (decides_head st N). Qed.

(** HS-F182: what this settles on that domain is **the HEAD's half of the
    body obligation at that one index**, not the class.  The method there
    is a HEAD, so the head of the response settles the whole clause; but
    the premises below are still [HSFiled.run_file_strict]'s, at that one
    index, and [HSTimeout.keep400_cases]'s three-way cover stands with
    every one of its branches still to be proved.  Nothing here removes a
    class from that cover.

    The step is also **local**: [HSAlign.DomKeep400] was a premise of the
    first form of this corollary only because the theorem it calls wanted
    a [HFConn.JRun] for the state before the step, and that theorem no
    longer does (HS-F183).  So the domain is gone from the statement
    rather than left standing unused; what the domain decides is which
    classification this answers, not this step. *)
Corollary keep400_idle_head_strict k k' s q r r2 rq eof x2 c2 i m :
  nth_error (s_log s) i = Some (Idled m) -> nth_error (c_sent k) i = Some q ->
  req_method q = s_HEAD -> i = c_owner k ->
  (exists c0 d0, JRun c0 d0 jfresh (k', s)) ->
  got_of i (c_got k) = [] ->
  nth_error (vgroups s) i = Some [r] ->
  (exists w dd kk z, Wrote (req_method q) (offers_upgrade q) [r] w dd kk /\ c_in k = w ++ z) ->
  Resp rq eof (req_method q) (c_in k) r2 x2 c2 -> rsp_status r2 <> 101 ->
  GotInvBut i k s ->
  c_got k' = c_got k ++ [(i, r2)] ->
  (c_owner k' = c_owner k \/ c_owner k' = S (c_owner k)) ->
  StrictAttrib k' s.
Proof.
  intros Nl Q Eq Ei (c0 & d0 & R') Eg Nw Hin H2 N1 B Eg' Eo.
  rewrite Ei in Eg, Nw, B, Eg'.
  refine (run_file_strict_decides c0 d0 k k' s q r r2 rq eof (req_method q) x2 c2
            R' Eg Nw Hin H2 _ B Eg' Eo).
  exact (idle_head_decides k s i m q (rsp_status r2) Nl Q Eq N1).
Qed.

(** What is left, stated once.  On [HSAlign.DomKeep400] the classes are:

    - strict attribution outright, where the framing condition holds
      ([HSTimeout.keep400_cases], first case);
    - a terminal 408, where the head decides only for a HEAD
      ([HSCases.case_408]) and the body half is open for any other
      method;
    - an [Idled] entry at a HEAD's index, where the head decides
      ([idle_head_decides]) and the clause follows from
      [HSFiled.run_file_strict]'s premises at that index
      ([keep400_idle_head_strict]).

    So the one obligation that no result of this round discharges is the
    body half of [HFDuplex.SentAs] at a refusal answering a method that
    carries a body.  [HSFixed.DomShould] and [HSFixed.DomKeep] stay OPEN
    on that obligation, and on the question whether the states in which it
    bites are reachable there at all. *)
Theorem keep400_what_is_left c d k s ss : DomKeep400 c d (k, s) ss ->
  (Framings k s /\ StrictAttrib k s /\ (live k -> SimAttrib k s /\ SimExact k s))
  \/ Terminal408 s \/ IdleHead k s.
Proof. exact (keep400_cases c d k s ss). Qed.

Theorem refusal_body_is_the_gap m st : 300 <= st -> st <> 304 -> m <> s_HEAD ->
  ~ HeadDecides m st /\ tunnel m st = false.
Proof.
  intros Le N3 Ne. split.
  - intros H. exact (Ne (proj1 (refusal_decides_iff m st Le N3) H)).
  - exact (refusal_no_tunnel m st ltac:(lia)).
Qed.
