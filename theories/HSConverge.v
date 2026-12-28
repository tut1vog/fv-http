(** * HS-V-C, HS606 to HS610 (file HSConverge): the convergence review of
      the main proposition

    The five questions the review asked to answer, with what can be stated
    formally stated here and the rest in docs/hs-v-c-converge-v1.md.

    The one that needed proving is the fourth: which execution classes the
    target subdomain leaves out.  Two of the conditions that looked like
    a narrowing turn out to be consequences of HF's own rules whenever the
    connection's own response says close, which is what HF's writer rule
    for a bare refusal produces ([HFServerConn.bare_refusal]):

    - [said_close_last]: the group that says close is the last group the
      server finished, so "the connection-level response is at the end" is
      not an extra restriction;
    - [HSPre.told_not_reads]: the client that filed it is outside
      [HFClientConn.reads], so the route of HS591-HS605 is the only route
      there, not a convenient one.

    [tail_shape_from_close] puts the two together, and
    [converge_witness] is the non-emptiness the first question asks for.
    No axiom; no file of this line or of HF is changed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSLayers HSShould HSBoth HSAfter HSPrefix HSResolve HSDomRun HSNeeded HSStatus HSFinal HSLow HSRegress HSLayout HSSeam HSCond HSPre HSSides HSNoViol.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** The fourth question: the shape of the target subdomain is HF's own

    A response that says close is the last group the server finished, and
    its mode is [HFServerConn.Halted].  This is [HFServerConn.close_said_closes]
    read off a joint run. *)

Theorem said_close_last c d k s i ws r :
  JRun c d jfresh (k, s) ->
  nth_error (s_said s) i = Some ws -> In r ws -> says_close (rsp_fields r) = true ->
  S i = s_done s /\ s_mode s = Halted.
Proof.
  intros R N I0 C.
  destruct (conn_ends c d k s R) as (_ & Rs & _).
  destruct (close_said_closes d s i ws r Rs N I0 C) as (E & M & _).
  split; [exact E|exact M].
Qed.

Corollary said_close_last_run c d l k s i ws r :
  STRun c d l (k, s) ->
  nth_error (s_said s) i = Some ws -> In r ws -> says_close (rsp_fields r) = true ->
  S i = s_done s /\ s_mode s = Halted.
Proof.
  intros T. exact (said_close_last c d k s i ws r (steady_run _ _ _ (strun_steady _ _ _ _ T))).
Qed.

(** Both halves of the shape at once: where the client has filed a
    response that says close and the server wrote it in group [i], that
    group is the last the server finished and the client is outside
    [HFClientConn.reads].  So neither "at the end" nor "read the archive
    earlier" is a choice this line made. *)
Theorem tail_shape_from_close c d l k s i ws r j :
  STRun c d l (k, s) ->
  nth_error (s_said s) i = Some ws -> In r ws -> says_close (rsp_fields r) = true ->
  In (j, r) (c_got k) ->
  S i = s_done s /\ s_mode s = Halted /\ ~ reads k.
Proof.
  intros T N I0 C Ig.
  destruct (said_close_last_run c d l k s i ws r T N I0 C) as (E & M).
  split; [exact E|]. split; [exact M|].
  destruct (conn_ends c d k s (steady_run _ _ _ (strun_steady _ _ _ _ T))) as (Rk & _).
  exact (told_not_reads c k j r (krun_inv c cfresh k (cfresh_inv c) Rk) Ig C).
Qed.

(** ** The first question: the run-level conditional theorem is not vacuous

    One execution of [HSFinal.DomRange], with its own labels, on whose
    observation [HCCv1.Viol] is ruled out, and whose five obligations all
    come from the run or from the server alone. *)

Theorem converge_witness (cx : HFTargetUri.inbound) (g : request -> nat) :
  DomRange cl2 origin_idle (ak8, as7 []) (ss_after []) /\
  STRun cl2 origin_idle l_after (ak8, as7 []) /\
  ic_ev l_after = [(0, sp200)] ++ [(1, sp408)] /\
  Resolves0 (oafter (qvf cx g gq)) true [(0, sp200)] 1 sp408 /\
  StatOK sts_after sp408 /\
  FinalOK [(0, sp200)] 1 sts_after /\
  ~ HCCv1.Viol (one (oafter (qvf cx g gq)) [] true sts_after wv_after rv_after).
Proof.
  split; [exact after_dom_range_nil|].
  split; [exact (proj2 after_pre_run)|].
  split; [exact after_ic|].
  split; [exact (after_resolves_run cx g)|].
  split; [exact (after_statok_server [])|].
  split; [exact after_finalok_pre|exact (after_noviol cx g)].
Qed.

(** The same run also shows the subdomain's shape is met the way
    [tail_shape_from_close] describes: the 408 the server wrote in group 1
    says close, so that group is the last it finished and the client that
    filed it is closed. *)
Theorem after_tail_shape :
  S 1 = s_done (as7 []) /\ s_mode (as7 []) = Halted /\ ~ reads ak8.
Proof.
  exact (tail_shape_from_close cl2 origin_idle l_after ak8 (as7 []) 1 [HFMultiEx.r408]
           HFMultiEx.r408 1 (proj2 after_pre_run) eq_refl (or_introl eq_refl)
           r408_says_close (or_intror (or_introl eq_refl))).
Qed.
