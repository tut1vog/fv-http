(** * HS511-HS515: what the frozen SHOULD domain gives, and what it does not

    [HSLayers] left one cell of the twelve open: whether a run whose
    client keeps can violate HCC v1.  This file is about that cell.  It
    does not close it, and - after the review of HS-F222 - it does not
    claim to move it either.

    [HSFixed.DomKeep] asks [HSClose.NoDriftStep] of every client step.
    By [HSClose.jpathg_jpathd] such a path is a [HSLimit.JPathD] and so a
    [HSIdle.JRunD], and [HSIdle.jrunk_jrund_iff] turns that into a
    [HSIdle.JRunK]: every client step keeps ([dom_keep_jrunk]).  On such a
    run, with the two ends agreeing about HEAD ([HFMulti.Framings]):

    - index-level attribution ([HSParse.StrictAttrib]) holds.  This is
      *not* new: [HSJudge.dom_keep_framings_strict] and
      [HSJudge.dom_should_framings_strict] already prove it, and this file
      only uses them.  The cells [DomKeep -> StrictAttrib] and
      [DomShould -> StrictAttrib], without the premise, stay open, and
      [HSBoth.dom_should_framings_no] shows the premise is not something
      the domain supplies.
    - [dom_keep_rv]: with the client still reading, there is a labelling
      of the run for which [SOResp.InstAttribRV] holds - interval-level
      attribution: the records under index [i] are the responses of
      group [i], one by one, at their own places in the octets both ends
      saw.  Read its scope as [SOResp.InstAttribRV] states it (HS-F224):
      it speaks of the indices the client has passed
      ([HFClientConn.c_owner]), and it needs [HFMulti.Framings] and
      [HFMulti.reads].  A group the client has only filed in part at the
      index it is reading now, a client that has closed, and a run whose
      two ends frame a response differently are all outside it.

    What is still missing for [forall e in DomShould, ~ Viol] is the step
    from these facts to HCC v1's own consistency, which goes through a
    group table ([HSProjSeq.conn_projection_gs]) and therefore still
    carries the normal-connection conditions.  Under those,
    [dom_should_noviol_normal] exhibits a safe observation, and
    [HSBoth.normal_proj_hcci] is the form that quantifies over every
    faithful observation of such a connection. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSLimit HSClose HSJudge HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSLayers.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** HS511: a keeping path is a keeping run

    [HSJudge.dom_keep_jrund] already takes the path to [HSIdle.JRunD];
    what is added here is the step to [HSIdle.JRunK], which is what the
    interval-level result below consumes. *)

Theorem dom_keep_jrunk c d k s ss : DomKeep c d (k, s) ss -> JRunK c d jfresh (k, s).
Proof.
  intros D.
  exact (proj2 (jrunk_jrund_iff c d jfresh (k, s)) (dom_keep_jrund c d (k, s) ss D)).
Qed.

(** ** HS512 (HS-F222): index-level attribution is HSJudge's, not new

    [HSJudge.dom_keep_framings_strict] and
    [HSJudge.dom_should_framings_strict] are the theorems for this, and
    they carry the same premise.  Nothing here strengthens them: the
    unconditional cells stay open, and [HSBoth.dom_keep_framings_no]
    proves the premise is not derivable from the domain. *)

(** ** HS513: interval-level attribution, with no condition on the connection *)

Theorem dom_keep_rv c d k s ss : DomKeep c d (k, s) ss -> Framings k s -> reads k ->
  exists l, KTRun c d l (k, s) /\ InstAttribRV k s l.
Proof.
  intros D Fr Rk.
  exact (jrunk_rv c d k s (dom_keep_jrunk c d k s ss D) (proj1 (framings_body_rule k s) Fr) Rk).
Qed.

Corollary dom_should_rv c d k s ss : DomShould c d (k, s) ss -> Framings k s -> reads k ->
  exists l, KTRun c d l (k, s) /\ InstAttribRV k s l.
Proof. intros D Fr Rk. exact (dom_keep_rv c d k s ss (dom_should_keep c d (k, s) ss D) Fr Rk). Qed.

(** Read within the scope [SOResp.InstAttribRV] fixes (HS-F224): the
    indices the client has passed, with both ends framing alike and the
    client still reading.  It does not say that response instances cannot
    go wrong anywhere on this domain. *)

(** The witness of HS274 is outside this domain for the reason HS-V-C
    gave: its client drifts ([HSLayers.cross_drifts]), and a drifting step
    does not keep.  So nothing above is vacuously true of it. *)
Theorem cross_not_keeps : ~ Keeps km1 km2.
Proof. intros K. exact (keeps_nodrift km1 km2 K cross_drifts). Qed.

(** ** HS514: the verdict on a normal connection in the frozen domain *)

Theorem dom_should_noviol_normal cx g c d l k s n ss rend :
  DomShould c d (k, s) ss -> STRun c d l (k, s) -> Normal cx l k s n ->
  exists o wv rv,
    RHccI.iw o = Some (map (vrow (qvf cx g)) (iw_of k)) /\
    RHccI.ir o = map (vrow (qvf cx g)) (ir_of k s) /\
    RHccI.ip o = None /\ RHccI.ic o = ic_ev l /\
    HCCv1.Safe (one o [] rend [] wv rv) /\ ~ HCCv1.Viol (one o [] rend [] wv rv).
Proof.
  intros D T Nm.
  pose proof (jrund_jrun c d jfresh (k, s) (dom_keep_jrund c d (k, s) ss (dom_should_keep c d (k, s) ss D))) as R.
  destruct (run_normal_safe cx g c d l k s n rend T R Nm) as (o & wv & rv & Eiw & Eir & Eip & Eic & _ & Sf).
  exists o, wv, rv.
  split; [exact Eiw|]. split; [exact Eir|]. split; [exact Eip|]. split; [exact Eic|].
  split; [exact Sf|].
  destruct (HCCv1.verdicts_disjoint (one o [] rend [] wv rv)) as (Nsv & _).
  intros Vl. exact (Nsv (conj Sf Vl)).
Qed.

(** ** HS515: the two levels of attribution, under their premises

    On a [HSFixed.DomShould] run whose client still reads and whose two
    ends agree about HEAD, both levels of attribution hold.  That is the
    whole of it.  It does not follow that a violation in this domain must
    come from a connection that is not normal: the premises above are not
    given by the domain (HS-F223), and the verdict of
    [dom_should_noviol_normal] is about the observation it exhibits, not
    about every observation of the run (HS-F225).  [HSBoth] is where both
    gaps are stated as theorems. *)
Theorem dom_should_attributes c d k s ss : DomShould c d (k, s) ss -> Framings k s -> reads k ->
  StrictAttrib k s /\ exists l, KTRun c d l (k, s) /\ InstAttribRV k s l.
Proof.
  intros D Fr Rk.
  split; [exact (dom_should_framings_strict c d k s ss D Fr)|exact (dom_should_rv c d k s ss D Fr Rk)].
Qed.
