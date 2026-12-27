(** * HS511–HS515: what the SHOULD domain gives without any further condition

    [HSLayers] left one cell of the twelve open: whether a run whose
    client keeps can violate HCC v1.  This file is the positive half of
    the work on that cell.  It does not close it; it says what the domain
    gives for free, and so narrows what a violation there would have to
    look like.

    [HSFixed.DomKeep] asks [HSClose.NoDriftStep] of every client step.
    By [HSClose.jpathg_jpathd] such a path is a [HSLimit.JPathD] and so a
    [HSIdle.JRunD], and [HSIdle.jrunk_jrund_iff] turns that into a
    [HSIdle.JRunK]: every client step keeps.  On such a run, with the two
    ends agreeing about HEAD ([HFMulti.Framings]):

    - [dom_keep_strict]: [HSParse.StrictAttrib] holds - every response
      the client filed at index [i] is one the server decided at that
      same index.  This is index-level attribution, and it is exactly
      what fails on HS274's run.
    - [dom_keep_rv]: with the client still reading, there is a labelling
      of the run for which [SOResp.InstAttribRV] holds - interval-level
      attribution: the records under index [i] are the responses of
      group [i], one by one, at their own places in the octets both ends
      saw.

    Neither needs the connection to be covered, answered or fully read,
    and neither needs the candidate's own judgement.  HS-IV left
    [StrictAttrib] on this domain open (HS-F152) because it derived
    [Framings] from [HSFixed.SeenRefusalStep] and a log without 408s;
    taking [Framings] as the hypothesis it already is elsewhere removes
    both conditions.

    What is still missing for [forall e in DomShould, ~ Viol] is the step
    from these two facts to HCC v1's own consistency, which goes through
    a group table ([HSProjSeq.conn_projection_gs]) and therefore still
    carries the normal-connection conditions.  Under those,
    [dom_should_noviol_normal] gives the verdict. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSLimit HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSLayers.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** HS511: a keeping path is a keeping run *)

Theorem dom_keep_jrund c d k s ss : DomKeep c d (k, s) ss -> JRunD c d jfresh (k, s).
Proof.
  intros (_ & G). apply (jpathd_jrund c d (k, s) ss).
  apply (proj1 (jpathg_jpathd c d (k, s) ss)).
  exact (jpathg_both_left NoDriftStep RefusalStep CloseOn408 c d (k, s) ss G).
Qed.

Theorem dom_keep_jrunk c d k s ss : DomKeep c d (k, s) ss -> JRunK c d jfresh (k, s).
Proof.
  intros D. exact (proj2 (jrunk_jrund_iff c d jfresh (k, s)) (dom_keep_jrund c d k s ss D)).
Qed.

(** ** HS512: index-level attribution, with no condition on the connection *)

Theorem dom_keep_strict c d k s ss : DomKeep c d (k, s) ss -> Framings k s -> StrictAttrib k s.
Proof. intros D Fr. exact (strict_attrib_nodrift c d k s (dom_keep_jrund c d k s ss D) Fr). Qed.

Corollary dom_should_strict c d k s ss : DomShould c d (k, s) ss -> Framings k s -> StrictAttrib k s.
Proof. intros D Fr. exact (dom_keep_strict c d k s ss (dom_should_keep c d (k, s) ss D) Fr). Qed.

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
  pose proof (jrund_jrun c d jfresh (k, s) (dom_keep_jrund c d k s ss (dom_should_keep c d (k, s) ss D))) as R.
  destruct (run_normal_safe cx g c d l k s n rend T R Nm) as (o & wv & rv & Eiw & Eir & Eip & Eic & _ & Sf).
  exists o, wv, rv.
  split; [exact Eiw|]. split; [exact Eir|]. split; [exact Eip|]. split; [exact Eic|].
  split; [exact Sf|].
  destruct (HCCv1.verdicts_disjoint (one o [] rend [] wv rv)) as (Nsv & _).
  intros Vl. exact (Nsv (conj Sf Vl)).
Qed.

(** ** HS515: so a violation in the frozen domain would have to be abnormal

    Putting the two together: on a [DomShould] run whose client still
    reads and whose two ends agree about HEAD, both levels of attribution
    hold; and if such a run is also normal, the verdict is safe, hence not
    a violation.  A violation in this domain would therefore have to come
    from a connection that is not normal - an entry not yet answered, a
    partial read, octets the client has not read, or a group the client
    read only in part - and not from attribution going wrong. *)
Theorem dom_should_attributes c d k s ss : DomShould c d (k, s) ss -> Framings k s -> reads k ->
  StrictAttrib k s /\ exists l, KTRun c d l (k, s) /\ InstAttribRV k s l.
Proof.
  intros D Fr Rk.
  split; [exact (dom_should_strict c d k s ss D Fr)|exact (dom_should_rv c d k s ss D Fr Rk)].
Qed.
