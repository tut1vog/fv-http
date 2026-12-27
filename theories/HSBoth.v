(** * HS516–HS520: the review's corrections, and the two-sided SHOULD domain

    The review of #811 (HS-F222 to HS-F227) asked for three things, and
    this file is all three.

    First (HS-F222, HS-F223): the frozen domains do not give the
    conditions the attribution theorems need.  [HSJudge] already proves
    [HSJudge.dom_keep_framings_strict] and
    [HSJudge.dom_should_framings_strict], so HS512 proved nothing new,
    and the premise [HFMulti.Framings] is not something the domain
    supplies: [HSClose.idle_head_witness] is a run of the frozen SHOULD
    domain, with both ends at [HFContext.Should], on which [Framings]
    fails.  [dom_should_framings_no] and [dom_keep_framings_no] are that
    witness as a universal negation.  So [StrictAttrib] on the whole
    domain stays open, and the remaining obligation is the runs where
    [Framings] fails, not a search for a proof of [Framings].

    Second (HS-F225): HS490's verdict is an existential - it exhibits one
    observation and one pair of view tables and judges that safe.  That
    is not yet "no violation", because a violation could in principle be
    pinned on another observation of the same run.  [normal_proj_hcci]
    removes the gap for everything but the response views: *every*
    observation that meets the projection contract of a normal connection
    satisfies the candidate [RHccI.HCCI], whatever its order of response
    instances.  [normal_proj_noviol] turns that into the verdict, and
    [normal_proj_viol_views] states the residue exactly: a violation on a
    normal connection can only be a disagreement between the two
    components' views of a response, never a mismatch of the
    communication history itself.

    Third (HS-F227): [HSFixed.DomShould] is the frozen domain, which asks
    the server for [HFContext.Should], the client not to drift, and the
    deployment for [HSFixed.CloseOn408].  That is not the protocol's own
    SHOULD level.  [DomBoth] is: the RFC obligations of [HSHccFix.ExecRfc]
    and both ends at [HFContext.Should], with no extra policy and no
    condition on the client's steps beyond the protocol.  [dom_both_safe_no]
    settles two of its three cells and [cross_not_both] says why the third
    is not settled by HS274's run. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSLimit HSClose HSJudge HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSLayers HSShould.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** HS518 (HS-F223): the frozen domains do not give [Framings]

    [HSClose.idle_head_witness] is the run HS-IV built for exactly this
    purpose: a HEAD request the server has not read, so neither end can
    yet agree about the framing of its response.  It is a path of the
    frozen domain, with both ends at [Should] and sound limits, and it
    has strict attribution - the failure is of the premise, not of
    attribution. *)

Theorem dom_should_not_framings : exists c d k s ss,
  DomShould c d (k, s) ss /\ obeys (c_lv c) Should /\ obeys (k_lv d) Should /\
  ~ Framings k s /\ StrictAttrib k s.
Proof.
  destruct idle_head_witness
    as (c & d & k & s & ss & Oc & Od & G & _ & _ & _ & Lo & _ & _ & _ & _ & _ & NF & _ & Sa).
  exists c, d, k, s, ss.
  split; [split; [split; [exact Lo|exact G]|exact Od]|].
  split; [exact Oc|]. split; [exact Od|]. split; [exact NF|exact Sa].
Qed.

Corollary dom_keep_not_framings : exists c d k s ss,
  DomKeep c d (k, s) ss /\ ~ Framings k s /\ StrictAttrib k s.
Proof.
  destruct dom_should_not_framings as (c & d & k & s & ss & Ds & _ & _ & NF & Sa).
  exists c, d, k, s, ss. split; [exact (dom_should_keep c d (k, s) ss Ds)|].
  split; [exact NF|exact Sa].
Qed.

(** So neither frozen domain entails the premise of
    [HSJudge.dom_keep_framings_strict], and the two cells HS512 reported
    as closed are open. *)
Theorem dom_should_framings_no :
  ~ (forall c d k s ss, DomShould c d (k, s) ss -> Framings k s).
Proof.
  intros H. destruct dom_should_not_framings as (c & d & k & s & ss & Ds & _ & _ & NF & _).
  exact (NF (H c d k s ss Ds)).
Qed.

Theorem dom_keep_framings_no :
  ~ (forall c d k s ss, DomKeep c d (k, s) ss -> Framings k s).
Proof.
  intros H. destruct dom_keep_not_framings as (c & d & k & s & ss & Dk & NF & _).
  exact (NF (H c d k s ss Dk)).
Qed.

(** ** HS517 (HS-F225): every faithful observation of a normal connection

    The contract is HS490's own: the writer's requests and the reader's
    reads with their views, no partial read, the client's records from
    the run's labels, and each request's response instances exactly the
    records filed under it.  Nothing fixes the order of [RHccI.ig], and
    nothing fixes the connection-level entries it may also carry. *)
Definition ProjObs (cx : HFTargetUri.inbound) (g : request -> nat) (l : list jev)
                   (k : cconn) (s : sconn) (o : @RHccI.iobs qview) : Prop :=
  RHccI.iw o = Some (map (vrow (qvf cx g)) (iw_of k)) /\
  RHccI.ir o = map (vrow (qvf cx g)) (ir_of k s) /\
  RHccI.ip o = None /\ RHccI.ic o = ic_ev l /\
  (forall i, RHccI.inst_at (RHccI.ig o) i = RHccI.recs_at (ic_ev l) i).

(** The candidate reads [RHccI.ig] only through [RHccI.inst_at], so two
    observations that agree on the contract's data agree on its
    judgement. *)
Lemma hcci_transfer (o o' : @RHccI.iobs qview) :
  RHccI.iw o' = RHccI.iw o -> RHccI.ir o' = RHccI.ir o -> RHccI.ip o' = RHccI.ip o ->
  RHccI.ic o' = RHccI.ic o ->
  (forall i, RHccI.inst_at (RHccI.ig o') i = RHccI.inst_at (RHccI.ig o) i) ->
  RHccI.HCCI qok o -> RHccI.HCCI qok o'.
Proof.
  intros Ew Er Ep Ec Eg (H & V & (W1 & W2 & W3) & (R1 & R2 & R3)).
  exists H. split; [exact V|]. split.
  - split; [rewrite Ew; exact W1|].
    split; [rewrite Ec; exact W2|rewrite Ec; exact W3].
  - split; [rewrite Er; exact R1|].
    split; [rewrite Ep, Er; exact R2|intros j; rewrite Eg; exact (R3 j)].
Qed.

Theorem normal_proj_hcci cx g c d l k s n :
  STRun c d l (k, s) -> JRun c d jfresh (k, s) -> Normal cx l k s n ->
  forall o, ProjObs cx g l k s o -> RHccI.HCCI qok o.
Proof.
  intros T R (Hk & F & Rk & Np & (a & b & RS) & Ed & Lo & Hb & Hr & Hw & _ & _).
  intros o (Ew & Er & Ep & Ec & Eg).
  destruct (conn_projection_gs c d l k s n a b T R Hk F Rk Np RS Ed Lo Hb)
    as (gs & o0 & Eiw & Eir & Eip & _ & Eic & _ & Erec & Hc & _ & _).
  destruct Hc as (H & Vh & Cw & Cr).
  assert (Sr : SameReqs o0 H).
  { apply (samereqs_qn o0 H Cr).
    - rewrite Eir. intros q I0. exact (proj1 (Hr q I0)).
    - intros q I0. destruct Cw as (W & _). destruct (W (iw_of k) Eiw) as (_ & Ev).
      apply Hw. rewrite Ev. exact I0. }
  pose proof (hcci_qviews cx g o0 H Vh Cw Cr Sr) as Hq.
  apply (hcci_transfer (vobs (qvf cx g) o0) o).
  - cbn [RHccI.iw vobs]. rewrite Eiw, Ew. reflexivity.
  - cbn [RHccI.ir vobs]. rewrite Eir, Er. reflexivity.
  - cbn [RHccI.ip vobs]. rewrite Eip, Ep. reflexivity.
  - cbn [RHccI.ic vobs]. rewrite Eic, Ec. reflexivity.
  - intros i. cbn [RHccI.ig vobs]. rewrite Eg, <- (Erec i), Eic. reflexivity.
  - exact Hq.
Qed.

(** The verdict, for every observation of the contract and every pair of
    view tables the two components agree on. *)
Theorem normal_proj_noviol cx g c d l k s n rend wv rv :
  STRun c d l (k, s) -> JRun c d jfresh (k, s) -> Normal cx l k s n ->
  forall o, ProjObs cx g l k s o -> Agree rokc (wv, rv) ->
  ~ HCCv1.Viol (one o [] rend [] wv rv).
Proof.
  intros T R Nm o P Ag (_ & Nc). apply Nc. apply (proj2 (one_cons o [] rend [] wv rv)).
  split; [left; apply (proj2 (RHccI.hccix_nil qok o)); exact (normal_proj_hcci cx g c d l k s n T R Nm o P)|exact Ag].
Qed.

(** And the residue, stated as the review asked: on a normal connection a
    violation can only be a disagreement about a response's own view. *)
Corollary normal_proj_viol_views cx g c d l k s n rend wv rv :
  STRun c d l (k, s) -> JRun c d jfresh (k, s) -> Normal cx l k s n ->
  forall o, ProjObs cx g l k s o -> HCCv1.Viol (one o [] rend [] wv rv) ->
  ~ Agree rokc (wv, rv).
Proof.
  intros T R Nm o P Vl Ag. exact (normal_proj_noviol cx g c d l k s n rend wv rv T R Nm o P Ag Vl).
Qed.

(** ** HS519 (HS-F227): the protocol's own two-sided SHOULD domain

    No extra deployment policy, and no condition on the client's steps
    beyond what the RFC asks of it. *)
Definition DomBoth (c : ccfg) (d : scfg) (b : cconn * sconn) (ss : list sconn) : Prop :=
  ExecRfc c d b ss /\ obeys (c_lv c) Should /\ obeys (k_lv d) Should.

Theorem dom_both_rfc c d b ss : DomBoth c d b ss -> ExecRfc c d b ss.
Proof. intros (E & _). exact E. Qed.

(** The frozen domain is inside it once the client is at [Should] too. *)
Theorem dom_should_both c d b ss : DomShould c d b ss -> obeys (c_lv c) Should -> DomBoth c d b ss.
Proof.
  intros Ds Oc. split; [exact (exec_policy_rfc c d b ss (dom_should_policy c d b ss Ds))|].
  split; [exact Oc|exact (proj2 Ds)].
Qed.

Theorem dom_both_nonvacuous : exists c d k s ss, DomBoth c d (k, s) ss.
Proof.
  destruct dom_should_not_framings as (c & d & k & s & ss & Ds & Oc & _ & _ & _).
  exists c, d, k, s, ss. exact (dom_should_both c d (k, s) ss Ds Oc).
Qed.

(** ** HS520: the two cells of [DomBoth] that the existing witnesses settle

    The [OPTIONS *] run of HS501 has both ends at [Should], so it is in
    this domain as well: "every run is safe" fails here too, and a gap
    exists here too.  The reason is the one HS509 gave - the asterisk
    form of the request target has no identity for HCC v1's completeness
    requirement - and it says nothing about the request direction. *)
Theorem dom_both_safe_no g : exists m o wv rv,
  DomBoth cl2 origin_idle (ok4, os3 m) [os3 m; os2 m; os1 m; sfresh] /\
  c_sent ok4 = [oq] /\
  RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of ok4)) /\
  RHccI.ir o = map (vrow (qvf cxh g)) (ir_of ok4 (os3 m)) /\
  RHccI.ic o = ic_ev l_opts /\
  HCCv1.Gap (one o [] true [((0, length HFMultiEx.t408), 408)] wv rv) /\
  ~ HCCv1.Safe (one o [] true [((0, length HFMultiEx.t408), 408)] wv rv).
Proof.
  destruct (dom_should_safe_no g) as (m & o & wv & rv & Ds & Es & Ew & Er & Ec & Gp & Ns).
  exists m, o, wv, rv.
  split; [exact (dom_should_both cl2 origin_idle (ok4, os3 m) _ Ds I)|].
  split; [exact Es|]. split; [exact Ew|]. split; [exact Er|]. split; [exact Ec|].
  split; [exact Gp|exact Ns].
Qed.

(** The same, with the quantifier where HS-F220 asked for it: on this
    run no observation that carries the request the client wrote is
    judged safe, whatever the rest of the observation. *)
Theorem dom_both_no_safe_universal g : exists m,
  DomBoth cl2 origin_idle (ok4, os3 m) [os3 m; os2 m; os1 m; sfresh] /\
  (forall (o : @RHccI.iobs qview) xs b sts wv rv,
     RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of ok4)) ->
     ~ HCCv1.Safe (one o xs b sts wv rv)).
Proof.
  destruct (dom_both_safe_no g) as (m & _ & _ & _ & Db & _).
  destruct (exec_base_no_safe_universal g) as (m0 & _ & Nu & _).
  exists m. split; [exact Db|exact Nu].
Qed.

(** HS274's run does not settle the third cell: its client is at
    [HFContext.Must], not [Should], so it is outside this domain -
    [HSDomains.cross_not_should]. *)
Theorem cross_not_both m ss : ~ DomBoth cl_lax origin_late (km5, sm4 m) ss.
Proof. intros (_ & Oc & _). exact (cross_not_should Oc). Qed.
