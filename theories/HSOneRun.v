(** * HS487–HS489 on a run: the request side is HF's, the response side remains

    [HSOne] reduces HCC v1's verdict on one connection to five conditions
    on the two components' response view tables, given four things about
    the observation: it is well-formed, it records no partial read, the
    writer's table is known, every response was generated for a request,
    and the candidate's judgement holds of the request views.  HS485–HS486
    produced an observation of a run with the first three and the
    judgement in HF's own terms ([HSProjSeq.conn_projection_ev]), and
    HS483–HS484 closed the step from HF's terms to the candidate's.  This
    file puts the three together: on such a run HCC v1's verdict is
    decided by the response view tables alone. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  H1Joint SORead SOResp
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSProjResp HSProjIg HSProjRead HSProjMeet HSProjJoin HSFixed HSHccFix HSProjReq HSProjWf HSProjNone HSProjConn HSProjSeq
  HSQview HSQrun HSHcc1 HSOne.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** The observation of a run, with the candidate's request views in place
    of HF's requests.  Everything HCC v1 asks about the requests holds of
    it; the five conditions that remain are about [wv] and [rv]. *)
Theorem run_one cx g c d l k s n a e :
  STRun c d l (k, s) -> JRun c d jfresh (k, s) ->
  HeadKnown k s -> Framings k s -> reads k -> NoPartial s -> RespSpan k s n a e ->
  S n = s_done s -> S n <= c_owner k ->
  (forall j sp, In (j, sp) (ic_ev l) -> j <= n) ->
  (forall q, In q (map snd (ir_of k s)) -> QN q) ->
  (forall q, In q (map snd (iw_of k)) -> QN q) ->
  exists o', RHccI.iw o' = Some (map (vrow (qvf cx g)) (iw_of k)) /\
    RHccI.ir o' = map (vrow (qvf cx g)) (ir_of k s) /\ RHccI.ip o' = None /\
    RHccI.ObsWF o' /\ NoLoose o' /\ RHccI.HCCI qok o' /\
    forall wv rv rend,
      HCCv1.Safe (one o' [] rend [] wv rv) <->
        (ConnWF qm rmeth o' (wv, rv) /\ EndWF rclose o' wv rend /\
         Views qfull o' /\ ConnFull rfullc o' (wv, rv) /\ Agree rokc (wv, rv)).
Proof.
  intros T R Hk F Rk Np RS Ed Lo Hb Hr Hw.
  destruct (conn_projection_ev c d l k s n a e T R Hk F Rk Np RS Ed Lo Hb)
    as (gs & o & Eiw & Eir & Eip & Eig & _ & Wf & _ & _ & Hc).
  destruct Hc as (H & Vh & Cw & Cr).
  assert (Sr : SameReqs o H).
  { apply (samereqs_qn o H Cr).
    - rewrite Eir. exact Hr.
    - intros q I0. destruct (Cw) as (W & _). destruct (W (iw_of k) Eiw) as (_ & Ev).
      apply Hw. rewrite Ev. exact I0. }
  exists (vobs (qvf cx g) o).
  assert (Nl : NoLoose (vobs (qvf cx g) o)).
  { intros sp I0. cbn [RHccI.ig vobs] in I0. rewrite Eig in I0. exact (ig_no_none gs 0 sp I0). }
  assert (Wf' : RHccI.ObsWF (vobs (qvf cx g) o)) by exact (vobs_obswf _ o Wf).
  assert (Hq : RHccI.HCCI qok (vobs (qvf cx g) o)) by exact (hcci_qviews cx g o H Vh Cw Cr Sr).
  cbn [RHccI.iw RHccI.ir RHccI.ip vobs]. rewrite Eiw, Eir, Eip. cbn [option_map].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Wf'|]. split; [exact Nl|]. split; [exact Hq|].
  intros wv rv rend.
  apply (normal_safe (vobs (qvf cx g) o) wv rv rend Wf'
           ltac:(cbn [RHccI.ip vobs]; exact Eip)
           ltac:(cbn [RHccI.iw vobs]; rewrite Eiw; eexists; reflexivity) Nl Hq).
Qed.

(** With the targets determined as well, the run's verdict is decided by
    the four conditions on the response view tables. *)
Theorem run_one_targets cx g c d l k s n a e :
  STRun c d l (k, s) -> JRun c d jfresh (k, s) ->
  HeadKnown k s -> Framings k s -> reads k -> NoPartial s -> RespSpan k s n a e ->
  S n = s_done s -> S n <= c_owner k ->
  (forall j sp, In (j, sp) (ic_ev l) -> j <= n) ->
  (forall q, In q (map snd (ir_of k s)) -> QN q) ->
  (forall q, In q (map snd (iw_of k)) -> QN q) ->
  (forall q, In q (map snd (ir_of k s)) -> TargetDet cx q) ->
  (forall q, In q (map snd (iw_of k)) -> TargetDet cx q) ->
  exists o', RHccI.iw o' = Some (map (vrow (qvf cx g)) (iw_of k)) /\
    RHccI.ir o' = map (vrow (qvf cx g)) (ir_of k s) /\ RHccI.ip o' = None /\
    forall wv rv rend,
      HCCv1.Safe (one o' [] rend [] wv rv) <->
        (ConnWF qm rmeth o' (wv, rv) /\ EndWF rclose o' wv rend /\
         ConnFull rfullc o' (wv, rv) /\ Agree rokc (wv, rv)).
Proof.
  intros T R Hk F Rk Np RS Ed Lo Hb Hr Hw Tr Tw.
  destruct (conn_projection_ev c d l k s n a e T R Hk F Rk Np RS Ed Lo Hb)
    as (gs & o & Eiw & Eir & Eip & Eig & _ & Wf & _ & _ & Hc).
  destruct Hc as (H & Vh & Cw & Cr).
  assert (Ewof : RHop3.wof o = iw_of k) by (unfold RHop3.wof; rewrite Eiw; reflexivity).
  assert (Sr : SameReqs o H).
  { apply (samereqs_qn o H Cr).
    - rewrite Eir. exact Hr.
    - intros q I0. destruct (Cw) as (W & _). destruct (W (iw_of k) Eiw) as (_ & Ev).
      apply Hw. rewrite Ev. exact I0. }
  assert (Nl : NoLoose (vobs (qvf cx g) o)).
  { intros sp I0. cbn [RHccI.ig vobs] in I0. rewrite Eig in I0. exact (ig_no_none gs 0 sp I0). }
  assert (Wf' : RHccI.ObsWF (vobs (qvf cx g) o)) by exact (vobs_obswf _ o Wf).
  assert (Hq : RHccI.HCCI qok (vobs (qvf cx g) o)) by exact (hcci_qviews cx g o H Vh Cw Cr Sr).
  exists (vobs (qvf cx g) o).
  cbn [RHccI.iw RHccI.ir RHccI.ip vobs]. rewrite Eiw, Eir, Eip. cbn [option_map].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros wv rv rend.
  apply (normal_safe_targets cx g o wv rv rend Wf' Eip
           ltac:(exists (iw_of k); exact Eiw) Nl Hq
           ltac:(rewrite Eir; exact Tr) ltac:(rewrite Ewof; exact Tw)).
Qed.
