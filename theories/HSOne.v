(** * HS487–HS489: the request side of HCC v1 on a normal connection

    [HSHcc1.one_safe] lists what HCC v1 asks of one HF connection.  This
    file discharges every item of that list which is about the requests,
    and leaves standing exactly the items which are about the two
    components' views of the **responses**.

    Three steps.  First, the candidate's request views are not requests,
    so the tables of HS485–HS486 have to be carried along a map on values
    ([vobs], [vhist]); well-formedness is about spans alone, so it
    transports ([vobs_obswf]), and so do the two halves of the candidate's
    judgement ([vobs_compatwi], [vobs_compatri]).  Second, the one place
    where the values matter is [RHccI.CompatRI]'s agreement, and there
    HF's guarantee is [SpRun.req_sim] while HCC v1 asks for
    [RField5.qok]; the step between them is HS483–HS484's: the two sides
    hold the same request ([SameReqs]), and then agreement is reflexivity
    ([hcci_qviews]).  Third, on a connection whose every response was
    generated for a request ([NoLoose]) the statuses play no part, so the
    candidate's verdict reduces to the conditions on the view tables
    ([normal_wf], [normal_complete], [normal_cons], [normal_safe]); of
    those, the one about the request views is the target identity being
    determined, and it is discharged here too ([views_qfull],
    [normal_safe_targets]), so what is left is the response side alone.

    Nothing here weakens the candidate: the reductions are equivalences
    where [HSHcc1] gave equivalences, and the conditions that are left
    are named, not assumed away. *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HFContext HFUri HSQview HSQrun HSHcc1.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** Carrying a table of values along a map *)
Definition vrow {A B} (f : A -> B) (x : span * A) : span * B := (fst x, f (snd x)).

Definition vobs {A B} (f : A -> B) (o : @RHccI.iobs A) : @RHccI.iobs B :=
  RHccI.IObs (option_map (map (vrow f)) (RHccI.iw o)) (map (vrow f) (RHccI.ir o))
             (RHccI.ip o) (RHccI.ig o) (RHccI.ic o).

Definition vtx {A B} (f : A -> B) (x : @RHccI.itx A) : @RHccI.itx B :=
  (fst (fst x), f (snd (fst x)), snd x).

Definition vhist {A B} (f : A -> B) (H : list (@RHccI.itx A)) : list (@RHccI.itx B) := map (vtx f) H.

Lemma map_fst_vrow {A B} (f : A -> B) l : map fst (map (vrow f) l) = map fst l.
Proof. induction l as [|x l IH]; cbn [map]; [reflexivity|rewrite IH; reflexivity]. Qed.

Lemma map_snd_vrow {A B} (f : A -> B) l : map snd (map (vrow f) l) = map f (map snd l).
Proof. induction l as [|x l IH]; cbn [map]; [reflexivity|rewrite IH; reflexivity]. Qed.

Lemma nth_error_vrow {A B} (f : A -> B) l j :
  nth_error (map (vrow f) l) j = option_map (vrow f) (nth_error l j).
Proof. revert j. induction l as [|x l IH]; intros [|j]; cbn [map nth_error option_map]; auto. Qed.

Lemma nth_error_vtx {A B} (f : A -> B) H j :
  nth_error (vhist f H) j = option_map (vtx f) (nth_error H j).
Proof. revert j. induction H as [|x H IH]; intros [|j]; cbn [vhist map nth_error option_map]; auto. Qed.

Lemma map_isp_vtx {A B} (f : A -> B) H : map RHccI.isp (vhist f H) = map RHccI.isp H.
Proof. unfold vhist. rewrite map_map. apply map_ext. intros x. reflexivity. Qed.

Lemma map_ival_vtx {A B} (f : A -> B) H : map RHccI.ival (vhist f H) = map f (map RHccI.ival H).
Proof. unfold vhist. rewrite !map_map. apply map_ext. intros x. reflexivity. Qed.

Lemma resp_of_vtx {A B} (f : A -> B) H j : RHccI.resp_of (vhist f H) j = RHccI.resp_of H j.
Proof.
  unfold RHccI.resp_of. rewrite nth_error_vtx.
  destruct (nth_error H j) as [x|]; reflexivity.
Qed.

Lemma length_vhist {A B} (f : A -> B) H : length (vhist f H) = length H.
Proof. unfold vhist. apply length_map. Qed.

(** Well-formedness is about spans, so it does not see the values. *)
Theorem vobs_obswf {A B} (f : A -> B) o : RHccI.ObsWF o -> RHccI.ObsWF (vobs f o).
Proof.
  intros (W & R & G & C). unfold RHccI.ObsWF, vobs; cbn [RHccI.iw RHccI.ir RHccI.ig RHccI.ic].
  split.
  - intros w E. destruct (RHccI.iw o) as [w0|] eqn:E0; cbn [option_map] in E; [|discriminate E].
    injection E as <-. rewrite map_fst_vrow. exact (W w0 eq_refl).
  - split; [rewrite map_fst_vrow; exact R|split; [exact G|exact C]].
Qed.

(** The writer's half of the judgement likewise. *)
Theorem vobs_compatwi {A B} (f : A -> B) o H :
  RHccI.CompatWI o H -> RHccI.CompatWI (vobs f o) (vhist f H).
Proof.
  intros (W & R1 & R2). unfold RHccI.CompatWI, vobs; cbn [RHccI.iw RHccI.ic].
  split.
  - intros w E. destruct (RHccI.iw o) as [w0|] eqn:E0; cbn [option_map] in E; [|discriminate E].
    injection E as <-. destruct (W w0 eq_refl) as (Es & Ev).
    split; [rewrite map_fst_vrow, map_isp_vtx; exact Es|].
    rewrite map_snd_vrow, map_ival_vtx, Ev. reflexivity.
  - split.
    + intros i Ne. destruct (R1 i Ne) as (L & P). rewrite length_vhist, resp_of_vtx. exact (conj L P).
    + intros i k s I0 Lt. rewrite resp_of_vtx. exact (R2 i k s I0 Lt).
Qed.

(** ** The one place the values matter

    HS483–HS484 settled it on HF's runs: at each index the request the
    reader read is the request the writer wrote. *)
Definition SameReqs (o : @RHccI.iobs request) (H : list (@RHccI.itx request)) : Prop :=
  forall j sp v v0 l, nth_error (RHccI.ir o) j = Some (sp, v) ->
    nth_error H j = Some (sp, v0, l) -> v0 = v.

Definition qvf (cx : HFTargetUri.inbound) (g : request -> nat) (q : request) : qview := qv_of cx (g q) q.

Theorem vobs_compatri cx g o H :
  RHccI.CompatRI SpRun.req_sim o H -> SameReqs o H ->
  RHccI.CompatRI qok (vobs (qvf cx g) o) (vhist (qvf cx g) H).
Proof.
  intros (P1 & P2 & P3) S. unfold RHccI.CompatRI, vobs; cbn [RHccI.ir RHccI.ip RHccI.ig].
  split.
  - intros j sp v N. rewrite nth_error_vrow in N.
    destruct (nth_error (RHccI.ir o) j) as [[sp0 v1]|] eqn:N0; cbn [option_map] in N; [|discriminate N].
    injection N as E1 E2. cbn [vrow fst snd] in E1, E2. subst sp v.
    destruct (P1 j sp0 v1 N0) as (v0 & l & Nh & Sim).
    exists (qvf cx g v0), l. rewrite nth_error_vtx, Nh. cbn [option_map vtx fst snd].
    split; [reflexivity|]. rewrite (S j sp0 v1 v0 l N0 Nh). apply qok_refl.
  - split.
    + intros sp E. destruct (P2 sp E) as (sp0 & v0 & l & Nh & E1 & E2).
      exists sp0, (qvf cx g v0), l. rewrite length_map, nth_error_vtx, Nh.
      cbn [option_map vtx fst snd]. split; [reflexivity|split; [exact E1|exact E2]].
    + intros j. rewrite resp_of_vtx. exact (P3 j).
Qed.

(** The candidate's judgement on the request views, out of HF's own. *)
Theorem hcci_qviews cx g o H :
  RHccI.ValidI H -> RHccI.CompatWI o H -> RHccI.CompatRI SpRun.req_sim o H -> SameReqs o H ->
  RHccI.HCCI qok (vobs (qvf cx g) o).
Proof.
  intros V W R S. exists (vhist (qvf cx g) H).
  split; [unfold RHccI.ValidI; rewrite map_isp_vtx; exact V|].
  split; [exact (vobs_compatwi _ o H W)|exact (vobs_compatri cx g o H R S)].
Qed.

(** [SameReqs] from the two forms of HS483–HS484's premise. *)
Lemma samereqs_nosp o H : RHccI.CompatRI SpRun.req_sim o H ->
  (forall q, In q (map RHccI.ival H) -> NoSP q) -> SameReqs o H.
Proof.
  intros (P1 & _) Hn j sp v v0 l N Nh. destruct (P1 j sp v N) as (v1 & l1 & Nh1 & Sim).
  rewrite Nh in Nh1. injection Nh1 as <- <-.
  symmetry. apply (req_sim_nosp v0 v Sim). apply Hn.
  change v0 with (RHccI.ival (sp, v0, l)). apply (in_map RHccI.ival). exact (nth_error_In _ _ Nh).
Qed.

Lemma samereqs_qn o H : RHccI.CompatRI SpRun.req_sim o H ->
  (forall q, In q (map snd (RHccI.ir o)) -> QN q) ->
  (forall q, In q (map RHccI.ival H) -> QN q) -> SameReqs o H.
Proof.
  intros (P1 & _) Hr Hh j sp v v0 l N Nh. destruct (P1 j sp v N) as (v1 & l1 & Nh1 & Sim).
  rewrite Nh in Nh1. injection Nh1 as <- <-.
  apply (req_sim_eq v0 v Sim).
  - apply Hh. change v0 with (RHccI.ival (sp, v0, l)). apply (in_map RHccI.ival). exact (nth_error_In _ _ Nh).
  - apply Hr. change v with (snd (sp, v)). apply (in_map snd). exact (nth_error_In _ _ N).
Qed.

(** ** The request views are complete where the target is determined

    [Views qfull] is HCC v1 asking that each request view be full, and by
    HS474 that is the target identity being determined (F179).  It is a
    condition on the requests, so it is discharged here rather than left
    with the response obligations. *)
Lemma wof_vobs {A B} (f : A -> B) o : RHop3.wof (vobs f o) = map (vrow f) (RHop3.wof o).
Proof. unfold RHop3.wof, vobs; cbn [RHccI.iw]. destruct (RHccI.iw o); reflexivity. Qed.

Definition TargetDet (cx : HFTargetUri.inbound) (q : request) : Prop :=
  SNTarget.tclass_of cx (fview_of q) = SNTarget.TIdent.

Theorem views_qfull cx g o :
  (forall q, In q (map snd (RHccI.ir o)) -> TargetDet cx q) ->
  (forall q, In q (map snd (RHop3.wof o)) -> TargetDet cx q) ->
  Views qfull (vobs (qvf cx g) o).
Proof.
  intros Hr Hw. split.
  - intros x I0. rewrite wof_vobs in I0. apply in_map_iff in I0 as (y & <- & Iy).
    cbn [vrow snd]. apply qv_full. apply Hw. exact (in_map snd _ y Iy).
  - intros x I0. cbn [RHccI.ir vobs] in I0. apply in_map_iff in I0 as (y & <- & Iy).
    cbn [vrow snd]. apply qv_full. apply Hr. exact (in_map snd _ y Iy).
Qed.

(** ** A connection where every response was generated for a request *)
Definition NoLoose {V} (o : @RHccI.iobs V) : Prop := forall s, ~ In (s, None) (RHccI.ig o).

(** HCC v1's well-formedness on such a connection: four of the six items
    hold of every such observation, and what is left is the two
    conditions on the response view tables. *)
Theorem normal_wf (o : @RHccI.iobs qview) wv rv b :
  RHccI.ObsWF o -> RHccI.ip o = None ->
  HCCv1.WF (one o [] b [] wv rv) <-> (ConnWF qm rmeth o (wv, rv) /\ EndWF rclose o wv b).
Proof.
  intros W Ip. rewrite one_wf. unfold WfOne, RHccI.XObsWF, FunR, StatOne, IpOK. split.
  - intros (_ & _ & C & E & _ & _). exact (conj C E).
  - intros (C & E).
    split; [split; [exact W|constructor]|].
    split; [intros x s1 s2 []|].
    split; [exact C|split; [exact E|]].
    split; [intros sp Es; rewrite Ip in Es; discriminate Es|intros s st r [] _].
Qed.

(** Completeness: the statuses are asked for only where a response was
    generated for no request, so on such a connection they drop out. *)
Theorem normal_complete (o : @RHccI.iobs qview) wv rv b :
  (exists w, RHccI.iw o = Some w) -> NoLoose o ->
  HCCv1.Complete (one o [] b [] wv rv) <-> (Views qfull o /\ ConnFull rfullc o (wv, rv)).
Proof.
  intros Ew Nl. rewrite one_complete. unfold CompleteOne. split.
  - intros (_ & V & _ & _ & C & _). exact (conj V C).
  - intros (V & C).
    split; [exact Ew|split; [exact V|]].
    split; [intros s I0; destruct (Nl s I0)|].
    split; [intros c' i s (_ & (g & Eg) & _); exfalso; apply (Nl s); rewrite Eg; apply in_or_app; right; left; reflexivity|].
    split; [exact C|intros s I0; destruct (Nl s I0)].
Qed.

(** Consistency: the request side is HF's, so what is left is that the
    two components agree on each response. *)
Theorem normal_cons (o : @RHccI.iobs qview) wv rv b :
  RHccI.HCCI qok o -> (HCCv1.Consistent (one o [] b [] wv rv) <-> Agree rokc (wv, rv)).
Proof.
  intros Hc. rewrite one_cons. unfold ConsOne, HCCIxR. split.
  - intros (_ & Ag). exact Ag.
  - intros Ag. split; [left; apply RHccI.hccix_nil; exact Hc|exact Ag].
Qed.

(** HS487–HS489 together: on a normal connection HCC v1's verdict is
    [Safe] exactly when these five conditions hold.  Four are about the
    two components' views of the responses; the fifth, [Views qfull], is
    the request views being full, and [normal_safe_targets] below removes
    it under HS474's condition on the target identity. *)
Theorem normal_safe (o : @RHccI.iobs qview) wv rv b :
  RHccI.ObsWF o -> RHccI.ip o = None -> (exists w, RHccI.iw o = Some w) -> NoLoose o ->
  RHccI.HCCI qok o ->
  (HCCv1.Safe (one o [] b [] wv rv) <->
     (ConnWF qm rmeth o (wv, rv) /\ EndWF rclose o wv b /\
      Views qfull o /\ ConnFull rfullc o (wv, rv) /\ Agree rokc (wv, rv))).
Proof.
  intros W Ip Ew Nl Hc. unfold HCCv1.Safe.
  rewrite (normal_wf o wv rv b W Ip), (normal_complete o wv rv b Ew Nl), (normal_cons o wv rv b Hc).
  tauto.
Qed.

(** With the targets determined, what is left is the response side alone. *)
Theorem normal_safe_targets cx g (o : @RHccI.iobs request) wv rv b :
  RHccI.ObsWF (vobs (qvf cx g) o) -> RHccI.ip o = None ->
  (exists w, RHccI.iw o = Some w) -> NoLoose (vobs (qvf cx g) o) ->
  RHccI.HCCI qok (vobs (qvf cx g) o) ->
  (forall q, In q (map snd (RHccI.ir o)) -> TargetDet cx q) ->
  (forall q, In q (map snd (RHop3.wof o)) -> TargetDet cx q) ->
  (HCCv1.Safe (one (vobs (qvf cx g) o) [] b [] wv rv) <->
     (ConnWF qm rmeth (vobs (qvf cx g) o) (wv, rv) /\ EndWF rclose (vobs (qvf cx g) o) wv b /\
      ConnFull rfullc (vobs (qvf cx g) o) (wv, rv) /\ Agree rokc (wv, rv))).
Proof.
  intros W Ip (w & Ew) Nl Hc Hr Hw.
  assert (Ew' : exists w', RHccI.iw (vobs (qvf cx g) o) = Some w').
  { cbn [RHccI.iw vobs]. rewrite Ew. eexists. reflexivity. }
  rewrite (normal_safe (vobs (qvf cx g) o) wv rv b W ltac:(cbn [RHccI.ip vobs]; exact Ip) Ew' Nl Hc).
  pose proof (views_qfull cx g o Hr Hw) as V. tauto.
Qed.
