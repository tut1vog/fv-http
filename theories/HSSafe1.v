(** * HS490 (4): HCC v1's verdict on a connection whose tables are given

    [HSOne.normal_safe] reduced the verdict to five conditions on the two
    view tables; [HSAsm] built the tables and proved what HCC v1 asks of
    their shape.  This file joins the two: if a run supplies the group
    data — the intervals, the method of each group's request, and each
    component's responses — and the two components hold the same view of
    each response, then HCC v1 judges the connection [Safe]
    ([safe_from_tables]).

    Every hypothesis here is about the run's own data: which intervals
    the writer recorded, which request each interval answers, which
    responses each component has.  None of them is a condition of the
    candidate, and none of them is assumed of the candidate's own
    judgement. *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun HFUri Response HFOctets HFGiven HFDuplex
  H1Joint RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSRok HSVtab HSProjResp HSHcc1 HSAsm HSOne.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Lemma last_resp_lastsp (o : @RHccI.iobs qview) : last_resp o = lastsp (map fst (RHccI.ig o)).
Proof.
  unfold last_resp, lastsp. rewrite <- map_rev.
  destruct (rev (RHccI.ig o)) as [|(sp, j) t]; reflexivity.
Qed.

Theorem safe_from_tables (o : @RHccI.iobs qview) rend dw dr :
  RHccI.ObsWF o -> RHccI.ip o = None -> (exists w, RHccI.iw o = Some w) ->
  NoLoose o -> RHccI.HCCI qok o -> RHccI.Seq (map fst (RHccI.ig o)) -> Views qfull o ->
  map fst (RHccI.ig o) = map fst (gtable rend dw) ->
  (forall d, In d dw -> length (gtexts d) = length (grsps d)) ->
  (forall d, In d dw -> grsps d <> []) ->
  (forall d r, In d dw -> In r (grsps d) -> bnd_of (gmeth d) r <> None) ->
  (forall d sp j sp0 v, In d dw -> In sp (spans_of (gstart d) (ilens (gtexts d))) ->
     In (sp, Some j) (RHccI.ig o) -> nth_error (RHccI.ir o) j = Some (sp0, v) -> qm v = Some (gmeth d)) ->
  gtable rend dw = gtable rend dr ->
  (forall sp v, In (sp, v) (gtable rend dr) -> exists i, In (i, sp) (RHccI.ic o)) ->
  (forall i sp, In (i, sp) (RHccI.ic o) -> In sp (map fst (gtable rend dr))) ->
  (forall d sp i w sp0 v, In d dr -> In sp (spans_of (gstart d) (ilens (gtexts d))) ->
     In (i, sp) (RHccI.ic o) -> RHccI.iw o = Some w -> nth_error w i = Some (sp0, v) -> qm v = Some (gmeth d)) ->
  (forall d r, In d dr -> In r (grsps d) -> bnd_of (gmeth d) r <> None) ->
  HCCv1.Safe (one o [] rend [] (gtable rend dw) (gtable rend dr)).
Proof.
  intros Wf Ip Ew Nl Hc Sq Vq Em Lw Nw Bw Mw Et Ric Rco Mr Br.
  assert (Sw : RHccI.Seq (map fst (gtable rend dw))) by (rewrite <- Em; exact Sq).
  assert (Nd : NoDup (map fst (gtable rend dw))) by exact (seq_nodup _ Sw).
  apply (proj2 (normal_safe o (gtable rend dw) (gtable rend dr) rend Wf Ip Ew Nl Hc)).
  split; [|split; [|split; [exact Vq|split]]].
  (* ConnWF *)
  - split; [exact (gtable_fun rend dw Sw)|].
    split; [rewrite Et in Sw |- *; exact (gtable_fun rend dr Sw)|].
    split; [intros sp r I0; exact (gtable_within o rend dw sp r Em I0)|].
    split; [exact Ric|].
    split.
    + intros sp j r sp0 v Ig Nr I0.
      destruct (gtable_meth rend dw sp r I0) as (d & Id & Is & Erm).
      intros x y Ex Ey. rewrite Erm in Ex. injection Ex as <-.
      rewrite (Mw d sp j sp0 v Id Is Ig Nr) in Ey. injection Ey as <-. reflexivity.
    + intros i sp r w sp0 v Iic Eiw Nw0 I0.
      destruct (gtable_meth rend dr sp r I0) as (d & Id & Is & Erm).
      intros x y Ex Ey. rewrite Erm in Ex. injection Ex as <-.
      rewrite (Mr d sp i w sp0 v Id Is Iic Eiw Nw0) in Ey. injection Ey as <-. reflexivity.
  (* EndWF *)
  - intros sp j r b Ig I0 Ec.
    rewrite last_resp_lastsp, Em.
    exact (gtable_close rend dw sp r b Lw Nw Nd I0 Ec).
  (* ConnFull *)
  - split.
    + intros sp j Ig. destruct (gtable_onto o rend dw sp (Some j) Em Ig) as (r & I0).
      exists r. split; [exact I0|exact (gtable_full rend dw Bw sp r I0)].
    + split.
      * intros sp Ig. destruct (Nl sp Ig).
      * intros i sp Iic. pose proof (Rco i sp Iic) as Im.
        apply in_map_iff in Im as ((sp1 & r) & E & I1). cbn in E. subst sp1.
        exists r. split; [exact I1|].
        exact (gtable_full rend dr Br sp r I1).
  (* Agree *)
  - exact (gtable_agree rend dw dr Sw Et).
Qed.
