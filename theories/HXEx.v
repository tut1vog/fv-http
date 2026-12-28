(** * HF-X-I: two executions (file HXEx)

    - [after_run]: HS516's execution (a 200, then the connection's own
      408 under the second request) as an execution of [HFXRun]; it has
      every premise of [HXTail.tail_run_noviol_own], the domain with the
      server's states of this very execution, and its status
      table, computed from the responses it generated, is the one HS516
      wrote by hand ([HSAfter.sts_after]).  [after_run_noviol] is the
      theorem on it;
    - [early_run]: a server that writes a 100 on the header section alone,
      then reads the content, then answers.  The 100 is generated once,
      before the request is taken; at the end it stands first in the
      group, and the answer generated the 200 only. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole H1Ser RSer Server HFTargetUri HFContext HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFLimits HFServerConn HFClientConn HFConn HFMulti
  HFExpect HFExpectEx HFDuplexEx HFMultiEx HFExpectConn HFExpectConnEx RCore5 RField5 RResolve RHcc RHop5 RResp5 HCCv1 HSQview HSRview HSHcc1 HSOne HSRok HSIdle HSProjReq HSProjRead
  SORead HSDomRun HSAfter HSPrefix HSFinal HSLayout HSPre HSNoViol HSConverge HFXRun HFXInst HXRead HXTail.
From FvHttp Require RHccI.
Import ListNotations.

Set Default Goal Selector "!".

Theorem after_run : exists t0 r fin m, let t := t0 ++ [XcRead 1 r (fst sp408) (snd sp408) fin m] in
  XRun cl2 origin_idle t (ak8, as7 []) /\ TailRun t ak8 (as7 []) 1 /\ jls t0 = l_pre /\ stab t = sts_after /\
  DomRange cl2 origin_idle (ak8, as7 []) (spath t).
Proof.
  destruct (strun_xrun _ _ _ _ (proj2 after_pre_run)) as (t & R & El & Sy).
  destruct t as [|x t0 _] using rev_ind; [discriminate El|]. rewrite l_after_pre in El. unfold jls in El. rewrite map_app in El. cbn [map] in El. apply app_inj_tail in El as [El Ex].
  destruct x; try discriminate Ex. cbn [jl] in Ex. injection Ex as -> -> ->.
  change (XRun cl2 origin_idle (t0 ++ [XcRead 1 r (fst sp408) (snd sp408) fin m]) (ak8, as7 [])) in R.
  assert (Tr : TailRun (t0 ++ [XcRead 1 r (fst sp408) (snd sp408) fin m]) ak8 (as7 []) 1).
  { split.
    - exists []. reflexivity.
    - intros [|j] y L N; [|lia]. injection N as <-. exists gq. reflexivity.
    - intros q N. injection N as <-. discriminate.
    - exact (begun_steady _ _ _ _ R Sy 1).
    - reflexivity. }
  exists t0, r, fin, m. split; [exact R|]. split; [exact Tr|]. split; [exact El|].
  split; [|apply (own_dom_range _ _ _ _ R no_limits_ok); [apply (refusals_none _ _ _ _ R); intros st f [E|[E|[]]]; discriminate E|exact I|exact I|];
    intros x Ix; destruct (proj1 (gens_place _ _ _ _ _ R) _ Ix) as (ws & Nw & Nr); exact (proj2 after_dom_range_nil _ _ _ _ Nw Nr)].
  destruct (tail_facts _ _ _ _ _ _ _ _ _ _ _ R Tr) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & g & Ig & Gg & _ & Sg & _).
  destruct (gens_laid _ _ _ _ _ R) as (La & En & _ & _). change (concat (vgroups (as7 []))) with [ok3_r; HFMultiEx.r408] in En.
  destruct (proj1 (gens_place _ _ _ _ _ R) _ Ig) as (ws & Nw & Nr). rewrite Gg in Nw. change (vgroups (as7 [])) with [[ok3_r]; [HFMultiEx.r408]] in Nw. injection Nw as <-.
  assert (Er : ri_rsp g = HFMultiEx.r408) by (destruct (ri_ord g) as [|[|n]]; [injection Nr as Nr; symmetry; exact Nr|discriminate Nr|discriminate Nr]).
  unfold news in En. unfold stab. destruct (gens (t0 ++ [XcRead 1 r (fst sp408) (snd sp408) fin m])) as [|g0 [|g1 [|? ?]]]; try discriminate En.
  cbn [map] in En. injection En as E0 E1. destruct La as (A0 & A1 & _).
  destruct Ig as [->|[->|[]]]; [rewrite Er in E0; discriminate E0|]. cbn [map]. rewrite Sg, E1, E0. unfold sts_after. f_equal.
  apply (f_equal fst) in Sg. cbn [ri_span fst] in Sg. rewrite Sg in A1. unfold ri_span. rewrite A0. cbn [Nat.add] in A1 |- *. rewrite <- A1. reflexivity.
Qed.

Theorem after_run_noviol (cx : HFTargetUri.inbound) (g : request -> nat) :
  exists gtab, forall o : @RHccI.iobs qview,
    RHccI.iw o = Some (map (vrow (qvf cx g)) (iw_of ak8)) ->
    RHccI.ir o = map (vrow (qvf cx g)) (ir_of ak8 (as7 [])) ->
    RHccI.ip o = None ->
    RHccI.ic o = [(0, sp200)] ++ [(1, sp408)] ->
    RHccI.ig o = gtab ++ [(sp408, None)] ->
    RHccI.HCCI qok (strip o [(0, sp200)]) -> Agree rokc (wv_after, rv_after) ->
    ~ HCCv1.Viol (one o [] true sts_after wv_after rv_after).
Proof.
  destruct after_run as (t0 & r & fin & m & R & Tr & El & Es & D).
  destruct (tail_run_noviol_own cx g _ _ _ _ _ _ _ _ _ _ _ wv_after rv_after R Tr D) as (gtab & H).
  rewrite Es in H. exists gtab. intros o Ew Er Ip Eic Eig Hc Ag. apply H; auto.
  - rewrite Eic. unfold jls. rewrite map_app. fold (jls t0). rewrite El. reflexivity.
  - rewrite El. exact Hc.
Qed.

Theorem early_run : exists t1 t2 g, let t := t1 ++ XsEarly g false :: t2 in
  XRun cl2 oe t (ke2, c8) /\ ri_group g = 0 /\ ri_ord g = 0 /\ ri_rsp g = r100 /\ takes t1 = [] /\ s_said c8 = [[r100; ok3_r]] /\
  exists g', gens t = [g; g'] /\ ri_group g' = 0 /\ ri_ord g' = 1 /\ ri_rsp g' = ok3_r /\ ri_at g' = length (ri_text g).
Proof.
  assert (J : EJPath cl2 oe dec_e BySent (ke2, e2) [e2; e1; sfresh]) by (refine (lift_epath _ _ _ _ _ _ (epath_e2 _ _ _) (client_e _ _) _ _ _ eq_refl); within).
  destruct (xlift _ _ _ (ejpath_jrun _ _ _ _ _ _ J)) as (t1 & R1).
  set (g := mkRinst 0 0 r100 t100 0).
  assert (B : forall s, firstn (length (s_all s)) (c_out ke2) = s_all s -> Begins (s_all s) (c_out ke2)) by (intros s; apply begins_firstn).
  assert (S1 : XStep cl2 oe (ke2, e2) (XsEarly g false) (ke2, c3)).
  { split; [|split; [reflexivity|]].
    - split; [|split; [exact (B c3 ltac:(vm_compute; reflexivity))|exact (fin_same _ _ _ _)]].
      do 4 (split; [reflexivity|]). exists q_e, CKeep. split; [reflexivity|]. split; [exact u100|]. split; [discriminate|]. split; [intros _; split; [cbn; lia|split; reflexivity]|].
      split; intros E; discriminate E.
    - cbn. repeat (split; [reflexivity|]). exists q_e. split; [reflexivity|]. exact (Cut_cons _ _ _ _ _ _ u100 (Cut_nil _)). }
  assert (H4 : SStep oe c3 c4) by exact (W_write oe c3 t100 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
  assert (H5 : SStep oe c4 c5) by exact (W_arrive oe c4 bd eq_refl ltac:(discriminate)).
  assert (H6 : SStep oe c5 c6) by exact (rest_e oe c5 eq_refl eq_refl eq_refl eq_refl).
  assert (H7 : SStep oe c6 c7).
  { refine (W_answer oe c6 (Took q_e) [ok3_r] ok3 CKeep false eq_refl eq_refl eq_refl replied_100 ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate) (fun X => ltac:(discriminate X))).
    intros _ E. discriminate E. }
  assert (H8 : SStep oe c7 c8) by exact (W_write oe c7 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
  assert (J2 : JRun cl2 oe (ke2, c3) (ke2, c8)).
  { apply (JR_step _ _ _ (ke2, c7)); [apply (JR_step _ _ _ (ke2, c6)); [apply (JR_step _ _ _ (ke2, c5)); [apply (JR_step _ _ _ (ke2, c4)); [apply (JR_step _ _ _ (ke2, c3)); [apply JR_here|]|]|]|]|];
      apply J_server; first [assumption|apply B; vm_compute; reflexivity|apply fin_same]. }
  destruct (xlift_from _ _ _ _ _ (XR_step _ _ _ _ _ _ R1 S1) J2) as (t2 & R). rewrite <- app_assoc in R. cbn [app] in R.
  exists t1, t2, g. split; [exact R|]. do 3 (split; [reflexivity|]).
  split; [destruct (takes_log _ _ _ _ _ R1) as (E & _); destruct (takes t1); [reflexivity|discriminate E]|]. split; [reflexivity|].
  assert (G1 : gens t1 = []) by (destruct (gens_laid _ _ _ _ _ R1) as (_ & E & _); unfold news in E; destruct (gens t1); [reflexivity|discriminate E]).
  destruct (gens_laid _ _ _ _ _ R) as (La & En & _ & _).
  assert (Eg : gens (t1 ++ XsEarly g false :: t2) = g :: gens t2) by (unfold gens in *; rewrite prefix_events, G1; reflexivity).
  destruct (gens_place _ _ _ _ _ R) as (_ & P). rewrite Eg in *. change (vgroups c8) with [[r100; ok3_r]] in *. cbn [concat app news map] in En.
  unfold news in En. destruct (gens t2) as [|g' [|? ?]]; try discriminate En. injection En as En. exists g'. split; [reflexivity|].
  destruct (P 0 _ 1 ok3_r eq_refl eq_refl) as (x & _ & Ix & Gx & Ox & _). destruct Ix as [<-|[<-|[]]]; [discriminate Ox|]. split; [exact Gx|]. split; [exact Ox|]. split; [exact En|].
  exact (proj1 (proj2 La)).
Qed.
