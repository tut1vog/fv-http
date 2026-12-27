(** * HS490 (7): the observation of a run, with its groups

    [HSProjSeq.conn_projection_ev] built the observation of a run and
    proved the candidate's judgement of it, but it keeps the groups to
    itself.  The assembly needs them: the group data of HS490 (6) is read
    off the same groups the intervals came from.  [conn_projection_gs]
    is that theorem with the groups and their two facts exported — the
    intervals of group [j] are the reader's records for request [j], and
    no interval is tagged as generated for no request. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  H1Joint SORead SOResp
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSProjResp HSProjIg HSProjRead HSProjMeet HSProjJoin HSFixed HSHccFix HSProjReq HSProjWf HSProjNone HSProjConn HSProjSeq.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Theorem conn_projection_gs c d l k s n a b : STRun c d l (k, s) -> JRun c d jfresh (k, s) ->
  HeadKnown k s -> Framings k s -> reads k -> NoPartial s -> RespSpan k s n a b ->
  S n = s_done s -> S n <= c_owner k ->
  (forall j sp, In (j, sp) (ic_ev l) -> j <= n) ->
  exists gs o, RHccI.iw o = Some (iw_of k) /\ RHccI.ir o = ir_of k s /\ RHccI.ip o = None /\
    RHccI.ig o = ig_of gs 0 /\ RHccI.ic o = ic_ev l /\
    RHccI.ObsWF o /\ (forall i, RHccI.recs_at (RHccI.ic o) i = RHccI.inst_at (RHccI.ig o) i) /\
    RHccI.HCCI hok o /\ length gs = S n /\
    (forall j a0 us, nth_error gs j = Some (a0, us) -> RHccI.recs_at (ic_ev l) j = H1Joint.spans_of a0 (ilens us)).
Proof.
  intros T R Hk F Rk Np RS Ed Lo Hb.
  destruct (gs_build c d l k s T F Rk (S n) Lo ltac:(lia)) as (gs & Lg & C & Hd & Hp & _).
  pose (o := @RHccI.IObs request (Some (iw_of k)) (ir_of k s) None (ig_of gs 0) (ic_ev l)).
  assert (Llen : S n <= length (iw_of k)) by (rewrite iw_of_length; pose proof (owner_le k); lia).
  assert (Wf : RHccI.ObsWF o).
  { unfold RHccI.ObsWF, o; cbn [RHccI.iw RHccI.ir RHccI.ig RHccI.ic].
    split; [intros w E; injection E as <-; exact (iw_of_seq c d k s R)|].
    split; [exact (ir_of_seq c d k s R)|].
    split; [split; [exact (ig_of_excl gs 0 0 C)|exact (ig_of_nonempty gs 0 Hp)]|
            exact (ic_ev_seq c d l k s T F Rk)]. }
  assert (Eq : forall j, RHccI.recs_at (ic_ev l) j = RHccI.inst_at (ig_of gs 0) j).
  { intros j. destruct (nth_error gs j) as [(a0, us)|] eqn:N.
    - rewrite (Hd j a0 us N).
      pose proof (inst_at_ig_of gs 0 j a0 us N) as Ei. cbn [Nat.add] in Ei.
      rewrite Ei. reflexivity.
    - apply nth_error_None in N.
      rewrite (inst_at_ig_of_ge gs 0 j ltac:(lia)).
      exact (RHccI.recs_at_out (ic_ev l) (S n) j
               (fun k0 sp I => proj2 (Nat.lt_succ_r k0 n) (Hb k0 sp I)) ltac:(lia)). }
  assert (Kn : RHccI.Known o (iw_of k)).
  { unfold RHccI.Known, o; cbn [RHccI.ig RHccI.ic]. split.
    - intros sp j I. destruct (ig_tags gs 0 sp j I) as (_ & L). lia.
    - intros i sp I. pose proof (Hb i sp I). lia. }
  assert (Pr : ReqProj k s o).
  { unfold ReqProj, o; cbn [RHccI.iw RHccI.ir RHccI.ip]. split; [exact Np|].
    split; [reflexivity|split; reflexivity]. }
  exists gs, o.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [exact Wf|].
  split; [intros i; unfold o; cbn [RHccI.ig RHccI.ic]; exact (Eq i)|].
  split.
  - apply (proj2 (hcci_parts o (iw_of k) ltac:(reflexivity) Wf Kn)).
    split; [exact (proj_align c d k s o R Pr)|].
    split; [exact (proj_sem c d k s o R Pr)|].
    intros i Li. unfold o; cbn [RHccI.ig RHccI.ic]. rewrite (Eq i).
    split; [exact (RHccI.prefix_refl _)|intros j sp _ _; reflexivity].
  - split; [exact Lg|exact Hd].
Qed.

(** ** Membership in the two tables of intervals *)
Lemma in_inst_at g i sp : In sp (RHccI.inst_at g i) -> In (sp, Some i) g.
Proof.
  intros I0. unfold RHccI.inst_at in I0.
  apply in_map_iff in I0 as ((sp0, tg) & E & If). cbn in E. subst sp0.
  apply filter_In in If as (Ig & Ef). cbn in Ef.
  destruct tg as [j'|]; [|discriminate Ef].
  assert (Ej : j' = i) by (apply Nat.eqb_eq; exact Ef). subst j'. exact Ig.
Qed.

Lemma in_recs_at c i sp : In sp (RHccI.recs_at c i) -> In (i, sp) c.
Proof.
  intros I0. unfold RHccI.recs_at in I0.
  apply in_map_iff in I0 as ((i0, sp0) & E & If). cbn in E. subst sp0.
  apply filter_In in If as (Ic & Ef). cbn in Ef.
  assert (Ei : i0 = i) by (apply Nat.eqb_eq; exact Ef). subst i0. exact Ic.
Qed.

Lemma recs_at_in c i sp : In (i, sp) c -> In sp (RHccI.recs_at c i).
Proof.
  intros I0. unfold RHccI.recs_at. apply in_map_iff. exists (i, sp).
  split; [reflexivity|]. apply filter_In. split; [exact I0|cbn; apply Nat.eqb_refl].
Qed.

(** ** Two tables read off the same groups *)
Lemma forall2_map_same {A B C : Type} (f : A -> B) (h : A -> C) (P : B -> C -> Prop) (l : list A) :
  (forall x, In x l -> P (f x) (h x)) -> Forall2 P (map f l) (map h l).
Proof.
  induction l as [|x l IH]; intros H; cbn [map]; constructor.
  - exact (H x (or_introl eq_refl)).
  - exact (IH (fun y I0 => H y (or_intror I0))).
Qed.

(** With the content in full, the two components' responses give the same
    views one by one ([HSRok.sent_rv_eq]). *)
Lemma f2_rv ws got : Forall2 SentAs ws got ->
  Forall2 (fun r r' => rsp_body r = rsp_body r') ws got ->
  Forall2 (fun r r' => forall m0 rd0 l0, rv_of m0 rd0 l0 r = rv_of m0 rd0 l0 r') ws got.
Proof.
  induction 1 as [|r r' ws got Hs _ IH]; intros Hb; [constructor|].
  inversion Hb as [|x y xs ys Hb1 Hb2 E1 E2]; subst. constructor.
  - intros m0 rd0 l0. exact (sent_rv_eq m0 rd0 l0 r r' Hs Hb1).
  - exact (IH Hb2).
Qed.

(** ** Two relations at once over the same two lists *)
Lemma f2_both {A : Type} (P Q : A -> A -> Prop) xs ys :
  Forall2 P xs ys -> Forall2 Q xs ys -> Forall2 (fun a b => P a b /\ Q a b) xs ys.
Proof.
  induction 1 as [|x y xs ys H1 _ IH]; intros H2; [constructor|].
  inversion H2 as [|x0 y0 xs0 ys0 H3 H4 E1 E2]; subst. constructor.
  - split; [exact H1|exact H3].
  - exact (IH H4).
Qed.

(** ** The two conditions the domain carries

    [Framed]: every response the server wrote was framed by a judgement
    that gives a content boundary, so the connection holds no protocol
    switch and no framing fault.  [FullRead]: the client read each
    response's content in full.  Both are conditions on the run's own
    data, not on the candidate. *)
Definition Framed (k : cconn) (s : sconn) (n : nat) : Prop :=
  forall i q ws r, i < n -> nth_error (c_sent k) i = Some q -> nth_error (s_said s) i = Some ws ->
    In r ws -> bnd_of (req_method q) r <> None.

Definition FullRead (k : cconn) (s : sconn) (n : nat) : Prop :=
  forall i ws, i < n -> nth_error (s_said s) i = Some ws ->
    Forall2 (fun r r' => rsp_body r = rsp_body r') ws (got_of i (c_got k)).

(** ** HS490: HCC v1 judges such a connection safe

    [rend] is the writer's own end decision, whatever it is; the tables
    carry it on the last response of the last group, which is where
    HCC v1's single representation of termination puts it. *)
Theorem run_hcc1_safe cx g c d l k s n a b rend :
  STRun c d l (k, s) -> JRun c d jfresh (k, s) -> HeadKnown k s -> Framings k s -> reads k ->
  NoPartial s -> RespSpan k s n a b -> S n = s_done s -> S n <= c_owner k ->
  (forall j sp, In (j, sp) (ic_ev l) -> j <= n) ->
  (forall q, In q (map snd (ir_of k s)) -> QN q) ->
  (forall q, In q (map snd (iw_of k)) -> QN q) ->
  (forall q, In q (map snd (ir_of k s)) -> TargetDet cx q) ->
  (forall q, In q (map snd (iw_of k)) -> TargetDet cx q) ->
  Framed k s (S n) -> FullRead k s (S n) ->
  exists o' wv rv,
    RHccI.iw o' = Some (map (vrow (qvf cx g)) (iw_of k)) /\
    RHccI.ir o' = map (vrow (qvf cx g)) (ir_of k s) /\
    RHccI.ip o' = None /\ RHccI.ic o' = ic_ev l /\
    (forall i, RHccI.inst_at (RHccI.ig o') i = RHccI.recs_at (ic_ev l) i) /\
    HCCv1.Safe (one o' [] rend [] wv rv).
Proof.
  intros T R Hk F Rk Np RS Ed Lo Hb Hqr Hqw Htr Htw Fr Fu.
  destruct (conn_projection_gs c d l k s n a b T R Hk F Rk Np RS Ed Lo Hb)
    as (gs & o0 & Eiw & Eir & Eip & Eig & Eic & Wf & Erec & Hc & Lg & Hd).
  assert (GD : forall j, j < S n -> exists a0 us q ws,
     nth_error gs j = Some (a0, us) /\ nth_error (c_sent k) j = Some q /\
     nth_error (s_said s) j = Some ws /\ length us = length ws /\ ws <> [] /\
     RHccI.recs_at (ic_ev l) j = H1Joint.spans_of a0 (ilens us) /\
     Forall2 SentAs ws (got_of j (c_got k)) /\
     dat_of k s gs j = ((a0, us), (req_method q, ws)) /\
     datr_of k s gs j = ((a0, us), (req_method q, got_of j (c_got k)))).
  { intros j Lj. exact (group_data c d l k s gs (S n) j T F Rk Lo ltac:(lia) Lg Lj Hd). }
  (* the observation, with the candidate's request views *)
  destruct Hc as (H & Vh & Cw & Cr).
  assert (Sr : SameReqs o0 H).
  { apply (samereqs_qn o0 H Cr).
    - rewrite Eir. exact Hqr.
    - intros q I0. destruct Cw as (W & _). destruct (W (iw_of k) Eiw) as (_ & Ev).
      apply Hqw. rewrite Ev. exact I0. }
  pose (o := vobs (qvf cx g) o0).
  assert (Eigo : RHccI.ig o = ig_of gs 0) by exact Eig.
  assert (Eico : RHccI.ic o = ic_ev l) by exact Eic.
  assert (Eiro : RHccI.ir o = map (vrow (qvf cx g)) (ir_of k s))
    by (unfold o; cbn [RHccI.ir vobs]; rewrite Eir; reflexivity).
  assert (Eiwo : RHccI.iw o = Some (map (vrow (qvf cx g)) (iw_of k)))
    by (unfold o; cbn [RHccI.iw vobs]; rewrite Eiw; reflexivity).
  assert (Wf' : RHccI.ObsWF o) by exact (vobs_obswf _ o0 Wf).
  assert (Sq : RHccI.Seq (map fst (RHccI.ig o))) by exact (proj1 (proj2 (proj2 Wf'))).
  assert (Nd : NoDup (map fst (RHccI.ig o))) by exact (seq_nodup _ Sq).
  assert (Nl : NoLoose o).
  { intros sp I0. rewrite Eigo in I0. exact (ig_no_none gs 0 sp I0). }
  assert (Hq : RHccI.HCCI qok o) by exact (hcci_qviews cx g o0 H Vh Cw Cr Sr).
  assert (Vq : Views qfull o).
  { apply views_qfull; [rewrite Eir; exact Htr|].
    unfold RHop3.wof. rewrite Eiw. exact Htw. }
  (* the intervals of group [j], on either side *)
  assert (Tag : forall j sp, j < S n -> In sp (RHccI.recs_at (ic_ev l) j) ->
                  In (sp, Some j) (RHccI.ig o)).
  { intros j sp Lj I0. rewrite Eigo. apply in_inst_at.
    rewrite <- Eig, <- (Erec j), Eic. exact I0. }
  (* the group data of the two components *)
  assert (LenW : forall d0, In d0 (dw_of k s gs) -> length (gtexts d0) = length (grsps d0)).
  { intros d0 I0. apply in_map_seq in I0 as (j & Lj & ->). rewrite Lg in Lj.
    destruct (GD j Lj) as (a0 & us & q & ws & _ & _ & _ & Lu & _ & _ & _ & Edat & _).
    rewrite Edat. exact Lu. }
  assert (LenR : forall d0, In d0 (dr_of k s gs) -> length (gtexts d0) = length (grsps d0)).
  { intros d0 I0. apply in_map_seq in I0 as (j & Lj & ->). rewrite Lg in Lj.
    destruct (GD j Lj) as (a0 & us & q & ws & _ & _ & _ & Lu & _ & _ & F2 & _ & Edatr).
    rewrite Edatr. cbn [gtexts grsps fst snd]. rewrite Lu. exact (Forall2_length F2). }
  assert (NeW : forall d0, In d0 (dw_of k s gs) -> grsps d0 <> []).
  { intros d0 I0. apply in_map_seq in I0 as (j & Lj & ->). rewrite Lg in Lj.
    destruct (GD j Lj) as (a0 & us & q & ws & _ & _ & _ & _ & Ne & _ & _ & Edat & _).
    rewrite Edat. exact Ne. }
  assert (BndW : forall d0 r, In d0 (dw_of k s gs) -> In r (grsps d0) -> bnd_of (gmeth d0) r <> None).
  { intros d0 r I0 Ir. apply in_map_seq in I0 as (j & Lj & ->). rewrite Lg in Lj.
    destruct (GD j Lj) as (a0 & us & q & ws & _ & Nq & Nws & _ & _ & _ & _ & Edat & _).
    rewrite Edat in Ir |- *. cbn [gmeth grsps fst snd] in Ir |- *.
    exact (Fr j q ws r Lj Nq Nws Ir). }
  assert (BndR : forall d0 r, In d0 (dr_of k s gs) -> In r (grsps d0) -> bnd_of (gmeth d0) r <> None).
  { intros d0 r I0 Ir. apply in_map_seq in I0 as (j & Lj & ->). rewrite Lg in Lj.
    destruct (GD j Lj) as (a0 & us & q & ws & _ & Nq & Nws & _ & _ & _ & F2 & _ & Edatr).
    rewrite Edatr in Ir |- *. cbn [gmeth grsps fst snd] in Ir |- *.
    destruct (forall2_right _ _ _ _ (f2_both _ _ _ _ F2 (Fu j ws Lj Nws)) Ir) as (r0 & Ir0 & (Sa & Eb)).
    rewrite <- (sentas_bnd (req_method q) r0 r Sa Eb). exact (Fr j q ws r0 Lj Nq Nws Ir0). }
  (* the spans of the two tables are the groups' own *)
  assert (SpansW : map (fun d0 => H1Joint.spans_of (gstart d0) (ilens (gtexts d0))) (dw_of k s gs)
                 = map (fun x => H1Joint.spans_of (fst x) (ilens (snd x))) gs).
  { unfold dw_of. rewrite map_map. apply (map_seq_map _ _ gs 0).
    intros j x N.
    assert (Lj : j < S n) by (rewrite <- Lg; apply nth_error_Some; rewrite N; discriminate).
    destruct (GD j Lj) as (a0 & us & q & ws & Ngs & _ & _ & _ & _ & _ & _ & Edat & _).
    rewrite N in Ngs. injection Ngs as Ex. subst x.
    rewrite Nat.add_0_l, Edat. reflexivity. }
  assert (SpansR : map (fun d0 => H1Joint.spans_of (gstart d0) (ilens (gtexts d0))) (dr_of k s gs)
                 = map (fun x => H1Joint.spans_of (fst x) (ilens (snd x))) gs).
  { unfold dr_of. rewrite map_map. apply (map_seq_map _ _ gs 0).
    intros j x N.
    assert (Lj : j < S n) by (rewrite <- Lg; apply nth_error_Some; rewrite N; discriminate).
    destruct (GD j Lj) as (a0 & us & q & ws & Ngs & _ & _ & _ & _ & _ & _ & _ & Edatr).
    rewrite N in Ngs. injection Ngs as Ex. subst x.
    rewrite Nat.add_0_l, Edatr. reflexivity. }
  assert (Em : map fst (RHccI.ig o) = map fst (gtable rend (dw_of k s gs))).
  { rewrite Eigo, map_fst_ig_of, (gtable_spans rend _ LenW), SpansW. reflexivity. }
  (* the two tables are the same list *)
  assert (Et : gtable rend (dw_of k s gs) = gtable rend (dr_of k s gs)).
  { apply gtable_ext. unfold dw_of, dr_of. apply forall2_map_same.
    intros j Ij. apply in_seq in Ij as (_ & Lj). cbn [Nat.add] in Lj. rewrite Lg in Lj.
    destruct (GD j Lj) as (a0 & us & q & ws & _ & _ & Nws & _ & _ & _ & F2 & Edat & Edatr).
    rewrite Edat, Edatr. cbn [gstart gtexts gmeth grsps fst snd].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (Forall2_length F2)|].
    exact (f2_rv ws (got_of j (c_got k)) F2 (Fu j ws Lj Nws)). }
  (* the writer's method at each interval is the request's own *)
  assert (Mw : forall d0 sp j sp0 v, In d0 (dw_of k s gs) ->
     In sp (H1Joint.spans_of (gstart d0) (ilens (gtexts d0))) ->
     In (sp, Some j) (RHccI.ig o) -> nth_error (RHccI.ir o) j = Some (sp0, v) ->
     qm v = Some (gmeth d0)).
  { intros d0 sp j sp0 v I0 Is Ig Nr. apply in_map_seq in I0 as (i & Li & ->). rewrite Lg in Li.
    destruct (GD i Li) as (a0 & us & q & ws & _ & Nq & _ & _ & _ & Erc & _ & Edat & _).
    rewrite Edat in Is |- *. cbn [gstart gtexts gmeth fst snd] in Is |- *.
    assert (Eij : Some i = Some j)
      by exact (tag_unique _ sp _ _ Nd (Tag i sp Li ltac:(rewrite Erc; exact Is)) Ig).
    injection Eij as <-.
    rewrite Eiro, nth_error_vrow in Nr.
    destruct (nth_error (ir_of k s) i) as [(sp1, q')|] eqn:Nir; [|discriminate Nr].
    cbn [option_map vrow fst snd] in Nr. injection Nr as _ <-.
    destruct (ir_of_faithful c d k s i sp1 q' R Nir) as (Nlog & _).
    destruct (conn_requests c d k s i q' R Nlog) as (q0 & Nq0 & Sim & _).
    rewrite Nq in Nq0. injection Nq0 as <-.
    unfold qvf. rewrite (proj1 (qv_faithful cx (g q') q')).
    rewrite (proj1 Sim). reflexivity. }
  (* the reader's method at each interval is the request's own *)
  assert (Mr : forall d0 sp i w sp0 v, In d0 (dr_of k s gs) ->
     In sp (H1Joint.spans_of (gstart d0) (ilens (gtexts d0))) ->
     In (i, sp) (RHccI.ic o) -> RHccI.iw o = Some w -> nth_error w i = Some (sp0, v) ->
     qm v = Some (gmeth d0)).
  { intros d0 sp i w sp0 v I0 Is Iic Ew Nw. apply in_map_seq in I0 as (i0 & Li & ->). rewrite Lg in Li.
    destruct (GD i0 Li) as (a0 & us & q & ws & _ & Nq & _ & _ & _ & Erc & _ & _ & Edatr).
    rewrite Edatr in Is |- *. cbn [gstart gtexts gmeth fst snd] in Is |- *.
    rewrite Eico in Iic.
    assert (Lin : i < S n) by (pose proof (Hb i sp Iic); lia).
    assert (Eij : Some i = Some i0)
      by exact (tag_unique _ sp _ _ Nd (Tag i sp Lin (recs_at_in _ _ _ Iic))
                  (Tag i0 sp Li ltac:(rewrite Erc; exact Is))).
    injection Eij as <-.
    rewrite Eiwo in Ew. injection Ew as <-.
    rewrite nth_error_vrow in Nw.
    destruct (nth_error (iw_of k) i) as [(sp1, q1)|] eqn:Niw; [|discriminate Nw].
    cbn [option_map vrow fst snd] in Nw. injection Nw as _ <-.
    rewrite (iw_of_nth k i), Nq in Niw. cbn [option_map] in Niw.
    injection Niw as _ <-.
    unfold qvf. exact (proj1 (qv_faithful cx _ _)). }
  exists o, (gtable rend (dw_of k s gs)), (gtable rend (dr_of k s gs)).
  split; [exact Eiwo|]. split; [exact Eiro|].
  split; [unfold o; cbn [RHccI.ip vobs]; exact Eip|]. split; [exact Eico|].
  split; [intros i; unfold o; cbn [RHccI.ig vobs]; rewrite <- Eic; exact (eq_sym (Erec i))|].
  apply (safe_from_tables o rend (dw_of k s gs) (dr_of k s gs) Wf'
           ltac:(unfold o; cbn [RHccI.ip vobs]; exact Eip)
           ltac:(exists (map (vrow (qvf cx g)) (iw_of k)); exact Eiwo)
           Nl Hq Sq Vq Em LenW NeW BndW Mw Et).
  (* every interval of the reader's table is a record of the reader *)
  - intros sp v I0. rewrite <- Et in I0.
    destruct (gtable_in rend _ sp v I0) as (d0 & [(I1 & I2)|(I1 & I2)]);
      [destruct (one_group_in _ _ _ _ _ _ _ I2) as (Is & _)
      |destruct (one_group_in _ _ _ _ _ _ _ I2) as (Is & _)];
      (apply in_map_seq in I1 as (j & Lj & ->); rewrite Lg in Lj;
       destruct (GD j Lj) as (a0 & us & q & ws & _ & _ & _ & _ & _ & Erc & _ & Edat & _);
       rewrite Edat in Is; cbn [gstart gtexts fst snd] in Is;
       exists j; rewrite Eico; apply in_recs_at; rewrite Erc; exact Is).
  (* every record of the reader is an interval of the reader's table *)
  - intros i sp Iic. rewrite Eico in Iic.
    assert (Lin : i < S n) by (pose proof (Hb i sp Iic); lia).
    destruct (GD i Lin) as (a0 & us & q & ws & _ & _ & _ & _ & _ & Erc & _ & _ & Edatr).
    rewrite (gtable_spans rend _ LenR). apply (proj2 (in_concat _ _)).
    exists (H1Joint.spans_of a0 (ilens us)). split.
    + apply in_map_iff. exists (datr_of k s gs i). split.
      * rewrite Edatr. reflexivity.
      * unfold dr_of. apply in_map. apply in_seq. rewrite Lg. lia.
    + rewrite <- Erc. exact (recs_at_in _ _ _ Iic).
  - exact Mr.
  - exact BndR.
Qed.

(** ** The domain as one predicate

    [Normal] gathers the conditions above into a single predicate of the
    run's own data, so that the result reads as HS490 asks: on every
    execution of HF whose connection is normal, HCC v1 judges the
    projection of that connection safe.  Each conjunct is a fact about
    the two components' own data — none of them is a condition of the
    candidate, and none of them assumes any part of the candidate's
    judgement. *)
Definition Normal (cx : HFTargetUri.inbound) (l : list jev) (k : cconn) (s : sconn) (n : nat) : Prop :=
  HeadKnown k s /\ Framings k s /\ reads k /\ NoPartial s /\
  (exists a b, RespSpan k s n a b) /\ S n = s_done s /\ S n <= c_owner k /\
  (forall j sp, In (j, sp) (ic_ev l) -> j <= n) /\
  (forall q, In q (map snd (ir_of k s)) -> QN q /\ TargetDet cx q) /\
  (forall q, In q (map snd (iw_of k)) -> QN q /\ TargetDet cx q) /\
  Framed k s (S n) /\ FullRead k s (S n).

Theorem run_normal_safe cx g c d l k s n rend :
  STRun c d l (k, s) -> JRun c d jfresh (k, s) -> Normal cx l k s n ->
  exists o' wv rv,
    RHccI.iw o' = Some (map (vrow (qvf cx g)) (iw_of k)) /\
    RHccI.ir o' = map (vrow (qvf cx g)) (ir_of k s) /\
    RHccI.ip o' = None /\ RHccI.ic o' = ic_ev l /\
    (forall i, RHccI.inst_at (RHccI.ig o') i = RHccI.recs_at (ic_ev l) i) /\
    HCCv1.Safe (one o' [] rend [] wv rv).
Proof.
  intros T R (Hk & F & Rk & Np & (a & b & RS) & Ed & Lo & Hb & Hr & Hw & Fr & Fu).
  exact (run_hcc1_safe cx g c d l k s n a b rend T R Hk F Rk Np RS Ed Lo Hb
           (fun q I0 => proj1 (Hr q I0)) (fun q I0 => proj1 (Hw q I0))
           (fun q I0 => proj2 (Hr q I0)) (fun q I0 => proj2 (Hw q I0)) Fr Fu).
Qed.
