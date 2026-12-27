(** * HS501–HS505: the execution domains, and the first verdicts on them

    The second group of HS-V-C: say how the domains relate, place the
    witnesses in them, and — where the witnesses already decide it —
    give the verdict.

    - HS501: the layers are [HSHccFix.ExecBase] (an HF joint run),
      [HSHccFix.ExecRfc] (RFC obligations: [HFLimits.LimitsOk] and
      [HFLimits.RefusalStep] on every server step) and
      [HSHccFix.ExecPolicy] (the extra deployment policy
      [HFLimits.CloseOn408]); HS-IV's frozen domains sit inside the
      policy layer.  [layers_order] and [should_in_policy] restate the
      inclusions proved in HS452.
    - HS502: [HSGap]'s run ([OPTIONS *] and the connection's own 408) is
      in [ExecRfc], hence in [ExecBase] ([opts_rfc], [opts_base]); HS274's
      run is in [ExecBase] ([cross_base]) and its client does not obey
      SHOULD ([cross_not_should]), so it is outside HS-IV's domains.
    - HS503: **NO** — [exec_base_safe_no]: a run of [ExecBase] whose own
      projection HCC v1 does not call safe (it calls it a gap).
    - HS504: **NO** — [exec_rfc_safe_no]: the same run is in [ExecRfc],
      so meeting the RFC obligations does not restore the verdict.
    - HS505: for [ExecBase], **NO** as well — [exec_base_noviol_no]: HS274's
      run is judged a violation ([HSSafe6.hs274_hcc1_viol]).  For
      [ExecRfc] the question stays open: that would need HS274's run as a
      path with [RefusalStep] at every server step, which this file does
      not build.

    The two answers are separate on purpose: HS503/HS504 fail through a
    gap (a view the candidate cannot complete), HS505 through a
    violation (two components that cannot both be right).  A gap says
    nothing about a violation, which is why the review asked for both
    columns. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSGap.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** HS501: how the layers relate *)

Theorem layers_order c d b ss : ExecPolicy c d b ss ->
  ExecRfc c d b ss /\ ExecBase c d (fst b) (snd b).
Proof.
  intros P. split; [exact (exec_policy_rfc c d b ss P)|].
  destruct b as (k, s). exact (exec_policy_base c d k s ss P).
Qed.

Theorem should_in_policy c d b ss : DomShould c d b ss -> ExecPolicy c d b ss.
Proof. exact (dom_should_policy c d b ss). Qed.

(** ** HS502: where the witnesses sit

    The states of [HSGap.opts_idle_run], named here so that the run can
    be rebuilt as a path. *)

Definition ok1 : cconn := mkCconn [] [] EOpen [oq] [oq] [] [] ou MSend.
Definition ok2 : cconn := mkCconn [] [] EOpen [oq] [oq] [] ou [] MSend.
Definition ok3c : cconn := mkCconn HFMultiEx.t408 HFMultiEx.t408 EOpen [oq] [oq] [] ou [] MSend.
Definition ok4 : cconn := mkCconn HFMultiEx.t408 [] EOpen [oq] [] [(0, HFMultiEx.r408)] ou [] MClosed.
Definition os1 (m : bytes) : sconn := mkSconn [] [] EOpen [Idled m] Halted true 0 [] [] [] WOpen [].
Definition os2 (m : bytes) : sconn :=
  mkSconn [] [] EOpen [Idled m] Halted true 1 [[HFMultiEx.r408]] [] HFMultiEx.t408 WLast [].
Definition os3 (m : bytes) : sconn :=
  mkSconn [] [] EOpen [Idled m] Halted true 1 [[HFMultiEx.r408]] HFMultiEx.t408 [] WLast [].

Theorem opts_rfc : exists m,
  ExecRfc cl2 origin_idle (ok4, os3 m) [os3 m; os2 m; os1 m; sfresh].
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am). exists m.
  pose proof oq_octets as V.
  assert (U : RspOctets rstrict (B "OPTIONS") HFMultiEx.t408 HFMultiEx.r408 CClose).
  { pose proof (resp_exec_sound rstrict false 200 (B "OPTIONS") HFMultiEx.t408 HFMultiEx.r408 [] CClose ltac:(vm_compute; reflexivity)) as R.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. }
  assert (Cs : ClientSays RoleUA EOpen (B "OPTIONS") HFMultiEx.t408 (CRead HFMultiEx.r408 [] CClose)).
  { apply CS_read. rewrite <- (app_nil_r HFMultiEx.t408).
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) [])). }
  assert (Wr : Replied (Idled m) [HFMultiEx.r408] HFMultiEx.t408 CClose).
  { exists HFMultiEx.r408, false. split; [reflexivity|]. split; [reflexivity|].
    apply bare_refusal. cbn [In]. tauto. }
  assert (C0 : forall a, Begins ([] : bytes) a) by (intros a; exists a; reflexivity).
  assert (Cr : forall a : bytes, Begins a a) by (intros a; exists []; symmetry; apply app_nil_r).
  split; [cbn [k_lim origin_idle]; exact no_limits_ok|].
  assert (G1 : JPathG AnyStep RefusalStep cl2 origin_idle (ok1, sfresh) [sfresh]).
  { exact (JG_client AnyStep RefusalStep cl2 origin_idle cfresh ok1 sfresh [sfresh]
             (JG_here _ _ _ _)
             (K_start cl2 cfresh oq ou false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity))
             (C0 _) (fin_same _ _ _ _) I). }
  assert (G2 : JPathG AnyStep RefusalStep cl2 origin_idle (ok2, sfresh) [sfresh]).
  { exact (JG_client AnyStep RefusalStep cl2 origin_idle ok1 ok2 sfresh [sfresh] G1
             (K_write cl2 ok1 ou [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
             (C0 _) (fin_same _ _ _ _) I). }
  assert (G3 : JPathG AnyStep RefusalStep cl2 origin_idle (ok2, os1 m) [os1 m; sfresh]).
  { refine (JG_server AnyStep RefusalStep cl2 origin_idle ok2 sfresh (os1 m) [sfresh] G2
             (W_take origin_idle sfresh (Idled m) Halted [] true eq_refl (R1_idle _ _ _ [] m eq_refl)
                (E_idle origin_idle EOpen [] m eq_refl I Am))
             (C0 _) (fin_same _ _ _ _) _).
    intros a E. cbv [os1 sfresh s_log app] in E. injection E as <-. exact I. }
  assert (G4 : JPathG AnyStep RefusalStep cl2 origin_idle (ok2, os2 m) [os2 m; os1 m; sfresh]).
  { refine (JG_server AnyStep RefusalStep cl2 origin_idle ok2 (os1 m) (os2 m) [os1 m; sfresh] G3
             (W_answer origin_idle (os1 m) (Idled m) [HFMultiEx.r408] HFMultiEx.t408 CClose true eq_refl eq_refl eq_refl Wr ltac:(discriminate) ltac:(auto) ltac:(auto) _ ltac:(discriminate) (fun X => ltac:(discriminate X)))
             (C0 _) (fin_same _ _ _ _) _).
    - intros _ _. vm_compute. reflexivity.
    - intros a E. cbv [os1 os2 s_log app] in E. discriminate E. }
  assert (G5 : JPathG AnyStep RefusalStep cl2 origin_idle (ok2, os3 m) [os3 m; os2 m; os1 m; sfresh]).
  { refine (JG_server AnyStep RefusalStep cl2 origin_idle ok2 (os2 m) (os3 m) [os2 m; os1 m; sfresh] G4
             (W_write origin_idle (os2 m) HFMultiEx.t408 [] (eq_sym (app_nil_r _)) (or_intror (or_introl eq_refl)))
             (C0 _) (fin_same _ _ _ _) _).
    intros a E. cbv [os2 os3 s_log app] in E. discriminate E. }
  assert (G6 : JPathG AnyStep RefusalStep cl2 origin_idle (ok3c, os3 m) [os3 m; os2 m; os1 m; sfresh]).
  { exact (JG_client AnyStep RefusalStep cl2 origin_idle ok2 ok3c (os3 m) _ G5
             (K_arrive cl2 ok2 HFMultiEx.t408 eq_refl ltac:(discriminate))
             (Cr _) (fin_same _ _ _ _) I). }
  exact (JG_client AnyStep RefusalStep cl2 origin_idle ok3c ok4 (os3 m) _ G6
           (K_final cl2 ok3c oq [] HFMultiEx.r408 [] CClose (or_introl eq_refl) eq_refl Cs eq_refl)
           (Cr _) (fin_same _ _ _ _) I).
Qed.

Theorem opts_base : exists m, ExecBase cl2 origin_idle ok4 (os3 m).
Proof.
  destruct opts_rfc as (m & P). exists m.
  exact (exec_rfc_base cl2 origin_idle ok4 (os3 m) _ P).
Qed.

Theorem cross_base : exists m, ExecBase cl_lax origin_late km5 (sm4 m).
Proof. destruct lax_crossing_run as (m & R). exists m. exact R. Qed.

Theorem cross_not_should : ~ obeys (c_lv cl_lax) Should.
Proof. exact lax_adrift. Qed.

(** ** The gap on this run's own projection, at the named states *)

Lemma opts_gap_at g m : ExecBase cl2 origin_idle ok4 (os3 m) ->
  RHccI.iw (oidle (qvf cxh g oq) (qspan ok4 0) (0, length HFMultiEx.t408))
    = Some (map (vrow (qvf cxh g)) (iw_of ok4)) /\
  RHccI.ir (oidle (qvf cxh g oq) (qspan ok4 0) (0, length HFMultiEx.t408))
    = map (vrow (qvf cxh g)) (ir_of ok4 (os3 m)) /\
  HCCv1.Gap (one (oidle (qvf cxh g oq) (qspan ok4 0) (0, length HFMultiEx.t408)) [] true
                 [((0, length HFMultiEx.t408), 408)]
                 [((0, length HFMultiEx.t408), rv_conn true true HFMultiEx.r408)]
                 [((0, length HFMultiEx.t408), rv_of (req_method oq) true true HFMultiEx.r408)]).
Proof.
  intros R.
  assert (Eiw : iw_of ok4 = [(qspan ok4 0, oq)]) by reflexivity.
  assert (Eir : ir_of ok4 (os3 m) = []) by reflexivity.
  assert (Lq : fst (qspan ok4 0) < snd (qspan ok4 0)).
  { pose proof (proj2 (iw_of_seq cl2 origin_idle ok4 (os3 m) R)) as Ne.
    rewrite Eiw in Ne. cbn [map fst] in Ne.
    exact (Ne 0 ltac:(cbn [length]; lia)). }
  split; [cbn [oidle RHccI.iw]; rewrite Eiw; reflexivity|].
  split; [cbn [oidle RHccI.ir]; rewrite Eir; reflexivity|].
  exact (idle_gap_views cxh g oq HFMultiEx.r408 (qspan ok4 0) (0, length HFMultiEx.t408) Lq
           ltac:(cbn [fst snd]; exact t408_pos) ltac:(vm_compute; reflexivity) oq_bnd oq_target_undet).
Qed.

(** ** HS503: [ExecBase] does not give [Safe] *)

Theorem exec_base_safe_no g : exists m o wv rv,
  ExecBase cl2 origin_idle ok4 (os3 m) /\ c_sent ok4 = [oq] /\
  RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of ok4)) /\
  RHccI.ir o = map (vrow (qvf cxh g)) (ir_of ok4 (os3 m)) /\
  HCCv1.Gap (one o [] true [((0, length HFMultiEx.t408), 408)] wv rv) /\
  ~ HCCv1.Safe (one o [] true [((0, length HFMultiEx.t408), 408)] wv rv).
Proof.
  destruct opts_base as (m & R). destruct (opts_gap_at g m R) as (Ew & Er & Gp).
  exists m, (oidle (qvf cxh g oq) (qspan ok4 0) (0, length HFMultiEx.t408)),
    [((0, length HFMultiEx.t408), rv_conn true true HFMultiEx.r408)],
    [((0, length HFMultiEx.t408), rv_of (req_method oq) true true HFMultiEx.r408)].
  split; [exact R|]. split; [reflexivity|]. split; [exact Ew|]. split; [exact Er|].
  split; [exact Gp|].
  destruct (HCCv1.verdicts_disjoint (one (oidle (qvf cxh g oq) (qspan ok4 0) (0, length HFMultiEx.t408)) [] true
                 [((0, length HFMultiEx.t408), 408)]
                 [((0, length HFMultiEx.t408), rv_conn true true HFMultiEx.r408)]
                 [((0, length HFMultiEx.t408), rv_of (req_method oq) true true HFMultiEx.r408)]))
    as (_ & Nsg & _).
  intros Sf. exact (Nsg (conj Sf Gp)).
Qed.

(** ** HS504: meeting the RFC obligations does not restore it *)

Theorem exec_rfc_safe_no g : exists m o wv rv,
  ExecRfc cl2 origin_idle (ok4, os3 m) [os3 m; os2 m; os1 m; sfresh] /\
  RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of ok4)) /\
  HCCv1.Gap (one o [] true [((0, length HFMultiEx.t408), 408)] wv rv) /\
  ~ HCCv1.Safe (one o [] true [((0, length HFMultiEx.t408), 408)] wv rv).
Proof.
  destruct opts_rfc as (m & P).
  pose proof (exec_rfc_base cl2 origin_idle ok4 (os3 m) _ P) as R.
  destruct (opts_gap_at g m R) as (Ew & _ & Gp).
  exists m, (oidle (qvf cxh g oq) (qspan ok4 0) (0, length HFMultiEx.t408)),
    [((0, length HFMultiEx.t408), rv_conn true true HFMultiEx.r408)],
    [((0, length HFMultiEx.t408), rv_of (req_method oq) true true HFMultiEx.r408)].
  split; [exact P|]. split; [exact Ew|]. split; [exact Gp|].
  destruct (HCCv1.verdicts_disjoint (one (oidle (qvf cxh g oq) (qspan ok4 0) (0, length HFMultiEx.t408)) [] true
                 [((0, length HFMultiEx.t408), 408)]
                 [((0, length HFMultiEx.t408), rv_conn true true HFMultiEx.r408)]
                 [((0, length HFMultiEx.t408), rv_of (req_method oq) true true HFMultiEx.r408)]))
    as (_ & Nsg & _).
  intros Sf. exact (Nsg (conj Sf Gp)).
Qed.

(** ** HS505: [ExecBase] does not exclude [Viol] either *)

Theorem exec_base_noviol_no g : exists (m : bytes) k s o wv rv,
  ExecBase cl_lax origin_late k s /\ c_sent k = [gq] /\ c_got k = [(0, smug_r)] /\
  RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of k)) /\
  RHccI.ir o = map (vrow (qvf cxh g)) (ir_of k s) /\
  HCCv1.Viol (one o [] true [((0, length (s_out s)), 408)] wv rv).
Proof.
  destruct (hs274_hcc1_viol g) as (m & k & s & o & wv & rv & R & Es & Eg & _ & _ & _ & _ & _ & Ew & Er & _ & _ & _ & Vl).
  exists m, k, s, o, wv, rv.
  split; [exact R|]. split; [exact Es|]. split; [exact Eg|]. split; [exact Ew|].
  split; [exact Er|exact Vl].
Qed.

(** ** HS-F220: the universal negation, not only the witness

    [exec_base_safe_no] exhibits one observation of the run that is not
    safe.  The stronger statement, which the review asked for, is that
    *no* observation of that run whose writer views come from the
    client's own requests can be safe: the target of [OPTIONS *] has no
    identity, so [RField5.qfull] fails whatever the response intervals
    are ([HSSafe6.undet_not_safe_run]).  The second conjunct keeps the
    existence half, so the statement is not vacuous. *)

Theorem exec_base_no_safe_universal g : exists m,
  ExecBase cl2 origin_idle ok4 (os3 m) /\
  (forall (o : @RHccI.iobs qview) xs b sts wv rv,
     RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of ok4)) ->
     ~ HCCv1.Safe (one o xs b sts wv rv)) /\
  (exists o wv rv, RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of ok4)) /\
     HCCv1.Gap (one o [] true [((0, length HFMultiEx.t408), 408)] wv rv)).
Proof.
  destruct opts_base as (m & R). exists m. split; [exact R|].
  split.
  - intros o xs b sts wv rv Ew.
    exact (undet_not_safe_run cxh g oq (qspan ok4 0) ok4 o xs b sts wv rv Ew
             (or_introl eq_refl) oq_target_undet).
  - destruct (opts_gap_at g m R) as (Ew & _ & Gp).
    exists (oidle (qvf cxh g oq) (qspan ok4 0) (0, length HFMultiEx.t408)),
      [((0, length HFMultiEx.t408), rv_conn true true HFMultiEx.r408)],
      [((0, length HFMultiEx.t408), rv_of (req_method oq) true true HFMultiEx.r408)].
    split; [exact Ew|exact Gp].
Qed.

(** ** HS-F221: not supported, as against not determined

    Two different reasons make a target view short of an identity, and
    they must not be registered as one.  [SNTarget.tclass_of] names them:
    [TUnsupported] is the candidate's own exclusion of the request-target
    form, [TNoAuth] is a target whose authority the run's evidence does
    not give.  [OPTIONS *] is the first kind. *)

Theorem oq_target_unsupported :
  SNTarget.tclass_of SNTarget.cxh (fview_of oq) = SNTarget.TUnsupported.
Proof. vm_compute. reflexivity. Qed.

Theorem oq_not_noauth :
  SNTarget.tclass_of SNTarget.cxh (fview_of oq) <> SNTarget.TNoAuth.
Proof. rewrite oq_target_unsupported. discriminate. Qed.

(** The 200-answered request of the normal witnesses is of neither kind:
    its target is an identity.  So the two witnesses differ in exactly
    this field. *)
Theorem gq_target_ident :
  SNTarget.tclass_of SNTarget.cxh (fview_of gq) = SNTarget.TIdent.
Proof. vm_compute. reflexivity. Qed.
