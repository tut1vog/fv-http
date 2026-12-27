(** * HS500 (F218): a run of HF itself that the candidate calls a gap

    The HS-V-B review kept HS480 open: [HSSafe6.idle_gap_views] is a
    theorem about an observation, and [HSSafe6.undet_not_safe_run] says
    an observation without the target's identity cannot be [Safe], but
    neither delivers

      exists c d k s o, JRun c d jfresh (k, s) /\ (o is this run's
      projection) /\ HCCv1.Gap o.

    This file delivers it.  The run is HF's own idle 408
    ([HFMultiEx.idle_crosses]'s shape, rebuilt here) with one change: the
    client asks [OPTIONS *], the asterisk form.  HF reads and writes it
    like any other request — the server never parses it, it answers the
    connection's own 408 — but [SNTarget.supported] is [false] for the
    asterisk form, so the target class is [SNTarget.TUnsupported] and the
    request view is not full ([RField5.qfull] needs an identity, F179).
    The projection is therefore well formed and consistent but not
    complete: a gap, and not a violation.

    Nothing here is weakened to get the gap: the observation is the one
    HS478 builds for the idle 408 ([HSSafe6.idle_hcc1_safe]'s shape),
    with the client's own request in [iw] and the server's own response
    in [ig]; only the request differs. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle
  HSHccFix HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** The request whose target is not an identity *)

Definition oq : request := mkRequest (B "OPTIONS") (B "*") (1, 1) [(B "Host", B "a")] [] [].
Definition ou : bytes := ser oq.

Lemma oq_octets : ReqOctets strict ou oq false.
Proof.
  split; [vm_compute; discriminate|].
  intros z. exact (ser_roundtrip oq z ltac:(vm_compute; reflexivity)).
Qed.

Theorem oq_target_undet : SNTarget.tclass_of SNTarget.cxh (fview_of oq) <> SNTarget.TIdent.
Proof. vm_compute. discriminate. Qed.

Lemma oq_bnd : bnd_of (req_method oq) HFMultiEx.r408 = Some (Len (length (rsp_body HFMultiEx.r408))).
Proof. vm_compute. reflexivity. Qed.

(** ** The run: HF's idle 408, asked with [OPTIONS *] *)

Theorem opts_idle_run : exists k s m,
  Steady cl2 origin_idle (k, s) /\ Framings k s /\
  s_log s = [Idled m] /\ s_all s = [] /\ s_said s = [[HFMultiEx.r408]] /\ s_out s = HFMultiEx.t408 /\
  s_write s = WLast /\ c_sent k = [oq] /\ c_out k = ou /\ c_all k = HFMultiEx.t408 /\
  c_got k = [(0, HFMultiEx.r408)] /\ c_mode k = MClosed /\ s_left s = [] /\ c_end k = EOpen /\ s_pre s = [].
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am).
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
  set (k1 := mkCconn [] [] EOpen [oq] [oq] [] [] ou MSend).
  set (k2 := mkCconn [] [] EOpen [oq] [oq] [] ou [] MSend).
  set (s1 := mkSconn [] [] EOpen [Idled m] Halted true 0 [] [] [] WOpen []).
  set (s2 := mkSconn [] [] EOpen [Idled m] Halted true 1 [[HFMultiEx.r408]] [] HFMultiEx.t408 WLast []).
  set (s3 := mkSconn [] [] EOpen [Idled m] Halted true 1 [[HFMultiEx.r408]] HFMultiEx.t408 [] WLast []).
  set (k3 := mkCconn HFMultiEx.t408 HFMultiEx.t408 EOpen [oq] [oq] [] ou [] MSend).
  set (k4 := mkCconn HFMultiEx.t408 [] EOpen [oq] [] [(0, HFMultiEx.r408)] ou [] MClosed).
  assert (C0 : forall a, Begins [] a) by (intros a; exists a; reflexivity).
  assert (Cr : forall a, Begins a a) by (intros a; exists []; symmetry; apply app_nil_r).
  assert (Y1 : Steady cl2 origin_idle (k1, sfresh)).
  { refine (SY_step _ _ _ _ (SY_here _ _) (J_client cl2 origin_idle cfresh k1 sfresh (K_start cl2 cfresh oq ou false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity)) (C0 _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y2 : Steady cl2 origin_idle (k2, sfresh)).
  { refine (SY_step _ _ _ _ Y1 (J_client cl2 origin_idle k1 k2 sfresh (K_write cl2 k1 ou [] (or_introl eq_refl) (eq_sym (app_nil_r _))) (C0 _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y3 : Steady cl2 origin_idle (k2, s1)).
  { refine (SY_step _ _ _ _ Y2 (J_server cl2 origin_idle k2 sfresh s1 (W_take origin_idle sfresh (Idled m) Halted [] true eq_refl (R1_idle _ _ _ [] m eq_refl) (E_idle origin_idle EOpen [] m eq_refl I Am)) (C0 _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y4 : Steady cl2 origin_idle (k2, s2)).
  { refine (SY_step _ _ _ _ Y3 (J_server cl2 origin_idle k2 s1 s2 (W_answer origin_idle s1 (Idled m) [HFMultiEx.r408] HFMultiEx.t408 CClose true eq_refl eq_refl eq_refl Wr ltac:(discriminate) ltac:(auto) ltac:(auto) _ ltac:(discriminate) (fun X => ltac:(discriminate X))) (C0 _) (fin_same _ _ _ _)) _); [|cbn; lia].
    intros _ _. vm_compute. reflexivity. }
  assert (Y5 : Steady cl2 origin_idle (k2, s3)).
  { refine (SY_step _ _ _ _ Y4 (J_server cl2 origin_idle k2 s2 s3 (W_write origin_idle s2 HFMultiEx.t408 [] (eq_sym (app_nil_r _)) (or_intror (or_introl eq_refl))) (C0 _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y6 : Steady cl2 origin_idle (k3, s3)).
  { refine (SY_step _ _ _ _ Y5 (J_client cl2 origin_idle k2 k3 s3 (K_arrive cl2 k2 HFMultiEx.t408 eq_refl ltac:(discriminate)) (Cr _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y7 : Steady cl2 origin_idle (k4, s3)).
  { refine (SY_step _ _ _ _ Y6 (J_client cl2 origin_idle k3 k4 s3 (K_final cl2 k3 oq [] HFMultiEx.r408 [] CClose (or_introl eq_refl) eq_refl Cs eq_refl) (Cr _) (fin_same _ _ _ _)) _). cbn. lia. }
  exists k4, s3, m. split; [exact Y7|]. split.
  - intros [|i] a m' q N Fa Q; [|destruct i; discriminate N]. cbv [s3 s_log nth_error] in N.
    injection N as <-. injection Fa as <-.
    cbv [k4 c_sent nth_error] in Q. injection Q as <-. destruct (idle_framed [] m eq_refl Am) as [Nh _].
    destruct (bytes_eqb m s_HEAD) eqn:Em; [apply bytes_eqb_eq in Em; contradiction|]. vm_compute. reflexivity.
  - repeat split.
Qed.

(** ** HS480: the gap, on that run's own projection *)

Theorem opts_gap_run g : exists k s m o wv rv,
  Steady cl2 origin_idle (k, s) /\ JRun cl2 origin_idle jfresh (k, s) /\
  s_log s = [Idled m] /\ s_out s = HFMultiEx.t408 /\ c_all k = HFMultiEx.t408 /\
  c_got k = [(0, HFMultiEx.r408)] /\ c_sent k = [oq] /\
  RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of k)) /\
  RHccI.ir o = map (vrow (qvf cxh g)) (ir_of k s) /\ RHccI.ip o = None /\
  RHccI.ig o = [((0, length HFMultiEx.t408), None)] /\
  RHccI.ic o = [(0, (0, length HFMultiEx.t408))] /\
  HCCv1.Gap (one o [] true [((0, length HFMultiEx.t408), 408)] wv rv).
Proof.
  destruct opts_idle_run as (k & s & m & Sy & F & Elog & Eall & Esaid & Eout & Ew & Esent & Eo & Eca & Egot & Em & Ele & Ece & Epre).
  pose proof (steady_run _ _ _ Sy) as R.
  assert (Eiw : iw_of k = [(qspan k 0, oq)])
    by (unfold iw_of; rewrite Esent; reflexivity).
  assert (Eir : ir_of k s = []) by (unfold ir_of; rewrite Elog; reflexivity).
  assert (Lq : fst (qspan k 0) < snd (qspan k 0)).
  { pose proof (proj2 (iw_of_seq cl2 origin_idle k s R)) as Ne.
    rewrite Eiw in Ne. cbn [map fst] in Ne.
    exact (Ne 0 ltac:(cbn [length]; lia)). }
  exists k, s, m, (oidle (qvf cxh g oq) (qspan k 0) (0, length HFMultiEx.t408)),
    [((0, length HFMultiEx.t408), rv_conn true true HFMultiEx.r408)],
    [((0, length HFMultiEx.t408), rv_of (req_method oq) true true HFMultiEx.r408)].
  split; [exact Sy|]. split; [exact R|]. split; [exact Elog|]. split; [exact Eout|].
  split; [exact Eca|]. split; [exact Egot|]. split; [exact Esent|].
  split; [cbn [oidle RHccI.iw]; rewrite Eiw; reflexivity|].
  split; [cbn [oidle RHccI.ir]; rewrite Eir; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  exact (idle_gap_views cxh g oq HFMultiEx.r408 (qspan k 0) (0, length HFMultiEx.t408) Lq
           ltac:(cbn [fst snd]; exact t408_pos) ltac:(vm_compute; reflexivity) oq_bnd oq_target_undet).
Qed.

(** The three judgements are exclusive ([HCCv1]), so this run is neither
    safe nor a violation: HS480's regression now has a run of HF behind
    it, not only an observation. *)
Theorem opts_gap_not_safe g : exists k s o wv rv,
  JRun cl2 origin_idle jfresh (k, s) /\ c_sent k = [oq] /\
  RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of k)) /\
  ~ HCCv1.Safe (one o [] true [((0, length HFMultiEx.t408), 408)] wv rv) /\
  ~ HCCv1.Viol (one o [] true [((0, length HFMultiEx.t408), 408)] wv rv).
Proof.
  destruct (opts_gap_run g) as (k & s & m & o & wv & rv & _ & R & _ & _ & _ & _ & Esent & Eiw & _ & _ & _ & _ & Gp).
  exists k, s, o, wv, rv.
  split; [exact R|]. split; [exact Esent|]. split; [exact Eiw|].
  destruct (HCCv1.verdicts_disjoint (one o [] true [((0, length HFMultiEx.t408), 408)] wv rv))
    as (_ & Nsg & Nvg & _).
  split; [intros Sf; exact (Nsg (conj Sf Gp))|intros Vl; exact (Nvg (conj Vl Gp))].
Qed.
