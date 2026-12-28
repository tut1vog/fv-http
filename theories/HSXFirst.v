(** * HS630: a real execution whose records satisfy [HSXNormal.NormalObs]

    HS626 proved that any well-formed observation satisfying
    [HSXNormal.NormalObs] is [XOneH1B.HSafe], and HS-F261 filed the
    third layer - "a normal HF execution necessarily produces such an
    observation" - as OPEN.  This file closes the first instance of that
    layer: one real HF run, one observation read off its final state by
    the functions of [HSXObs] and [HSXViews] alone, and a proof that the
    observation satisfies [NormalObs].

    The run is the first exchange of [HSAfter.l_after]: the client sends
    one GET, the server reads it, answers 200 and writes it out, the
    client receives the bytes and files the response.  [first_run] is
    that run as a [SORead.STRun] ending in [HSAfter.ak4, HSAfter.as4],
    the states HF itself reaches; nothing about the observation is
    chosen by hand except the list of response texts the span layout
    needs, which [first_out] shows to be the bytes the server wrote.

    What this adds over [HSXNormal.one_obs]: there the observation was
    assembled to satisfy [NormalDir], and in particular [br b = bw b]
    was written in.  Here both tables are computed from the two ends
    separately - the request writes from the client's [c_out], the
    request reads from the server's own log, the response writes from
    the server's [s_said], the response takes from the client's [c_got]
    and the run's label list - and that they coincide is proved
    ([first_dirq_same], [first_dirr_same]).

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSLayers HSShould HSBoth HSAfter HSPrefix HSResolve HSDomRun HSNeeded HSStatus HSFinal HSLow HSRegress HSLayout HSSeam HSCond HSPre HSSides HSNoViol HSConverge HSXObs HSXViews HSXHead HSXLife HSXNormal.
From FvHttp Require RHccI XOne XOneView XOneDec XOneH1B.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Local Notation xrow := (span * option nat * XOneH1B.hv)%type.

(** ** The run: one exchange, both ends done with it *)

Definition l_first : list jev :=
  [JNone; JNone; JNone; JNone; JNone; JNone; JNone; JRec 0 0 (length HFDuplexEx.ok3)].

Theorem first_run : STRun cl2 origin_idle l_first (ak4, as4).
Proof.
  assert (V : ReqOctets strict gu gq false)
    by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (Rq : forall z, Req lenient_req (gu ++ z) gq z false)
    by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ V) z)).
  assert (G : MayGoOn false gq false) by (split; [reflexivity|exact (kept_req _ _ _ (Rq []))]).
  assert (U : RspOctets rstrict (B "GET") HFDuplexEx.ok3 HFDuplexEx.ok3_r CKeep) by exact after_ok3_octets.
  assert (Wr : Replied (Took gq) [HFDuplexEx.ok3_r] HFDuplexEx.ok3 CKeep)
    by (exists false; apply W_final; [exact U|reflexivity|discriminate]).
  assert (Cs : forall z, ClientSays RoleUA EOpen (B "GET") (HFDuplexEx.ok3 ++ z) (CRead HFDuplexEx.ok3_r z CKeep)).
  { intros z. apply CS_read.
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) z)). }
  assert (C0 : forall a, Begins ([] : bytes) a) by (intros a; exists a; reflexivity).
  assert (Cr : forall a : bytes, Begins a a) by (intros a; exists []; symmetry; apply app_nil_r).
  assert (T1 : STRun cl2 origin_idle [JNone] (ak1, sfresh)).
  { exact (ST_step cl2 origin_idle [] (cfresh, sfresh) (ak1, sfresh) (ST_here _ _)
             (J_client cl2 origin_idle cfresh ak1 sfresh
                (K_start cl2 cfresh gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T2 : STRun cl2 origin_idle [JNone; JNone] (ak2, sfresh)).
  { exact (ST_step cl2 origin_idle [JNone] (ak1, sfresh) (ak2, sfresh) T1
             (J_client cl2 origin_idle ak1 ak2 sfresh
                (K_write cl2 ak1 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T3 : STRun cl2 origin_idle [JNone; JNone; JNone] (ak2, as1)).
  { exact (ST_step cl2 origin_idle [JNone; JNone] (ak2, sfresh) (ak2, as1) T2
             (J_server cl2 origin_idle ak2 sfresh as1
                (W_arrive origin_idle sfresh gu eq_refl ltac:(discriminate))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T4 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone] (ak2, as2)).
  { pose proof (Rq []) as R0. rewrite app_nil_r in R0.
    refine (ST_step cl2 origin_idle [JNone; JNone; JNone] (ak2, as1) (ak2, as2) T3
             (J_server cl2 origin_idle ak2 as1 as2
                (W_take origin_idle as1 (Took gq) Reading [] false eq_refl
                   (R1_take _ _ _ _ _ _ _ _ R0 (or_intror (conj eq_refl G))) _)
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
    apply E_took; [intros N; destruct (N (proj2 G))|discriminate]. }
  assert (T5 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone] (ak2, as3)).
  { refine (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone] (ak2, as2) (ak2, as3) T4
             (J_server cl2 origin_idle ak2 as2 as3
                (W_answer origin_idle as2 (Took gq) [HFDuplexEx.ok3_r] HFDuplexEx.ok3 CKeep false eq_refl eq_refl eq_refl Wr
                   ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate)
                   (fun X => ltac:(discriminate X)))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
    intros _ E. discriminate E. }
  assert (T6 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone] (ak2, as4)).
  { exact (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone; JNone] (ak2, as3) (ak2, as4) T5
             (J_server cl2 origin_idle ak2 as3 as4
                (W_write origin_idle as3 HFDuplexEx.ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T7 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone; JNone] (ak3, as4)).
  { exact (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone] (ak2, as4) (ak3, as4) T6
             (J_client cl2 origin_idle ak2 ak3 as4
                (K_arrive cl2 ak2 HFDuplexEx.ok3 eq_refl ltac:(discriminate))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  pose proof (Cs []) as C1. rewrite app_nil_r in C1.
  exact (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone; JNone] (ak3, as4) (ak4, as4) T7
           (J_client cl2 origin_idle ak3 ak4 as4
              (K_final cl2 ak3 gq [] HFDuplexEx.ok3_r [] CKeep (or_introl eq_refl) eq_refl C1 eq_refl)
              (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
Qed.

(** ** The observation, read off the two ends separately *)

Definition first_qrd (cx : HFTargetUri.inbound) (g : request -> nat) : list xrow :=
  qrows (qspan ak4) 0 (took_prefix (s_log as4)) (fun q => XOneH1B.HQ (qvf cx g q)).

Definition first_xf (cx : HFTargetUri.inbound) (g : request -> nat) : XOneH1B.hobs :=
  XOneH1B.HObs
    (XOneH1B.BDir (cl_writes cx g ak4) (first_qrd cx g) None true true)
    (XOneH1B.BDir (srv_writes_full as4 [HFDuplexEx.ok3]) (cl_takes_full ak4 l_first) None true true)
    [] (cl_cq ak4) (cl_cr ak4) (srv_sq as4) (srv_sr as4) XOne.FromHF XOne.FromHF false.

(** The texts the span layout needs are the bytes the server wrote. *)
Lemma first_out : s_out as4 = concat [HFDuplexEx.ok3].
Proof. cbn [concat]. rewrite app_nil_r. reflexivity. Qed.

Lemma first_said : s_said as4 = [[HFDuplexEx.ok3_r]].
Proof. reflexivity. Qed.

Lemma first_cmeth : cmeth ak4 0 = req_method gq.
Proof. vm_compute. reflexivity. Qed.

(** The two ends' tables coincide - proved, not assumed. *)
Lemma first_dirq_same cx g : first_qrd cx g = cl_writes cx g ak4.
Proof. reflexivity. Qed.

Lemma first_dirr_same : cl_takes_full ak4 l_first = srv_writes_full as4 [HFDuplexEx.ok3].
Proof. vm_compute. reflexivity. Qed.

Lemma first_hq_bw cx g :
  XOneH1B.bw (XOneH1B.hq (first_xf cx g)) = [(sq0, Some 0, XOneH1B.HQ (qvf cx g gq))].
Proof. cbn [XOneH1B.hq XOneH1B.bw first_xf]. unfold cl_writes. vm_compute. reflexivity. Qed.

Lemma first_hr_bw :
  forall cx g, XOneH1B.bw (XOneH1B.hr (first_xf cx g)) =
    [(sp200, Some 0, rsp_hv_known (req_method gq) HFDuplexEx.ok3_r false)].
Proof. intros cx g. cbn [XOneH1B.hr XOneH1B.bw first_xf]. vm_compute. reflexivity. Qed.

Lemma first_tabs :
  cl_cq ak4 = [(0, XOne.Ended)] /\ cl_cr ak4 = [(0, XOne.Ended)] /\
  srv_sq as4 = [(0, XOne.Ended)] /\ srv_sr as4 = [(0, XOne.Ended)].
Proof. repeat split. Qed.

Lemma first_keys cx g : XOne.wkeys (XOne.rqs (XOneH1B.xone (first_xf cx g))) = [0].
Proof. cbn [XOneH1B.xone XOne.rqs]. vm_compute. reflexivity. Qed.

Lemma first_dirq_normal cx g : HSXNormal.NormalDir (XOneH1B.hq (first_xf cx g)).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [cbn [XOneH1B.hq first_xf XOneH1B.br XOneH1B.bw]; exact (first_dirq_same cx g)|].
  rewrite (first_hq_bw cx g). cbn [map XOneH1B.bsp fst snd].
  apply NoDup_cons; [intros []|apply NoDup_nil].
Qed.

Lemma first_dirr_normal cx g : HSXNormal.NormalDir (XOneH1B.hr (first_xf cx g)).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [cbn [XOneH1B.hr first_xf XOneH1B.br XOneH1B.bw]; exact first_dirr_same|].
  rewrite (first_hr_bw cx g). cbn [map XOneH1B.bsp fst snd].
  apply NoDup_cons; [intros []|apply NoDup_nil].
Qed.

Theorem first_xf_wf cx g : XOneH1B.HWF (first_xf cx g).
Proof.
  split; [|split].
  - apply (xobs_wf_crit _ 1 1); vm_compute; reflexivity.
  - split; [|split].
    + apply seq_one. vm_compute. lia.
    + apply seq_one. vm_compute. lia.
    + intros p E. vm_compute in E. discriminate E.
  - split; [|split].
    + apply seq_one. vm_compute. lia.
    + apply seq_one. vm_compute. lia.
    + intros p E. vm_compute in E. discriminate E.
Qed.

Lemma first_keys_r cx g : XOne.wkeys (XOne.rsp (XOneH1B.xone (first_xf cx g))) = [0].
Proof. cbn [XOneH1B.xone XOne.rsp]. vm_compute. reflexivity. Qed.

(** ** HS630: this real execution's records satisfy [NormalObs]

    Every component is read off [ak4] and [as4] by the projection
    functions; the only premise left is [HSOne.TargetDet], which says
    the request's target identity is determined - the same premise
    [HSXNormal.one_obs_normal] carries. *)
Theorem first_xf_normal cx g : HSOne.TargetDet cx gq -> HSXNormal.NormalObs (first_xf cx g).
Proof.
  intros TD.
  assert (Qf : XOneH1B.hfull (XOneH1B.HQ (qvf cx g gq))).
  { apply hq_full. unfold qvf. apply HSQview.qv_full. exact TD. }
  assert (Rf : XOneH1B.hfull (rsp_hv_known (req_method gq) HFDuplexEx.ok3_r false)).
  { apply rsp_hv_known_full. vm_compute. discriminate. }
  destruct first_tabs as (Tcq & Tcr & Tsq & Tsr).
  unfold HSXNormal.NormalObs. cbv zeta. rewrite (first_keys cx g).
  split; [exact (first_dirq_normal cx g)|].
  split; [exact (first_dirr_normal cx g)|].
  split; [reflexivity|]. split; [discriminate|]. split; [discriminate|].
  split; [rewrite (first_keys_r cx g); intros k Ik; exact Ik|].
  split.
  { intros j1 j2 x1 x2 k E1 E2 _ _. rewrite (first_hr_bw cx g) in E1, E2.
    destruct j1 as [|j1]; [|destruct j1; discriminate E1].
    destruct j2 as [|j2]; [reflexivity|destruct j2; discriminate E2]. }
  cbn [XOneH1B.hcq XOneH1B.hcr XOneH1B.hsq XOneH1B.hsr first_xf].
  rewrite Tcq, Tcr, Tsq, Tsr.
  split; [intros p [<-|[]]; reflexivity|].
  split; [intros p [<-|[]]; reflexivity|].
  split; [intros p [<-|[]]; reflexivity|].
  split; [intros p [<-|[]]; reflexivity|].
  split; [intros k [<-|[]]; exists XOne.Ended; reflexivity|].
  split; [intros k [<-|[]]; exists XOne.Ended; reflexivity|].
  split; [intros k [<-|[]]; exists XOne.Ended; reflexivity|].
  split; [intros k [<-|[]]; exists XOne.Ended; reflexivity|].
  split.
  { intros k s E. destruct k as [|k]; [left; reflexivity|].
    cbn [XOne.lookup] in E. destruct k; discriminate E. }
  split.
  { intros k [<-|[]]. rewrite (first_hr_bw cx g).
    exists (sp200, Some 0, rsp_hv_known (req_method gq) HFDuplexEx.ok3_r false).
    split; [left; reflexivity|]. split; [reflexivity|vm_compute; reflexivity]. }
  split; [rewrite (first_hq_bw cx g); intros x [<-|[]]; exact Qf|].
  split; [rewrite (first_hr_bw cx g); intros x [<-|[]]; exact Rf|].
  rewrite (first_hr_bw cx g). intros x [<-|[]]. apply rsp_hv_known_meth.
Qed.

(** The third layer of HS-F261, for this one execution: a real HF run
    whose records the candidate judges safe. *)
Theorem first_xf_safe cx g : HSOne.TargetDet cx gq -> XOneH1B.HSafe (first_xf cx g).
Proof. intros TD. exact (HSXNormal.normal_safe _ (first_xf_wf cx g) (first_xf_normal cx g TD)). Qed.

Theorem first_xf_not_viol cx g : HSOne.TargetDet cx gq -> ~ XOneH1B.HViol (first_xf cx g).
Proof. intros TD. exact (HSXNormal.normal_not_viol _ (first_xf_normal cx g TD)). Qed.

Theorem first_xf_not_gap cx g : HSOne.TargetDet cx gq -> ~ XOneH1B.HGap (first_xf cx g).
Proof.
  intros TD (_ & _ & Nh). destruct (first_xf_safe cx g TD) as (_ & _ & Hc). exact (Nh Hc).
Qed.
