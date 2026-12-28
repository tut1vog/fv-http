(** * HS632: the pipelined pair as one unified observation

    HS630 carried a single exchange of a real HF run into
    [XOneH1B.hobs] and proved the records satisfy
    [HSXNormal.NormalObs].  One exchange cannot tell apart the orders
    that matter for smuggling: with one request and one response there
    is nothing for a response to be attached to by mistake.  This file
    takes the smallest run where that is possible - the client
    pipelines two GETs before either answer, the server reads both,
    answers both, and the client files both - and carries it through
    the same projection.

    The HF run is [HFMultiEx.two_done]'s, relabelled as a
    [SORead.STRun] so the client's own read labels are available
    ([two_run]); the observation is read off the two end states by the
    functions of [HSXObs] and [HSXViews] alone.  As in HS630 the two
    directions are computed from the two ends separately and proved
    equal ([two_dirq_same], [two_dirr_same]); here that equality is the
    statement that the second response's interval is the one the client
    filed under the second request, which is exactly what a smuggling
    witness has to break.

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
  HSEnd HSGap HSDomains HSEvent HSLayers HSShould HSBoth HSAfter HSPrefix HSResolve HSDomRun HSNeeded HSStatus HSFinal HSLow HSRegress HSLayout HSSeam HSCond HSPre HSSides HSNoViol HSConverge HSXObs HSXViews HSXHead HSXLife HSXNormal HSXFirst.
From FvHttp Require RHccI XOne XOneView XOneDec XOneH1B.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Local Notation xrow := (span * option nat * XOneH1B.hv)%type.
Local Notation ok3 := HFDuplexEx.ok3.
Local Notation ok3_r := HFDuplexEx.ok3_r.

(** ** The run: two exchanges, pipelined, both ends done with both

    The steps are [HFMultiEx.two_done]'s, carried by [SORead.ST_step]
    so that the client's two reads are labelled: the first response is
    read at [0 .. length ok3] and filed under request 0, the second at
    [length ok3 .. 2 * length ok3] and filed under request 1. *)

Definition jn (n : nat) : list jev := repeat JNone n.

Definition l_two : list jev :=
  jn 12 ++ [JRec 0 0 (length ok3); JRec 1 (length ok3) (length ok3 + length ok3)].

Theorem two_run : STRun cl2 origin2 l_two (two_k, two_s).
Proof.
  assert (V : ReqOctets strict gu gq false)
    by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (Rq : forall z, Req lenient_req (gu ++ z) gq z false)
    by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ V) z)).
  assert (G : MayGoOn false gq false) by (split; [reflexivity|exact (kept_req _ _ _ (Rq []))]).
  assert (U : RspOctets rstrict (B "GET") ok3 ok3_r CKeep) by exact HSXViews.after_ok3_octets.
  assert (Wr : Replied (Took gq) [ok3_r] ok3 CKeep)
    by (exists false; apply W_final; [exact U|reflexivity|discriminate]).
  assert (Cs : forall z, ClientSays RoleUA EOpen (B "GET") (ok3 ++ z) (CRead ok3_r z CKeep)).
  { intros z. apply CS_read.
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) z)). }
  assert (C0 : forall a : bytes, Begins [] a) by (intros a; exists a; reflexivity).
  assert (Cr : forall a : bytes, Begins a a) by (intros a; exists []; symmetry; apply app_nil_r).
  set (k1 := mkCconn [] [] EOpen [gq] [gq] [] [] gu MSend).
  set (k2 := mkCconn [] [] EOpen [gq] [gq] [] gu [] MSend).
  set (k3 := mkCconn [] [] EOpen [gq; gq] [gq; gq] [] gu gu MSend).
  set (k4 := mkCconn [] [] EOpen [gq; gq] [gq; gq] [] (gu ++ gu) [] MSend).
  set (s1 := mkSconn (gu ++ gu) (gu ++ gu) EOpen [] Reading false 0 [] [] [] WOpen []).
  set (s2 := mkSconn (gu ++ gu) gu EOpen [Took gq] Reading false 0 [] [] [] WOpen []).
  set (s3 := mkSconn (gu ++ gu) [] EOpen [Took gq; Took gq] Reading false 0 [] [] [] WOpen []).
  set (s4 := mkSconn (gu ++ gu) [] EOpen [Took gq; Took gq] Reading false 1 [[ok3_r]] [] ok3 WOpen []).
  set (s5 := mkSconn (gu ++ gu) [] EOpen [Took gq; Took gq] Reading false 1 [[ok3_r]] ok3 [] WOpen []).
  set (s6 := mkSconn (gu ++ gu) [] EOpen [Took gq; Took gq] Reading false 2 [[ok3_r]; [ok3_r]] ok3 ok3 WOpen []).
  set (k5 := mkCconn (ok3 ++ ok3) (ok3 ++ ok3) EOpen [gq; gq] [gq; gq] [] (gu ++ gu) [] MSend).
  set (k6 := mkCconn (ok3 ++ ok3) ok3 EOpen [gq; gq] [gq] [(0, ok3_r)] (gu ++ gu) [] MSend).
  assert (T1 : STRun cl2 origin2 (jn 1) (k1, sfresh)).
  { exact (ST_step cl2 origin2 [] (cfresh, sfresh) (k1, sfresh) (ST_here _ _)
             (J_client cl2 origin2 cfresh k1 sfresh
                (K_start cl2 cfresh gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T2 : STRun cl2 origin2 (jn 2) (k2, sfresh)).
  { exact (ST_step cl2 origin2 (jn 1) (k1, sfresh) (k2, sfresh) T1
             (J_client cl2 origin2 k1 k2 sfresh
                (K_write cl2 k1 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T3 : STRun cl2 origin2 (jn 3) (k3, sfresh)).
  { exact (ST_step cl2 origin2 (jn 2) (k2, sfresh) (k3, sfresh) T2
             (J_client cl2 origin2 k2 k3 sfresh
                (K_start cl2 k2 gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(discriminate))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T4 : STRun cl2 origin2 (jn 4) (k4, sfresh)).
  { exact (ST_step cl2 origin2 (jn 3) (k3, sfresh) (k4, sfresh) T3
             (J_client cl2 origin2 k3 k4 sfresh
                (K_write cl2 k3 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T5 : STRun cl2 origin2 (jn 5) (k4, s1)).
  { exact (ST_step cl2 origin2 (jn 4) (k4, sfresh) (k4, s1) T4
             (J_server cl2 origin2 k4 sfresh s1
                (W_arrive origin2 sfresh (gu ++ gu) eq_refl ltac:(discriminate))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T6 : STRun cl2 origin2 (jn 6) (k4, s2)).
  { refine (ST_step cl2 origin2 (jn 5) (k4, s1) (k4, s2) T5
             (J_server cl2 origin2 k4 s1 s2
                (W_take origin2 s1 (Took gq) Reading gu false eq_refl
                   (R1_take _ _ _ _ _ _ _ _ (Rq gu) (or_intror (conj eq_refl G))) _)
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
    apply E_took; [intros N; destruct (N (proj2 G))|discriminate]. }
  assert (T7 : STRun cl2 origin2 (jn 7) (k4, s3)).
  { pose proof (Rq []) as R0. rewrite app_nil_r in R0.
    refine (ST_step cl2 origin2 (jn 6) (k4, s2) (k4, s3) T6
             (J_server cl2 origin2 k4 s2 s3
                (W_take origin2 s2 (Took gq) Reading [] false eq_refl
                   (R1_take _ _ _ _ _ _ _ _ R0 (or_intror (conj eq_refl G))) _)
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
    apply E_took; [intros N; destruct (N (proj2 G))|discriminate]. }
  assert (T8 : STRun cl2 origin2 (jn 8) (k4, s4)).
  { refine (ST_step cl2 origin2 (jn 7) (k4, s3) (k4, s4) T7
             (J_server cl2 origin2 k4 s3 s4
                (W_answer origin2 s3 (Took gq) [ok3_r] ok3 CKeep false eq_refl eq_refl eq_refl Wr
                   ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate)
                   (fun X => ltac:(discriminate X)))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
    intros _ E. discriminate E. }
  assert (T9 : STRun cl2 origin2 (jn 9) (k4, s5)).
  { exact (ST_step cl2 origin2 (jn 8) (k4, s4) (k4, s5) T8
             (J_server cl2 origin2 k4 s4 s5
                (W_write origin2 s4 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T10 : STRun cl2 origin2 (jn 10) (k4, s6)).
  { refine (ST_step cl2 origin2 (jn 9) (k4, s5) (k4, s6) T9
             (J_server cl2 origin2 k4 s5 s6
                (W_answer origin2 s5 (Took gq) [ok3_r] ok3 CKeep false eq_refl eq_refl eq_refl Wr
                   ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate)
                   (fun X => ltac:(discriminate X)))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
    intros _ E. discriminate E. }
  assert (T11 : STRun cl2 origin2 (jn 11) (k4, two_s)).
  { exact (ST_step cl2 origin2 (jn 10) (k4, s6) (k4, two_s) T10
             (J_server cl2 origin2 k4 s6 two_s
                (W_write origin2 s6 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T12 : STRun cl2 origin2 (jn 12) (k5, two_s)).
  { exact (ST_step cl2 origin2 (jn 11) (k4, two_s) (k5, two_s) T11
             (J_client cl2 origin2 k4 k5 two_s
                (K_arrive cl2 k4 (ok3 ++ ok3) eq_refl ltac:(discriminate))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T13 : STRun cl2 origin2 (jn 12 ++ [JRec 0 0 (length ok3)]) (k6, two_s)).
  { exact (ST_step cl2 origin2 (jn 12) (k5, two_s) (k6, two_s) T12
             (J_client cl2 origin2 k5 k6 two_s
                (K_final cl2 k5 gq [gq] ok3_r ok3 CKeep (or_introl eq_refl) eq_refl (Cs ok3) eq_refl)
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  pose proof (Cs []) as C1. rewrite app_nil_r in C1.
  exact (ST_step cl2 origin2 (jn 12 ++ [JRec 0 0 (length ok3)]) (k6, two_s) (two_k, two_s) T13
           (J_client cl2 origin2 k6 two_k two_s
              (K_final cl2 k6 gq [] ok3_r [] CKeep (or_introl eq_refl) eq_refl C1 eq_refl)
              (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
Qed.

(** ** The observation, read off the two ends separately

    Same shape as [HSXFirst.first_xf]: the request writes come from the
    client's [c_out], the request reads from the server's own log, the
    response writes from the server's [s_said], the response takes from
    the client's [c_got] and the run's labels. *)

Definition sp200b : span := (length ok3, length ok3 + length ok3).

Definition two_qrd (cx : HFTargetUri.inbound) (g : request -> nat) : list xrow :=
  qrows (qspan two_k) 0 (took_prefix (s_log two_s)) (fun q => XOneH1B.HQ (qvf cx g q)).

Definition two_xf (cx : HFTargetUri.inbound) (g : request -> nat) : XOneH1B.hobs :=
  XOneH1B.HObs
    (XOneH1B.BDir (cl_writes cx g two_k) (two_qrd cx g) None true true)
    (XOneH1B.BDir (srv_writes_full two_s [ok3; ok3]) (cl_takes_full two_k l_two) None true true)
    [] (cl_cq two_k) (cl_cr two_k) (srv_sq two_s) (srv_sr two_s) XOne.FromHF XOne.FromHF false.

(** The texts the span layout needs are the bytes the server wrote. *)
Lemma two_out : s_out two_s = concat [ok3; ok3].
Proof. cbn [concat]. rewrite app_nil_r. reflexivity. Qed.

Lemma two_said : s_said two_s = [[ok3_r]; [ok3_r]].
Proof. reflexivity. Qed.

Lemma two_cmeth : cmeth two_k 0 = req_method gq /\ cmeth two_k 1 = req_method gq.
Proof. split; vm_compute; reflexivity. Qed.

(** The two ends' tables coincide - proved, not assumed.  For the
    response direction this is the statement a smuggling witness has to
    break: the interval the client filed under request 1 is the one the
    server wrote for its own second exchange. *)
Lemma two_dirq_same cx g : two_qrd cx g = cl_writes cx g two_k.
Proof. reflexivity. Qed.

Lemma two_dirr_same : cl_takes_full two_k l_two = srv_writes_full two_s [ok3; ok3].
Proof. vm_compute. reflexivity. Qed.

Lemma two_hq_bw cx g :
  XOneH1B.bw (XOneH1B.hq (two_xf cx g)) =
    [(HSAfter.sq0, Some 0, XOneH1B.HQ (qvf cx g gq)); (HSAfter.sq1, Some 1, XOneH1B.HQ (qvf cx g gq))].
Proof. cbn [XOneH1B.hq XOneH1B.bw two_xf]. unfold cl_writes. vm_compute. reflexivity. Qed.

Lemma two_hr_bw cx g :
  XOneH1B.bw (XOneH1B.hr (two_xf cx g)) =
    [(HSAfter.sp200, Some 0, rsp_hv_known (req_method gq) ok3_r false);
     (sp200b, Some 1, rsp_hv_known (req_method gq) ok3_r false)].
Proof. cbn [XOneH1B.hr XOneH1B.bw two_xf]. vm_compute. reflexivity. Qed.

Lemma two_tabs :
  cl_cq two_k = [(0, XOne.Ended); (1, XOne.Ended)] /\ cl_cr two_k = [(0, XOne.Ended); (1, XOne.Ended)] /\
  srv_sq two_s = [(0, XOne.Ended); (1, XOne.Ended)] /\ srv_sr two_s = [(0, XOne.Ended); (1, XOne.Ended)].
Proof. repeat split. Qed.

Lemma two_keys cx g : XOne.wkeys (XOne.rqs (XOneH1B.xone (two_xf cx g))) = [0; 1].
Proof. cbn [XOneH1B.xone XOne.rqs]. vm_compute. reflexivity. Qed.

Lemma two_keys_r cx g : XOne.wkeys (XOne.rsp (XOneH1B.xone (two_xf cx g))) = [0; 1].
Proof. cbn [XOneH1B.xone XOne.rsp]. vm_compute. reflexivity. Qed.

Lemma two_dirq_normal cx g : HSXNormal.NormalDir (XOneH1B.hq (two_xf cx g)).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [cbn [XOneH1B.hq two_xf XOneH1B.br XOneH1B.bw]; exact (two_dirq_same cx g)|].
  rewrite (two_hq_bw cx g). cbn [map XOneH1B.bsp fst snd].
  apply NoDup_cons; [intros [E|[]]; exact (HSAfter.sq_neq (eq_sym E))|].
  apply NoDup_cons; [intros []|apply NoDup_nil].
Qed.

Lemma two_dirr_normal cx g : HSXNormal.NormalDir (XOneH1B.hr (two_xf cx g)).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [cbn [XOneH1B.hr two_xf XOneH1B.br XOneH1B.bw]; exact two_dirr_same|].
  rewrite (two_hr_bw cx g). cbn [map XOneH1B.bsp fst snd].
  apply NoDup_cons; [intros [E|[]]; vm_compute in E; discriminate E|].
  apply NoDup_cons; [intros []|apply NoDup_nil].
Qed.

Lemma two_sp_q cx g : map XOneH1B.bsp (cl_writes cx g two_k) = [HSAfter.sq0; HSAfter.sq1].
Proof. vm_compute. reflexivity. Qed.

Lemma two_sp_qr cx g : map XOneH1B.bsp (two_qrd cx g) = [HSAfter.sq0; HSAfter.sq1].
Proof. vm_compute. reflexivity. Qed.

Lemma two_sp_r : map XOneH1B.bsp (srv_writes_full two_s [ok3; ok3]) = [HSAfter.sp200; sp200b].
Proof. vm_compute. reflexivity. Qed.

Lemma two_sp_rr : map XOneH1B.bsp (cl_takes_full two_k l_two) = [HSAfter.sp200; sp200b].
Proof. vm_compute. reflexivity. Qed.

Local Ltac seqgo :=
  match goal with
  | |- XOneH1B.Seq ?l => let v := eval vm_compute in l in change (XOneH1B.Seq v)
  | |- RHccI.Seq ?l => let v := eval vm_compute in l in change (RHccI.Seq v)
  end; apply HSAfter.seq_two; vm_compute; lia.

Theorem two_xf_wf cx g : XOneH1B.HWF (two_xf cx g).
Proof.
  split; [|split].
  - apply (xobs_wf_crit _ 2 2); vm_compute; reflexivity.
  - split; [|split].
    + seqgo.
    + seqgo.
    + intros p E. vm_compute in E. discriminate E.
  - split; [|split].
    + seqgo.
    + seqgo.
    + intros p E. vm_compute in E. discriminate E.
Qed.

(** ** HS632: the pipelined run's records satisfy [NormalObs]

    As in HS630 the only premise is [HSOne.TargetDet] for the request
    the client sent twice; everything else is read off [two_k] and
    [two_s].  With two exchanges the clause [Konce] - at most one
    response write per key - and the two-element state tables are no
    longer vacuous. *)
Theorem two_xf_normal cx g : HSOne.TargetDet cx gq -> HSXNormal.NormalObs (two_xf cx g).
Proof.
  intros TD.
  assert (Qf : XOneH1B.hfull (XOneH1B.HQ (qvf cx g gq))).
  { apply hq_full. unfold qvf. apply HSQview.qv_full. exact TD. }
  assert (Rf : XOneH1B.hfull (rsp_hv_known (req_method gq) ok3_r false)).
  { apply rsp_hv_known_full. vm_compute. discriminate. }
  destruct two_tabs as (Tcq & Tcr & Tsq & Tsr).
  unfold HSXNormal.NormalObs. cbv zeta. rewrite (two_keys cx g).
  split; [exact (two_dirq_normal cx g)|].
  split; [exact (two_dirr_normal cx g)|].
  split; [reflexivity|]. split; [discriminate|]. split; [discriminate|].
  split; [rewrite (two_keys_r cx g); intros k Ik; exact Ik|].
  split.
  { intros j1 j2 x1 x2 k E1 E2 K1 K2. rewrite (two_hr_bw cx g) in E1, E2.
    destruct j1 as [|[|j1]]; [| |cbn [nth_error] in E1; destruct j1; discriminate E1].
    - destruct j2 as [|[|j2]]; [reflexivity| |cbn [nth_error] in E2; destruct j2; discriminate E2].
      cbn [nth_error] in E1, E2. injection E1 as <-. injection E2 as <-.
      cbn [XOneH1B.bkey fst snd] in K1, K2. rewrite <- K1 in K2. discriminate K2.
    - destruct j2 as [|[|j2]]; [|reflexivity|cbn [nth_error] in E2; destruct j2; discriminate E2].
      cbn [nth_error] in E1, E2. injection E1 as <-. injection E2 as <-.
      cbn [XOneH1B.bkey fst snd] in K1, K2. rewrite <- K1 in K2. discriminate K2. }
  cbn [XOneH1B.hcq XOneH1B.hcr XOneH1B.hsq XOneH1B.hsr two_xf].
  rewrite Tcq, Tcr, Tsq, Tsr.
  split; [intros p [<-|[<-|[]]]; reflexivity|].
  split; [intros p [<-|[<-|[]]]; reflexivity|].
  split; [intros p [<-|[<-|[]]]; reflexivity|].
  split; [intros p [<-|[<-|[]]]; reflexivity|].
  split; [intros k [<-|[<-|[]]]; exists XOne.Ended; reflexivity|].
  split; [intros k [<-|[<-|[]]]; exists XOne.Ended; reflexivity|].
  split; [intros k [<-|[<-|[]]]; exists XOne.Ended; reflexivity|].
  split; [intros k [<-|[<-|[]]]; exists XOne.Ended; reflexivity|].
  split.
  { intros k s E. destruct k as [|[|k]]; [left; reflexivity|right; left; reflexivity|].
    cbn [XOne.lookup] in E. destruct k; discriminate E. }
  split.
  { intros k [<-|[<-|[]]]; rewrite (two_hr_bw cx g).
    - exists (HSAfter.sp200, Some 0, rsp_hv_known (req_method gq) ok3_r false).
      split; [left; reflexivity|]. split; [reflexivity|vm_compute; reflexivity].
    - exists (sp200b, Some 1, rsp_hv_known (req_method gq) ok3_r false).
      split; [right; left; reflexivity|]. split; [reflexivity|vm_compute; reflexivity]. }
  split; [rewrite (two_hq_bw cx g); intros x [<-|[<-|[]]]; exact Qf|].
  split; [rewrite (two_hr_bw cx g); intros x [<-|[<-|[]]]; exact Rf|].
  rewrite (two_hr_bw cx g). intros x [<-|[<-|[]]]; apply rsp_hv_known_meth.
Qed.

(** The second instance of the third layer of HS-F261, and the first
    where the response order could have been wrong. *)
Theorem two_xf_safe cx g : HSOne.TargetDet cx gq -> XOneH1B.HSafe (two_xf cx g).
Proof. intros TD. exact (HSXNormal.normal_safe _ (two_xf_wf cx g) (two_xf_normal cx g TD)). Qed.

Theorem two_xf_not_viol cx g : HSOne.TargetDet cx gq -> ~ XOneH1B.HViol (two_xf cx g).
Proof. intros TD. exact (HSXNormal.normal_not_viol _ (two_xf_normal cx g TD)). Qed.

Theorem two_xf_not_gap cx g : HSOne.TargetDet cx gq -> ~ XOneH1B.HGap (two_xf cx g).
Proof.
  intros TD (_ & _ & Nh). destruct (two_xf_safe cx g TD) as (_ & _ & Hc). exact (Nh Hc).
Qed.

(** ** The request intervals are the server's own read intervals

    The same instantiation HS-F265 asked for in HS630, here with two
    takes: [two_srv_reads] says every row of [two_qrd] records one of
    the server's own reads, so the second request's interval is where
    the server's reader landed for its second take, not a span cut out
    of the client's output alone. *)
Theorem two_jrun : JRun cl2 origin2 jfresh (two_k, two_s).
Proof. exact (steady_run _ _ _ (strun_steady _ _ _ _ two_run)). Qed.

Theorem two_srv_reads cx g :
  SrvReadRows origin2 two_s (fun q => XOneH1B.HQ (qvf cx g q)) (two_qrd cx g).
Proof. exact (srv_reads_of_run cx g cl2 origin2 two_k two_s two_jrun). Qed.

Corollary two_read_spans (cx : HFTargetUri.inbound) (g : request -> nat) :
  (exists q, nth_error (s_log two_s) 0 = Some (Took q) /\
     ReadSpan origin2 two_s 0 (fst HSAfter.sq0) (snd HSAfter.sq0)) /\
  (exists q, nth_error (s_log two_s) 1 = Some (Took q) /\
     ReadSpan origin2 two_s 1 (fst HSAfter.sq1) (snd HSAfter.sq1)).
Proof.
  destruct (two_srv_reads cx g) as (_ & H). split.
  - destruct (H 0 (HSAfter.sq0, Some 0, XOneH1B.HQ (qvf cx g gq)) ltac:(vm_compute; reflexivity))
      as (q & E & _ & Rs).
    exists q. split; [exact E|exact Rs].
  - destruct (H 1 (HSAfter.sq1, Some 1, XOneH1B.HQ (qvf cx g gq)) ltac:(vm_compute; reflexivity))
      as (q & E & _ & Rs).
    exists q. split; [exact E|exact Rs].
Qed.

(** Nothing is left unread or unwritten at either end, and each side's
    octets are the other's: the execution fact behind the completeness
    flags the observation declares (HS-F266). *)
Theorem two_buffers :
  c_in two_k = [] /\ c_left two_k = [] /\ s_in two_s = [] /\ s_left two_s = [] /\
  s_done two_s = length (s_said two_s) /\ c_all two_k = s_out two_s /\ s_all two_s = c_out two_k /\
  c_wait two_k = [] /\ length (c_got two_k) = length (c_sent two_k).
Proof. repeat split. Qed.
