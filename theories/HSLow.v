(** * HS-V-C, HS566-HS570 (file HSLow): a low final status, then the connection's own 408

    The HF line's answer to HS-F235 gave runs of [HSBoth.DomBoth] whose
    final response has a status outside 200-599 ([HSStatus.below],
    [HSStatus.above]).  Those runs stop there, and the status range only
    matters to HCC v1 inside the exception for the connection's own 408,
    so they do not by themselves make the judgment go wrong.

    This file puts the two together: the same first exchange, then the
    server's own 408, the whole of [HSDomRun.after_path] with the first
    response taken as a parameter.  [low_dom_both] is the run, and
    [low42_dom_both] is it with the status 042 response of
    [HSStatus.below].

    The states are [HSAfter]'s with the first response's bytes and value
    as parameters; the path is [HSDomRun.after_path]'s proof with the two
    places that computed the 200's parse and its being final replaced by
    this section's hypotheses. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSShould HSBoth HSAfter HSPrefix HSDomRun HSNeeded HSStatus.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Section Low.
Variables (T : bytes) (R : response).
Hypothesis RE : resp_exec rstrict false 200 (B "GET") T = Ok (R, CKeep) [].
Hypothesis RF : interim (rsp_status R) = false.
Hypothesis R1 : rsp_status R <> 101.
Hypothesis RC : says_close (rsp_fields R) = false.
Hypothesis TN : T <> [].

(** ** The states, [HSAfter]'s with the response as a parameter *)

Definition bk1 : cconn := mkCconn [] [] EOpen [gq] [gq] [] [] gu MSend.
Definition bk2 : cconn := mkCconn [] [] EOpen [gq] [gq] [] gu [] MSend.
Definition bk3 : cconn := mkCconn T T EOpen [gq] [gq] [] gu [] MSend.
Definition bk4 : cconn := mkCconn T [] EOpen [gq] [] [(0, R)] gu [] MSend.
Definition bk5 : cconn := mkCconn T [] EOpen [gq; gq] [gq] [(0, R)] gu gu MSend.
Definition bk6 : cconn := mkCconn T [] EOpen [gq; gq] [gq] [(0, R)] (gu ++ gu) [] MSend.
Definition bk7 : cconn :=
  mkCconn (T ++ HFMultiEx.t408) HFMultiEx.t408 EOpen [gq; gq] [gq] [(0, R)] (gu ++ gu) [] MSend.
Definition bk8 : cconn :=
  mkCconn (T ++ HFMultiEx.t408) [] EOpen [gq; gq] [] [(0, R); (1, HFMultiEx.r408)] (gu ++ gu) [] MClosed.

Definition bs1 : sconn := mkSconn gu gu EOpen [] Reading false 0 [] [] [] WOpen [].
Definition bs2 : sconn := mkSconn gu [] EOpen [Took gq] Reading false 0 [] [] [] WOpen [].
Definition bs3 : sconn := mkSconn gu [] EOpen [Took gq] Reading false 1 [[R]] [] T WOpen [].
Definition bs4 : sconn := mkSconn gu [] EOpen [Took gq] Reading false 1 [[R]] T [] WOpen [].
Definition bs5 (m : bytes) : sconn :=
  mkSconn gu [] EOpen [Took gq; Idled m] Halted true 1 [[R]] T [] WOpen [].
Definition bs6 (m : bytes) : sconn :=
  mkSconn gu [] EOpen [Took gq; Idled m] Halted true 2 [[R]; [HFMultiEx.r408]] T HFMultiEx.t408 WLast [].
Definition bs7 (m : bytes) : sconn :=
  mkSconn gu [] EOpen [Took gq; Idled m] Halted true 2 [[R]; [HFMultiEx.r408]] (T ++ HFMultiEx.t408) [] WLast [].

Definition ss_low (m : bytes) : list sconn :=
  [bs7 m; bs6 m; bs5 m; bs4; bs3; bs2; bs1; sfresh].

(** ** The path *)

Theorem low_path_m (m : bytes) (Am : AnswersFor [] m) :
  JPathG AnyStep RefusalStep cl2 origin_idle (bk8, bs7 m) (ss_low m).
Proof.
  assert (V : ReqOctets strict gu gq false)
    by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (Rq : forall z, Req lenient_req (gu ++ z) gq z false)
    by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ V) z)).
  assert (G : MayGoOn false gq false) by (split; [reflexivity|exact (kept_req _ _ _ (Rq []))]).
  assert (U : RspOctets rstrict (B "GET") T R CKeep).
  { pose proof (resp_exec_sound rstrict false 200 (B "GET") T R [] CKeep RE) as X.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) X) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. }
  assert (Wr : Replied (Took gq) [R] T CKeep)
    by (exists false; apply W_final; [exact U|exact RF|intros X; destruct (R1 X)]).
  assert (Fi : is_final gq R = true) by (apply final_interim; [exact RF|intros X; destruct (R1 X)]).
  assert (U8 : RspOctets rstrict (B "GET") HFMultiEx.t408 HFMultiEx.r408 CClose).
  { pose proof (resp_exec_sound rstrict false 200 (B "GET") HFMultiEx.t408 HFMultiEx.r408 [] CClose ltac:(vm_compute; reflexivity)) as X8.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) X8) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. }
  assert (Wr8 : Replied (Idled m) [HFMultiEx.r408] HFMultiEx.t408 CClose).
  { exists HFMultiEx.r408, false. split; [reflexivity|]. split; [reflexivity|].
    apply bare_refusal. cbn [In]. tauto. }
  assert (Cs : forall z, ClientSays RoleUA EOpen (B "GET") (T ++ z) (CRead R z CKeep)).
  { intros z. apply CS_read.
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) z)). }
  assert (Cs8 : ClientSays RoleUA EOpen (B "GET") HFMultiEx.t408 (CRead HFMultiEx.r408 [] CClose)).
  { apply CS_read. rewrite <- (app_nil_r HFMultiEx.t408).
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U8 false) [])). }
  assert (C0 : forall a, Begins ([] : bytes) a) by (intros a; exists a; reflexivity).
  assert (Cr : forall a : bytes, Begins a a) by (intros a; exists []; symmetry; apply app_nil_r).
  assert (Cg : Begins gu (gu ++ gu)) by (exists gu; reflexivity).
  (* the first exchange *)
  assert (P1 : JPathG AnyStep RefusalStep cl2 origin_idle (bk1, sfresh) [sfresh]).
  { exact (JG_client AnyStep RefusalStep cl2 origin_idle cfresh bk1 sfresh [sfresh]
             (JG_here AnyStep RefusalStep cl2 origin_idle)
             (K_start cl2 cfresh gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity))
             (C0 _) (fin_same _ _ _ _) I). }
  assert (P2 : JPathG AnyStep RefusalStep cl2 origin_idle (bk2, sfresh) [sfresh]).
  { exact (JG_client AnyStep RefusalStep cl2 origin_idle bk1 bk2 sfresh [sfresh] P1
             (K_write cl2 bk1 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
             (C0 _) (fin_same _ _ _ _) I). }
  assert (P3 : JPathG AnyStep RefusalStep cl2 origin_idle (bk2, bs1) [bs1; sfresh]).
  { exact (JG_server AnyStep RefusalStep cl2 origin_idle bk2 sfresh bs1 [sfresh] P2
             (W_arrive origin_idle sfresh gu eq_refl ltac:(discriminate))
             (Cr _) (fin_same _ _ _ _) (proj1 (refusal_quiet origin_idle sfresh bs1 eq_refl))). }
  assert (P4 : JPathG AnyStep RefusalStep cl2 origin_idle (bk2, bs2) [bs2; bs1; sfresh]).
  { pose proof (Rq []) as R0. rewrite app_nil_r in R0.
    refine (JG_server AnyStep RefusalStep cl2 origin_idle bk2 bs1 bs2 [bs1; sfresh] P3
             (W_take origin_idle bs1 (Took gq) Reading [] false eq_refl
                (R1_take _ _ _ _ _ _ _ _ R0 (or_intror (conj eq_refl G))) _)
             (Cr _) (fin_same _ _ _ _) (refusal_took origin_idle bs1 bs2 gq eq_refl)).
    apply E_took; [intros N; destruct (N (proj2 G))|discriminate]. }
  assert (P5 : JPathG AnyStep RefusalStep cl2 origin_idle (bk2, bs3) [bs3; bs2; bs1; sfresh]).
  { refine (JG_server AnyStep RefusalStep cl2 origin_idle bk2 bs2 bs3 [bs2; bs1; sfresh] P4
             (W_answer origin_idle bs2 (Took gq) [R] T CKeep false eq_refl eq_refl eq_refl Wr
                ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate)
                (fun X => ltac:(discriminate X)))
             (Cr _) (fin_same _ _ _ _) (proj1 (refusal_quiet origin_idle bs2 bs3 eq_refl))).
    intros _ E. discriminate E. }
  assert (P6 : JPathG AnyStep RefusalStep cl2 origin_idle (bk2, bs4) [bs4; bs3; bs2; bs1; sfresh]).
  { exact (JG_server AnyStep RefusalStep cl2 origin_idle bk2 bs3 bs4 [bs3; bs2; bs1; sfresh] P5
             (W_write origin_idle bs3 T [] (eq_sym (app_nil_r _)) (or_introl eq_refl))
             (Cr _) (fin_same _ _ _ _) (proj1 (refusal_quiet origin_idle bs3 bs4 eq_refl))). }
  assert (P7 : JPathG AnyStep RefusalStep cl2 origin_idle (bk3, bs4) [bs4; bs3; bs2; bs1; sfresh]).
  { exact (JG_client AnyStep RefusalStep cl2 origin_idle bk2 bk3 bs4 [bs4; bs3; bs2; bs1; sfresh] P6
             (K_arrive cl2 bk2 T eq_refl ltac:(discriminate))
             (Cr _) (fin_same _ _ _ _) I). }
  assert (P8 : JPathG AnyStep RefusalStep cl2 origin_idle (bk4, bs4) [bs4; bs3; bs2; bs1; sfresh]).
  { pose proof (Cs []) as C1. rewrite app_nil_r in C1.
    exact (JG_client AnyStep RefusalStep cl2 origin_idle bk3 bk4 bs4 [bs4; bs3; bs2; bs1; sfresh] P7
             (K_final cl2 bk3 gq [] R [] CKeep (or_introl eq_refl) eq_refl C1 Fi)
             (Cr _) (fin_same _ _ _ _) I). }
  (* the second request, which the server never reads *)
  assert (P9 : JPathG AnyStep RefusalStep cl2 origin_idle (bk5, bs4) [bs4; bs3; bs2; bs1; sfresh]).
  { exact (JG_client AnyStep RefusalStep cl2 origin_idle bk4 bk5 bs4 [bs4; bs3; bs2; bs1; sfresh] P8
             (K_start cl2 bk4 gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity))
             (Cr _) (fin_same _ _ _ _) I). }
  assert (P10 : JPathG AnyStep RefusalStep cl2 origin_idle (bk6, bs4) [bs4; bs3; bs2; bs1; sfresh]).
  { exact (JG_client AnyStep RefusalStep cl2 origin_idle bk5 bk6 bs4 [bs4; bs3; bs2; bs1; sfresh] P9
             (K_write cl2 bk5 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
             (Cr _) (fin_same _ _ _ _) I). }
  (* the connection's own 408 *)
  assert (P11 : JPathG AnyStep RefusalStep cl2 origin_idle (bk6, bs5 m) [bs5 m; bs4; bs3; bs2; bs1; sfresh]).
  { exact (JG_server AnyStep RefusalStep cl2 origin_idle bk6 bs4 (bs5 m) [bs4; bs3; bs2; bs1; sfresh] P10
             (W_take origin_idle bs4 (Idled m) Halted [] true eq_refl (R1_idle _ _ _ [] m eq_refl)
                (E_idle origin_idle EOpen [] m eq_refl I Am))
             Cg (fin_same _ _ _ _) (refusal_idled origin_idle bs4 (bs5 m) m eq_refl)). }
  assert (P12 : JPathG AnyStep RefusalStep cl2 origin_idle (bk6, bs6 m) [bs6 m; bs5 m; bs4; bs3; bs2; bs1; sfresh]).
  { refine (JG_server AnyStep RefusalStep cl2 origin_idle bk6 (bs5 m) (bs6 m) [bs5 m; bs4; bs3; bs2; bs1; sfresh] P11
             (W_answer origin_idle (bs5 m) (Idled m) [HFMultiEx.r408] HFMultiEx.t408 CClose true eq_refl eq_refl eq_refl Wr8
                ltac:(discriminate) ltac:(auto) ltac:(auto) _ ltac:(discriminate)
                (fun X => ltac:(discriminate X)))
             Cg (fin_same _ _ _ _) (proj1 (refusal_quiet origin_idle (bs5 m) (bs6 m) eq_refl))).
    intros _ _. vm_compute. reflexivity. }
  assert (P13 : JPathG AnyStep RefusalStep cl2 origin_idle (bk6, bs7 m) (ss_low m)).
  { exact (JG_server AnyStep RefusalStep cl2 origin_idle bk6 (bs6 m) (bs7 m) [bs6 m; bs5 m; bs4; bs3; bs2; bs1; sfresh] P12
             (W_write origin_idle (bs6 m) HFMultiEx.t408 [] (eq_sym (app_nil_r _)) (or_intror (or_introl eq_refl)))
             Cg (fin_same _ _ _ _) (proj1 (refusal_quiet origin_idle (bs6 m) (bs7 m) eq_refl))). }
  assert (P14 : JPathG AnyStep RefusalStep cl2 origin_idle (bk7, bs7 m) (ss_low m)).
  { exact (JG_client AnyStep RefusalStep cl2 origin_idle bk6 bk7 (bs7 m) (ss_low m) P13
             (K_arrive cl2 bk6 HFMultiEx.t408 eq_refl ltac:(discriminate))
             (Cr _) (fin_same _ _ _ _) I). }
  exact (JG_client AnyStep RefusalStep cl2 origin_idle bk7 bk8 (bs7 m) (ss_low m) P14
           (K_final cl2 bk7 gq [] HFMultiEx.r408 [] CClose (or_introl eq_refl) eq_refl Cs8 eq_refl)
           (Cr _) (fin_same _ _ _ _) I).
Qed.

Theorem low_path : exists m,
  JPathG AnyStep RefusalStep cl2 origin_idle (bk8, bs7 m) (ss_low m).
Proof. destruct (answers_for ([] : bytes)) as (m & Am). exists m. exact (low_path_m m Am). Qed.

Theorem low_dom_both_m (m : bytes) (Am : AnswersFor [] m) :
  DomBoth cl2 origin_idle (bk8, bs7 m) (ss_low m).
Proof.
  split; [split; [exact no_limits_ok|exact (low_path_m m Am)]|]. split; exact I.
Qed.

Theorem low_dom_both : exists m, DomBoth cl2 origin_idle (bk8, bs7 m) (ss_low m).
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am). exists m. exact (low_dom_both_m m Am).
Qed.


(** ** The same run with its own labels *)

Definition l_low : list jev :=
  [JNone; JNone; JNone; JNone; JNone; JNone; JNone; JRec 0 0 (length T);
   JNone; JNone; JNone; JNone; JNone; JNone;
   JRec 1 (length T) (length T + length HFMultiEx.t408)].

Theorem low_run_m (m : bytes) (Am : AnswersFor [] m) :
  STRun cl2 origin_idle l_low (bk8, bs7 m).
Proof.
  assert (V : ReqOctets strict gu gq false)
    by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (Rq : forall z, Req lenient_req (gu ++ z) gq z false)
    by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ V) z)).
  assert (G : MayGoOn false gq false) by (split; [reflexivity|exact (kept_req _ _ _ (Rq []))]).
  assert (U : RspOctets rstrict (B "GET") T R CKeep).
  { pose proof (resp_exec_sound rstrict false 200 (B "GET") T R [] CKeep RE) as X.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) X) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. }
  assert (Wr : Replied (Took gq) [R] T CKeep)
    by (exists false; apply W_final; [exact U|exact RF|intros X; destruct (R1 X)]).
  assert (Fi : is_final gq R = true) by (apply final_interim; [exact RF|intros X; destruct (R1 X)]).
  assert (U8 : RspOctets rstrict (B "GET") HFMultiEx.t408 HFMultiEx.r408 CClose).
  { pose proof (resp_exec_sound rstrict false 200 (B "GET") HFMultiEx.t408 HFMultiEx.r408 [] CClose ltac:(vm_compute; reflexivity)) as X8.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) X8) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. }
  assert (Wr8 : Replied (Idled m) [HFMultiEx.r408] HFMultiEx.t408 CClose).
  { exists HFMultiEx.r408, false. split; [reflexivity|]. split; [reflexivity|].
    apply bare_refusal. cbn [In]. tauto. }
  assert (Cs : forall z, ClientSays RoleUA EOpen (B "GET") (T ++ z) (CRead R z CKeep)).
  { intros z. apply CS_read.
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) z)). }
  assert (Cs8 : ClientSays RoleUA EOpen (B "GET") HFMultiEx.t408 (CRead HFMultiEx.r408 [] CClose)).
  { apply CS_read. rewrite <- (app_nil_r HFMultiEx.t408).
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U8 false) [])). }
  assert (C0 : forall a, Begins ([] : bytes) a) by (intros a; exists a; reflexivity).
  assert (Cr : forall a : bytes, Begins a a) by (intros a; exists []; symmetry; apply app_nil_r).
  assert (Cg : Begins gu (gu ++ gu)) by (exists gu; reflexivity).
  (* the first exchange *)
  assert (T1 : STRun cl2 origin_idle [JNone] (bk1, sfresh)).
  { exact (ST_step cl2 origin_idle [] (cfresh, sfresh) (bk1, sfresh) (ST_here _ _)
             (J_client cl2 origin_idle cfresh bk1 sfresh
                (K_start cl2 cfresh gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T2 : STRun cl2 origin_idle [JNone; JNone] (bk2, sfresh)).
  { exact (ST_step cl2 origin_idle [JNone] (bk1, sfresh) (bk2, sfresh) T1
             (J_client cl2 origin_idle bk1 bk2 sfresh
                (K_write cl2 bk1 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T3 : STRun cl2 origin_idle [JNone; JNone; JNone] (bk2, bs1)).
  { exact (ST_step cl2 origin_idle [JNone; JNone] (bk2, sfresh) (bk2, bs1) T2
             (J_server cl2 origin_idle bk2 sfresh bs1
                (W_arrive origin_idle sfresh gu eq_refl ltac:(discriminate))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T4 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone] (bk2, bs2)).
  { pose proof (Rq []) as R0. rewrite app_nil_r in R0.
    refine (ST_step cl2 origin_idle [JNone; JNone; JNone] (bk2, bs1) (bk2, bs2) T3
             (J_server cl2 origin_idle bk2 bs1 bs2
                (W_take origin_idle bs1 (Took gq) Reading [] false eq_refl
                   (R1_take _ _ _ _ _ _ _ _ R0 (or_intror (conj eq_refl G))) _)
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
    apply E_took; [intros N; destruct (N (proj2 G))|discriminate]. }
  assert (T5 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone] (bk2, bs3)).
  { refine (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone] (bk2, bs2) (bk2, bs3) T4
             (J_server cl2 origin_idle bk2 bs2 bs3
                (W_answer origin_idle bs2 (Took gq) [R] T CKeep false eq_refl eq_refl eq_refl Wr
                   ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate)
                   (fun X => ltac:(discriminate X)))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
    intros _ E. discriminate E. }
  assert (T6 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone] (bk2, bs4)).
  { exact (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone; JNone] (bk2, bs3) (bk2, bs4) T5
             (J_server cl2 origin_idle bk2 bs3 bs4
                (W_write origin_idle bs3 T [] (eq_sym (app_nil_r _)) (or_introl eq_refl))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T7 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone; JNone] (bk3, bs4)).
  { exact (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone] (bk2, bs4) (bk3, bs4) T6
             (J_client cl2 origin_idle bk2 bk3 bs4
                (K_arrive cl2 bk2 T eq_refl ltac:(discriminate))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (EJ1 : jlab (bk3, bs4) (bk4, bs4) = JRec 0 0 (length T)).
  { unfold jlab, cpos, bk3, bk4. cbn. f_equal; lia. }
  assert (T8 : STRun cl2 origin_idle ([JNone; JNone; JNone; JNone; JNone; JNone; JNone] ++ [jlab (bk3, bs4) (bk4, bs4)]) (bk4, bs4)).
  { pose proof (Cs []) as C1. rewrite app_nil_r in C1.
    exact (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone; JNone] (bk3, bs4) (bk4, bs4) T7
             (J_client cl2 origin_idle bk3 bk4 bs4
                (K_final cl2 bk3 gq [] R [] CKeep (or_introl eq_refl) eq_refl C1 Fi)
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  rewrite EJ1 in T8.
  (* the second request, which the server never reads *)
  assert (T9 : STRun cl2 origin_idle (firstn 8 l_low ++ [JNone]) (bk5, bs4)).
  { exact (ST_step cl2 origin_idle (firstn 8 l_low) (bk4, bs4) (bk5, bs4) T8
             (J_client cl2 origin_idle bk4 bk5 bs4
                (K_start cl2 bk4 gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T10 : STRun cl2 origin_idle (firstn 9 l_low ++ [JNone]) (bk6, bs4)).
  { exact (ST_step cl2 origin_idle (firstn 9 l_low) (bk5, bs4) (bk6, bs4) T9
             (J_client cl2 origin_idle bk5 bk6 bs4
                (K_write cl2 bk5 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  (* the connection's own 408 *)
  assert (T11 : STRun cl2 origin_idle (firstn 10 l_low ++ [JNone]) (bk6, bs5 m)).
  { exact (ST_step cl2 origin_idle (firstn 10 l_low) (bk6, bs4) (bk6, bs5 m) T10
             (J_server cl2 origin_idle bk6 bs4 (bs5 m)
                (W_take origin_idle bs4 (Idled m) Halted [] true eq_refl (R1_idle _ _ _ [] m eq_refl)
                   (E_idle origin_idle EOpen [] m eq_refl I Am))
                Cg (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T12 : STRun cl2 origin_idle (firstn 11 l_low ++ [JNone]) (bk6, bs6 m)).
  { refine (ST_step cl2 origin_idle (firstn 11 l_low) (bk6, bs5 m) (bk6, bs6 m) T11
             (J_server cl2 origin_idle bk6 (bs5 m) (bs6 m)
                (W_answer origin_idle (bs5 m) (Idled m) [HFMultiEx.r408] HFMultiEx.t408 CClose true eq_refl eq_refl eq_refl Wr8
                   ltac:(discriminate) ltac:(auto) ltac:(auto) _ ltac:(discriminate)
                   (fun X => ltac:(discriminate X)))
                Cg (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
    intros _ _. vm_compute. reflexivity. }
  assert (T13 : STRun cl2 origin_idle (firstn 12 l_low ++ [JNone]) (bk6, bs7 m)).
  { exact (ST_step cl2 origin_idle (firstn 12 l_low) (bk6, bs6 m) (bk6, bs7 m) T12
             (J_server cl2 origin_idle bk6 (bs6 m) (bs7 m)
                (W_write origin_idle (bs6 m) HFMultiEx.t408 [] (eq_sym (app_nil_r _)) (or_intror (or_introl eq_refl)))
                Cg (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T14 : STRun cl2 origin_idle (firstn 13 l_low ++ [JNone]) (bk7, bs7 m)).
  { exact (ST_step cl2 origin_idle (firstn 13 l_low) (bk6, bs7 m) (bk7, bs7 m) T13
             (J_client cl2 origin_idle bk6 bk7 (bs7 m)
                (K_arrive cl2 bk6 HFMultiEx.t408 eq_refl ltac:(discriminate))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (EJ2 : jlab (bk7, bs7 m) (bk8, bs7 m)
                = JRec 1 (length T) (length T + length HFMultiEx.t408)).
  { unfold jlab, cpos, bk7, bk8. cbn. rewrite !length_app. cbn. f_equal; lia. }
  assert (TF : STRun cl2 origin_idle (firstn 14 l_low ++ [jlab (bk7, bs7 m) (bk8, bs7 m)]) (bk8, bs7 m)).
  { exact (ST_step cl2 origin_idle (firstn 14 l_low) (bk7, bs7 m) (bk8, bs7 m) T14
             (J_client cl2 origin_idle bk7 bk8 (bs7 m)
                (K_final cl2 bk7 gq [] HFMultiEx.r408 [] CClose (or_introl eq_refl) eq_refl Cs8 eq_refl)
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  rewrite EJ2 in TF. exact TF.
Qed.

(** ** The observation of that run, built the way [HSAfter] builds the 200's *)

Definition spA : nat * nat := (0, length T).
Definition spB : nat * nat := (length T, length T + length HFMultiEx.t408).

Definition olow (v : qview) : @RHccI.iobs qview :=
  RHccI.IObs (Some [(sq0, v); (sq1, v)]) [(sq0, v)] None
             [(spA, Some 0); (spB, None)] [(0, spA); (1, spB)].

Definition sts_low : list ((nat * nat) * nat) := [(spA, rsp_status R); (spB, 408)].
Definition wv_low : list ((nat * nat) * rview) :=
  [(spA, rv_of (req_method gq) true false R); (spB, rv_conn true true HFMultiEx.r408)].
Definition rv_low : list ((nat * nat) * rview) :=
  [(spA, rv_of (req_method gq) true false R);
   (spB, rv_of (req_method gq) true true HFMultiEx.r408)].

Lemma len_pos : 0 < length T.
Proof. destruct T as [|x t]; [destruct (TN eq_refl)|cbn; lia]. Qed.

Lemma len408 : 0 < length HFMultiEx.t408.
Proof. vm_compute. lia. Qed.

Lemma len_gu : 0 < length gu.
Proof. vm_compute. lia. Qed.

Lemma spl_neq : spA <> spB.
Proof. unfold spA, spB. intros E. injection E as E1 _. apply TN. apply length_zero_iff_nil. symmetry. exact E1. Qed.

Lemma low_obswf v : RHccI.XObsWF (olow v) [].
Proof.
  split; [|constructor].
  unfold RHccI.ObsWF, olow; cbn [RHccI.iw RHccI.ir RHccI.ig RHccI.ic].
  pose proof len_pos as LT. pose proof len408 as L8. pose proof len_gu as LG.
  split; [intros w E; injection E as <-; cbn [map fst];
          apply seq_two; unfold sq0, sq1; cbn [fst snd]; lia|].
  split; [cbn [map fst]; apply seq_one; unfold sq0; cbn [fst snd]; lia|].
  split; [cbn [map fst]; apply seq_two; unfold spA, spB; cbn [fst snd]; lia
         |cbn [map snd]; apply seq_two; unfold spA, spB; cbn [fst snd]; lia].
Qed.

(** ** HS521: the 408 exception's own condition, met with something to check

    [RResolve.Resolves0] at [i = 1]: the client's last record resolves
    request 1 by a response the server generated for no request, request
    0 is answered, and every response the server wrote for it the client
    took. *)

Theorem low_resolves v : Resolves0 (olow v) true [(0, spA)] 1 spB.
Proof.
  unfold Resolves0, olow; cbn [RHccI.iw RHccI.ir RHccI.ip RHccI.ig RHccI.ic].
  split; [reflexivity|]. split; [exists [(spA, Some 0)]; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [intros w E; injection E as <-; cbn [length]; lia|].
  split; [reflexivity|].
  intros j L. assert (j = 0) as -> by lia. cbn [RHccI.inst_at RHccI.recs_at map filter Nat.eqb snd fst].
  split; [discriminate|reflexivity].
Qed.


Lemma neq_A_B {A} (a b : A) : (spA, a) = (spB, b) -> False.
Proof. intros E. exact (spl_neq (f_equal fst E)). Qed.

Lemma neq_B_A {A} (a b : A) : (spB, a) = (spA, b) -> False.
Proof. intros E. exact (spl_neq (eq_sym (f_equal fst E))). Qed.

Lemma fun_two {A} (a b : A) s (x y : A) :
  In (s, x) [(spA, a); (spB, b)] -> In (s, y) [(spA, a); (spB, b)] -> x = y.
Proof.
  intros I1 I2. cbn [In] in I1, I2.
  destruct I1 as [E1|[E1|[]]], I2 as [E2|[E2|[]]].
  - exact (eq_trans (eq_sym (f_equal snd E1)) (f_equal snd E2)).
  - destruct (spl_neq (eq_trans (f_equal fst E1) (eq_sym (f_equal fst E2)))).
  - destruct (spl_neq (eq_trans (f_equal fst E2) (eq_sym (f_equal fst E1)))).
  - exact (eq_trans (eq_sym (f_equal snd E1)) (f_equal snd E2)).
Qed.


Lemma low_wf g :
  HCCv1.WF (one (olow (qvf cxh g gq)) [] true sts_low wv_low rv_low).
Proof.
  apply (proj2 (one_wf _ _ _ _ _ _)).
  split; [exact (low_obswf _)|].
  split; [intros x s1 s2 I1 I2; exact (fun_two (rsp_status R) 408 x s1 s2 I1 I2)|].
  split.
  - (* ConnWF *)
    split; [intros s a b I1 I2; exact (fun_two _ _ s a b I1 I2)|].
    split; [intros s a b I1 I2; exact (fun_two _ _ s a b I1 I2)|].
    split.
    { intros s r I0. cbn [In] in I0. destruct I0 as [E|[E|[]]];
        pose proof (f_equal fst E) as Es; cbn [fst] in Es; subst s;
        [exists (Some 0); left; reflexivity|exists None; right; left; reflexivity]. }
    split.
    { intros s r I0. cbn [In] in I0. destruct I0 as [E|[E|[]]];
        pose proof (f_equal fst E) as Es; cbn [fst] in Es; subst s;
        [exists 0; left; reflexivity|exists 1; right; left; reflexivity]. }
    split.
    + (* the server's view of a response it wrote for a request it read *)
      intros s j r sp v I0 N I1. cbn [olow RHccI.ig In] in I0.
      destruct I0 as [E|[E|[]]]; [|discriminate (f_equal snd E)].
      pose proof (f_equal snd E) as Ej. cbn [snd] in Ej. injection Ej as <-.
      pose proof (f_equal fst E) as Es. cbn [fst] in Es. subst s.
      cbn [olow RHccI.ir nth_error] in N. injection N as _ <-.
      cbn [In] in I1. destruct I1 as [E1|[E1|[]]];
        [|destruct (spl_neq (eq_sym (f_equal fst E1)))].
      pose proof (f_equal snd E1) as Er. cbn [snd] in Er. subst r. cbn [rv_of rmeth].
      unfold qvf. rewrite (proj1 (qv_faithful cxh (g gq) gq)).
      cbn [rv_of rmeth]. intros a b Ea Eb. injection Ea as <-. injection Eb as <-. reflexivity.
    + (* the client's view of a response it filed under a request it wrote *)
      intros i s r w sp v I0 Ew N I1.
      cbn [olow RHccI.iw] in Ew. injection Ew as <-.
      cbn [olow RHccI.ic In] in I0. destruct I0 as [E|[E|[]]].
      * injection E as <- <-. cbn [nth_error] in N. injection N as _ <-.
        cbn [In] in I1. destruct I1 as [E1|[E1|[]]];
          [|destruct (spl_neq (eq_sym (f_equal fst E1)))].
        pose proof (f_equal snd E1) as Er. cbn [snd] in Er. subst r. cbn [rv_of rmeth].
        unfold qvf. rewrite (proj1 (qv_faithful cxh (g gq) gq)).
        cbn [rv_of rmeth]. intros a b Ea Eb. injection Ea as <-. injection Eb as <-. reflexivity.
      * injection E as <- <-. cbn [nth_error] in N. injection N as _ <-.
        cbn [In] in I1. destruct I1 as [E1|[E1|[]]];
          [destruct (spl_neq (f_equal fst E1))|].
        pose proof (f_equal snd E1) as Er. cbn [snd] in Er. subst r. cbn [rv_of rmeth].
        unfold qvf. rewrite (proj1 (qv_faithful cxh (g gq) gq)).
        cbn [rv_of rmeth]. intros a b Ea Eb. injection Ea as <-. injection Eb as <-. reflexivity.
  - split.
    + (* EndWF: the end decision falls on the 408 and on nothing else *)
      intros s a r b I0 I1 Ec. cbn [olow RHccI.ig In] in I0.
      destruct I0 as [E|[E|[]]]; pose proof (f_equal fst E) as Es; cbn [fst] in Es; subst s.
      * cbn [In] in I1. destruct I1 as [E1|[E1|[]]];
          [|destruct (spl_neq (eq_sym (f_equal fst E1)))].
        pose proof (f_equal snd E1) as Er. cbn [snd] in Er. subst r.
        cbn [rv_of rclose] in Ec.
        rewrite Bool.andb_false_r in Ec. injection Ec as <-.
        split; [discriminate|intros (_ & El); cbn [RResp5.last_resp olow RHccI.ig rev app] in El;
                pose proof spl_neq as SN; congruence].
      * cbn [In] in I1. destruct I1 as [E1|[E1|[]]];
          [destruct (spl_neq (f_equal fst E1))|].
        pose proof (f_equal snd E1) as Er. cbn [snd] in Er. subst r.
        cbn [rv_conn rclose] in Ec.
        injection Ec as <-. split; [intros _; split; [reflexivity|reflexivity]|intros _; reflexivity].
    + split; [intros sp E; discriminate E|].
      (* StatOne *)
      intros s st r I0 I1. cbn [In] in I0, I1.
      destruct I0 as [E|[E|[]]], I1 as [E1|[E1|[]]].
      * pose proof (f_equal snd E) as Est. cbn [snd] in Est. subst st.
        pose proof (f_equal snd E1) as Er. cbn [snd] in Er. subst r. cbn [rv_of rs].
        intros st' E'. injection E' as <-. reflexivity.
      * destruct (spl_neq (eq_trans (f_equal fst E) (eq_sym (f_equal fst E1)))).
      * destruct (spl_neq (eq_trans (f_equal fst E1) (eq_sym (f_equal fst E)))).
      * pose proof (f_equal snd E) as Est. cbn [snd] in Est. subst st.
        pose proof (f_equal snd E1) as Er. cbn [snd] in Er. subst r. cbn [rv_of rs].
        intros st' E'. injection E' as <-. exact r408_status.
Qed.

(** ** HCC v1's verdict on that observation

    [HSNeeded.low_status_tail_viol]: where the connection's own response
    is the last one and a response of an earlier request carries a status
    below 200, the exception cannot apply and the judgment is
    [HCCv1.Viol]. *)

Theorem low_viol (Lo : rsp_status R < 200) g :
  HCCv1.Viol (one (olow (qvf cxh g gq)) [] true sts_low wv_low rv_low).
Proof.
  apply (low_status_tail_viol (olow (qvf cxh g gq)) [(sq0, qvf cxh g gq); (sq1, qvf cxh g gq)] 1
          [(0, spA)] spB spA (rsp_status R) 0 sts_low wv_low rv_low).
  - reflexivity.
  - exact (proj1 (low_obswf _)).
  - split.
    + intros s j I. cbn [In olow RHccI.ig] in I.
      destruct I as [E|[E|[]]]; [injection E as _ <-; cbn [length]; lia|discriminate (f_equal snd E)].
    + intros i s I. cbn [In olow RHccI.ic] in I.
      destruct I as [E|[E|[]]]; injection E as <- _; cbn [length]; lia.
  - intros sp k I. cbn [In olow RHccI.ig] in I.
    destruct I as [E|[E|[]]]; [injection E as _ <-; lia|discriminate (f_equal snd E)].
  - cbn [olow RHccI.ic RHccI.recs_at map filter Nat.eqb fst snd]. discriminate.
  - cbn [length]. lia.
  - split; [right; left; reflexivity|].
    intros sp I. cbn [In olow RHccI.ig] in I.
    destruct I as [E|[E|[]]]; [discriminate (f_equal snd E)|exact (eq_sym (f_equal fst E))].
  - exact (low_resolves _).
  - lia.
  - reflexivity.
  - left. reflexivity.
  - exact Lo.
  - exact (low_wf g).
Qed.

(** ** The observation is this run's, in the sense HSDomRun named *)

Theorem low_ig_tags (m : bytes) (v : qview) : map snd (RHccI.ig (olow v)) = tags_srv (bs7 m).
Proof. reflexivity. Qed.

Theorem low_responses_from_sides (m : bytes) :
  concat (s_said (bs7 m)) = [R; HFMultiEx.r408] /\
  map snd (c_got bk8) = [R; HFMultiEx.r408] /\
  map snd sts_low = map rsp_status (concat (s_said (bs7 m))).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. cbn [map concat s_said bs7 snd sts_low app].
  reflexivity.
Qed.

(** The end decision in each view is that side's own, as in
    [HSDomRun.after_views_from_sides]: the server's from
    [HSEnd.said_rclose] on its own write state, the client's from
    [HSEnd.got_rclose] on its own archive.  On the response that is not
    the connection's last one the decision is vacuous either way
    ([HSRview.rv_of] takes [rend && last]), exactly as in the 200 run. *)
Theorem low_views_from_sides (m : bytes) :
  wv_low = [(spA, rv_of (req_method gq) (said_rclose (bs7 m) 0 false) false R);
            (spB, rv_conn (said_rclose (bs7 m) 1 true) true HFMultiEx.r408)] /\
  rv_low = [(spA, rv_of (req_method gq) (got_rclose bk8 0 false) false R);
            (spB, rv_of (req_method gq) (got_rclose bk8 1 true) true HFMultiEx.r408)].
Proof. split; unfold wv_low, rv_low; cbn; reflexivity. Qed.

Theorem low_methods_from_client :
  nth_error (c_sent bk8) 0 = Some gq /\ nth_error (c_sent bk8) 1 = Some gq.
Proof. split; reflexivity. Qed.

Theorem low_ic : ic_ev l_low = [(0, spA); (1, spB)].
Proof. reflexivity. Qed.

Theorem low_run : exists m, STRun cl2 origin_idle l_low (bk8, bs7 m).
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am). exists m. exact (low_run_m m Am).
Qed.

(** The domain membership and the run's own labels, for one and the same run. *)
Theorem low_dom_run : exists m,
  DomBoth cl2 origin_idle (bk8, bs7 m) (ss_low m)
  /\ STRun cl2 origin_idle l_low (bk8, bs7 m).
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am). exists m.
  split; [exact (low_dom_both_m m Am)|exact (low_run_m m Am)].
Qed.

End Low.

(** ** The run with the 042 response, and the verdict on it *)

Theorem low42_dom_both :
  exists m, DomBoth cl2 origin_idle (bk8 T42 R42, bs7 T42 R42 m) (ss_low T42 R42 m).
Proof. apply (low_dom_both T42 R42); (vm_compute; first [reflexivity | discriminate | lia]). Qed.

Theorem low42_dom_run : exists m,
  DomBoth cl2 origin_idle (bk8 T42 R42, bs7 T42 R42 m) (ss_low T42 R42 m)
  /\ STRun cl2 origin_idle (l_low T42) (bk8 T42 R42, bs7 T42 R42 m).
Proof. apply (low_dom_run T42 R42); (vm_compute; first [reflexivity | discriminate | lia]). Qed.

(** HS566-HS570: an execution of [HSBoth.DomBoth] whose observation,
    built from the two sides' own states the way [HSDomRun] builds the
    witnesses', HCC v1 judges [HCCv1.Viol]. *)
Theorem dom_both_viol : exists m,
  DomBoth cl2 origin_idle (bk8 T42 R42, bs7 T42 R42 m) (ss_low T42 R42 m) /\
  STRun cl2 origin_idle (l_low T42) (bk8 T42 R42, bs7 T42 R42 m) /\
  ic_ev (l_low T42) = [(0, spA T42); (1, spB T42)] /\
  forall g, HCCv1.Viol (one (olow T42 (qvf cxh g gq)) [] true (sts_low T42 R42) (wv_low T42 R42) (rv_low T42 R42)).
Proof.
  destruct low42_dom_run as (m & D & Rn). exists m. split; [exact D|]. split; [exact Rn|].
  split; [apply (low_ic T42); (vm_compute; first [reflexivity | discriminate | lia])|].
  intros g. apply (low_viol T42 R42); (vm_compute; first [reflexivity | discriminate | lia]).
Qed.
