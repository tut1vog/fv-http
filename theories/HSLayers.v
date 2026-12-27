(** * HS506–HS510: which layer the two witnesses sit in, and what is left

    [HSDomains] put the two witnesses in [HSHccFix.ExecBase] and left two
    questions open: whether HS274's violating run also satisfies the
    server's RFC obligations, and what the SHOULD domain says.  Both are
    answered here, and the answer is the same twice.

    - HS274's run is a path of [HSHccFix.ExecPolicy] ([cross_policy]) and
      therefore of [ExecRfc] too: the server's only log entry is
      [HFSeq.Idled], and [HFLimits.RefusalEntry] holds of it while
      [HFLimits.CloseOn408] constrains only a [HFSeq.Refused] 408.  So
      neither the RFC's refusal obligation nor the extra deployment
      policy excludes the violation ([exec_rfc_noviol_no],
      [exec_policy_noviol_no]).  What that run does need is a client that
      throws away the head of a response it only partly read, and that
      step is a [HSIdle.Drifts] step ([cross_drifts]) - the one thing the
      SHOULD domain's [HSClose.NoDriftStep] forbids.
    - The gap run of HS500 asks for nothing of the kind: all four of its
      client steps keep, so it is a path of [HSFixed.DomKeep], and the
      server of [HFMultiEx.origin_idle] acts at [Should], so it is a path
      of [HSFixed.DomShould] ([opts_keep], [opts_should]).  The frozen
      SHOULD domain therefore has a run whose projection is a gap, and
      "every run is safe" fails there as well ([dom_should_safe_no]).

    Read the second point with care.  It does not touch HS-IV's frozen
    result: that is about [SDCore.ChainSmuggling] in the request
    direction, and this is about HCC v1's completeness requirement, which
    the asterisk form of the request target does not meet.  The two say
    different things about different properties.

    What is left of the four layers is one cell: whether a run whose
    client keeps - the SHOULD domain - can violate HCC v1.  That is
    HS520's question, and it is now the only one of the twelve. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SOFour
  HSEnd HSGap HSDomains HSEvent.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** HS506: HS274's run as a path of the server's obligations *)

Lemma cross_path m : AnswersFor [] m ->
  JPathG AnyStep (BothStep RefusalStep CloseOn408) cl_lax origin_late (km5, sm4 m)
    [sm4 m; sm3 m; sm2 m; ref_s2 m; sfresh].
Proof.
  intros Am.
  destruct (idle_framed [] m eq_refl Am) as (NH & NC).
  pose proof (r408b_wrote m NH NC) as Wr.
  assert (Rp : Replied (Idled m) [r408b] t408b CClose)
    by (exists r408b, false; split; [reflexivity|split; [reflexivity|exact Wr]]).
  assert (V : ReqOctets strict gu gq false) by
    (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (Cs : ClientSays (c_role cl_lax) (c_end km4) (req_method gq) (c_in km4) (CRead smug_r [] CKeep)).
  { cbn [c_role c_end c_in cl_lax km4]. apply CS_read. rewrite <- (app_nil_r smug_t).
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (smug_octets false) [])). }
  assert (G1 : JPathG AnyStep (BothStep RefusalStep CloseOn408) cl_lax origin_late (cfresh, ref_s2 m) [ref_s2 m; sfresh]).
  { apply (JG_server AnyStep (BothStep RefusalStep CloseOn408) cl_lax origin_late cfresh sfresh (ref_s2 m) [sfresh] (JG_here _ _ _ _)).
    - refine (W_take origin_late sfresh (Idled m) Halted [] true eq_refl _ _).
      + apply R1_idle. reflexivity.
      + apply E_idle; [reflexivity|exact I|exact Am].
    - exists []. reflexivity.
    - apply fin_same.
    - split.
      + intros a E. cbv [ref_s2 sfresh s_log app] in E. injection E as <-. exact I.
      + intros f E. cbv [ref_s2 sfresh s_log app] in E. discriminate E. }
  assert (G2 : JPathG AnyStep (BothStep RefusalStep CloseOn408) cl_lax origin_late (cfresh, sm2 m) [sm2 m; ref_s2 m; sfresh]).
  { apply (JG_server AnyStep (BothStep RefusalStep CloseOn408) cl_lax origin_late cfresh (ref_s2 m) (sm2 m) [ref_s2 m; sfresh] G1).
    - refine (W_answer origin_late (ref_s2 m) (Idled m) [r408b] t408b CClose true eq_refl eq_refl eq_refl _ _ _ _ _ _ _).
      + exact Rp.
      + discriminate.
      + intros _. reflexivity.
      + intros _ _. reflexivity.
      + intros _ _. vm_compute. reflexivity.
      + intros D. discriminate D.
      + intros X. discriminate X.
    - exists []. reflexivity.
    - apply fin_same.
    - split.
      + intros a E. cbv [ref_s2 sm2 s_log app] in E. discriminate E.
      + intros f E. cbv [ref_s2 sm2 s_log app] in E. discriminate E. }
  assert (G3 : JPathG AnyStep (BothStep RefusalStep CloseOn408) cl_lax origin_late (cfresh, sm3 m) [sm3 m; sm2 m; ref_s2 m; sfresh]).
  { apply (JG_server AnyStep (BothStep RefusalStep CloseOn408) cl_lax origin_late cfresh (sm2 m) (sm3 m) [sm2 m; ref_s2 m; sfresh] G2).
    - refine (W_write origin_late (sm2 m) head408 smug_t _ _); [exact split408|right; left; reflexivity].
    - exists []. reflexivity.
    - apply fin_same.
    - split.
      + intros a E. cbv [sm2 sm3 s_log app] in E. discriminate E.
      + intros f E. cbv [sm2 sm3 s_log app] in E. discriminate E. }
  assert (G4 : JPathG AnyStep (BothStep RefusalStep CloseOn408) cl_lax origin_late (km1, sm3 m) [sm3 m; sm2 m; ref_s2 m; sfresh]).
  { apply (JG_client AnyStep (BothStep RefusalStep CloseOn408) cl_lax origin_late cfresh km1 (sm3 m) [sm3 m; sm2 m; ref_s2 m; sfresh] G3).
    - exact (K_arrive cl_lax cfresh head408 eq_refl ltac:(discriminate)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same.
    - exact I. }
  assert (G5 : JPathG AnyStep (BothStep RefusalStep CloseOn408) cl_lax origin_late (km2, sm3 m) [sm3 m; sm2 m; ref_s2 m; sfresh]).
  { apply (JG_client AnyStep (BothStep RefusalStep CloseOn408) cl_lax origin_late km1 km2 (sm3 m) [sm3 m; sm2 m; ref_s2 m; sfresh] G4).
    - apply (K_extra cl_lax km1 CAdrift); [left; reflexivity|reflexivity| |discriminate].
      apply U_adrift. exact lax_adrift.
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same.
    - exact I. }
  assert (G6 : JPathG AnyStep (BothStep RefusalStep CloseOn408) cl_lax origin_late (km3, sm3 m) [sm3 m; sm2 m; ref_s2 m; sfresh]).
  { apply (JG_client AnyStep (BothStep RefusalStep CloseOn408) cl_lax origin_late km2 km3 (sm3 m) [sm3 m; sm2 m; ref_s2 m; sfresh] G5).
    - exact (K_start cl_lax km2 gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same.
    - exact I. }
  assert (G7 : JPathG AnyStep (BothStep RefusalStep CloseOn408) cl_lax origin_late (km3, sm4 m) [sm4 m; sm3 m; sm2 m; ref_s2 m; sfresh]).
  { apply (JG_server AnyStep (BothStep RefusalStep CloseOn408) cl_lax origin_late km3 (sm3 m) (sm4 m) [sm3 m; sm2 m; ref_s2 m; sfresh] G6).
    - refine (W_write origin_late (sm3 m) smug_t [] _ _); [symmetry; apply app_nil_r|right; left; reflexivity].
    - exists []. reflexivity.
    - apply fin_same.
    - split.
      + intros a E. cbv [sm3 sm4 s_log app] in E. discriminate E.
      + intros f E. cbv [sm3 sm4 s_log app] in E. discriminate E. }
  assert (G8 : JPathG AnyStep (BothStep RefusalStep CloseOn408) cl_lax origin_late (km4, sm4 m) [sm4 m; sm3 m; sm2 m; ref_s2 m; sfresh]).
  { apply (JG_client AnyStep (BothStep RefusalStep CloseOn408) cl_lax origin_late km3 km4 (sm4 m) [sm4 m; sm3 m; sm2 m; ref_s2 m; sfresh] G7).
    - exact (K_arrive cl_lax km3 smug_t eq_refl ltac:(discriminate)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same.
    - exact I. }
  apply (JG_client AnyStep (BothStep RefusalStep CloseOn408) cl_lax origin_late km4 km5 (sm4 m) [sm4 m; sm3 m; sm2 m; ref_s2 m; sfresh] G8).
  - exact (K_final cl_lax km4 gq [] smug_r [] CKeep ltac:(left; reflexivity) eq_refl Cs ltac:(vm_compute; reflexivity)).
  - exists []. rewrite app_nil_r. reflexivity.
  - apply fin_same.
  - exact I.
Qed.

Theorem cross_policy : exists m,
  ExecPolicy cl_lax origin_late (km5, sm4 m) [sm4 m; sm3 m; sm2 m; ref_s2 m; sfresh].
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am). exists m.
  split; [cbn [k_lim origin_late]; exact no_limits_ok|exact (cross_path m Am)].
Qed.

Theorem cross_rfc : exists m,
  ExecRfc cl_lax origin_late (km5, sm4 m) [sm4 m; sm3 m; sm2 m; ref_s2 m; sfresh].
Proof.
  destruct cross_policy as (m & P). exists m.
  exact (exec_policy_rfc cl_lax origin_late (km5, sm4 m) _ P).
Qed.

(** The step the SHOULD domain forbids: the client clears what it has read
    without making anything of it. *)
Theorem cross_drifts : Drifts km1 km2.
Proof. split; [reflexivity|]. split; [vm_compute; reflexivity|reflexivity]. Qed.

(** ** HS507–HS508: the violation holds in both server-side layers *)

Theorem exec_rfc_noviol_no g : exists m o,
  ExecRfc cl_lax origin_late (km5, sm4 m) [sm4 m; sm3 m; sm2 m; ref_s2 m; sfresh] /\
  ExecPolicy cl_lax origin_late (km5, sm4 m) [sm4 m; sm3 m; sm2 m; ref_s2 m; sfresh] /\
  said_rclose (sm4 m) 0 true = true /\ got_rclose km5 0 true = false /\
  RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of km5)) /\
  RHccI.ir o = map (vrow (qvf cxh g)) (ir_of km5 (sm4 m)) /\ RHccI.ip o = None /\
  RHccI.ig o = [((0, length (s_out (sm4 m))), None)] /\
  RHccI.ic o = ic_ev l_cross /\
  HCCv1.Viol (one o [] true [((0, length (s_out (sm4 m))), 408)]
                [((0, length (s_out (sm4 m))), rv_conn (said_rclose (sm4 m) 0 true) true r408b)]
                [((length head408, length (c_all km5)), rv_of (req_method gq) (got_rclose km5 0 true) true smug_r)]).
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am).
  pose proof (cross_path m Am) as G.
  assert (P : ExecPolicy cl_lax origin_late (km5, sm4 m) [sm4 m; sm3 m; sm2 m; ref_s2 m; sfresh])
    by (split; [cbn [k_lim origin_late]; exact no_limits_ok|exact G]).
  pose proof (jpathg_jrun _ _ _ _ _ _ G) as J.
  assert (Eiw : iw_of km5 = [(qspan km5 0, gq)]) by reflexivity.
  assert (Eir : ir_of km5 (sm4 m) = []) by reflexivity.
  assert (Lq : fst (qspan km5 0) < snd (qspan km5 0)).
  { pose proof (proj2 (iw_of_seq cl_lax origin_late km5 (sm4 m) J)) as Ne.
    rewrite Eiw in Ne. cbn [map fst] in Ne. exact (Ne 0 ltac:(cbn [length]; lia)). }
  assert (Ne : (0, length (head408 ++ smug_t)) <> (length head408, length (head408 ++ smug_t))).
  { intros E. injection E as E1. pose proof head408_pos. lia. }
  exists m, (ocross (qvf cxh g gq) (qspan km5 0) (0, length (head408 ++ smug_t))
                    (length head408, length (head408 ++ smug_t))).
  split; [exact (exec_policy_rfc cl_lax origin_late (km5, sm4 m) _ P)|].
  split; [exact P|]. split; [reflexivity|]. split; [reflexivity|].
  split; [cbn [ocross RHccI.iw]; rewrite Eiw; reflexivity|].
  split; [cbn [ocross RHccI.ir]; rewrite Eir; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [rewrite cross_ic_ev; reflexivity|].
  change (said_rclose (sm4 m) 0 true) with true. change (got_rclose km5 0 true) with false.
  exact (cross_viol_gen cxh g gq r408b smug_r (qspan km5 0)
           (0, length (head408 ++ smug_t)) (length head408, length (head408 ++ smug_t)) false Lq
           ltac:(cbn [fst snd]; exact (Nat.lt_trans 0 (length head408) _ head408_pos smug_t_pos))
           ltac:(cbn [fst snd]; exact smug_t_pos) Ne).
Qed.

(** ** HS509: the gap run keeps, so it is in the frozen SHOULD domain *)

Lemma opts_path m : AnswersFor [] m ->
  JPathG NoDriftStep (BothStep RefusalStep CloseOn408) cl2 origin_idle (ok4, os3 m)
    [os3 m; os2 m; os1 m; sfresh].
Proof.
  intros Am.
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
  assert (Nb : forall k k' : cconn, c_in k = [] -> ~ Drifts k k').
  { intros k k' E (_ & Eb & _). rewrite E in Eb. vm_compute in Eb. discriminate Eb. }
  assert (G1 : JPathG NoDriftStep (BothStep RefusalStep CloseOn408) cl2 origin_idle (ok1, sfresh) [sfresh]).
  { apply (JG_client NoDriftStep (BothStep RefusalStep CloseOn408) cl2 origin_idle cfresh ok1 sfresh [sfresh] (JG_here _ _ _ _)).
    - exact (K_start cl2 cfresh oq ou false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity)).
    - exact (C0 _).
    - apply fin_same.
    - exact (Nb cfresh ok1 eq_refl). }
  assert (G2 : JPathG NoDriftStep (BothStep RefusalStep CloseOn408) cl2 origin_idle (ok2, sfresh) [sfresh]).
  { apply (JG_client NoDriftStep (BothStep RefusalStep CloseOn408) cl2 origin_idle ok1 ok2 sfresh [sfresh] G1).
    - exact (K_write cl2 ok1 ou [] (or_introl eq_refl) (eq_sym (app_nil_r _))).
    - exact (C0 _).
    - apply fin_same.
    - exact (Nb ok1 ok2 eq_refl). }
  assert (G3 : JPathG NoDriftStep (BothStep RefusalStep CloseOn408) cl2 origin_idle (ok2, os1 m) [os1 m; sfresh]).
  { apply (JG_server NoDriftStep (BothStep RefusalStep CloseOn408) cl2 origin_idle ok2 sfresh (os1 m) [sfresh] G2).
    - exact (W_take origin_idle sfresh (Idled m) Halted [] true eq_refl (R1_idle _ _ _ [] m eq_refl)
               (E_idle origin_idle EOpen [] m eq_refl I Am)).
    - exact (C0 _).
    - apply fin_same.
    - split.
      + intros a E. cbv [os1 sfresh s_log app] in E. injection E as <-. exact I.
      + intros f E. cbv [os1 sfresh s_log app] in E. discriminate E. }
  assert (G4 : JPathG NoDriftStep (BothStep RefusalStep CloseOn408) cl2 origin_idle (ok2, os2 m) [os2 m; os1 m; sfresh]).
  { apply (JG_server NoDriftStep (BothStep RefusalStep CloseOn408) cl2 origin_idle ok2 (os1 m) (os2 m) [os1 m; sfresh] G3).
    - refine (W_answer origin_idle (os1 m) (Idled m) [HFMultiEx.r408] HFMultiEx.t408 CClose true eq_refl eq_refl eq_refl Wr
                ltac:(discriminate) ltac:(auto) ltac:(auto) _ ltac:(discriminate) (fun X => ltac:(discriminate X))).
      intros _ _. vm_compute. reflexivity.
    - exact (C0 _).
    - apply fin_same.
    - split.
      + intros a E. cbv [os1 os2 s_log app] in E. discriminate E.
      + intros f E. cbv [os1 os2 s_log app] in E. discriminate E. }
  assert (G5 : JPathG NoDriftStep (BothStep RefusalStep CloseOn408) cl2 origin_idle (ok2, os3 m) [os3 m; os2 m; os1 m; sfresh]).
  { apply (JG_server NoDriftStep (BothStep RefusalStep CloseOn408) cl2 origin_idle ok2 (os2 m) (os3 m) [os2 m; os1 m; sfresh] G4).
    - exact (W_write origin_idle (os2 m) HFMultiEx.t408 [] (eq_sym (app_nil_r _)) (or_intror (or_introl eq_refl))).
    - exact (C0 _).
    - apply fin_same.
    - split.
      + intros a E. cbv [os2 os3 s_log app] in E. discriminate E.
      + intros f E. cbv [os2 os3 s_log app] in E. discriminate E. }
  assert (G6 : JPathG NoDriftStep (BothStep RefusalStep CloseOn408) cl2 origin_idle (ok3c, os3 m) [os3 m; os2 m; os1 m; sfresh]).
  { apply (JG_client NoDriftStep (BothStep RefusalStep CloseOn408) cl2 origin_idle ok2 ok3c (os3 m) [os3 m; os2 m; os1 m; sfresh] G5).
    - exact (K_arrive cl2 ok2 HFMultiEx.t408 eq_refl ltac:(discriminate)).
    - exact (Cr _).
    - apply fin_same.
    - exact (Nb ok2 ok3c eq_refl). }
  apply (JG_client NoDriftStep (BothStep RefusalStep CloseOn408) cl2 origin_idle ok3c ok4 (os3 m) [os3 m; os2 m; os1 m; sfresh] G6).
  - exact (K_final cl2 ok3c oq [] HFMultiEx.r408 [] CClose (or_introl eq_refl) eq_refl Cs eq_refl).
  - exact (Cr _).
  - apply fin_same.
  - intros (_ & _ & E). pose proof (f_equal c_mode E) as Em. vm_compute in Em. discriminate Em.
Qed.

Theorem opts_keep : exists m, DomKeep cl2 origin_idle (ok4, os3 m) [os3 m; os2 m; os1 m; sfresh].
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am). exists m.
  split; [cbn [k_lim origin_idle]; exact no_limits_ok|exact (opts_path m Am)].
Qed.

Theorem opts_should : exists m, DomShould cl2 origin_idle (ok4, os3 m) [os3 m; os2 m; os1 m; sfresh].
Proof.
  destruct opts_keep as (m & K). exists m. split; [exact K|exact I].
Qed.

(** ** HS510: so the SHOULD domain does not give [Safe] either *)

Theorem dom_should_safe_no g : exists m o wv rv,
  DomShould cl2 origin_idle (ok4, os3 m) [os3 m; os2 m; os1 m; sfresh] /\
  c_sent ok4 = [oq] /\
  RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of ok4)) /\
  RHccI.ir o = map (vrow (qvf cxh g)) (ir_of ok4 (os3 m)) /\
  RHccI.ic o = ic_ev l_opts /\
  HCCv1.Gap (one o [] true [((0, length HFMultiEx.t408), 408)] wv rv) /\
  ~ HCCv1.Safe (one o [] true [((0, length HFMultiEx.t408), 408)] wv rv).
Proof.
  destruct opts_should as (m & S).
  assert (R : ExecBase cl2 origin_idle ok4 (os3 m)).
  { exact (exec_policy_base cl2 origin_idle ok4 (os3 m) _ (dom_should_policy cl2 origin_idle (ok4, os3 m) _ S)). }
  destruct (opts_gap_at g m R) as (Eiw & Eir & Gp).
  exists m, (oidle (qvf cxh g oq) (qspan ok4 0) (0, length HFMultiEx.t408)),
    [((0, length HFMultiEx.t408), rv_conn true true HFMultiEx.r408)],
    [((0, length HFMultiEx.t408), rv_of (req_method oq) true true HFMultiEx.r408)].
  split; [exact S|]. split; [reflexivity|]. split; [exact Eiw|]. split; [exact Eir|].
  split; [rewrite opts_ic_ev; reflexivity|]. split; [exact Gp|].
  destruct (HCCv1.verdicts_disjoint (one (oidle (qvf cxh g oq) (qspan ok4 0) (0, length HFMultiEx.t408)) []
              true [((0, length HFMultiEx.t408), 408)]
              [((0, length HFMultiEx.t408), rv_conn true true HFMultiEx.r408)]
              [((0, length HFMultiEx.t408), rv_of (req_method oq) true true HFMultiEx.r408)]))
    as (_ & Nsg & _).
  intros Sf. exact (Nsg (conj Sf Gp)).
Qed.

(** Since [HSFixed.DomShould] is the narrowest layer, the same run gives
    the verdict in the two layers between it and [ExecBase]. *)
Corollary policy_safe_no (g : request -> nat) : exists m o wv rv,
  ExecPolicy cl2 origin_idle (ok4, os3 m) [os3 m; os2 m; os1 m; sfresh] /\
  ExecRfc cl2 origin_idle (ok4, os3 m) [os3 m; os2 m; os1 m; sfresh] /\
  RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of ok4)) /\
  RHccI.ic o = ic_ev l_opts /\
  HCCv1.Gap (one o [] true [((0, length HFMultiEx.t408), 408)] wv rv) /\
  ~ HCCv1.Safe (one o [] true [((0, length HFMultiEx.t408), 408)] wv rv).
Proof.
  destruct (dom_should_safe_no g) as (m & o & wv & rv & S & _ & Ew & _ & Ec & Gp & Ns).
  pose proof (dom_should_policy cl2 origin_idle (ok4, os3 m) _ S) as P.
  exists m, o, wv, rv.
  split; [exact P|]. split; [exact (exec_policy_rfc cl2 origin_idle (ok4, os3 m) _ P)|].
  split; [exact Ew|]. split; [exact Ec|]. split; [exact Gp|exact Ns].
Qed.
