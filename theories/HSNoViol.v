(** * HS-V-C, HS601 to HS605 (file HSNoViol): ruling out [HCCv1.Viol],
      conditionally, with the conditions sorted

    The main proposition asks for [HCCv1.Viol] to be ruled out on every
    execution of [HSFinal.DomRange].  [HSPrefix.tail_noviol] shows that
    this needs strictly less than [HCCv1.Safe]: no completeness condition,
    no [RHccI.ObsWF], no [RHop5.OneTail], no [RHop5.FunR] - only
    [RResolve.Resolves0], the candidate's judgement on the stripped
    history, [RResolve.StatOK], [RResolve.FinalOK] and [RResp5.Agree].

    This file puts those five on the run, each from the narrowest source
    HS591-HS600 found for it:

    - [RResolve.Resolves0] from [HSPre.resolves_pre_run] ([reads] only at
      the state before the last record);
    - [RResolve.StatOK] from [HSSides.server_statok] (the server's layout
      alone);
    - [RResolve.FinalOK] from [finalok_pre_range] below, which is
      [HSFinal.finalok_of_run_range] with [reads] moved to the earlier
      state as well;
    - the other two, [RHccI.HCCI qok (strip o cpre)] and
      [RResp5.Agree rokc (wv, rv)], stay as named hypotheses, and both are
      conditions about the candidate, not about the protocol.  That is
      said plainly here and in the report.

    [dom_range_noviol] is the theorem, [after_noviol] the execution that
    satisfies every one of its premises.  No axiom; no file of this line
    or of HF is changed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSLayers HSShould HSBoth HSAfter HSPrefix HSResolve HSDomRun HSNeeded HSStatus HSFinal HSLow HSRegress HSLayout HSSeam HSCond HSPre HSSides.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** [RResolve.FinalOK] with [reads] at the earlier state

    [FinalOK] speaks about [cpre] and the status table only, so the state
    the run ends in does not enter it at all: the archive it reads is the
    one the earlier state already had. *)

Theorem finalok_pre_run c d l0 k0 s0 (cpre : list (nat * (nat * nat))) (i : nat)
                        (sts : list ((nat * nat) * nat)) :
  STRun c d l0 (k0, s0) -> Framings k0 s0 -> reads k0 -> i <= c_owner k0 ->
  ic_ev l0 = cpre ->
  (forall j sp' st, j < i -> lastr (RHccI.recs_at cpre j) = Some sp' -> In (sp', st) sts ->
     exists ws r n, nth_error (vgroups s0) j = Some ws /\ nth_error ws n = Some r /\
       S n = length (RHccI.recs_at cpre j) /\ st = rsp_status r) ->
  (forall j ws r n, j < i -> nth_error (vgroups s0) j = Some ws -> nth_error ws n = Some r ->
     100 <= rsp_status r /\ rsp_status r <> 101) ->
  FinalOK cpre i sts.
Proof.
  intros T F Rk Lo Ec Ht Hr j sp' st Lj El I.
  destruct (Ht j sp' st Lj El I) as (ws & r & n & Nw & Nr & Ln & Est).
  rewrite <- Ec in El, Ln.
  destruct (last_record_final c d l0 k0 s0 j sp' T F Rk ltac:(lia) El)
    as (ws0 & r0 & n0 & Nw0 & Nr0 & Ln0 & Hi).
  rewrite Nw in Nw0. injection Nw0 as <-.
  assert (En : n = n0) by lia. subst n0.
  rewrite Nr in Nr0. injection Nr0 as <-.
  destruct (Hr j ws r n Lj Nw Nr) as (L1 & N1).
  rewrite Est. exact (final_status (rsp_status r) L1 N1 Hi).
Qed.

(** The range half comes from [HSFinal.DomRange], as before; the last step
    of these runs is the client's, so the groups it speaks about are the
    ones the earlier state already had. *)
Corollary finalok_pre_range c d l0 k0 s0 k s ss (cpre : list (nat * (nat * nat))) (i : nat)
                            (sts : list ((nat * nat) * nat)) :
  DomRange c d (k, s) ss ->
  STRun c d l0 (k0, s0) -> Framings k0 s0 -> reads k0 -> i <= c_owner k0 ->
  ic_ev l0 = cpre -> vgroups s0 = vgroups s ->
  (forall j sp' st, j < i -> lastr (RHccI.recs_at cpre j) = Some sp' -> In (sp', st) sts ->
     exists ws r n, nth_error (vgroups s) j = Some ws /\ nth_error ws n = Some r /\
       S n = length (RHccI.recs_at cpre j) /\ st = rsp_status r) ->
  (forall j ws r n, j < i -> nth_error (vgroups s) j = Some ws -> nth_error ws n = Some r ->
     rsp_status r <> 101) ->
  FinalOK cpre i sts.
Proof.
  intros D T F Rk Lo Ec Eg Ht H101.
  apply (finalok_pre_run c d l0 k0 s0 cpre i sts T F Rk Lo Ec).
  - intros j sp' st Lj El I. rewrite <- Eg in Ht. exact (Ht j sp' st Lj El I).
  - intros j ws r n Lj Nw Nr. rewrite Eg in Nw.
    split; [exact (dom_range_status c d (k, s) ss j ws r n D Nw Nr)
           |exact (H101 j ws r n Lj Nw Nr)].
Qed.

(** ** HS601 to HS605: [HCCv1.Viol] ruled out, conditionally

    Every premise below is one of five kinds, and the report lists them in
    that order:

    - what [HSFinal.DomRange] itself gives: the status range, both sides at
      [HFContext.Should];
    - the shape of the execution: the connection's own response is the
      last record, filed under the request after the ones the server read;
    - proof-technical: [HFMulti.Framings] and [SORead.STRun] at the earlier
      state, the server's layout, the non-empty texts;
    - what [RResolve.FinalOK] still needs beyond the domain: the earlier
      statuses are the server's own and none is a 101;
    - conditions about the candidate itself: [RHccI.HCCI qok (strip o cpre)]
      and [RResp5.Agree rokc (wv, rv)].  These two are not protocol
      obligations, and they are the honest remainder of this theorem. *)

Theorem dom_range_noviol
    (cx : HFTargetUri.inbound) (g : request -> nat) (meth : bytes)
    c d l0 k0 s0 l k s ss (ts : list bytes) (sts : list ((nat * nat) * nat))
    (cpre : list (nat * (nat * nat))) (i n : nat) (sp : nat * nat)
    (wv rv : list ((nat * nat) * rview)) :
  (* the domain *)
  DomRange c d (k, s) ss ->
  (* the earlier state, where [reads] is asked *)
  STRun c d l0 (k0, s0) -> Framings k0 s0 -> reads k0 ->
  i <= c_owner k0 -> i <= s_done s0 -> ic_ev l0 = cpre -> vgroups s0 = vgroups s ->
  (* the state the run ends in: shape only *)
  STRun c d l (k, s) ->
  i = length (ir_of k s) -> i < length (iw_of k) ->
  length (got_of i (c_got k)) = 1 -> ic_ev l = cpre ++ [(i, sp)] ->
  (* the server's own layout, and the tail row is the connection's 408 *)
  ServerLayout meth s ts sts -> Forall (fun t => t <> []) ts ->
  nth_error sts n = Some (sp, 408) ->
  (* what [FinalOK] still needs beyond the domain *)
  (forall j sp' st, j < i -> lastr (RHccI.recs_at cpre j) = Some sp' -> In (sp', st) sts ->
     exists ws r n', nth_error (vgroups s) j = Some ws /\ nth_error ws n' = Some r /\
       S n' = length (RHccI.recs_at cpre j) /\ st = rsp_status r) ->
  (forall j ws r n', j < i -> nth_error (vgroups s) j = Some ws -> nth_error ws n' = Some r ->
     rsp_status r <> 101) ->
  exists gtab, forall o : @RHccI.iobs qview,
    RHccI.iw o = Some (map (vrow (qvf cx g)) (iw_of k)) ->
    RHccI.ir o = map (vrow (qvf cx g)) (ir_of k s) ->
    RHccI.ip o = None ->
    RHccI.ic o = cpre ++ [(i, sp)] ->
    RHccI.ig o = gtab ++ [(sp, None)] ->
    (* the two conditions about the candidate *)
    RHccI.HCCI qok (strip o cpre) -> Agree rokc (wv, rv) ->
    ~ HCCv1.Viol (one o [] true sts wv rv).
Proof.
  intros Dr T0 F0 Rk Lo Ld Ec0 Eg T Ei Lw Lg1 Ec L Ne Es Hcorr H101.
  assert (So : StatOK sts sp)
    by exact (server_statok meth s ts sts L Ne n sp Es).
  assert (Fo : FinalOK cpre i sts)
    by exact (finalok_pre_range c d l0 k0 s0 k s ss cpre i sts Dr T0 F0 Rk Lo Ec0 Eg Hcorr H101).
  destruct (resolves_pre_run cx g c d l0 k0 s0 l k s cpre i sp
              T0 F0 Rk Lo Ld Ec0 T Ei Lw Lg1 Ec) as (gtab & _ & Hres).
  exists gtab. intros o Ew Er Ip Eic Eig Hc Ag.
  exact (tail_noviol o cpre i sp sts wv rv (Hres o Ew Er Ip Eic Eig) Hc So Fo Ag).
Qed.

(** ** The run of HS516 with the idle method fixed, so that the premises
       above are all about one and the same execution

    [HSDomRun.after_path] leaves the idle method existential, and
    [HFMulti.Framings] needs it not to be HEAD.  The path is replayed here
    with the empty method, which [HSCond.answers_for_nil] allows, so that
    the domain membership and [HSPre.after_pre_run] speak about the same
    run.  HSDomRun.v itself is not touched. *)

Theorem after_path_nil :
  JPathG AnyStep RefusalStep cl2 origin_idle (ak8, as7 []) (ss_after []).
Proof.
  pose proof answers_for_nil as Am.
  assert (V : ReqOctets strict gu gq false)
    by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (Rq : forall z, Req lenient_req (gu ++ z) gq z false)
    by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ V) z)).
  assert (G : MayGoOn false gq false) by (split; [reflexivity|exact (kept_req _ _ _ (Rq []))]).
  assert (U : RspOctets rstrict (B "GET") ok3 ok3_r CKeep).
  { pose proof (resp_exec_sound rstrict false 200 (B "GET") ok3 ok3_r [] CKeep ltac:(vm_compute; reflexivity)) as R.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. }
  assert (Wr : Replied (Took gq) [ok3_r] ok3 CKeep)
    by (exists false; apply W_final; [exact U|reflexivity|discriminate]).
  assert (U8 : RspOctets rstrict (B "GET") HFMultiEx.t408 HFMultiEx.r408 CClose).
  { pose proof (resp_exec_sound rstrict false 200 (B "GET") HFMultiEx.t408 HFMultiEx.r408 [] CClose ltac:(vm_compute; reflexivity)) as R.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. }
  assert (Wr8 : Replied (Idled []) [HFMultiEx.r408] HFMultiEx.t408 CClose).
  { exists HFMultiEx.r408, false. split; [reflexivity|]. split; [reflexivity|].
    apply bare_refusal. cbn [In]. tauto. }
  assert (Cs : forall z, ClientSays RoleUA EOpen (B "GET") (ok3 ++ z) (CRead ok3_r z CKeep)).
  { intros z. apply CS_read.
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) z)). }
  assert (Cs8 : ClientSays RoleUA EOpen (B "GET") HFMultiEx.t408 (CRead HFMultiEx.r408 [] CClose)).
  { apply CS_read. rewrite <- (app_nil_r HFMultiEx.t408).
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U8 false) [])). }
  assert (C0 : forall a, Begins ([] : bytes) a) by (intros a; exists a; reflexivity).
  assert (Cr : forall a : bytes, Begins a a) by (intros a; exists []; symmetry; apply app_nil_r).
  assert (Cg : Begins gu (gu ++ gu)) by (exists gu; reflexivity).
  (* the first exchange *)
  assert (P1 : JPathG AnyStep RefusalStep cl2 origin_idle (ak1, sfresh) [sfresh]).
  { exact (JG_client AnyStep RefusalStep cl2 origin_idle cfresh ak1 sfresh [sfresh]
             (JG_here AnyStep RefusalStep cl2 origin_idle)
             (K_start cl2 cfresh gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity))
             (C0 _) (fin_same _ _ _ _) I). }
  assert (P2 : JPathG AnyStep RefusalStep cl2 origin_idle (ak2, sfresh) [sfresh]).
  { exact (JG_client AnyStep RefusalStep cl2 origin_idle ak1 ak2 sfresh [sfresh] P1
             (K_write cl2 ak1 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
             (C0 _) (fin_same _ _ _ _) I). }
  assert (P3 : JPathG AnyStep RefusalStep cl2 origin_idle (ak2, as1) [as1; sfresh]).
  { exact (JG_server AnyStep RefusalStep cl2 origin_idle ak2 sfresh as1 [sfresh] P2
             (W_arrive origin_idle sfresh gu eq_refl ltac:(discriminate))
             (Cr _) (fin_same _ _ _ _) (proj1 (refusal_quiet origin_idle sfresh as1 eq_refl))). }
  assert (P4 : JPathG AnyStep RefusalStep cl2 origin_idle (ak2, as2) [as2; as1; sfresh]).
  { pose proof (Rq []) as R0. rewrite app_nil_r in R0.
    refine (JG_server AnyStep RefusalStep cl2 origin_idle ak2 as1 as2 [as1; sfresh] P3
             (W_take origin_idle as1 (Took gq) Reading [] false eq_refl
                (R1_take _ _ _ _ _ _ _ _ R0 (or_intror (conj eq_refl G))) _)
             (Cr _) (fin_same _ _ _ _) (refusal_took origin_idle as1 as2 gq eq_refl)).
    apply E_took; [intros N; destruct (N (proj2 G))|discriminate]. }
  assert (P5 : JPathG AnyStep RefusalStep cl2 origin_idle (ak2, as3) [as3; as2; as1; sfresh]).
  { refine (JG_server AnyStep RefusalStep cl2 origin_idle ak2 as2 as3 [as2; as1; sfresh] P4
             (W_answer origin_idle as2 (Took gq) [ok3_r] ok3 CKeep false eq_refl eq_refl eq_refl Wr
                ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate)
                (fun X => ltac:(discriminate X)))
             (Cr _) (fin_same _ _ _ _) (proj1 (refusal_quiet origin_idle as2 as3 eq_refl))).
    intros _ E. discriminate E. }
  assert (P6 : JPathG AnyStep RefusalStep cl2 origin_idle (ak2, as4) [as4; as3; as2; as1; sfresh]).
  { exact (JG_server AnyStep RefusalStep cl2 origin_idle ak2 as3 as4 [as3; as2; as1; sfresh] P5
             (W_write origin_idle as3 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl))
             (Cr _) (fin_same _ _ _ _) (proj1 (refusal_quiet origin_idle as3 as4 eq_refl))). }
  assert (P7 : JPathG AnyStep RefusalStep cl2 origin_idle (ak3, as4) [as4; as3; as2; as1; sfresh]).
  { exact (JG_client AnyStep RefusalStep cl2 origin_idle ak2 ak3 as4 [as4; as3; as2; as1; sfresh] P6
             (K_arrive cl2 ak2 ok3 eq_refl ltac:(discriminate))
             (Cr _) (fin_same _ _ _ _) I). }
  assert (P8 : JPathG AnyStep RefusalStep cl2 origin_idle (ak4, as4) [as4; as3; as2; as1; sfresh]).
  { pose proof (Cs []) as C1. rewrite app_nil_r in C1.
    exact (JG_client AnyStep RefusalStep cl2 origin_idle ak3 ak4 as4 [as4; as3; as2; as1; sfresh] P7
             (K_final cl2 ak3 gq [] ok3_r [] CKeep (or_introl eq_refl) eq_refl C1 eq_refl)
             (Cr _) (fin_same _ _ _ _) I). }
  (* the second request, which the server never reads *)
  assert (P9 : JPathG AnyStep RefusalStep cl2 origin_idle (ak5, as4) [as4; as3; as2; as1; sfresh]).
  { exact (JG_client AnyStep RefusalStep cl2 origin_idle ak4 ak5 as4 [as4; as3; as2; as1; sfresh] P8
             (K_start cl2 ak4 gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity))
             (Cr _) (fin_same _ _ _ _) I). }
  assert (P10 : JPathG AnyStep RefusalStep cl2 origin_idle (ak6, as4) [as4; as3; as2; as1; sfresh]).
  { exact (JG_client AnyStep RefusalStep cl2 origin_idle ak5 ak6 as4 [as4; as3; as2; as1; sfresh] P9
             (K_write cl2 ak5 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
             (Cr _) (fin_same _ _ _ _) I). }
  (* the connection's own 408 *)
  assert (P11 : JPathG AnyStep RefusalStep cl2 origin_idle (ak6, as5 []) [as5 []; as4; as3; as2; as1; sfresh]).
  { exact (JG_server AnyStep RefusalStep cl2 origin_idle ak6 as4 (as5 []) [as4; as3; as2; as1; sfresh] P10
             (W_take origin_idle as4 (Idled []) Halted [] true eq_refl (R1_idle _ _ _ [] [] eq_refl)
                (E_idle origin_idle EOpen [] [] eq_refl I Am))
             Cg (fin_same _ _ _ _) (refusal_idled origin_idle as4 (as5 []) [] eq_refl)). }
  assert (P12 : JPathG AnyStep RefusalStep cl2 origin_idle (ak6, as6 []) [as6 []; as5 []; as4; as3; as2; as1; sfresh]).
  { refine (JG_server AnyStep RefusalStep cl2 origin_idle ak6 (as5 []) (as6 []) [as5 []; as4; as3; as2; as1; sfresh] P11
             (W_answer origin_idle (as5 []) (Idled []) [HFMultiEx.r408] HFMultiEx.t408 CClose true eq_refl eq_refl eq_refl Wr8
                ltac:(discriminate) ltac:(auto) ltac:(auto) _ ltac:(discriminate)
                (fun X => ltac:(discriminate X)))
             Cg (fin_same _ _ _ _) (proj1 (refusal_quiet origin_idle (as5 []) (as6 []) eq_refl))).
    intros _ _. vm_compute. reflexivity. }
  assert (P13 : JPathG AnyStep RefusalStep cl2 origin_idle (ak6, as7 []) (ss_after [])).
  { exact (JG_server AnyStep RefusalStep cl2 origin_idle ak6 (as6 []) (as7 []) [as6 []; as5 []; as4; as3; as2; as1; sfresh] P12
             (W_write origin_idle (as6 []) HFMultiEx.t408 [] (eq_sym (app_nil_r _)) (or_intror (or_introl eq_refl)))
             Cg (fin_same _ _ _ _) (proj1 (refusal_quiet origin_idle (as6 []) (as7 []) eq_refl))). }
  assert (P14 : JPathG AnyStep RefusalStep cl2 origin_idle (ak7, as7 []) (ss_after [])).
  { exact (JG_client AnyStep RefusalStep cl2 origin_idle ak6 ak7 (as7 []) (ss_after []) P13
             (K_arrive cl2 ak6 HFMultiEx.t408 eq_refl ltac:(discriminate))
             (Cr _) (fin_same _ _ _ _) I). }
  exact (JG_client AnyStep RefusalStep cl2 origin_idle ak7 ak8 (as7 []) (ss_after []) P14
           (K_final cl2 ak7 gq [] HFMultiEx.r408 [] CClose (or_introl eq_refl) eq_refl Cs8 eq_refl)
           (Cr _) (fin_same _ _ _ _) I).
Qed.

Corollary after_dom_range_nil : DomRange cl2 origin_idle (ak8, as7 []) (ss_after []).
Proof.
  split; [split; [split; [exact no_limits_ok|exact after_path_nil]|split; [exact I|exact I]]|].
  apply (range_said_two (as7 []) ok3_r HFMultiEx.r408); try reflexivity; vm_compute; lia.
Qed.

(** ** The premises are satisfiable: HS516's run meets every one of them

    [after_dom_range_noviol] is [dom_range_noviol] applied to the
    200-then-408 run, with all seventeen premises discharged.  So the
    conditional theorem is not vacuous, and the two conditions it leaves
    are the only ones a verdict on this execution still waits on. *)

Lemma after_vgroups : vgroups (as7 []) = [[ok3_r]; [HFMultiEx.r408]].
Proof. reflexivity. Qed.

Lemma after_corr : forall j sp' st, j < 1 ->
  lastr (RHccI.recs_at [(0, sp200)] j) = Some sp' -> In (sp', st) sts_after ->
  exists ws r n', nth_error (vgroups (as7 [])) j = Some ws /\ nth_error ws n' = Some r /\
    S n' = length (RHccI.recs_at [(0, sp200)] j) /\ st = rsp_status r.
Proof.
  intros j sp' st Lj El I. assert (j = 0) as -> by lia.
  vm_compute in El. injection El as <-.
  exists [ok3_r], ok3_r, 0.
  split; [reflexivity|]. split; [reflexivity|].
  split; [vm_compute; reflexivity|].
  destruct I as [E|[E|[]]].
  - inversion E. vm_compute. reflexivity.
  - exfalso. exact (sp_neq (eq_sym (f_equal fst E))).
Qed.

Lemma after_no101 : forall j ws r n', j < 1 ->
  nth_error (vgroups (as7 [])) j = Some ws -> nth_error ws n' = Some r ->
  rsp_status r <> 101.
Proof.
  intros j ws r n' Lj Nw Nr. assert (j = 0) as -> by lia.
  rewrite after_vgroups in Nw. cbn in Nw. injection Nw as <-.
  destruct n' as [|n']; cbn in Nr; [|rewrite nth_error_nil in Nr; discriminate Nr].
  injection Nr as <-. vm_compute. discriminate.
Qed.

Theorem after_dom_range_noviol (cx : HFTargetUri.inbound) (g : request -> nat) :
  exists gtab, forall o : @RHccI.iobs qview,
    RHccI.iw o = Some (map (vrow (qvf cx g)) (iw_of ak8)) ->
    RHccI.ir o = map (vrow (qvf cx g)) (ir_of ak8 (as7 [])) ->
    RHccI.ip o = None ->
    RHccI.ic o = [(0, sp200)] ++ [(1, sp408)] ->
    RHccI.ig o = gtab ++ [(sp408, None)] ->
    RHccI.HCCI qok (strip o [(0, sp200)]) -> Agree rokc (wv_after, rv_after) ->
    ~ HCCv1.Viol (one o [] true sts_after wv_after rv_after).
Proof.
  apply (dom_range_noviol cx g (B "GET") cl2 origin_idle l_pre ak7 (as7 []) l_after ak8 (as7 [])
           (ss_after []) [ok3; HFMultiEx.t408] sts_after [(0, sp200)] 1 1 sp408 wv_after rv_after).
  - exact after_dom_range_nil.
  - exact (proj1 after_pre_run).
  - exact after_framings.
  - exact ak7_reads.
  - rewrite ak7_owner. lia.
  - rewrite as7_done. lia.
  - exact pre_ic.
  - reflexivity.
  - exact (proj2 after_pre_run).
  - rewrite (after_ir []). reflexivity.
  - rewrite after_iw. cbn [length]. lia.
  - exact after_got1.
  - exact after_ic.
  - exact (after_server_layout []).
  - repeat constructor; vm_compute; discriminate.
  - vm_compute. reflexivity.
  - exact after_corr.
  - exact after_no101.
Qed.

(** And the verdict itself on that run's own observation: with the table
    of origins the run builds, [HCCv1.Viol] is ruled out. *)

Corollary after_finalok_pre : FinalOK [(0, sp200)] 1 sts_after.
Proof.
  exact (finalok_pre_range cl2 origin_idle l_pre ak7 (as7 []) ak8 (as7 []) (ss_after [])
           [(0, sp200)] 1 sts_after after_dom_range_nil (proj1 after_pre_run) after_framings
           ak7_reads ltac:(rewrite ak7_owner; lia) pre_ic eq_refl after_corr after_no101).
Qed.

Theorem after_noviol (cx : HFTargetUri.inbound) (g : request -> nat) :
  ~ HCCv1.Viol (one (oafter (qvf cx g gq)) [] true sts_after wv_after rv_after).
Proof.
  apply (tail_noviol (oafter (qvf cx g gq)) [(0, sp200)] 1 sp408 sts_after wv_after rv_after).
  - exact (after_resolves_run cx g).
  - exact (proj1 (RHccI.hccix_nil qok _) (after_strip _)).
  - exact (after_statok_server []).
  - exact after_finalok_pre.
  - exact after_agree.
Qed.
