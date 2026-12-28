(** * HS-V-C, HS606 to HS610 (file HSConverge): the convergence review of
      the main proposition

    The five questions the review asked to answer, with what can be stated
    formally stated here and the rest in docs/hs-v-c-converge-v1.md.

    The one that needed proving is the fourth: which execution classes the
    target subdomain leaves out.  Two of the conditions that looked like
    a narrowing turn out to be consequences of HF's own rules whenever the
    connection's own response says close, which is what HF's writer rule
    for a bare refusal produces ([HFServerConn.bare_refusal]):

    - [said_close_last]: the group that says close is the last group the
      server finished, so "the connection-level response is at the end" is
      not an extra restriction;
    - [HSPre.told_not_reads]: the client that filed it is outside
      [HFClientConn.reads], so the route of HS591-HS605 is the only route
      there, not a convenient one.

    [tail_shape_from_close] puts the two together, and
    [converge_witness] is the non-emptiness the first question asks for.
    No axiom; no file of this line or of HF is changed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSLayers HSShould HSBoth HSAfter HSPrefix HSResolve HSDomRun HSNeeded HSStatus HSFinal HSLow HSRegress HSLayout HSSeam HSCond HSPre HSSides HSNoViol.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** The fourth question: the shape of the target subdomain is HF's own

    A response that says close is the last group the server finished, and
    its mode is [HFServerConn.Halted].  This is [HFServerConn.close_said_closes]
    read off a joint run. *)

Theorem said_close_last c d k s i ws r :
  JRun c d jfresh (k, s) ->
  nth_error (s_said s) i = Some ws -> In r ws -> says_close (rsp_fields r) = true ->
  S i = s_done s /\ s_mode s = Halted.
Proof.
  intros R N I0 C.
  destruct (conn_ends c d k s R) as (_ & Rs & _).
  destruct (close_said_closes d s i ws r Rs N I0 C) as (E & M & _).
  split; [exact E|exact M].
Qed.

Corollary said_close_last_run c d l k s i ws r :
  STRun c d l (k, s) ->
  nth_error (s_said s) i = Some ws -> In r ws -> says_close (rsp_fields r) = true ->
  S i = s_done s /\ s_mode s = Halted.
Proof.
  intros T. exact (said_close_last c d k s i ws r (steady_run _ _ _ (strun_steady _ _ _ _ T))).
Qed.

(** Both halves of the shape at once: where the client has filed a
    response that says close and the server wrote it in group [i], that
    group is the last the server finished and the client is outside
    [HFClientConn.reads].  So neither "at the end" nor "read the archive
    earlier" is a choice this line made. *)
Theorem tail_shape_from_close c d l k s i ws r j :
  STRun c d l (k, s) ->
  nth_error (s_said s) i = Some ws -> In r ws -> says_close (rsp_fields r) = true ->
  In (j, r) (c_got k) ->
  S i = s_done s /\ s_mode s = Halted /\ ~ reads k.
Proof.
  intros T N I0 C Ig.
  destruct (said_close_last_run c d l k s i ws r T N I0 C) as (E & M).
  split; [exact E|]. split; [exact M|].
  destruct (conn_ends c d k s (steady_run _ _ _ (strun_steady _ _ _ _ T))) as (Rk & _).
  exact (told_not_reads c k j r (krun_inv c cfresh k (cfresh_inv c) Rk) Ig C).
Qed.

(** ** The first question: the run-level conditional theorem is not vacuous

    One execution of [HSFinal.DomRange], with its own labels, on whose
    observation [HCCv1.Viol] is ruled out, and whose five obligations all
    come from the run or from the server alone. *)

Theorem converge_witness (cx : HFTargetUri.inbound) (g : request -> nat) :
  DomRange cl2 origin_idle (ak8, as7 []) (ss_after []) /\
  STRun cl2 origin_idle l_after (ak8, as7 []) /\
  ic_ev l_after = [(0, sp200)] ++ [(1, sp408)] /\
  Resolves0 (oafter (qvf cx g gq)) true [(0, sp200)] 1 sp408 /\
  StatOK sts_after sp408 /\
  FinalOK [(0, sp200)] 1 sts_after /\
  ~ HCCv1.Viol (one (oafter (qvf cx g gq)) [] true sts_after wv_after rv_after).
Proof.
  split; [exact after_dom_range_nil|].
  split; [exact (proj2 after_pre_run)|].
  split; [exact after_ic|].
  split; [exact (after_resolves_run cx g)|].
  split; [exact (after_statok_server [])|].
  split; [exact after_finalok_pre|exact (after_noviol cx g)].
Qed.

(** The same run also shows the subdomain's shape is met the way
    [tail_shape_from_close] describes: the 408 the server wrote in group 1
    says close, so that group is the last it finished and the client that
    filed it is closed. *)
Theorem after_tail_shape :
  S 1 = s_done (as7 []) /\ s_mode (as7 []) = Halted /\ ~ reads ak8.
Proof.
  exact (tail_shape_from_close cl2 origin_idle l_after ak8 (as7 []) 1 [HFMultiEx.r408]
           HFMultiEx.r408 1 (proj2 after_pre_run) eq_refl (or_introl eq_refl)
           r408_says_close (or_intror (or_introl eq_refl))).
Qed.

(** ** The 101 condition is closed on the target subdomain

    The review of HS-F235 found that a 101 switches the connection away
    from HTTP/1.1, so it cannot sit inside an earlier complete exchange.
    HF states that as an invariant on the server: [HSFinal.no101_group]
    gives [status <> 101] for every group with [S j < s_done s], and says
    the case it leaves open is [S j = s_done s].

    On the target subdomain that open case is the connection's own group
    and nothing else: [said_close_last] puts that group at
    [S i = s_done s], so every earlier group [j < i] has
    [S j < s_done s].  [RResolve.FinalOK] only ever looks at [j < i].  So
    the 101 condition, which HS601-HS605 still carried as a hypothesis, is
    discharged here for every execution of this shape. *)

Theorem no101_earlier c d l k s (i j : nat) ws r :
  STRun c d l (k, s) -> S i = s_done s -> j < i ->
  nth_error (vgroups s) j = Some ws -> In r ws -> rsp_status r <> 101.
Proof.
  intros T Ei Lj N I0.
  exact (no101_group c d k s j ws r (strun_steady _ _ _ _ T) N ltac:(lia) I0).
Qed.

Corollary no101_of_close c d l k s i j ws wsi ri r :
  STRun c d l (k, s) ->
  nth_error (s_said s) i = Some wsi -> In ri wsi -> says_close (rsp_fields ri) = true ->
  j < i -> nth_error (vgroups s) j = Some ws -> In r ws -> rsp_status r <> 101.
Proof.
  intros T Ni Ii Ci Lj N I0.
  exact (no101_earlier c d l k s i j ws r T
           (proj1 (said_close_last_run c d l k s i wsi ri T Ni Ii Ci)) Lj N I0).
Qed.

(** So [HSNoViol.dom_range_noviol] holds with the 101 premise dropped, as
    long as the connection's own group is the last the server finished -
    which, by [said_close_last], is what saying close already means. *)

Theorem dom_range_noviol_closed
    (cx : HFTargetUri.inbound) (g : request -> nat) (meth : bytes)
    c d l0 k0 s0 l k s ss (ts : list bytes) (sts : list ((nat * nat) * nat))
    (cpre : list (nat * (nat * nat))) (i n : nat) (sp : nat * nat)
    (wv rv : list ((nat * nat) * rview)) :
  DomRange c d (k, s) ss ->
  STRun c d l0 (k0, s0) -> Framings k0 s0 -> reads k0 ->
  i <= c_owner k0 -> i <= s_done s0 -> ic_ev l0 = cpre -> vgroups s0 = vgroups s ->
  STRun c d l (k, s) ->
  i = length (ir_of k s) -> i < length (iw_of k) ->
  length (got_of i (c_got k)) = 1 -> ic_ev l = cpre ++ [(i, sp)] ->
  ServerLayout meth s ts sts -> Forall (fun t => t <> []) ts ->
  nth_error sts n = Some (sp, 408) ->
  (forall j sp' st, j < i -> lastr (RHccI.recs_at cpre j) = Some sp' -> In (sp', st) sts ->
     exists ws r n', nth_error (vgroups s) j = Some ws /\ nth_error ws n' = Some r /\
       S n' = length (RHccI.recs_at cpre j) /\ st = rsp_status r) ->
  (* in place of the 101 premise: the connection's own group is the last
     the server finished, which [said_close_last] gets from the protocol *)
  S i = s_done s ->
  exists gtab, forall o : @RHccI.iobs qview,
    RHccI.iw o = Some (map (vrow (qvf cx g)) (iw_of k)) ->
    RHccI.ir o = map (vrow (qvf cx g)) (ir_of k s) ->
    RHccI.ip o = None ->
    RHccI.ic o = cpre ++ [(i, sp)] ->
    RHccI.ig o = gtab ++ [(sp, None)] ->
    RHccI.HCCI qok (strip o cpre) -> Agree rokc (wv, rv) ->
    ~ HCCv1.Viol (one o [] true sts wv rv).
Proof.
  intros Dr T0 F0 Rk Lo Ld Ec0 Eg T Ei Lw Lg1 Ec L Ne Es Hcorr Ed.
  apply (dom_range_noviol cx g meth c d l0 k0 s0 l k s ss ts sts cpre i n sp wv rv
           Dr T0 F0 Rk Lo Ld Ec0 Eg T Ei Lw Lg1 Ec L Ne Es Hcorr).
  intros j ws r n' Lj Nw Nr.
  exact (no101_earlier c d l k s i j ws r T Ed Lj Nw (nth_error_In _ _ Nr)).
Qed.

(** On this line's run the new premise is the one [after_tail_shape]
    already read off the protocol. *)
Theorem after_noviol_closed (cx : HFTargetUri.inbound) (g : request -> nat) :
  exists gtab, forall o : @RHccI.iobs qview,
    RHccI.iw o = Some (map (vrow (qvf cx g)) (iw_of ak8)) ->
    RHccI.ir o = map (vrow (qvf cx g)) (ir_of ak8 (as7 [])) ->
    RHccI.ip o = None ->
    RHccI.ic o = [(0, sp200)] ++ [(1, sp408)] ->
    RHccI.ig o = gtab ++ [(sp408, None)] ->
    RHccI.HCCI qok (strip o [(0, sp200)]) -> Agree rokc (wv_after, rv_after) ->
    ~ HCCv1.Viol (one o [] true sts_after wv_after rv_after).
Proof.
  apply (dom_range_noviol_closed cx g (B "GET") cl2 origin_idle l_pre ak7 (as7 []) l_after ak8
           (as7 []) (ss_after []) [ok3; HFMultiEx.t408] sts_after [(0, sp200)] 1 1 sp408
           wv_after rv_after).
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
  - exact (proj1 after_tail_shape).
Qed.

(** ** HS-F254: the two states of the general theorem, related by real steps

    [dom_range_noviol] and [dom_range_noviol_closed] take two runs,
    [STRun c d l0 (k0, s0)] and [STRun c d l (k, s)], and ask for the
    correspondences between them ([ic_ev l0 = cpre], [ic_ev l = cpre ++
    [(i, sp)]], [vgroups s0 = vgroups s]) rather than for an execution
    relation.  Read literally, they therefore allow two separately
    reachable runs that happen to agree that way; nothing in the statement
    says that [(k, s)] continues [(k0, s0)], nor that [l0] is a prefix of
    [l].

    [STExt] is the labelled run relation between two states, and
    [strun_ext] says a run extended by it is a run of the concatenated
    labels.  [dom_range_noviol_step] is then the same conclusion with the
    second run replaced by an extension of the first, so the premise "the
    later state continues the earlier one by HF's own steps" is part of
    the statement, and [l0] is a prefix of [l] by construction. *)

Inductive STExt (c : ccfg) (d : scfg) : list jev -> cconn * sconn -> cconn * sconn -> Prop :=
| SE_here b : STExt c d [] b b
| SE_step ls b b' b'' : STExt c d ls b b' -> JStep c d b' b'' ->
    s_done (snd b'') <= length (c_sent (fst b'')) ->
    STExt c d (ls ++ [jlab b' b'']) b b''.

Theorem strun_ext c d l0 ls b0 b :
  STRun c d l0 b0 -> STExt c d ls b0 b -> STRun c d (l0 ++ ls) b.
Proof.
  intros T0 E. induction E as [b|ls b b' b'' _ IH H Dn].
  - rewrite app_nil_r. exact T0.
  - rewrite app_assoc. exact (ST_step c d (l0 ++ ls) b' b'' (IH T0) H Dn).
Qed.

Theorem dom_range_noviol_step
    (cx : HFTargetUri.inbound) (g : request -> nat) (meth : bytes)
    c d l0 k0 s0 ls l k s ss (ts : list bytes) (sts : list ((nat * nat) * nat))
    (cpre : list (nat * (nat * nat))) (i n : nat) (sp : nat * nat)
    (wv rv : list ((nat * nat) * rview)) :
  DomRange c d (k, s) ss ->
  STRun c d l0 (k0, s0) -> Framings k0 s0 -> reads k0 ->
  i <= c_owner k0 -> i <= s_done s0 -> ic_ev l0 = cpre -> vgroups s0 = vgroups s ->
  (* in place of a second, unrelated run: the later state continues the
     earlier one by HF's own steps, and [l0] is a prefix of [l] *)
  STExt c d ls (k0, s0) (k, s) -> l = l0 ++ ls ->
  i = length (ir_of k s) -> i < length (iw_of k) ->
  length (got_of i (c_got k)) = 1 -> ic_ev l = cpre ++ [(i, sp)] ->
  ServerLayout meth s ts sts -> Forall (fun t => t <> []) ts ->
  nth_error sts n = Some (sp, 408) ->
  (forall j sp' st, j < i -> lastr (RHccI.recs_at cpre j) = Some sp' -> In (sp', st) sts ->
     exists ws r n', nth_error (vgroups s) j = Some ws /\ nth_error ws n' = Some r /\
       S n' = length (RHccI.recs_at cpre j) /\ st = rsp_status r) ->
  S i = s_done s ->
  exists gtab, forall o : @RHccI.iobs qview,
    RHccI.iw o = Some (map (vrow (qvf cx g)) (iw_of k)) ->
    RHccI.ir o = map (vrow (qvf cx g)) (ir_of k s) ->
    RHccI.ip o = None ->
    RHccI.ic o = cpre ++ [(i, sp)] ->
    RHccI.ig o = gtab ++ [(sp, None)] ->
    RHccI.HCCI qok (strip o cpre) -> Agree rokc (wv, rv) ->
    ~ HCCv1.Viol (one o [] true sts wv rv).
Proof.
  intros Dr T0 F0 Rk Lo Ld Ec0 Eg Ex El Ei Lw Lg1 Ec L Ne Es Hcorr Ed.
  apply (dom_range_noviol_closed cx g meth c d l0 k0 s0 l k s ss ts sts cpre i n sp wv rv
           Dr T0 F0 Rk Lo Ld Ec0 Eg).
  - rewrite El. exact (strun_ext c d l0 ls (k0, s0) (k, s) T0 Ex).
  - exact Ei.
  - exact Lw.
  - exact Lg1.
  - exact Ec.
  - exact L.
  - exact Ne.
  - exact Es.
  - exact Hcorr.
  - exact Ed.
Qed.

(** On this line's run the extension is the single client step that files
    the connection's own 408 and closes, so the two states the conditional
    theorem speaks of are one execution. *)

Theorem after_ext :
  STExt cl2 origin_idle [JRec 1 (length ok3) (length ok3 + length HFMultiEx.t408)]
    (ak7, as7 []) (ak8, as7 []).
Proof.
  assert (U8 : RspOctets rstrict (B "GET") HFMultiEx.t408 HFMultiEx.r408 CClose).
  { pose proof (resp_exec_sound rstrict false 200 (B "GET") HFMultiEx.t408 HFMultiEx.r408 [] CClose ltac:(vm_compute; reflexivity)) as R.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. }
  assert (Cs8 : ClientSays RoleUA EOpen (B "GET") HFMultiEx.t408 (CRead HFMultiEx.r408 [] CClose)).
  { apply CS_read. rewrite <- (app_nil_r HFMultiEx.t408).
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U8 false) [])). }
  assert (E : [JRec 1 (length ok3) (length ok3 + length HFMultiEx.t408)]
              = [] ++ [jlab (ak7, as7 []) (ak8, as7 [])]) by (vm_compute; reflexivity).
  rewrite E.
  exact (SE_step cl2 origin_idle [] (ak7, as7 []) (ak7, as7 []) (ak8, as7 [])
           (SE_here _ _ _)
           (J_client cl2 origin_idle ak7 ak8 (as7 [])
              (K_final cl2 ak7 gq [] HFMultiEx.r408 [] CClose (or_introl eq_refl) eq_refl Cs8 eq_refl)
              ltac:(exists ([] : bytes); vm_compute; reflexivity) (fin_same _ _ _ _))
           ltac:(vm_compute; lia)).
Qed.

Theorem after_noviol_step (cx : HFTargetUri.inbound) (g : request -> nat) :
  exists gtab, forall o : @RHccI.iobs qview,
    RHccI.iw o = Some (map (vrow (qvf cx g)) (iw_of ak8)) ->
    RHccI.ir o = map (vrow (qvf cx g)) (ir_of ak8 (as7 [])) ->
    RHccI.ip o = None ->
    RHccI.ic o = [(0, sp200)] ++ [(1, sp408)] ->
    RHccI.ig o = gtab ++ [(sp408, None)] ->
    RHccI.HCCI qok (strip o [(0, sp200)]) -> Agree rokc (wv_after, rv_after) ->
    ~ HCCv1.Viol (one o [] true sts_after wv_after rv_after).
Proof.
  apply (dom_range_noviol_step cx g (B "GET") cl2 origin_idle l_pre ak7 (as7 [])
           [JRec 1 (length ok3) (length ok3 + length HFMultiEx.t408)] l_after ak8
           (as7 []) (ss_after []) [ok3; HFMultiEx.t408] sts_after [(0, sp200)] 1 1 sp408
           wv_after rv_after).
  - exact after_dom_range_nil.
  - exact (proj1 after_pre_run).
  - exact after_framings.
  - exact ak7_reads.
  - rewrite ak7_owner. lia.
  - rewrite as7_done. lia.
  - exact pre_ic.
  - reflexivity.
  - exact after_ext.
  - exact l_after_pre.
  - rewrite (after_ir []). reflexivity.
  - rewrite after_iw. cbn [length]. lia.
  - exact after_got1.
  - exact after_ic.
  - exact (after_server_layout []).
  - repeat constructor; vm_compute; discriminate.
  - vm_compute. reflexivity.
  - exact after_corr.
  - exact (proj1 after_tail_shape).
Qed.
