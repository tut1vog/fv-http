(** * HS-V-C, HS591 to HS595 (file HSPre): the run-level route, taken
      before the client closes

    [HSResolve.resolves_of_run] derives [RResolve.Resolves0] -- the first
    of the five obligations of [HSPrefix.tail_safe] -- from a run, but it
    asks [HFClientConn.reads] of the state the run ends in, and the runs
    this line judges do not have it: the client files the connection's own
    408 and closes in the same step ([HFClientConn.K_final] with
    [CClose]).  HS586-HS590 reported that as a limitation; this file
    settles it.

    - HS591 shows the barrier is not an accident of these two witnesses.
      [told_not_reads] holds on every client state of every run: once a
      response whose fields say close is in the archive, the client is at
      [MClosed] or [MSwitched], so [reads] is false there.  Any run whose
      connection-level 408 says close therefore fails
      [HSResolve.resolves_of_run]'s premise at its end, whatever else it
      does.
    - HS592 to HS594 take the route the review asked for: the state one
      step before the final archiving ([HSAfter.ak7]) does have [reads],
      the run reaches it with the same labels minus the last record, and
      the last step changes neither the server's state nor the archive
      below the last request.
    - HS595 is [resolves_pre_run]: [RResolve.Resolves0] at the end of the
      run, with [reads] asked only of the earlier state.  On this line's
      200-then-408 witness every premise is discharged, and the table of
      origins the run builds is the one HS516 wrote by hand.

    Nothing here weakens [RResolve.Resolves0], and no file of this line or
    of HF is changed.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSLayers HSShould HSBoth HSAfter HSPrefix HSResolve HSDomRun HSNeeded HSStatus HSFinal HSLow HSRegress HSLayout HSSeam HSCond.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** HS591: why the end of the run cannot satisfy [HFClientConn.reads]

    [HFClientConn.reads] is two modes out of four.  A client that has
    filed a response saying close is in neither of them: that is
    [HFClientConn.KInv]'s own [ki_told], which holds on every state of
    every client run ([HFClientConn.kinv_run]). *)

Lemma closed_not_reads (k : cconn) : c_mode k = MClosed \/ c_mode k = MSwitched -> ~ reads k.
Proof. intros [E|E] [E'|E']; rewrite E in E'; discriminate E'. Qed.

Theorem told_not_reads (c : ccfg) (k : cconn) (i : nat) (r : response) :
  KInv c k -> In (i, r) (c_got k) -> says_close (rsp_fields r) = true -> ~ reads k.
Proof. intros K I E. exact (closed_not_reads k (ki_told c k K i r I E)). Qed.

(** The 408 of a connection that said nothing says close, so the two
    states this line judges are both outside [reads]. *)
Lemma r408_says_close : says_close (rsp_fields HFMultiEx.r408) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem after_not_reads : ~ reads ak8.
Proof. exact (closed_not_reads ak8 (or_introl eq_refl)). Qed.

Theorem low_not_reads (T : bytes) (R : response) : ~ reads (bk8 T R).
Proof. exact (closed_not_reads (bk8 T R) (or_introl eq_refl)). Qed.

(** ** HS592: the run, one step short of its end

    [HSAfter.after_run] builds the 200-then-408 run as far as
    [HSAfter.ak8]; the state before its last step, [HSAfter.ak7], appears
    only inside that proof.  The run is replayed here as far as that
    state, so that both states come with their labels.  HSAfter.v itself
    is not touched.

    The idle method is fixed to the empty one, which [HSCond.answers_for_nil]
    shows the server may answer for: that is what [HFMulti.Framings] needs
    of this run, and HS593 needs [Framings]. *)

Definition l_pre : list jev :=
  [JNone; JNone; JNone; JNone; JNone; JNone; JNone; JRec 0 0 (length ok3);
   JNone; JNone; JNone; JNone; JNone; JNone].

Lemma l_after_pre : l_after = l_pre ++ [JRec 1 (length ok3) (length ok3 + length HFMultiEx.t408)].
Proof. reflexivity. Qed.

Theorem after_pre_run :
  STRun cl2 origin_idle l_pre (ak7, as7 []) /\
  STRun cl2 origin_idle l_after (ak8, as7 []).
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
                (W_answer origin_idle as2 (Took gq) [ok3_r] ok3 CKeep false eq_refl eq_refl eq_refl Wr
                   ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate)
                   (fun X => ltac:(discriminate X)))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
    intros _ E. discriminate E. }
  assert (T6 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone] (ak2, as4)).
  { exact (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone; JNone] (ak2, as3) (ak2, as4) T5
             (J_server cl2 origin_idle ak2 as3 as4
                (W_write origin_idle as3 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T7 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone; JNone] (ak3, as4)).
  { exact (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone] (ak2, as4) (ak3, as4) T6
             (J_client cl2 origin_idle ak2 ak3 as4
                (K_arrive cl2 ak2 ok3 eq_refl ltac:(discriminate))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T8 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone; JNone; JRec 0 0 (length ok3)] (ak4, as4)).
  { pose proof (Cs []) as C1. rewrite app_nil_r in C1.
    exact (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone; JNone] (ak3, as4) (ak4, as4) T7
             (J_client cl2 origin_idle ak3 ak4 as4
                (K_final cl2 ak3 gq [] ok3_r [] CKeep (or_introl eq_refl) eq_refl C1 eq_refl)
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  (* the second request, which the server never reads *)
  assert (T9 : STRun cl2 origin_idle (firstn 8 l_after ++ [JNone]) (ak5, as4)).
  { exact (ST_step cl2 origin_idle (firstn 8 l_after) (ak4, as4) (ak5, as4) T8
             (J_client cl2 origin_idle ak4 ak5 as4
                (K_start cl2 ak4 gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T10 : STRun cl2 origin_idle (firstn 9 l_after ++ [JNone]) (ak6, as4)).
  { exact (ST_step cl2 origin_idle (firstn 9 l_after) (ak5, as4) (ak6, as4) T9
             (J_client cl2 origin_idle ak5 ak6 as4
                (K_write cl2 ak5 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  (* the connection's own 408 *)
  assert (T11 : STRun cl2 origin_idle (firstn 10 l_after ++ [JNone]) (ak6, as5 [])).
  { exact (ST_step cl2 origin_idle (firstn 10 l_after) (ak6, as4) (ak6, as5 []) T10
             (J_server cl2 origin_idle ak6 as4 (as5 [])
                (W_take origin_idle as4 (Idled []) Halted [] true eq_refl (R1_idle _ _ _ [] [] eq_refl)
                   (E_idle origin_idle EOpen [] [] eq_refl I Am))
                Cg (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T12 : STRun cl2 origin_idle (firstn 11 l_after ++ [JNone]) (ak6, as6 [])).
  { refine (ST_step cl2 origin_idle (firstn 11 l_after) (ak6, as5 []) (ak6, as6 []) T11
             (J_server cl2 origin_idle ak6 (as5 []) (as6 [])
                (W_answer origin_idle (as5 []) (Idled []) [HFMultiEx.r408] HFMultiEx.t408 CClose true eq_refl eq_refl eq_refl Wr8
                   ltac:(discriminate) ltac:(auto) ltac:(auto) _ ltac:(discriminate)
                   (fun X => ltac:(discriminate X)))
                Cg (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
    intros _ _. vm_compute. reflexivity. }
  assert (T13 : STRun cl2 origin_idle (firstn 12 l_after ++ [JNone]) (ak6, as7 [])).
  { exact (ST_step cl2 origin_idle (firstn 12 l_after) (ak6, as6 []) (ak6, as7 []) T12
             (J_server cl2 origin_idle ak6 (as6 []) (as7 [])
                (W_write origin_idle (as6 []) HFMultiEx.t408 [] (eq_sym (app_nil_r _)) (or_intror (or_introl eq_refl)))
                Cg (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T14 : STRun cl2 origin_idle (firstn 13 l_after ++ [JNone]) (ak7, as7 [])).
  { exact (ST_step cl2 origin_idle (firstn 13 l_after) (ak6, as7 []) (ak7, as7 []) T13
             (J_client cl2 origin_idle ak6 ak7 (as7 [])
                (K_arrive cl2 ak6 HFMultiEx.t408 eq_refl ltac:(discriminate))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (Ep : firstn 13 l_after ++ [JNone] = l_pre) by (vm_compute; reflexivity).
  rewrite Ep in T14. split; [exact T14|].
  assert (Eq : l_pre = firstn 14 l_after) by (vm_compute; reflexivity).
  rewrite Eq in T14.
  exact (ST_step cl2 origin_idle (firstn 14 l_after) (ak7, as7 []) (ak8, as7 []) T14
           (J_client cl2 origin_idle ak7 ak8 (as7 [])
              (K_final cl2 ak7 gq [] HFMultiEx.r408 [] CClose (or_introl eq_refl) eq_refl Cs8 eq_refl)
              (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
Qed.

(** ** HS593: the earlier state does have [reads], and the groups below
       the last request

    At [HSAfter.ak7] the client has written both requests, read the first
    response and taken the connection's 408 into [c_in], but has not filed
    it: it is still at [MSend].  So [HSProjSeq.gs_build] applies there,
    and with it [HSResolve.prefix_tables]. *)

Lemma ak7_reads : reads ak7.
Proof. left. reflexivity. Qed.

Lemma ak7_owner : c_owner ak7 = 1.
Proof. vm_compute. reflexivity. Qed.

Lemma as7_done : s_done (as7 []) = 2.
Proof. reflexivity. Qed.

Lemma pre_ic : ic_ev l_pre = [(0, sp200)].
Proof. vm_compute. reflexivity. Qed.

Lemma after_framings : Framings ak7 (as7 []).
Proof.
  intros i a mm q Ea Ef Eq.
  destruct i as [|[|i]]; cbn in Ea, Eq; try discriminate.
  - injection Ea as <-. vm_compute in Ef. discriminate Ef.
  - injection Ea as <-. injection Eq as <-. vm_compute in Ef. injection Ef as <-.
    vm_compute. reflexivity.
  - rewrite nth_error_nil in Ea. discriminate Ea.
Qed.

(** The table of origins the run builds for the request that was
    answered.  It is not written by hand: [HSProjSeq.gs_build] lays the
    group out from the server's own writing, and its single span is the
    client's own record. *)

Theorem after_gtab :
  exists gtab, RHccI.inst_at gtab 0 <> [] /\
    RHccI.recs_at (ic_ev l_pre) 0 = RHccI.inst_at gtab 0 /\
    gtab = [(sp200, Some 0)].
Proof.
  destruct (prefix_tables cl2 origin_idle l_pre ak7 (as7 []) 1
              (proj1 after_pre_run) after_framings ak7_reads
              ltac:(rewrite ak7_owner; lia) ltac:(rewrite as7_done; lia)) as (gs & Lg & Hm).
  pose proof (prefix_nonempty cl2 origin_idle l_pre ak7 (as7 []) 0
                (proj1 after_pre_run) after_framings ltac:(rewrite ak7_owner; lia)) as Hne.
  rewrite (Hm 0 ltac:(lia)) in Hne.
  exists (ig_of gs 0). split; [exact Hne|].
  split; [exact (Hm 0 ltac:(lia))|].
  destruct gs as [|(a, us) [|x gs]]; [discriminate Lg| |cbn [length] in Lg; lia].
  cbn [ig_of]. rewrite app_nil_r.
  assert (E : H1Joint.spans_of a (ilens us) = [sp200]).
  { rewrite <- (inst_at_tagged 0 (H1Joint.spans_of a (ilens us))).
    cbn [ig_of] in Hm. rewrite app_nil_r in Hm.
    rewrite <- (Hm 0 ltac:(lia)), pre_ic. vm_compute. reflexivity. }
  rewrite E. reflexivity.
Qed.

(** ** HS594: the last step keeps the archive below the last request

    The step that files the connection's own 408 adds one record under
    request [i] and changes nothing else: the server does not move at all,
    and the client's records under every other request are the ones it
    already had. *)

Lemma ic_ev_snoc_rec (l : list jev) (i a e : nat) :
  ic_ev (l ++ [JRec i a e]) = ic_ev l ++ [(i, (a, e))].
Proof. unfold ic_ev. rewrite recs_snoc, map_app. reflexivity. Qed.

Theorem recs_keep_below (l : list jev) (i a e j : nat) : j <> i ->
  RHccI.recs_at (ic_ev (l ++ [JRec i a e])) j = RHccI.recs_at (ic_ev l) j.
Proof.
  intros Ne. rewrite ic_ev_snoc_rec, recs_at_snoc.
  destruct (Nat.eqb_spec i j) as [E|_]; [exact (match Ne (eq_sym E) with end)|].
  apply app_nil_r.
Qed.

Corollary after_keeps_below (j : nat) : j < 1 ->
  RHccI.recs_at (ic_ev l_after) j = RHccI.recs_at (ic_ev l_pre) j.
Proof.
  intros L. rewrite l_after_pre.
  exact (recs_keep_below l_pre 1 (length ok3) (length ok3 + length HFMultiEx.t408) j ltac:(lia)).
Qed.

(** ** HS595: the 408 exception's condition at the end of the run, with
       [reads] asked only of the earlier state

    [resolves_of_table] is [HSResolve.resolves_of_run]'s assembly with the
    table of origins as an input instead of something built on the spot:
    nothing in it looks at the client's mode.  [resolves_pre_run] feeds it
    the table the run builds one step before its end, so the run-level
    route no longer asks [HFClientConn.reads] of the state the archive is
    read in. *)

Theorem resolves_of_table (cx : HFTargetUri.inbound) (g : request -> nat)
    (k : cconn) (s : sconn) (cpre : list (nat * span)) (i : nat) (sp : span)
    (gtab : list (span * option nat)) :
  RHccI.recs_at cpre i = [] ->
  i = length (ir_of k s) -> i < length (iw_of k) ->
  (forall j, j < i -> RHccI.inst_at gtab j <> [] /\ RHccI.recs_at cpre j = RHccI.inst_at gtab j) ->
  forall o : @RHccI.iobs qview,
    RHccI.iw o = Some (map (vrow (qvf cx g)) (iw_of k)) ->
    RHccI.ir o = map (vrow (qvf cx g)) (ir_of k s) ->
    RHccI.ip o = None ->
    RHccI.ic o = cpre ++ [(i, sp)] ->
    RHccI.ig o = gtab ++ [(sp, None)] ->
    Resolves0 o true cpre i sp.
Proof.
  intros Hi Ei Lw Hp o Ew Er Ep Eco Ego.
  split; [reflexivity|].
  split; [exists gtab; exact Ego|].
  split; [exact Eco|].
  split; [rewrite Er, length_map; exact Ei|].
  split; [exact Ep|].
  split; [intros w E; rewrite Ew in E; injection E as <-; rewrite length_map; exact Lw|].
  split; [exact Hi|].
  intros j Lj. rewrite Ego, inst_at_none. exact (Hp j Lj).
Qed.

Theorem resolves_pre_run (cx : HFTargetUri.inbound) (g : request -> nat)
    c d l0 k0 s0 l k s (cpre : list (nat * span)) (i : nat) (sp : span) :
  (* the earlier state: this is the only place [reads] is asked *)
  STRun c d l0 (k0, s0) -> Framings k0 s0 -> reads k0 ->
  i <= c_owner k0 -> i <= s_done s0 -> ic_ev l0 = cpre ->
  (* the state the run ends in, with no condition on its mode *)
  STRun c d l (k, s) ->
  i = length (ir_of k s) -> i < length (iw_of k) ->
  length (got_of i (c_got k)) = 1 ->
  ic_ev l = cpre ++ [(i, sp)] ->
  exists gtab,
    (forall j, j < i -> RHccI.inst_at gtab j <> [] /\ RHccI.recs_at cpre j = RHccI.inst_at gtab j) /\
    (forall o : @RHccI.iobs qview,
       RHccI.iw o = Some (map (vrow (qvf cx g)) (iw_of k)) ->
       RHccI.ir o = map (vrow (qvf cx g)) (ir_of k s) ->
       RHccI.ip o = None ->
       RHccI.ic o = cpre ++ [(i, sp)] ->
       RHccI.ig o = gtab ++ [(sp, None)] ->
       Resolves0 o true cpre i sp).
Proof.
  intros T0 F0 Rk Lo Ld Ec0 T Ei Lw Lg1 Ec.
  destruct (prefix_tables c d l0 k0 s0 i T0 F0 Rk Lo Ld) as (gs & _ & Hm).
  rewrite Ec0 in Hm.
  assert (Hi : RHccI.recs_at cpre i = []).
  { pose proof (ic_ev_count c d l k s i T) as Lc.
    rewrite Ec, recs_at_snoc, Nat.eqb_refl, length_app, Lg1 in Lc.
    cbn [length] in Lc.
    destruct (RHccI.recs_at cpre i) as [|x xs]; [reflexivity|cbn [length] in Lc; lia]. }
  assert (Hp : forall j, j < i -> RHccI.inst_at (ig_of gs 0) j <> [] /\
                 RHccI.recs_at cpre j = RHccI.inst_at (ig_of gs 0) j).
  { intros j Lj. split.
    - rewrite <- (Hm j Lj), <- Ec0.
      exact (prefix_nonempty c d l0 k0 s0 j T0 F0 ltac:(lia)).
    - exact (Hm j Lj). }
  exists (ig_of gs 0). split; [exact Hp|].
  exact (resolves_of_table cx g k s cpre i sp (ig_of gs 0) Hi Ei Lw Hp).
Qed.

(** ** The witness: HS516's observation, with its table of origins and its
       exception condition taken from the run

    [HSAfter.after_resolves] proves the same statement by computation on
    the observation written by hand.  Here nothing about request 0 is
    written by hand: the table [(sp200, Some 0)] is the one HS593 read off
    the run, and the condition on it is HS595's. *)

Lemma after_got1 : length (got_of 1 (c_got ak8)) = 1.
Proof. vm_compute. reflexivity. Qed.

Theorem after_resolves_run (cx : HFTargetUri.inbound) (g : request -> nat) :
  Resolves0 (oafter (qvf cx g gq)) true [(0, sp200)] 1 sp408.
Proof.
  destruct after_gtab as (gtab & Hne & Hr & Eg).
  apply (resolves_of_table cx g ak8 (as7 []) [(0, sp200)] 1 sp408 gtab).
  - vm_compute. reflexivity.
  - rewrite (after_ir []). reflexivity.
  - rewrite after_iw. cbn [length]. lia.
  - intros j Lj. assert (j = 0) as -> by lia. rewrite <- pre_ic.
    split; [exact Hne|exact Hr].
  - rewrite after_iw. reflexivity.
  - rewrite (after_ir []). reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite Eg. reflexivity.
Qed.

(** ** The barrier of HS591, in the general form of the step that raises it

    Wherever the client files a final response that its own reading ends
    with [CClose] -- which is what HF's writer rule for a bare refusal
    produces ([HFServerConn.bare_refusal] writes [connection: close]) --
    the state it reaches holds the record and is outside [reads].  So the
    earlier state is the only place a run-level argument can read the
    archive from, for every run of this shape and not just for the two
    this line judges. *)

Theorem final_close_not_reads (c : ccfg) (k : cconn) (q : request) (os : list request)
    (r : response) (x' : bytes) :
  reads k -> c_wait k = q :: os ->
  ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r x' CClose) ->
  is_final q r = true ->
  exists k', KStep c k k' /\ c_got k' = c_got k ++ [(c_owner k, r)] /\ ~ reads k'.
Proof.
  intros Rd Ew Cs Ff.
  exists (mkCconn (c_all k) x' (c_end k) (c_sent k) os (c_got k ++ [(c_owner k, r)])
            (c_out k) (c_left k) MClosed).
  split; [exact (K_final c k q os r x' CClose Rd Ew Cs Ff)|].
  split; [reflexivity|].
  exact (closed_not_reads _ (or_introl (eq_refl : c_mode (mkCconn (c_all k) x' (c_end k) (c_sent k) os
            (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k) MClosed) = MClosed))).
Qed.

(** ** The conditional theorem of HS590 on this run, with its [Resolves0]
       taken from the run

    [HSCond.after_cond] is the same statement with
    [HSAfter.after_resolves]; the only difference here is where the
    exception's condition comes from. *)

Theorem after_cond_run (cx : HFTargetUri.inbound) (g : request -> nat) :
  HCCv1.Safe (one (oafter (qvf cx g gq)) [] true sts_after wv_after rv_after) <->
     (ConnWF qm rmeth (oafter (qvf cx g gq)) (wv_after, rv_after) /\
      EndWF rclose (oafter (qvf cx g gq)) wv_after true /\ StatOne sts_after rv_after /\
      Views qfull (oafter (qvf cx g gq)) /\
      ConnFull rfullc (oafter (qvf cx g gq)) (wv_after, rv_after) /\
      (exists r, In (sp408, r) wv_after /\ HCCv1.lfull r) /\ Agree rokc (wv_after, rv_after)).
Proof.
  apply (layout_tail_iff (B "GET") ak8 (as7 []) [ok3; HFMultiEx.t408] sts_after
           (oafter (qvf cx g gq)) [(0, sp200)] 1 1 sp408 wv_after rv_after (after_layout [])).
  - repeat constructor; vm_compute; discriminate.
  - vm_compute. reflexivity.
  - exact (proj1 (after_obswf _)).
  - reflexivity.
  - exists [(sq0, qvf cx g gq); (sq1, qvf cx g gq)]. reflexivity.
  - exact (after_resolves_run cx g).
  - split; [right; left; reflexivity|].
    intros sp0 [E|[E|[]]].
    + discriminate E.
    + inversion E. reflexivity.
  - exact (proj1 (RHccI.hccix_nil qok _) (after_strip _)).
  - exact after_finalok.
  - exists 408. right. left. reflexivity.
  - intros j Lj. assert (j = 0) as -> by lia.
    exists sp200, 200. split; [vm_compute; reflexivity|left; reflexivity].
Qed.
