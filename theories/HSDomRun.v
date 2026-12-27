(** * HS531 to HS535: the two witnesses, placed in the execution domain

    HS-V-C judged two connection-level 408s -- the idle one of HS478 and
    the one of HS516, filed after a completed exchange -- and
    [HSPrefix.tail_safe] showed that both are instances of one theorem.
    What neither file settled is which execution domain those two runs
    belong to: [HSAfter.after_exec_base] places HS516's run in
    [HSHccFix.ExecBase], the weakest layer, and HS478's run was only ever
    a [SORead.STRun].

    This file rebuilds both runs as [HSClose.JPathG] paths, which carry
    the list of server states the run passes through, and reads off the
    stronger memberships:

    - [after_exec_rfc], [idle_exec_rfc]: both are in [HSHccFix.ExecRfc],
      so the RFC obligations [HFLimits.LimitsOk] and
      [HFLimits.RefusalStep] hold on them.
    - [after_dom_both], [idle_dom_both]: both are in [HSBoth.DomBoth] --
      [HSHccFix.ExecRfc] with each side at [HFContext.Should] -- which is
      the domain the open main proposition is about.

    Every server step of either run is a refusal step for the same
    reason, and it is worth saying which: [HFLimits.RefusalEntry]
    constrains a [HFServerConn.Refused] entry only, and the only entries
    these two runs log are [HFServerConn.Took] and
    [HFServerConn.Idled].  So [HFLimits.RefusalStep] here is not evidence
    that a server which does refuse frames its refusal correctly; it is
    the vacuous case of that duty.  [HFLimits.LimitsOk] is
    [HFLimits.no_limits_ok]: [HFMultiEx.origin_idle] declares no limit.

    With the memberships in hand, [dom_both_after] and [dom_both_idle]
    state the five obligations of [HSPrefix.tail_safe] on these two runs
    together with the domain: all five are discharged, at [i = 1] and at
    [i = 0].  That is what HS536-HS545 has to generalise, and the two
    theorems are the yardstick for it.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSShould HSBoth HSAfter HSPrefix.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** The refusal condition on these runs

    Both runs log only [HFServerConn.Took] and [HFServerConn.Idled]
    entries, and [HFLimits.RefusalEntry] constrains neither. *)

Lemma refusal_took (d : scfg) (s s' : sconn) (q : request) :
  s_log s' = s_log s ++ [Took q] -> RefusalStep d s s'.
Proof.
  intros E a E'. rewrite E in E'.
  apply app_inv_head in E'. injection E' as <-. exact I.
Qed.

Lemma refusal_idled (d : scfg) (s s' : sconn) (m : bytes) :
  s_log s' = s_log s ++ [Idled m] -> RefusalStep d s s'.
Proof.
  intros E a E'. rewrite E in E'.
  apply app_inv_head in E'. injection E' as <-. exact I.
Qed.

(** ** HS531: HS516's run as a path *)

Definition ss_after (m : bytes) : list sconn :=
  [as7 m; as6 m; as5 m; as4; as3; as2; as1; sfresh].

Theorem after_path : exists m,
  JPathG AnyStep RefusalStep cl2 origin_idle (ak8, as7 m) (ss_after m).
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am). exists m.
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
  assert (Wr8 : Replied (Idled m) [HFMultiEx.r408] HFMultiEx.t408 CClose).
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
  assert (P11 : JPathG AnyStep RefusalStep cl2 origin_idle (ak6, as5 m) [as5 m; as4; as3; as2; as1; sfresh]).
  { exact (JG_server AnyStep RefusalStep cl2 origin_idle ak6 as4 (as5 m) [as4; as3; as2; as1; sfresh] P10
             (W_take origin_idle as4 (Idled m) Halted [] true eq_refl (R1_idle _ _ _ [] m eq_refl)
                (E_idle origin_idle EOpen [] m eq_refl I Am))
             Cg (fin_same _ _ _ _) (refusal_idled origin_idle as4 (as5 m) m eq_refl)). }
  assert (P12 : JPathG AnyStep RefusalStep cl2 origin_idle (ak6, as6 m) [as6 m; as5 m; as4; as3; as2; as1; sfresh]).
  { refine (JG_server AnyStep RefusalStep cl2 origin_idle ak6 (as5 m) (as6 m) [as5 m; as4; as3; as2; as1; sfresh] P11
             (W_answer origin_idle (as5 m) (Idled m) [HFMultiEx.r408] HFMultiEx.t408 CClose true eq_refl eq_refl eq_refl Wr8
                ltac:(discriminate) ltac:(auto) ltac:(auto) _ ltac:(discriminate)
                (fun X => ltac:(discriminate X)))
             Cg (fin_same _ _ _ _) (proj1 (refusal_quiet origin_idle (as5 m) (as6 m) eq_refl))).
    intros _ _. vm_compute. reflexivity. }
  assert (P13 : JPathG AnyStep RefusalStep cl2 origin_idle (ak6, as7 m) (ss_after m)).
  { exact (JG_server AnyStep RefusalStep cl2 origin_idle ak6 (as6 m) (as7 m) [as6 m; as5 m; as4; as3; as2; as1; sfresh] P12
             (W_write origin_idle (as6 m) HFMultiEx.t408 [] (eq_sym (app_nil_r _)) (or_intror (or_introl eq_refl)))
             Cg (fin_same _ _ _ _) (proj1 (refusal_quiet origin_idle (as6 m) (as7 m) eq_refl))). }
  assert (P14 : JPathG AnyStep RefusalStep cl2 origin_idle (ak7, as7 m) (ss_after m)).
  { exact (JG_client AnyStep RefusalStep cl2 origin_idle ak6 ak7 (as7 m) (ss_after m) P13
             (K_arrive cl2 ak6 HFMultiEx.t408 eq_refl ltac:(discriminate))
             (Cr _) (fin_same _ _ _ _) I). }
  exact (JG_client AnyStep RefusalStep cl2 origin_idle ak7 ak8 (as7 m) (ss_after m) P14
           (K_final cl2 ak7 gq [] HFMultiEx.r408 [] CClose (or_introl eq_refl) eq_refl Cs8 eq_refl)
           (Cr _) (fin_same _ _ _ _) I).
Qed.

(** ** HS532: the memberships that path buys *)

Theorem after_exec_rfc : exists m, ExecRfc cl2 origin_idle (ak8, as7 m) (ss_after m).
Proof.
  destruct after_path as (m & P). exists m.
  split; [exact no_limits_ok|exact P].
Qed.

Theorem after_dom_both : exists m, DomBoth cl2 origin_idle (ak8, as7 m) (ss_after m).
Proof.
  destruct after_exec_rfc as (m & E). exists m.
  split; [exact E|]. split; [exact I|exact I].
Qed.

(** ** HS534: the same for HS478's run *)

Definition ss_idle (m : bytes) : list sconn := [is3 m; is2 m; is1 m; sfresh].

Theorem idle_path : exists m,
  JPathG AnyStep RefusalStep cl2 origin_idle (ik4, is3 m) (ss_idle m).
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am). exists m.
  assert (V : ReqOctets strict gu gq false) by
    (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (U : RspOctets rstrict (B "GET") HFMultiEx.t408 HFMultiEx.r408 CClose).
  { pose proof (resp_exec_sound rstrict false 200 (B "GET") HFMultiEx.t408 HFMultiEx.r408 [] CClose ltac:(vm_compute; reflexivity)) as R.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. }
  assert (Cs : ClientSays RoleUA EOpen (B "GET") HFMultiEx.t408 (CRead HFMultiEx.r408 [] CClose)).
  { apply CS_read. rewrite <- (app_nil_r HFMultiEx.t408).
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) [])). }
  assert (Wr : Replied (Idled m) [HFMultiEx.r408] HFMultiEx.t408 CClose).
  { exists HFMultiEx.r408, false. split; [reflexivity|]. split; [reflexivity|].
    apply bare_refusal. cbn [In]. tauto. }
  assert (C0 : forall a, Begins ([] : bytes) a) by (intros a; exists a; reflexivity).
  assert (Cr : forall a : bytes, Begins a a) by (intros a; exists []; symmetry; apply app_nil_r).
  assert (P1 : JPathG AnyStep RefusalStep cl2 origin_idle (ik1, sfresh) [sfresh]).
  { exact (JG_client AnyStep RefusalStep cl2 origin_idle cfresh ik1 sfresh [sfresh]
             (JG_here AnyStep RefusalStep cl2 origin_idle)
             (K_start cl2 cfresh gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity))
             (C0 _) (fin_same _ _ _ _) I). }
  assert (P2 : JPathG AnyStep RefusalStep cl2 origin_idle (ik2, sfresh) [sfresh]).
  { exact (JG_client AnyStep RefusalStep cl2 origin_idle ik1 ik2 sfresh [sfresh] P1
             (K_write cl2 ik1 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
             (C0 _) (fin_same _ _ _ _) I). }
  assert (P3 : JPathG AnyStep RefusalStep cl2 origin_idle (ik2, is1 m) [is1 m; sfresh]).
  { exact (JG_server AnyStep RefusalStep cl2 origin_idle ik2 sfresh (is1 m) [sfresh] P2
             (W_take origin_idle sfresh (Idled m) Halted [] true eq_refl (R1_idle _ _ _ [] m eq_refl)
                (E_idle origin_idle EOpen [] m eq_refl I Am))
             (C0 _) (fin_same _ _ _ _) (refusal_idled origin_idle sfresh (is1 m) m eq_refl)). }
  assert (P4 : JPathG AnyStep RefusalStep cl2 origin_idle (ik2, is2 m) [is2 m; is1 m; sfresh]).
  { exact (JG_server AnyStep RefusalStep cl2 origin_idle ik2 (is1 m) (is2 m) [is1 m; sfresh] P3
             (W_answer origin_idle (is1 m) (Idled m) [HFMultiEx.r408] HFMultiEx.t408 CClose true eq_refl eq_refl eq_refl Wr
                ltac:(discriminate) ltac:(auto) ltac:(auto) ltac:(intros _ _; vm_compute; reflexivity)
                ltac:(discriminate) (fun X => ltac:(discriminate X)))
             (C0 _) (fin_same _ _ _ _) (proj1 (refusal_quiet origin_idle (is1 m) (is2 m) eq_refl))). }
  assert (P5 : JPathG AnyStep RefusalStep cl2 origin_idle (ik2, is3 m) (ss_idle m)).
  { exact (JG_server AnyStep RefusalStep cl2 origin_idle ik2 (is2 m) (is3 m) [is2 m; is1 m; sfresh] P4
             (W_write origin_idle (is2 m) HFMultiEx.t408 [] (eq_sym (app_nil_r _)) (or_intror (or_introl eq_refl)))
             (C0 _) (fin_same _ _ _ _) (proj1 (refusal_quiet origin_idle (is2 m) (is3 m) eq_refl))). }
  assert (P6 : JPathG AnyStep RefusalStep cl2 origin_idle (ik3, is3 m) (ss_idle m)).
  { exact (JG_client AnyStep RefusalStep cl2 origin_idle ik2 ik3 (is3 m) (ss_idle m) P5
             (K_arrive cl2 ik2 HFMultiEx.t408 eq_refl ltac:(discriminate))
             (Cr _) (fin_same _ _ _ _) I). }
  exact (JG_client AnyStep RefusalStep cl2 origin_idle ik3 ik4 (is3 m) (ss_idle m) P6
           (K_final cl2 ik3 gq [] HFMultiEx.r408 [] CClose (or_introl eq_refl) eq_refl Cs eq_refl)
           (Cr _) (fin_same _ _ _ _) I).
Qed.

Theorem idle_exec_rfc : exists m, ExecRfc cl2 origin_idle (ik4, is3 m) (ss_idle m).
Proof.
  destruct idle_path as (m & P). exists m. split; [exact no_limits_ok|exact P].
Qed.

Theorem idle_dom_both : exists m, DomBoth cl2 origin_idle (ik4, is3 m) (ss_idle m).
Proof.
  destruct idle_exec_rfc as (m & E). exists m. split; [exact E|]. split; [exact I|exact I].
Qed.

(** ** HS533: the tags, the statuses and the two views, read off the sides

    HS-F231 asked where the rest of the observation comes from.  The
    spans in [HSAfter.oafter] and [HSSafe6.oidle] are still constants,
    tied to the runs only through [HSAfter.after_iw], [HSAfter.after_ir]
    and [HSAfter.after_ic]; what this section does settle is everything
    else those two tables carry.

    [tags_srv] reads the tags off the server's own log: the group of a
    [HFServerConn.Took] entry answers the request at that position, and a
    group filed for any other entry answers no request at all.  That is
    not special to these runs, and neither is [tags_srv_tagok]: any table
    whose tags are the server's own satisfies
    [HSProjNone.IgTagOk], the condition the candidate puts on a tag. *)

Definition tag_at (lg : list entry) (j : nat) : option nat :=
  match nth_error lg j with Some (Took _) => Some j | _ => None end.

Definition tags_srv (s : sconn) : list (option nat) :=
  map (tag_at (s_log s)) (List.seq 0 (length (s_log s))).

Theorem tags_srv_tagok (s : sconn) (g : list (span * option nat)) :
  map snd g = tags_srv s -> IgTagOk s g.
Proof.
  intros Em sp i I.
  assert (It : In (Some i) (tags_srv s)).
  { rewrite <- Em. apply in_map_iff. exists (sp, Some i). split; [reflexivity|exact I]. }
  apply in_map_iff in It. destruct It as (j & Et & _).
  unfold tag_at in Et. destruct (nth_error (s_log s) j) as [[q|st f|m]|] eqn:N;
    [|discriminate Et|discriminate Et|discriminate Et].
  injection Et as <-. exists q. exact N.
Qed.

(** The two runs' tables carry exactly those tags. *)
Theorem after_ig_tags (m : bytes) (v : qview) :
  map snd (RHccI.ig (oafter v)) = tags_srv (as7 m).
Proof. reflexivity. Qed.

Corollary after_ig_tagok (m : bytes) (v : qview) : IgTagOk (as7 m) (RHccI.ig (oafter v)).
Proof. exact (tags_srv_tagok (as7 m) _ (after_ig_tags m v)). Qed.

Theorem idle_ig_tags (m : bytes) (v : qview) (sq0 sp : span) :
  map snd (RHccI.ig (oidle v sq0 sp)) = tags_srv (is3 m).
Proof. reflexivity. Qed.

Corollary idle_ig_tagok (m : bytes) (v : qview) (sq0 sp : span) :
  IgTagOk (is3 m) (RHccI.ig (oidle v sq0 sp)).
Proof. exact (tags_srv_tagok (is3 m) _ (idle_ig_tags m v sq0 sp)). Qed.

(** The statuses are the statuses of the server's own responses (its [HFServerConn.s_said] groups), and the
    responses the reader's views speak about are the ones the client
    archived. *)
Theorem after_responses_from_sides (m : bytes) :
  concat (s_said (as7 m)) = [ok3_r; HFMultiEx.r408] /\
  map snd (c_got ak8) = [ok3_r; HFMultiEx.r408] /\
  map snd sts_after = map rsp_status (concat (s_said (as7 m))).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. vm_compute. reflexivity.
Qed.

(** The end decision in each view is that side's own: the server's from
    [HSEnd.said_rclose] on its own write state, the client's from
    [HSEnd.got_rclose] on its own archive. *)
Theorem after_views_from_sides (m : bytes) :
  wv_after = [(sp200, rv_of (req_method gq) (said_rclose (as7 m) 0 false) false ok3_r);
              (sp408, rv_conn (said_rclose (as7 m) 1 true) true HFMultiEx.r408)] /\
  rv_after = [(sp200, rv_of (req_method gq) (got_rclose ak8 0 false) false ok3_r);
              (sp408, rv_of (req_method gq) (got_rclose ak8 1 true) true HFMultiEx.r408)].
Proof. split; [vm_compute; reflexivity|vm_compute; reflexivity]. Qed.

(** The method those views carry is the method of the request the client
    itself sent at that index. *)
Theorem after_methods_from_client :
  nth_error (c_sent ak8) 0 = Some gq /\ nth_error (c_sent ak8) 1 = Some gq.
Proof. split; reflexivity. Qed.

(** ** HS535: the domain, the exception's conditions and the verdict, in
       one statement

    [HSPrefix.tail_safe] asks five things of a connection whose last
    response is the connection's own: [RResolve.Resolves0], the
    candidate's judgement on the history with that response taken out,
    [RResolve.StatOK], [RResolve.FinalOK], and the two sides' agreement
    on each response ([RResp5.Agree]).  On these two runs all five hold,
    and the run is in [HSBoth.DomBoth].  HS536-HS545 has to derive the
    same five from the domain alone; until then these are the two cases
    it is checked against. *)

Lemma after_statok : StatOK sts_after sp408.
Proof.
  intros st I. cbn [In] in I. destruct I as [E|[E|[]]].
  - destruct (sp_neq (f_equal fst E)).
  - exact (eq_sym (f_equal snd E)).
Qed.

Lemma after_finalok : FinalOK [(0, sp200)] 1 sts_after.
Proof.
  intros j s st L E I. destruct j as [|j]; [|lia].
  cbn [RHccI.recs_at filter map fst snd Nat.eqb lastr rev] in E.
  injection E as <-. cbn [In] in I. destruct I as [E'|[E'|[]]].
  - pose proof (f_equal snd E') as Es. cbn [snd] in Es. lia.
  - destruct (sp_neq (eq_sym (f_equal fst E'))).
Qed.

Lemma after_agree : Agree rokc (wv_after, rv_after).
Proof. exact (proj2 (proj1 (one_cons _ _ _ _ _ _) (after_cons (fun _ => 0)))). Qed.

Theorem dom_both_after g : exists m,
  DomBoth cl2 origin_idle (ak8, as7 m) (ss_after m) /\
  Resolves0 (oafter (qvf cxh g gq)) true [(0, sp200)] 1 sp408 /\
  RHccI.HCCI qok (strip (oafter (qvf cxh g gq)) [(0, sp200)]) /\
  StatOK sts_after sp408 /\ FinalOK [(0, sp200)] 1 sts_after /\
  Agree rokc (wv_after, rv_after) /\
  HCCv1.Safe (one (oafter (qvf cxh g gq)) [] true sts_after wv_after rv_after) /\
  ~ HCCv1.Viol (one (oafter (qvf cxh g gq)) [] true sts_after wv_after rv_after).
Proof.
  destruct after_dom_both as (m & Db). exists m.
  split; [exact Db|].
  split; [exact (after_resolves _)|].
  split; [exact (proj1 (RHccI.hccix_nil qok _) (after_strip _))|].
  split; [exact after_statok|].
  split; [exact after_finalok|].
  split; [exact after_agree|].
  split; [exact (after_safe g)|].
  intros Vi. exact (proj1 (HCCv1.verdicts_disjoint _) (conj (after_safe g) Vi)).
Qed.

(** The same five, at [i = 0], on HS478's run: [RResolve.FinalOK] and the
    archive's own conditions are vacuous there, which is why that case
    never showed what the exception costs. *)
Theorem dom_both_idle g : exists m,
  DomBoth cl2 origin_idle (ik4, is3 m) (ss_idle m) /\
  Resolves0 (oidle (qvf cxh g gq) (qspan ik4 0) (0, length HFMultiEx.t408)) true [] 0
            (0, length HFMultiEx.t408) /\
  RHccI.HCCI qok (strip (oidle (qvf cxh g gq) (qspan ik4 0) (0, length HFMultiEx.t408)) []) /\
  StatOK [((0, length HFMultiEx.t408), 408)] (0, length HFMultiEx.t408) /\
  FinalOK [] 0 [((0, length HFMultiEx.t408), 408)] /\
  HCCv1.Safe (one (oidle (qvf cxh g gq) (qspan ik4 0) (0, length HFMultiEx.t408)) [] true
                  [((0, length HFMultiEx.t408), 408)]
                  [((0, length HFMultiEx.t408), rv_conn true true HFMultiEx.r408)]
                  [((0, length HFMultiEx.t408), rv_of (req_method gq) true true HFMultiEx.r408)]) /\
  ~ HCCv1.Viol (one (oidle (qvf cxh g gq) (qspan ik4 0) (0, length HFMultiEx.t408)) [] true
                  [((0, length HFMultiEx.t408), 408)]
                  [((0, length HFMultiEx.t408), rv_conn true true HFMultiEx.r408)]
                  [((0, length HFMultiEx.t408), rv_of (req_method gq) true true HFMultiEx.r408)]).
Proof.
  destruct idle_dom_both as (m & Db).
  assert (Lq : fst (qspan ik4 0) < snd (qspan ik4 0)) by (vm_compute; lia).
  assert (Sf : HCCv1.Safe (one (oidle (qvf cxh g gq) (qspan ik4 0) (0, length HFMultiEx.t408)) [] true
                  [((0, length HFMultiEx.t408), 408)]
                  [((0, length HFMultiEx.t408), rv_conn true true HFMultiEx.r408)]
                  [((0, length HFMultiEx.t408), rv_of (req_method gq) true true HFMultiEx.r408)]))
    by exact (idle_safe_views cxh g gq HFMultiEx.r408 (qspan ik4 0) (0, length HFMultiEx.t408) Lq
                ltac:(cbn [fst snd]; exact t408_pos) gq_target ltac:(vm_compute; reflexivity) r408_bnd).
  exists m. split; [exact Db|].
  split; [exact (oidle_resolves _ _ _)|].
  split; [exact (proj1 (RHccI.hccix_nil qok _) (oidle_strip _ _ _ Lq))|].
  split; [intros st I; cbn [In] in I; destruct I as [E|[]]; exact (eq_sym (f_equal snd E))|].
  split; [intros j s0 st L; lia|].
  split; [exact Sf|].
  intros Vi. exact (proj1 (HCCv1.verdicts_disjoint _) (conj Sf Vi)).
Qed.
