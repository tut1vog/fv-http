(** * HS-F219: the special runs' consumed intervals, from the runs' own events

    The HS-V-B review (F219) asked that the connection-level regressions
    use the same independent projection as the normal groups: the
    interval a record was read from must come from the run's own steps,
    not be written in by hand.  Two runs carry that burden.

    - [HSGap.opts_gap_run]'s observation names the interval
      [(0, length HFMultiEx.t408)] for the client's record of the idle
      408.  Here the run is rebuilt as a [SORead.STRun], which labels
      every step with [SORead.jlab] - the client's own consumed position
      before and after the step - and the labels give exactly that
      interval ([opts_ic_ev], [opts_gap_ev]).
    - [SOResp.lax_inst_v] and [SOResp.lax_not_r] (HS274) are stated of
      the record list [SOResp.l_lax], which was written down.  Here the
      run is rebuilt as a [SOFour.JTr] - a labelled HF run with no
      condition on its steps, which the crossing run needs, since the
      server answers before the client has sent anything ([SORead.STRun]
      would ask [s_done <= length (c_sent)] at that step) - and its
      labels are [l_lax]'s record ([cross_recs_lax]).

    So both intervals are the runs' own, and HS274's "no" ([cross_not_r_ev])
    and HS480's gap ([opts_gap_ev]) now hold of the records the runs
    produce.  The client's connection-end flag of HS274 is read off the
    client's own reading of those octets as well ([cross_end_from_read]):
    [CKeep], the value [HSEnd.got_rclose] gives it. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle
  HSHccFix HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SOFour
  HSEnd HSGap HSDomains.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** A labelled run whose steps are kept only as a witness

    [SOFour.JTr] keeps the steps it took; nothing below needs them, so
    this hides them. *)

Lemma jt_more c d l b b' : (exists t, JTr c d l t b) -> JStep c d b b' -> exists t, JTr c d (l ++ [jlab b b']) t b'.
Proof. intros (t & T) H. exists (t ++ [(b, b')]). exact (JT_step c d l t b b' T H). Qed.

(** A record list is all [SORead.InstAttrib*] see of a labelling. *)
Lemma attrib_v_recs k s l l' : recs l = recs l' -> InstAttribV k s l -> InstAttribV k s l'.
Proof. intros E IA i a e I L. exact (IA i a e ltac:(rewrite E; exact I) L). Qed.
Lemma attrib_r_recs k s l l' : recs l = recs l' -> InstAttribR k s l -> InstAttribR k s l'.
Proof. intros E IA i a e I L. exact (IA i a e ltac:(rewrite E; exact I) L). Qed.

(** ** The gap run (HS480, HS500): its own labels *)

Definition l_opts : list jev :=
  [JNone; JNone; JNone; JNone; JNone; JNone; JRec 0 0 (length HFMultiEx.t408)].

Theorem opts_strun : exists m, STRun cl2 origin_idle l_opts (ok4, os3 m).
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
  assert (T1 : STRun cl2 origin_idle [JNone] (ok1, sfresh)).
  { exact (ST_step cl2 origin_idle [] (cfresh, sfresh) (ok1, sfresh) (ST_here _ _)
             (J_client cl2 origin_idle cfresh ok1 sfresh
                (K_start cl2 cfresh oq ou false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T2 : STRun cl2 origin_idle [JNone; JNone] (ok2, sfresh)).
  { exact (ST_step cl2 origin_idle [JNone] (ok1, sfresh) (ok2, sfresh) T1
             (J_client cl2 origin_idle ok1 ok2 sfresh
                (K_write cl2 ok1 ou [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T3 : STRun cl2 origin_idle [JNone; JNone; JNone] (ok2, os1 m)).
  { exact (ST_step cl2 origin_idle [JNone; JNone] (ok2, sfresh) (ok2, os1 m) T2
             (J_server cl2 origin_idle ok2 sfresh (os1 m)
                (W_take origin_idle sfresh (Idled m) Halted [] true eq_refl (R1_idle _ _ _ [] m eq_refl)
                   (E_idle origin_idle EOpen [] m eq_refl I Am))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T4 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone] (ok2, os2 m)).
  { exact (ST_step cl2 origin_idle [JNone; JNone; JNone] (ok2, os1 m) (ok2, os2 m) T3
             (J_server cl2 origin_idle ok2 (os1 m) (os2 m)
                (W_answer origin_idle (os1 m) (Idled m) [HFMultiEx.r408] HFMultiEx.t408 CClose true eq_refl eq_refl eq_refl Wr
                   ltac:(discriminate) ltac:(auto) ltac:(auto) ltac:(intros _ _; vm_compute; reflexivity)
                   ltac:(discriminate) (fun X => ltac:(discriminate X)))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T5 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone] (ok2, os3 m)).
  { exact (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone] (ok2, os2 m) (ok2, os3 m) T4
             (J_server cl2 origin_idle ok2 (os2 m) (os3 m)
                (W_write origin_idle (os2 m) HFMultiEx.t408 [] (eq_sym (app_nil_r _)) (or_intror (or_introl eq_refl)))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T6 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone] (ok3c, os3 m)).
  { exact (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone; JNone] (ok2, os3 m) (ok3c, os3 m) T5
             (J_client cl2 origin_idle ok2 ok3c (os3 m)
                (K_arrive cl2 ok2 HFMultiEx.t408 eq_refl ltac:(discriminate))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  exact (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone] (ok3c, os3 m) (ok4, os3 m) T6
           (J_client cl2 origin_idle ok3c ok4 (os3 m)
              (K_final cl2 ok3c oq [] HFMultiEx.r408 [] CClose (or_introl eq_refl) eq_refl Cs eq_refl)
              (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
Qed.

(** The client consumed the whole 408 for that record: the label's two
    ends are [SORead.cpos] before and after its own archiving step. *)
Theorem opts_ic_ev : ic_ev l_opts = [(0, (0, length HFMultiEx.t408))].
Proof. vm_compute. reflexivity. Qed.

Theorem opts_cpos : cpos ok3c = 0 /\ cpos ok4 = length HFMultiEx.t408.
Proof. split; [vm_compute; reflexivity|vm_compute; reflexivity]. Qed.

(** HS480's gap, now on the interval the run itself reports. *)
Theorem opts_gap_ev g : exists m o,
  STRun cl2 origin_idle l_opts (ok4, os3 m) /\
  RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of ok4)) /\
  RHccI.ir o = map (vrow (qvf cxh g)) (ir_of ok4 (os3 m)) /\
  RHccI.ic o = ic_ev l_opts /\
  HCCv1.Gap (one o [] true [((0, length HFMultiEx.t408), 408)]
               [((0, length HFMultiEx.t408), rv_conn true true HFMultiEx.r408)]
               [((0, length HFMultiEx.t408), rv_of (req_method oq) true true HFMultiEx.r408)]).
Proof.
  destruct opts_strun as (m & T). exists m, (oidle (qvf cxh g oq) (qspan ok4 0) (0, length HFMultiEx.t408)).
  split; [exact T|].
  destruct (opts_gap_at g m (steady_run _ _ _ (strun_steady _ _ _ _ T))) as (Eiw & Eir & Gp).
  split; [exact Eiw|]. split; [exact Eir|].
  split; [rewrite opts_ic_ev; reflexivity|exact Gp].
Qed.

(** ** The crossing run (HS274): its own labels *)

Definition l_cross : list jev :=
  [JNone; JNone; JNone; JNone; JNone; JNone; JNone; JNone;
   JRec 0 (length head408) (length head408 + length smug_t)].

Theorem cross_trace : exists m t, JTr cl_lax origin_late l_cross t (km5, sm4 m).
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am). exists m.
  destruct (idle_framed [] m eq_refl Am) as (NH & NC).
  pose proof (r408b_wrote m NH NC) as Wr.
  assert (Rp : Replied (Idled m) [r408b] t408b CClose)
    by (exists r408b, false; split; [reflexivity|split; [reflexivity|exact Wr]]).
  assert (V : ReqOctets strict gu gq false) by
    (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (Cs : ClientSays (c_role cl_lax) (c_end km4) (req_method gq) (c_in km4) (CRead smug_r [] CKeep)).
  { cbn [c_role c_end c_in cl_lax km4]. apply CS_read. rewrite <- (app_nil_r smug_t).
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (smug_octets false) [])). }
  (* the server's three steps, against a client that has sent nothing *)
  assert (S1 : JStep cl_lax origin_late (cfresh, sfresh) (cfresh, ref_s2 m)).
  { apply (J_server cl_lax origin_late cfresh sfresh (ref_s2 m)).
    - refine (W_take origin_late sfresh (Idled m) Halted [] true eq_refl _ _).
      + apply R1_idle. reflexivity.
      + apply E_idle; [reflexivity|exact I|exact Am].
    - exists []. reflexivity.
    - apply fin_same. }
  assert (S2 : JStep cl_lax origin_late (cfresh, ref_s2 m) (cfresh, sm2 m)).
  { apply (J_server cl_lax origin_late cfresh (ref_s2 m) (sm2 m)).
    - refine (W_answer origin_late (ref_s2 m) (Idled m) [r408b] t408b CClose true eq_refl eq_refl eq_refl _ _ _ _ _ _ _).
      + exact Rp.
      + discriminate.
      + intros _. reflexivity.
      + intros _ _. reflexivity.
      + intros _ _. vm_compute. reflexivity.
      + intros D. discriminate D.
      + intros X. discriminate X.
    - exists []. reflexivity.
    - apply fin_same. }
  assert (S3 : JStep cl_lax origin_late (cfresh, sm2 m) (cfresh, sm3 m)).
  { apply (J_server cl_lax origin_late cfresh (sm2 m) (sm3 m)).
    - refine (W_write origin_late (sm2 m) head408 smug_t _ _); [exact split408|right; left; reflexivity].
    - exists []. reflexivity.
    - apply fin_same. }
  (* the client throws away the head of that 408, sends its own request,
     and reads the rest as the response to it *)
  assert (S4 : JStep cl_lax origin_late (cfresh, sm3 m) (km1, sm3 m)).
  { apply (J_client cl_lax origin_late cfresh km1 (sm3 m)).
    - exact (K_arrive cl_lax cfresh head408 eq_refl ltac:(discriminate)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  assert (S5 : JStep cl_lax origin_late (km1, sm3 m) (km2, sm3 m)).
  { apply (J_client cl_lax origin_late km1 km2 (sm3 m)).
    - apply (K_extra cl_lax km1 CAdrift); [left; reflexivity|reflexivity| |discriminate].
      apply U_adrift. exact lax_adrift.
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  assert (S6 : JStep cl_lax origin_late (km2, sm3 m) (km3, sm3 m)).
  { apply (J_client cl_lax origin_late km2 km3 (sm3 m)).
    - exact (K_start cl_lax km2 gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  assert (S7 : JStep cl_lax origin_late (km3, sm3 m) (km3, sm4 m)).
  { apply (J_server cl_lax origin_late km3 (sm3 m) (sm4 m)).
    - refine (W_write origin_late (sm3 m) smug_t [] _ _); [symmetry; apply app_nil_r|right; left; reflexivity].
    - exists []. reflexivity.
    - apply fin_same. }
  assert (S8 : JStep cl_lax origin_late (km3, sm4 m) (km4, sm4 m)).
  { apply (J_client cl_lax origin_late km3 km4 (sm4 m)).
    - exact (K_arrive cl_lax km3 smug_t eq_refl ltac:(discriminate)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  assert (S9 : JStep cl_lax origin_late (km4, sm4 m) (km5, sm4 m)).
  { apply (J_client cl_lax origin_late km4 km5 (sm4 m)).
    - exact (K_final cl_lax km4 gq [] smug_r [] CKeep ltac:(left; reflexivity) eq_refl Cs ltac:(vm_compute; reflexivity)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  assert (T1 : exists t, JTr cl_lax origin_late [JNone] t (cfresh, ref_s2 m))
    by exact (jt_more cl_lax origin_late [] (cfresh, sfresh) (cfresh, ref_s2 m)
                (ex_intro _ [] (JT_here cl_lax origin_late)) S1).
  assert (T2 : exists t, JTr cl_lax origin_late [JNone; JNone] t (cfresh, sm2 m))
    by exact (jt_more cl_lax origin_late [JNone] (cfresh, ref_s2 m) (cfresh, sm2 m) T1 S2).
  assert (T3 : exists t, JTr cl_lax origin_late [JNone; JNone; JNone] t (cfresh, sm3 m))
    by exact (jt_more cl_lax origin_late [JNone; JNone] (cfresh, sm2 m) (cfresh, sm3 m) T2 S3).
  assert (T4 : exists t, JTr cl_lax origin_late [JNone; JNone; JNone; JNone] t (km1, sm3 m))
    by exact (jt_more cl_lax origin_late [JNone; JNone; JNone] (cfresh, sm3 m) (km1, sm3 m) T3 S4).
  assert (T5 : exists t, JTr cl_lax origin_late [JNone; JNone; JNone; JNone; JNone] t (km2, sm3 m))
    by exact (jt_more cl_lax origin_late [JNone; JNone; JNone; JNone] (km1, sm3 m) (km2, sm3 m) T4 S5).
  assert (T6 : exists t, JTr cl_lax origin_late [JNone; JNone; JNone; JNone; JNone; JNone] t (km3, sm3 m))
    by exact (jt_more cl_lax origin_late [JNone; JNone; JNone; JNone; JNone] (km2, sm3 m) (km3, sm3 m) T5 S6).
  assert (T7 : exists t, JTr cl_lax origin_late [JNone; JNone; JNone; JNone; JNone; JNone; JNone] t (km3, sm4 m))
    by exact (jt_more cl_lax origin_late [JNone; JNone; JNone; JNone; JNone; JNone] (km3, sm3 m) (km3, sm4 m) T6 S7).
  assert (T8 : exists t, JTr cl_lax origin_late [JNone; JNone; JNone; JNone; JNone; JNone; JNone; JNone] t (km4, sm4 m))
    by exact (jt_more cl_lax origin_late [JNone; JNone; JNone; JNone; JNone; JNone; JNone] (km3, sm4 m) (km4, sm4 m) T7 S8).
  exact (jt_more cl_lax origin_late [JNone; JNone; JNone; JNone; JNone; JNone; JNone; JNone]
           (km4, sm4 m) (km5, sm4 m) T8 S9).
Qed.

(** The interval of HS274's record is the client's own: from where it
    stood when it had consumed the 408's head to the end of its input. *)
Theorem cross_ic_ev : ic_ev l_cross = [(0, (length head408, length (c_all km5)))].
Proof. vm_compute. reflexivity. Qed.

Theorem cross_cpos : cpos km4 = length head408 /\ cpos km5 = length (c_all km5).
Proof. split; [vm_compute; reflexivity|vm_compute; reflexivity]. Qed.

(** [SOResp]'s hand-written [l_lax] is that labelling's record. *)
Theorem cross_recs_lax : recs l_cross = recs l_lax.
Proof. vm_compute. reflexivity. Qed.

(** So HS274 holds of the run's own records: the client filed a 200 in a
    place where the server's own group is the connection's 408, and the
    candidate by response says no. *)
Theorem cross_not_r_ev m : ~ InstAttribR km5 (sm4 m) l_cross.
Proof. intros IA. exact (lax_not_r m (attrib_r_recs _ _ _ _ (eq_sym cross_recs_lax) IA)). Qed.

Theorem cross_inst_v_ev : exists m t,
  JTr cl_lax origin_late l_cross t (km5, sm4 m) /\ JRun cl_lax origin_late jfresh (km5, sm4 m) /\
  InstAttribV km5 (sm4 m) l_cross /\ ~ InstAttribR km5 (sm4 m) l_cross /\
  c_got km5 = [(0, smug_r)] /\ s_said (sm4 m) = [[r408b]].
Proof.
  destruct cross_trace as (m & t & T). pose proof (jtr_jrun _ _ _ _ _ T) as J.
  exists m, t. split; [exact T|]. split; [exact J|].
  split.
  - destruct (conn_ends _ _ _ _ J) as (_ & Rs & _).
    pose proof (run_inv _ _ _ (fresh_inv origin_late) Rs) as Iv.
    destruct (si_said _ _ Iv) as (h & u & U & P & _).
    cbn [s_out s_left s_pre sm4 s_done s_log s_said pre_text firstn] in U, P.
    change [Idled m] with ([] ++ [Idled m]) in P. change [[r408b]] with ([] ++ [[r408b]]) in P.
    destruct (replies_snoc_inv _ _ _ _ _ _ P) as (v' & w & Eu & P0 & Rp).
    assert (Ev : v' = []) by (inversion P0 as [|l rs v a ws w0 k0 _ _ E1 E2 E3 E4]; [reflexivity|destruct l; discriminate E1]).
    subst v'. cbn [app] in Eu. subst u. rewrite !app_nil_r in U. subst w.
    intros i a e I L. rewrite cross_recs_lax in I. cbn in I. destruct I as [I|[]]. injection I as <- <- <-.
    exists [], (head408 ++ smug_t), [r408b]. cbn [firstn]. split; [constructor|]. split; [reflexivity|].
    split; [exists []; rewrite app_nil_r; reflexivity|]. split; [exists []; rewrite app_nil_r; reflexivity|].
    assert (0 < length smug_t) by (vm_compute; lia).
    split; [cbn [length]; lia|]. split; [vm_compute; lia|].
    left. split; [cbn; lia|]. exists (Idled m), h. split; [reflexivity|]. split; [reflexivity|]. exact Rp.
  - split; [exact (cross_not_r_ev m)|]. split; reflexivity.
Qed.

(** ** HS274's connection-end flags, read off the two ends' own steps

    The client's [HSEnd.got_rclose] is [false] because it read those
    octets as [CKeep]: its own archiving step, not an assumption.  The
    server's [HSEnd.said_rclose] is [true] because it wrote its last
    response with [CClose].  F215's warning stands: the two ends'
    readings of one connection differ here. *)
Theorem cross_end_from_read : exists m t,
  JTr cl_lax origin_late l_cross t (km5, sm4 m) /\
  ClientSays (c_role cl_lax) (c_end km4) (req_method gq) (c_in km4) (CRead smug_r [] CKeep) /\
  got_rclose km5 0 true = false /\ said_rclose (sm4 m) 0 true = true.
Proof.
  destruct cross_trace as (m & t & T). exists m, t. split; [exact T|].
  split.
  - cbn [c_role c_end c_in cl_lax km4]. apply CS_read. rewrite <- (app_nil_r smug_t).
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (smug_octets false) [])).
  - split; [vm_compute; reflexivity|vm_compute; reflexivity].
Qed.

(** ** HS505 again, on the records the run itself produces

    [HSDomains.exec_base_noviol_no] names a run of [HSHccFix.ExecBase]
    whose projection is a violation, but its record interval was written
    into the observation.  The same statement now carries the interval
    the run reports, [ic_ev l_cross]; the proof is
    [HSSafe6.hs274_hcc1_viol]'s, at this run's own server state.

    The writer's views come from the client's own requests ([iw_of]), the
    reader's from the server's own log ([ir_of], empty: it took no
    request), and the group's span is the server's own output under the
    same extraction the normal groups use ([cross_ig_from_spans]) - only
    untagged, since a connection-level 408 answers no request index.  So
    nothing in this observation is put in by hand. *)

Theorem cross_ig_from_spans m :
  [((0, length (s_out (sm4 m))), @None nat)]
  = map (fun sp => (sp, @None nat)) (H1Joint.spans_of 0 (ilens [t408b])).
Proof. vm_compute. reflexivity. Qed.

Theorem cross_viol_ev g : exists m t o wv rv,
  JTr cl_lax origin_late l_cross t (km5, sm4 m) /\ ExecBase cl_lax origin_late km5 (sm4 m) /\
  c_sent km5 = [gq] /\ c_got km5 = [(0, smug_r)] /\
  nth_error (s_said (sm4 m)) 0 = Some [r408b] /\
  RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of km5)) /\
  RHccI.ir o = map (vrow (qvf cxh g)) (ir_of km5 (sm4 m)) /\ RHccI.ip o = None /\
  RHccI.ig o = [((0, length (s_out (sm4 m))), None)] /\
  RHccI.ic o = ic_ev l_cross /\
  HCCv1.Viol (one o [] true [((0, length (s_out (sm4 m))), 408)] wv rv).
Proof.
  destruct cross_trace as (m & t & T). pose proof (jtr_jrun _ _ _ _ _ T) as J.
  assert (Eiw : iw_of km5 = [(qspan km5 0, gq)]) by reflexivity.
  assert (Eir : ir_of km5 (sm4 m) = []) by reflexivity.
  assert (Lq : fst (qspan km5 0) < snd (qspan km5 0)).
  { pose proof (proj2 (iw_of_seq cl_lax origin_late km5 (sm4 m) J)) as Ne.
    rewrite Eiw in Ne. cbn [map fst] in Ne. exact (Ne 0 ltac:(cbn [length]; lia)). }
  assert (Ne : (0, length (head408 ++ smug_t)) <> (length head408, length (head408 ++ smug_t))).
  { intros E. injection E as E1. pose proof head408_pos. lia. }
  exists m, t,
    (ocross (qvf cxh g gq) (qspan km5 0) (0, length (head408 ++ smug_t))
            (length head408, length (head408 ++ smug_t))),
    [((0, length (head408 ++ smug_t)), rv_conn true true r408b)],
    [((length head408, length (head408 ++ smug_t)), rv_of (req_method gq) true true smug_r)].
  split; [exact T|]. split; [exact J|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|].
  split; [cbn [ocross RHccI.iw]; rewrite Eiw; reflexivity|].
  split; [cbn [ocross RHccI.ir]; rewrite Eir; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [rewrite cross_ic_ev; reflexivity|].
  exact (cross_viol cxh g gq r408b smug_r (qspan km5 0)
           (0, length (head408 ++ smug_t)) (length head408, length (head408 ++ smug_t)) Lq
           ltac:(cbn [fst snd]; exact (Nat.lt_trans 0 (length head408) _ head408_pos smug_t_pos))
           ltac:(cbn [fst snd]; exact smug_t_pos) Ne).
Qed.

(** So the basic execution domain does not exclude a violation of HCC v1,
    and the reservation [HSDomains.exec_base_noviol_no] carried - that the
    record interval was not the run's - is gone. *)
Theorem exec_base_noviol_no_ev g : exists k s o wv rv,
  ExecBase cl_lax origin_late k s /\ (exists t, JTr cl_lax origin_late l_cross t (k, s)) /\
  RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of k)) /\
  RHccI.ir o = map (vrow (qvf cxh g)) (ir_of k s) /\
  RHccI.ic o = ic_ev l_cross /\
  HCCv1.Viol (one o [] true [((0, length (s_out s)), 408)] wv rv).
Proof.
  destruct (cross_viol_ev g) as (m & t & o & wv & rv & T & R & _ & _ & _ & Ew & Er & _ & _ & Ec & Vl).
  exists km5, (sm4 m), o, wv, rv.
  split; [exact R|]. split; [exists t; exact T|]. split; [exact Ew|].
  split; [exact Er|]. split; [exact Ec|exact Vl].
Qed.

(** ** The same violation with both sides' own end flags

    [HSSafe6.cross_viol] builds the reader's response view with
    [rend = true].  On this run that is not the reader's own value: the
    client archived the smuggled 200 with [CKeep], so
    [HSEnd.got_rclose] gives [false] (F215, and the HS-V-B review's note
    on #799).  The reader's end flag carries no [RResp5.EndWF]
    obligation, so the violation does not depend on it: this generalises
    [cross_viol] over that flag, and [cross_viol_faithful] then states
    the violation with each side's own value. *)

Theorem cross_viol_gen cx g q r r' sq0 sp sp' (rend : bool) :
  fst sq0 < snd sq0 -> fst sp < snd sp -> fst sp' < snd sp' -> sp <> sp' ->
  HCCv1.Viol (one (ocross (qvf cx g q) sq0 sp sp') [] true [(sp, 408)]
                  [(sp, rv_conn true true r)] [(sp', rv_of (req_method q) rend true r')]).
Proof.
  intros Lq Lp Lp' Ne. split.
  - apply (proj2 (one_wf _ _ _ _ _ _)).
    split.
    { split; [|constructor]. unfold RHccI.ObsWF, ocross;
        cbn [RHccI.iw RHccI.ir RHccI.ig RHccI.ic].
      split; [intros w E; injection E as <-; cbn [map fst]; exact (seq_one sq0 Lq)|].
      split; [cbn [map]; exact seq_nil|].
      split; [cbn [map fst]; exact (seq_one sp Lp)|cbn [map snd]; exact (seq_one sp' Lp')]. }
    split; [intros x s1 s2 I1 I2; destruct I1 as [E1|[]], I2 as [E2|[]];
            injection E1 as _ <-; injection E2 as _ <-; reflexivity|].
    split.
    + split; [intros s a b I1 I2; destruct I1 as [E1|[]], I2 as [E2|[]];
              injection E1 as _ <-; injection E2 as _ <-; reflexivity|].
      split; [intros s a b I1 I2; destruct I1 as [E1|[]], I2 as [E2|[]];
              injection E1 as _ <-; injection E2 as _ <-; reflexivity|].
      split; [intros s r0 I0; destruct I0 as [E|[]]; injection E as <- _;
              exists None; left; reflexivity|].
      split; [intros s r0 I0; destruct I0 as [E|[]]; injection E as <- _;
              exists 0; left; reflexivity|].
      split.
      * intros s j r0 sp0 v I0 N _. destruct I0 as [E|[]]. discriminate E.
      * intros i s r0 w sp0 v I0 Ew N I1.
        destruct I0 as [E|[]]. injection E as <- <-.
        cbn [ocross RHccI.iw] in Ew. injection Ew as <-.
        cbn [nth_error] in N. injection N as _ <-.
        destruct I1 as [E|[]]. injection E as <-.
        unfold qvf. cbn [rv_of rmeth]. rewrite (proj1 (qv_faithful cx (g q) q)).
        intros a b E1 E2. injection E1 as <-. injection E2 as <-. reflexivity.
    + split.
      * intros s a r0 b I0 I1 Ec. destruct I0 as [E|[]]. injection E as <- <-.
        destruct I1 as [E|[]]. injection E as <-.
        cbn [rv_conn rclose] in Ec. injection Ec as <-.
        split; [intros _; split; [reflexivity|reflexivity]|intros _; reflexivity].
      * split; [intros sp0 E; discriminate E|].
        intros s st r0 I0 I1. destruct I0 as [E|[]]. injection E as <- <-.
        destruct I1 as [E|[]]. injection E as Es _. exfalso. exact (Ne (eq_sym Es)).
  - intros Hc. exact (ocross_not_hccixr _ sq0 sp sp' _ Ne (proj1 (proj1 (one_cons _ _ _ _ _ _) Hc))).
Qed.

Theorem cross_viol_faithful g : exists m t o,
  JTr cl_lax origin_late l_cross t (km5, sm4 m) /\ ExecBase cl_lax origin_late km5 (sm4 m) /\
  said_rclose (sm4 m) 0 true = true /\ got_rclose km5 0 true = false /\
  RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of km5)) /\
  RHccI.ir o = map (vrow (qvf cxh g)) (ir_of km5 (sm4 m)) /\ RHccI.ip o = None /\
  RHccI.ig o = [((0, length (s_out (sm4 m))), None)] /\
  RHccI.ic o = ic_ev l_cross /\
  HCCv1.Viol (one o [] true [((0, length (s_out (sm4 m))), 408)]
                [((0, length (s_out (sm4 m))), rv_conn (said_rclose (sm4 m) 0 true) true r408b)]
                [((length head408, length (c_all km5)), rv_of (req_method gq) (got_rclose km5 0 true) true smug_r)]).
Proof.
  destruct cross_trace as (m & t & T). pose proof (jtr_jrun _ _ _ _ _ T) as J.
  assert (Eiw : iw_of km5 = [(qspan km5 0, gq)]) by reflexivity.
  assert (Eir : ir_of km5 (sm4 m) = []) by reflexivity.
  assert (Lq : fst (qspan km5 0) < snd (qspan km5 0)).
  { pose proof (proj2 (iw_of_seq cl_lax origin_late km5 (sm4 m) J)) as Ne.
    rewrite Eiw in Ne. cbn [map fst] in Ne. exact (Ne 0 ltac:(cbn [length]; lia)). }
  assert (Ne : (0, length (head408 ++ smug_t)) <> (length head408, length (head408 ++ smug_t))).
  { intros E. injection E as E1. pose proof head408_pos. lia. }
  exists m, t,
    (ocross (qvf cxh g gq) (qspan km5 0) (0, length (head408 ++ smug_t))
            (length head408, length (head408 ++ smug_t))).
  split; [exact T|]. split; [exact J|]. split; [reflexivity|]. split; [reflexivity|].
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

(** ** The idle 408 with an ordinary request (HS478): its own labels too

    The third special regression is the safe one: [HFMultiEx.idle_crosses],
    the connection-level 408 answered to a client that sent a plain GET.
    [HSSafe6.idle_hcc1_safe] writes its interval in as well.  The run has
    the same shape as the gap run - only the request differs - so the
    labels are the same list, and its close flags agree on both sides
    ([HSEnd.idle_end_agree]), so the views here are each side's own. *)

Definition ik1 : cconn := mkCconn [] [] EOpen [gq] [gq] [] [] gu MSend.
Definition ik2 : cconn := mkCconn [] [] EOpen [gq] [gq] [] gu [] MSend.
Definition ik3 : cconn := mkCconn HFMultiEx.t408 HFMultiEx.t408 EOpen [gq] [gq] [] gu [] MSend.
Definition ik4 : cconn := mkCconn HFMultiEx.t408 [] EOpen [gq] [] [(0, HFMultiEx.r408)] gu [] MClosed.
Definition is1 (m : bytes) : sconn := mkSconn [] [] EOpen [Idled m] Halted true 0 [] [] [] WOpen [].
Definition is2 (m : bytes) : sconn :=
  mkSconn [] [] EOpen [Idled m] Halted true 1 [[HFMultiEx.r408]] [] HFMultiEx.t408 WLast [].
Definition is3 (m : bytes) : sconn :=
  mkSconn [] [] EOpen [Idled m] Halted true 1 [[HFMultiEx.r408]] HFMultiEx.t408 [] WLast [].

Theorem idle_strun : exists m, STRun cl2 origin_idle l_opts (ik4, is3 m).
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
  assert (T1 : STRun cl2 origin_idle [JNone] (ik1, sfresh)).
  { exact (ST_step cl2 origin_idle [] (cfresh, sfresh) (ik1, sfresh) (ST_here _ _)
             (J_client cl2 origin_idle cfresh ik1 sfresh
                (K_start cl2 cfresh gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T2 : STRun cl2 origin_idle [JNone; JNone] (ik2, sfresh)).
  { exact (ST_step cl2 origin_idle [JNone] (ik1, sfresh) (ik2, sfresh) T1
             (J_client cl2 origin_idle ik1 ik2 sfresh
                (K_write cl2 ik1 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T3 : STRun cl2 origin_idle [JNone; JNone; JNone] (ik2, is1 m)).
  { exact (ST_step cl2 origin_idle [JNone; JNone] (ik2, sfresh) (ik2, is1 m) T2
             (J_server cl2 origin_idle ik2 sfresh (is1 m)
                (W_take origin_idle sfresh (Idled m) Halted [] true eq_refl (R1_idle _ _ _ [] m eq_refl)
                   (E_idle origin_idle EOpen [] m eq_refl I Am))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T4 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone] (ik2, is2 m)).
  { exact (ST_step cl2 origin_idle [JNone; JNone; JNone] (ik2, is1 m) (ik2, is2 m) T3
             (J_server cl2 origin_idle ik2 (is1 m) (is2 m)
                (W_answer origin_idle (is1 m) (Idled m) [HFMultiEx.r408] HFMultiEx.t408 CClose true eq_refl eq_refl eq_refl Wr
                   ltac:(discriminate) ltac:(auto) ltac:(auto) ltac:(intros _ _; vm_compute; reflexivity)
                   ltac:(discriminate) (fun X => ltac:(discriminate X)))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T5 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone] (ik2, is3 m)).
  { exact (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone] (ik2, is2 m) (ik2, is3 m) T4
             (J_server cl2 origin_idle ik2 (is2 m) (is3 m)
                (W_write origin_idle (is2 m) HFMultiEx.t408 [] (eq_sym (app_nil_r _)) (or_intror (or_introl eq_refl)))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T6 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone] (ik3, is3 m)).
  { exact (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone; JNone] (ik2, is3 m) (ik3, is3 m) T5
             (J_client cl2 origin_idle ik2 ik3 (is3 m)
                (K_arrive cl2 ik2 HFMultiEx.t408 eq_refl ltac:(discriminate))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  exact (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone] (ik3, is3 m) (ik4, is3 m) T6
           (J_client cl2 origin_idle ik3 ik4 (is3 m)
              (K_final cl2 ik3 gq [] HFMultiEx.r408 [] CClose (or_introl eq_refl) eq_refl Cs eq_refl)
              (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
Qed.

Theorem idle_safe_ev g : exists m o,
  STRun cl2 origin_idle l_opts (ik4, is3 m) /\ JRun cl2 origin_idle jfresh (ik4, is3 m) /\
  said_rclose (is3 m) 0 true = true /\ got_rclose ik4 0 true = true /\
  RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of ik4)) /\
  RHccI.ir o = map (vrow (qvf cxh g)) (ir_of ik4 (is3 m)) /\ RHccI.ip o = None /\
  RHccI.ig o = [((0, length HFMultiEx.t408), None)] /\
  RHccI.ic o = ic_ev l_opts /\
  HCCv1.Safe (one o [] true [((0, length HFMultiEx.t408), 408)]
                [((0, length HFMultiEx.t408), rv_conn (said_rclose (is3 m) 0 true) true HFMultiEx.r408)]
                [((0, length HFMultiEx.t408), rv_of (req_method gq) (got_rclose ik4 0 true) true HFMultiEx.r408)]).
Proof.
  destruct idle_strun as (m & T). pose proof (steady_run _ _ _ (strun_steady _ _ _ _ T)) as R.
  assert (Eiw : iw_of ik4 = [(qspan ik4 0, gq)]) by reflexivity.
  assert (Eir : ir_of ik4 (is3 m) = []) by reflexivity.
  assert (Lq : fst (qspan ik4 0) < snd (qspan ik4 0)).
  { pose proof (proj2 (iw_of_seq cl2 origin_idle ik4 (is3 m) R)) as Ne.
    rewrite Eiw in Ne. cbn [map fst] in Ne. exact (Ne 0 ltac:(cbn [length]; lia)). }
  exists m, (oidle (qvf cxh g gq) (qspan ik4 0) (0, length HFMultiEx.t408)).
  split; [exact T|]. split; [exact R|]. split; [reflexivity|]. split; [reflexivity|].
  split; [cbn [oidle RHccI.iw]; rewrite Eiw; reflexivity|].
  split; [cbn [oidle RHccI.ir]; rewrite Eir; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [rewrite opts_ic_ev; reflexivity|].
  change (said_rclose (is3 m) 0 true) with true. change (got_rclose ik4 0 true) with true.
  exact (idle_safe_views cxh g gq HFMultiEx.r408 (qspan ik4 0) (0, length HFMultiEx.t408) Lq
           ltac:(cbn [fst snd]; exact t408_pos) gq_target ltac:(vm_compute; reflexivity) r408_bnd).
Qed.
