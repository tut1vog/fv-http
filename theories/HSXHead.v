(** * HS624: a real HTTP/1.1 execution where the two sides frame the
      connection's own 408 differently

    The run of HS516 again, with one change: the second request, the one
    still unanswered when the connection times out, is a HEAD.  The
    server times out before that request arrives, so it answers with a
    connection-level 408 and closes, exactly as before, and the client
    files that 408 under request 1.

    The two sides then form the same boundary from different rules.  The
    server has no request method - it wrote the 408 for no exchange - so
    it goes by its own fields, which carry [Content-Length: 0]: the body
    is the zero bytes it wrote ([bnd_srv], [Len 0]).  The client has the
    method of the request it is waiting on, and RFC 9112 6.3 item 1 says
    a response to HEAD has no content whatever the fields say: it reads
    [NoBody].  Both read the same bytes, the same fields, the same empty
    body and the same closing.

    This is the execution SD-II asked for in V-C8 (F257): on the frozen
    HCC-X v0.1 the 408 clause does not apply, because [XOneH1B.hok]
    compares [h1bd], and the client's filing of the 408 under request 1
    is then a plain misattribution - the verdict is [XOneH1B.HViol].

    What is proved here, and what is not (HS-F259).  Proved: the two
    sides agree on the nine items of [hok] other than [h1bd]
    ([head_agree_but_bnd]), [hok] itself fails ([head_not_hok]), the 408
    clause therefore does not apply ([head_no_res408]), and the frozen
    verdict on this execution is [XOneH1B.HViol] ([head_viol],
    [head_not_safe]).  [hok_conn] is a local mirror of the relaxation's
    nine-item agreement, used to say which item the frozen judgement
    turns on; the relaxed [HSafe] of this execution is *not* proved
    here.  That verdict belongs to SD-II's F260, against the candidate
    definitions of [UViewC]; HS does not build a candidate of its own.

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
  HSEnd HSGap HSDomains HSEvent HSLayers HSShould HSBoth HSAfter HSPrefix HSResolve HSDomRun HSNeeded HSStatus HSFinal HSLow HSRegress HSLayout HSSeam HSCond HSPre HSSides HSNoViol HSConverge HSXObs HSXViews.
From FvHttp Require RHccI XOne XOneView XOneDec XOneH1B.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
From FvHttp Require Import HSXViews.

Set Default Goal Selector "!".

Local Notation xrow := (span * option nat * XOneH1B.hv)%type.

(** ** The states

    The first exchange is the one of [HSAfter]: a GET, read, answered
    with the 200 of [ok3], read.  From [ak4] on the client's second
    request is a HEAD. *)

Definition hq : request := q_of (B "HEAD").
Definition hu : bytes := ser hq.

Definition bk5 : cconn := mkCconn ok3 [] EOpen [gq; hq] [hq] [(0, ok3_r)] gu hu MSend.
Definition bk6 : cconn := mkCconn ok3 [] EOpen [gq; hq] [hq] [(0, ok3_r)] (gu ++ hu) [] MSend.
Definition bk7 : cconn :=
  mkCconn (ok3 ++ HFMultiEx.t408) HFMultiEx.t408 EOpen [gq; hq] [hq] [(0, ok3_r)] (gu ++ hu) [] MSend.
Definition bk8 : cconn :=
  mkCconn (ok3 ++ HFMultiEx.t408) [] EOpen [gq; hq] [] [(0, ok3_r); (1, HFMultiEx.r408)] (gu ++ hu) [] MClosed.

(** ** The run *)

Theorem head_run : STRun cl2 origin_idle l_after (bk8, as7 []).
Proof.
  pose proof HSAfter.answers_nil as Am. pose ([] : bytes) as m.
  assert (V : ReqOctets strict gu gq false)
    by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (Vh : ReqOctets strict hu hq false)
    by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip hq z ltac:(vm_compute; reflexivity))).
  assert (Rq : forall z, Req lenient_req (gu ++ z) gq z false)
    by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ V) z)).
  assert (G : MayGoOn false gq false) by (split; [reflexivity|exact (kept_req _ _ _ (Rq []))]).
  assert (U : RspOctets rstrict (B "GET") ok3 ok3_r CKeep).
  { pose proof (resp_exec_sound rstrict false 200 (B "GET") ok3 ok3_r [] CKeep ltac:(vm_compute; reflexivity)) as R.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. }
  assert (Wr : Replied (Took gq) [ok3_r] ok3 CKeep)
    by (exists false; apply W_final; [exact U|reflexivity|discriminate]).
  assert (U8 : RspOctets rstrict (B "HEAD") HFMultiEx.t408 HFMultiEx.r408 CClose).
  { pose proof (resp_exec_sound rstrict false 200 (B "HEAD") HFMultiEx.t408 HFMultiEx.r408 [] CClose ltac:(vm_compute; reflexivity)) as R.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. }
  assert (Wr8 : Replied (Idled m) [HFMultiEx.r408] HFMultiEx.t408 CClose).
  { exists HFMultiEx.r408, false. split; [reflexivity|]. split; [reflexivity|].
    apply bare_refusal. cbn [In]. tauto. }
  assert (Cs : forall z, ClientSays RoleUA EOpen (B "GET") (ok3 ++ z) (CRead ok3_r z CKeep)).
  { intros z. apply CS_read.
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) z)). }
  assert (Cs8 : ClientSays RoleUA EOpen (B "HEAD") HFMultiEx.t408 (CRead HFMultiEx.r408 [] CClose)).
  { apply CS_read. rewrite <- (app_nil_r HFMultiEx.t408).
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U8 false) [])). }
  assert (C0 : forall a, Begins ([] : bytes) a) by (intros a; exists a; reflexivity).
  assert (Cr : forall a : bytes, Begins a a) by (intros a; exists []; symmetry; apply app_nil_r).
  assert (Cg : Begins gu (gu ++ hu)) by (exists hu; reflexivity).
  (* the first exchange, as in HSAfter *)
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
  (* the second request is a HEAD, and the server never reads it *)
  assert (T9 : STRun cl2 origin_idle (firstn 8 l_after ++ [JNone]) (bk5, as4)).
  { exact (ST_step cl2 origin_idle (firstn 8 l_after) (ak4, as4) (bk5, as4) T8
             (J_client cl2 origin_idle ak4 bk5 as4
                (K_start cl2 ak4 hq hu false eq_refl eq_refl eq_refl Vh ltac:(discriminate) ltac:(reflexivity))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T10 : STRun cl2 origin_idle (firstn 9 l_after ++ [JNone]) (bk6, as4)).
  { exact (ST_step cl2 origin_idle (firstn 9 l_after) (bk5, as4) (bk6, as4) T9
             (J_client cl2 origin_idle bk5 bk6 as4
                (K_write cl2 bk5 hu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  (* the connection's own 408 *)
  assert (T11 : STRun cl2 origin_idle (firstn 10 l_after ++ [JNone]) (bk6, as5 m)).
  { exact (ST_step cl2 origin_idle (firstn 10 l_after) (bk6, as4) (bk6, as5 m) T10
             (J_server cl2 origin_idle bk6 as4 (as5 m)
                (W_take origin_idle as4 (Idled m) Halted [] true eq_refl (R1_idle _ _ _ [] m eq_refl)
                   (E_idle origin_idle EOpen [] m eq_refl I Am))
                Cg (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T12 : STRun cl2 origin_idle (firstn 11 l_after ++ [JNone]) (bk6, as6 m)).
  { refine (ST_step cl2 origin_idle (firstn 11 l_after) (bk6, as5 m) (bk6, as6 m) T11
             (J_server cl2 origin_idle bk6 (as5 m) (as6 m)
                (W_answer origin_idle (as5 m) (Idled m) [HFMultiEx.r408] HFMultiEx.t408 CClose true eq_refl eq_refl eq_refl Wr8
                   ltac:(discriminate) ltac:(auto) ltac:(auto) _ ltac:(discriminate)
                   (fun X => ltac:(discriminate X)))
                Cg (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
    intros _ _. vm_compute. reflexivity. }
  assert (T13 : STRun cl2 origin_idle (firstn 12 l_after ++ [JNone]) (bk6, as7 m)).
  { exact (ST_step cl2 origin_idle (firstn 12 l_after) (bk6, as6 m) (bk6, as7 m) T12
             (J_server cl2 origin_idle bk6 (as6 m) (as7 m)
                (W_write origin_idle (as6 m) HFMultiEx.t408 [] (eq_sym (app_nil_r _)) (or_intror (or_introl eq_refl)))
                Cg (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T14 : STRun cl2 origin_idle (firstn 13 l_after ++ [JNone]) (bk7, as7 m)).
  { exact (ST_step cl2 origin_idle (firstn 13 l_after) (bk6, as7 m) (bk7, as7 m) T13
             (J_client cl2 origin_idle bk6 bk7 (as7 m)
                (K_arrive cl2 bk6 HFMultiEx.t408 eq_refl ltac:(discriminate))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  exact (ST_step cl2 origin_idle (firstn 14 l_after) (bk7, as7 m) (bk8, as7 m) T14
           (J_client cl2 origin_idle bk7 bk8 (as7 m)
              (K_final cl2 bk7 hq [] HFMultiEx.r408 [] CClose (or_introl eq_refl) eq_refl Cs8 eq_refl)
              (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
Qed.

(** The two boundaries, as the execution forms them. *)
Lemma head_cl_bnd : bnd_of (req_method hq) HFMultiEx.r408 = Some NoBody.
Proof. vm_compute. reflexivity. Qed.

Lemma head_srv_bnd : bnd_srv HFMultiEx.r408 = Len 0.
Proof. vm_compute. reflexivity. Qed.

(** ** The observation

    Built exactly as the one of HS619, from this run's own records. *)

Definition hsq1 : nat * nat := (length gu, length gu + length hu).

Definition head_qrd (cx : HFTargetUri.inbound) (g : request -> nat) : list xrow :=
  qrows (qspan bk8) 0 (took_prefix (s_log (as7 []))) (fun q => XOneH1B.HQ (qvf cx g q)).

Definition head_xf (cx : HFTargetUri.inbound) (g : request -> nat) : XOneH1B.hobs :=
  XOneH1B.HObs
    (XOneH1B.BDir (cl_writes cx g bk8) (head_qrd cx g) None true true)
    (XOneH1B.BDir (srv_writes_full (as7 []) [ok3; HFMultiEx.t408]) (cl_takes_full bk8 l_after) None true true)
    [] (cl_cq bk8) (cl_cr bk8) (srv_sq (as7 [])) (srv_sr (as7 [])) XOne.FromHF XOne.FromHF true.

(** ** HS-F260: what ties this observation to the run

    [head_run] is one concrete run, not an existential over the idle
    marker, and [bk8] with [as7 []] is its final state - the state
    [head_xf] is built from.  As in [HSXViews], the only data written in
    by hand is the list of response texts the span layout needs:
    [head_said] and [head_out] say that list is what the run's own
    records hold, [HSXViews.after_ok3_octets] and
    [HSXViews.after_t408_octets] that each text is the octet form of the
    response recorded for it, and [head_buffers] gives the execution
    fact behind the complete flags - at the end the client has written
    everything it had and read everything that arrived, and the server
    has read everything that reached it.  Note what the run does *not*
    deliver: the HEAD request's bytes never reach the server, which is
    why it has no method for the 408.

    The flags themselves are still fields the observation declares, so
    this stays a reachable execution with an observation assembled by
    hand over its final state, not a uniform projection.  Coordinates
    are the raw wire bytes of the run (SD-II V-15). *)
Lemma head_said : s_said (as7 []) = [[ok3_r]; [HFMultiEx.r408]].
Proof. reflexivity. Qed.

Lemma head_out : s_out (as7 []) = concat [ok3; HFMultiEx.t408].
Proof. cbn [concat]. rewrite app_nil_r. reflexivity. Qed.

Lemma head_buffers :
  c_left bk8 = [] /\ c_in bk8 = [] /\ s_in (as7 []) = [] /\ s_left (as7 []) = [] /\
  s_done (as7 []) = length (s_said (as7 [])) /\ s_all (as7 []) = gu.
Proof. repeat split. Qed.

Lemma head_sent : length (c_sent bk8) = 2.
Proof. vm_compute. reflexivity. Qed.

Lemma head_hq_bw cx g :
  XOneH1B.bw (XOneH1B.hq (head_xf cx g)) =
  [(sq0, Some 0, XOneH1B.HQ (qvf cx g gq)); (hsq1, Some 1, XOneH1B.HQ (qvf cx g hq))].
Proof. cbn [XOneH1B.hq XOneH1B.bw head_xf]. unfold cl_writes. vm_compute. reflexivity. Qed.

Lemma head_hq_br cx g :
  XOneH1B.br (XOneH1B.hq (head_xf cx g)) = [(sq0, Some 0, XOneH1B.HQ (qvf cx g gq))].
Proof. cbn [XOneH1B.hq XOneH1B.br head_xf]. unfold head_qrd. vm_compute. reflexivity. Qed.

Lemma head_br cx g :
  XOneH1B.br (XOneH1B.hr (head_xf cx g)) =
  [(sp200, Some 0, rsp_hv_known (cmeth bk8 0) HFDuplexEx.ok3_r false);
   (sp408, Some 1, rsp_hv_known (cmeth bk8 1) HFMultiEx.r408 true)].
Proof. vm_compute. reflexivity. Qed.

Lemma head_bw cx g :
  XOneH1B.bw (XOneH1B.hr (head_xf cx g)) =
  [(sp200, Some 0, rsp_hv_known (req_method gq) HFDuplexEx.ok3_r false);
   (sp408, None, rsp_hv_conn HFMultiEx.r408 true)].
Proof. vm_compute. reflexivity. Qed.

Lemma head_cmeth : cmeth bk8 0 = req_method gq /\ cmeth bk8 1 = req_method hq.
Proof. vm_compute. split; reflexivity. Qed.

Lemma head_states cx g :
  XOneH1B.hcq (head_xf cx g) = [(0, XOne.Ended); (1, XOne.Ended)] /\
  XOneH1B.hcr (head_xf cx g) = [(0, XOne.Ended); (1, XOne.Ended)] /\
  XOneH1B.hsq (head_xf cx g) = [(0, XOne.Ended)] /\
  XOneH1B.hsr (head_xf cx g) = [(0, XOne.Ended)].
Proof. cbn [XOneH1B.hcq XOneH1B.hcr XOneH1B.hsq XOneH1B.hsr head_xf]. vm_compute. repeat split. Qed.

Theorem head_xf_wf cx g : XOneH1B.HWF (head_xf cx g).
Proof.
  split; [|split].
  - apply (xobs_wf_crit _ 2 1); reflexivity.
  - split; [|split].
    + replace (map XOneH1B.bsp (XOneH1B.bw (XOneH1B.hq (head_xf cx g)))) with [sq0; hsq1]
        by (rewrite (head_hq_bw cx g); reflexivity).
      apply seq_two; vm_compute; lia.
    + replace (map XOneH1B.bsp (XOneH1B.br (XOneH1B.hq (head_xf cx g)))) with [sq0]
        by (rewrite (head_hq_br cx g); reflexivity).
      apply seq_one. vm_compute. lia.
    + intros p E. discriminate E.
  - split; [|split].
    + replace (map XOneH1B.bsp (XOneH1B.bw (XOneH1B.hr (head_xf cx g)))) with [sp200; sp408]
        by (rewrite (head_bw cx g); reflexivity).
      apply seq_two; vm_compute; lia.
    + replace (map XOneH1B.bsp (XOneH1B.br (XOneH1B.hr (head_xf cx g)))) with [sp200; sp408]
        by (rewrite (head_br cx g); reflexivity).
      apply seq_two; vm_compute; lia.
    + intros p E. discriminate E.
Qed.

(** ** The two sides disagree on the boundary and on nothing else

    [hok_conn] is HS's local mirror of the relaxation SD-II approved in
    V-C8: the comparison of two views of a connection-level response
    without [h1bd].  SD-II owns the candidate; this is here only to say
    precisely which component the frozen comparison turns on. *)

Definition hok_conn (a b : XOneH1B.hv) : Prop :=
  RHop4.agree eq (XOneH1B.h1k a) (XOneH1B.h1k b) /\
  RHop4.agree eq (XOneH1B.h1m a) (XOneH1B.h1m b) /\
  RHop4.agree SFinal.tok_u (XOneH1B.h1t a) (XOneH1B.h1t b) /\
  RHop4.agree RField5.fsame (XOneH1B.h1f a) (XOneH1B.h1f b) /\
  RHop4.agree eq (XOneH1B.h1c a) (XOneH1B.h1c b) /\
  RHop4.agree RField5.fsame (XOneH1B.h1tr a) (XOneH1B.h1tr b) /\
  RHop4.agree eq (XOneH1B.h1st a) (XOneH1B.h1st b) /\
  RHop4.agree eq (XOneH1B.h1me a) (XOneH1B.h1me b) /\
  RHop4.agree eq (XOneH1B.h1cl a) (XOneH1B.h1cl b).

Theorem head_agree_but_bnd :
  hok_conn (rsp_hv_conn HFMultiEx.r408 true) (rsp_hv_known (req_method hq) HFMultiEx.r408 true).
Proof.
  unfold hok_conn, rsp_hv_conn, rsp_hv_known.
  cbn [XOneH1B.h1k XOneH1B.h1m XOneH1B.h1t XOneH1B.h1f XOneH1B.h1c XOneH1B.h1tr XOneH1B.h1st XOneH1B.h1me XOneH1B.h1cl].
  split; [intros a b Ea Eb; congruence|].
  split; [intros a b Ea Eb; congruence|].
  split; [intros a b Ea Eb; discriminate Ea|].
  split; [intros a b Ea Eb; injection Ea as <-; injection Eb as <-; apply XOneView.fsame_refl|].
  split; [intros a b Ea Eb; congruence|].
  split; [intros a b Ea Eb; injection Ea as <-; injection Eb as <-; apply XOneView.fsame_refl|].
  split; [intros a b Ea Eb; discriminate Ea|].
  split; [intros a b Ea Eb; discriminate Ea|].
  intros a b Ea Eb; congruence.
Qed.

Theorem head_not_hok :
  ~ XOneH1B.hok (rsp_hv_conn HFMultiEx.r408 true) (rsp_hv_known (req_method hq) HFMultiEx.r408 true).
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & Hb & _).
  assert (E : Len 0 = NoBody).
  { apply (Hb (Len 0) NoBody).
    - cbn [rsp_hv_conn XOneH1B.h1bd]. rewrite head_srv_bnd. reflexivity.
    - cbn [rsp_hv_known XOneH1B.h1bd]. exact head_cl_bnd. }
  discriminate E.
Qed.

(** ** On the frozen v0.1 the 408 clause does not apply *)

Lemma tail_of_two {A} (a b : A) pre z : [a; b] = pre ++ [z] -> z = b.
Proof.
  intros E. change [a; b] with ([a] ++ [b]) in E.
  destruct (app_inj_tail pre [a] z b (eq_sym E)) as (_ & Ez). exact Ez.
Qed.

Theorem head_no_res408 cx g k : ~ XOneH1B.Res408 (head_xf cx g) k.
Proof.
  intros (pre & z & prew & y & Ebr & _ & _ & Ebw & _ & _ & _ & _ & _ & Hok & _).
  rewrite (head_br cx g) in Ebr. rewrite (head_bw cx g) in Ebw.
  pose proof (tail_of_two _ _ _ _ Ebr) as ->. pose proof (tail_of_two _ _ _ _ Ebw) as ->.
  cbn [XOneH1B.bval snd] in Hok. rewrite (proj2 head_cmeth) in Hok.
  exact (head_not_hok Hok).
Qed.

(** The client's filing of the 408 under request 1 is a misattribution
    in the candidate's sense, as in HS620, and now nothing excuses it. *)
Theorem head_misattr cx g : XOne.Misattr (XOne.rsp (XOneH1B.xone (head_xf cx g))).
Proof.
  exists (XOne.Rd 1 (Some 1) (XOneH1B.srcof (XOneH1B.bw (XOneH1B.hr (head_xf cx g))) sp408)
            (rsp_hv_known (cmeth bk8 1) HFMultiEx.r408 true)),
         (XOne.Wr (0, 1) None (rsp_hv_conn HFMultiEx.r408 true)).
  split.
  { cbn [XOneH1B.xone XOne.rsp XOneH1B.xdir XOne.r]. rewrite app_nil_r.
    apply in_map_iff. exists (1, (sp408, Some 1, rsp_hv_known (cmeth bk8 1) HFMultiEx.r408 true)).
    split; [reflexivity|]. apply in_indexed. rewrite (head_br cx g). reflexivity. }
  split.
  { cbn [XOneH1B.xone XOne.rsp XOneH1B.xdir XOne.w].
    apply in_map_iff. exists (1, (sp408, None, rsp_hv_conn HFMultiEx.r408 true)).
    split; [reflexivity|]. apply in_indexed. rewrite (head_bw cx g). reflexivity. }
  split; [cbn [XOne.rs]; rewrite (head_bw cx g); vm_compute; reflexivity|].
  cbn [XOne.rk XOne.wk]. discriminate.
Qed.

Theorem head_conflict cx g : XOneH1B.HConflict (head_xf cx g).
Proof.
  split.
  - left. right. left. left. exact (head_misattr cx g).
  - intros k R. destruct (head_no_res408 cx g k R).
Qed.

(** ** HS625: the frozen verdict

    The same execution that HS623 judged safe is judged a violation once
    the client's pending request is a HEAD - and the only difference
    between the two runs is which rule each side used to find the end of
    a response both of them read in full. *)
Theorem head_viol cx g : XOneH1B.HViol (head_xf cx g).
Proof. split; [exact (head_xf_wf cx g)|exact (head_conflict cx g)]. Qed.

Theorem head_not_safe cx g : ~ XOneH1B.HSafe (head_xf cx g).
Proof. intros (_ & Nc & _). exact (Nc (head_conflict cx g)). Qed.
