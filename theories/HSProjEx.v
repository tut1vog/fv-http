(** * HS464: the regression for normal executions

    HS463 proved the verdict for a class of executions; this file shows the
    class is not empty, on two concrete runs of [HFMultiEx]'s client and
    origin.

    - [two_safe]: the pipelined run [HFMultiEx.two_k] / [HFMultiEx.two_s] --
      two GETs sent back to back, both read as requests, both answered,
      both responses read and filed by the client.
    - [one_safe]: the single exchange, built here as [one_done] (the same
      steps as [HFMultiEx.two_done] with one request instead of two).

    Both satisfy every condition of [HSProjConn.conn_projection_safe], so
    the candidate's verdict on their projections is [HSHccFix.HSafe].  The
    conditions are checked on the concrete states, not assumed: the log
    holds only [HFSeq.Took], the client filed one record per response and
    none beyond, the server has no partial read and nothing in flight.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct HSBody HSGroups HSClient HSLocal HSFramed HSIdleHead HSIdleAnswer HSIdleFrozen HSIdlePre HSKeepStrict HSHccFix HSProjReq HSProjResp HSProjIg HSProjIc HSProjWf HSProjNone HSProjConn.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Import RHccI.

(** ** The pipelined run *)
Lemma two_reads : reads two_k.
Proof. left. reflexivity. Qed.

Lemma two_headknown : HeadKnown two_k two_s.
Proof.
  intros [|[|[|i]]] a m q N Fa; cbv [two_s s_log nth_error] in N; try discriminate N;
    injection N as <-; discriminate Fa.
Qed.

Lemma two_nopartial : NoPartial two_s.
Proof. intros q E. discriminate E. Qed.

Theorem two_safe : exists o, iw o = Some (iw_of two_k) /\ ir o = ir_of two_k two_s /\ HSafe o.
Proof.
  destruct two_done as (Sy & F & Ow).
  pose proof (steady_run _ _ _ Sy) as R.
  assert (Ld : 1 < s_done two_s) by (cbv [two_s s_done]; lia).
  assert (Lo : 1 < c_owner two_k) by (rewrite Ow; lia).
  destruct (resp_group_span cl2 origin2 two_k two_s 1 Sy F two_reads Lo Ld) as (a & b & S0 & _).
  apply (conn_projection_safe cl2 origin2 two_k two_s 1 a b R two_headknown Sy two_reads
           two_nopartial S0).
  - cbv [two_s s_done]. reflexivity.
  - rewrite Ow. reflexivity.
  - intros [|[|i]] Li; [exists gq; reflexivity|exists gq; reflexivity|lia].
  - intros j r I. cbv [two_k c_got] in I.
    destruct I as [E|[E|[]]]; injection E as <- _; lia.
Qed.

(** ** The single exchange *)
Definition one_done_k : cconn :=
  mkCconn ok3 [] EOpen [gq] [] [(0, ok3_r)] gu [] MSend.
Definition one_done_s : sconn :=
  mkSconn gu [] EOpen [Took gq] Reading false 1 [[ok3_r]] ok3 [] WOpen [].

Theorem one_done : Steady cl2 origin2 (one_done_k, one_done_s) /\
  Framings one_done_k one_done_s /\ c_owner one_done_k = 1.
Proof.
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
  assert (Cs : forall z, ClientSays RoleUA EOpen (B "GET") (ok3 ++ z) (CRead ok3_r z CKeep)).
  { intros z. apply CS_read.
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) z)). }
  set (k1 := mkCconn [] [] EOpen [gq] [gq] [] [] gu MSend).
  set (k2 := mkCconn [] [] EOpen [gq] [gq] [] gu [] MSend).
  set (s1 := mkSconn gu gu EOpen [] Reading false 0 [] [] [] WOpen []).
  set (s2 := mkSconn gu [] EOpen [Took gq] Reading false 0 [] [] [] WOpen []).
  set (s3 := mkSconn gu [] EOpen [Took gq] Reading false 1 [[ok3_r]] [] ok3 WOpen []).
  set (k3 := mkCconn ok3 ok3 EOpen [gq] [gq] [] gu [] MSend).
  assert (C0 : forall a, Begins [] a) by (intros a; exists a; reflexivity).
  assert (Cr : forall a, Begins a a) by (intros a; exists []; symmetry; apply app_nil_r).
  assert (Y1 : Steady cl2 origin2 (k1, sfresh)).
  { refine (SY_step _ _ _ _ (SY_here _ _) (J_client cl2 origin2 cfresh k1 sfresh
      (K_start cl2 cfresh gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity))
      (C0 _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y2 : Steady cl2 origin2 (k2, sfresh)).
  { refine (SY_step _ _ _ _ Y1 (J_client cl2 origin2 k1 k2 sfresh
      (K_write cl2 k1 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _))) (C0 _) (fin_same _ _ _ _)) _).
    cbn. lia. }
  assert (Y3 : Steady cl2 origin2 (k2, s1)).
  { refine (SY_step _ _ _ _ Y2 (J_server cl2 origin2 k2 sfresh s1
      (W_arrive origin2 sfresh gu eq_refl ltac:(discriminate)) (Cr _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y4 : Steady cl2 origin2 (k2, s2)).
  { pose proof (Rq []) as R0. rewrite app_nil_r in R0.
    refine (SY_step _ _ _ _ Y3 (J_server cl2 origin2 k2 s1 s2
      (W_take origin2 s1 (Took gq) Reading [] false eq_refl
        (R1_take _ _ _ _ _ _ _ _ R0 (or_intror (conj eq_refl G))) _) (Cr _) (fin_same _ _ _ _)) _);
      [|cbn; lia].
    apply E_took; [intros N; destruct (N (proj2 G))|discriminate]. }
  assert (Y5 : Steady cl2 origin2 (k2, s3)).
  { refine (SY_step _ _ _ _ Y4 (J_server cl2 origin2 k2 s2 s3
      (W_answer origin2 s2 (Took gq) [ok3_r] ok3 CKeep false eq_refl eq_refl eq_refl Wr
        ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate)
        (fun X => ltac:(discriminate X))) (Cr _) (fin_same _ _ _ _)) _); [|cbn; lia].
    intros _ E. discriminate E. }
  assert (Y6 : Steady cl2 origin2 (k2, one_done_s)).
  { refine (SY_step _ _ _ _ Y5 (J_server cl2 origin2 k2 s3 one_done_s
      (W_write origin2 s3 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)) (Cr _) (fin_same _ _ _ _)) _).
    cbn. lia. }
  assert (Y7 : Steady cl2 origin2 (k3, one_done_s)).
  { refine (SY_step _ _ _ _ Y6 (J_client cl2 origin2 k2 k3 one_done_s
      (K_arrive cl2 k2 ok3 eq_refl ltac:(discriminate)) (Cr _) (fin_same _ _ _ _)) _). cbn. lia. }
  split; [|split; [|reflexivity]].
  - pose proof (Cs []) as C1. rewrite app_nil_r in C1.
    refine (SY_step _ _ _ _ Y7 (J_client cl2 origin2 k3 one_done_k one_done_s
      (K_final cl2 k3 gq [] ok3_r [] CKeep (or_introl eq_refl) eq_refl C1 eq_refl)
      (Cr _) (fin_same _ _ _ _)) _). cbn. lia.
  - intros i a m q N Fa. destruct i as [|i]; cbv [one_done_s s_log] in N; cbn [nth_error] in N.
    + injection N as <-. discriminate Fa.
    + destruct i; cbn [nth_error] in N; discriminate N.
Qed.

Theorem one_safe : exists o, iw o = Some (iw_of one_done_k) /\ ir o = ir_of one_done_k one_done_s /\ HSafe o.
Proof.
  destruct one_done as (Sy & F & Ow).
  pose proof (steady_run _ _ _ Sy) as R.
  assert (Rk : reads one_done_k) by (left; reflexivity).
  assert (Ld : 0 < s_done one_done_s) by (cbv [one_done_s s_done]; lia).
  assert (Lo : 0 < c_owner one_done_k) by (rewrite Ow; lia).
  destruct (resp_group_span cl2 origin2 one_done_k one_done_s 0 Sy F Rk Lo Ld) as (a & b & S0 & _).
  apply (conn_projection_safe cl2 origin2 one_done_k one_done_s 0 a b R
           ltac:(intros i a0 m q N Fa; destruct i as [|i]; cbv [one_done_s s_log] in N;
                 cbn [nth_error] in N;
                 [injection N as <-; discriminate Fa|destruct i; cbn [nth_error] in N; discriminate N])
           Sy Rk ltac:(intros q E; discriminate E) S0).
  - cbv [one_done_s s_done]. reflexivity.
  - rewrite Ow. reflexivity.
  - intros [|i] Li; [exists gq; reflexivity|lia].
  - intros j r I. cbv [one_done_k c_got] in I. destruct I as [E|[]]; injection E as <- _; lia.
Qed.
