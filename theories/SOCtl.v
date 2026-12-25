(** * SD-II-O, first round (file SOCtl): four controls on HF's own runs

    The review asked that the candidates on the new records ([SOEvent])
    misjudge none of four normal behaviours, each a run of HF:
    - [ctl_pipeline]: two GETs, read and answered in order;
    - [ctl_drain]: a refusal that waits for the rest of its message,
      drains it and answers 400;
    - [ctl_early]: a refusal before the message has all come, answered
      and closed: the early response of SD-II-M ([SMCore.early_legit]),
      now on a run of HF (SD355);
    - [ctl_idle]: a 408 on a connection where no request came
      ([HFMultiEx.idle_crosses]).
    On each, [SOEvent.R1e] holds for the client's messages, the responses
    are for the records in order ([SOEvent.answers]), and on the two runs
    of the whole connection ([HFMultiEx.two_done], [idle_crosses]) the
    attribution of HS ([HSAttrib.ExceptionAttrib]) holds.  SD357-B, the
    408: [idle_judged]. *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response RRole H1Ser RSer Server HFContext HFUri HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn
  HFClientConn HFConn HFMulti HFDuplexEx HFMultiEx.
From FvHttp Require Import H1Joint SLHist SMCore SNSource SNConn SOEvent.
From FvHttp Require Import SDCore HSJoint HSAnswer HSRefuse HSParse HSAttrib.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** The writer's messages, one after another from 0. *)
Lemma r1p_self w : NoDup w -> Excl w -> R1p w w.
Proof. intros N X. split; [exact N|]. split; [exact X|]. split; [lia|]. intros j L. split; [reflexivity|]. split; lia. Qed.

(** ** 1. A pipeline *)
Definition w2 : list (nat * nat) := [(0, length gu); (length gu, length gu + length gu)].

Theorem ctl_pipeline : exists l s, TRun origin2 sfresh l s /\ s_log s = [Took gq; Took gq] /\
  msgs l = w2 /\ answers l = [0; 1] /\ R1e w2 l.
Proof.
  assert (Rq : forall z, Req lenient_req (gu ++ z) gq z false).
  { assert (V : ReqOctets strict gu gq false) by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
    intros z. exact (proj2 (octets_strict lenient_req _ _ _ V) z). }
  assert (G : MayGoOn false gq false) by (split; [reflexivity|exact (kept_req _ _ _ (Rq []))]).
  assert (U : RspOctets rstrict (B "GET") ok3 ok3_r CKeep).
  { pose proof (resp_exec_sound rstrict false 200 (B "GET") ok3 ok3_r [] CKeep ltac:(vm_compute; reflexivity)) as R.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. }
  assert (Wr : Replied (Took gq) [ok3_r] ok3 CKeep) by (exists false; apply W_final; [exact U|reflexivity|discriminate]).
  set (s1 := mkSconn (gu ++ gu) (gu ++ gu) EOpen [] Reading false 0 [] [] [] WOpen).
  set (s2 := mkSconn (gu ++ gu) gu EOpen [Took gq] Reading false 0 [] [] [] WOpen).
  set (s3 := mkSconn (gu ++ gu) [] EOpen [Took gq; Took gq] Reading false 0 [] [] [] WOpen).
  set (s4 := mkSconn (gu ++ gu) [] EOpen [Took gq; Took gq] Reading false 1 [[ok3_r]] [] ok3 WOpen).
  set (s5 := mkSconn (gu ++ gu) [] EOpen [Took gq; Took gq] Reading false 1 [[ok3_r]] ok3 [] WOpen).
  set (s6 := mkSconn (gu ++ gu) [] EOpen [Took gq; Took gq] Reading false 2 [[ok3_r]; [ok3_r]] ok3 ok3 WOpen).
  pose proof (TR_step _ _ _ _ s1 (TR_here origin2 sfresh) (W_arrive origin2 sfresh (gu ++ gu) eq_refl ltac:(discriminate))) as T1.
  assert (H2 : SStep origin2 s1 s2).
  { apply (W_take origin2 s1 (Took gq) Reading gu false eq_refl (R1_take _ _ _ _ _ _ _ _ (Rq gu) (or_intror (conj eq_refl G)))).
    apply E_took; [intros N; destruct (N (proj2 G))|discriminate]. }
  assert (H3 : SStep origin2 s2 s3).
  { pose proof (Rq []) as R0. rewrite app_nil_r in R0.
    apply (W_take origin2 s2 (Took gq) Reading [] false eq_refl (R1_take _ _ _ _ _ _ _ _ R0 (or_intror (conj eq_refl G)))).
    apply E_took; [intros N; destruct (N (proj2 G))|discriminate]. }
  assert (H4 : SStep origin2 s3 s4).
  { apply (W_answer origin2 s3 (Took gq) [ok3_r] ok3 CKeep false eq_refl eq_refl eq_refl Wr ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)); [|intros E; discriminate E].
    intros _ E. discriminate E. }
  assert (H5 : SStep origin2 s4 s5) by exact (W_write origin2 s4 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
  assert (H6 : SStep origin2 s5 s6).
  { apply (W_answer origin2 s5 (Took gq) [ok3_r] ok3 CKeep false eq_refl eq_refl eq_refl Wr ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)); [|intros E; discriminate E].
    intros _ E. discriminate E. }
  pose proof (TR_step _ _ _ _ _ (TR_step _ _ _ _ _ (TR_step _ _ _ _ _ (TR_step _ _ _ _ _ (TR_step _ _ _ _ _ T1 H2) H3) H4) H5) H6) as T6.
  eexists; eexists. split; [exact T6|]. split; [reflexivity|].
  assert (M : msgs (((((([] ++ [lab sfresh s1]) ++ [lab s1 s2]) ++ [lab s2 s3]) ++ [lab s3 s4]) ++ [lab s4 s5]) ++ [lab s5 s6]) = w2) by (vm_compute; reflexivity).
  split; [exact M|]. split; [vm_compute; reflexivity|].
  unfold R1e. rewrite M. apply r1p_self.
  - unfold w2. constructor; [intros [E|[]]; vm_compute in E; discriminate E|constructor; [intros []|constructor]].
  - intros [|[|i]] [|[|j]] L1 L2; vm_compute in L2 |- *; lia.
Qed.

(** The same pipeline on the run of the whole connection: every response
    the client recorded is from a request-level record at its index. *)
Theorem pipeline_attrib : RequestAttrib two_k two_s /\ ExceptionAttrib two_k two_s.
Proof.
  destruct two_done as (Y & _ & _). pose proof (steady_run _ _ _ Y) as R.
  assert (N : NoRefusal two_s).
  { intros [|[|[|i]]] a E; cbv [two_s s_log nth_error] in E; try discriminate E; injection E as <-; exists gq; reflexivity. }
  split; [exact (request_attrib_no_refusal _ _ _ _ R N)|exact (exception_attrib_no_refusal _ _ _ _ R N)].
Qed.

(** ** 2. A refusal, the rest of its message, the drain, the answer *)
Definition llo : bytes := B "llo".
Lemma half_post_passed : Passed (half_post ++ llo) [].
Proof.
  exists (B "POST"), (B "/"), 1, [(B "Host", B "a%zz"); (B "Content-Length", B "5")], (B "hello"), (B "hello"), [].
  split; [|split; [|reflexivity]].
  - apply (head_loop_sound lenient_req 100). vm_compute. reflexivity.
  - change (Body lenient_req 1 [(B "Host", B "a%zz"); (B "Content-Length", B "5")] (B "hello") (B "hello") [] [] false).
    apply (B_length _ _ _ _ 5); try reflexivity; try (vm_compute; congruence).
    + constructor; [apply matchb_spec; vm_compute; reflexivity|constructor].
    + constructor; [vm_compute; reflexivity|constructor].
Qed.

Lemma bare_replied st m : In st [301; 400; 408; 411; 413; 414; 417; 431; 501; 505] ->
  Replied (Refused st m) [bare_answer st] (rser (bare_answer st)) CClose.
Proof. intros I. exists (bare_answer st), false. split; [reflexivity|]. split; [reflexivity|]. exact (bare_refusal m st I). Qed.

Definition w1 (x : bytes) : list (nat * nat) := [(0, length x)].
Lemma r1p_one n : R1p [(0, n)] [(0, n)].
Proof. apply r1p_self; [constructor; [intros []|constructor]|intros [|i] [|j] L1 L2; cbn in *; lia]. Qed.
Lemma r1p_none w : NoDup w -> Excl w -> R1p w [].
Proof. intros N X. split; [exact N|]. split; [exact X|]. split; [cbn; lia|]. intros j L. cbn in L. lia. Qed.

Theorem ctl_drain : exists l s, TRun c0 sfresh l s /\ s_log s = [Refused 400 (B "POST")] /\
  msgs l = w1 (half_post ++ llo) /\ answers l = [0] /\ R1e (w1 (half_post ++ llo)) l /\
  exists l1 l2 p, l = l1 ++ EvEntry (Refused 400 (B "POST")) p p :: l2.
Proof.
  destruct half_post_drain as [Td _].
  set (r400 := bare_answer 400).
  set (t1 := mkSconn half_post half_post EOpen [] Reading false 0 [] [] [] WOpen).
  set (t2 := mkSconn half_post half_post EOpen [Refused 400 (B "POST")] Passing false 0 [] [] [] WOpen).
  set (t3 := mkSconn (half_post ++ llo) (half_post ++ llo) EOpen [Refused 400 (B "POST")] Passing false 0 [] [] [] WOpen).
  set (t4 := mkSconn (half_post ++ llo) [] EOpen [Refused 400 (B "POST")] Reading false 0 [] [] [] WOpen).
  set (t5 := mkSconn (half_post ++ llo) [] EOpen [Refused 400 (B "POST")] Halted false 1 [[r400]] [] (rser r400) WLast).
  pose proof (TR_step _ _ _ _ t1 (TR_here c0 sfresh) (W_arrive c0 sfresh half_post eq_refl ltac:(discriminate))) as T1.
  assert (H2 : SStep c0 t1 t2).
  { apply (W_take c0 t1 (Refused 400 (B "POST")) Passing half_post false eq_refl).
    - apply R1_refuse; [exact half_post_refused|left; split; [reflexivity|discriminate]].
    - apply E_waits; [exact half_post_may|exact Td]. }
  assert (H3 : SStep c0 t2 t3) by exact (W_arrive c0 t2 llo eq_refl ltac:(discriminate)).
  assert (H4 : SStep c0 t3 t4) by exact (W_pass c0 t3 Reading [] eq_refl (R1_passed _ _ _ _ _ (passed_passed_by _ _ half_post_passed))).
  assert (H5 : SStep c0 t4 t5).
  { apply (W_answer c0 t4 (Refused 400 (B "POST")) [r400] (rser r400) CClose true eq_refl eq_refl eq_refl
      (bare_replied 400 _ ltac:(cbn; tauto)) ltac:(discriminate) ltac:(auto) ltac:(auto)); [intros _ _; vm_compute; reflexivity|intros _; vm_compute; reflexivity]. }
  pose proof (TR_step _ _ _ _ _ (TR_step _ _ _ _ _ (TR_step _ _ _ _ _ (TR_step _ _ _ _ _ T1 H2) H3) H4) H5) as T5.
  eexists; eexists. split; [exact T5|]. split; [reflexivity|].
  assert (M : msgs ((((([] ++ [lab sfresh t1]) ++ [lab t1 t2]) ++ [lab t2 t3]) ++ [lab t3 t4]) ++ [lab t4 t5]) = w1 (half_post ++ llo)) by (vm_compute; reflexivity).
  split; [exact M|]. split; [vm_compute; reflexivity|]. split; [unfold R1e; rewrite M; apply r1p_one|].
  exists [lab sfresh t1], [lab t2 t3; lab t3 t4; lab t4 t5], 0. vm_compute. reflexivity.
Qed.

(** ** 3. An early response: refused before the message has all come,
    answered and closed; nothing consumed *)
Theorem ctl_early : exists l s, TRun c0 sfresh l s /\ s_log s = [Refused 400 (B "POST")] /\ s_write s = WShut /\
  msgs l = [] /\ cons l = [] /\ answers l = [0] /\ R1e (w1 (half_post ++ llo)) l.
Proof.
  set (r400 := bare_answer 400).
  set (t1 := mkSconn half_post half_post EOpen [] Reading false 0 [] [] [] WOpen).
  set (t2 := mkSconn half_post half_post EOpen [Refused 400 (B "POST")] Halted true 0 [] [] [] WOpen).
  set (t3 := mkSconn half_post half_post EOpen [Refused 400 (B "POST")] Halted true 1 [[r400]] [] (rser r400) WLast).
  set (t4 := mkSconn half_post half_post EOpen [Refused 400 (B "POST")] Halted true 1 [[r400]] (rser r400) [] WLast).
  set (t5 := mkSconn half_post half_post EOpen [Refused 400 (B "POST")] Halted true 1 [[r400]] (rser r400) [] WShut).
  pose proof (TR_step _ _ _ _ t1 (TR_here c0 sfresh) (W_arrive c0 sfresh half_post eq_refl ltac:(discriminate))) as T1.
  assert (H2 : SStep c0 t1 t2).
  { apply (W_take c0 t1 (Refused 400 (B "POST")) Halted half_post true eq_refl).
    - apply R1_refuse; [exact half_post_refused|left; split; [reflexivity|discriminate]].
    - apply E_stops. exact half_post_may. }
  assert (H3 : SStep c0 t2 t3).
  { apply (W_answer c0 t2 (Refused 400 (B "POST")) [r400] (rser r400) CClose true eq_refl eq_refl eq_refl
      (bare_replied 400 _ ltac:(cbn; tauto)) ltac:(discriminate) ltac:(auto) ltac:(auto)); [intros _ _; vm_compute; reflexivity|intros _; vm_compute; reflexivity]. }
  assert (H4 : SStep c0 t3 t4) by exact (W_write c0 t3 (rser r400) [] (eq_sym (app_nil_r _)) (or_intror (or_introl eq_refl))).
  assert (H5 : SStep c0 t4 t5) by exact (W_shut c0 t4 ltac:(discriminate)).
  pose proof (TR_step _ _ _ _ _ (TR_step _ _ _ _ _ (TR_step _ _ _ _ _ (TR_step _ _ _ _ _ T1 H2) H3) H4) H5) as T5.
  eexists; eexists. split; [exact T5|]. split; [reflexivity|]. split; [reflexivity|].
  assert (M : msgs ((((([] ++ [lab sfresh t1]) ++ [lab t1 t2]) ++ [lab t2 t3]) ++ [lab t3 t4]) ++ [lab t4 t5]) = []) by (vm_compute; reflexivity).
  split; [exact M|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  unfold R1e. rewrite M. apply r1p_none; [constructor; [intros []|constructor]|intros [|i] [|j] L1 L2; cbn in *; lia].
Qed.

(** ** 4. A 408 where no request came *)
Theorem ctl_idle : exists k s m l, Steady cl2 origin_idle (k, s) /\ TRun origin_idle sfresh l s /\
  s_log s = [Idled m] /\ c_sent k = [gq] /\ c_got k = [(0, r408)] /\
  msgs l = [] /\ answers l = [0] /\ R1e (w1 gu) l /\
  ExceptionAttrib k s /\ StrictAttrib k s /\ ~ RequestAttrib k s /\ ~ ChainSmuggling (conn_obs k s) 0.
Proof.
  destruct idle_crosses as (k & s & m & Sy & Fr & Lg & Al & Sd & _ & _ & Sn & _ & _ & Cg & _).
  pose proof (steady_run _ _ _ Sy) as R. pose proof (jrun_srun _ _ _ _ R) as Rs. cbn [snd jfresh] in Rs.
  destruct (srun_trun _ _ _ Rs) as (l & T).
  pose proof (framings_head_known _ _ Fr) as Hk. assert (St : StrictAttrib k s) by exact (strict_attrib_head _ _ _ _ Sy Hk).
  assert (M : msgs l = []) by exact (msgs_none _ _ _ T Al).
  exists k, s, m, l. split; [exact Sy|]. split; [exact T|]. split; [exact Lg|]. split; [exact Sn|]. split; [exact Cg|].
  split; [exact M|]. split.
  { rewrite (answers_seq _ _ _ T), <- (said_done _ _ Rs), Sd. reflexivity. }
  split; [unfold R1e; rewrite M; apply r1p_none; [constructor; [intros []|constructor]|intros [|i] [|j] L1 L2; cbn in *; lia]|].
  split; [exact (proj2 (exception_strict_iff _ _ _ _ R) St)|]. split; [exact St|].
  split; [|exact (hs_conn_no _ _ _ _ R)].
  rewrite (request_iff_no_idle_read _ _ _ _ Sy Hk). intros N. refine (N 0 r408 m _ _).
  - unfold RespRead. rewrite Cg. left. reflexivity.
  - rewrite Lg. reflexivity.
Qed.

(** ** SD357-B: the 408 judged

    On the run of [ctl_idle] the client files the server's 408 under its
    first request.  What SD-II asks of a response is that it reach the
    request it is for and no other ([SMCore.R7p]: no response of one
    request given to another).  Here no request-level record exists at
    all: the server read nothing ([msgs l = []]) and its only record is
    the connection's own.  So no response of any request went to another
    request; what is wrong is only the kind of source the client assumes,
    a request where it was the connection ([RequestAttrib] fails,
    [ExceptionAttrib] holds).  RFC 9110 §15.5.9 expects exactly this: a
    client with a request in transit may repeat it. *)
Theorem idle_judged : exists k s m l, Steady cl2 origin_idle (k, s) /\ TRun origin_idle sfresh l s /\
  (forall i a, nth_error (s_log s) i = Some a -> asked a = false) /\ s_log s = [Idled m] /\
  RespRead k 0 r408 /\ msgs l = [] /\ R1e (w1 gu) l /\ ~ ChainSmuggling (conn_obs k s) 0 /\
  ExceptionAttrib k s /\ ~ RequestAttrib k s.
Proof.
  destruct ctl_idle as (k & s & m & l & Sy & T & Lg & _ & Cg & M & _ & R1 & Ex & _ & Nr & Nc).
  exists k, s, m, l. split; [exact Sy|]. split; [exact T|].
  split; [intros [|i] a E; rewrite Lg in E; [injection E as <-; reflexivity|destruct i; discriminate E]|].
  split; [exact Lg|]. split; [unfold RespRead; rewrite Cg; left; reflexivity|]. auto.
Qed.
