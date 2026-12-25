(** * HF-III-D, on concrete octets (HF121 to HF128) *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response RRole H1Ser RSer Server HFContext HFUri HFOctets HFServerRead HFClientRead HFAssoc
  HFDuplex HFDuplexEx HFMethod HFClient HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFPipe.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** A refusal framed for the wrong method (HF-Q62)

    A server that refuses before it has read the method frames its answer
    as for any method but HEAD ([HFDuplex.AnswersFor]).  When the request
    was a HEAD and the answer has content and keeps the connection, a
    client that pipelines reads that content as the response to its next
    request.  [conn_responses] assumes this does not happen
    ([HFMulti.Framings]). *)
Definition inner : bytes := lines [B "HTTP/1.1 200 OK"; B "Content-Length: 0"; []].
Definition blind : bytes := lines [B "HTTP/1.1 414 URI Too Long"; B "Content-Length: 38"; []] ++ inner.
Example blind_lengths : length inner = 38.
Proof. vm_compute. reflexivity. Qed.
Lemma blind_head ro :
  client_says ro EOpen (B "HEAD") blind = CRead (mkResponse (1, 1) 414 (B "URI Too Long") [(B "Content-Length", B "38")] [] []) inner CKeep /\
  client_says ro EOpen (B "GET") inner = CRead (mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "0")] [] []) [] CKeep.
Proof. split; vm_compute; reflexivity. Qed.
(** Read for GET, as the server framed it, nothing is left over. *)
Example blind_get ro : client_says ro EOpen (B "GET") blind = CRead (mkResponse (1, 1) 414 (B "URI Too Long") [(B "Content-Length", B "38")] inner []) [] CKeep.
Proof. vm_compute. reflexivity. Qed.
(** With "close", as the SHOULD of §9.6 asks of a server that stops, the
    client stops too and reads nothing more. *)
Definition blind_close : bytes := lines [B "HTTP/1.1 414 URI Too Long"; B "Content-Length: 38"; B "Connection: close"; []] ++ inner.
Lemma blind_close_stops ro r x' c : client_says ro EOpen (B "HEAD") blind_close = CRead r x' c -> c = CClose.
Proof. vm_compute. intros H. injection H as _ _ <-. reflexivity. Qed.

(** ** Processing in parallel (item 104) *)
Definition q_get : request := mkRequest (B "GET") (B "/") (1, 1) [(B "Host", B "a")] [] [].
Definition q_post : request := mkRequest s_POST_h (B "/") (1, 1) [(B "Host", B "a")] [] [].
Definition no_ext : bytes -> option props := fun _ => None.

Example gets_any_order : MayProcess no_ext [q_get; q_get] [Start 1; Start 0; Finish 1; Finish 0].
Proof.
  apply safe_may; [|intros q [<-|[<-|[]]]; reflexivity]. split; [repeat constructor; cbn; intuition discriminate|split].
  - intros i [I|I]; cbn in I; intuition (try discriminate); match goal with H : _ = _ |- _ => injection H as <-; cbn; lia end.
  - intros [|[|i]] L; [exists [Start 1], [Finish 1], []; reflexivity|exists [], [Start 0], [Finish 0]; reflexivity|cbn in L; lia].
Qed.
Example post_in_order : ~ MayProcess no_ext [q_post; q_get] [Start 1; Start 0; Finish 0; Finish 1].
Proof.
  intros [_ P]. destruct (P 0 1 q_post q_get ltac:(lia) eq_refl eq_refl) as [B|[X _]]; [|vm_compute in X; discriminate X].
  destruct (before_index _ _ _ B) as (i & j & L & _ & J). destruct j as [|[|[|[|j]]]]; cbn in J; try discriminate J; [lia|destruct j; discriminate J].
Qed.

(** ** Pacing (items 106, 107) *)
Definition waiting (qs : list request) : cconn := mkCconn [] [] EOpen qs qs [] [] [] MSend.
Example no_pipe_after_post : ~ Pace Should no_ext false false (waiting [q_post]).
Proof. intros [_ P]. specialize (P I eq_refl q_post (or_introl eq_refl)). vm_compute in P. discriminate P. Qed.
Example pipe_after_get : Pace Should no_ext false false (waiting [q_get]).
Proof. apply idempotent_pace. intros q [<-|[]]. reflexivity. Qed.
Example retried_waits : ~ Pace Lax no_ext true true (waiting [q_get]).
Proof. intros [P _]. specialize (P eq_refl eq_refl). discriminate P. Qed.
Example post_recovers : Pace Should no_ext false true (waiting [q_post]).
Proof. split; [discriminate|intros _ X; discriminate X]. Qed.

(** ** Two exchanges, both completed (HF-F76)

    From a fresh connection: the client pipelines two GETs, the server
    reads both, decides on and writes a 200 for each, and the client reads
    both.  The run is [Steady] and [Framings] holds, so [conn_exchange]
    applies to both places. *)
Definition origin2 : scfg := mkScfg false true no_limits Should (fun _ => False).
Definition cl2 : ccfg := mkCcfg RoleUA true Should.
Definition gq : request := q_of (B "GET").
Definition gu : bytes := ser gq.
Definition two_k : cconn := mkCconn (ok3 ++ ok3) [] EOpen [gq; gq] [] [(0, ok3_r); (1, ok3_r)] (gu ++ gu) [] MSend.
Definition two_s : sconn := mkSconn (gu ++ gu) [] EOpen [Took gq; Took gq] Reading false 2 [[ok3_r]; [ok3_r]] (ok3 ++ ok3) [] WOpen [].
Example two_done : Steady cl2 origin2 (two_k, two_s) /\ Framings two_k two_s /\ c_owner two_k = 2.
Proof.
  assert (V : ReqOctets strict gu gq false) by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (Rq : forall z, Req lenient_req (gu ++ z) gq z false) by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ V) z)).
  assert (G : MayGoOn false gq false) by (split; [reflexivity|exact (kept_req _ _ _ (Rq []))]).
  assert (U : RspOctets rstrict (B "GET") ok3 ok3_r CKeep).
  { pose proof (resp_exec_sound rstrict false 200 (B "GET") ok3 ok3_r [] CKeep ltac:(vm_compute; reflexivity)) as R.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. }
  assert (Wr : Replied (Took gq) [ok3_r] ok3 CKeep) by (exists false; apply W_final; [exact U|reflexivity|discriminate]).
  assert (Cs : forall z, ClientSays RoleUA EOpen (B "GET") (ok3 ++ z) (CRead ok3_r z CKeep)).
  { intros z. apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) z)). }
  set (k0 := cfresh). set (s0 := sfresh).
  set (k1 := mkCconn [] [] EOpen [gq] [gq] [] [] gu MSend). set (k2 := mkCconn [] [] EOpen [gq] [gq] [] gu [] MSend).
  set (k3 := mkCconn [] [] EOpen [gq; gq] [gq; gq] [] gu gu MSend). set (k4 := mkCconn [] [] EOpen [gq; gq] [gq; gq] [] (gu ++ gu) [] MSend).
  set (s1 := mkSconn (gu ++ gu) (gu ++ gu) EOpen [] Reading false 0 [] [] [] WOpen []).
  set (s2 := mkSconn (gu ++ gu) gu EOpen [Took gq] Reading false 0 [] [] [] WOpen []).
  set (s3 := mkSconn (gu ++ gu) [] EOpen [Took gq; Took gq] Reading false 0 [] [] [] WOpen []).
  set (s4 := mkSconn (gu ++ gu) [] EOpen [Took gq; Took gq] Reading false 1 [[ok3_r]] [] ok3 WOpen []).
  set (s5 := mkSconn (gu ++ gu) [] EOpen [Took gq; Took gq] Reading false 1 [[ok3_r]] ok3 [] WOpen []).
  set (s6 := mkSconn (gu ++ gu) [] EOpen [Took gq; Took gq] Reading false 2 [[ok3_r]; [ok3_r]] ok3 ok3 WOpen []).
  set (k5 := mkCconn (ok3 ++ ok3) (ok3 ++ ok3) EOpen [gq; gq] [gq; gq] [] (gu ++ gu) [] MSend).
  set (k6 := mkCconn (ok3 ++ ok3) ok3 EOpen [gq; gq] [gq] [(0, ok3_r)] (gu ++ gu) [] MSend).
  assert (Cl : forall a b, Begins a (a ++ b)) by (intros a b; exists b; reflexivity).
  assert (C0 : forall a, Begins [] a) by (intros a; exists a; reflexivity).
  assert (Cr : forall a, Begins a a) by (intros a; exists []; symmetry; apply app_nil_r).
  assert (Y1 : Steady cl2 origin2 (k1, s0)).
  { refine (SY_step _ _ _ _ (SY_here _ _) (J_client cl2 origin2 k0 k1 s0 (K_start cl2 cfresh gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity)) (C0 _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y2 : Steady cl2 origin2 (k2, s0)).
  { refine (SY_step _ _ _ _ Y1 (J_client cl2 origin2 k1 k2 s0 (K_write cl2 k1 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _))) (C0 _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y3 : Steady cl2 origin2 (k3, s0)).
  { refine (SY_step _ _ _ _ Y2 (J_client cl2 origin2 k2 k3 s0 (K_start cl2 k2 gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(discriminate)) (C0 _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y4 : Steady cl2 origin2 (k4, s0)).
  { refine (SY_step _ _ _ _ Y3 (J_client cl2 origin2 k3 k4 s0 (K_write cl2 k3 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _))) (C0 _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y5 : Steady cl2 origin2 (k4, s1)).
  { refine (SY_step _ _ _ _ Y4 (J_server cl2 origin2 k4 s0 s1 (W_arrive origin2 sfresh (gu ++ gu) eq_refl ltac:(discriminate)) (Cr _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y6 : Steady cl2 origin2 (k4, s2)).
  { refine (SY_step _ _ _ _ Y5 (J_server cl2 origin2 k4 s1 s2 (W_take origin2 s1 (Took gq) Reading gu false eq_refl (R1_take _ _ _ _ _ _ _ _ (Rq gu) (or_intror (conj eq_refl G))) _) (Cr _) (fin_same _ _ _ _)) _); [|cbn; lia].
    apply E_took; [intros N; destruct (N (proj2 G))|discriminate]. }
  assert (Y7 : Steady cl2 origin2 (k4, s3)).
  { pose proof (Rq []) as R0. rewrite app_nil_r in R0.
    refine (SY_step _ _ _ _ Y6 (J_server cl2 origin2 k4 s2 s3 (W_take origin2 s2 (Took gq) Reading [] false eq_refl (R1_take _ _ _ _ _ _ _ _ R0 (or_intror (conj eq_refl G))) _) (Cr _) (fin_same _ _ _ _)) _); [|cbn; lia].
    apply E_took; [intros N; destruct (N (proj2 G))|discriminate]. }
  assert (Y8 : Steady cl2 origin2 (k4, s4)).
  { refine (SY_step _ _ _ _ Y7 (J_server cl2 origin2 k4 s3 s4 (W_answer origin2 s3 (Took gq) [ok3_r] ok3 CKeep false eq_refl eq_refl eq_refl Wr ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate) (fun X => ltac:(discriminate X))) (Cr _) (fin_same _ _ _ _)) _); [|cbn; lia].
    intros _ E. discriminate E. }
  assert (Y9 : Steady cl2 origin2 (k4, s5)).
  { refine (SY_step _ _ _ _ Y8 (J_server cl2 origin2 k4 s4 s5 (W_write origin2 s4 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)) (Cr _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y10 : Steady cl2 origin2 (k4, s6)).
  { refine (SY_step _ _ _ _ Y9 (J_server cl2 origin2 k4 s5 s6 (W_answer origin2 s5 (Took gq) [ok3_r] ok3 CKeep false eq_refl eq_refl eq_refl Wr ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate) (fun X => ltac:(discriminate X))) (Cr _) (fin_same _ _ _ _)) _); [|cbn; lia].
    intros _ E. discriminate E. }
  assert (Y11 : Steady cl2 origin2 (k4, two_s)).
  { refine (SY_step _ _ _ _ Y10 (J_server cl2 origin2 k4 s6 two_s (W_write origin2 s6 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)) (Cr _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y12 : Steady cl2 origin2 (k5, two_s)).
  { refine (SY_step _ _ _ _ Y11 (J_client cl2 origin2 k4 k5 two_s (K_arrive cl2 k4 (ok3 ++ ok3) eq_refl ltac:(discriminate)) (Cr _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y13 : Steady cl2 origin2 (k6, two_s)).
  { refine (SY_step _ _ _ _ Y12 (J_client cl2 origin2 k5 k6 two_s (K_final cl2 k5 gq [gq] ok3_r ok3 CKeep (or_introl eq_refl) eq_refl (Cs ok3) eq_refl) (Cr _) (fin_same _ _ _ _)) _). cbn. lia. }
  split; [|split; [|reflexivity]].
  - pose proof (Cs []) as C1. rewrite app_nil_r in C1.
    refine (SY_step _ _ _ _ Y13 (J_client cl2 origin2 k6 two_k two_s (K_final cl2 k6 gq [] ok3_r [] CKeep (or_introl eq_refl) eq_refl C1 eq_refl) (Cr _) (fin_same _ _ _ _)) _). cbn. lia.
  - intros [|[|[|i]]] a m q N Fa; cbv [two_s s_log nth_error] in N; try discriminate N; injection N as <-; discriminate Fa.
Qed.
(** Both exchanges, in both directions. *)
Corollary two_exchanges : forall i, i < 2 -> exists q a ws w h u y, nth_error (c_sent two_k) i = Some q /\ nth_error (s_log two_s) i = Some a /\
  nth_error (s_said two_s) i = Some ws /\ s_all two_s = u ++ y /\ Texts (firstn i (c_sent two_k)) u /\
  Sequence (k_proxy origin2) (k_lim origin2) (k_lv origin2) (s_all two_s) (firstn i (s_log two_s)) Reading y /\
  ReadAt (k_lim origin2) (k_lv origin2) y a /\ (forall q', a = Took q' -> req_sim q q') /\ Replied a ws w h /\ Forall2 SentAs ws (got_of i (c_got two_k)).
Proof. intros i L. destruct two_done as (Sy & F & O). apply (conn_exchange _ _ _ _ _ Sy F). rewrite O. exact L. vm_compute. exact L. Qed.

(** Closing afterwards keeps both exchanges as they were ([completed_kept]). *)
Example two_closed : exists k', KStep cl2 two_k k' /\ c_mode k' = MClosed /\ forall i, i < 2 -> got_of i (c_got k') = got_of i (c_got two_k).
Proof.
  eexists. split; [apply K_close|]. split; [reflexivity|]. intros i L. destruct two_done as (Sy & _ & O).
  assert (R : JRun cl2 origin2 (two_k, two_s) (_, two_s)) by (eapply JR_step; [apply JR_here|apply J_client; [apply K_close|exists []; symmetry; apply app_nil_r|apply fin_same]]).
  destruct (completed_kept _ _ _ _ R) as (_ & _ & _ & _ & K). apply (K i). cbn [fst]. rewrite O. exact L.
Qed.

(** ** Retrying by place (HF-F73, HF-F74)

    Two GETs with the same content wait.  They are two places: a plan
    retries each once, and one that names only the second, or the first
    twice, is no plan at the SHOULD level. *)
Definition kn0 : nat -> knowledge := fun _ => mkKnow false false.
Definition first_time : nat -> bool := fun _ => false.
Lemma get_may : MayRetry Should no_ext HFClient.RClient (mkKnow false false) false q_get.
Proof. split; [intros E; discriminate E|split; [intros _; left; reflexivity|intros _; reflexivity]]. Qed.
Example both_retried : RetryPlan Should no_ext kn0 first_time (waiting [q_get; q_get]) [0; 1].
Proof.
  split; [repeat constructor; cbn; intuition discriminate|split].
  - intros j I. destruct I as [<-|[<-|[]]]; (split; [unfold c_owner; cbn; lia|]); exists q_get; (split; [reflexivity|exact get_may]).
  - intros _ [|[|j]] q _ N _; [left; reflexivity|right; left; reflexivity|destruct j; discriminate N].
Qed.
Example one_missed : ~ RetryPlan Should no_ext kn0 first_time (waiting [q_get; q_get]) [1].
Proof.
  intros (_ & _ & P). specialize (P I 0 q_get ltac:(unfold c_owner; cbn; lia) eq_refl). destruct (P get_may) as [E|[]]. discriminate E.
Qed.
Example twice_same : ~ RetryPlan Should no_ext kn0 first_time (waiting [q_get; q_get]) [0; 0].
Proof. intros (N & _). inversion N as [|? ? I _]. apply I. left. reflexivity. Qed.
(** A request that was itself an automatic retry, and failed again, is
    not retried at the SHOULD level: the plan without it is complete. *)
Example retry_failed : RetryPlan Should no_ext kn0 (fun _ => true) (waiting [q_get]) [] /\
  forall next, RetryPlan Should no_ext kn0 (fun _ => true) (waiting [q_get]) next -> next = [].
Proof.
  split.
  - split; [constructor|split; [intros j []|]]. intros _ j q _ _ (_ & _ & A). discriminate (A eq_refl).
  - intros [|j next] P; [reflexivity|]. pose proof (retry_once _ _ _ _ _ _ P (or_introl eq_refl)) as A. discriminate A.
Qed.

(** ** A retry across two connections (HF-F74-R1)

    The client pipelines two GETs with the same content, and the
    connection fails before any response: both are unanswered.  The plan
    retries both places, and a new connection, opened for the retry,
    starts the first of them. *)
Definition gone_k : cconn := mkCconn [] [] EOpen [gq; gq] [gq; gq] [] (gu ++ gu) [] MClosed.
Definition again_k : cconn := mkCconn [] [] EOpen [gq] [gq] [] [] gu MSend.
Lemma gq_may : MayRetry Should no_ext HFClient.RClient (mkKnow false false) false gq.
Proof. split; [intros E; discriminate E|split; [intros _; left; reflexivity|intros _; reflexivity]]. Qed.
Theorem retry_run_witness : RetryRun cl2 no_ext kn0 first_time false gone_k [0; 1] again_k /\ Failed gone_k /\ c_owner gone_k = 0 /\
  c_sent again_k <> [] /\ forall j q, nth_error (c_sent again_k) j = Some q -> exists p, nth_error [0; 1] j = Some p /\ nth_error (c_sent gone_k) p = Some q.
Proof.
  assert (V : ReqOctets strict gu gq false) by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  set (k1 := mkCconn [] [] EOpen [gq] [gq] [] [] gu MSend). set (k2 := mkCconn [] [] EOpen [gq] [gq] [] gu [] MSend).
  set (k3 := mkCconn [] [] EOpen [gq; gq] [gq; gq] [] gu gu MSend). set (k4 := mkCconn [] [] EOpen [gq; gq] [gq; gq] [] (gu ++ gu) [] MSend).
  assert (S1 : KStep cl2 cfresh k1) by exact (K_start cl2 cfresh gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity)).
  assert (Fl : Failed gone_k) by (split; [reflexivity|intros (l & i & r & E & _); destruct l; discriminate E]).
  assert (RR : RetryRun cl2 no_ext kn0 first_time false gone_k [0; 1] again_k).
  { split.
    - refine (KR_step _ _ _ _ (KR_step _ _ _ _ (KR_step _ _ _ _ (KR_step _ _ _ _ (KR_step _ _ _ _ (KR_here _ _) S1) _) _) _) (K_close cl2 k4)).
      + exact (K_write cl2 k1 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _))).
      + exact (K_start cl2 k2 gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(discriminate)).
      + exact (K_write cl2 k3 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _))).
    - split; [reflexivity|]. split; [left; exact Fl|]. split; [|split].
      + split; [repeat constructor; cbn; intuition discriminate|split].
        * intros j I. destruct I as [<-|[<-|[]]]; (split; [unfold c_owner; cbn; lia|]); exists gq; (split; [reflexivity|exact gq_may]).
        * intros _ [|[|j]] q _ N _; [left; reflexivity|right; left; reflexivity|destruct j; discriminate N].
      + refine (PR_step _ _ _ _ _ _ _ (PR_here _ _ _ _ _) _). split; [exact S1|]. intros _. apply serial_pace. reflexivity.
      + exists [gq; gq], [gq]. split; [repeat constructor|reflexivity]. }
  split; [exact RR|]. split; [exact Fl|]. split; [reflexivity|]. split; [discriminate|].
  intros j q N. destruct (retry_identity _ _ _ _ _ _ _ _ _ _ RR N) as (p & Np & Sp & _). exists p. auto.
Qed.

(** ** The connection's own 408 crosses a request (HS-O44c)

    RFC 9112 §9.5's race, as a run.  The client sends a GET; before any
    octet of it arrives, the server has waited as long as it is prepared
    to ([k_late]), gives up on the idle connection with its own 408
    ([HFSeq.Idled]), writes it and closes.  The client reads it as the
    response to its GET, the one request it has outstanding (§9.2), and
    closes.  Where the response came from, what was written, what was
    received, to which request the client put it, and that the connection
    ended are all on record, apart:

    - source: the server's entry at place 0 is [Idled], not a request it
      read: it has read nothing ([s_all = []]);
    - written and received: the same octets, [t408];
    - the client's attribution: its request 0, [gq];
    - the end: the server closes after it ([WLast]), the client too.

    [Steady] and [Framings] both hold on this run: neither rules it out.
    That the client's attribution is not the server's source is what a
    strict attribution has to say no to, and an attribution that allows
    the connection's own 408 has to allow (HS-O44c: HS's two
    propositions). *)
Definition origin_idle : scfg := mkScfg false true no_limits Should (fun _ => True).
Definition r408 : response := bare_answer 408.
Definition t408 : bytes := rser r408.
Lemma idle_crosses : exists k s m,
  Steady cl2 origin_idle (k, s) /\ Framings k s /\
  s_log s = [Idled m] /\ s_all s = [] /\ s_said s = [[r408]] /\ s_out s = t408 /\ s_write s = WLast /\
  c_sent k = [gq] /\ c_out k = gu /\ c_all k = t408 /\ c_got k = [(0, r408)] /\ c_mode k = MClosed /\ rsp_status r408 = 408 /\
  s_left s = [] /\ c_end k = EOpen /\ s_pre s = [].
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am).
  assert (V : ReqOctets strict gu gq false) by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (U : RspOctets rstrict (B "GET") t408 r408 CClose).
  { pose proof (resp_exec_sound rstrict false 200 (B "GET") t408 r408 [] CClose ltac:(vm_compute; reflexivity)) as R.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. }
  assert (Cs : ClientSays RoleUA EOpen (B "GET") t408 (CRead r408 [] CClose)).
  { apply CS_read. rewrite <- (app_nil_r t408). exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) [])). }
  assert (Wr : Replied (Idled m) [r408] t408 CClose).
  { exists r408, false. split; [reflexivity|]. split; [reflexivity|]. apply bare_refusal. cbn [In]. tauto. }
  set (k1 := mkCconn [] [] EOpen [gq] [gq] [] [] gu MSend). set (k2 := mkCconn [] [] EOpen [gq] [gq] [] gu [] MSend).
  set (s1 := mkSconn [] [] EOpen [Idled m] Halted true 0 [] [] [] WOpen []).
  set (s2 := mkSconn [] [] EOpen [Idled m] Halted true 1 [[r408]] [] t408 WLast []).
  set (s3 := mkSconn [] [] EOpen [Idled m] Halted true 1 [[r408]] t408 [] WLast []).
  set (k3 := mkCconn t408 t408 EOpen [gq] [gq] [] gu [] MSend).
  set (k4 := mkCconn t408 [] EOpen [gq] [] [(0, r408)] gu [] MClosed).
  assert (C0 : forall a, Begins [] a) by (intros a; exists a; reflexivity).
  assert (Cr : forall a, Begins a a) by (intros a; exists []; symmetry; apply app_nil_r).
  assert (Y1 : Steady cl2 origin_idle (k1, sfresh)).
  { refine (SY_step _ _ _ _ (SY_here _ _) (J_client cl2 origin_idle cfresh k1 sfresh (K_start cl2 cfresh gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity)) (C0 _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y2 : Steady cl2 origin_idle (k2, sfresh)).
  { refine (SY_step _ _ _ _ Y1 (J_client cl2 origin_idle k1 k2 sfresh (K_write cl2 k1 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _))) (C0 _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y3 : Steady cl2 origin_idle (k2, s1)).
  { refine (SY_step _ _ _ _ Y2 (J_server cl2 origin_idle k2 sfresh s1 (W_take origin_idle sfresh (Idled m) Halted [] true eq_refl (R1_idle _ _ _ [] m eq_refl) (E_idle origin_idle EOpen [] m eq_refl I Am)) (C0 _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y4 : Steady cl2 origin_idle (k2, s2)).
  { refine (SY_step _ _ _ _ Y3 (J_server cl2 origin_idle k2 s1 s2 (W_answer origin_idle s1 (Idled m) [r408] t408 CClose true eq_refl eq_refl eq_refl Wr ltac:(discriminate) ltac:(auto) ltac:(auto) _ ltac:(discriminate) (fun X => ltac:(discriminate X))) (C0 _) (fin_same _ _ _ _)) _); [|cbn; lia].
    intros _ _. vm_compute. reflexivity. }
  assert (Y5 : Steady cl2 origin_idle (k2, s3)).
  { refine (SY_step _ _ _ _ Y4 (J_server cl2 origin_idle k2 s2 s3 (W_write origin_idle s2 t408 [] (eq_sym (app_nil_r _)) (or_intror (or_introl eq_refl))) (C0 _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y6 : Steady cl2 origin_idle (k3, s3)).
  { refine (SY_step _ _ _ _ Y5 (J_client cl2 origin_idle k2 k3 s3 (K_arrive cl2 k2 t408 eq_refl ltac:(discriminate)) (Cr _) (fin_same _ _ _ _)) _). cbn. lia. }
  assert (Y7 : Steady cl2 origin_idle (k4, s3)).
  { refine (SY_step _ _ _ _ Y6 (J_client cl2 origin_idle k3 k4 s3 (K_final cl2 k3 gq [] r408 [] CClose (or_introl eq_refl) eq_refl Cs eq_refl) (Cr _) (fin_same _ _ _ _)) _). cbn. lia. }
  exists k4, s3, m. split; [exact Y7|]. split.
  - intros [|i] a m' q N Fa Q; [|destruct i; discriminate N]. cbv [s3 s_log nth_error] in N. injection N as <-. injection Fa as <-.
    cbv [k4 c_sent nth_error] in Q. injection Q as <-. destruct (idle_framed [] m eq_refl Am) as [Nh _].
    destruct (bytes_eqb m s_HEAD) eqn:Em; [apply bytes_eqb_eq in Em; contradiction|]. vm_compute. reflexivity.
  - repeat split.
Qed.

(** HF-F88: the same run, carried on to the close.  The server shuts its
    write side ([W_shut], so [WShut]); then the client sees its FIN, which
    it may, for the server has ended sending and all it wrote has come
    ([FinFrom]).  Three stages, three states: deciding to close
    ([s_mode = Halted] once [Idled] is logged), the response written
    ([WLast] and [s_left = []], [idle_crosses]), and closed ([WShut]). *)
Lemma idle_shut : exists k s m,
  Steady cl2 origin_idle (k, s) /\ Framings k s /\
  s_log s = [Idled m] /\ s_out s = t408 /\ s_left s = [] /\ s_write s = WShut /\
  c_sent k = [gq] /\ c_got k = [(0, r408)] /\ c_all k = t408 /\ c_end k = EFin /\ s_pre s = [].
Proof.
  destruct idle_crosses as (k & s & m & Y & F & Lg & Al & Sd & Ou & Wl & Sn & Co & Ca & Cg & Cm & _ & Le & Ce & Pr).
  set (s' := mkSconn (s_all s) (s_in s) (s_end s) (s_log s) Halted (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) WShut (s_pre s)).
  set (k' := mkCconn (c_all k) (c_in k) EFin (c_sent k) (c_wait k) (c_got k) (c_out k) (c_left k) (c_mode k)).
  pose proof (steady_done _ _ _ _ Y) as Dn.
  assert (Y1 : Steady cl2 origin_idle (k, s')).
  { refine (SY_step _ _ _ _ Y (J_server cl2 origin_idle k s s' (W_shut origin_idle s _) _ (fin_same _ _ _ _)) _).
    - rewrite Wl. discriminate.
    - cbn [s'  s_all]. rewrite Al. exists (c_out k). reflexivity.
    - exact Dn. }
  assert (Y2 : Steady cl2 origin_idle (k', s')).
  { refine (SY_step _ _ _ _ Y1 (J_client cl2 origin_idle k k' s' (K_end cl2 k EFin Ce ltac:(discriminate)) _ _) _).
    - cbn [k' s' c_all s_out]. rewrite Ca, Ou. exists []. symmetry. apply app_nil_r.
    - intros _ _. split; [left; reflexivity|]. cbn [k' s' c_all s_out]. rewrite Ca, Ou. reflexivity.
    - exact Dn. }
  exists k', s', m. split; [exact Y2|]. split; [exact F|]. cbn [k' s' s_log s_out s_left s_write c_sent c_got c_all c_end s_pre]. auto 10.
Qed.
