(** * IV328: three requests on one HAProxy connection, and HF's server behind them

    Every premise of [HapServer.hap_conform] at once, with the stages [CF]
    ([HapHFConn]), whose header calls are the reference's, flags included.
    The client writes two POSTs and a GET with "Connection: close":

    - the first 9 octets of the second request arrive with the first;
    - more of it while HAProxy waits for another request; the rest, which
      cuts the content, during its stream, with 4 octets of the third;
    - 10 octets of the third while HAProxy waits again, and its first
      header call runs out of input;
    - each of the first two streams has a response written before it is
      detached; the last request ends the connection, and nothing is asked
      of it.

    Behind the last request there are octets left, and it said "close".  A
    server may receive them, but no client of HF writes them
    ([NgxTwoSafe.close_no_more]): this is a witness for the server alone,
    and not for a run of both ends.

    No axiom. *)
From Stdlib Require String.
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser SDCorrespondence HSExec HSRel HSKeep HSObs HFPersist HFSeq HFServerConn.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From IVLife Require Import HapLife HapReuse LifeHS HapMany HapServer.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The octets *)
Definition q_two : request := mkRequest (b "POST") (b "/n") (1, 1) [(b "Host", b "a.example"); (b "Content-Length", b "7")] (b "goodbye") [].
Definition q_last : request := mkRequest (b "GET") (b "/z") (1, 1) [(b "Host", b "a.example"); (b "Connection", b "close")] [] [].
Definition qs3 : list request := [q_post; q_two; q_last].
Definition cut : nat := length (ser q_two) - 4.
Definition g1 : bytes := ser q_post ++ firstn 9 (ser q_two).
Definition g2 : bytes := firstn (cut - 9) (skipn 9 (ser q_two)).
Definition g3 : bytes := skipn cut (ser q_two) ++ firstn 4 (ser q_last).
Definition g4 : bytes := firstn 10 (skipn 4 (ser q_last)).
Definition g5 : bytes := skipn 14 (ser q_last) ++ more.

(** ** Running *)
Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation St := (Stream unit Q1 (no_undo unit) 1024).
Local Abbreviation T1 := (whole unit Q1 tt).
Definition kf (_ : unit) : N := INIT_FL.
Lemma cf_init : InitOk unit CF kf.
Proof. constructor; try reflexivity. intros [] _. reflexivity. Qed.

Lemma body_cf w t ev q : BodyRun T1 (d_view unit w t) ev q -> q_err q = None -> BStop T1 q -> length (b_used ev) <> 0 ->
  BodyCall unit Q1 1024 w t (RdOk (length (b_used ev))) ev (set_body unit w (q_state q) (q_curr q) (q_body q) (d_data unit w ++ b_pay ev) (d_buf unit w)).
Proof.
  intros R E S N. exists q. split; [exact R|]. split; [reflexivity|]. split.
  { destruct R as (_ & _ & _ & Eb & _). cbn [q_buf d_view] in Eb. cbn [d_buf set_body].
    rewrite Nat.add_comm, <- skipn_skipn, Eb, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  split; [exists (d_data unit w ++ b_pay ev); split; reflexivity|]. split; [exact E|]. split; [reflexivity|]. split; [left; exact S|]. intros (Z & _). contradiction.
Qed.

Ltac calc R := let R' := fresh in
  match type of R with Stream ?K ?C ?rk ?cap ?x ?tr (?o, ?w) ?l =>
    let o1 := eval vm_compute in o in let w1 := eval vm_compute in w in let l1 := eval vm_compute in l in
    assert (R' : Stream K C rk cap x tr (o1, w1) l1) by (vm_cast_no_check R); clear R; rename R' into R end.
Ltac step_s R s := let R' := fresh in pose proof (StStep _ _ _ _ _ _ _ _ _ _ R s eq_refl) as R'; clear R; rename R' into R; calc R.
Ltac enter_s R := match type of R with Stream _ _ _ ?cap _ _ (_, ?w) _ => step_s R (XEnter unit Q1 (no_undo unit) cap w eq_refl) end.
Ltac leave_s R := match type of R with Stream _ _ _ ?cap _ _ (LLeave ?t ?c, ?w) _ => step_s R (XLeave unit Q1 (no_undo unit) cap w t c ltac:(discriminate)) end.
Ltac recv_s R d := match type of R with Stream _ _ _ ?cap _ _ (_, ?w) _ => step_s R (XRecv unit Q1 (no_undo unit) cap w d (or_introl eq_refl) eq_refl ltac:(discriminate) ltac:(le_c)) end.
Ltac fin_s R := match type of R with Stream _ _ _ ?cap _ _ (LLoop ?t, ?w) _ => step_s R (XDone unit Q1 (no_undo unit) cap w t eq_refl) end; leave_s R.
Ltac write_s R p := let R' := fresh in pose proof (StWrite _ _ _ _ _ _ _ _ (PRes p) R eq_refl) as R'; clear R; rename R' into R; calc R.
Ltac wait_s R := let H := fresh in
  match type of R with Stream _ _ _ ?cap _ _ (LLoop ?t, ?w) _ =>
    assert (H : is_call unit Q1 (d_sv unit 0 w) (skipn t (d_buf unit w)) (InWait unit (ISave unit 0 (length (skipn t (d_buf unit w))) tt) (skipn t (d_buf unit w))))
      by (split; [split; [vm_compute; exact I|split; reflexivity]|split; [reflexivity|exact I]]);
    step_s R (XHeadWait unit Q1 (no_undo unit) cap w t 0 _ _ eq_refl ltac:(discriminate) H ltac:(intros (_ & F); first [apply Nat.leb_le in F|apply Nat.ltb_lt in F]; vm_compute in F; discriminate F)); clear H end.
Ltac head_s R n st fl len q hs := let S := fresh in let H := fresh in let R' := fresh in
  match type of R with Stream _ _ _ ?cap _ _ (LLoop ?t, ?w) _ =>
    assert (H : is_call unit Q1 (d_sv unit 0 w) (skipn t (d_buf unit w)) (InDone unit n st fl len (HLine (req_method q) (req_target q) (b "HTTP/1.1")) hs (skipn t (d_buf unit w))))
      by (split; [split; [vm_compute; repeat split; reflexivity|reflexivity]|exact I]);
    pose proof (XHead unit Q1 (no_undo unit) cap w t 0 _ _ _ _ _ _ _ eq_refl ltac:(discriminate) H) as S;
    pose proof (StHead _ _ _ _ _ _ _ _ _ _ false R S eq_refl eq_refl) as R'; clear R S H; rename R' into R; calc R end.
Ltac data_s R k := let S := fresh in
  match type of R with Stream _ _ _ _ _ _ (LLoop ?t, ?w) _ =>
    pose proof (br_data T1 (d_view unit w t) k eq_refl eq_refl ltac:(lia) ltac:(le_c) ltac:(vm_compute; discriminate)) as S;
    apply body_cf in S; [|reflexivity|first [apply wait_data; [reflexivity|reflexivity|discriminate]|right; right; right; reflexivity]|vm_compute; discriminate];
    apply (XBody unit Q1 (no_undo unit) 1024 w t) in S; [|right; left; reflexivity]; step_s R S; clear S end.

(** The response: HTTP/1.1, a known length. *)
Definition p_ok : pres := PR 276 false false false.
Local Abbreviation from B := (LOut, begin unit Q1 false B).
(** What is used of a stream that was kept behind. *)
Definition Done (w : dst unit) (left data : bytes) : Prop :=
  d_eos unit w = false /\ d_sc unit w = true /\ d_st unit w = MDone /\ d_stat unit w = DBlk /\ d_curr unit w = 0%N /\ d_buf unit w = left /\ d_data unit w = data.

Lemma run_1 : exists tr w, St (from g1) tr (LOut, w) [PReq 17 false; PRes p_ok] /\ d_recvd unit tr = [] /\ Done w (firstn 9 (ser q_two)) (b "hello").
Proof.
  pose proof (StStart unit Q1 (no_undo unit) 1024 (from g1)) as R. calc R. enter_s R. head_s R (length (ser q_post) - 5) MData 17%N 5%N q_post (req_fields q_post). data_s R 5. fin_s R. write_s R p_ok.
  do 2 eexists. split; [exact R|]. repeat split; vm_compute; reflexivity.
Qed.
Lemma run_2 : exists tr w, St (from (firstn 9 (ser q_two) ++ g2)) tr (LOut, w) [PReq 17 false; PRes p_ok] /\ d_recvd unit tr = g3 /\ Done w (firstn 4 (ser q_last)) (b "goodbye").
Proof.
  pose proof (StStart unit Q1 (no_undo unit) 1024 (from (firstn 9 (ser q_two) ++ g2))) as R. calc R. enter_s R. head_s R (length (ser q_two) - 7) MData 17%N 7%N q_two (req_fields q_two). data_s R 3. leave_s R.
  recv_s R g3. enter_s R. data_s R 4. fin_s R. write_s R p_ok.
  do 2 eexists. split; [exact R|]. repeat split; vm_compute; reflexivity.
Qed.
Lemma run_3 : exists tr w m, St (from (firstn 4 (ser q_last) ++ g4)) tr (LOut, w) m /\ d_recvd unit tr = g5 /\ Done w more [] /\ req_keeps (d_flags unit w) = false.
Proof.
  pose proof (StStart unit Q1 (no_undo unit) 1024 (from (firstn 4 (ser q_last) ++ g4))) as R. calc R. enter_s R. wait_s R. leave_s R. recv_s R g5. enter_s R.
  head_s R (length (ser q_last)) MDone 48%N 0%N q_last [(b "Host", b "a.example")]. fin_s R.
  do 3 eexists. split; [exact R|]. repeat split; vm_compute; reflexivity.
Qed.

(** ** Between two streams *)
Definition s_of (w : dst unit) : h1s :=
  H1s (H1m (d_st unit w) (d_next unit w) (d_flags unit w) (d_curr unit w) (d_body unit w) 0 (-2) 0) true true false true false (d_line unit w, d_hdrs unit w, d_data unit w, d_tlrs unit w).
Definition c_of (w : dst unit) : h1c := H1c (d_buf unit w) CRunning (d_eos unit w) false (Some (s_of w)).
Definition m0 : h1m := H1m MTlr 9 9 9 9 9 9 9.
Definition c_new (B : octs) : h1c := h1s_new m0 (H1c B CIdle false false None).

Lemma at_done w lf dt : Done w lf dt -> At unit kf (c_of w) w.
Proof.
  intros (E & S & D & G & U & _). constructor; cbn [c_of c_ibuf c_state c_eos c_h1s runs]; [reflexivity|reflexivity|symmetry; exact S|]. eexists. split; [reflexivity|]. split; [|split; [exact G|reflexivity]].
  unfold msg_at. rewrite D. cbn [s_of s_req m_state m_next m_curr m_body m_flags]. auto.
Qed.
Lemma at_new B : At unit kf (c_new B) (begin unit Q1 false B).
Proof. constructor; [reflexivity..|]. eexists. split; [reflexivity|]. split; [|split; reflexivity]. repeat split. Qed.
Lemma next_done w lf dt d : Done w lf dt -> d <> [] -> length (lf ++ d) <= 1024 -> ~ prefaced (lf ++ d) -> Next 1024 (c_of w) d false (c_new (lf ++ d)).
Proof.
  intros (E & S & D & G & U & B & _) N L P. eapply (NextNew 1024 (c_of w) d false (s_of w)); [reflexivity| | | | | |]; try reflexivity; [| |exact P].
  - set (c1 := H1c lf CIdle false false None). assert (Ed : h1s_destroy (c_of w) (s_of w) = c1).
    { unfold h1s_destroy, keeps, short_clen. cbn [c_of s_of c_ibuf c_eos c_err c_state s_req s_kal s_bodyless s_rdone s_rshort m_state m_curr alive]. rewrite E, D, U, B. reflexivity. }
    rewrite Ed. rewrite length_app in L. exact (IdleRecv 1024 c1 [] c1 d (Idle0 1024 c1) eq_refl eq_refl N L).
  - cbn [c_ibuf]. destruct lf; [exact N|discriminate].
Qed.

(** ** The connection *)
Theorem three_requests : Forall Plain qs3 /\ exists w1 w2 w3,
  ConnM unit Q1 (no_undo unit) kf 1024 1024 (from g1) [(w1, [PReq 17 false; PRes p_ok]); (w2, [PReq 17 false; PRes p_ok])] (g2 ++ g3 ++ g4 ++ g5) (LOut, w3) /\ d_stat unit w3 = DBlk /\
  xs (map ser qs3 ++ [more]) = g1 ++ g2 ++ g3 ++ g4 ++ g5 /\ 
  d_buf unit w1 = firstn 9 (ser q_two) /\ g2 <> [] /\ d_buf unit w2 = firstn 4 (ser q_last) /\ g4 <> [] /\ d_buf unit w3 = more /\
  Forall2 (Holds unit) qs3 [w1; w2; w3] /\ ReqPersists false q_post /\ ReqPersists false q_two /\ ~ ReqPersists false q_last /\
  forall d, exists h, SRun d sfresh h /\ Follows unit d qs3 [w1; w2] (g1 ++ g2 ++ g3 ++ g4 ++ g5) (LOut, w3) h /\ s_mode h = Halted.
Proof.
  assert (Pl : Forall Plain qs3) by (repeat constructor; try discriminate; vm_compute; reflexivity). split; [exact Pl|].
  destruct run_1 as (tr1 & w1 & R1 & V1 & D1). destruct run_2 as (tr2 & w2 & R2 & V2 & D2). destruct run_3 as (tr3 & w3 & m3 & R3 & V3 & D3 & Cl).
  pose proof D1 as (_ & _ & _ & G1 & _ & B1 & _). pose proof D2 as (_ & _ & _ & G2 & _ & B2 & _). pose proof D3 as (_ & _ & _ & G3 & _ & B3 & _).
  assert (N1 : Next 1024 (c_of w1) g2 false (c_new (firstn 9 (ser q_two) ++ g2))) by (apply (next_done _ _ _ _ D1); [discriminate|le_c|intros (z & F); discriminate F]).
  assert (N2 : Next 1024 (c_of w2) g4 false (c_new (firstn 4 (ser q_last) ++ g4))) by (apply (next_done _ _ _ _ D2); [discriminate|le_c|intros (z & F); discriminate F]).
  assert (Cn : ConnM unit Q1 (no_undo unit) kf 1024 1024 (from g1) [(w1, [PReq 17 false; PRes p_ok]); (w2, [PReq 17 false; PRes p_ok])] (g2 ++ g3 ++ g4 ++ g5) (LOut, w3)).
  { assert (L1 : length (d_buf unit w1 ++ g2) <= 1024) by (rewrite B1; le_c). assert (L2 : length (d_buf unit w2 ++ g4) <= 1024) by (rewrite B2; le_c).
    change (g2 ++ g3 ++ g4 ++ g5) with ([] ++ g2 ++ g3 ++ g4 ++ g5). rewrite <- V1, <- V2, <- V3.
    refine (MKeep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 (at_done _ _ _ D1) eq_refl eq_refl N1 (at_new _) L1 _).
    refine (MKeep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R2 (at_done _ _ _ D2) eq_refl eq_refl N2 (at_new _) L2 _).
    exact (MLast _ _ _ _ _ _ _ _ _ (stream_star _ _ _ _ _ _ _ _ R3)). }
  assert (On : exists z, xs (map ser qs3 ++ [more]) = (g1 ++ g2 ++ g3 ++ g4 ++ g5) ++ z) by (exists []; vm_compute; reflexivity).
  exists w1, w2, w3. split; [exact Cn|]. split; [exact G3|]. split; [vm_compute; reflexivity|]. split; [exact B1|]. split; [discriminate|]. split; [exact B2|]. split; [discriminate|]. split; [exact B3|].
  pose proof (fun d => hap_conform unit top top CF kf cf_ok cf_quiet cf_init cf_reads cf_flags 1024 1024 qs3 [more] g1 [(w1, [PReq 17 false; PRes p_ok]); (w2, [PReq 17 false; PRes p_ok])] _ _ _ ltac:(lia) ltac:(lia) Pl eq_refl ltac:(le_c) Cn G3 On false d) as X.
  destruct (X (mkScfg false true HFServerRead.no_limits HFContext.Lax (fun _ => False))) as (P & Co & _). cbn [k_proxy] in P. inversion_clear P as [|? ? P1 P']. inversion_clear P' as [|? ? P2 _].
  split; [exact Co|]. split; [exact P1|]. split; [exact P2|]. split; [intros H; apply persists_iff in H as [H _]; vm_compute in H; discriminate H|].
  intros d. destruct (X d) as (_ & _ & (h & H & F) & _). exists h. split; [exact H|]. split; [exact F|]. rewrite (fo_mode _ _ _ _ _ _ _ F q_last eq_refl). vm_compute. reflexivity.
Qed.
