(** * IV349: HS's request boundary on HAProxy connections, computed

    The stages are [CF] ([HapHFConn]), whose header calls are the
    reference's.  The requests are those of [HapServerWit].

    - [closed_safe]: three requests, the last of which says "close"; octets
      were read ahead, some came while HAProxy waited, nothing is left, and
      the client's FIN was seen.  The client is a theorem;
    - [ahead_safe]: two requests, and 4 octets of a third in the buffer.
      The client that wrote exactly these octets has begun the third;
    - [obs_can_fail]: a [hap_obs] that is smuggling.  Its states are written
      down, not reached by a run: the second stream begins one octet inside
      the first request;
    - [mode_free]: a connection that goes on behind "close": the caller's
      steps and [HapNext.Next] allow it, for a stream whose flag says so.
      No evidence for the mode exists for it ([ConnM]), and no server of HF
      takes these requests; its observation has no chain smuggling.  So
      [Conn] does not give [ConnM], and the mode matters to HF's rule and
      not to this boundary.  It is not a claim that HAProxy does this: that
      the flag follows the mode is IV-O300-2.

    Runs of the caller, with function models.  No axiom. *)
From Stdlib Require String.
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HSRel HSKeep HSObs.
From FvHttp Require Import SDGeneric SDTrans SDAudit SDCore.
From FvHttp Require Import HFContext HFOctets HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HSJoint.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From IVLife Require Import ConnSafe HapLife HapReuse LifeHS HapMany HapServer HapServerWit HapSafe.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation St := (Stream unit Q1 (no_undo unit) 1024).
Local Abbreviation from B := (LOut, begin unit Q1 false B).
Local Abbreviation ExeM1 := (ExeM unit Q1 (no_undo unit) kf 1024 1024).
Local Abbreviation Exe1 := (Exe unit Q1 (no_undo unit) kf 1024 1024).
Local Abbreviation msgs := [PReq 17 false; PRes p_ok].

Lemma kept_item tr w lf dt d g tr2 y B m : St (from B) tr (LOut, w) m -> is_kal (mode m) = true -> Done w lf dt -> d <> [] -> length (lf ++ d) <= 1024 -> ~ prefaced (lf ++ d) ->
  Log unit Q1 (no_undo unit) kf 1024 (modes unit Q1 (no_undo unit)) 1024 (begin unit Q1 false (lf ++ d)) g tr2 y ->
  Log unit Q1 (no_undo unit) kf 1024 (modes unit Q1 (no_undo unit)) 1024 (begin unit Q1 false B) (Item unit tr w m d (begin unit Q1 false (lf ++ d)) :: g) tr2 y.
Proof.
  intros R Hm D N L P Lg. pose proof D as (_ & _ & _ & _ & _ & Eb & _).
  refine (LKept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (stream_star _ _ _ _ _ _ _ _ R) _ (at_done _ _ _ D) (next_done _ _ _ _ D N L P) (at_new _) ltac:(rewrite Eb; exact L) Lg).
  split; [exact R|]. eexists. split; [reflexivity|]. rewrite Hm. reflexivity.
Qed.

(** ** Everything read, and the client's end seen *)
Definition g5' : bytes := skipn 14 (ser q_last).
Lemma run_3' : exists tr w m, St (from (firstn 4 (ser q_last) ++ g4)) tr (LOut, w) m /\ d_recvd unit tr = g5' /\ d_stat unit w = DBlk /\ d_buf unit w = [] /\ d_eos unit w = true.
Proof.
  pose proof (StStart unit Q1 (no_undo unit) 1024 (from (firstn 4 (ser q_last) ++ g4))) as R. calc R. enter_s R. wait_s R. leave_s R. recv_s R g5'. enter_s R.
  head_s R (length (ser q_last)) MDone 48%N 0%N q_last [(b "Host", b "a.example")]. fin_s R.
  match type of R with Stream _ _ _ ?cap _ _ (_, ?w) _ => step_s R (XEos unit Q1 (no_undo unit) cap w eq_refl) end.
  do 3 eexists. split; [exact R|]. repeat split; vm_compute; reflexivity.
Qed.

Lemma plain3 : Forall Plain qs3.
Proof. repeat constructor; try discriminate; vm_compute; reflexivity. Qed.

Theorem closed_safe c d : c_persist c = true -> exists e k h, ExeM1 e /\ length (x_kept e) = 2 /\ d_eos unit (snd (x_end e)) = true /\ left unit (x_end e) = [] /\
  arrived unit e = xs (map ser qs3) /\ c_sent k = qs3 /\ JRun c d jfresh (k, h) /\ s_log h = map Took qs3 /\ s_end h = EFin /\ conn_obs k h = hap_obs unit (map ser qs3) e /\
  ~ ChainSmuggling (hap_obs unit (map ser qs3) e) 0.
Proof.
  intros Cp. destruct run_1 as (tr1 & w1 & R1 & V1 & D1). destruct run_2 as (tr2 & w2 & R2 & V2 & D2). destruct run_3' as (tr3 & w3 & m3 & R3 & V3 & G3 & B3 & E3).
  set (e := Exec unit (begin unit Q1 false g1) [Item unit tr1 w1 msgs g2 (begin unit Q1 false (firstn 9 (ser q_two) ++ g2)); Item unit tr2 w2 msgs g4 (begin unit Q1 false (firstn 4 (ser q_last) ++ g4))] tr3 (LOut, w3)).
  assert (X : ExeM1 e).
  { apply (kept_item _ _ _ _ _ _ _ _ _ _ R1 eq_refl D1); [discriminate|le_c|intros (z & F); discriminate F|].
    apply (kept_item _ _ _ _ _ _ _ _ _ _ R2 eq_refl D2); [discriminate|le_c|intros (z & F); discriminate F|]. constructor. exact (stream_star _ _ _ _ _ _ _ _ R3). }
  assert (Ar : arrived unit e = xs (map ser qs3)).
  { unfold arrived, later_got, e. cbn [x_start x_kept x_steps flat_map i_steps i_idle]. rewrite V1, V2, V3. vm_compute. reflexivity. }
  assert (W : Wrote unit qs3 e (map ser [])) by (exists []; rewrite Ar; cbn [map]; rewrite !app_nil_r; reflexivity).
  assert (Le : left unit (x_end e) = []) by exact B3.
  destruct (hap_safe_texts unit top top CF kf cf_ok cf_quiet cf_init cf_reads 1024 1024 qs3 g1 e ltac:(lia) ltac:(lia) plain3 eq_refl ltac:(le_c) eq_refl G3 cf_flags X c d [] Cp ltac:(constructor) W ltac:(rewrite Le; contradiction))
    as (k & n & h & Ln & _ & Es & _ & (Fo & J & Eo & Ns & _)).
  rewrite app_nil_r, firstn_all2 in Es, Eo, Ns by exact Ln.
  exists e, k, h. split; [exact X|]. split; [reflexivity|]. split; [exact E3|]. split; [exact Le|]. split; [exact Ar|]. split; [exact Es|]. split; [exact J|]. split; [exact (fo_log _ _ _ _ _ _ _ Fo)|].
  split; [rewrite (fo_end _ _ _ _ _ _ _ Fo); cbn [e x_end snd]; rewrite E3; reflexivity|auto].
Qed.

(** ** Octets read ahead *)
Theorem ahead_safe c d : c_persist c = true -> exists e k h, ExeM1 e /\ left unit (x_end e) = firstn 4 (ser q_last) /\
  c_sent k = [q_post; q_two; q_last] /\ c_out k = ser q_post ++ ser q_two ++ firstn 4 (ser q_last) /\ JRun c d jfresh (k, h) /\ s_log h = [Took q_post; Took q_two] /\ s_in h = firstn 4 (ser q_last) /\
  conn_obs k h = hap_obs unit (map ser qs3) e /\ ~ ChainSmuggling (hap_obs unit (map ser qs3) e) 0.
Proof.
  intros Cp. destruct run_1 as (tr1 & w1 & R1 & V1 & D1). destruct run_2 as (tr2 & w2 & R2 & V2 & D2). pose proof D2 as (E2 & _ & _ & G2 & _ & B2 & _).
  set (e := Exec unit (begin unit Q1 false g1) [Item unit tr1 w1 msgs g2 (begin unit Q1 false (firstn 9 (ser q_two) ++ g2))] tr2 (LOut, w2)).
  assert (X : ExeM1 e).
  { apply (kept_item _ _ _ _ _ _ _ _ _ _ R1 eq_refl D1); [discriminate|le_c|intros (z & F); discriminate F|]. constructor. exact (stream_star _ _ _ _ _ _ _ _ R2). }
  assert (Ar : arrived unit e = ser q_post ++ ser q_two ++ firstn 4 (ser q_last)).
  { unfold arrived, later_got, e. cbn [x_start x_kept x_steps flat_map i_steps i_idle]. rewrite V1, V2. vm_compute. reflexivity. }
  assert (W : Wrote unit [q_post; q_two] e (map ser [q_last])) by (exists (skipn 4 (ser q_last)); rewrite Ar; vm_compute; reflexivity).
  assert (P2 : Forall Plain [q_post; q_two]) by (repeat constructor; try discriminate; vm_compute; reflexivity).
  destruct (hap_safe_texts unit top top CF kf cf_ok cf_quiet cf_init cf_reads 1024 1024 [q_post; q_two] g1 e ltac:(lia) ltac:(lia) P2 eq_refl ltac:(le_c) eq_refl G2 cf_flags X c d [q_last] Cp
    ltac:(repeat constructor; vm_compute; reflexivity) W ltac:(intros _; repeat constructor; vm_compute; reflexivity)) as (k & n & h & Ln & Eo & Es & _ & (Fo & J & Ob & Ns & Wr & Bg & _)).
  assert (N3 : 3 <= n).
  { destruct (conn_ends _ _ _ _ J) as (Rk & _). pose proof (client_texts _ _ Rk) as T. destruct (Nat.le_gt_cases 3 n) as [L|L]; [exact L|exfalso]. assert (n = 2) as -> by (cbn [length] in Ln; lia).
    rewrite Es, Eo, Ar in T. cbn [app firstn] in T. destruct (texts_first [q_post; q_two] _ (Byte.x47) (firstn 3 (skipn 1 (ser q_last)) ++ c_left k) ltac:(repeat constructor; vm_compute; reflexivity) T) as (l1 & l2 & El & F & T2).
    apply Forall2_length in F. apply (f_equal (@length _)) in El. rewrite length_app in El. cbn [length] in El, F. destruct l2; [|cbn in El; lia]. inversion T2. }
  rewrite firstn_all2 in Es, Ob, Ns by exact N3.
  exists e, k, h. split; [exact X|]. split; [exact B2|]. split; [exact Es|]. split; [rewrite Eo; exact Ar|]. split; [exact J|]. split; [exact (fo_log _ _ _ _ _ _ _ Fo)|]. split; [rewrite (fo_left _ _ _ _ _ _ _ Fo); exact B2|auto].
Qed.

(** ** The observation can fail *)
Definition st_with (B : bytes) : dst unit := set_stat unit (begin unit Q1 false B) DBlk.
Definition bad : exec unit := Exec unit (st_with (ser q_post)) [Item unit [] (st_with (b "x")) [] [] (st_with (b "x"))] [DRecv unit (ser q_two)] (LOut, st_with (b "x")).
Theorem obs_can_fail : ChainSmuggling (hap_obs unit [ser q_post; ser q_two] bad) 0.
Proof.
  exists 0. split; [lia|]. left. intros H. destruct (H _ (or_intror (or_introl eq_refl))) as (w & I & A & _).
  cbn [hap_obs hw writers In] in I. destruct I as [<-|[<-|[]]]; vm_compute in A; discriminate A.
Qed.

(** ** Behind "close" *)
Definition h1' : bytes := ser q_last ++ firstn 9 (ser q_post).
Lemma run_c : exists tr w m, St (from h1') tr (LOut, w) m /\ d_recvd unit tr = [] /\ Done w (firstn 9 (ser q_post)) [].
Proof.
  pose proof (StStart unit Q1 (no_undo unit) 1024 (from h1')) as R. calc R. enter_s R.
  head_s R (length (ser q_last)) MDone 48%N 0%N q_last [(b "Host", b "a.example")]. fin_s R.
  do 3 eexists. split; [exact R|]. repeat split; vm_compute; reflexivity.
Qed.
Lemma run_p : exists tr w m, St (from (firstn 9 (ser q_post) ++ skipn 9 (ser q_post))) tr (LOut, w) m /\ d_recvd unit tr = [] /\ Done w [] (b "hello").
Proof.
  pose proof (StStart unit Q1 (no_undo unit) 1024 (from (firstn 9 (ser q_post) ++ skipn 9 (ser q_post)))) as R. calc R. enter_s R.
  head_s R (length (ser q_post) - 5) MData 17%N 5%N q_post (req_fields q_post). data_s R 5. fin_s R.
  do 3 eexists. split; [exact R|]. repeat split; vm_compute; reflexivity.
Qed.

Theorem mode_free : ~ ReqPersists false q_last /\ exists e w, Exe1 e /\ map i_end (x_kept e) = [w] /\ arrived unit e = ser q_last ++ ser q_post /\ d_stat unit (snd (x_end e)) = DBlk /\
  Conn unit Q1 (no_undo unit) kf 1024 1024 (from h1') [w] (skipn 9 (ser q_post)) (x_end e) /\
  (forall m, ~ ConnM unit Q1 (no_undo unit) kf 1024 1024 (from h1') [(w, m)] (skipn 9 (ser q_post)) (x_end e)) /\
  (forall d h, SRun d sfresh h -> s_log h <> [Took q_last; Took q_post]) /\ ~ ChainSmuggling (hap_obs unit [ser q_last; ser q_post] e) 0.
Proof.
  assert (Np : forall px, ~ ReqPersists px q_last) by (intros px H; apply persists_iff in H as [H _]; vm_compute in H; discriminate H). split; [apply Np|].
  destruct run_c as (tr1 & w1 & m1 & R1 & V1 & D1). destruct run_p as (tr2 & w2 & m2 & R2 & V2 & D2). pose proof D1 as (_ & _ & _ & _ & _ & B1 & _). pose proof D2 as (_ & _ & _ & G2 & _ & _ & _).
  set (e := Exec unit (begin unit Q1 false h1') [Item unit tr1 w1 [] (skipn 9 (ser q_post)) (begin unit Q1 false (firstn 9 (ser q_post) ++ skipn 9 (ser q_post)))] tr2 (LOut, w2)).
  assert (X : Exe1 e).
  { refine (LKept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (stream_star _ _ _ _ _ _ _ _ R1) I (at_done _ _ _ D1) (next_done _ _ _ _ D1 _ _ _) (at_new _) _ (LLast _ _ _ _ _ _ _ _ _ _ (stream_star _ _ _ _ _ _ _ _ R2)));
      [discriminate|le_c|intros (z & F); discriminate F|rewrite B1; le_c]. }
  assert (Lt : later_got unit (x_kept e) (x_steps e) = skipn 9 (ser q_post)) by (unfold later_got, e; cbn [x_kept x_steps flat_map i_steps i_idle]; rewrite V1, V2; vm_compute; reflexivity).
  assert (Ar : arrived unit e = ser q_last ++ ser q_post) by (unfold arrived; rewrite Lt; vm_compute; reflexivity).
  assert (P2 : Forall Plain [q_last; q_post]) by (repeat constructor; try discriminate; vm_compute; reflexivity).
  exists e, w1. split; [exact X|]. split; [reflexivity|]. split; [exact Ar|]. split; [exact G2|]. split; [rewrite <- Lt; exact (log_conn _ _ _ _ _ _ _ _ _ _ _ X)|]. split; [|split].
  - intros m Cn. pose proof (kept_reqs_persist unit top top CF kf cf_ok cf_quiet cf_init cf_reads cf_flags 1024 1024 [q_last; q_post] [] h1' [(w1, m)] _ LOut w2 ltac:(lia) ltac:(lia) P2 eq_refl ltac:(le_c) Cn G2
      ltac:(exists []; vm_compute; reflexivity) false) as P. inversion_clear P as [|? ? P1 _]. exact (Np false P1).
  - intros d h Rn L. exact (Np _ (ConnSafe.persist_needed d h [] q_last [Took q_post] Rn L ltac:(discriminate))).
  - refine (hap_safe_direct unit top top CF kf cf_ok cf_quiet cf_init cf_reads 1024 1024 [q_last; q_post] h1' e ltac:(lia) ltac:(lia) P2 eq_refl ltac:(le_c) eq_refl G2 [] X _).
    exists []. rewrite Ar. vm_compute. reflexivity.
Qed.
