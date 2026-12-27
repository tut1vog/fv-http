From Stdlib Require Import Strings.String List Bool Arith.
From FvHttp Require Import SenderRules ClientReq HFReceive HFProcessing Mono SpRun RefLife RefClient HFExact RefAdequacy RefCalendar RefTimed RefOutbound RefTransport RefRound.
Import ListNotations.
Local Abbreviation B := list_byte_of_string.

Lemma sq_plain x y : forallb (fun b => negb (isSP b)) x = true -> sq x = sq y -> x = y.
Proof.
  revert y. induction x as [|a x I]; intros y F E.
  - symmetry. apply sq_nil. now rewrite <- E.
  - cbn [forallb] in F. apply andb_true_iff in F as [A F]. apply negb_true_iff in A.
    rewrite sq_nsp in E by assumption. destruct y as [|b y]; [discriminate|].
    destruct (sq_hd b y) as [z Z]. rewrite Z in E. injection E as -> L.
    rewrite sq_nsp in Z by assumption. injection Z as J. f_equal. apply I; [assumption|congruence].
Qed.

Lemma exact_plain fs gs :
  forallb (fun f => forallb (fun b => negb (isSP b)) (snd f)) fs = true ->
  fs_sim fs gs -> fs = gs.
Proof.
  intros F H. induction H; [reflexivity|]. cbn [forallb] in F.
  apply andb_true_iff in F as [A F]. destruct x,y. destruct H as [N V]. cbn in N,V,A.
  f_equal; [f_equal; auto; eapply sq_plain; eassumption|auto].
Qed.

Lemma chunk_exact b q : req_sim (chunk_request b) q -> q = chunk_request b.
Proof.
  intros (M & T & V & F & D & G).
  apply exact_plain in F,G; try reflexivity.
  destruct q as [m t v f d g]. cbn [chunk_request req_method req_target req_fields req_version req_body req_trailers] in *.
  subst. reflexivity.
Qed.

Lemma chunk_checked b : check_q (chunk_input b) = Some (chunk_request b).
Proof.
  destruct (check_q_productive _ _ _ (chunk_input_ok b)) as (q & E & R).
  now rewrite E,(chunk_exact _ _ R).
Qed.

Theorem chunk_safe b : exists n,
  build_safe (B "POST") (B "/chunk") (B "a") b true false false = Some (chunk_input b,n).
Proof.
  set (q := fixed (B "POST") (B "/chunk") (B "a") b).
  assert (O : ser_ok q = true).
  { unfold q,ser_ok,fixed. cbn [req_method req_target req_version req_fields req_body req_trailers].
    rewrite dec_cl_ok by reflexivity.
    assert (F : field_ok (s_content_length,dec (length b)) = true).
    { unfold field_ok. cbn [fst snd]. rewrite dec_flr, dec_trim, (proj2 (bytes_eqb_eq _ _) eq_refl). reflexivity. }
    cbn [forallb]. rewrite F. reflexivity. }
  assert (F : cli_req (B "POST") (B "/chunk") (B "a") b false false false = q).
  { unfold cli_req,cli_frame,ua_cl. rewrite andb_false_r. reflexivity. }
  assert (C : client_ok q = true) by (unfold client_ok; rewrite O; reflexivity).
  unfold build_safe. rewrite F,C.
  change (cli_req _ _ _ _ true false false) with (chunk_request b).
  change (target_check (chunk_request b)) with true.
  change (cli_permitted _ _ _ _ _) with true.
  cbn [andb]. change (ser _) with (chunk_input b).
  rewrite chunk_checked,(proj2 (same_request_ok _ _) eq_refl). eexists; reflexivity.
Qed.

Lemma chunk_unforced p n fs x b tr f z :
  field_values s_content_length fs = [] ->
  body_exec p n 1 fs x = Ok (b,tr,f) z -> f = false.
Proof.
  intros N. unfold body_exec. rewrite N. destruct (field_values s_transfer_encoding fs).
  - intros H. now injection H as _ _ <- _.
  - repeat match goal with |- context [if ?a then _ else _] => destruct a; try discriminate end.
    intros H. apply res_map_ok in H as ([d t] & _ & J). now injection J as _ _ ->.
Qed.

Lemma chunk_read b z : spec lenient_req (chunk_input b ++ z) = OAccept (chunk_request b) z false.
Proof.
  destruct (chunk_input_ok b) as [_ U]. specialize (U z).
  apply (Req_mono _ _ (profile_le_strict lenient_req)) in U.
  destruct (spec_complete _ _ _ _ _ U) as (a & cl & A & R).
  rewrite (chunk_exact _ _ R) in A. rewrite A.
  remember (chunk_input b ++ z) as x. unfold spec in A. destruct (exec_fuel _ _ _) as [[a' c] y| | |] eqn:E; try discriminate.
  injection A as -> -> ->. unfold exec_fuel in E. destruct (early _ _ _); try discriminate.
  unfold exec_core in E. destruct (head_loop _ _ _) as [[[[m t] [u v]] fs] r| | |]; try discriminate.
  repeat match type of E with context [if ?a then _ else _] => destruct a eqn:?; try discriminate end.
  apply res_map_ok in E as ([[d tr] f] & D & J).
  unfold chunk_request in J. injection J as <- <- <- <- <- <- <- ->.
  unfold req_body_exec in D. change (bytes_eqb (B "POST") s_CONNECT) with false in D.
  rewrite (chunk_unforced _ _ chunk_headers _ _ _ _ _ eq_refl D). reflexivity.
Qed.

Definition chunk_wire_out d b := dated_wire d (chunk_message false b) (chunk_text false b).
Theorem chunk_server d b z : b <> [] ->
  run_server d EOpen (chunk_input b ++ z) None =
  Push (chunk_wire_out d b) (Again z None).
Proof.
  intros H. unfold run_server,drive_with,server,server_says. rewrite chunk_read.
  unfold dispatch,reply. assert (A : policy (chunk_request b) = None) by reflexivity.
  rewrite A. destruct b; [contradiction|reflexivity].
Qed.

Theorem chunk_client d b z :
  exists r c, client_says RoleUA EOpen (B "POST") (chunk_wire_out d b ++ z) =
               CRead r z c /\ rsp_status r = 200 /\ rsp_body r = b /\ rsp_trailers r = trailers.
Proof.
  pose proof (dated_octets d _ _ _ _ (chunk_wire (B "POST") false b eq_refl eq_refl)) as A.
  destruct (A false) as [_ R]. specialize (R z).
  apply (Resp_mono _ _ (rprofile_le_strict rlenient)) in R.
  destruct (spec_resp_complete _ _ _ _ _ _ _ R) as (a & k & E & _ & S & _ & _ & D & T).
  exists a,k. split.
  - unfold client_says,chunk_wire_out. change (finished EOpen) with false. now rewrite E.
  - assert (U : rsp_trailers (dated d (chunk_message false b)) = trailers) by (destruct d; reflexivity).
    rewrite U in T. apply exact_plain in T; [|reflexivity].
    rewrite <- S, <- D, <- T. destruct d; repeat split; reflexivity.
Qed.

Theorem chunk_round d b z : b <> [] ->
  exists u n w r c,
    build_safe (B "POST") (B "/chunk") (B "a") b true false false = Some (u,n) /\
    check_q u = Some (chunk_request b) /\
    run_server d EOpen (u ++ z) None = Push w (Again z None) /\
    client_says RoleUA EOpen (B "POST") w = CRead r [] c /\
    rsp_status r = 200 /\ rsp_body r = b /\ rsp_trailers r = trailers.
Proof.
  intros H. destruct (chunk_safe b) as (n & E).
  destruct (chunk_client d b []) as (r & c & R & Q). rewrite app_nil_r in R.
  exists (chunk_input b),n,(chunk_wire_out d b),r,c.
  exact (conj E (conj (chunk_checked b) (conj (chunk_server d b z H) (conj R Q)))).
Qed.
