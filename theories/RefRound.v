(** End-to-end progress for the actual dated server and paced CLI. *)
From Stdlib Require Import Strings.String List Bool Arith.
From FvHttp Require Import Mono SpRun RefJoint HFConn RefLife RefClient HFExact RefAdequacy RefCalendar RefTimed RefOutbound RefTransport HFGenerate.
Import ListNotations.

Lemma strict_response_unique rp eof m x r y c r' c' :
  Resp rstrict eof m x r y c -> rsp_trailers r = [] ->
  Resp rp eof m x r' y c' -> r' = r.
Proof.
  intros B N A.
  destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ B A) as [(V & S & RS & _ & BD & TR) _].
  assert (F : rsp_fields r' = rsp_fields r).
  { inversion A as [? ? ? ? ? ? ? ? ? ? ? ? HA]; inversion B as [? ? ? ? ? ? ? ? ? ? ? ? HB]; subst; cbn [rsp_fields].
    inversion HA as [? ? ? ? ? ? ? ? EA _ FA]; inversion HB as [? ? ? ? ? ? ? ? EB _ FB]; subst.
    pose proof (pline_mono _ _ (profile_le_strict (rp_base rp)) _ _ _ _ EB) as E'.
    rewrite E' in EA. injection EA as _ <-. exact (proj1 (fields_exact _ _ _ _ _ _ FB _ _ _ FA)). }
  rewrite N in TR. apply sim_nil in TR. destruct r, r'. cbn in *. congruence.
Qed.

Lemma strict_keep_read m w r c :
  Resp rstrict false m w r [] c -> rsp_trailers r = [] ->
  field_values s_transfer_encoding (rsp_fields r) = [] -> snd (rsp_version r) = 1 ->
  tunnel m (rsp_status r) = false -> persistent 1 (rsp_fields r) = true ->
  client_says RoleUA EOpen m w = CRead r [] CKeep.
Proof.
  intros B Tr N V T P. pose proof B as R.
  apply (Resp_mono _ _ (rprofile_le_strict rlenient)) in R.
  destruct (spec_resp_complete _ _ _ _ _ _ _ R) as (a & k & E & _).
  unfold client_says. change (finished EOpen) with false. rewrite E.
  unfold spec_resp in E.
  destruct (resp_exec _ _ _ _ _) as [[u c'] y| | |] eqn:A; try discriminate.
  injection E as -> -> ->.
  pose proof (strict_response_unique _ _ _ _ _ _ _ _ _ B Tr (resp_exec_sound _ _ _ _ _ _ _ _ A)) as U. subst a.
  unfold resp_exec in A. destruct (rhead_exec _ _ _) as [[[[[maj v] st] rs] fs] x| | |]; try discriminate.
  destruct (negb _) eqn:?; try discriminate.
  apply res_map_ok in A as ([[b tr] d] & D & J). injection J as -> ->.
  cbn [rsp_status rsp_fields rsp_version snd] in T,P,N,V. subst v.
  unfold rbody_exec in D. rewrite T in D. destruct (no_body m st).
  - injection D as _ _ <- _. unfold conn_exec. now rewrite P.
  - destruct (_ || _); try discriminate.
    apply res_map_ok in D as ([[b' tr'] f] & D & J).
    rewrite (unforced _ _ _ _ _ _ _ _ _ N D) in J. injection J as _ _ ->.
    unfold conn_exec. now rewrite P.
Qed.

Lemma dated_echo_read d m b :
  bytes_eqb m s_CONNECT = false -> bytes_eqb m s_HEAD = false ->
  let r := echo false b in
  client_says RoleUA EOpen m (dated_wire d r (rser r)) = CRead (dated d r) [] CKeep.
Proof.
  intros C H r.
  pose proof (dated_octets d _ _ _ _ (octets_of _ _ (echo_ok _ false b C H))) as A.
  destruct (A false) as [_ R]. specialize (R []). rewrite app_nil_r in R.
  eapply strict_keep_read; [exact R|destruct d; reflexivity| |destruct d; reflexivity| |].
  - rewrite dated_other by discriminate. reflexivity.
  - rewrite dated_status. unfold tunnel. now rewrite C.
  - unfold persistent. fold (says_close (rsp_fields (dated d r))). rewrite dated_close. reflexivity.
Qed.

Definition post_query b :=
  fixed (list_byte_of_string "POST") (list_byte_of_string "/") (list_byte_of_string "a") b.

Lemma paced_post d b x :
  let q := post_query b in
  let u := ser q in
  let r := echo false x in
  let w := dated_wire d r (rser r) in
  fold_left paced_client [Start u; Sent (length u); Input w; Poll] cfresh =
    mkCconn w [] EOpen [q] [] [(0,dated d r)] u [] MSend.
Proof.
  intros q u r w.
  destruct (construct_progress _ _ _ _ (arbitrary_body b)) as (n & _ & J).
  change (client cfresh (Start u) = enqueue cfresh u q) in J.
  cbn [fold_left].
  change (paced_client cfresh (Start u)) with (client cfresh (Start u)). rewrite J.
  change (poll (mkCconn w w EOpen [q] [q] [] (firstn (length u) u)
    (skipn (length u) u) MSend) = mkCconn w [] EOpen [q] [] [(0,dated d r)] u [] MSend).
  rewrite firstn_all, skipn_all. unfold poll. cbn [c_wait c_in c_end].
  pose proof (dated_echo_read d (req_method q) x eq_refl eq_refl) as R.
  unfold w,r. rewrite R. destruct d; reflexivity.
Qed.

Lemma poll_event u w q r :
  c_got (fold_left paced_client [Start u; Sent (length u); Input w] cfresh) = [] ->
  unsafe_reuse r = false ->
  fold_left paced_client [Start u; Sent (length u); Input w; Poll] cfresh =
    mkCconn w [] EOpen [q] [] [(0,r)] u [] MSend ->
  guarded_poll (fold_left paced_client [Start u; Sent (length u); Input w] cfresh) =
    (mkCconn w [] EOpen [q] [] [(0,r)] u [] MSend, Some (0,r)).
Proof.
  intros G S P. unfold guarded_poll. rewrite G. cbn [fold_left] in P |- *.
  rewrite P. cbn [c_got length nth_error]. now rewrite S.
Qed.

Lemma guarded_post d b x :
  let q := post_query b in
  let u := ser q in
  let r := echo false x in
  let w := dated_wire d r (rser r) in
  guarded_poll (fold_left paced_client [Start u; Sent (length u); Input w] cfresh) =
    (mkCconn w [] EOpen [q] [] [(0,dated d r)] u [] MSend, Some (0,dated d r)).
Proof.
  intros q u r w.
  apply poll_event.
  - destruct (construct_progress _ _ _ _ (arbitrary_body b)) as (n & _ & J).
    change (client cfresh (Start u) = enqueue cfresh u q) in J.
    cbn [fold_left].
    change (paced_client cfresh (Start u)) with (client cfresh (Start u)).
    rewrite J. reflexivity.
  - unfold unsafe_reuse. rewrite dated_other by discriminate. reflexivity.
  - exact (paced_post d b x).
Qed.

Theorem post_round d b z :
  exists u header w r,
    build_safe (list_byte_of_string "POST") (list_byte_of_string "/")
      (list_byte_of_string "a") b false false false = Some (u,header) /\
    run_server d EOpen (u ++ z) None = Output w (Again z None) /\
    OriginDate Should (date_clock d) 200 (rsp_fields r) /\
    let t := guarded_poll (fold_left paced_client [Start u; Sent (length u); Input w] cfresh) in
    let k := fst t in snd t = Some (0,r) /\
    c_out k = u /\ c_sent k = [post_query b] /\ c_all k = w /\ c_in k = [] /\
    c_got k = [(0,r)] /\ rsp_status r = 200 /\ rsp_body r = (match b with [] => list_byte_of_string "REF" | _ => b end) /\
    c_wait k = [] /\ ready k = true /\ may_start k = true.
Proof.
  destruct (construct_progress _ _ _ _ (arbitrary_body b)) as (n & A & _).
  set (r := echo false (echo_body (post_query b))).
  exists (ser (post_query b)),n,(dated_wire d r (rser r)),(dated d r).
  split; [rewrite cli_post; exact A|].
  split; [exact (proj1 (timed_progress d _ _ _ _ z EOpen (arbitrary_body b)))|].
  split; [exact (proj2 (timed_progress d _ _ _ _ z EOpen (arbitrary_body b)))|].
  pose proof (guarded_post d b (echo_body (post_query b))) as P.
  cbv zeta in P |- *. unfold r. rewrite P. destruct d,b; repeat split; reflexivity.
Qed.

Lemma dated_joint d u w :
  run_server d EOpen u None = Output w (Again [] None) ->
  let k := client (client cfresh (Start u)) (Sent (length u)) in
  c_out k = u -> c_all k = [] ->
  Duplex (fold_left paced_client [Start u; Sent (length u); Input w; Poll] cfresh)
    u EOpen w (Await [] None).
Proof.
  intros S k Out All.
  assert (K : Duplex k [] EOpen [] (Await [] None)).
  { apply Peer; [apply Peer; [apply Begin|exact I]|exact I]. }
  assert (R : Duplex k u EOpen [] (Await u None)).
  { apply (BytesIn _ [] _ [] _ u K); [reflexivity|].
    exists []. now rewrite app_nil_r. }
  pose proof (timed_execution d _ _ _ _ _ _ _ _ R S) as W.
  assert (H : Duplex k u EOpen w (Await [] None)).
  { apply Resume. apply (BytesOut _ _ _ [] w [] _). now rewrite app_nil_r. }
  apply (Peer _ _ _ _ _ Poll); [|exact I].
  apply (Peer k _ _ _ _ (Input w) H). exists []. now rewrite All, app_nil_r.
Qed.

Theorem post_joint d b :
  let u := ser (post_query b) in
  let r := echo false (echo_body (post_query b)) in
  let w := dated_wire d r (rser r) in
  exists s, JRun ua origin jfresh (mkCconn w [] EOpen [post_query b] []
    [(0,dated d r)] u [] MSend,s) /\ s_all s = u /\ s_end s = EOpen /\ s_out s = w.
Proof.
  intros u r w.
  pose proof (paced_post d b (echo_body (post_query b))) as P.
  cbv zeta in P. fold u r w in P. rewrite <- P.
  apply (joint_sound _ _ _ _ (Await [] None)). apply (dated_joint d).
  - pose proof (proj1 (timed_progress d _ _ _ _ [] EOpen (arbitrary_body b))) as S.
    now rewrite app_nil_r in S.
  - destruct (construct_progress _ _ _ _ (arbitrary_body b)) as (_n & _ & J).
    unfold u, post_query. rewrite J. change (firstn (length (ser (post_query b))) (ser (post_query b)) = ser (post_query b)).
    apply firstn_all.
  - destruct (construct_progress _ _ _ _ (arbitrary_body b)) as (_n & _ & J).
    unfold u, post_query. rewrite J. reflexivity.
Qed.
