(** Productive paths outside ordinary echo batches. A nonempty upload
    split exactly after its header exercises interim and early finals
    before the remaining bytes have been sent. *)
From Stdlib Require Import Strings.String List Bool Arith Lia.
From FvHttp Require Import RefLife RefClient RefAdequacy HFExact.
Import ListNotations.

Definition upload t h b := mkRequest (list_byte_of_string "POST") t (1,1)
  [(s_host,h);(s_expect,s_100_continue);(s_content_length,dec (length b))] b [].
Definition header q := mkRequest (req_method q) (req_target q)
  (req_version q) (req_fields q) [] [].

Lemma header_body q : ser q = ser (header q) ++ req_body q.
Proof.
  unfold ser, header. cbn [req_method req_target req_body req_fields].
  repeat first [rewrite <- app_assoc | progress cbn [app]]. reflexivity.
Qed.

Lemma sent_exact q : ser_ok q = true -> check_q (ser q) = Some q.
Proof.
  intros O. destruct (reads_self strict _ O []) as (cl & A). rewrite app_nil_r in A.
  unfold check_q. unfold spec in A. destruct (exec_fuel _ _ _) as [[a c] z| | |]; try discriminate.
  injection A as -> -> ->. reflexivity.
Qed.

Theorem build_upload t h b : ser_ok (upload t h b) = true ->
  build (list_byte_of_string "POST") t h b false true false =
    Some (ser (upload t h b), length (ser (header (upload t h b)))).
Proof.
  intros O. unfold build. cbn [app].
  change (make_request _ _ _ _ _ _ _) with (ser (upload t h b)).
  rewrite (sent_exact _ O).
  change (field_values s_host (req_fields (upload t h b))) with [h].
  change (req_target (upload t h b)) with t.
  change (req_body (upload t h b)) with b.
  rewrite (proj2 (bytes_eqb_eq t t) eq_refl), (proj2 (bytes_eqb_eq b b) eq_refl),
          (proj2 (bytes_list_eqb_eq [h] [h]) eq_refl).
  rewrite (header_body (upload t h b)), length_app.
  change (req_body (upload t h b)) with b. cbn [payload]. rewrite Nat.add_sub. reflexivity.
Qed.

Lemma lookahead t h b : ser_ok (upload t h b) = true ->
    preview (ser (header (upload t h b))) = Some (header (upload t h b)).
Proof.
  intros O. set (q := upload t h b).
  assert (H : Head strict (ser (header q))
      (list_byte_of_string "POST", t, (1,1)) (req_fields q) []).
  { pose proof (ser_roundtrip _ [] O) as R. rewrite app_nil_r in R. fold q in R.
    rewrite (header_body q) in R. unfold q, upload in R. cbn [req_body] in R.
    inversion R as [? ? ? ? ? ? x ? ? ? ? ? A _ _ _ _ F _]; subst.
    assert (T : field_values s_transfer_encoding (req_fields q) = []) by reflexivity.
    unfold ReqBody in F. change (bytes_eqb (list_byte_of_string "POST") s_CONNECT) with false in F.
    assert (X : x = b).
    { inversion F; subst; [contradiction|rewrite app_nil_r; reflexivity|reflexivity]. }
    subst x. destruct (head_cut _ _ _ _ _ A) as (u & E & _ & V).
    apply app_inv_tail in E. subst u. specialize (V []). rewrite app_nil_r in V. exact V. }
  destruct (head_loop_complete _ _ _ _ _ (head_strict_lenient _ _ _ _ H)
    (S (length (ser (header q)))) ltac:(lia)) as (fs & A & _).
  pose proof (head_loop_sound _ _ _ _ _ _ A) as G.
  pose proof (head_exact _ _ _ _ _ _ _ _ H G) as F. subst fs.
  pose proof (spec_accept _ _ _ _ _ (persistent_read _ [] O eq_refl eq_refl)) as R.
  inversion R as [? ? ? ? ? ? ? ? ? ? ? ? _ _ T V0 _ _ _]; subst.
  assert (V : host_ok 1 (req_fields q) = true) by exact V0.
  change (target_ok reader) with (target_ok lenient_req) in T.
  unfold preview. rewrite A,T,V. reflexivity.
Qed.

Lemma partial_wait x b q : b <> [] ->
  server_says reader EOpen (x ++ b) = SRead q [] false ->
  server_says reader EOpen x = SWait.
Proof.
  intros N A. destruct (server_says reader EOpen x) eqn:F; [| |reflexivity|];
    rewrite (server_early _ _ _ _ ltac:(rewrite F; discriminate)), F in A; try discriminate.
  cbn [later] in A. injection A as _ E _. apply app_eq_nil in E. tauto.
Qed.

Lemma before_upload t h b : ser_ok (upload t h b) = true -> b <> [] ->
  server_says reader EOpen (ser (header (upload t h b))) = SWait.
Proof.
  intros O N. set (q := upload t h b).
  assert (A : server_says reader EOpen (ser (header q) ++ b) = SRead q [] false).
  { change b with (req_body q) at 1. rewrite <- header_body. unfold server_says.
    pose proof (persistent_read _ [] O eq_refl eq_refl) as R. rewrite app_nil_r in R. fold q in R. rewrite R. reflexivity. }
  exact (partial_wait _ _ _ N A).
Qed.

Lemma client_interim m z :
  client_says RoleUA EOpen m (rser interim100 ++ z) = CRead interim100 z CKeep.
Proof.
  apply read_back; [|unfold tunnel; destruct (bytes_eqb m s_CONNECT); reflexivity|reflexivity].
  unfold rser_ok,rframe_ok,bodiless,no_cl,tunnel,no_body.
  destruct (bytes_eqb _ s_CONNECT), (bytes_eqb _ s_HEAD); reflexivity.
Qed.

Lemma upload_policy t h b : permitted_target (upload t h b) -> policy (upload t h b) = None.
Proof.
  intros U. destruct (target_served _ U) as (u & i & E). unfold policy. rewrite E.
  unfold evaluate. destruct (HFConditional.admitb _ _); reflexivity.
Qed.

Lemma read_terminal m r z : rser_ok m r = true ->
  (tunnel m (rsp_status r) = true \/ persistent 1 (rsp_fields r) = false) ->
  client_says RoleUA EOpen m (rser r ++ z) =
    CRead r z (if tunnel m (rsp_status r) then CTunnel else CClose).
Proof.
  intros O T. pose proof (rser_roundtrip m r false z O) as R.
  apply (Resp_mono _ _ (rprofile_le_strict rlenient)) in R.
  destruct (spec_resp_complete _ _ _ _ _ _ _ R) as (a & k & E & _).
  unfold client_says. change (finished EOpen) with false. rewrite E.
  unfold spec_resp in E.
  destruct (resp_exec _ _ _ _ _) as [[u c] y| | |] eqn:A; try discriminate.
  injection E as -> -> ->. apply resp_exec_sound in A.
  destruct (resp_exact _ _ _ _ _ _ _ _ O A) as [-> _].
  assert (V : snd (rsp_version r) = 1).
  { unfold rser_ok in O. rewrite !andb_true_iff in O. apply Nat.eqb_eq. tauto. }
  clear R. inversion A as [? ? ? st ? fs ? ? ? ? d ? _ _ D K]; subst.
  cbn [rsp_status rsp_fields rsp_version snd] in T,V |- *. subst.
  destruct (tunnel m st) eqn:F.
  - inversion D; subst; try congruence.
  - destruct T as [Y|P]; [discriminate|].
    destruct d; cbn [conn_ok] in K; [intuition congruence|congruence|].
    subst k. pose proof (tunnel_status _ _ _ _ _ _ A) as G. cbn [rsp_status] in G. congruence.
Qed.

Definition send_header q :=
  [Start (ser q); Sent (length (ser (header q)))].
Definition pending_body q :=
  mkCconn [] [] EOpen [q] [q] [] (ser (header q)) (req_body q) MSend.

Lemma send_header_ok q : ser_ok q = true -> says_close (req_fields q) = false ->
  fold_left client (send_header q) cfresh = pending_body q.
Proof.
  intros O C. cbn [send_header fold_left]. unfold client.
  rewrite (sent_exact _ O).
  cbn [ready cfresh enqueue c_mode c_wait c_all c_in c_sent c_got c_left c_end c_out].
  rewrite C, (header_body q),firstn_app,skipn_app,firstn_all,skipn_all,Nat.sub_diag.
  cbn [firstn skipn app]. rewrite app_nil_r. reflexivity.
Qed.

Lemma interim_received q : ser_ok q = true -> says_close (req_fields q) = false ->
  fold_left client (send_header q ++ [Input (rser interim100); Poll]) cfresh =
    mkCconn (rser interim100) [] EOpen [q] [q] [(0,interim100)]
      (ser (header q)) (req_body q) MSend.
Proof.
  intros O C. rewrite fold_left_app,(send_header_ok _ O C).
  pose proof (client_interim (req_method q) []) as A. rewrite app_nil_r in A.
  cbn [fold_left client pending_body c_all c_mode c_in c_sent c_wait c_got c_left c_out c_end app poll].
  rewrite A. reflexivity.
Qed.

Lemma early_received q : req_method q = list_byte_of_string "POST" -> ser_ok q = true -> says_close (req_fields q) = false ->
  fold_left client (send_header q ++ [Input (rser early413); Poll]) cfresh =
    mkCconn (rser early413) [] EOpen [q] [] [(0,early413)]
      (ser (header q)) (req_body q) MClosed.
Proof.
  intros M O C. rewrite fold_left_app,(send_header_ok _ O C).
  assert (A : client_says RoleUA EOpen (req_method q) (rser early413) = CRead early413 [] CClose).
  { assert (R : rser_ok (req_method q) early413 = true).
    { rewrite M. reflexivity. }
    pose proof (read_terminal _ _ [] R (or_intror eq_refl)) as X. rewrite app_nil_r in X.
    unfold tunnel in X. destruct (bytes_eqb _ s_CONNECT); exact X. }
  cbn [fold_left client pending_body c_all c_mode c_in c_sent c_wait c_got c_left c_out c_end app poll].
  rewrite A. unfold answer,is_final. destruct (offers_upgrade q); reflexivity.
Qed.

Theorem early_final h b :
  let q := upload (list_byte_of_string "/early") h b in
  ser_ok q = true -> b <> [] ->
  drive EOpen (ser (header q)) None = Output (rser early413) Last /\
  let k := fold_left client (send_header q ++ [Input (rser early413); Poll]) cfresh in
    c_mode k = MClosed /\ c_wait k = [] /\ c_got k = [(0,early413)] /\
    c_out k = ser (header q) /\ c_left k = b.
Proof.
  intros q O N. split.
  - subst q. unfold drive,server. rewrite (before_upload _ _ _ O N). unfold on_wait,early_reply.
    rewrite (lookahead _ _ _ O). reflexivity.
  - rewrite (early_received q eq_refl O eq_refl). repeat split; reflexivity.
Qed.

Definition continued q :=
  (send_header q ++ [Input (rser interim100); Poll]) ++
  [Sent (length (req_body q)); Input (rser (echo false (req_body q))); Poll].

Lemma final_received q : ser_ok q = true -> says_close (req_fields q) = false ->
    bytes_eqb (req_method q) s_HEAD = false -> bytes_eqb (req_method q) s_CONNECT = false ->
  let k := fold_left client (continued q) cfresh in
    c_out k = ser q /\ c_got k = [(0,interim100);(0,echo false (req_body q))] /\
    c_wait k = [] /\ ready k = true.
Proof.
  intros O C H T. unfold continued. rewrite fold_left_app,(interim_received q O C).
  pose proof (read_back _ _ [] (echo_ok _ false (req_body q) T H)
    ltac:(unfold tunnel; rewrite T; reflexivity) eq_refl) as A.
  rewrite app_nil_r in A.
  cbn [fold_left client c_all c_mode c_in c_sent c_wait c_got c_left c_out c_end app poll].
  rewrite firstn_all, skipn_all,A. unfold answer,is_final,after_final. rewrite C.
  destruct (offers_upgrade q); (split; [symmetry; apply header_body|repeat split; reflexivity]).
Qed.

Theorem continue_then_echo t h b z :
  let q := upload t h b in
  ser_ok q = true -> permitted_target q -> b <> [] ->
  bytes_eqb t (list_byte_of_string "/early") = false -> bytes_eqb t (list_byte_of_string "/chunk") = false ->
  drive EOpen (ser (header q)) None =
    Output (rser interim100) (Again (ser (header q)) (Some (header q))) /\
  drive EOpen (ser (header q) ++ (b ++ z)) (Some (header q)) =
    Output (rser (echo false b)) (Again z None) /\
  let k := fold_left client (continued q) cfresh in
    c_out k = ser q /\ c_got k = [(0,interim100);(0,echo false b)] /\
    c_wait k = [] /\ ready k = true.
Proof.
  cbv zeta. intros O P N E T.
  split.
  - unfold drive,server. rewrite (before_upload _ _ _ O N). unfold on_wait,early_reply.
    rewrite (lookahead _ _ _ O). change (req_target (header (upload t h b))) with t. rewrite E. reflexivity.
  - split.
    + rewrite app_assoc. pose proof (header_body (upload t h b)) as U.
      change (req_body (upload t h b)) with b in U. rewrite <- U.
      unfold drive,server,server_says. rewrite (persistent_read _ _ O eq_refl eq_refl).
      unfold dispatch,reply. rewrite (upload_policy _ _ _ P).
      change (req_target (upload t h b)) with t. rewrite T.
      destruct b; [contradiction|reflexivity].
    + exact (final_received _ O eq_refl eq_refl eq_refl).
Qed.

(** Nonblank incomplete requests are rejected at FIN/loss, including
    after a 100 has already been sent. *)
Theorem truncated_request e x p :
  e <> EOpen -> blank x = false ->
  (forall q z c, ~ Req lenient_req x q z c) ->
  exists st, In st [400;501;505] /\
    drive e x None = Output (rser (bare_answer st)) Last /\
    drive e x (Some p) = Output (rser (bare_answer st)) Last.
Proof.
  intros E B N. unfold drive,server.
  pose proof (server_says_ok no_limits reader e x eq_refl eq_refl) as H.
  destruct (server_says _ _ _) as [q z c|a| |] eqn:A.
  - inversion H; subst. exfalso. eapply N. eassumption.
  - destruct (says_status _ _ _ _ A) as (st & -> & I). exists st. auto.
  - inversion H; contradiction.
  - inversion H; congruence.
Qed.

Theorem truncated_upload t h b e p :
  ser_ok (upload t h b) = true -> b <> [] -> e <> EOpen ->
  let x := ser (header (upload t h b)) in
  drive e x None = Output (rser (bare_answer 400)) Last /\ drive e x (Some p) = Output (rser (bare_answer 400)) Last.
Proof.
  intros O N E x. pose proof (before_upload _ _ _ O N) as W. fold x in W.
  assert (D : blank x = false).
  { destruct (preview_sound _ _ (lookahead _ _ _ O)) as [(z & H & _) _].
    fold x in H. destruct (Head_start _ _ _ _ _ H) as (v & L).
    destruct (blank x) eqn:B0; [exfalso; eapply blank_no_start; eassumption|reflexivity]. }
  clearbody x. unfold drive,server,server_says. unfold server_says in W.
  destruct (spec reader x); [discriminate W|discriminate W|].
  destruct e; [contradiction|rewrite D; auto|rewrite D; auto].
Qed.

Theorem malformed_response q x e : Broken (req_method q) x ->
  let k := mkCconn x x e [q] [q] [] (ser q) [] MSend in
    client k Poll = shut k.
Proof.
  intros B0 k. unfold client,poll. cbn [k c_mode c_wait c_in c_end].
  rewrite (end_keeps_error _ _ _ _ _ B0 (client_says_ok RoleUA e _ _)). reflexivity.
Qed.

Theorem lost_close_body q x r : ByClose rlenient (req_method q) x r ->
  let k := mkCconn x x ELost [q] [q] [] (ser q) [] MSend in
    client k Poll = shut k.
Proof.
  intros B0 k. unfold client,poll. cbn [k c_mode c_wait c_in c_end].
  destruct (byclose_lost _ _ _ _ _ B0 (client_says_ok RoleUA ELost _ _)) as [->| ->]; reflexivity.
Qed.

From FvHttp Require Import RefOutbound.
From FvHttp Require ClientReq SenderRules.

Definition switch_request (connect : bool) t h :=
  if connect then cli_req s_CONNECT (list_byte_of_string "a:80") h [] false false false
  else cli_req (list_byte_of_string "GET") t h [] false false true.
Definition switch_response (connect : bool) := if connect then empty_ok false else upgrade.

Lemma switch_policy c t h : permitted_target (switch_request c t h) ->
  policy (switch_request c t h) = None.
Proof.
  intros U. destruct (target_served _ U) as (u & i & E). unfold policy. rewrite E.
  unfold evaluate. destruct c; destruct (HFConditional.admitb _ _); reflexivity.
Qed.

Lemma switch_input c t h z : ser_ok (switch_request c t h) = true ->
  permitted_target (switch_request c t h) ->
  drive EOpen (ser (switch_request c t h) ++ z) None =
    Output (rser (switch_response c)) (Handoff z).
Proof.
  intros O P. destruct (reads_self reader _ O z) as (cl & A).
  unfold drive,server,server_says. rewrite A.
  unfold dispatch,reply. rewrite (switch_policy _ _ _ P).
  destruct c; reflexivity.
Qed.

Lemma handoff_client q r z :
  ser_ok q = true -> says_close (req_fields q) = false ->
  rser_ok (req_method q) r = true -> tunnel (req_method q) (rsp_status r) = true ->
  is_final q r = true ->
  fold_left paced_client
    [Start (ser q); Sent (length (ser q)); Input (rser r ++ z); Poll] cfresh =
    mkCconn (rser r ++ z) z EOpen [q] [] [(0,r)] (ser q) [] MSwitched.
Proof.
  intros O C W T F. pose proof (read_terminal _ _ z W (or_introl T)) as A. rewrite T in A.
  cbn [fold_left paced_client may_start cfresh c_wait forallb].
  unfold client. rewrite (sent_exact q O).
  cbn [ready cfresh enqueue c_mode c_wait c_all c_in c_sent c_got c_left c_end c_out app].
  rewrite C,firstn_all,skipn_all. cbn [c_mode c_end c_wait c_all c_out c_in poll app].
  rewrite A. unfold answer. rewrite F. reflexivity.
Qed.

(** Both suffixes belong to the selected service, not to another HTTP
    request or response. No assumptions about their bytes are made. *)
Theorem switch_progress c t h z y :
  let q := switch_request c t h in let r := switch_response c in
  ser_ok q = true -> permitted_target q ->
  drive EOpen (ser q ++ z) None = Output (rser r) (Handoff z) /\
  let k := fold_left paced_client
    [Start (ser q); Sent (length (ser q)); Input (rser r ++ y); Poll] cfresh in
  c_mode k = MSwitched /\ c_in k = y /\ c_wait k = [] /\ c_got k = [(0,r)].
Proof.
  intros q r O P. split; [exact (switch_input _ _ _ _ O P)|].
  rewrite (handoff_client q r y O); destruct c; repeat split; reflexivity.
Qed.

(** Connect the safe CLI constructor, including the exact first write
    length and nonempty upload, to the preceding transfer theorems. *)
Lemma safe_plain m t h b expect up q :
  cli_req m t h b false expect up = q ->
  cli_permitted m b false expect up = true ->
  ClientReq.client_ok q = true -> target_check q = true ->
  build_safe m t h b false expect up =
    Some (ser q,length (ser (header q))).
Proof.
  intros <- P C T.
  assert (O : ser_ok (cli_req m t h b false expect up) = true).
  { unfold ClientReq.client_ok in C. rewrite !andb_true_iff in C. tauto. }
  unfold build_safe. rewrite P,C,T.
  set (q := cli_req m t h b false expect up) in *.
  change ((match check_q (ser q) with
    | Some r => if same_request q r then Some (ser q,length (ser q) - length b) else None
    | None => None end) = Some (ser q,length (ser (header q)))).
  rewrite (sent_exact _ O), (proj2 (same_request_ok q q) eq_refl),
    (header_body q),length_app. change (req_body q) with b. rewrite Nat.add_sub. reflexivity.
Qed.

From FvHttp Require Import HFReceive HFProcessing.
Definition demo_path (early : bool) := if early then list_byte_of_string "/early" else list_byte_of_string "/".
Lemma upload_inhabited early b :
  ser_ok (upload (demo_path early) (list_byte_of_string "a") b) = true /\
  permitted_target (upload (demo_path early) (list_byte_of_string "a") b).
Proof.
  split.
  - unfold ser_ok,upload. cbn [req_method req_target req_version req_fields req_body req_trailers].
    rewrite dec_cl_ok by reflexivity.
    assert (F : field_ok (s_content_length,dec (length b)) = true).
    { unfold field_ok. cbn [fst snd]. rewrite dec_flr,dec_trim,(proj2 (bytes_eqb_eq _ _) eq_refl). reflexivity. }
    cbn [forallb]. rewrite F. destruct early; reflexivity.
  - destruct early; (unfold permitted_target; eexists; eexists; split; [reflexivity|];
      split; [apply HFResource.http_uri_ok_iff; reflexivity|split; reflexivity]).
Qed.

Theorem safe_expect early b : b <> [] ->
  let t := demo_path early in let q := upload t (list_byte_of_string "a") b in
  build_safe (list_byte_of_string "POST") t (list_byte_of_string "a") b false true false =
    Some (ser q,length (ser (header q))).
Proof.
  intros N t q. apply safe_plain.
  - destruct b; [contradiction|reflexivity].
  - reflexivity.
  - unfold ClientReq.client_ok. pose proof (proj1 (upload_inhabited early b)) as O.
    fold t q in O. rewrite O. destruct early,b; try contradiction; reflexivity.
  - destruct early; reflexivity.
Qed.

Lemma single_paced u es :
  Forall (fun e => forall t, e <> Start t) es ->
  fold_left paced_client (Start u :: es) cfresh = fold_left client (Start u :: es) cfresh.
Proof.
  intros E. cbn [fold_left paced_client may_start cfresh c_wait forallb].
  generalize (client cfresh (Start u)). induction E as [|e es H _ IH]; intros k; [reflexivity|].
  destruct e; [exfalso; apply (H u0); reflexivity|..]; apply IH.
Qed.

Theorem safe_expect_transfer b z : b <> [] ->
  let q := upload (list_byte_of_string "/") (list_byte_of_string "a") b in
  build_safe (list_byte_of_string "POST") (list_byte_of_string "/") (list_byte_of_string "a") b false true false =
    Some (ser q,length (ser (header q))) /\
  drive EOpen (ser (header q)) None =
    Output (rser interim100) (Again (ser (header q)) (Some (header q))) /\
  drive EOpen (ser (header q) ++ (b ++ z)) (Some (header q)) =
    Output (rser (echo false b)) (Again z None) /\
  let k := fold_left paced_client (continued q) cfresh in
    c_out k = ser q /\ c_got k = [(0,interim100);(0,echo false b)] /\
    c_wait k = [] /\ ready k = true.
Proof.
  intros N q. split; [exact (safe_expect false b N)|].
  destruct (upload_inhabited false b) as [O P].
  unfold continued,send_header. cbn [app]. rewrite single_paced by (repeat constructor; discriminate).
  exact (continue_then_echo _ _ _ z O P N eq_refl eq_refl).
Qed.

Theorem safe_early_transfer b : b <> [] ->
  let q := upload (list_byte_of_string "/early") (list_byte_of_string "a") b in
  build_safe (list_byte_of_string "POST") (list_byte_of_string "/early") (list_byte_of_string "a") b false true false =
    Some (ser q,length (ser (header q))) /\
  drive EOpen (ser (header q)) None = Output (rser early413) Last /\
  let k := fold_left paced_client (send_header q ++ [Input (rser early413); Poll]) cfresh in
    c_mode k = MClosed /\ c_wait k = [] /\ c_got k = [(0,early413)] /\
    c_out k = ser (header q) /\ c_left k = b.
Proof.
  intros N q. split; [exact (safe_expect true b N)|].
  unfold send_header. cbn [app]. rewrite single_paced by (repeat constructor; discriminate).
  exact (early_final _ _ (proj1 (upload_inhabited true b)) N).
Qed.

Definition switch_build c :=
  if c : bool then build_safe s_CONNECT (list_byte_of_string "a:80") (list_byte_of_string "a") [] false false false
  else build_safe (list_byte_of_string "GET") (list_byte_of_string "/") (list_byte_of_string "a") [] false false true.

Theorem safe_switch c z y :
  let q := switch_request c (list_byte_of_string "/") (list_byte_of_string "a") in let r := switch_response c in
  switch_build c = Some (ser q,length (ser (header q))) /\
  drive EOpen (ser q ++ z) None = Output (rser r) (Handoff z) /\
  let k := fold_left paced_client
    [Start (ser q); Sent (length (ser q)); Input (rser r ++ y); Poll] cfresh in
  c_mode k = MSwitched /\ c_in k = y /\ c_wait k = [] /\ c_got k = [(0,r)].
Proof.
  intros q r. split.
  - destruct c; apply safe_plain; vm_compute; reflexivity.
  - apply switch_progress; [destruct c; vm_compute; reflexivity|].
    destruct c; (unfold permitted_target; eexists; eexists; split; [reflexivity|];
      split; [apply HFResource.http_uri_ok_iff; reflexivity|split; reflexivity]).
Qed.
