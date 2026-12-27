(** A domain for both endpoints independent of their decisions.
    Arbitrary entity bytes and pipeline tail. *)
From Stdlib Require Import Strings.String List Bool Arith Lia.
From FvHttp Require Import RefLife RefClient HFExact.
Import ListNotations.

Lemma unforced p n v fs x b tr f z :
  field_values s_transfer_encoding fs = [] ->
  body_exec p n v fs x = Ok (b,tr,f) z -> f = false.
Proof.
  intros N. unfold body_exec. rewrite N. destruct (field_values s_content_length fs);
    repeat match goal with |- context [if ?a then _ else _] => destruct a end;
    intros H; inversion H; auto.
Qed.

Lemma persistent_read q z : ser_ok q = true ->
  bytes_eqb (req_method q) s_CONNECT = false ->
  persistent 1 (req_fields q) = true ->
  spec reader (ser q ++ z) = OAccept q z false.
Proof.
  intros O C P. destruct (reads_self reader q O z) as (cl & A).
  rewrite A. assert (F : field_values s_transfer_encoding (req_fields q) = [] /\ snd (req_version q) = 1).
  { unfold ser_ok in O. rewrite !andb_true_iff in O.
    split; [apply is_nil_list_true|apply Nat.eqb_eq]; tauto. }
  unfold spec in A. destruct (exec_fuel _ _ _) as [[a c] y| | |] eqn:E; try discriminate.
  injection A as -> -> ->. unfold exec_fuel in E. destruct (early _ _ _); try discriminate.
  unfold exec_core in E. destruct (head_loop _ _ _) as [[[[m t] [u v]] fs] r| | |]; try discriminate.
  repeat match type of E with context [if ?a then _ else _] => destruct a eqn:?; try discriminate end.
  apply res_map_ok in E as ([[b tr] f] & D & J). injection J as -> ->.
  cbn [req_method req_fields req_version snd] in C,P,F.
  unfold req_body_exec in D. rewrite C in D.
  destruct F as [N V]. subst v. rewrite (unforced _ _ _ _ _ _ _ _ _ N D), P. reflexivity.
Qed.

Definition fixed m t h b := mkRequest m t (1,1) [(s_host,h);(s_content_length,dec (length b))] b [].
Definition domain m t h b :=
  ser_ok (fixed m t h b) = true /\ bytes_eqb m s_CONNECT = false /\
  bytes_eqb m s_HEAD = false /\ bytes_eqb t (String.list_byte_of_string "/chunk") = false /\
  permitted_target (fixed m t h b) /\ supported m = true.

Lemma ordinary_policy m t h b : domain m t h b -> policy (fixed m t h b) = None.
Proof.
  intros (_ & C & _ & _ & U & M).
  destruct (target_served _ U) as (u & i & E). unfold policy,connect_payload. rewrite E.
  cbn [fixed req_method]. rewrite M,C.
  unfold evaluate, HFConditional.hf_eval, Conditional.eval_pre, Conditional.step34, Conditional.step5.
  cbn [fixed req_method]. destruct (HFConditional.admitb _ _), (bytes_eqb m Conditional.s_GET); reflexivity.
Qed.

Lemma checked_fixed m t h b : ser_ok (fixed m t h b) = true ->
  check_q (ser (fixed m t h b)) = Some (fixed m t h b).
Proof.
  intros O. destruct (reads_self strict _ O []) as (cl & A). rewrite app_nil_r in A.
  unfold check_q. unfold spec in A. destruct (exec_fuel _ _ _) as [[a c] z| | |]; try discriminate.
  injection A as -> -> ->. reflexivity.
Qed.

Theorem construct_progress m t h b : domain m t h b ->
  exists n, build m t h b false false false = Some (ser (fixed m t h b),n) /\
    client cfresh (Start (ser (fixed m t h b))) =
       enqueue cfresh (ser (fixed m t h b)) (fixed m t h b).
Proof.
  intros [O _]. pose proof (checked_fixed _ _ _ _ O) as A.
  unfold build. cbn [app]. change (make_request m t h [] false b []) with (ser (fixed m t h b)).
  rewrite A. unfold client. rewrite A.
  change (field_values s_host (req_fields (fixed m t h b))) with [h].
  cbn [fixed req_method req_target req_body].
  rewrite (proj2 (bytes_eqb_eq m m) eq_refl), (proj2 (bytes_eqb_eq t t) eq_refl),
    (proj2 (bytes_list_eqb_eq [h] [h]) eq_refl), (proj2 (bytes_eqb_eq b b) eq_refl).
  eexists; split; reflexivity.
Qed.

Theorem pipeline_progress m t h b z e : domain m t h b ->
  drive e (ser (fixed m t h b) ++ z) None =
    Output (rser (echo false (echo_body (fixed m t h b)))) (Again z None).
Proof.
  intros D. pose proof (ordinary_policy _ _ _ _ D) as A. destruct D as (O & C & H & T & _).
  unfold drive,server,server_says. rewrite (persistent_read _ _ O C eq_refl).
  unfold dispatch,reply,connection_close,connect_payload. rewrite A. cbn [fixed req_method req_target]. rewrite C,H,T.
  reflexivity.
Qed.

Lemma read_back m r z : rser_ok m r = true ->
  tunnel m (rsp_status r) = false -> persistent 1 (rsp_fields r) = true ->
  client_says RoleUA EOpen m (rser r ++ z) = CRead r z CKeep.
Proof.
  intros O T P. pose proof (rser_roundtrip m r false z O) as R.
  apply (Resp_mono _ _ (rprofile_le_strict rlenient)) in R.
  destruct (spec_resp_complete _ _ _ _ _ _ _ R) as (a & k & E & _).
  unfold client_says. change (finished EOpen) with false. rewrite E.
  unfold spec_resp in E.
  destruct (resp_exec _ _ _ _ _) as [[u c] y| | |] eqn:A; try discriminate.
  injection E as -> -> ->.
  destruct (resp_exact _ _ _ _ _ _ _ _ O (resp_exec_sound _ _ _ _ _ _ _ _ A)) as [-> _].
  assert (N : field_values s_transfer_encoding (rsp_fields r) = [] /\ snd (rsp_version r) = 1).
  { unfold rser_ok in O. rewrite !andb_true_iff in O.
    split; [apply is_nil_list_true|apply Nat.eqb_eq]; tauto. }
  unfold resp_exec in A. destruct (rhead_exec _ _ _) as [[[[[maj v] st] rs] fs] x| | |]; try discriminate.
  destruct (negb _) eqn:?; try discriminate.
  apply res_map_ok in A as ([[b tr] d] & D & J). injection J as -> ->.
  cbn [rsp_status rsp_fields rsp_version snd] in T,P,N. destruct N as [N V]. subst v.
  unfold rbody_exec in D. rewrite T in D. destruct (no_body m st).
  - injection D as _ _ <- _. unfold conn_exec. now rewrite P.
  - destruct (_ || _); try discriminate.
    apply res_map_ok in D as ([[b' tr'] f] & D & J).
    rewrite (unforced _ _ _ _ _ _ _ _ _ N D) in J. injection J as _ _ ->.
    unfold conn_exec. now rewrite P.
Qed.

Theorem response_progress m t h b z : domain m t h b ->
  let body := echo_body (fixed m t h b) in
  client_says RoleUA EOpen m (rser (echo false body) ++ z) =
    CRead (echo false body) z CKeep.
Proof.
  intros (_ & C & H & _) body. apply read_back; [now apply echo_ok| |reflexivity].
  unfold tunnel. rewrite C. reflexivity.
Qed.

From FvHttp Require Import HFReceive HFProcessing.
Local Abbreviation B := list_byte_of_string.
Theorem arbitrary_body b : domain (B "POST") (B "/") (B "a") b.
Proof.
  unfold domain. split.
  2: { do 3 (split; [reflexivity|]). split; [|reflexivity].
       unfold permitted_target. eexists; eexists. split; [reflexivity|].
       split; [apply HFResource.http_uri_ok_iff; reflexivity|]. split; reflexivity. }
  unfold ser_ok,fixed. cbn [req_method req_target req_version req_fields req_body req_trailers].
  rewrite dec_cl_ok by reflexivity.
  assert (F : field_ok (s_content_length,dec (length b)) = true).
  { unfold field_ok. cbn [fst snd]. rewrite dec_flr, dec_trim, (proj2 (bytes_eqb_eq _ _) eq_refl). reflexivity. }
  cbn [forallb]. rewrite F. reflexivity.
Qed.

Definition chunk_headers :=
  [(s_host,B "a");(B "trailer",B "x-ref");(s_transfer_encoding,s_chunked)].
Definition chunk_request b := mkRequest (B "POST") (B "/chunk") (1,1) chunk_headers b trailers.
Definition chunk_input b := make_request (B "POST") (B "/chunk") (B "a")
  [(B "trailer",B "x-ref")] true b trailers.

Lemma chunk_input_ok b : ReqOctets strict (chunk_input b) (chunk_request b) false.
Proof.
  split; [discriminate|]. intros z.
  eapply R_intro with (x1:=encode_chunks [b] trailers ++ z)
    (forced:=negb (is_nil_list (field_values s_content_length chunk_headers)) || (1 =? 0)).
  - apply (head_loop_sound strict 12). reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - unfold ReqBody. change (bytes_eqb (B "POST") s_CONNECT) with false.
    apply B_chunked; try discriminate; try reflexivity;
      try (intros N; exfalso; apply N; reflexivity); try (intros N; discriminate).
    + change (Forall (Abnf.matches transfer_coding) [s_chunked]). constructor; [apply Abnf.matchb_spec; reflexivity|constructor].
    + pose proof (chunks_productive [b] trailers z eq_refl) as D.
      cbn [concat app] in D. rewrite app_nil_r in D. exact D.
  - intros _. split; reflexivity.
Qed.

Theorem build_chunked b : exists n,
  build (B "POST") (B "/chunk") (B "a") b true false false = Some (chunk_input b,n).
Proof.
  destruct (check_q_productive _ _ _ (chunk_input_ok b)) as (q & A & R).
  destruct (checked_q _ _ A) as (cl & _ & Q).
  destruct (chunk_input_ok b) as [_ U]. specialize (U []). specialize (Q []).
  assert (F : req_fields q = chunk_headers).
  { inversion U; inversion Q; subst; cbn [req_fields]. eapply head_exact; eassumption. }
  destruct R as (M & T & _ & _ & D & _).
  unfold build. cbn [app]. change (make_request _ _ _ _ _ _ _) with (chunk_input b).
  rewrite A,F, <- M, <- T, <- D. cbn [chunk_request req_body].
  rewrite (proj2 (bytes_eqb_eq b b) eq_refl). eexists; reflexivity.
Qed.

(** One full cycle of the actual reducers. The witness is computed by
    [build], the server receives an arbitrary suffix, and the client is
    ready to start another request after consuming the exact response. *)
Theorem exchange_progress m t h b z : domain m t h b ->
  exists u header w,
    build m t h b false false false = Some (u,header) /\
    drive EOpen (u ++ z) None = Output w (Again z None) /\
    let k := fold_left client [Start u; Sent (length u); Input w; Poll] cfresh in
    c_out k = u /\ c_got k = [(0,echo false (echo_body (fixed m t h b)))] /\
    c_wait k = [] /\ ready k = true.
Proof.
  intros D. destruct (construct_progress _ _ _ _ D) as (n & A & J).
  exists (ser (fixed m t h b)),n,(rser (echo false (echo_body (fixed m t h b)))).
  split; [exact A|]. split; [now apply pipeline_progress|].
  cbn [fold_left]. rewrite J.
  set (u := ser (fixed m t h b)). set (w := rser (echo false (echo_body (fixed m t h b)))).
  change (let k := poll (mkCconn w w EOpen [fixed m t h b] [fixed m t h b] []
      (firstn (length u) u) (skipn (length u) u) MSend) in
    c_out k = u /\ c_got k = [(0,echo false (echo_body (fixed m t h b)))] /\
    c_wait k = [] /\ ready k = true).
  rewrite firstn_all, skipn_all. unfold poll. cbn [c_wait c_in c_end fixed req_method].
  pose proof (response_progress _ _ _ _ [] D) as R. cbv zeta in R. rewrite app_nil_r in R.
  unfold w. rewrite R. repeat split; reflexivity.
Qed.

Theorem no_wait_after_end e x p : drive e x p = Pull -> e = EOpen.
Proof.
  unfold drive, server. pose proof (server_says_ok no_limits reader e x eq_refl eq_refl) as H.
  destruct (server_says _ _ _) as [q z c|[s|]| |]; try discriminate.
  - unfold dispatch. remember (connection_close q c) as cl. destruct (reply q cl) as [[r w] k].
    destruct (owes_100 q p); [discriminate|]. destruct k,cl,p; discriminate.
  - inversion H; auto.
Qed.
