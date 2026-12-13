(** * What a server sends back (RFC 9110 §7.8, §10.1.1, §15.2, §15.3.6; RFC 9112 §6.1)

    [server_ok q rs] says when the responses [rs] are a conforming answer
    to the request [q]:

    - shape (RFC 9110 §15.2): zero or more interim (1xx other than 101)
      responses, then one final response; every response is written by
      [RSer.rser] and satisfies [rser_ok] for the request method;
    - no 1xx at all to an HTTP/1.0 client (§15.2: "a server MUST NOT send
      a 1xx response to an HTTP/1.0 client"); this also makes the server
      ignore Expect: 100-continue and Upgrade in an HTTP/1.0 request
      (§10.1.1, §7.8);
    - 101 (§7.8, §15.2.2): only when the request is HTTP/1.1 and carries
      Upgrade; the response carries Upgrade, naming only protocols the
      client offered;
    - 426 (§7.8): the response carries Upgrade;
    - any response that carries Upgrade also lists "upgrade" in
      Connection (§7.8);
    - Upgrade together with Expect: 100-continue (§7.8): a 101 is preceded
      by a 100;
    - 205 (§15.3.6): no content.

    [server_exchange_roundtrip]: a client with any profile reads the
    concatenated responses back as exactly those responses and stops
    right after the final one. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Response H1Ser RSer.
Import ListNotations.

Definition s_expect : bytes := [x65; x78; x70; x65; x63; x74].
Definition s_100_continue : bytes := [x31; x30; x30; x2d; x63; x6f; x6e; x74; x69; x6e; x75; x65].

Definition elems_lower (nm : bytes) (fs : list field) : list bytes :=
  map lower (list_elems (field_values nm fs)).

Definition mem (u : bytes) (l : list bytes) : bool := existsb (bytes_eqb u) l.

Definition is_1xx (st : nat) : bool := (100 <=? st) && (st <? 200).

Fixpoint shape_ok (rs : list response) : bool :=
  match rs with
  | [] => false
  | [r] => negb (interim (rsp_status r))
  | r :: rs' => interim (rsp_status r) && shape_ok rs'
  end.

(** Fields a status code requires: Allow on 405 (RFC 9110 §15.5.6),
    WWW-Authenticate on 401 (§11.6.1), Proxy-Authenticate on 407
    (§11.7.1). *)
Definition s_allow : bytes := [x61;x6c;x6c;x6f;x77].
Definition s_www_auth : bytes := [x77;x77;x77;x2d;x61;x75;x74;x68;x65;x6e;x74;x69;x63;x61;x74;x65].
Definition s_proxy_auth : bytes := [x70;x72;x6f;x78;x79;x2d;x61;x75;x74;x68;x65;x6e;x74;x69;x63;x61;x74;x65].

Definition required_fields (st : nat) (fs : list field) : bool :=
  (negb (st =? 405) || negb (is_nil_list (field_values s_allow fs))) &&
  (negb (st =? 401) || negb (is_nil_list (field_values s_www_auth fs))) &&
  (negb (st =? 407) || negb (is_nil_list (field_values s_proxy_auth fs))).

Definition one_ok (q : request) (r : response) : bool :=
  let st := rsp_status r in
  let ups := elems_lower s_upgrade (rsp_fields r) in
  let offered := elems_lower s_upgrade (req_fields q) in
  rser_ok (req_method q) r &&
  (negb (is_1xx st) || (1 <=? snd (req_version q))) &&
  (negb (st =? 101) ||
     (negb (is_nil_list offered) && negb (is_nil_list ups) && forallb (fun u => mem u offered) ups)) &&
  (negb (st =? 426) || negb (is_nil_list ups)) &&
  (is_nil_list ups || mem s_upgrade (conn_options (rsp_fields r))) &&
  ((negb (st =? 205) || is_nil (rsp_body r)) && required_fields st (rsp_fields r) && sender_lists_ok (rsp_fields r)).

Definition expects_continue (q : request) : bool :=
  mem s_100_continue (elems_lower s_expect (req_fields q)).

Definition server_ok (q : request) (rs : list response) : bool :=
  shape_ok rs && forallb (one_ok q) rs &&
  (* "MUST send a 100 (Continue) response before sending a 101" *)
  (negb (expects_continue q && negb (is_nil_list (elems_lower s_upgrade (req_fields q)))
         && existsb (fun r => rsp_status r =? 101) rs)
   || existsb (fun r => rsp_status r =? 100) rs).

(** ** Round trip *)

Theorem one_ok_required q r : one_ok q r = true -> required_fields (rsp_status r) (rsp_fields r) = true.
Proof. unfold one_ok. intros H. rewrite !andb_true_iff in H. destruct H as [_ [[_ H] _]]. exact H. Qed.

Theorem one_ok_sender_lists q r : one_ok q r = true -> sender_lists_ok (rsp_fields r) = true.
Proof. unfold one_ok. intros H. rewrite !andb_true_iff in H. destruct H as [_ [_ H]]. exact H. Qed.

Lemma one_ok_rser q r : one_ok q r = true -> rser_ok (req_method q) r = true.
Proof. unfold one_ok. intros H. rewrite !andb_true_iff in H. tauto. Qed.

Lemma interim_up_same up st : up || negb (st =? 101) = true -> interim_up up st = interim st.
Proof.
  unfold interim_up. destruct up; simpl; intros H; [apply orb_false_r|].
  apply negb_true_iff in H. rewrite H. apply orb_false_r.
Qed.

Lemma exchange_ser rp eof up m rs y :
  shape_ok rs = true -> forallb (rser_ok m) rs = true ->
  forallb (fun r => up || negb (rsp_status r =? 101)) rs = true ->
  exists c, Exchange rp eof up m (concat (map rser rs) ++ y) rs y c.
Proof.
  induction rs as [|r rs IH]; [discriminate|]. intros Hs Hok Hu.
  cbn [forallb] in Hok, Hu. apply andb_true_iff in Hok as [Hr Hrs]. apply andb_true_iff in Hu as [Hu1 Hus].
  pose proof (interim_up_same _ _ Hu1) as Hi0.
  pose proof (Resp_mono rstrict rp (rprofile_le_strict rp) _ _ _ _ _ _
                (rser_roundtrip m r eof (concat (map rser rs) ++ y) Hr)) as HR.
  destruct rs as [|r2 rs'].
  - cbn [shape_ok] in Hs. apply negb_true_iff in Hs.
    eexists. cbn [map concat] in HR |- *. rewrite app_nil_r. apply X_final; [|rewrite Hi0; exact Hs].
    exact HR.
  - change (shape_ok (r :: r2 :: rs')) with (interim (rsp_status r) && shape_ok (r2 :: rs')) in Hs.
    apply andb_true_iff in Hs as [Hi Hs].
    destruct (IH Hs Hrs Hus) as [c Hc]. exists c.
    change (concat (map rser (r :: r2 :: rs'))) with (rser r ++ concat (map rser (r2 :: rs'))).
    rewrite <- app_assoc. eapply X_interim; [exact HR|rewrite Hi0; exact Hi|exact Hc].
Qed.

(** Whether the request offered to switch protocols (RFC 9110 §7.8). *)
Definition offers_upgrade (q : request) : bool := negb (is_nil_list (elems_lower s_upgrade (req_fields q))).

Theorem server_exchange_roundtrip rp eof q rs y :
  server_ok q rs = true ->
  exists rs' c, spec_exchange rp eof (offers_upgrade q) (req_method q) (concat (map rser rs) ++ y) = Ok (rs', c) y /\
    Forall2 rsp_sim rs rs'.
Proof.
  unfold server_ok. intros H. rewrite !andb_true_iff in H. destruct H as [[Hs Hall] _].
  assert (Hok : forallb (rser_ok (req_method q)) rs = true).
  { apply forallb_forall. intros r Hr. apply one_ok_rser. eapply forallb_forall in Hall; eauto. }
  assert (Hu : forallb (fun r => offers_upgrade q || negb (rsp_status r =? 101)) rs = true).
  { apply forallb_forall. intros r Hr. eapply forallb_forall in Hall; [|exact Hr].
    unfold one_ok, offers_upgrade in *. rewrite !andb_true_iff in Hall.
    destruct Hall as [[[[[_ _] H101] _] _] _].
    destruct (rsp_status r =? 101); [|apply orb_true_r]. simpl in H101.
    rewrite !andb_true_iff in H101. destruct H101 as [[H1 _] _]. rewrite H1. reflexivity. }
  destruct (exchange_ser rp eof _ (req_method q) rs y Hs Hok Hu) as [c Hc].
  exact (exchange_exec_complete rp _ _ _ _ _ _ _ Hc _ (Nat.lt_succ_diag_r _)).
Qed.

(** ** Consequences of the rules *)

Theorem no_1xx_to_http10 q rs r :
  server_ok q rs = true -> snd (req_version q) = 0 -> In r rs -> is_1xx (rsp_status r) = false.
Proof.
  unfold server_ok. intros H Hv Hin. rewrite !andb_true_iff in H. destruct H as [[_ Hall] _].
  eapply forallb_forall in Hall; [|exact Hin]. unfold one_ok in Hall. rewrite !andb_true_iff in Hall.
  destruct Hall as [[[[[_ H1] _] _] _] _]. rewrite Hv in H1. simpl in H1.
  destruct (is_1xx (rsp_status r)); [discriminate|reflexivity].
Qed.

Theorem switch_only_offered q rs r u :
  server_ok q rs = true -> In r rs -> rsp_status r = 101 ->
  In u (elems_lower s_upgrade (rsp_fields r)) -> mem u (elems_lower s_upgrade (req_fields q)) = true.
Proof.
  unfold server_ok. intros H Hin Hst Hu. rewrite !andb_true_iff in H. destruct H as [[_ Hall] _].
  eapply forallb_forall in Hall; [|exact Hin]. unfold one_ok in Hall. rewrite !andb_true_iff in Hall.
  destruct Hall as [[[[[_ _] H2] _] _] _]. rewrite Hst in H2. simpl in H2.
  rewrite !andb_true_iff in H2. destruct H2 as [_ F]. eapply forallb_forall in F; eauto.
Qed.
