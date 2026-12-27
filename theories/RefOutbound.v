(** Outgoing requests on a fresh cleartext connection. The CLI supplies
    no extension-method registry, no recovery mechanism and no private
    agreement about content on GET, HEAD or DELETE. *)
From Stdlib Require Import Strings.String List Bool Arith Lia.
From FvHttp Require Import Abnf Server Proxy Origin Conditional Range Cache ClientReq SenderRules HFStatus HFMethod HFTarget
  HFProxy HFClient HFUri HFResource HFTargetUri HFSyntax HFAuth HFAccess HFRequestFields
  HFSend HFPipe RefAdequacy RefClient.
Import ListNotations.
Local Abbreviation B := list_byte_of_string.

Definition can_pipeline m := c_idempotent (classify (fun _ => None) m).
Definition may_start k := forallb (fun q => can_pipeline (req_method q)) (c_wait k).
Definition paced_client k ev :=
  match ev with
  | RefClient.Start _ => if may_start k then RefClient.client k ev else k
  | _ => RefClient.client k ev
  end.

Lemma no_start k ev : (forall x, ev <> RefClient.Start x) ->
  c_sent (RefClient.client k ev) = c_sent k.
Proof.
  intros N. unfold RefClient.client. destruct ev; [exfalso; apply (N u); reflexivity|..];
    destruct (c_mode k); try reflexivity; try (destruct (c_end k); try destruct e; reflexivity).
  all: unfold poll; destruct (c_wait k); try reflexivity; destruct (client_says _ _ _ _); reflexivity.
Qed.

Theorem paced_run events :
  PRun ua (fun _ => None) false false cfresh (fold_left paced_client events cfresh).
Proof.
  enough (forall k, PRun ua (fun _ => None) false false cfresh k ->
    PRun ua (fun _ => None) false false cfresh (fold_left paced_client events k))
    by (apply H; constructor).
  induction events as [|ev es IH]; simpl; intros k K; [exact K|]. apply IH.
  assert (D : paced_client k ev = k \/
    (paced_client k ev = RefClient.client k ev /\ (may_start k = true \/
      forall x, ev <> RefClient.Start x))).
  { destruct ev; cbn [paced_client]; try (right; split; [reflexivity|right; discriminate]).
    destruct (may_start k); auto. }
  destruct D as [->|[-> G]]; [exact K|].
  destruct (client_step k ev) as [->|S]; [exact K|].
  eapply PR_step; [exact K|]. split; [exact S|]. intros L.
  destruct G as [G|G]; [|rewrite (no_start k ev G) in L; lia].
  apply idempotent_pace. exact (proj1 (forallb_forall _ _) G).
Qed.

Definition clear_conn := mkIn None false None.
(** The peer is the origin. An absolute target cannot select a proxy. *)
Definition direct_form q :=
  match form_of (req_method q) (req_target q) with FAbsolute => false | _ => true end.
Definition about q u expect :=
  mkAboutClient (fun _ => False) (mkSender false None) NoUri ToOrigin
    (bytes_eqb (req_target q) [x2a]) u clear_conn true
    (fun _ => False) (fun _ => True) (mkWaiting expect false).

Definition target_check q :=
  direct_form q &&
  match target_of clear_conn q with
  | None => false
  | Some u =>
    http_uri_ok false u &&
    if bytes_eqb (req_method q) s_CONNECT then true else
    match u_sch u, host_port u with
    | Some s, Some hp =>
      bytes_eqb (req_target q) (SenderRules.request_target ToOrigin
        (bytes_eqb (req_target q) [x2a] && server_wide (req_method q) u)
        (req_method q) s hp (u_path u) (u_qry u)) &&
      bytes_list_eqb (field_values s_host (req_fields q)) [hp] &&
      match scheme_of s with Some Http => true | _ => false end
    | _, _ => false end
  end.

Lemma target_check_ok q expect : target_check q = true ->
  exists u, target_of clear_conn q = Some u /\ HttpUri false u /\ TargetSaid (about q u expect) q.
Proof.
  unfold target_check. destruct (direct_form q); [cbn [andb]|discriminate].
  destruct (target_of clear_conn q) as [u|] eqn:T; [|discriminate].
  rewrite andb_true_iff. intros [U C]. exists u. split; [reflexivity|].
  apply http_uri_ok_iff in U. split; [exact U|]. unfold TargetSaid.
  destruct (bytes_eqb (req_method q) s_CONNECT) eqn:M; [exact T|].
  destruct (u_sch u) as [s|] eqn:S, (host_port u) as [hp|] eqn:H; try discriminate.
  rewrite !andb_true_iff, bytes_eqb_eq, bytes_list_eqb_eq in C. destruct C as [[A F] D].
  split.
  - constructor; [eauto|exists s,hp; auto|].
    intros E. rewrite E, (proj2 (bytes_eqb_eq _ _) eq_refl) in M. discriminate.
  - cbn [about ac_dest ac_target ac_conn]. intros _ s' P.
    rewrite S in P. injection P as <-. destruct (scheme_of s) as [[]|]; try discriminate; reflexivity.
Qed.

Definition cli_user := mkClient true (fun _ _ => false) (fun _ => false).
Definition option_type m b := bytes_eqb m s_OPTIONS && negb (is_nil b).
Definition extras m b (expect up : bool) :=
  (if expect then [(s_expect,s_100_continue)] else []) ++
  (if up then [(s_connection,s_upgrade);(s_upgrade,B "ref")] else []) ++
  (if option_type m b then [(Origin.s_content_type,B "application/octet-stream")] else []).

(** Use the choice made by ua_cl with the same lower-case field name as
    RefClient.build. The content is fully buffered even with --chunk. *)
Definition cli_frame m b (chunk : bool) :=
  if chunk then [(B "trailer",B "x-ref");(s_transfer_encoding,s_chunked)]
  else if is_nil_list (ua_cl m b) then [] else frame_fields false b.
Definition cli_host m (t h : bytes) := if bytes_eqb m s_CONNECT then t else h.
Definition cli_req m t h b (chunk expect up : bool) :=
  mkRequest m t (1,1)
    ((s_host,cli_host m t h) :: extras m b expect up ++ cli_frame m b chunk) b
    (if chunk then [(B "x-ref",B "done")] else []).
Definition cli_permitted m b chunk expect up :=
  (negb (mem m no_content_methods) || is_nil b) &&
  (negb (bytes_eqb m s_CONNECT) || negb (chunk || expect || up)) &&
  (negb (bytes_eqb m s_TRACE_c) || negb chunk).

Definition same_fields (xs ys : list field) :=
  bytes_list_eqb (map fst xs) (map fst ys) && bytes_list_eqb (map snd xs) (map snd ys).
Lemma same_fields_ok xs ys : same_fields xs ys = true <-> xs = ys.
Proof.
  unfold same_fields. rewrite andb_true_iff, !bytes_list_eqb_eq. split; [|intros ->; auto].
  revert ys. induction xs as [|[a b] xs IH]; intros [|[c d] ys] [A B0]; try discriminate; [reflexivity|].
  cbn in A,B0. injection A as -> A. injection B0 as -> C. now rewrite (IH ys).
Qed.

Definition same_request q r :=
  bytes_eqb (req_method q) (req_method r) && bytes_eqb (req_target q) (req_target r) &&
  Nat.eqb (fst (req_version q)) (fst (req_version r)) &&
  Nat.eqb (snd (req_version q)) (snd (req_version r)) &&
  same_fields (req_fields q) (req_fields r) && bytes_eqb (req_body q) (req_body r) &&
  same_fields (req_trailers q) (req_trailers r).
Lemma same_request_ok q r : same_request q r = true <-> q = r.
Proof.
  unfold same_request. rewrite !andb_true_iff, !bytes_eqb_eq, !Nat.eqb_eq, !same_fields_ok.
  destruct q as [? ? [? ?] ? ? ?], r as [? ? [? ?] ? ? ?]. cbn.
  split; [intros [[[[[[? ?] ?] ?] ?] ?] ?]; subst|intros E; inversion E]; auto 8.
Qed.

Definition build_safe m t h b chunk expect up :=
  let plain := cli_req m t h b false expect up in
  let q := cli_req m t h b chunk expect up in
  if cli_permitted m b chunk expect up && client_ok plain && target_check q then
    let data := payload chunk b (req_trailers q) in
    let u := ser (mkRequest m t (1,1) (req_fields q) data []) in
    match check_q u with
    | Some r => if same_request q r then Some (u,List.length u - List.length data) else None
    | None => None end
  else None.

Theorem absolute_rejected m t h b chunk expect up :
  form_of m t = FAbsolute -> build_safe m t h b chunk expect up = None.
Proof.
  intros E. unfold build_safe,target_check,direct_form.
  cbn [cli_req req_method req_target]. rewrite E, andb_false_r. reflexivity.
Qed.

Lemma plain_policy m t h b chunk expect up :
  cli_permitted m b chunk expect up = true ->
  client_ok (cli_req m t h b false expect up) = true ->
  HFClient.ClientReq Should cli_user (cli_req m t h b false expect up).
Proof.
  intros P O. split; [exact O|]. split.
  - unfold cli_permitted in P. rewrite !andb_true_iff in P.
    intros _ I N. cbn [cli_req req_method] in I. apply mem_In in I.
    rewrite I in P. destruct b; [contradiction|discriminate (proj1 (proj1 P))].
  - split; [intros _ f _; reflexivity|]. split.
    + unfold OptionsOk; cbn [cli_req req_method req_body]. intros E N. subst m.
      exists (B "application/octet-stream"). destruct b; [contradiction|].
      destruct expect,up; split; reflexivity.
    + left. unfold cli_req,extras,cli_frame. destruct expect,up,(option_type m b),
        (is_nil_list (ua_cl m b)); reflexivity.
Qed.

(** Explicit --chunk declares HTTP/1.1 support and overrides only the
    Should preference for a known length. Must still applies. *)
Lemma cli_framing m t h b (chunk : bool) expect up :
  ReqFraming (if chunk then Must else Should) chunk true
    (req_fields (cli_req m t h b chunk expect up)).
Proof.
  set (fs := req_fields _).
  assert (T : field_values s_transfer_encoding fs = if chunk then [s_chunked] else []).
  { unfold fs,cli_req,extras,cli_frame. destruct chunk,expect,up,(option_type m b),
      (is_nil_list (ua_cl m b)); reflexivity. }
  destruct chunk.
  - constructor.
    + unfold fs,cli_req,extras,cli_frame. destruct expect,up,(option_type m b); reflexivity.
    + reflexivity.
    + unfold last_coding. rewrite T. reflexivity.
    + unfold once,codings. rewrite T. apply le_n.
    + intros [].
  - constructor; unfold once,codings; rewrite T; try (intros N; contradiction).
    + apply Nat.le_0_l.
    + intros _ _ E. discriminate E.
Qed.

Lemma cli_post b :
  build_safe (B "POST") (B "/") (B "a") b false false false =
  RefClient.build (B "POST") (B "/") (B "a") b false false false.
Proof.
  pose proof (proj1 (arbitrary_body b)) as O.
  pose proof (checked_fixed _ _ _ _ O) as A.
  set (q := fixed (B "POST") (B "/") (B "a") b) in *.
  assert (F : cli_req (B "POST") (B "/") (B "a") b false false false = q).
  { unfold cli_req,cli_frame,ua_cl. rewrite andb_false_r. reflexivity. }
  assert (C : client_ok q = true).
  { unfold client_ok. rewrite O. reflexivity. }
  unfold build_safe. rewrite F, C.
  change (target_check q) with true.
  change (cli_permitted (B "POST") b false false false) with true.
  change ((match check_q (ser q) with
    | Some r => if same_request q r then Some (ser q, List.length (ser q) - List.length b) else None
    | None => None end) = (RefClient.build (B "POST") (B "/") (B "a") b false false false)).
  rewrite A, (proj2 (same_request_ok q q) eq_refl).
  unfold RefClient.build. cbn [List.app].
  change (make_request (B "POST") (B "/") (B "a") [] false b []) with (ser q).
  rewrite A. change (req_body q) with b. rewrite (proj2 (bytes_eqb_eq b b) eq_refl). reflexivity.
Qed.

Lemma cli_expect (expect : bool) :
  exists es, ExpectSent es (if expect then [s_100_continue] else []).
Proof.
  destruct expect.
  - set (e := mkExpect s_100_continue None []).
    assert (E : Expectation e s_100_continue).
    { split; [apply matchb_spec; reflexivity|split; [reflexivity|split; reflexivity]]. }
    pose proof (S_some COMMA (fun w => exists a, Expectation a w)
      s_100_continue [] [] (ex_intro _ e E) (M_nil _ _)) as R.
    rewrite app_nil_r in R. exists [e]. split.
    + exists [[e]]. split; [reflexivity|]. constructor; [|constructor].
      exists [s_100_continue]. split; [constructor; [exact E|constructor]|exact (send_recv _ _ _ _ R)].
    + split; [constructor; [eauto|constructor]|left; eauto].
  - exists []. split; [exists []; split; constructor|split; [constructor|right; constructor]].
Qed.

Lemma cli_context m t h b chunk expect up u :
  let q := cli_req m t h b chunk expect up in
  WaitOk Should q (ac_waiting (about q u expect)) /\
  (exists es, ExpectSent es (field_values s_expect (req_fields q))) /\
  UserAgentOk Should true (fun _ => False) (fun _ => True) q.
Proof.
  intros q. assert (E : field_values s_expect (req_fields q) =
    if expect then [s_100_continue] else []).
  { unfold q,cli_req,extras,cli_frame. destruct chunk,expect,up,(option_type m b),
      (is_nil_list (ua_cl m b)); reflexivity. }
  rewrite E. split.
  - split; [|reflexivity]. unfold expects,elems_lower. rewrite E.
    cbn [about ac_waiting wt_waits]. intros ->. reflexivity.
  - split; [apply cli_expect|]. split; [left|discriminate].
    unfold q,cli_req,extras,cli_frame. destruct chunk,expect,up,(option_type m b),
      (is_nil_list (ua_cl m b)); reflexivity.
Qed.

(** ClientReq includes H1Ser.ser_ok, whose domain excludes transfer
    codings and trailers. Claim it for the fixed representation, which
    is the actual request whenever chunk = false. The strict octets,
    target, waiting, Expect and framing facts cover both wire forms. *)
Theorem build_safe_ok m t h b chunk expect up w n :
  build_safe m t h b chunk expect up = Some (w,n) ->
  let q := cli_req m t h b chunk expect up in
  check_q w = Some q /\ (exists c, ReqOctets strict w q c) /\
  n = List.length w - List.length (payload chunk b (req_trailers q)) /\
  HFClient.ClientReq Should cli_user (cli_req m t h b false expect up) /\
  ReqFraming (if chunk then Must else Should) chunk true (req_fields q) /\
  exists u, target_of clear_conn q = Some u /\ HttpUri false u /\
    TargetSaid (about q u expect) q /\
    WaitOk Should q (ac_waiting (about q u expect)) /\
    (exists es, ExpectSent es (field_values s_expect (req_fields q))) /\
    UserAgentOk Should true (fun _ => False) (fun _ => True) q.
Proof.
  unfold build_safe. destruct (_ && _) eqn:V; [|discriminate].
  rewrite !andb_true_iff in V. destruct V as [[P O] T].
  destruct (check_q _) as [r|] eqn:A; [|discriminate].
  destruct (same_request _ _) eqn:D; [|discriminate]. apply same_request_ok in D. subst r.
  intros H. injection H as <- <-.
  split; [exact A|]. split; [exact (checked_q _ _ A)|]. split; [reflexivity|].
  split; [exact (plain_policy _ _ _ _ _ _ _ P O)|]. split; [apply cli_framing|].
  destruct (target_check_ok _ expect T) as (u & U & I & S).
  exists u. split; [exact U|]. split; [exact I|]. split; [exact S|].
  apply cli_context.
Qed.

Corollary fixed_context m t h b expect up w n :
  build_safe m t h b false expect up = Some (w,n) ->
  let q := cli_req m t h b false expect up in
  exists u, RequestContext Should cli_user (about q u expect) q.
Proof.
  intros H q. destruct (build_safe_ok _ _ _ _ _ _ _ _ _ H)
    as (_ & _ & _ & C & _ & u & _ & _ & T & W & E & A).
  exists u. constructor; [exact C|exact T|exact E|exact W| | | |exact A|].
  - assert (N : field_values s_from (req_fields q) = []).
    { unfold q,cli_req,extras,cli_frame. destruct expect,up,(option_type m b),
        (is_nil_list (ua_cl m b)); reflexivity. }
    unfold FromOk. rewrite N. split; [left; reflexivity|]. split; [auto|discriminate].
  - assert (N : field_values s_referer (req_fields q) = []).
    { unfold q,cli_req,extras,cli_frame. destruct expect,up,(option_type m b),
        (is_nil_list (ua_cl m b)); reflexivity. }
    rewrite N. apply referer_silent.
  - assert (N : field_values s_te_n (req_fields q) = []).
    { unfold q,cli_req,extras,cli_frame. destruct expect,up,(option_type m b),
        (is_nil_list (ua_cl m b)); reflexivity. }
    rewrite N. exists []. split; [exists []; split; constructor|split; [constructor|right; constructor]].
  - intros pl [->| ->]; left; unfold q,cli_req,extras,cli_frame;
      destruct expect,up,(option_type m b),(is_nil_list (ua_cl m b)); reflexivity.
Qed.
