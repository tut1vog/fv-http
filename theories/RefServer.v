From Stdlib Require Import List Bool Arith Lia Strings.String.
From FvHttp Require Export RefCore HFServerConn RefPolicy.
From FvHttp Require Import HFReceive HFProcessing.
Import ListNotations.
Local Abbreviation B := list_byte_of_string.
Local Abbreviation length := List.length.

Definition echo cl b := mkResponse (1,1) 200 []
  ((s_Content_Length,dec (length b)) :: close_fields cl) b [].
Definition empty_ok cl := mkResponse (1,1) 200 [] (close_fields cl) [] [].
Definition upgrade := mkResponse (1,1) 101 []
  [(s_connection,s_upgrade);(s_upgrade,B "ref")] [] [].
(** Not for a request that says "close": the answer has to say so as well
    (RFC 9112 §9.6), and a connection that goes on as another protocol
    does not close. *)
Definition can_upgrade q :=
  negb (says_close (req_fields q)) &&
  (1 <=? snd (req_version q)) && negb (expects_continue q) &&
  mem s_upgrade (conn_options (req_fields q)) &&
  mem (B "ref") (protos (req_fields q)) && offers_upgrade q.
Definition echo_body q :=
  if bytes_eqb (req_method q) Conditional.s_GET then B "REF" else
  match req_body q with [] => B "REF" | b => b end.
Definition chunk_fields cl :=
  (s_transfer_encoding,s_chunked) :: (B "trailer",B "x-ref") :: close_fields cl.
Definition trailers := [(B "x-ref",B "done")].
Definition chunk_message cl b := mkResponse (1,1) 200 [] (chunk_fields cl) b trailers.
Definition chunk_text cl b := oser hex s_HTTP11 200 [] (chunk_fields cl) (OChunk [b] trailers) b.
Definition keep cl := if cl : bool then CClose else CKeep.
Definition plain cl b := (echo cl b, rser (echo cl b), keep cl).
Definition problem_fields p :=
  match p with
  | NotModified => []
  | Disallowed => [(s_allow,B "GET,HEAD,POST"); (s_Content_Length,dec 3)]
  | Unsupported => [(B "accept-encoding", B "identity"); (s_Content_Length,dec 3)]
  | _ => [(s_Content_Length,dec 3)] end.
Definition problem_reply m cl p :=
  mkResponse (1,1) (code p) [] (problem_fields p ++ close_fields cl)
    (if no_body m (code p) then [] else st_bytes (code p)) [].
(** The answer to CONNECT says "close" when the request did (RFC 9112
    §9.6); the tunnel that follows is not HTTP. *)
Definition connected q := let r := empty_ok (says_close (req_fields q)) in (r,rser r,CTunnel).
Definition reply q cl :=
  match policy q with
  | Some p => let r := problem_reply (req_method q) cl p in (r,rser r,keep cl)
  | None =>
  let m := req_method q in
  if bytes_eqb m s_CONNECT then connected q
  else if can_upgrade q then (upgrade,rser upgrade,CTunnel)
  else if bytes_eqb m s_HEAD then (empty_ok cl,rser (empty_ok cl),keep cl)
  else let b := echo_body q in
    if bytes_eqb (req_target q) (B "/chunk") && (1 <=? snd (req_version q)) then
      (chunk_message cl b,chunk_text cl b,keep cl)
    else plain cl b end.

Lemma echo_ok m cl b : bytes_eqb m s_CONNECT = false -> bytes_eqb m s_HEAD = false ->
  rser_ok m (echo cl b) = true.
Proof.
  intros C H. unfold rser_ok, rframe_ok, bodiless, no_body, tunnel, echo.
  cbn [rsp_version rsp_status rsp_reason rsp_fields rsp_body rsp_trailers fst snd forallb].
  rewrite C,H,cl_field_ok. destruct cl; rewrite dec_cl_ok by reflexivity; reflexivity.
Qed.

Definition good q cl r w k :=
  Wrote (req_method q) (offers_upgrade q) [r] w false k /\
  ((k = keep cl /\ says_close (rsp_fields r) = cl) \/
   (k = CTunnel /\ SwitchOk q [r])).

Lemma plain_good q cl b : bytes_eqb (req_method q) s_CONNECT = false ->
  bytes_eqb (req_method q) s_HEAD = false ->
  good q cl (echo cl b) (rser (echo cl b)) (keep cl).
Proof.
  intros C H. split; [|left; destruct cl; split; reflexivity].
  apply W_final; [|reflexivity|discriminate].
  pose proof (octets_of _ _ (echo_ok _ cl b C H)) as A.
  unfold tunnel in A. rewrite C in A. destruct cl; exact A.
Qed.

Lemma upgrade_good q cl : can_upgrade q = true ->
  good q cl upgrade (rser upgrade) CTunnel.
Proof.
  unfold can_upgrade. rewrite !andb_true_iff. intros [[[[[_ V] E] _] P] U].
  apply Nat.leb_le in V. apply negb_true_iff in E.
  split.
  - apply W_final; [|reflexivity|auto].
    assert (O : rser_ok (req_method q) upgrade = true).
    { unfold rser_ok, rframe_ok, bodiless, no_cl, no_body, tunnel, upgrade.
      cbn [rsp_status]. destruct (bytes_eqb _ s_CONNECT), (bytes_eqb _ s_HEAD); reflexivity. }
    pose proof (octets_of _ _ O) as A. unfold tunnel in A.
    destruct (bytes_eqb _ s_CONNECT); exact A.
  - right. split; [reflexivity|]. split.
    + intros r [<-|[]]. split; reflexivity.
    + intros _. split; [exact V|]. split; [discriminate|]. split.
      * intros u [<-|[]]. split; [vm_compute; repeat split; discriminate|].
        unfold mem in P. apply existsb_exists in P as (a & I & A).
        apply bytes_eqb_eq in A. subst a. exists (B "ref"). split; [assumption|split; reflexivity].
      * split; [left; reflexivity|congruence].
Qed.

Lemma chunk_wire m cl b : bytes_eqb m s_CONNECT = false -> bytes_eqb m s_HEAD = false ->
  RspOctets rstrict m (chunk_text cl b) (chunk_message cl b) (keep cl).
Proof.
  intros C H eof. split; [discriminate|]. intros z.
  assert (F : ofr_ok m 200 1 (chunk_fields cl) (OChunk [b] trailers) b eof z).
  { unfold ofr_ok,tunnel,no_body. rewrite C,H. destruct cl; repeat split; apply app_nil_r. }
  destruct (oser_roundtrip hex m s_HTTP11 1 200 [] (chunk_fields cl) (OChunk [b] trailers) b eof z ltac:(intros n _; apply hex_ok)
    (or_introl (conj eq_refl eq_refl)) ltac:(lia) eq_refl eq_refl
    ltac:(destruct cl; reflexivity) F) as (c & R).
  inversion R as [? ? ? ? ? ? ? ? ? ? d ? A _ D _]; subst.
  eapply Rs_intro; [exact A|reflexivity|exact D|].
  inversion D; subst; try discriminate.
  match goal with U : Body _ _ _ _ _ _ _ _ |- _ => inversion U; subst; try discriminate end.
  all: destruct cl; [left; reflexivity|right; split; reflexivity].
Qed.

Lemma allowed_line : field_ok (s_allow,B "GET,HEAD,POST") = true.
Proof.
  unfold field_ok. cbn [fst snd].
  destruct (HFMethod.visible_value (B "GET,HEAD,POST")
    ltac:(repeat constructor)) as [A E].
  rewrite A,E. reflexivity.
Qed.
Lemma problem_lines p cl : forallb field_ok (problem_fields p ++ close_fields cl) = true.
Proof.
  destruct p,cl; cbn [problem_fields close_fields app forallb]; rewrite ?allowed_line; reflexivity.
Qed.
Lemma problem_ok m cl p : rser_ok m (problem_reply m cl p) = true.
Proof.
  unfold problem_reply,rser_ok,rframe_ok,bodiless,no_cl,tunnel,no_body.
  cbn [rsp_fields]. rewrite problem_lines.
  destruct (bytes_eqb m s_CONNECT), (bytes_eqb m s_HEAD), p, cl; vm_compute; reflexivity.
Qed.
Lemma problem_good q cl p :
  let r := problem_reply (req_method q) cl p in good q cl r (rser r) (keep cl).
Proof.
  intros r. split; [|left; destruct cl,p; split; reflexivity].
  apply W_final; [|destruct p; reflexivity|destruct p; discriminate].
  pose proof (octets_of _ _ (problem_ok (req_method q) cl p)) as U.
  unfold tunnel in U. destruct (bytes_eqb _ s_CONNECT),p,cl; exact U.
Qed.

Theorem reply_good q cl r w k : reply q cl = (r,w,k) -> good q cl r w k.
Proof.
  unfold reply. destruct (policy q) as [f|]; [intros [= <- <- <-]; apply problem_good|].
  destruct (bytes_eqb (req_method q) s_CONNECT) eqn:C.
  - intros [= <- <- <-]. split.
    + apply W_final; [|reflexivity|discriminate].
      assert (O : rser_ok (req_method q) (empty_ok (says_close (req_fields q))) = true).
      { unfold rser_ok, rframe_ok, bodiless, no_cl, no_body, tunnel. rewrite C. destruct (says_close (req_fields q)); reflexivity. }
      pose proof (octets_of _ _ O) as A. unfold tunnel in A. rewrite C in A. destruct (says_close (req_fields q)); exact A.
    + right. split; [reflexivity|]. split; [intros a [<-|[]]; destruct (says_close (req_fields q)); split; reflexivity|discriminate].
  - destruct (can_upgrade q) eqn:U; [intros [= <- <- <-]; now apply upgrade_good|].
    destruct (bytes_eqb (req_method q) s_HEAD) eqn:H.
    + intros [= <- <- <-]. split; [|left; destruct cl; split; reflexivity].
      apply W_final; [|reflexivity|discriminate].
      assert (O : rser_ok (req_method q) (empty_ok cl) = true).
      { unfold rser_ok, rframe_ok, bodiless, no_cl, no_body, tunnel. rewrite C,H. destruct cl; reflexivity. }
      pose proof (octets_of _ _ O) as A. unfold tunnel in A. rewrite C in A. destruct cl; exact A.
    + destruct (bytes_eqb (req_target q) _ && _) ; [|intros [= <- <- <-]; now apply plain_good].
      intros [= <- <- <-]. split; [|left; destruct cl; split; reflexivity].
      apply W_final; [now apply chunk_wire|reflexivity|discriminate].
Qed.

(** Whatever the answer, it says "close" where the request does. *)
Lemma reply_says q cl r w k : reply q cl = (r,w,k) -> says_close (req_fields q) = true -> cl = true -> says_close (rsp_fields r) = true.
Proof.
  unfold reply. intros E S ->. destruct (policy q) as [f|]; [injection E as <- _ _; now destruct f|].
  destruct (bytes_eqb (req_method q) s_CONNECT); [injection E as <- _ _; rewrite S; reflexivity|].
  destruct (can_upgrade q) eqn:U; [unfold can_upgrade in U; rewrite S in U; discriminate U|].
  destruct (bytes_eqb (req_method q) s_HEAD); [injection E as <- _ _; reflexivity|].
  destruct (_ && _); injection E as <- _ _; reflexivity.
Qed.

Inductive decision :=
| ReadMore | Finish | Send (got : option request) (r : response) (wire : bytes) (n : next).
Definition follow cl z k :=
  match k with CTunnel => Switched z | CClose => Stop | CKeep => if cl : bool then Stop else Next z end.
Definition dispatch q z cl :=
  let '(r,w,k) := reply q cl in Send (Some q) r w (follow cl z k).
Definition server e x :=
  match server_says reader e x with
  | SRead q z cl => dispatch q z (connection_close q cl)
  | SRefuse (Some st) => Send None (bare_answer st) (rser (bare_answer st)) Stop
  | SWait => ReadMore
  | _ => Finish
  end.
Definition permitted_step e x d :=
  match d with
  | ReadMore => ServerSays no_limits Should e x SWait
  | Finish => ServerSays no_limits Should e x SEnd
  | Send got r w n => ServerActs no_limits Should e x got [r] w false n /\
      (forall q z, got = Some q -> n = Switched z -> SwitchOk q [r])
  end.

Lemma safer_read e x q z cl : ServerSays no_limits Should e x (SRead q z cl) ->
  ServerSays no_limits Should e x (SRead q z (connection_close q cl)).
Proof.
  intros H. unfold connection_close. destruct (connect_payload q); [|exact H].
  assert (R : Req lenient_req x q z cl) by (inversion H; assumption).
  apply SS_read. inversion R; subst. eapply R_intro; try eassumption; try reflexivity. cbn. discriminate.
Qed.
Theorem server_sound e x : permitted_step e x (server e x).
Proof.
  pose proof (server_says_ok no_limits reader e x eq_refl eq_refl) as H.
  unfold server. destruct (server_says _ _ _) as [q z cl|a| |] eqn:E; try exact H.
  - apply safer_read in H. clear E. remember (connection_close q cl) as c. clear Heqc cl. rename c into cl.
    unfold dispatch. destruct (reply q cl) as [[r w] k] eqn:A.
    destruct (reply_good _ _ _ _ _ A) as [W G]. split.
    + eapply SA_serve; [exact H|exact W|reflexivity|].
      intros _ D. destruct G as [[-> L]|[-> _]]; destruct cl; exact L || discriminate.
    + intros q' z' [= <-] D. destruct G as [[-> _]|[_ S]]; [destruct cl; discriminate|exact S].
  - destruct (says_status _ _ _ _ E) as (st & -> & I).
    destruct (answers_for x) as (m & M). split; [|discriminate].
    eapply SA_refuse; [exact H|exact M|reflexivity|apply bare_wrote; exact I|apply ST_close|reflexivity|intros _ _; reflexivity].
Qed.

Theorem server_progress e x q z c : Req reader x q z c ->
  exists q' cl r w k, req_sim q q' /\ server e x = Send (Some q') r w (follow cl z k) /\
    w <> [] /\ good q' cl r w k.
Proof.
  intros H. destruct (spec_complete _ _ _ _ _ H) as (a & b & E & R).
  unfold server,server_says. rewrite E. unfold dispatch. clear E. remember (connection_close a b) as c1. clear Heqc1 b. rename c1 into b.
  destruct (reply a b) as [[r w] k] eqn:A.
  exists a,b,r,w,k. split; [exact R|]. split; [reflexivity|].
  pose proof (reply_good _ _ _ _ _ A) as G. split; [|exact G].
  destruct G as [W _]. inversion W; subst.
  - match goal with U : RspOctets _ _ _ _ _ |- _ => exact (proj1 (U false)) end.
  - match goal with T : Wrote _ _ [] _ _ _ |- _ => exact (False_rect _ (wrote_some _ _ _ _ _ _ T eq_refl)) end.
Qed.

(** An application may reject /early before consuming the body. *)
Definition preview x :=
  match head_loop lenient_req (S (length x)) x with
  | Ok ((m,t,(1,minor)),fs) _ =>
    let q := mkRequest m t (1,minor) fs [] [] in
    if target_ok lenient_req m t && host_ok minor fs && conn_noctl fs && (1 <=? minor)
    then Some q else None
  | _ => None
  end.
Lemma preview_sound x q : preview x = Some q -> HeadOf x q /\ 1 <= snd (req_version q).
Proof.
  unfold preview. destruct (head_loop _ _ _) as [[[[m t] [maj minor]] fs] z| | |] eqn:A; try discriminate.
  destruct maj as [|[|n]]; try discriminate.
  destruct (_ && _) eqn:T; try discriminate. intros [= <-].
  apply head_loop_sound in A. rewrite !andb_true_iff in T. destruct T as [[[D H] C] V].
  split; [exists z; repeat split; assumption|apply Nat.leb_le; exact V].
Qed.
Definition interim100 := mkResponse (1,1) 100 [] [] [] [].
Definition early413 := mkResponse (1,1) 413 [] [(s_Content_Length,dec 17);(s_connection,s_close)] (B "Content too large") [].
Definition early_upload q :=
  bytes_eqb (req_target q) (B "/early") && bytes_eqb (req_method q) (B "POST").
Definition early_reply x :=
  match preview x with
  | Some q => if bytes_eqb (req_target q) (B "/early") && bytes_eqb (req_method q) (B "POST") then Some (early413,true)
              else if expects_continue q then Some (interim100,false) else None
  | None => None
  end.
Lemma early_sound x r cl : early_reply x = Some (r,cl) ->
  exists q, HeadOf x q /\ 1 <= snd (req_version q) /\
    RspOctets rstrict (req_method q) (rser r) r (keep cl) /\
    says_close (rsp_fields r) = cl /\
    (cl = false -> expects_continue q = true /\ rsp_status r = 100).
Proof.
  unfold early_reply. destruct (preview x) as [q|] eqn:A; try discriminate.
  destruct (preview_sound _ _ A) as [H V].
  destruct (_ && _) eqn:K; [|destruct (expects_continue q) eqn:E; [|discriminate]];
    intros [= <- <-]; exists q.
  all: split; [exact H|split; [exact V|]].
  - split; [|split; [reflexivity|discriminate]].
    assert (O : rser_ok (req_method q) early413 = true).
    { apply andb_true_iff in K as [_ K]. apply bytes_eqb_eq in K. rewrite K. reflexivity. }
    pose proof (octets_of _ _ O) as U. unfold tunnel in U. destruct (bytes_eqb _ s_CONNECT); exact U.
  - split; [|split; [reflexivity|auto]].
    assert (O : rser_ok (req_method q) interim100 = true).
    { unfold rser_ok,rframe_ok,bodiless,no_cl,tunnel,no_body.
      destruct (bytes_eqb _ s_CONNECT), (bytes_eqb _ s_HEAD); reflexivity. }
    pose proof (octets_of _ _ O) as U. unfold tunnel in U. destruct (bytes_eqb _ s_CONNECT); exact U.
Qed.

(** The first record of the local ref protocol fulfils the initiating
    request. CONNECT has no such record before the tunnel bytes. *)
Definition initial_record q :=
  if bytes_eqb (req_method q) s_CONNECT || bytes_eqb (req_method q) s_HEAD
  then [] else echo_body q.
Definition opening e x :=
  match server e x with
  | Send (Some q) _ _ (Switched _) => initial_record q
  | _ => []
  end.
