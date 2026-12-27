(** * IV593, IV594: the text that nginx writes for a response

    [ngx_http_header_filter] of nginx 1.31.10, written as a function by
    reading it (IV-O401), for a response with a known length:

      HTTP/1.1 code reason
      Server, Date, Content-Type          [nr_pre]
      Content-Length: decimal
      Last-Modified, Location              [nr_mid]
      Connection: keep-alive or close
      Keep-Alive, Vary, other fields       [nr_post]

    and behind the empty line the content, except in answer to HEAD
    ([r->header_only]).  The length is that of the content: the code takes
    it from [r->headers_out.content_length_n], which the handler has set,
    and compares it with nothing; that the handler passes as many octets is
    in IV-O400.  Which response is made is the handler's choice, [nresp].

    - [nresp_ok]: a final code other than 204 and 304, which have no
      length; a reason that is read back as it is; and in the other places
      no field that would frame the message or speak of the connection;
    - [ngx_reads] (IV594): HAProxy reads such a text as one final response,
      for the method for which nginx wrote it, with the code, the fields
      without Connection, and the content;
    - [ngx_client]: and so does a client that follows RFC 9112, directly.
    No axiom. *)
From Stdlib Require String.
From Stdlib Require Import List Bool NArith Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Response H1Ser RSer HapReqLine HapHeaders.
From FvHttp Require HapReq HapResp HapFull HFReceive.
From IVLife Require Import HapLength HapRelay RespText.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Record nresp := NResp { nr_code : nat; nr_why : bytes; nr_pre : list field; nr_mid : list field; nr_keep : bool; nr_post : list field; nr_body : bytes }.
Definition n_length : bytes := s2b "Content-Length".
Definition n_connection : bytes := s2b "Connection".
Definition ngx_fields (r : nresp) : list field :=
  nr_pre r ++ [(n_length, dec (length (nr_body r)))] ++ nr_mid r ++ [(n_connection, if nr_keep r then s2b "keep-alive" else s2b "close")] ++ nr_post r.
Definition ngx_body (m : bytes) (r : nresp) : bytes := if bytes_eqb m s_HEAD then [] else nr_body r.
Definition ngx_text (m : bytes) (r : nresp) : bytes := resp_text (nr_code r) (nr_why r) (ngx_fields r) (ngx_body m r).

Record nresp_ok (r : nresp) : Prop := mkNrespOk {
  no_code : 200 <= nr_code r < 600; no_some : nr_code r <> 204 /\ nr_code r <> 304; no_why : reason_ok (nr_why r) = true;
  no_pre : forallb plain_field (nr_pre r) = true; no_mid : forallb plain_field (nr_mid r) = true; no_post : forallb plain_field (nr_post r) = true;
  no_len : (N.of_nat (length (nr_body r)) <= ullong_max)%N }.

(** ** The fields as HAProxy takes them *)
Lemma index_app a : forall s s1 o1 b s2 o2, index_all false s a = Some (s1, o1) -> index_all false s1 b = Some (s2, o2) -> index_all false s (a ++ b) = Some (s2, o1 ++ o2).
Proof.
  induction a as [|f a IH]; intros s s1 o1 b s2 o2 E1 E2; cbn [index_all app] in *; [injection E1 as <- <-; exact E2|]. destruct (index false s f) as [[s' o]|]; [|discriminate]. destruct (index_all false s' a) as [[s'' o']|] eqn:E; [|discriminate].
  injection E1 as <- <-. rewrite (IH _ _ _ _ _ _ E E2), app_assoc. reflexivity.
Qed.
Lemma index_plains fs : forall s, forallb plain_field fs = true -> index_all false s fs = Some (s, fs).
Proof.
  induction fs as [|[n v] fs IH]; intros s F; [reflexivity|]. cbn [forallb] in F. apply andb_true_iff in F as [Pf F]. unfold plain_field, HapFull.keep_hap in Pf. cbn [fst] in Pf. rewrite HapReq.has_us_lower, !andb_true_iff, !negb_true_iff in Pf.
  destruct Pf as [[[_ [[[[U C] Co] Up] H]] T] _]. cbn [index_all]. assert (E : index false s (n, v) = Some (s, [(n, v)])).
  { unfold index, ieq. rewrite U, T, C, Co, Up, H, andb_false_r. reflexivity. }
  rewrite E, (IH s F). reflexivity.
Qed.
(** What is left of Connection is a flag. *)
Definition kept_fields (r : nresp) : list field := nr_pre r ++ [(n_length, dec (length (nr_body r)))] ++ nr_mid r ++ nr_post r.
Lemma ngx_index r : nresp_ok r -> exists s, index_all false ix0r (ngx_fields r) = Some (s, kept_fields r) /\ ix_te s = false /\ ix_teo s = false /\ ix_clen s = Some (N.of_nat (length (nr_body r))) /\ ix_clo s = negb (nr_keep r).
Proof.
  intros [_ _ _ Pr Mi Po Le]. set (n := length (nr_body r)) in *. set (s1 := set_clen ix0r (N.of_nat n)). set (s2 := fst (conn_parse true s1 (if nr_keep r then s2b "keep-alive" else s2b "close"))). exists s2.
  assert (I1 : index_all false ix0r [(n_length, dec n)] = Some (s1, [(n_length, dec n)])).
  { cbn [index_all]. assert (E : index false ix0r (n_length, dec n) = Some (s1, [(n_length, dec n)])).
    { change (index false ix0r (n_length, dec n)) with (match cl_parse None (dec n) with None => None | Some (cl, w, true) => Some (set_clen ix0r cl, [(n_length, w)]) | Some (cl, w, false) => Some (ix0r, []) end). rewrite (length_read n Le). reflexivity. }
    rewrite E. reflexivity. }
  assert (I2 : index_all false s1 [(n_connection, if nr_keep r then s2b "keep-alive" else s2b "close")] = Some (s2, [])) by (unfold s2; destruct (nr_keep r); reflexivity).
  split; [|unfold s2; destruct (nr_keep r); repeat split; reflexivity].
  unfold ngx_fields, kept_fields. fold n. refine (index_app _ _ _ _ _ _ _ (index_plains _ _ Pr) _). refine (index_app _ _ _ _ _ _ _ I1 _). refine (index_app _ _ _ _ _ _ _ (index_plains _ _ Mi) _). exact (index_app _ _ _ _ _ _ _ I2 (index_plains _ _ Po)).
Qed.
Lemma ngx_fields_ok r : nresp_ok r -> forallb field_ok (ngx_fields r) = true.
Proof.
  intros [_ _ _ Pr Mi Po _]. unfold ngx_fields. pose proof (HFReceive.cl_field_ok (length (nr_body r))) as F. change s_Content_Length with n_length in F.
  assert (G : field_ok (n_connection, if nr_keep r then s2b "keep-alive" else s2b "close") = true) by (destruct (nr_keep r); vm_compute; reflexivity).
  rewrite !forallb_app. cbn [forallb]. rewrite F, G. rewrite (plain_ok _ Pr), (plain_ok _ Mi). exact (plain_ok _ Po).
Qed.

Definition value_of (m : bytes) (r : nresp) : resp := Resp s_HTTP11 (nr_code r) (kept_fields r) (ngx_body m r) [] (negb (nr_keep r)).
Lemma head_find m : match HapReq.find_meth m with HapReq.MHead => true | _ => false end = bytes_eqb m s_HEAD.
Proof. exact (HapResp.is_head_find m). Qed.
Theorem ngx_reads q11 m r rest : nresp_ok r -> bytes_eqb m s_CONNECT = false -> Reads1 q11 m (ngx_text m r) rest (value_of m r).
Proof.
  intros Ok Hm. destruct (ngx_index r Ok) as (s & I & T & To & C & Cl). pose proof (ngx_fields_ok r Ok) as F. destruct Ok as [Co (N4 & N3) Wh _ _ _ _]. unfold value_of. rewrite <- Cl. apply text_hap; try assumption.
  - rewrite HapReq.is_connect_find. exact Hm.
  - unfold no_content. rewrite head_find. replace (nr_code r =? 204) with false by (symmetry; apply Nat.eqb_neq; exact N4). replace (nr_code r =? 304) with false by (symmetry; apply Nat.eqb_neq; exact N3). cbn [orb]. unfold ngx_body. destruct (bytes_eqb m s_HEAD); [reflexivity|exact C].
Qed.
Theorem ngx_client rp eof m r y : nresp_ok r -> bytes_eqb m s_CONNECT = false ->
  exists v c, spec_resp rp eof m (ngx_text m r ++ y) = RAccept v y c /\ rsp_status v = nr_code r /\ rsp_reason v = nr_why r /\ rsp_body v = ngx_body m r.
Proof.
  intros Ok Hm. pose proof (ngx_fields_ok r Ok) as F. destruct Ok as [Co (N4 & N3) Wh Pr Mi Po _]. apply text_client; try assumption.
  - unfold ngx_fields. rewrite !field_values_app, (plain_values _ _ ltac:(right; left; reflexivity) Pr), (plain_values _ _ ltac:(right; left; reflexivity) Mi), (plain_values _ _ ltac:(right; left; reflexivity) Po). reflexivity.
  - apply no_tunnel; [lia|exact Hm].
  - rewrite (no_body_head m (nr_code r) (proj1 Co) N4 N3). unfold ngx_body. destruct (bytes_eqb m s_HEAD); [reflexivity|].
    assert (V : field_values s_content_length (ngx_fields r) = [dec (length (nr_body r))]).
    { unfold ngx_fields. rewrite !field_values_app, (plain_values _ _ ltac:(left; reflexivity) Pr), (plain_values _ _ ltac:(left; reflexivity) Mi), (plain_values _ _ ltac:(left; reflexivity) Po). reflexivity. }
    unfold cl_ok. rewrite V. split; [discriminate|]. destruct (dec_ok (length (nr_body r))) as (M & Va). rewrite Va, Nat.eqb_refl. apply matchb_spec in M. rewrite M. reflexivity.
Qed.
