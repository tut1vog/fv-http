(** * One request as a client sends it (RFC 9112 §3.2, §7.4; RFC 9110 §7.8, §9.3.7, §9.3.8, §10.1.1, §10.1.4)

    [client_ok r] adds to [H1Ser.ser_ok] the client-side obligations that
    concern a single request; the list is at the top of [Client], which
    exports this file and adds what concerns a connection.  It is apart
    from [Client] so that [HFClient] can use it without the stream and
    composition layers. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser Server Proxy.
Import ListNotations.

(** ** One request *)

(** The authority of an absolute-form target of any scheme (RFC 3986
    §3: scheme ":" "//" authority), without userinfo: the Host a client
    sends (RFC 9112 §3.2: "identical to that authority component,
    excluding any userinfo subcomponent and its "@" delimiter"). *)
Definition scheme_char (b : byte) : bool :=
  let n := bnat b in
  ((65 <=? n) && (n <=? 90)) || ((97 <=? n) && (n <=? 122)) || ((48 <=? n) && (n <=? 57))
  || (n =? 43) || (n =? 45) || (n =? 46).

Fixpoint after_at (u acc : bytes) : bytes :=
  match u with [] => rev acc | b :: u' => if byte_eqb b x40 then after_at u' [] else after_at u' (b :: acc) end.

Definition uri_authority (t : bytes) : option bytes :=
  match split_first COLON t with
  | Some (sc, x :: y :: rest) =>
      if negb (is_nil sc) && forallb scheme_char sc && byte_eqb x x2f && byte_eqb y x2f
      then Some (after_at (authority_prefix rest) []) else None
  | _ => None
  end.

Definition s_content_type_c : bytes := [x63;x6f;x6e;x74;x65;x6e;x74;x2d;x74;x79;x70;x65].

(** RFC 9110 §13.1.5: "A client MUST NOT generate an If-Range header
    field in a request that does not contain a Range header field", nor
    one "containing an entity tag that is marked as weak". *)
Definition s_if_range_c : bytes := [x69;x66;x2d;x72;x61;x6e;x67;x65].
Definition s_range_c : bytes := [x72;x61;x6e;x67;x65].

Definition weak_prefix (v : bytes) : bool :=
  match v with b1 :: b2 :: _ => byte_eqb b1 x57 && byte_eqb b2 x2f | _ => false end.

Definition if_range_ok (fs : list field) : bool :=
  is_nil_list (field_values s_if_range_c fs)
  || (negb (is_nil_list (field_values s_range_c fs)) && negb (existsb weak_prefix (field_values s_if_range_c fs))).

Definition client_ok (r : request) : bool :=
  let fs := req_fields r in
  ser_ok r &&
  match uri_authority (req_target r) with
  | Some a => match field_values s_host fs with [h] => bytes_eqb h a | _ => false end
  | None => true
  end &&
  (* compared by coding name, so "chunked;q=0.5" counts too *)
  negb (mem s_chunked (map coding_name (list_elems (field_values s_te_n fs)))) &&
  (is_nil_list (field_values s_te_n fs) || mem s_te_n (conn_options fs)) &&
  (* RFC 9110 §7.8: "A sender of Upgrade MUST also send an "upgrade"
     connection option" *)
  (is_nil_list (field_values s_upgrade fs) || mem s_upgrade (conn_options fs)) &&
  (negb (bytes_eqb (req_method r) s_TRACE) || is_nil (req_body r)) &&
  (negb (mem s_100_continue (elems_lower s_expect fs)) || negb (is_nil (req_body r))) &&
  (* RFC 9110 §9.3.7: OPTIONS with content carries a Content-Type *)
  ((negb (bytes_eqb (req_method r) s_OPTIONS) || is_nil (req_body r)
    || negb (is_nil_list (field_values s_content_type_c fs))) &&
   sender_lists_ok fs && if_range_ok fs).

(** An OPTIONS request with content names its media type. *)
Theorem client_options_content_type r :
  client_ok r = true -> bytes_eqb (req_method r) s_OPTIONS = true -> is_nil (req_body r) = false ->
  field_values s_content_type_c (req_fields r) <> [].
Proof.
  unfold client_ok. intros H Hm Hb. rewrite !andb_true_iff in H. destruct H as [_ [[H _] _]].
  rewrite Hm, Hb in H. cbn in H. destruct (field_values s_content_type_c (req_fields r)); [discriminate|congruence].
Qed.

Theorem client_sender_lists r : client_ok r = true -> sender_lists_ok (req_fields r) = true /\ if_range_ok (req_fields r) = true.
Proof. unfold client_ok. intros H. rewrite !andb_true_iff in H. destruct H as [_ [[_ H1] H2]]. tauto. Qed.

Lemma client_ok_ser r : client_ok r = true -> ser_ok r = true.
Proof. unfold client_ok. intros H. rewrite !andb_true_iff in H. tauto. Qed.

Theorem client_host_is_authority r a :
  client_ok r = true -> uri_authority (req_target r) = Some a ->
  field_values s_host (req_fields r) = [a].
Proof.
  unfold client_ok. intros H E. rewrite E in H. rewrite !andb_true_iff in H.
  destruct H as [[[[[[[_ H] _] _] _] _] _] _].
  destruct (field_values s_host (req_fields r)) as [|h [|]]; try discriminate.
  apply bytes_eqb_eq in H. subst. reflexivity.
Qed.
