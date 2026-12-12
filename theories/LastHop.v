(** * The last hop and the HTTP/1.0 client (RFC 9112 §3.2.4, §9.3)

    - [origin_target m t]: the request-target the last proxy on the chain
      sends to the origin server for an absolute-form [t]: the path and
      query, "/" when the path is empty, and "*" for OPTIONS with an empty
      path and no query (RFC 9112 §3.2.4: "the last proxy on the request
      chain MUST send a request-target of "*" when it forwards the request
      to the indicated origin server").
    - [rfwd_client minor ps m r]: a response forwarded to a client whose
      request had version 1.[minor].  To an HTTP/1.0 client the proxy adds
      "Connection: close" (RFC 9112 §9.3: "A proxy server MUST NOT
      maintain a persistent connection with an HTTP/1.0 client").
      [no_persistence_with_http10]: the client reads the connection as
      closed after that response. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Response H1Ser RSer Proxy.
Import ListNotations.

(** ** The origin-form of an absolute-form target *)

(** What follows the authority of an http(s) target. *)
Fixpoint after_authority (t : bytes) : bytes :=
  match t with
  | [] => []
  | b :: t' => if byte_eqb b x2f || byte_eqb b x3f then t else after_authority t'
  end.

Lemma authority_split t : authority_prefix t ++ after_authority t = t.
Proof.
  induction t as [|b t IH]; [reflexivity|]. simpl.
  destruct (byte_eqb b x2f || byte_eqb b x3f); simpl; [reflexivity|rewrite IH; reflexivity].
Qed.

Definition target_rest (t : bytes) : option bytes :=
  match http_scheme t with
  | Some (s1 :: s2 :: rest) =>
      if byte_eqb s1 x2f && byte_eqb s2 x2f then Some (after_authority rest) else None
  | _ => None
  end.

Definition origin_target (m t : bytes) : bytes :=
  match target_rest t with
  | Some [] => if bytes_eqb m s_OPTIONS then [x2a] else [x2f]
  | Some ((b :: _) as pq) => if byte_eqb b x3f then x2f :: pq else pq
  | None => t
  end.

(** The authority and the path-and-query together make up what follows
    "//" in the target: nothing is lost by the conversion. *)
Lemma target_rest_authority t a pq :
  target_authority t = Some a -> target_rest t = Some pq ->
  exists rest, http_scheme t = Some (x2f :: x2f :: rest) /\ rest = a ++ pq.
Proof.
  unfold target_authority, target_rest. destruct (http_scheme t) as [[|s1 [|s2 rest]]|]; try discriminate.
  destruct (byte_eqb s1 x2f) eqn:E1, (byte_eqb s2 x2f) eqn:E2; simpl; try discriminate.
  intros Ha Hp. injection Ha as <-. injection Hp as <-.
  exists rest. split; [|symmetry; apply authority_split].
  apply byte_eqb_eq in E1, E2. subst. reflexivity.
Qed.

Theorem options_star m t : bytes_eqb m s_OPTIONS = true -> target_rest t = Some [] ->
  origin_target m t = [x2a].
Proof. intros Hm Ht. unfold origin_target. rewrite Ht, Hm. reflexivity. Qed.

Theorem origin_target_slash m t : bytes_eqb m s_OPTIONS = false -> target_rest t = Some [] ->
  origin_target m t = [x2f].
Proof. intros Hm Ht. unfold origin_target. rewrite Ht, Hm. reflexivity. Qed.

(** ** Responses to an HTTP/1.0 client *)

Definition s_Connection : bytes := [x43; x6f; x6e; x6e; x65; x63; x74; x69; x6f; x6e].

Definition rfwd_client (minor : nat) (ps m : bytes) (r : response) : response :=
  let f := rfwd ps m r in
  if minor =? 0 then
    mkResponse (rsp_version f) (rsp_status f) (rsp_reason f)
      (rsp_fields f ++ [(s_Connection, s_close)]) (rsp_body f) (rsp_trailers f)
  else f.

Lemma list_elems_app a b : list_elems (a ++ b) = list_elems a ++ list_elems b.
Proof. unfold list_elems. rewrite flat_map_app, map_app, filter_app. reflexivity. Qed.

Lemma close_not_persistent minor fs : persistent minor (fs ++ [(s_Connection, s_close)]) = false.
Proof.
  unfold persistent, conn_options. rewrite field_values_app, list_elems_app, map_app, existsb_app.
  replace (existsb (bytes_eqb s_close) (map lower (list_elems (field_values s_connection [(s_Connection, s_close)]))))
    with true by reflexivity.
  rewrite orb_true_r. reflexivity.
Qed.

Theorem no_persistence_with_http10 ps m r eof y :
  tunnel m (rsp_status r) = false ->
  rser_ok m (rfwd_client 0 ps m r) = true ->
  Resp rstrict eof m (rser (rfwd_client 0 ps m r) ++ y) (rfwd_client 0 ps m r) y CClose.
Proof.
  intros Ht Hok. pose proof (rser_roundtrip m _ eof y Hok) as H.
  unfold rfwd_client in H at 3 4. cbn [Nat.eqb rsp_status rsp_fields rfwd] in H.
  rewrite Ht, close_not_persistent in H. exact H.
Qed.
