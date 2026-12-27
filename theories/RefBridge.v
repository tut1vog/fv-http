(** Conversion of a single, complete exchange at an origin-form boundary.
    Persistent connection management and multiplexing are the responsibility
    of the endpoints. There is no inference of authority or security from
    the transport version. A secure H1 leg must be explicitly selected. *)
From Stdlib Require Import Strings.String List Bool Arith.
From FvHttp Require Import H2Msg H2Enc H2Resp H3Msg RefCore Abnf.
From FvHttp Require Translate HFResource.
Import ListNotations.
Local Abbreviation B := list_byte_of_string.
Local Abbreviation length := List.length.

(** The comparison excludes hop fields, framing and redundant Host.
    Field order and multiplicity are preserved. Reject unsupported codings,
    nonempty trailers and split Cookie rather than losing information. *)
Definition hop opts n :=
  H2Msg.conn_specific n || existsb (bytes_eqb n) opts ||
  existsb (bytes_eqb n) [s_content_length; s_host; H2Msg.te_name; B "trailer";
    B "proxy-authorization"; B "proxy-authenticate"; B "proxy-authentication-info"].
Definition regular fs :=
  let opts := conn_options fs in
  let lowered := map (fun f => (Bytes.lower (fst f),snd f)) fs in
  filter (fun f => negb (hop opts (fst f))) lowered.
Definition readable fs :=
  match field_values s_transfer_encoding fs with
  | [] => true
  | [v] => bytes_eqb (Bytes.lower v) s_chunked &&
           is_nil_list (field_values s_content_length fs)
  | _ => false end.
Definition simple m := bytes_eqb m (B "GET") || bytes_eqb m (B "POST").
Definition scheme (secure : bool) := if secure then s_https else s_http.

Record query := Query {
  method : bytes; proto : bytes; authority : bytes; path : bytes;
  headers : list field; content : bytes
}.
Record reply := Reply { status : nat; lines : list field; payload : bytes }.

Definition collect m s a t fs body (tr : list field) :=
  if simple m && (bytes_eqb s s_http || bytes_eqb s s_https) &&
     negb (is_nil (HFResource.a_host (HFResource.parse_auth a))) && matchb host_value a && matchb origin_form t &&
     is_nil_list tr && readable fs && (length (field_values cookie_name fs) <=? 1)
  then Some (Query m s a t (regular fs) body) else None.
Definition collect1 secure q :=
  match field_values s_host (req_fields q) with
  | [a] => if Nat.eqb (snd (req_version q)) 1
    then collect (req_method q) (scheme secure) a (req_target q) (req_fields q)
      (req_body q) (req_trailers q)
    else None
  | _ => None end.
Definition collect23 q :=
  match q_authority q with
  | Some a => collect (q_method q) (q_scheme q) a (q_path q) (q_fields q) (q_body q) (q_trailers q)
  | None => None end.
Definition answer_of m c fs body (tr : list field) :=
  if simple m && (200 <=? c) && (c <? 600) &&
     is_nil_list tr && readable fs && negb (H2Resp.no_content m c)
  then Some (Reply c (regular fs) body) else None.
Definition answer1 m r :=
  if Nat.eqb (snd (rsp_version r)) 1 then
    answer_of m (rsp_status r) (rsp_fields r) (rsp_body r) (rsp_trailers r)
  else None.
Definition answer23 m r :=
  match H2Resp.status_code (p_status r) with
  | Some c => answer_of m c (p_fields r) (p_body r) (p_trailers r)
  | None => None end.

Definition parse1 secure x :=
  match check_q x with Some q => collect1 secure q | None => None end.
Definition parse1r m x :=
  match check_r m x with Some (r,_) => answer1 m r | None => None end.

Definition pack1 q := mkRequest (method q) (path q) (1,1)
  ((s_host,authority q) :: (s_content_length,H1Ser.dec (length (content q))) :: headers q)
  (content q) [].
Definition pack1r r := mkResponse (1,1) (status r) []
  ((s_content_length,H1Ser.dec (length (payload r))) :: lines r) (payload r) [].
Definition to1 secure q :=
  if bytes_eqb (proto q) (scheme secure) && ser_ok (pack1 q)
  then Some (ser (pack1 q)) else None.
Definition to1r m r :=
  if rser_ok m (pack1r r) then Some (rser (pack1r r)) else None.

Definition control q := Translate.mkH1Req (method q) (Translate.TgOrigin (path q))
   (Some (authority q)) (headers q).
Definition section q := Translate.translate (proto q) (control q).
Definition emitted q := mkH2Req (method q) (proto q) (Some (authority q))
    (path q) (Translate.regular_section (control q)) (content q) [].
Definition to23 q :=
  if emit_ok (method q) (proto q) (authority q) (path q)
       (Translate.regular_section (control q)) [content q] &&
     h3_authority_ok (emitted q)
  then Some (section q, content q) else None.
Definition to23r m r :=
  let fs := (status_name,st_bytes (status r)) :: lines r in
  match accept_resp mp_strictest m fs [payload r] [] with
  | Some _ => Some (fs,payload r)
  | None => None end.

Lemma parse1_sound secure x q : parse1 secure x = Some q ->
  exists r c, ReqOctets strict x r c /\ req_method r = method q /\
    req_target r = path q /\ field_values s_host (req_fields r) = [authority q] /\
    proto q = scheme secure /\ req_body r = content q /\ regular (req_fields r) = headers q.
Proof.
  unfold parse1. destruct (check_q x) as [r|] eqn:R; [|discriminate].
  destruct (checked_q x r R) as [c C]. unfold collect1,collect.
  destruct (field_values _ _) as [|a [|b bs]] eqn:A; try discriminate.
  destruct (Nat.eqb _ _); [|discriminate]. destruct (_ && _); [|discriminate].
  intros [= <-]. exists r,c. auto 9.
Qed.

Lemma parse1r_sound m x q : parse1r m x = Some q ->
  exists r c, RspOctets rstrict m x r c /\ rsp_status r = status q /\
    rsp_body r = payload q /\ regular (rsp_fields r) = lines q.
Proof.
  unfold parse1r. destruct (check_r m x) as [[r c]|] eqn:R; [|discriminate].
  unfold answer1,answer_of. destruct (Nat.eqb _ _); [|discriminate]. destruct (_ && _); [|discriminate].
  intros [= <-]. exists r,c. split; [exact (checked_r _ _ _ _ R)|auto].
Qed.

Theorem to1_sound secure q x : to1 secure q = Some x ->
  proto q = scheme secure /\ exists c, ReqOctets strict x (pack1 q) c.
Proof.
  unfold to1. destruct (_ && _) eqn:C; [|discriminate]. intros [= <-].
  apply andb_true_iff in C as [S O]. split; [now apply bytes_eqb_eq|].
  exists (negb (persistent 1 (req_fields (pack1 q)))). split.
  - unfold ser. intro E. apply app_eq_nil in E as [_ E]. discriminate.
  - intros z. exact (ser_roundtrip _ _ O).
Qed.

Theorem to1r_sound m r x : to1r m r = Some x ->
  exists c, RspOctets rstrict m x (pack1r r) c.
Proof.
  unfold to1r. destruct (rser_ok _ _) eqn:O; [|discriminate]. intros [= <-].
  eexists. exact (octets_of _ _ O).
Qed.

Theorem to23_sound q fs b : to23 q = Some (fs,b) ->
  Translate.lookup (pname PkAuthority) fs = Some (authority q) /\
  Translate.has_name s_host fs = false /\
  H2Msg.accept mp_strictest fs [b] [] = Some (emitted q) /\
  h3_accept mp_strictest fs [b] [] = Some (emitted q).
Proof.
  unfold to23. destruct (_ && _) eqn:C; [|discriminate]. intros [= <- <-].
  apply andb_true_iff in C as [E A]. split; [apply Translate.translated_authority|].
  split; [apply Translate.translated_has_no_host|].
  pose proof (emitted_request_accepted _ _ _ _ _ _ E) as H.
  cbn [List.concat] in H. rewrite app_nil_r in H.
  change (H2Msg.accept mp_strictest (section q) [content q] [] = Some (emitted q)) in H.
  split; [exact H|]. unfold h3_accept. now rewrite H,A.
Qed.

Theorem to23r_sound m r fs b : to23r m r = Some (fs,b) ->
  b = payload r /\ fs = (status_name,st_bytes (status r)) :: lines r /\
  exists p, accept_resp mp_strictest m fs [b] [] = Some p.
Proof.
  unfold to23r. destruct (accept_resp _ _ _ _ _) eqn:E; [|discriminate].
  intros [= <- <-]. repeat split; eauto.
Qed.

Theorem collect_host m s a t fs b tr q :
  collect m s a t fs b tr = Some q ->
  HFResource.a_host (HFResource.parse_auth (authority q)) <> [].
Proof.
  unfold collect. destruct (_ && _) eqn:E; [|discriminate].
  intros [= <-]. cbn [authority]. rewrite !andb_true_iff in E.
  intros N. rewrite N in E. intuition discriminate.
Qed.

Corollary collect1_host sec r q : collect1 sec r = Some q ->
  HFResource.a_host (HFResource.parse_auth (authority q)) <> [].
Proof.
  unfold collect1. destruct (field_values _ _) as [|a [|d l]]; try discriminate.
  destruct (Nat.eqb _ _); [apply collect_host|discriminate].
Qed.

Corollary collect23_host r q : collect23 r = Some q ->
  HFResource.a_host (HFResource.parse_auth (authority q)) <> [].
Proof.
  unfold collect23. destruct (q_authority _); [apply collect_host|discriminate].
Qed.
