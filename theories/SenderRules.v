(** * Sender rules for connections, request-targets and field generation
      (RFC 9112 §3.2.1, §3.2.2, §9.3, §9.6; RFC 9110 §5.6.1.1, §5.6.4,
      §7.2, §8.6)

    - Persistence on the client side: [client_prep] puts "close" on every
      request of a client without persistent connections (§9.3);
      [client_may_send] is false once either side has ended persistence
      (§9.3, §9.6).
    - Persistence on the server side: [serve] answers the requests of one
      connection in order.  A server without persistent connections, or
      one that decides to close, puts "close" on its final responses
      (§9.3, §9.6), and it processes nothing after a response that carries
      "close" ([serve_nothing_after_close]).
    - Request-target form: [request_target] chooses origin-form for an
      origin server and absolute-form for a proxy (§3.2.1, §3.2.2).
    - Field generation: no empty list elements ([join_list]), quoted-pair
      only where needed ([quote_string], [quote_comment]), Host first
      ([host_first]), no Content-Length on a request without content whose
      method does not anticipate any ([ua_cl]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser.
Import ListNotations.

(** ** "close" *)

Definition s_Connection : bytes := [x43; x6f; x6e; x6e; x65; x63; x74; x69; x6f; x6e].
Definition close_field : field := (s_Connection, s_close).

Definition has_close (fs : list field) : bool := existsb (bytes_eqb s_close) (conn_options fs).

Lemma conn_options_app a b : conn_options (a ++ b) = conn_options a ++ conn_options b.
Proof.
  unfold conn_options, list_elems. rewrite field_values_app, flat_map_app, map_app, filter_app, map_app.
  reflexivity.
Qed.

Lemma has_close_add fs : has_close (fs ++ [close_field]) = true.
Proof.
  unfold has_close. rewrite conn_options_app, existsb_app. apply orb_true_iff. right. reflexivity.
Qed.

Lemma has_close_not_persistent minor fs : has_close fs = true -> persistent minor fs = false.
Proof. unfold persistent, has_close. intros H. rewrite H. reflexivity. Qed.

(** ** Client side (RFC 9112 §9.3, §9.6) *)

Definition req_with_close (q : request) : request :=
  if has_close (req_fields q) then q
  else mkRequest (req_method q) (req_target q) (req_version q) (req_fields q ++ [close_field])
                 (req_body q) (req_trailers q).

(** "A client that does not support persistent connections MUST send the
    "close" connection option in every request message." *)
Definition client_prep (persist : bool) (q : request) : request :=
  if persist then q else req_with_close q.

Theorem client_nonpersistent_close q : has_close (req_fields (client_prep false q)) = true.
Proof.
  unfold client_prep, req_with_close. destruct (has_close (req_fields q)) eqn:E; [exact E|].
  apply has_close_add.
Qed.

Theorem client_prep_persistent q : client_prep true q = q.
Proof. reflexivity. Qed.

(** "A client MAY send additional requests on a persistent connection until
    it sends or receives a "close" connection option or receives an
    HTTP/1.0 response without a "keep-alive" connection option." *)
Definition client_may_send (sent : list request) (got : list response) : bool :=
  forallb (fun q => negb (has_close (req_fields q))) sent &&
  forallb (fun r => persistent (snd (rsp_version r)) (rsp_fields r)) got.

Theorem client_stops_after_sent_close sent got q :
  In q sent -> has_close (req_fields q) = true -> client_may_send sent got = false.
Proof.
  intros Hin Hc. unfold client_may_send.
  destruct (forallb (fun q => negb (has_close (req_fields q))) sent) eqn:F; [|reflexivity].
  eapply forallb_forall in F; [|exact Hin]. rewrite Hc in F. discriminate.
Qed.

(** "A client that receives a "close" connection option MUST cease sending
    requests on that connection." *)
Theorem client_stops_after_received_close sent got r :
  In r got -> has_close (rsp_fields r) = true -> client_may_send sent got = false.
Proof.
  intros Hin Hc. unfold client_may_send.
  destruct (forallb (fun r => persistent (snd (rsp_version r)) (rsp_fields r)) got) eqn:F;
    [|apply andb_false_r].
  eapply forallb_forall in F; [|exact Hin].
  rewrite (has_close_not_persistent _ _ Hc) in F. discriminate.
Qed.

Theorem client_stops_after_http10 sent got r :
  In r got -> snd (rsp_version r) = 0 ->
  existsb (bytes_eqb s_keep_alive) (conn_options (rsp_fields r)) = false ->
  client_may_send sent got = false.
Proof.
  intros Hin Hv Hk. unfold client_may_send.
  destruct (forallb (fun r => persistent (snd (rsp_version r)) (rsp_fields r)) got) eqn:F;
    [|apply andb_false_r].
  eapply forallb_forall in F; [|exact Hin].
  unfold persistent in F. rewrite Hv, Hk in F. simpl in F. rewrite andb_false_r in F. discriminate.
Qed.

(** ** Server side (RFC 9112 §9.3, §9.6) *)

Definition is_1xx_st (st : nat) : bool := (100 <=? st) && (st <? 200).

(** "close" on a final response that does not carry it yet. *)
Definition final_close (r : response) : response :=
  if is_1xx_st (rsp_status r) || has_close (rsp_fields r) then r
  else mkResponse (rsp_version r) (rsp_status r) (rsp_reason r) (rsp_fields r ++ [close_field])
                  (rsp_body r) (rsp_trailers r).

Lemma final_close_final r : is_1xx_st (rsp_status r) = false -> has_close (rsp_fields (final_close r)) = true.
Proof.
  intros H. unfold final_close. rewrite H. simpl.
  destruct (has_close (rsp_fields r)) eqn:E; [exact E|apply has_close_add].
Qed.

Lemma final_close_status r : rsp_status (final_close r) = rsp_status r.
Proof. unfold final_close. destruct (_ || _); reflexivity. Qed.

(** [persist]: the server supports persistent connections; [h]: its
    answer (interim responses, then a final one) to each request; [stop]:
    its own decision to close after a request.  The connection ends after
    a request when the server does not persist, decides to stop, the
    request ends persistence, or the answer already carries "close". *)
Definition ends_here (persist : bool) (h : request -> list response) (stop : request -> bool)
           (q : request) : bool :=
  negb persist || stop q || negb (persistent (snd (req_version q)) (req_fields q)) ||
  existsb (fun r => has_close (rsp_fields r)) (h q).

Fixpoint serve (persist : bool) (h : request -> list response) (stop : request -> bool)
         (qs : list request) : list (list response) :=
  match qs with
  | [] => []
  | q :: qs' =>
      if ends_here persist h stop q then [map final_close (h q)]
      else h q :: serve persist h stop qs'
  end.

(** "A server that does not support persistent connections MUST send the
    "close" connection option in every response message that does not
    have a 1xx (Informational) status code." *)
Theorem serve_nonpersistent_close h stop qs rs r :
  In rs (serve false h stop qs) -> In r rs -> is_1xx_st (rsp_status r) = false ->
  has_close (rsp_fields r) = true.
Proof.
  destruct qs as [|q qs]; simpl; [contradiction|].
  intros [<-|[]] Hr Hf. apply in_map_iff in Hr as (r0 & <- & _).
  apply final_close_final. rewrite final_close_status in Hf. exact Hf.
Qed.

(** "A sender SHOULD send a Connection header field containing the "close"
    connection option when it intends to close a connection"; "The server
    SHOULD send a "close" connection option in its final response on that
    connection." *)
Theorem serve_stop_close persist h stop q qs :
  stop q = true ->
  serve persist h stop (q :: qs) = [map final_close (h q)] /\
  forall r, In r (map final_close (h q)) -> is_1xx_st (rsp_status r) = false ->
    has_close (rsp_fields r) = true.
Proof.
  intros Hs. split.
  - simpl. unfold ends_here. rewrite Hs, orb_true_r. reflexivity.
  - intros r Hr Hf. apply in_map_iff in Hr as (r0 & <- & _).
    apply final_close_final. rewrite final_close_status in Hf. exact Hf.
Qed.

(** "A server that sends a "close" connection option MUST initiate closure
    of the connection [...] after it sends the response containing the
    "close" connection option.  The server MUST NOT process any further
    requests received on that connection." *)
Theorem serve_nothing_after_close persist h stop qs : forall pre rs post,
  serve persist h stop qs = pre ++ rs :: post ->
  existsb (fun r => has_close (rsp_fields r)) rs = true -> post = [].
Proof.
  induction qs as [|q qs IH]; intros pre rs post E Hc; simpl in E.
  - destruct pre; discriminate.
  - destruct (ends_here persist h stop q) eqn:En.
    + destruct pre as [|x pre]; simpl in E; injection E as _ E; [congruence|].
      destruct pre; discriminate.
    + destruct pre as [|x pre]; simpl in E; injection E as E1 E2.
      * subst rs. unfold ends_here in En. rewrite Hc, orb_true_r in En. discriminate.
      * exact (IH pre rs post E2 Hc).
Qed.

Theorem serve_prefix persist h stop qs : length (serve persist h stop qs) <= length qs.
Proof.
  induction qs as [|q qs IH]; simpl; [lia|].
  destruct (ends_here persist h stop q); simpl; lia.
Qed.

(** ** Request-target form (RFC 9112 §3.2.1, §3.2.2, §3.2.4) *)

Definition s_scheme_sep : bytes := [x3a; x2f; x2f].   (* "://" *)

(** The path and query of the target URI: an empty path is sent as "/"
    (§3.2.1: "If the target URI's path component is empty, the client MUST
    send "/" as the path within the origin-form"). *)
Definition path_query (p : bytes) (q : option bytes) : bytes :=
  (if is_nil p then [x2f] else p) ++ match q with Some q' => x3f :: q' | None => [] end.

Definition target_uri (sc a p : bytes) (q : option bytes) : bytes :=
  sc ++ s_scheme_sep ++ a ++ path_query p q.

Inductive dest := ToOrigin | ToProxy.

(** CONNECT always uses authority-form and a server-wide OPTIONS uses "*"
    toward the origin (absolute-form with an empty path toward a proxy,
    §3.2.4); otherwise "When making a request directly to an origin
    server [...] a client MUST send only the absolute path and query
    components of the target URI", and "When making a request to a proxy
    [...] a client MUST send the target URI in absolute-form". *)
Definition request_target (d : dest) (server_wide : bool) (m sc a p : bytes) (q : option bytes) : bytes :=
  if bytes_eqb m s_CONNECT then a
  else if bytes_eqb m s_OPTIONS && server_wide then
    match d with ToOrigin => [x2a] | ToProxy => sc ++ s_scheme_sep ++ a end
  else match d with ToOrigin => path_query p q | ToProxy => target_uri sc a p q end.

Lemma slash_path : matches absolute_path [x2f].
Proof. apply matchb_spec. reflexivity. Qed.

Theorem origin_target_form sw m sc a p q :
  bytes_eqb m s_CONNECT = false -> (bytes_eqb m s_OPTIONS && sw) = false ->
  (p = [] \/ matches absolute_path p) -> (forall q', q = Some q' -> matches query q') ->
  request_target ToOrigin sw m sc a p q = path_query p q /\ matches origin_form (path_query p q).
Proof.
  intros Hc Ho Hp Hq. unfold request_target. rewrite Hc, Ho. split; [reflexivity|].
  unfold path_query, origin_form. apply MSeq.
  - destruct p as [|b p]; [exact slash_path|]. destruct Hp as [Hp|Hp]; [discriminate|exact Hp].
  - destruct q as [q'|].
    + apply MAltL. change (x3f :: q') with ([x3f] ++ q'). apply MSeq; [|exact (Hq q' eq_refl)].
      apply MRange. lia.
    + apply MAltR. apply MEps.
Qed.

Theorem proxy_target_form sw m sc a p q :
  bytes_eqb m s_CONNECT = false -> (bytes_eqb m s_OPTIONS && sw) = false ->
  request_target ToProxy sw m sc a p q = target_uri sc a p q.
Proof. intros Hc Ho. unfold request_target. rewrite Hc, Ho. reflexivity. Qed.

Theorem server_wide_options_target d sc a p q :
  request_target d true s_OPTIONS sc a p q = match d with ToOrigin => [x2a] | ToProxy => sc ++ s_scheme_sep ++ a end.
Proof. reflexivity. Qed.

(** ** No empty list elements (RFC 9110 §5.6.1.1) *)

(** "In any production that uses the list construct, a sender MUST NOT
    generate empty list elements."  A sender joins the non-empty elements
    with ", ". *)
Fixpoint join_list (els : list bytes) : bytes :=
  match els with
  | [] => []
  | [e] => e
  | e :: els' => e ++ [COMMA; SP] ++ join_list els'
  end.

Definition plain_elem (e : bytes) : Prop :=
  e <> [] /\ Forall (fun b => b <> COMMA /\ b <> x22 /\ is_sp_htab b = false) e.

Lemma split_aux_nonnil q e u : split_list_aux q e u <> [].
Proof.
  revert q e. induction u as [|b u IH]; intros q e; simpl; [discriminate|].
  unfold cons_hd. destruct q, e; repeat (destruct (byte_eqb _ _)); try discriminate;
    destruct (split_list_aux _ _ u); discriminate.
Qed.

Lemma split_plain_app e u :
  Forall (fun b => b <> COMMA /\ b <> x22 /\ is_sp_htab b = false) e ->
  split_list_aux false false (e ++ u) =
  match split_list_aux false false u with w :: ws => (e ++ w) :: ws | [] => [e] end.
Proof.
  induction 1 as [|b e [Hc [Hq _]] _ IH]; simpl.
  - destruct (split_list_aux false false u) eqn:E; [exfalso; exact (split_aux_nonnil _ _ _ E)|reflexivity].
  - destruct (byte_eqb b COMMA) eqn:E1; [apply byte_eqb_eq in E1; congruence|].
    destruct (byte_eqb b x22) eqn:E2; [apply byte_eqb_eq in E2; congruence|].
    rewrite IH. destruct (split_list_aux false false u); reflexivity.
Qed.

Lemma split_join els : Forall plain_elem els -> els <> [] ->
  exists rest, split_list (join_list els) = hd [] els :: map (fun e => SP :: e) rest /\ tl els = rest.
Proof.
  unfold split_list. induction 1 as [|e els [Hne He] Hels IH]; [congruence|]. intros _.
  destruct els as [|e2 els].
  - exists []. simpl. split; [|reflexivity].
    rewrite <- (app_nil_r e), split_plain_app by exact He. simpl. rewrite app_nil_r. reflexivity.
  - destruct (IH ltac:(discriminate)) as (rest & E & Et). simpl in Et. subst rest.
    exists (e2 :: els). split; [|reflexivity].
    change (join_list (e :: e2 :: els)) with (e ++ [COMMA; SP] ++ join_list (e2 :: els)).
    set (J := join_list (e2 :: els)) in *.
    rewrite split_plain_app by exact He.
    change (split_list_aux false false ([COMMA; SP] ++ J)) with ([] :: cons_hd SP (split_list_aux false false J)).
    rewrite E. cbn [cons_hd hd map]. rewrite app_nil_r. reflexivity.
Qed.

Lemma ltrim_sp_plain e : plain_elem e -> trim (SP :: e) = e /\ trim e = e.
Proof.
  intros [Hne He].
  assert (Hl : ltrim e = e).
  { destruct e as [|b e]; [congruence|]. inversion He as [|? ? [_ [_ Hb]] _]; subst.
    simpl. rewrite Hb. reflexivity. }
  assert (Hr : rtrim e = e).
  { unfold rtrim. destruct (rev e) as [|b r] eqn:Er.
    { apply (f_equal (@rev _)) in Er. rewrite rev_involutive in Er. simpl in Er. congruence. }
    assert (Hb : is_sp_htab b = false).
    { assert (In b e) by (apply in_rev; rewrite Er; left; reflexivity).
      eapply Forall_forall in He; [|eassumption]. tauto. }
    simpl. rewrite Hb, <- Er, rev_involutive. reflexivity. }
  unfold trim. replace (ltrim (SP :: e)) with (ltrim e) by reflexivity. rewrite Hl, Hr. split; reflexivity.
Qed.

(** What a recipient reads from the joined value is exactly the elements,
    none of them empty. *)
Theorem join_list_elems els : Forall plain_elem els -> els <> [] ->
  list_elems [join_list els] = els /\ Forall (fun e => trim e <> []) (split_list (join_list els)).
Proof.
  intros H Hne. destruct (split_join els H Hne) as (rest & E & Et).
  destruct els as [|e els]; [congruence|]. cbn [tl] in Et. subst rest. cbn [hd] in E.
  inversion H as [|? ? He Hels]; subst.
  assert (Hm : map trim (map (fun e0 => SP :: e0) els) = els).
  { clear - Hels. induction Hels as [|x els Hx _ IH]; [reflexivity|]. cbn [map].
    rewrite (proj1 (ltrim_sp_plain x Hx)), IH. reflexivity. }
  assert (Hf : forall l, Forall plain_elem l -> filter (fun u => negb (is_nil u)) l = l).
  { induction 1 as [|x l [Hx _] _ IH]; [reflexivity|]. cbn [filter].
    destruct x; [congruence|]. cbn [is_nil negb]. rewrite IH. reflexivity. }
  destruct (ltrim_sp_plain e He) as [_ Te].
  unfold list_elems. cbn [flat_map]. rewrite app_nil_r, E. cbn [map]. rewrite Te, Hm. split.
  - exact (Hf _ H).
  - constructor; [rewrite Te; apply He|].
    clear - Hels. induction Hels as [|x els Hx _ IH]; [constructor|]. constructor; [|exact IH].
    rewrite (proj1 (ltrim_sp_plain x Hx)). apply Hx.
Qed.

(** ** quoted-pair only where needed (RFC 9110 §5.6.4) *)

(** "A sender SHOULD NOT generate a quoted-pair in a quoted-string except
    where necessary to quote DQUOTE and backslash octets", and likewise
    in a comment for "(", ")" and backslash. *)
Definition escape_with (special : byte -> bool) (s : bytes) : bytes :=
  flat_map (fun b => if special b then [x5c; b] else [b]) s.

Definition qs_special (b : byte) : bool := byte_eqb b x22 || byte_eqb b x5c.
Definition cm_special (b : byte) : bool := byte_eqb b x28 || byte_eqb b x29 || byte_eqb b x5c.

Definition quote_string (s : bytes) : bytes := x22 :: escape_with qs_special s ++ [x22].
Definition quote_comment (s : bytes) : bytes := x28 :: escape_with cm_special s ++ [x29].

(** Every backslash in [u] starts a quoted-pair whose octet is special. *)
Fixpoint qp_needed (special : byte -> bool) (u : bytes) : bool :=
  match u with
  | b :: r =>
      if byte_eqb b x5c then
        match r with c :: r' => special c && qp_needed special r' | [] => false end
      else qp_needed special r
  | [] => true
  end.

Lemma qp_needed_app special u v :
  qp_needed special u = true -> qp_needed special v = true -> qp_needed special (u ++ v) = true.
Proof.
  intros Hu Hv. remember (length u) as n eqn:En. assert (Hle : length u <= n) by lia. clear En.
  revert u Hle Hu. induction n as [|n IH]; intros u Hle Hu.
  - destruct u; [exact Hv|simpl in Hle; lia].
  - destruct u as [|b0 u]; [exact Hv|]. simpl in Hu, Hle |- *.
    destruct (byte_eqb b0 x5c).
    + destruct u as [|c u]; [discriminate|]. apply andb_true_iff in Hu as [Hc Hu]. simpl.
      rewrite Hc. apply IH; [simpl in Hle; lia|exact Hu].
    + apply IH; [lia|exact Hu].
Qed.

Theorem escape_minimal special s :
  special x5c = true -> qp_needed special (escape_with special s) = true.
Proof.
  intros Hbs. induction s as [|b s IH]; [reflexivity|]. simpl.
  apply qp_needed_app; [|exact IH].
  destruct (special b) eqn:Sb; simpl.
  - rewrite Sb. reflexivity.
  - destruct (byte_eqb b x5c) eqn:E; [apply byte_eqb_eq in E; subst b; congruence|]. reflexivity.
Qed.

Fixpoint unescape (u : bytes) : bytes :=
  match u with
  | b :: t =>
      if byte_eqb b x5c then
        match t with c :: r => c :: unescape r | [] => [b] end
      else b :: unescape t
  | [] => []
  end.

Theorem escape_roundtrip special s :
  special x5c = true -> unescape (escape_with special s) = s.
Proof.
  intros Hbs. induction s as [|b s IH]; [reflexivity|]. simpl.
  destruct (special b) eqn:Sb.
  - simpl. rewrite IH. reflexivity.
  - destruct (byte_eqb b x5c) eqn:E; [apply byte_eqb_eq in E; subst b; congruence|].
    simpl. rewrite E, IH. reflexivity.
Qed.

Corollary quote_string_minimal s : qp_needed qs_special (escape_with qs_special s) = true.
Proof. apply escape_minimal. reflexivity. Qed.

Corollary quote_comment_minimal s : qp_needed cm_special (escape_with cm_special s) = true.
Proof. apply escape_minimal. reflexivity. Qed.

(** ** Host first (RFC 9110 §7.2) *)

(** "A user agent that sends Host SHOULD send it as the first field in the
    header section of a request." *)
Definition is_host_field (f : field) : bool := bytes_eqb (lower (fst f)) s_host.

Definition host_first (fs : list field) : list field :=
  filter is_host_field fs ++ filter (fun f => negb (is_host_field f)) fs.

Theorem host_first_first fs h :
  In h fs -> is_host_field h = true -> exists f rest, host_first fs = f :: rest /\ is_host_field f = true.
Proof.
  intros Hin Hh. unfold host_first.
  destruct (filter is_host_field fs) as [|f rest] eqn:E.
  - assert (In h (filter is_host_field fs)) by (apply filter_In; auto). rewrite E in H. contradiction.
  - exists f, (rest ++ filter (fun f => negb (is_host_field f)) fs). split; [reflexivity|].
    assert (In f (filter is_host_field fs)) by (rewrite E; left; reflexivity).
    apply filter_In in H. tauto.
Qed.

(** Moving Host changes no field's values: the field order matters only
    among lines of the same name (RFC 9110 §5.3). *)
Lemma fv_filter_host fs nm :
  field_values nm (filter is_host_field fs) = if bytes_eqb nm s_host then field_values nm fs else [].
Proof.
  induction fs as [|[n v] fs IH]; [destruct (bytes_eqb nm s_host); reflexivity|].
  unfold is_host_field in *. cbn [filter fst].
  destruct (bytes_eqb (lower n) s_host) eqn:Eh.
  - apply bytes_eqb_eq in Eh. unfold field_values in *. cbn [filter fst map]. rewrite Eh.
    destruct (bytes_eqb s_host nm) eqn:E1; destruct (bytes_eqb nm s_host) eqn:E2; cbn [map];
      rewrite IH; try reflexivity;
      apply bytes_eqb_eq in E1 || apply bytes_eqb_eq in E2; subst;
      rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in *; discriminate.
  - unfold field_values in *. cbn [filter fst map]. rewrite IH.
    destruct (bytes_eqb nm s_host) eqn:E2; [|reflexivity].
    apply bytes_eqb_eq in E2. subst. rewrite Eh. reflexivity.
Qed.

Lemma fv_filter_not_host fs nm :
  field_values nm (filter (fun f => negb (is_host_field f)) fs) =
  if bytes_eqb nm s_host then [] else field_values nm fs.
Proof.
  induction fs as [|[n v] fs IH]; [destruct (bytes_eqb nm s_host); reflexivity|].
  unfold is_host_field in *. cbn [filter fst].
  destruct (bytes_eqb (lower n) s_host) eqn:Eh; cbn [negb].
  - rewrite IH. apply bytes_eqb_eq in Eh. unfold field_values. cbn [filter fst map]. rewrite Eh.
    destruct (bytes_eqb nm s_host) eqn:E2; [reflexivity|].
    destruct (bytes_eqb s_host nm) eqn:E1; [|reflexivity].
    apply bytes_eqb_eq in E1. subst. rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in E2. discriminate.
  - unfold field_values in *. cbn [filter fst].
    destruct (bytes_eqb (lower n) nm) eqn:En; cbn [map]; rewrite IH.
    + destruct (bytes_eqb nm s_host) eqn:E2; [|reflexivity].
      apply bytes_eqb_eq in E2, En. subst. rewrite <- En, (proj2 (bytes_eqb_eq _ _) eq_refl) in Eh. discriminate.
    + reflexivity.
Qed.

Theorem host_first_values fs nm : field_values nm (host_first fs) = field_values nm fs.
Proof.
  unfold host_first. rewrite field_values_app, fv_filter_host, fv_filter_not_host.
  destruct (bytes_eqb nm s_host); [apply app_nil_r|reflexivity].
Qed.

(** ** No Content-Length without content (RFC 9110 §8.6) *)

(** "A user agent SHOULD NOT send a Content-Length header field when the
    request message does not contain content and the method semantics do
    not anticipate such data."  The methods whose semantics anticipate
    content are POST and PUT (RFC 9110 §9.3.3, §9.3.4). *)
Definition s_POST : bytes := [x50; x4f; x53; x54].
Definition s_PUT : bytes := [x50; x55; x54].

Definition anticipates_content (m : bytes) : bool := bytes_eqb m s_POST || bytes_eqb m s_PUT.

Definition ua_cl (m body : bytes) : list field :=
  if is_nil body && negb (anticipates_content m) then []
  else [(s_Content_Length, dec (length body))].

Theorem ua_no_cl_without_content m :
  anticipates_content m = false -> ua_cl m [] = [].
Proof. intros H. unfold ua_cl. rewrite H. reflexivity. Qed.

Theorem ua_cl_matches m body :
  body <> [] \/ anticipates_content m = true ->
  field_values s_content_length (ua_cl m body) = [dec (length body)].
Proof.
  intros H. unfold ua_cl. destruct (is_nil body && negb (anticipates_content m)) eqn:E.
  - exfalso. apply andb_true_iff in E as [E1 E2]. destruct body; [|discriminate].
    destruct H as [H|H]; [congruence|]. rewrite H in E2. discriminate.
  - reflexivity.
Qed.
