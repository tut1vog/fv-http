(** * What a client sends (RFC 9112 §3.2, §7.4, §9.3, §9.6; RFC 9110 §9.3.8, §10.1.1, §10.1.4)

    [client_ok r] adds to [H1Ser.ser_ok] the client-side obligations that
    concern a single request:

    - Host (RFC 9112 §3.2): when the target has an authority (any
      scheme), Host is exactly that authority without userinfo;
    - TE (RFC 9112 §7.4, RFC 9110 §10.1.4): it never names "chunked", and
      a sender of TE lists "TE" in Connection;
    - Upgrade (RFC 9110 §7.8): a sender of Upgrade lists "upgrade" in
      Connection;
    - TRACE (RFC 9110 §9.3.8): no content;
    - Expect (RFC 9110 §10.1.1): 100-continue only on a request that has
      content;
    - OPTIONS (RFC 9110 §9.3.7): with content, a Content-Type.

    [pipeline_ok rs] is a sequence of such requests on one connection in
    which only the last may end persistence (RFC 9112 §9.3, §9.6: "A
    client that sends a "close" connection option MUST NOT send further
    requests on that connection").  [pipeline_roundtrip]: a server of
    any profile reads the concatenated requests back as exactly [rs], in
    order, and then waits for more ([SWait]) or closes ([SClose]) as the
    last request asked. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Catalogue Ambiguity Stream Response H1Ser RSer Server Proxy.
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

(** ** Persistence does not depend on SP runs *)

Lemma In_SP_lower u : In SP u -> In SP (lower u).
Proof. intros H. unfold lower. change SP with (lower_byte SP). apply in_map. exact H. Qed.

Lemma eqb_lower_sq t u : ~ In SP t -> bytes_eqb t (lower (sq u)) = bytes_eqb t (lower u).
Proof.
  intros Ht. destruct (In_dec byte_eq_dec SP u) as [Hu|Hu].
  - assert (Hs : In SP (sq u)) by (apply In_SP_sq; exact Hu).
    destruct (bytes_eqb t (lower (sq u))) eqn:E1, (bytes_eqb t (lower u)) eqn:E2; try reflexivity.
    + apply bytes_eqb_eq in E1. subst t. exfalso. apply Ht. apply In_SP_lower. exact Hs.
    + apply bytes_eqb_eq in E2. subst t. exfalso. apply Ht. apply In_SP_lower. exact Hu.
  - rewrite (sq_nosp u Hu). reflexivity.
Qed.

Lemma existsb_lower_sq t l l' : ~ In SP t -> map sq l = map sq l' ->
  existsb (bytes_eqb t) (map lower l) = existsb (bytes_eqb t) (map lower l').
Proof.
  intros Ht. revert l'. induction l as [|u l IH]; intros [|u' l'] E; try discriminate; [reflexivity|].
  simpl in E. injection E as Eu El. simpl.
  rewrite <- (eqb_lower_sq t u Ht), <- (eqb_lower_sq t u' Ht), Eu, (IH l' El). reflexivity.
Qed.

Lemma conn_options_sim t fs fs' : ~ In SP t -> fs_sim fs fs' ->
  existsb (bytes_eqb t) (conn_options fs) = existsb (bytes_eqb t) (conn_options fs').
Proof.
  intros Ht H. unfold conn_options. apply existsb_lower_sq; [exact Ht|].
  rewrite <- !list_elems_sq. f_equal. apply field_values_sim. exact H.
Qed.

Lemma not_in_sp t : existsb (fun b => byte_eqb b SP) t = false -> ~ In SP t.
Proof.
  intros H C. assert (existsb (fun b => byte_eqb b SP) t = true) as H'.
  { apply existsb_exists. exists SP. split; [exact C|vm_compute; reflexivity]. }
  congruence.
Qed.

Lemma persistent_sim minor fs fs' : fs_sim fs fs' -> persistent minor fs = persistent minor fs'.
Proof.
  intros H. unfold persistent.
  rewrite (conn_options_sim s_close fs fs'), (conn_options_sim s_keep_alive fs fs'); auto;
    apply not_in_sp; reflexivity.
Qed.

(** ** The close flag of an accepted request *)

Lemma spec_close p x r rest c :
  spec p x = OAccept r rest c ->
  exists x1 forced,
    ReqBody p (req_method r) (snd (req_version r)) (req_fields r) x1 (req_body r) (req_trailers r) rest forced /\
    c = forced || negb (persistent (snd (req_version r)) (req_fields r)).
Proof.
  unfold spec. destruct (exec_fuel p (S (length x)) x) as [[r0 c0] x0| | |] eqn:E;
    intros H; try discriminate H; injection H as <- <- <-.
  unfold exec_fuel in E. destruct (early p (S (length x)) x); [discriminate|]. unfold exec_core in E.
  destruct (head_loop p (S (length x)) x) as [[[[m t] [maj minor]] fs] x1| | |]; try discriminate.
  destruct (negb (maj =? 1)); [discriminate|].
  destruct (negb (target_ok p m t)); [discriminate|].
  destruct (negb (host_ok minor fs)); [discriminate|].
  destruct (negb (conn_noctl fs)); [discriminate|].
  apply res_map_ok in E as [[[b tr] f] [Hb Heq]]. injection Heq as -> ->.
  exists x1, f. split; [|reflexivity]. cbn. eapply req_body_exec_sound. exact Hb.
Qed.

Lemma ReqBody_no_te_forced p m minor fs x b tr x' f :
  field_values s_transfer_encoding fs = [] -> ReqBody p m minor fs x b tr x' f -> f = false.
Proof.
  intros Hte. unfold ReqBody. destruct (bytes_eqb m s_CONNECT); [intros (_ & _ & _ & H); destruct H; congruence|].
  intros H. destruct H; congruence.
Qed.

(** What any server reads from one serialized client request. *)
Lemma ser_read q r y : ser_ok r = true ->
  exists r', spec q (ser r ++ y) = OAccept r' y (negb (persistent 1 (req_fields r))) /\ req_sim r r'.
Proof.
  intros Hok. destruct (ser_all_profiles q r y Hok) as (r' & c & E & Hs).
  exists r'. split; [|exact Hs]. rewrite E. f_equal.
  destruct (spec_close q _ _ _ _ E) as (x1 & forced & Hb & ->).
  destruct Hs as (_ & _ & Hv & Hf & _ & _).
  assert (Hv1 : req_version r = (1, 1)).
  { unfold ser_ok in Hok. rewrite !andb_true_iff in Hok.
    destruct Hok as [[[[[[[[[[_ _] _] Hmaj] Hmin] _] _] _] _] _] _].
    apply Nat.eqb_eq in Hmaj, Hmin. destruct (req_version r); simpl in *; subst; reflexivity. }
  assert (Hte : field_values s_transfer_encoding (req_fields r') = []).
  { unfold ser_ok in Hok. rewrite !andb_true_iff in Hok.
    destruct Hok as [[[[[[[[[[_ _] _] _] _] _] _] Hte] _] _] _]. apply is_nil_list_true in Hte.
    pose proof (field_values_sim s_transfer_encoding _ _ Hf) as V. rewrite Hte in V.
    destruct (field_values s_transfer_encoding (req_fields r')); [reflexivity|discriminate]. }
  rewrite (ReqBody_no_te_forced _ _ _ _ _ _ _ _ _ Hte Hb). rewrite <- Hv, Hv1. simpl.
  rewrite (persistent_sim 1 _ _ Hf). reflexivity.
Qed.

(** ** A pipeline *)

Fixpoint pipeline_ok (rs : list request) : bool :=
  match rs with
  | [] => false
  | [r] => client_ok r
  | r :: rs' => client_ok r && persistent 1 (req_fields r) && pipeline_ok rs'
  end.

Definition last_stop (rs : list request) : stop :=
  match rev rs with
  | r :: _ => if persistent 1 (req_fields r) then SWait else SClose
  | [] => SWait
  end.

Lemma last_stop_cons r l : l <> [] -> last_stop (r :: l) = last_stop l.
Proof.
  intros Hl. unfold last_stop. simpl. destruct (rev l) as [|a t] eqn:E; [|reflexivity].
  apply (f_equal (@rev _)) in E. rewrite rev_involutive in E. contradiction.
Qed.

Lemma ser_nonempty r : ser r <> [].
Proof. unfold ser. destruct (req_method r); discriminate. Qed.

Lemma pipeline_stream q rs : pipeline_ok rs = true -> forall fuel, length rs <= fuel ->
  exists rs', stream_fuel q fuel (concat (map ser rs)) = (rs', last_stop rs) /\ Forall2 req_sim rs rs'.
Proof.
  induction rs as [|r rs IH]; [discriminate|]. intros Hp [|fuel] Hf; [simpl in Hf; lia|].
  destruct rs as [|r2 rs'].
  - cbn [pipeline_ok] in Hp. cbn [map concat]. rewrite app_nil_r.
    destruct (ser_read q r [] (client_ok_ser _ Hp)) as (r' & E & Hs). rewrite app_nil_r in E.
    cbn [stream_fuel]. rewrite E. unfold last_stop. simpl.
    destruct (persistent 1 (req_fields r)); simpl.
    + destruct fuel; simpl.
      * (* the empty remainder: the server waits *)
        exists [r']. split; [reflexivity|]. constructor; [exact Hs|constructor].
      * exists [r']. split; [reflexivity|]. constructor; [exact Hs|constructor].
    + exists [r']. split; [reflexivity|]. constructor; [exact Hs|constructor].
  - change (pipeline_ok (r :: r2 :: rs')) with
      (client_ok r && persistent 1 (req_fields r) && pipeline_ok (r2 :: rs')) in Hp.
    rewrite !andb_true_iff in Hp. destruct Hp as [[Hc Hper] Hp].
    destruct (ser_read q r (concat (map ser (r2 :: rs'))) (client_ok_ser _ Hc)) as (r' & E & Hs).
    rewrite Hper in E. cbn [negb] in E.
    assert (Ex : concat (map ser (r :: r2 :: rs')) = ser r ++ concat (map ser (r2 :: rs'))) by reflexivity.
    rewrite Ex. cbn [stream_fuel]. rewrite E.
    destruct (IH Hp fuel) as (rs'' & Es & Hs'); [simpl in Hf |- *; lia|].
    rewrite Es. exists (r' :: rs''). split.
    + rewrite (last_stop_cons r (r2 :: rs')) by discriminate. reflexivity.
    + constructor; assumption.
Qed.

Theorem pipeline_roundtrip q rs : pipeline_ok rs = true ->
  exists rs', stream q (concat (map ser rs)) = (rs', last_stop rs) /\ Forall2 req_sim rs rs'.
Proof.
  intros Hp. apply pipeline_stream; [exact Hp|].
  assert (forall l : list bytes, Forall (fun u => u <> []) l -> length l <= length (concat l)).
  { induction 1 as [|u l Hu _ IHl]; [simpl; lia|]. simpl. rewrite length_app.
    destruct u; [congruence|simpl; lia]. }
  rewrite <- (length_map ser rs). etransitivity; [apply H|lia].
  apply Forall_forall. intros u Hu. apply in_map_iff in Hu as (r & <- & _). apply ser_nonempty.
Qed.

(** ** What forwarding leaves alone (RFC 9110 §5.3, §7.7) *)

Lemma field_values_single nm n v :
  field_values nm [(n, v)] = if bytes_eqb (lower n) nm then [v] else [].
Proof. unfold field_values. simpl. destruct (bytes_eqb (lower n) nm); reflexivity. Qed.

(** The target, the content, and the values of every end-to-end field
    (in their received order) are forwarded unchanged: "a proxy MUST NOT
    change the order of these field line values when forwarding a
    message", "MUST NOT modify the absolute-path and query parts of the
    received target URI", and no transformation of the content. *)
Theorem fwd_end_to_end ps r nm :
  hop (conn_options (req_fields r)) nm = false -> bytes_eqb (lower s_via) nm = false ->
  req_target (fwd ps r) = req_target r /\ req_body (fwd ps r) = req_body r /\
  field_values nm (req_fields (fwd ps r)) = field_values nm (req_fields r).
Proof.
  intros Hh Hv. split; [reflexivity|]. split; [reflexivity|].
  unfold fwd. cbn [req_fields]. rewrite fwd_fields_split, !field_values_app, field_values_kept_gen, Hh.
  rewrite field_values_single, Hv. destruct (is_nil (req_body r)); [apply app_nil_r|].
  rewrite field_values_single. destruct (bytes_eqb (lower s_Content_Length) nm) eqn:E; [|apply app_nil_r].
  apply bytes_eqb_eq in E. subst nm. unfold hop in Hh.
  assert (Hc : existsb (bytes_eqb (lower s_Content_Length))
            ([s_connection; s_keep_alive_n; s_proxy_connection; s_te_n; s_transfer_encoding; s_upgrade;
              s_content_length] ++ conn_options (req_fields r)) = true).
  { apply existsb_exists. exists s_content_length. split; [apply in_or_app; left; simpl; tauto|reflexivity]. }
  congruence.
Qed.
