(** HTTP/1.1 request generation. ClientReq characterizes the fixed
    serializer. Reuse its non-serializer conditions with ReqStream. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response Server Proxy H1Ser ClientReq
  FwdSer HFContext HFMethod HFClient HFOctets HFDecode HFSend HFUri HFDuplexEx HFFlowEx.
Import ListNotations String.StringSyntax.

Definition checks (r : request) : bool :=
  let fs := req_fields r in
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

Theorem factor r : client_ok r = true <-> ser_ok r = true /\ checks r = true.
Proof. unfold client_ok,checks. cbv zeta. rewrite !andb_true_iff. tauto. Qed.
Definition duties lv c q :=
  checks q = true /\ ContentOk lv c q /\ TraceOk c q /\ OptionsOk q /\ MaxForwardsOk q.
Theorem fixed lv c q :
  HFClient.ClientReq lv c q <-> ser_ok q = true /\ duties lv c q.
Proof. unfold HFClient.ClientReq,duties. rewrite factor. tauto. Qed.

Definition outgoing lv c knows ahead q w v :=
  req_version q = (1,1) /\ duties lv c q /\
  ReqStream lv knows ahead (req_method q,req_target q,1,req_fields q) w (req_body q) /\
  Ends (req_kind (req_method q) (req_fields q)) (req_fields q) (req_body q) v (req_trailers q).
Theorem delivered lv c knows ahead q w v :
  outgoing lv c knows ahead q w v ->
  exists close, ReqOctets strict (w ++ v) q close.
Proof.
  destruct q as [m t ver fs body tr]. intros [V [_ [[R _] E]]].
  cbn in V. subst ver. exact (req_sent_ends m t 1 fs w body v tr R E).
Qed.
Theorem capable lv c knows ahead q w v :
  outgoing lv c knows ahead q w v ->
  field_values s_transfer_encoding (req_fields q) <> [] ->
  knows = true /\ field_values s_content_length (req_fields q) = [] /\
  last_coding (req_fields q) = s_chunked.
Proof. intros [_ [_ [[_ [O P L _ _]] _]]] T. auto. Qed.

Definition example d := mkRequest (B "POST") (B "/") (1,1) (snd post_head) d [].
Theorem chunked_client c u d :
  Chunks u d ->
  outgoing Should c true false (example d) (lines post ++ u) (chunk_enc hex [] []) /\
  ~HFClient.ClientReq Should c (example d).
Proof.
  intros C. destruct (stream_request u d C) as [F S]. split.
  - split; [reflexivity|]. split.
    + unfold duties. split; [destruct d; vm_compute; reflexivity|].
      split; [intros _ I; vm_compute in I; intuition discriminate|].
      split; [intros E; discriminate|]. split; [intros E; discriminate|left; reflexivity].
    + split; [split; assumption|]. apply EN_chunks. intros y. exact (no_chunks_close [] y eq_refl).
  - rewrite fixed. intros [H _]. destruct d; vm_compute in H; discriminate.
Qed.
Example concrete c :
  outgoing Should c true false (example (B "hello"))
    (lines post ++ lines [B "5";B "hello"]) (chunk_enc hex [] []).
Proof. exact (proj1 (chunked_client c _ _ (proj1 two_ways))). Qed.

From FvHttp Require Import HFExpect HFRequestFields HFProxy.
Definition exchange k c p s knows ahead :=
  PlanOk p /\
  (exists w v, x_all p = w ++ v /\ outgoing (x_lv c) k knows ahead (x_q p) w v) /\
  WaitOk (x_lv c) (x_q p) (x_wt c) /\ XRun c p (xinit c) s.
Theorem plan k lv knows ahead q w v :
  outgoing lv k knows ahead q w v ->
  exists p, PlanOk p /\ x_q p = q /\ x_all p = w ++ v.
Proof.
  intros O. destruct (delivered _ _ _ _ _ _ _ O) as [cl R].
  destruct O as [V [_ [[(hd & u & f & W & N & H & _) _] _]]].
  exists (mkPlan q hd (u ++ v) cl). subst w.
  unfold PlanOk,x_all. cbn. rewrite app_assoc. split; [|auto].
  split; [exact R|]. split; [exact N|]. exists (req_fields q). now rewrite V.
Qed.
Theorem expected k c p s knows ahead :
  exchange k c p s knows ahead -> expects (x_q p) = true ->
  req_body (x_q p) <> [] /\ follows p = true.
Proof.
  intros [Pk [(w & v & _ & _ & [O _] & _) _]] W.
  assert (N : req_body (x_q p) <> []).
  { intros N. unfold checks in O. cbv zeta in O. rewrite !andb_true_iff in O.
    destruct O as [[_ O] _]. unfold expects in W. rewrite W,N in O. discriminate O. }
  exact (conj N (content_follows _ Pk N)).
Qed.
Theorem held k c p s knows ahead :
  exchange k c p s knows ahead -> wt_waits (x_wt c) = true -> BodyBegun p s ->
  (exists r, In r (got s) /\ (is_100 r = true \/ interim (rsp_status r) = false)) \/ c_timed s = true.
Proof. intros [_ [_ [_ R]]]. exact (held_until c p s R). Qed.
