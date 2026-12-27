(** REF-I. A transport supplies disjoint pieces and distinguishes FIN from loss.
    The HF definitions, including their executable dependencies, are the
    only protocol input. No implementation-specific profiles. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Export Bytes Grammar Spec SpRun Exec Sound Complete Main
  Response H1Ser RSer FwdSer Server HFContext HFOctets HFServerRead
  HFClientRead HFIncr HFAssoc HFDuplex HFPersist HFSeq HFClientConn.
Import ListNotations.

(** The receiver takes every liberty RFC 9112 leaves it but one: a folded
    header line is refused with 400, which §5.2 allows, not unfolded. *)
Definition reader : Profile :=
  mkProfile true true true true true true false true true true true true
            true true true true true true true true true true false true.

Definition receive_q e ys :=
  closed reader e (fold_left (feed reader) ys (Kept [])).
Definition receive_r m e ys :=
  cclosed RoleUA m e (fold_left (cfeed RoleUA m) ys (CKept [])).

Theorem receive_q_sound e ys :
  ServerSays no_limits Should e (concat ys) (receive_q e ys).
Proof. unfold receive_q. rewrite feed_once. apply server_says_ok; reflexivity. Qed.
Theorem receive_r_sound m e ys :
  ClientSays RoleUA e m (concat ys) (receive_r m e ys).
Proof. unfold receive_r. rewrite client_feed_once. apply client_says_ok. Qed.

(** Domains are HF relations, independent of the program's verdict.
    The remainder is exact even when it contains subsequent messages. *)
Theorem receive_q_productive e ys q z c :
  Req reader (concat ys) q z c ->
  exists q' c', receive_q e ys = SRead q' z c' /\ req_sim q q'.
Proof.
  intros H. destruct (spec_complete _ _ _ _ _ H) as (a & b & E & R).
  unfold receive_q. rewrite feed_once. unfold server_says. rewrite E. eauto.
Qed.
Theorem receive_r_productive m e ys r z k :
  Resp rlenient (finished e) m (concat ys) r z k ->
  exists r' k', receive_r m e ys = CRead r' z k' /\ rsp_sim r r'.
Proof.
  intros H. destruct (spec_resp_complete _ _ _ _ _ _ _ H) as (a & b & E & R).
  unfold receive_r. rewrite client_feed_once. unfold client_says. rewrite E. eauto.
Qed.

Definition encode_chunks := chunk_enc hex.
Theorem chunks_productive cs tr z : forallb field_ok tr = true ->
  Chunked strict (encode_chunks cs tr ++ z) (concat cs) tr z.
Proof. apply chunk_roundtrip. intros n _. apply hex_ok. Qed.

(** Certify the actual wire image, including dynamically generated chunk
    framing. A residual octet fails the check. *)
Definition check_q (u : bytes) :=
  match exec_fuel strict (S (length u)) u with
  | Ok (q, _) [] => Some q
  | _ => None
  end.
Definition check_r m (w : bytes) :=
  match resp_exec rstrict false (S (length w)) m w with
  | Ok a [] => Some a
  | _ => None
  end.

Lemma checked_q u q : check_q u = Some q -> exists c, ReqOctets strict u q c.
Proof.
  unfold check_q. destruct (exec_fuel _ _ _) as [[a c] z| | |] eqn:E; try discriminate.
  destruct z; try discriminate. intros [= <-]. apply exec_fuel_sound in E.
  apply req_octets in E as (v & -> & H). rewrite app_nil_r. eauto.
Qed.
Lemma checked_r m w r k : check_r m w = Some (r,k) -> RspOctets rstrict m w r k.
Proof.
  unfold check_r. destruct (resp_exec _ _ _ _ _) as [[a b] z| | |] eqn:E; try discriminate.
  destruct z; try discriminate. intros [= <- <-]. apply resp_exec_sound in E.
  apply rsp_octets in E as (v & -> & H). rewrite app_nil_r. exact H.
Qed.

Theorem check_q_productive u q c : ReqOctets strict u q c ->
  exists q', check_q u = Some q' /\ req_sim q q'.
Proof.
  intros [_ H]. specialize (H []). rewrite app_nil_r in H.
  destruct (spec_complete _ _ _ _ _ H) as (a & b & E & R).
  unfold spec in E. unfold check_q. destruct (exec_fuel _ _ _) as [[? ?] ?| | |];
    try discriminate. injection E as -> -> ->. eauto.
Qed.
Theorem check_r_productive m w r k : RspOctets rstrict m w r k ->
  exists r' k', check_r m w = Some (r',k') /\ rsp_sim r r'.
Proof.
  intros H. destruct (H false) as [_ A]. specialize (A []). rewrite app_nil_r in A.
  destruct (spec_resp_complete _ _ _ _ _ _ _ A) as (a & b & E & R).
  unfold spec_resp in E. unfold check_r. destruct (resp_exec _ _ _ _ _) as [[? ?] ?| | |];
    try discriminate. injection E as -> -> ->. eauto.
Qed.

Definition close_fields (cl : bool) : list field :=
  if cl then [(s_connection,s_close)] else [].
Definition frame_fields (chunks : bool) (body : bytes) :=
  if chunks then [(s_transfer_encoding,s_chunked)] else [(s_content_length,dec (length body))].
Definition payload (chunks : bool) body tr :=
  if chunks then encode_chunks [body] tr else body.
Definition make_request m target host extra chunks body tr :=
  ser (mkRequest m target (1,1) ((s_host,host) :: extra ++ frame_fields chunks body)
       (payload chunks body tr) []).

Theorem fixed_request_productive m t h fs b :
  let q := mkRequest m t (1,1) ((s_host,h) :: fs ++ frame_fields false b) b [] in
  ser_ok q = true ->
  exists q', check_q (make_request m t h fs false b []) = Some q' /\ req_sim q q'.
Proof.
  intros q H. apply (check_q_productive _ q (negb (persistent 1 (req_fields q)))).
  pose proof (ser_roundtrip q [] H) as A. apply req_octets in A as (v & E & U).
  rewrite !app_nil_r in E. subst v. exact U.
Qed.
