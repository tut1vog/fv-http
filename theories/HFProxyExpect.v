(** RFC 9110 §10.1.1, proxy on a persistent H1 connection. Check a
    finite interval starting at recognition of the complete head. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Response HFContext HFOctets HFRequestFields
  HFServerRead HFSeq HFServerConn HFClientConn HFConn HFExpectConn HFRoles
  HFInterleave HFRelayFlow HFPositions.
Import ListNotations.

(** Parsed, valid framing. A chunked message can convey zero data
    octets. A length of zero does not signal content to follow. *)
Definition indicated q :=
  match req_kind (req_method q) (req_fields q) with
  | KChunks => true
  | KCount => existsb (fun v => 0 <? decimal_value v)
                 (cl_elems (field_values s_content_length (req_fields q)))
  | _ => false
  end.

Definition due p a q :=
  k_proxy (srv (down p)) = true /\ s_mode (writer a) = Bodying q /\
  Owed q (indicated q) /\
  exists tail, Head lenient_req (s_in (writer a))
    (req_method q,req_target q,req_version q) (req_fields q) tail.

(** Run suffix retaining the same route, read offsets and content contract. *)
Inductive interval p pos C (a b : point) : point -> point -> Prop :=
| here : interval p pos C a b a b
| dn_step x y z : interval p pos C a b x y ->
    move (down p) x z -> indexed p pos C z y -> interval p pos C a b z y
| up_step x y z : interval p pos C a b x y ->
    move (up p) y z -> records pos (reader y) (reader z) ->
    indexed p pos C x z -> interval p pos C a b x z.

Theorem extends_chain p pos C a b x y :
  chain p pos C a b -> interval p pos C a b x y -> chain p pos C x y.
Proof.
  intros H I. induction I; [exact H|eapply step_down|eapply step_up]; eassumption.
Qed.

(** Only the actual transmitted prefix counts. A queued head, or a
    write belonging to a different pipelined request, cannot pay. *)
Definition sent_head p i y :=
  exists j q n hd rest,
    route p j = i /\ nth_error (c_sent (reader y)) j = Some q /\
    request_at (reader y) j n /\
    skipn n (c_out (reader y)) = hd ++ rest /\ hd <> [] /\
    Head strict hd (req_method q,req_target q,req_version q) (req_fields q) [].

Definition forward_now p a b y :=
  exists j q n hd rest,
    route p j = length (s_log (writer a)) /\
    nth_error (c_sent (reader y)) j = Some q /\ request_at (reader y) j n /\
    length (c_out (reader b)) < n + length hd /\
    skipn n (c_out (reader y)) = hd ++ rest /\ hd <> [] /\
    Head strict hd (req_method q,req_target q,req_version q) (req_fields q) [].

(** Decision interface excludes content, trailers and version. Immediate
    is a scheduling judgment on the interval, not a fixed timeout. This
    case covers the early-final path before completion of the request. *)
Definition basis := bytes -> bytes -> list field -> nat -> Prop.
Definition final_now (by_head : basis) (immediate : Prop) a x q :=
  immediate /\ s_log (writer a) = s_log (writer x) /\
  s_done (writer x) = length (s_log (writer a)) /\
  exists pre r t, s_pre (writer x) = s_pre (writer a) ++ pre ++ [(r,t)] /\
    200 <= rsp_status r /\ s_left (writer x) = [] /\
    by_head (req_method q) (req_target q) (req_fields q) (rsp_status r).

Definition handled p pos C by_head immediate a b x y q :=
  chain p pos C a b /\ due p a q /\ interval p pos C a b x y /\
  (final_now by_head immediate a x q \/ forward_now p a b y).

Theorem no_local_substitute p pos C d now a b x y q :
  handled p pos C d now a b x y q ->
  (forall r t, In (r,t) (s_pre (writer x)) -> rsp_status r < 200) ->
  sent_head p (length (s_log (writer a))) y.
Proof.
  intros [_ [_ [_ [F|W]]]] R.
  - destruct F as (_ & _ & _ & pre & r & t & E & S & _).
    specialize (R r t). rewrite E in R.
    assert (rsp_status r < 200) by
      (apply R; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
    lia.
  - destruct W as (j & u & n & hd & tail & J & N & A & _ & T).
    exists j,u,n,hd,tail. auto.
Qed.

Theorem transmitted p pos C d now a b x y q :
  handled p pos C d now a b x y q ->
  ~ final_now d now a x q ->
  length (c_out (reader b)) < length (c_out (reader y)).
Proof.
  intros [_ [_ [_ [F|W]]]] D; [contradiction|].
  destruct W as (j & u & n & hd & tail & _ & _ & _ & L & T & P & _).
  apply (f_equal (@length _)) in T. rewrite length_skipn, length_app in T.
  destruct hd; [contradiction|]. cbn [length] in *. lia.
Qed.

Theorem mapped_header p pos C d now a b x y q :
  handled p pos C d now a b x y q -> ~ final_now d now a x q ->
  exists j u n m, route p j = length (s_log (writer a)) /\
    nth_error (c_sent (reader y)) j = Some u /\ request_at (reader y) j n /\
    request_at (reader x) (route p j) m /\ checked C x y (req_span m n).
Proof.
  intros [R [_ [I [F|W]]]] D; [contradiction|].
  destruct W as (j & u & n & hd & tail & J & N & A & _).
  destruct (every_request _ _ _ _ _ _ _ (extends_chain _ _ _ _ _ _ _ R I) N)
    as (m & k & M & K & B).
  rewrite (request_unique _ _ _ _ K A) in B. exists j,u,n,m. auto.
Qed.

(** Optional local 100 under the §10.1.1 permission. Belief is a
    configuration/history fact at generation time, not the actual
    negotiated version. This permission adds no new discharge case. *)
Definition local_continue (believes_old prompt : Prop) (generated : bool) :=
  generated = true -> believes_old /\ prompt.

Theorem both_choices : local_continue True True true /\ local_continue True True false.
Proof. unfold local_continue. intuition. Qed.

Theorem permission_only p pos C d now a b x y q old prompt :
  local_continue old prompt true ->
  handled p pos C d now a b x y q ->
  (forall r t, In (r,t) (s_pre (writer x)) -> rsp_status r < 200) ->
  old /\ prompt /\ sent_head p (length (s_log (writer a))) y.
Proof.
  intros L H R. destruct (L eq_refl) as [O P].
  exact (conj O (conj P (no_local_substitute _ _ _ _ _ _ _ _ _ _ H R))).
Qed.
