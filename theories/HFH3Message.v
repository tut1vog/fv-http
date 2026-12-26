(** RFC 9114 §4.1 and RFC 9110 §8.6. The end of the QUIC stream,
    not Content-Length, delimits an ordinary final message. Calculations
    use unbounded naturals; a resource limit is a separate decision. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFH3Fields.
Import ListNotations.

Fixpoint data_octets (pieces : list bytes) :=
  match pieces with
  | [] => 0
  | b :: rest => length b + data_octets rest
  end.

Theorem octets_concat pieces : data_octets pieces = length (concat pieces).
Proof. induction pieces; simpl; [reflexivity|rewrite length_app; congruence]. Qed.

Theorem octets_append a b : data_octets (a ++ b) = data_octets a + data_octets b.
Proof. rewrite !octets_concat, concat_app, length_app. reflexivity. Qed.

Definition decimal (v : bytes) n := matches content_length v /\ decimal_value v = n.
Definition declared vals n :=
  cl_elems vals <> [] /\ Forall (fun v => decimal v n) (cl_elems vals).

(** Permitted successes, including the option of correcting a
    repeated decimal before forwarding. Individual choices below. *)
Definition length_ok (fs : list field) (pieces : list bytes) :=
  field_values s_content_length fs = [] \/
  declared (field_values s_content_length fs) (data_octets pieces).

Definition single vals n := exists v, vals = [v] /\ decimal v n.

Inductive action := Absent | AsSent (n : nat) | Replace (v : bytes) | Reject.
Inductive length_action (vals : list bytes) : action -> Prop :=
| no_length : vals = [] -> length_action vals Absent
| good_length n : single vals n -> length_action vals (AsSent n)
| repeated_length n v :
    declared vals n -> (forall k, ~ single vals k) ->
    decimal v n -> length_action vals (Replace v)
| invalid_length :
    vals <> [] -> (forall k, ~ single vals k) -> length_action vals Reject.

Definition outgoing_length a (vals : list bytes) :=
  match a with
  | Absent => vals = []
  | AsSent n => single vals n
  | Replace v => vals = [v]
  | Reject => False
  end.

Theorem repeated_choice vals n v :
  vals <> [] -> declared vals n -> (forall k, ~ single vals k) ->
  decimal v n ->
  length_action vals Reject /\ length_action vals (Replace v).
Proof. intros V H N D. split; [constructor|eapply repeated_length]; eassumption. Qed.

Theorem corrected_once vals v out :
  length_action vals (Replace v) -> outgoing_length (Replace v) out ->
  exists n, declared vals n /\ single out n.
Proof.
  intros A O. inversion A; subst. eexists; split; [eassumption|].
  exists v. split; [exact O|assumption].
Qed.

Theorem declared_unique vs x y :
  declared vs x -> declared vs y -> x = y.
Proof.
  unfold declared. destruct (cl_elems vs) as [|a l].
  - intros [N _]. contradiction.
  - intros [_ A] [_ B0]. inversion A; inversion B0; subst.
    unfold decimal in *. intuition congruence.
Qed.

Theorem length_exact fs pieces n :
  declared (field_values s_content_length fs) n -> length_ok fs pieces ->
  length (concat pieces) = n.
Proof.
  intros D [E|V].
  - rewrite E in D. destruct D as [N _]. exfalso. apply N. reflexivity.
  - rewrite <- octets_concat. exact (declared_unique _ _ _ V D).
Qed.

Theorem already_too_long fs pieces n :
  declared (field_values s_content_length fs) n -> n < data_octets pieces ->
  forall tail, ~ length_ok fs (pieces ++ tail).
Proof.
  intros H L tail W. pose proof (length_exact _ _ _ H W) as E.
  rewrite <- octets_concat, octets_append in E. lia.
Qed.

(** Sender constraints do not imply that a receiver knows the length
    a GET would have had. No matching against transmitted DATA in HEAD
    or 304. CONNECT data is tunnel traffic. *)
Definition tunnel_reply m st :=
  m = s_CONNECT /\ 200 <= st < 300.
Definition no_content m st :=
  m = s_HEAD \/ 100 <= st < 200 \/ st = 204 \/ st = 304.
Definition forbidden_length m st :=
  100 <= st < 200 \/ st = 204 \/ tunnel_reply m st.
Definition sender_length m st (equivalent_get : nat) fs :=
  let vals := field_values s_content_length fs in
  (forbidden_length m st -> vals = []) /\
  (m = s_HEAD \/ st = 304 -> vals = [] \/ single vals equivalent_get).

Definition response_content m st fs pieces :=
  ~ tunnel_reply m st /\
  ((no_content m st /\ data_octets pieces = 0) \/
   (~ no_content m st /\ length_ok fs pieces)).

Theorem head_metadata fs pieces :
  response_content s_HEAD 200 fs pieces <-> data_octets pieces = 0.
Proof.
  unfold response_content. assert (N : ~ tunnel_reply s_HEAD 200).
  { intros [E _]. discriminate. }
  assert (Z : no_content s_HEAD 200) by (left; reflexivity). tauto.
Qed.

Theorem not_modified m fs pieces :
  response_content m 304 fs pieces <-> data_octets pieces = 0.
Proof.
  unfold response_content. assert (N : ~ tunnel_reply m 304).
  { intros [_ E]. lia. }
  assert (Z : no_content m 304) by (unfold no_content; auto). tauto.
Qed.

Theorem regular_response_length m st fs pieces n :
  ~ no_content m st ->
  declared (field_values s_content_length fs) n ->
  response_content m st fs pieces -> length (concat pieces) = n.
Proof.
  intros N D [_ [[H _]|[_ L]]]; [contradiction|].
  exact (length_exact fs pieces n D L).
Qed.

Definition trailers ext hop (tr : option (list field)) :=
  match tr with
  | None => True
  | Some fs => layout ext hop Trailer fs
  end.

Definition initial_request ext hop other m fs :=
  layout ext hop RequestHead fs /\ request_control other fs m.
Definition initial_response ext hop st fs :=
  layout ext hop ResponseHead fs /\ response_control fs st.
(** CONNECT is defined to have no content. Check its field syntax,
    but do not compare the declared length to tunnel DATA or to zero. *)
Definition request_size m fs pieces :=
  if bytes_eqb m s_CONNECT then
    field_values s_content_length fs = [] \/
    exists n, declared (field_values s_content_length fs) n
  else length_ok fs pieces.
Lemma ordinary_size m fs pieces : m <> s_CONNECT ->
  (request_size m fs pieces <-> length_ok fs pieces).
Proof.
  intros K. unfold request_size. destruct (bytes_eqb m s_CONNECT) eqn:E;
    [now apply bytes_eqb_eq in E|reflexivity].
Qed.
Definition request_message ext hop other m fs pieces tr :=
  initial_request ext hop other m fs /\ trailers ext hop tr /\
  (m = s_CONNECT -> pieces = [] /\ tr = None) /\
  request_size m fs pieces.

Definition interim_message ext hop fs :=
  exists st, initial_response ext hop st fs /\ 100 <= st < 200.
(** RFC 9110 §§15.3.5 and 15.4.5, including an empty trailer section. *)
Definition valid_end st (tr : option (list field)) :=
  st = 204 \/ st = 304 -> tr = None.

Definition final_message ext hop m fs pieces tr :=
  exists st, initial_response ext hop st fs /\ 200 <= st /\
    trailers ext hop tr /\ valid_end st tr /\
    ((tunnel_reply m st /\ tr = None) \/ response_content m st fs pieces).

Theorem no_final_trailer ext hop m fs pieces fields st :
  response_control fs st -> st = 204 \/ st = 304 ->
  ~ final_message ext hop m fs pieces (Some fields).
Proof.
  intros P S (k & [_ H] & _ & _ & V & _).
  rewrite (status_unique _ _ _ H P) in V. specialize (V S). discriminate.
Qed.

Theorem successful_tunnel ext hop fs pieces tr st :
  final_message ext hop s_CONNECT fs pieces tr ->
  response_control fs st -> 200 <= st < 300 -> tr = None.
Proof.
  intros (k & [_ H] & _ & _ & _ & [[_ E]|[N _]]) P S; [exact E|].
  pose proof (status_unique _ _ _ H P) as K. subst k. exfalso. apply N. split; auto.
Qed.

Theorem invalid_trailer ext hop fs tr n v :
  In (n,v) tr -> pseudo n = true ->
  ~ (layout ext hop RequestHead fs /\ trailers ext hop (Some tr)).
Proof.
  intros I P [_ L]. exact (proj1 (pseudo_context _ _ _ _ _ _ L I P) eq_refl).
Qed.

(** Length applies to one complete message, regardless of how many
    frames carried its content. *)
Theorem reframe fs a b :
  concat a = concat b -> length_ok fs a <-> length_ok fs b.
Proof. intros E. unfold length_ok. rewrite !octets_concat, E. tauto. Qed.

(** A sender never uses the receiver's repeated-length repair as an
    encoding rule. §15.3.6 is a restriction on generating a 205. For
    framing, §6.4.1 still places it in the ordinary length-checked case. *)
Definition exact_if_present fs pieces :=
  field_values s_content_length fs = [] \/
    single (field_values s_content_length fs) (data_octets pieces).

Definition generate_response m st equivalent_get fs pieces :=
  sender_length m st equivalent_get fs /\
  (~ tunnel_reply m st -> st = 205 -> data_octets pieces = 0) /\
  (no_content m st -> data_octets pieces = 0) /\
  (~ tunnel_reply m st -> ~ no_content m st -> exact_if_present fs pieces).

Theorem no_length_204 m equivalent_get fs pieces :
  generate_response m 204 equivalent_get fs pieces ->
  field_values s_content_length fs = [].
Proof. intros [[H _] _]. apply H. right; left; reflexivity. Qed.

Theorem no_length_tunnel st equivalent_get fs pieces :
  generate_response s_CONNECT st equivalent_get fs pieces ->
  200 <= st < 300 -> field_values s_content_length fs = [].
Proof. intros [[H _] _] S. apply H. right; right. split; auto. Qed.

Theorem reset_length m equivalent_get fs pieces :
  m <> s_HEAD -> generate_response m 205 equivalent_get fs pieces ->
  field_values s_content_length fs = [] \/
  single (field_values s_content_length fs) 0.
Proof.
  intros N [[D _] [H [_ G]]].
  destruct (bytes_eqb m s_CONNECT) eqn:E.
  - apply bytes_eqb_eq in E. subst m.
    (* Successful CONNECT uses the separate tunnel case. *)
    left. apply D. right; right. split; [reflexivity|lia].
  - assert (T : ~ tunnel_reply m 205).
    { intros [M _]. apply bytes_eqb_eq in M. congruence. }
    assert (R : ~ no_content m 205) by (unfold no_content; intuition lia).
    specialize (G T R). unfold exact_if_present in G. rewrite (H T eq_refl) in G. exact G.
Qed.

Definition generated_request ext hop other m fs pieces tr :=
  request_message ext hop other m fs pieces tr /\
  exact_if_present fs pieces.
Definition generated_final ext hop m equivalent_get fs pieces tr :=
  final_message ext hop m fs pieces tr /\
  forall st, response_control fs st ->
    generate_response m st equivalent_get fs pieces.

Theorem empty_205 m fs pieces :
  ~ no_content m 205 ->
  declared (field_values s_content_length fs) 0 ->
  response_content m 205 fs pieces -> concat pieces = [].
Proof.
  intros N D R. apply length_zero_iff_nil.
  exact (regular_response_length _ _ _ _ _ N D R).
Qed.
