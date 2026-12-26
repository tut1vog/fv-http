(** HTTP/2 and HTTP/3 content at a non-transforming intermediary.
    This projection excludes the tunnel phase. The incoming length must
    be absent or interpretable. Repeated values still require an explicit
    forwarding decision, not automatic copying of the input bytes. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Grammar Spec Response HFGiven HFH2Fields
  HFH2Frames HFH2Message HFH3Fields HFH3Message.
Import ListNotations.

Definition interpretable fs :=
  field_values s_content_length fs = [] \/ exists n, Announces fs n.

Theorem same_declaration fs n :
  Announces fs n <-> declared (field_values s_content_length fs) n.
Proof.
  unfold Announces, declared, decimal. rewrite !Forall_forall. firstorder.
Qed.

Theorem same_no_content m st : no_body m st = true <-> no_content m st.
Proof.
  unfold no_body, no_content. rewrite !orb_true_iff, andb_true_iff,
    bytes_eqb_eq, Nat.leb_le, Nat.ltb_lt, !Nat.eqb_eq. tauto.
Qed.

Theorem same_tunnel m st :
  tunnel m st = true <-> tunnel_reply m st \/ st = 101.
Proof.
  unfold tunnel, tunnel_reply. rewrite orb_true_iff, !andb_true_iff, bytes_eqb_eq,
    Nat.leb_le, Nat.ltb_lt, Nat.eqb_eq. tauto.
Qed.

Definition payloads es := flat_map (fun e =>
  match e with Head _ _ => [] | Chunk _ part => [part] end) es.

Theorem payload_bytes es : concat (payloads es) = body es.
Proof.
  induction es as [|[fin x|fin x] es IH]; [reflexivity|exact IH|].
  change (x ++ concat (payloads es) = x ++ body es). now rewrite IH.
Qed.

Theorem check_agrees fs es bs :
  concat bs = body es ->
  (length_ok fs bs <-> interpretable fs /\ check_length fs es).
Proof.
  intros B. unfold length_ok. rewrite octets_concat, B, data_sum, <- same_declaration.
  split.
  - intros [E|A].
    + split; [left; exact E|]. intros n [N _]. rewrite E in N. contradiction.
    + split; [right; eauto|]. intros n H. apply same_declaration in H, A.
      exact (declared_unique _ _ _ H A).
  - intros [[E|[n A]] C]; [left; exact E|right]. rewrite <- (C n A). exact A.
Qed.

Theorem response_agrees m st fs es bs :
  ~ tunnel_reply m st -> concat bs = body es ->
  (response_content m st fs bs <->
   match_content m st fs es /\ (no_body m st = false -> interpretable fs)).
Proof.
  intros T B. unfold response_content, match_content.
  rewrite <- same_no_content, (check_agrees _ _ _ B), octets_concat, B, length_zero_iff_nil.
  destruct (no_body m st); intuition discriminate.
Qed.

(** Re-segmentation is arbitrary. For the request target and field
    layer, the output must independently pass the destination checks. *)
Theorem h2_as_h3 c m fs es ext hop other pieces tr :
  HFH2Message.request c m fs es -> m <> s_CONNECT -> interpretable fs ->
  initial_request ext hop other m fs -> trailers ext hop tr ->
  concat pieces = body es ->
  request_message ext hop other m fs pieces tr.
Proof.
  intros R M I H T B. split; [exact H|]. split; [exact T|]. split; [contradiction|].
  apply (ordinary_size _ _ _ M). apply (check_agrees _ _ _ B). split; [exact I|].
  intros n A. rewrite <- data_sum. symmetry. exact (HFH2Message.request_length _ _ _ _ _ M R A).
Qed.

Theorem h2_reply_as_h3 c m st fs es ext hop pieces tr :
  HFH2Message.response c m st fs es -> 200 <= st ->
  (no_body m st = false -> interpretable fs) ->
  initial_response ext hop st fs -> trailers ext hop tr -> valid_end st tr ->
  concat pieces = body es -> final_message ext hop m fs pieces tr.
Proof.
  intros R L I H T End B. exists st. split; [exact H|]. split; [exact L|].
  split; [exact T|]. split; [exact End|]. right.
  assert (N : ~ tunnel_reply m st).
  { intros X. destruct R as [_ [_ [F _]]]. pose proof (proj2 (same_tunnel m st) (or_introl X)). congruence. }
  apply (response_agrees _ _ _ _ _ N B). split; [|exact I].
  unfold match_content. destruct (no_body m st) eqn:E.
  - exact (no_response_body _ _ _ _ _ R E).
  - intros n A. rewrite <- data_sum. symmetry.
    exact (HFH2Message.response_length _ _ _ _ _ _ R E A).
Qed.

(** One canonical H2 segmentation for the reverse direction. A final
    empty DATA frame is legal even for an empty representation here.
    Main headers may instead bear END_STREAM when no content follows. *)
Fixpoint chunks (bs : list bytes) :=
  match bs with [] => [Chunk true []] | x :: xs => Chunk false x :: chunks xs end.

Lemma chunks_finish c k bs : finish c k (chunks bs).
Proof. induction bs; cbn; constructor; auto. Qed.

Lemma chunks_bytes bs : body (chunks bs) = concat bs.
Proof.
  induction bs as [|x xs IH]; [reflexivity|].
  change (x ++ body (chunks xs) = x ++ concat xs). now rewrite IH.
Qed.

Theorem h3_as_h2 c ext hop other m fs pieces :
  request_message ext hop other m fs pieces None -> m <> s_CONNECT ->
  valid c (Request m) fs ->
  HFH2Message.request c m fs (Head false fs :: chunks pieces).
Proof.
  intros [_ [_ [_ L]]] M H. apply (ordinary_size _ _ _ M) in L. split; [exact H|]. exists false,(chunks pieces).
  split; [reflexivity|]. apply (ordinary_end _ _ _ _ _ M). split; [apply chunks_finish|].
  exact (proj2 (proj1 (check_agrees fs _ _ (eq_sym (chunks_bytes pieces))) L)).
Qed.

Theorem h3_reply_as_h2 c m st fs pieces :
  200 <= st -> valid c (Response st) fs ->
  response_content m st fs pieces ->
  HFH2Message.response c m st fs (Head false fs :: chunks pieces).
Proof.
  intros G V C. pose proof (proj1 C) as N.
  split; [exact V|]. split; [lia|]. split.
  - apply not_true_iff_false. rewrite same_tunnel. intuition lia.
  - exists [],false,(chunks pieces). split; [reflexivity|].
    split; [constructor|]. split; [apply chunks_finish|].
    split.
    { clear. intros _ f fields. induction pieces; cbn; intuition discriminate. }
    exact (proj1 (proj1 (response_agrees _ _ _ _ _ N (eq_sym (chunks_bytes pieces))) C)).
Qed.

(** Recombination for export to HTTP/1.1 or non-HTTP applications. *)
Theorem join_agrees vs : join_pairs vs = cookie_string vs.
Proof.
  reflexivity.
Qed.

Theorem export_agrees fs out :
  cookie_export OtherContext fs out <-> out = non_h2_cookies (field_values cookie_name fs).
Proof.
  unfold cookie_export, non_h2_cookies.
  destruct (field_values cookie_name fs) as [|a [|b vs]]; try reflexivity.
Qed.
