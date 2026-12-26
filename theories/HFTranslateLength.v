(** RFC 9110 §8.6, RFC 9113 §8.1.1, RFC 9114 §4.1.2.
    Complete ordinary requests at a non-transforming intermediary. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser HFUri HFGiven
  HFH2Fields HFH2Frames HFH2Message HFH3Fields HFH3Message
  HFLengthPolicy HFTranslateContent.
Import ListNotations String.StringSyntax.

Lemma single_declared vals n : single vals n -> declared vals n.
Proof.
  intros [v [-> [M D]]]. unfold declared. rewrite cl_elems_single by exact M.
  split; [discriminate|]. constructor; [split; assumption|constructor].
Qed.

(** None represents refusal to relay. Some [] means a sent request
    without a length. This profile repairs only genuine repetitions.
    A locally generated length can be added to an absent input. *)
Inductive decision (vals : list bytes) (count : nat) : option (list bytes) -> Prop :=
| refuse : decision vals count None
| preserve_absence : vals = [] -> decision vals count (Some [])
| preserve n : single vals n -> decision vals count (Some vals)
| normalize n v : declared vals n -> 2 <= length (cl_elems vals) ->
    decimal v n -> decision vals count (Some [v])
| generate : vals = [] -> decision vals count (Some [dec count]).

Definition relay src dst pieces :=
  decision (length_values src) (data_octets pieces) (Some (length_values dst)).

Lemma repeated_not_single vals :
  2 <= length (cl_elems vals) -> forall k, ~ single vals k.
Proof.
  intros L k [v [E [M _]]]. rewrite E, cl_elems_single in L by assumption.
  cbn in L. lia.
Qed.

Theorem input_syntax src dst pieces :
  relay src dst pieces -> interpretable src.
Proof.
  unfold relay, length_values. intros D. inversion D; subst; try (left; assumption).
  - right. eexists. apply same_declaration, single_declared. eassumption.
  - right. eexists. apply same_declaration. eassumption.
Qed.

(** The count for copied and repaired values follows from the incoming
    length check. It is not a premise on the outgoing fields. *)
Theorem sent_length src dst pieces :
  relay src dst pieces -> length_ok src pieces ->
  exact_if_present dst pieces /\
  (length_values src = [] \/
    forward_value (length_values src) (length_values dst)
      (fun n => n <> data_octets pieces)).
Proof.
  unfold relay, length_values, exact_if_present, length_ok.
  intros D L. inversion D as [|E|n S|n v A R V|E]; subst.
  - auto.
  - assert (C : n = data_octets pieces).
    { destruct L as [E|A].
      - destruct S as [v [F _]]. congruence.
      - exact (declared_unique _ _ _ (single_declared _ _ S) A). }
    subst n. split; [right; assumption|right].
    exists (AsSent (data_octets pieces)). split; [constructor; assumption|].
    split; [assumption|]. intros k K N.
    apply N. eapply declared_unique; apply single_declared; eassumption.
  - assert (C : n = data_octets pieces).
    { destruct L as [E|F].
      - rewrite E in R. inversion R.
      - exact (declared_unique _ _ _ A F). }
    subst n. split.
    + right. exists v. auto.
    + right. eapply repair; [exact A|apply repeated_not_single; exact R|exact V|auto].
  - split; [right; exists (dec (data_octets pieces)); split; [congruence|apply dec_ok]|auto].
Qed.

Lemma exact_received fs pieces : exact_if_present fs pieces -> length_ok fs pieces.
Proof. intros [E|S]; [left; exact E|right; now apply single_declared]. Qed.

Theorem to_h3 c m src es ext hop other dst pieces tr :
  HFH2Message.request c m src es -> m <> s_CONNECT ->
  concat pieces = body es -> relay src dst pieces ->
  initial_request ext hop other m dst -> trailers ext hop tr ->
  generated_request ext hop other m dst pieces tr.
Proof.
  intros R M B D H T.
  assert (L : length_ok src pieces).
  { apply (check_agrees _ _ _ B). split; [exact (input_syntax _ _ _ D)|].
    intros n A. rewrite <- data_sum. symmetry.
    exact (HFH2Message.request_length _ _ _ _ _ M R A). }
  pose proof (proj1 (sent_length _ _ _ D L)) as S.
  split; [|exact S]. split; [exact H|]. split; [exact T|].
  split; [contradiction|]. apply (ordinary_size _ _ _ M). now apply exact_received.
Qed.

Theorem to_h2 c ext hop other m src parts tr dst pieces :
  request_message ext hop other m src parts tr -> m <> s_CONNECT ->
  concat pieces = concat parts -> relay src dst pieces ->
  HFH2Fields.send c (Request m) dst ->
  HFH2Message.request c m dst (Head false dst :: chunks pieces) /\
  (not_sent dst \/ numeric dst (octets (chunks pieces))).
Proof.
  intros [_ [_ [_ L]]] M B D [V _]. apply (ordinary_size _ _ _ M) in L.
  assert (K : length_ok src pieces).
  { unfold length_ok in *. rewrite !octets_concat in *. now rewrite B. }
  pose proof (proj1 (sent_length _ _ _ D K)) as S. split.
  - split; [exact V|]. exists false,(chunks pieces).
    split; [reflexivity|]. apply (ordinary_end _ _ _ _ _ M). split; [apply chunks_finish|].
    exact (proj2 (proj1 (check_agrees dst _ _ (eq_sym (chunks_bytes pieces)))
      (exact_received _ _ S))).
  - rewrite <- data_sum, chunks_bytes, <- octets_concat. exact S.
Qed.

Local Open Scope string_scope.
Definition two_parts := [B "a"; B "b"].
Definition duplicates := [(s_content_length, B "2, 02")].
Definition corrected := [(s_content_length, B "2")].

Example repair_or_refuse :
  decision (length_values duplicates) 2 None /\
  relay duplicates corrected two_parts /\
  length_ok duplicates two_parts /\
  ~ relay duplicates duplicates two_parts.
Proof.
  assert (A : declared (length_values duplicates) 2).
  { split; [discriminate|].
    change (Forall (fun v => decimal v 2) [B "2"; B "02"]).
    repeat (apply Forall_cons; [split; [apply matchb_spec|]; reflexivity|]).
    constructor. }
  assert (R : 2 <= length (cl_elems (length_values duplicates))) by constructor.
  split; [constructor|]. split.
  - change (decision (length_values duplicates) 2 (Some [B "2"])).
    eapply normalize; [exact A|exact R|split; [apply matchb_spec|]; reflexivity].
  - assert (L : length_ok duplicates two_parts) by (right; exact A).
    split; [exact L|]. intros D.
    destruct (proj1 (sent_length _ _ _ D L)) as [E|S]; [discriminate|].
    exact (repeated_not_single _ R _ S).
Qed.

Example compute_when_absent : relay [] corrected two_parts.
Proof.
  change (decision [] 2 (Some [dec 2])). apply generate. reflexivity.
Qed.

Example reject_conflict dst pieces :
  ~ relay [(s_content_length, B "2, 3")] dst pieces.
Proof.
  intros D. destruct (input_syntax _ _ _ D) as [E|[n A]]; [discriminate|].
  apply same_declaration in A as [_ F].
  change (Forall (fun v => decimal v n) [B "2";B "3"]) in F.
  rewrite Forall_forall in F.
  pose proof (proj2 (F (B "2") (or_introl eq_refl))) as X.
  pose proof (proj2 (F (B "3") (or_intror (or_introl eq_refl)))) as Y.
  change (2 = n) in X. change (3 = n) in Y. congruence.
Qed.

(** Ordinary final responses only. No inference about an equivalent
    GET from empty HEAD/304 data, or about tunnel byte counts. *)
Theorem reply_to_h3 c m st src es ext hop dst pieces tr hyp :
  HFH2Message.response c m st src es -> 200 <= st ->
  ~ no_content m st -> (st = 205 -> data_octets pieces = 0) ->
  concat pieces = body es -> relay src dst pieces ->
  initial_response ext hop st dst -> trailers ext hop tr ->
  generated_final ext hop m hyp dst pieces tr.
Proof.
  intros R G N Z B D H T.
  assert (F : no_body m st = false) by
    (apply not_true_iff_false; rewrite same_no_content; exact N).
  assert (U : ~ tunnel_reply m st).
  { intros X. destruct R as [_ [_ [P _]]].
    pose proof (proj2 (same_tunnel _ _) (or_introl X)). congruence. }
  assert (L : length_ok src pieces).
  { apply (check_agrees _ _ _ B). split; [exact (input_syntax _ _ _ D)|].
    intros n A. rewrite <- data_sum. symmetry.
    exact (HFH2Message.response_length _ _ _ _ _ _ R F A). }
  pose proof (proj1 (sent_length _ _ _ D L)) as S. split.
  - exists st. split; [exact H|]. split; [exact G|]. split; [exact T|].
    split; [unfold valid_end, no_content in *; tauto|].
    right. split; [exact U|]. right. split; [exact N|now apply exact_received].
  - intros k K. pose proof (status_unique _ _ _ (proj2 H) K). subst k.
    split; [unfold sender_length, forbidden_length, no_content in *; tauto|].
    tauto.
Qed.

Theorem reply_to_h2 c m st src parts dst pieces hyp :
  200 <= st -> ~ no_content m st ->
  response_content m st src parts -> (st = 205 -> data_octets pieces = 0) ->
  concat pieces = concat parts -> relay src dst pieces ->
  HFH2Fields.send c (Response st) dst ->
  HFH2Message.response c m st dst (Head false dst :: chunks pieces) /\
  send_length m st dst (chunks pieces) hyp /\
  (st = 205 -> body (chunks pieces) = []).
Proof.
  intros G N [U [[X _]|[_ L]]] Z B D [V _]; [contradiction|].
  assert (K : length_ok src pieces).
  { unfold length_ok in *. rewrite !octets_concat in *. now rewrite B. }
  pose proof (proj1 (sent_length _ _ _ D K)) as S. split.
  - apply h3_reply_as_h2; [exact G|exact V|].
    split; [exact U|right]. split; [exact N|now apply exact_received].
  - split.
    + unfold send_length.
      assert (A : ((100 <=? st) && (st <? 200) || (st =? 204) || tunnel m st)%bool = false).
      { apply not_true_iff_false. rewrite !Bool.orb_true_iff, Bool.andb_true_iff,
          Nat.leb_le, Nat.ltb_lt, Nat.eqb_eq, same_tunnel. unfold no_content in N. intuition lia. }
      assert (C : (bytes_eqb m s_HEAD || (st =? 304))%bool = false).
      { apply not_true_iff_false. rewrite Bool.orb_true_iff, bytes_eqb_eq, Nat.eqb_eq.
        unfold no_content in N. tauto. }
      rewrite A,C, <- data_sum, chunks_bytes, <- octets_concat. exact S.
    + intros E. rewrite chunks_bytes. apply length_zero_iff_nil.
      rewrite <- octets_concat. auto.
Qed.
