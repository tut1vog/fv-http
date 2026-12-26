(** RFC 9111 §3.3. A storage/use gate for incomplete 200s and partial
    responses. The gate composes with ordinary admission, validation and
    response generation. Its range capability is independent of the
    on-the-wire representation of a multi-part response. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser Conditional Range
  Cache CacheMore Origin Client206 HFContext HFReceive HFPartial HFCacheRangeHeaders.
Import ListNotations.

Record capability := Cap {
  range_requests : bool;
  range_descriptions : bool;
  understands : bytes -> bool
}.

(** Field values have already been separated and stripped of OWS. This
    extracts the unit from either field, not its range specifications. *)
Definition unit_of (v : bytes) := lower (fst (span is_tchar v)).
Definition units (fs : list field) :=
  map unit_of (field_values s_range fs ++ field_values s_content_range fs).

Definition capable (c : capability) (used : list bytes) :=
  range_requests c = true /\ range_descriptions c = true /\
  forall u, In u used -> understands c u = true.

Definition byte_cache (c : cache_cfg) :=
  Cap (k_range c) (k_range c) (fun u => bytes_eqb u s_bytes).

(** The stored incomplete flag is an explicit part of the state. Keep
    the original status for selecting the newest 200 when merging. *)
Record entry := Entry {
  received : nat;
  headers : list field;
  pieces : list piece;
  incomplete : bool
}.

Definition placements ps := map (fun p => (p_first p, p_data p)) ps.

(** Decoding complete byte-range parts uses HFReceive, including each
    multipart member's own Content-Range. Truncated single-part 206s
    can only contribute the octets actually received. *)
Inductive extracted (ended : bool) (r : resp) : list piece -> Prop :=
| interrupted_get :
    status r = 200 -> ended = false ->
    extracted ended r [mkPiece 0 (rbody r)]
| read_parts ps :
    Holds206 r (placements ps) -> ps <> [] -> extracted ended r ps
| interrupted_part a z :
    status r = 206 -> ended = false ->
    (client_part (rfields r) = Some (CRSatU a z) \/
     exists len, client_part (rfields r) = Some (CRSat a z len)) ->
    length (rbody r) < S z - a ->
    extracted ended r [mkPiece a (rbody r)].

(** The general gate applies to extension-unit decoders as well. They
    supply every unit in the request, response and enclosed parts. *)
Definition permitted (admissible : Prop) c used m st (head_complete : bool) :=
  admissible /\ capable c used /\ m = s_GET /\ head_complete = true /\
  (st = 200 \/ st = 206).

Definition encountered q r :=
  units (req_fields q) ++ units (rfields r) ++
  if status r =? 206 then [s_bytes] else [].

Definition retain admissible c q r head_complete ended e :=
  permitted admissible c (encountered q r) (req_method q) (status r) head_complete /\
  extracted ended r (pieces e) /\ received e = status r /\
  (exists policy, storage_ok policy (rfields r) /\
    headers e = store_headers policy (rfields r)) /\ incomplete e = true.

Inductive storage_choice admissible c q r head_complete ended : option entry -> Prop :=
| skip_storage : storage_choice admissible c q r head_complete ended None
| store_fragment e : retain admissible c q r head_complete ended e ->
    storage_choice admissible c q r head_complete ended (Some e).

Theorem explicitly_incomplete a c q r h b e :
  storage_choice a c q r h b (Some e) ->
  req_method q = s_GET /\ h = true /\ incomplete e = true /\
  (status r = 200 -> b = false).
Proof.
  intros S. inversion S as [|? [[_ [_ [M [H _]]]] [X [_ [_ I]]]]]; subst.
  repeat split; try assumption.
  intros T. inversion X as [|ps [P _] _|]; subst; congruence.
Qed.

Theorem unknown_prohibits a c q r h b u e :
  In u (encountered q r) -> understands c u = false ->
  ~ retain a c q r h b e.
Proof.
  intros U E [[_ [[_ [_ K]] _]] _]. specialize (K u U). congruence.
Qed.

Theorem both_fields_required a c q r h b e :
  retain a c q r h b e ->
  range_requests c = true /\ range_descriptions c = true.
Proof. intros [[_ [[R [D _]] _]] _]. auto. Qed.

Theorem legacy_storage a c q r h b e :
  retain a (byte_cache c) q r h b e ->
  may_store_incomplete c (req_method q) (status r) = true.
Proof.
  intros [[_ [[K _] [M [_ S]]]] _]. cbn [byte_cache range_requests] in K.
  unfold may_store_incomplete. rewrite K, M. destruct S as [->| ->]; reflexivity.
Qed.

Theorem ordinary_no_store c cap q r h b e :
  resp_no_store c (status r) (cc_view (cc (rfields r))) = true \/
  v_no_store (cc_view (cc (req_fields q))) = true ->
  ~ retain (may_store c (req_method q) (status r) (req_fields q) (rfields r) = true)
           cap q r h b e.
Proof.
  intros N [[A _] _]. rewrite (no_store_not_stored _ _ _ _ _ N) in A. discriminate.
Qed.

(** Stored bytes indexed by representation position. This relation does
    not assume a contiguous buffer, a fixed piece order or a known length. *)
Definition has_byte (ps : list piece) i v :=
  exists p j, In p ps /\ i = p_first p + j /\ nth_error (p_data p) j = Some v.

Definition held_span ps a z :=
  a <= z /\ forall i, a <= i <= z -> exists v, has_byte ps i v.

Definition subset_bytes ps qs :=
  forall i v, has_byte ps i v -> has_byte qs i v.

Definition same_bytes ps qs :=
  forall i v, has_byte ps i v <-> has_byte qs i v.

Lemma one_piece p i v :
  has_byte [p] i v <->
  p_first p <= i /\ nth_error (p_data p) (i - p_first p) = Some v.
Proof.
  split.
  - intros (u & j & [<-|[]] & -> & E).
    replace (p_first p + j - p_first p) with j by lia. auto with arith.
  - intros [L E]. exists p,(i - p_first p). split; [left; reflexivity|].
    split; [lia|exact E].
Qed.

Theorem span_single p a z : held_span [p] a z <-> covers p a z = true.
Proof.
  unfold covers. rewrite !andb_true_iff, !Nat.leb_le, Nat.ltb_lt.
  split.
  - intros [L H]. destruct (H a ltac:(lia)) as [va A].
    destruct (H z ltac:(lia)) as [vz Z].
    apply one_piece in A as [A _]. apply one_piece in Z as [B E].
    assert (z - p_first p < length (p_data p)).
    { apply nth_error_Some. congruence. }
    lia.
  - intros [[A L] Z]. split; [exact L|].
    intros i H. assert (i - p_first p < length (p_data p)) by lia.
    apply nth_error_Some in H0.
    destruct (nth_error (p_data p) (i - p_first p)) as [v|] eqn:E; [|contradiction].
    exists v. apply one_piece. split; [lia|assumption].
Qed.

Lemma true_octet rep ps :
  Forall (true_piece rep) ps ->
  forall i v, has_byte ps i v -> nth_error rep i = Some v.
Proof.
  rewrite Forall_forall. intros F i v (p & j & P & -> & B).
  pose proof (F _ P) as T. unfold true_piece in T.
  assert (J : j < length (p_data p)) by (apply nth_error_Some; congruence).
  rewrite T in B. rewrite nth_error_firstn in B by lia.
  apply Nat.ltb_lt in J. rewrite nth_error_skipn, J in B. exact B.
Qed.

(** A partial answer can only transmit bytes already held. Requested
    intervals are those remaining after range evaluation. The general
    response-generation rules determine which parts may be selected,
    coalesced or omitted. In particular a gap cannot be read from thin air. *)
Definition partial_use (ps : list piece) (requested : list (nat * nat)) (r : resp) :=
  (exists a z, In (a,z) requested /\ held_span ps a z) /\
  exists out, out <> [] /\ Holds206 r (placements out) /\ subset_bytes out ps.

Definition answer (e : entry) requested (partial : bool) r :=
  (incomplete e = true -> partial = true /\ partial_use (pieces e) requested r) /\
  (partial = true -> status r = 206).

Theorem partial_marked e req p r :
  answer e req p r -> incomplete e = true -> status r = 206.
Proof. intros [A B] I. exact (B (proj1 (A I))). Qed.

Theorem no_whole_from_fragment e p r :
  incomplete e = true -> ~ answer e [] p r.
Proof. intros I [A _]. destruct (A I) as [_ [(a & z & [] & _) _]]. Qed.

Theorem gap_blocks e a z i p r :
  incomplete e = true -> a <= i <= z ->
  (forall v, ~ has_byte (pieces e) i v) ->
  ~ answer e [(a,z)] p r.
Proof.
  intros I L G [A _]. destruct (A I) as [_ [(x & y & [E|[]] & _ & H) _]].
  injection E as <- <-. destruct (H i L) as [v V]. exact (G v V).
Qed.

Theorem partial_origin rep e req p r :
  Forall (true_piece rep) (pieces e) ->
  incomplete e = true -> answer e req p r ->
  exists out, Holds206 r (placements out) /\
    forall i v, has_byte out i v -> nth_error rep i = Some v.
Proof.
  intros F I [A _]. destruct (A I) as [_ [_ (out & _ & R & B)]].
  exists out. split; [exact R|]. intros i v H. exact (true_octet _ _ F _ _ (B _ _ H)).
Qed.

(** The decision above is conditioned on the ordinary HTTP rules for
    selecting and replying to a viable range request. This instance uses
    the byte range evaluator when the representation length is known. *)
Definition byte_answer q len e r :=
  exists rs, range_decision true true (req_method q)
    (field_values s_range (req_fields q)) len = RPartial rs /\ answer e rs true r.

Theorem byte_selection q len e r :
  byte_answer q len e r -> incomplete e = true ->
  exists a z, held_span (pieces e) a z /\ a <= z < len.
Proof.
  intros (rs & R & A) I. destruct (proj1 A I) as [_ [(a & z & P & H) _]].
  exists a,z. split; [exact H|]. eapply partial_ranges_in_bounds; eassumption.
Qed.

Theorem no_fragment_as_complete a c q r h b e req r' :
  storage_choice a c q r h b (Some e) ->
  ~ answer e req false r'.
Proof.
  intros S [A _]. destruct (explicitly_incomplete _ _ _ _ _ _ _ S) as [_ [_ [I _]]].
  destruct (A I) as [E _]. discriminate.
Qed.
