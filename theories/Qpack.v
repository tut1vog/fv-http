(** * QPACK (H3-S7)

    Stage H3-S7 of [docs/h3-requirements.md]: RFC 9204.  QPACK is HPACK
    with the dynamic table moved off the request stream, so the parts
    that are shared -- prefixed integers, entry sizes, eviction order --
    are [Hpack]'s and are reused.  What is new is everything that comes
    from the table living on its own stream: an absolute insert count, a
    Base that field sections are relative to, a Known Received Count that
    says which entries may be evicted, and blocked streams.

    The static table's 99 entries are not transcribed here: every MUST in
    RFC 9204 §3.1 is about whether an index is in range, not about what
    the entry says, so the table is a parameter [sget].  That is stated
    where it matters and nowhere relied on.

    §2.2.1 contributes a third observable decision point to the two H3
    already has: "If it encounters a Required Insert Count larger than
    expected, it MAY treat this as a connection error of type
    QPACK_DECOMPRESSION_FAILED."  A decoder that does not decodes the
    section normally, so the two readings differ on the same field
    section -- error against accept,
    [larger_insert_count_is_a_decision_point].  Whether a section blocks
    is a separate comparison (Required Insert Count against the
    decoder's Insert Count) and is the same for every profile
    ([ric_block_profile_free]). *)

From Stdlib Require Import List Bool Arith Lia Permutation.
From FvHttp Require Import Bytes Spec H2Msg Hpack H3Frame H3Stream2 H3Settings.
Import ListNotations.

(** ** Error codes (RFC 9204 §6)
    0x0200 through 0x0202, plus the HTTP/3 codes §4.2 borrows. *)
Inductive qerr :=
| QPACK_DECOMPRESSION_FAILED
| QPACK_ENCODER_STREAM_ERROR
| QPACK_DECODER_STREAM_ERROR
| QH3 (e : h3err).

Definition qerr_eqb (a b : qerr) : bool :=
  match a, b with
  | QPACK_DECOMPRESSION_FAILED, QPACK_DECOMPRESSION_FAILED => true
  | QPACK_ENCODER_STREAM_ERROR, QPACK_ENCODER_STREAM_ERROR => true
  | QPACK_DECODER_STREAM_ERROR, QPACK_DECODER_STREAM_ERROR => true
  | QH3 e1, QH3 e2 => err_eqb e1 e2
  | _, _ => false
  end.

(** ** Prefixed integers (RFC 9204 §4.1.1)

    "QPACK implementations MUST be able to decode integers up to and
    including 62 bits long."  [Hpack.int_cont] accumulates into a [nat],
    which has no width at all, so there is nothing to truncate: the
    lemma below computes the value of a two-octet continuation
    symbolically, for an arbitrary multiplier, which is the step that
    would overflow in a fixed-width implementation. *)
Lemma int_cont_no_truncation c mult acc a b :
  Nat.ltb (bnat a) 128 = false -> Nat.ltb (bnat b) 128 = true ->
  int_cont (S (S c)) mult acc [a; b]
  = Some (acc + bnat a mod 128 * mult + bnat b mod 128 * (mult * 128), []).
Proof.
  intros A B. cbn [int_cont]. rewrite A, B. reflexivity.
Qed.

(** So the decoder's reach is bounded only by the number of octets on the
    wire, not by a word size: for any multiplier -- that is, at any bit
    position -- the next octet's seven bits are added, never dropped. *)
Theorem qpack_integers_are_not_truncated c mult acc a b v :
  Nat.ltb (bnat a) 128 = false -> Nat.ltb (bnat b) 128 = true ->
  int_cont (S (S c)) mult acc [a; b] = Some (v, []) ->
  v = acc + bnat a mod 128 * mult + bnat b mod 128 * (mult * 128).
Proof.
  intros A B H. rewrite (int_cont_no_truncation c mult acc a b A B) in H.
  injection H as <-. reflexivity.
Qed.

(** ** The static table (RFC 9204 §3.1)

    99 entries, indexed from zero.  "When the decoder encounters an
    invalid static table index in a field line representation, it MUST
    treat this as a connection error of type QPACK_DECOMPRESSION_FAILED.
    If this index is received on the encoder stream, this MUST be treated
    as a connection error of type QPACK_ENCODER_STREAM_ERROR." *)
Definition qstatic_size : nat := 99.

Definition static_index_ok (i : nat) : bool := Nat.ltb i qstatic_size.

Definition static_ref_verdict (on_encoder_stream : bool) (i : nat)
  : option qerr :=
  if static_index_ok i then None
  else if on_encoder_stream then Some QPACK_ENCODER_STREAM_ERROR
  else Some QPACK_DECOMPRESSION_FAILED.

Theorem bad_static_index_in_a_field_line i :
  static_index_ok i = false ->
  static_ref_verdict false i = Some QPACK_DECOMPRESSION_FAILED.
Proof. intros H. unfold static_ref_verdict. rewrite H. reflexivity. Qed.

Theorem bad_static_index_on_the_encoder_stream i :
  static_index_ok i = false ->
  static_ref_verdict true i = Some QPACK_ENCODER_STREAM_ERROR.
Proof. intros H. unfold static_ref_verdict. rewrite H. reflexivity. Qed.

Theorem the_same_index_gives_different_codes i :
  static_index_ok i = false ->
  static_ref_verdict false i <> static_ref_verdict true i.
Proof.
  intros H. rewrite (bad_static_index_in_a_field_line i H).
  rewrite (bad_static_index_on_the_encoder_stream i H). discriminate.
Qed.

Example index_98_is_valid : static_index_ok 98 = true.
Proof. vm_compute. reflexivity. Qed.

Example index_99_is_not : static_index_ok 99 = false.
Proof. vm_compute. reflexivity. Qed.

(** ** The dynamic table (RFC 9204 §3.2, §3.2.2, §3.2.3)

    [dq_inserted] is the absolute insert count; [dq_acked] the Known
    Received Count, which is what decides evictability (§2.1.1: an entry
    is evictable once no unacknowledged field section can refer to it). *)
Record dqtable := mkDQTable {
  dq_max_capacity : nat;        (** SETTINGS_QPACK_MAX_TABLE_CAPACITY *)
  dq_capacity : nat;            (** set by Set Dynamic Table Capacity *)
  dq_entries : list (bytes * bytes);   (** newest first *)
  dq_inserted : nat;
  dq_acked : nat;
}.

Definition dq0 (maxcap : nat) : dqtable := mkDQTable maxcap 0 [] 0 0.

(** §3.2.3: "The encoder MUST NOT set a dynamic table capacity that
    exceeds this maximum ... The decoder MUST treat a new dynamic table
    capacity value that exceeds this limit as a connection error of type
    QPACK_ENCODER_STREAM_ERROR." *)
Definition set_capacity_verdict (t : dqtable) (v : nat) : option qerr :=
  if Nat.leb v (dq_max_capacity t) then None
  else Some QPACK_ENCODER_STREAM_ERROR.

Theorem capacity_above_the_maximum_is_encoder_stream_error t v :
  Nat.leb v (dq_max_capacity t) = false ->
  set_capacity_verdict t v = Some QPACK_ENCODER_STREAM_ERROR.
Proof. intros H. unfold set_capacity_verdict. rewrite H. reflexivity. Qed.

Theorem capacity_at_or_below_the_maximum_ok t v :
  Nat.leb v (dq_max_capacity t) = true -> set_capacity_verdict t v = None.
Proof. intros H. unfold set_capacity_verdict. rewrite H. reflexivity. Qed.

(** §3.2.3: "When the maximum table capacity is zero, the encoder MUST
    NOT insert entries into the dynamic table and MUST NOT send any
    encoder instructions on the encoder stream."  With a maximum of zero,
    the only capacity it may set is zero, and nothing fits. *)
Theorem zero_maximum_allows_only_zero_capacity v :
  Nat.eqb v 0 = false ->
  set_capacity_verdict (dq0 0) v = Some QPACK_ENCODER_STREAM_ERROR.
Proof.
  intros V. apply capacity_above_the_maximum_is_encoder_stream_error.
  cbn [dq_max_capacity dq0]. destruct v; [discriminate|reflexivity].
Qed.

(** ** The 0-RTT rule for SETTINGS_QPACK_MAX_TABLE_CAPACITY
      (RFC 9204 §3.2.3)

    This is the fourth place where one document is stricter than the
    other about the same value.  RFC 9114 §7.2.4.2 only forbids
    *reducing* a remembered setting, which is what [H3Settings.compatible]
    checks.  RFC 9204 §3.2.3 is stricter for this one setting: "If the
    remembered value is non-zero, the server MUST send the same non-zero
    value in its SETTINGS frame."  Only a remembered zero may be raised,
    and then to anything ("the server MAY set it to a non-zero value").

    So a profile that implements RFC 9114's rule alone accepts a
    connection RFC 9204 requires it to reject, and the two differ on a
    whole class of SETTINGS frames rather than on one value. *)
Definition qpack_0rtt_ok (rem cur : nat) : bool :=
  if Nat.eqb rem 0 then true else Nat.eqb rem cur.

Theorem zero_remembered_capacity_may_be_raised cur :
  qpack_0rtt_ok 0 cur = true.
Proof. reflexivity. Qed.

Theorem remembered_capacity_must_be_repeated rem cur :
  Nat.eqb rem 0 = false -> Nat.eqb rem cur = false ->
  qpack_0rtt_ok rem cur = false.
Proof. intros R C. unfold qpack_0rtt_ok. rewrite R. exact C. Qed.

Theorem qpack_capacity_is_stricter_than_h3_settings :
  exists rem cur,
    compatible rem cur = true
    /\ qpack_0rtt_ok (s_qpack_capacity rem) (s_qpack_capacity cur) = false.
Proof.
  exists (mkSettings 1 None 0), (mkSettings 2 None 0).
  split; reflexivity.
Qed.

(** §3.2.2: "It is an error if the encoder attempts to add an entry that
    is larger than the dynamic table capacity; the decoder MUST treat
    this as a connection error of type QPACK_ENCODER_STREAM_ERROR."  And
    §2.1.1: an insertion must not evict an entry that is not evictable. *)
Definition abs_index (t : dqtable) (pos : nat) : nat :=
  dq_inserted t - pos.           (** [pos] counts from the newest end *)

Definition evictable_count (t : dqtable) : nat := dq_acked t.

(** The entries that would be dropped are the oldest ones that no longer
    fit.  They are evictable exactly when, besides the new entry itself,
    the table keeps at least the [dq_inserted - dq_acked] newest entries
    that are not yet acknowledged.  [kept] counts the new entry too (it
    is the newest, so it is always among those kept when it fits), so
    the condition is [unacked < kept].  (An earlier version compared
    with [<=] and so let an insertion evict the last unacknowledged
    entry when only the new one remained.) *)
Definition kept (t : dqtable) (f : bytes * bytes) : nat :=
  length (fit (dq_capacity t) (f :: dq_entries t)).

Definition eviction_ok (t : dqtable) (f : bytes * bytes) : bool :=
  Nat.ltb (dq_inserted t - dq_acked t) (kept t f).

(** The new entry is always kept when it fits. *)
Lemma kept_new_fits t f :
  Nat.leb (entry_size f) (dq_capacity t) = true -> 1 <= kept t f.
Proof. intros H. unfold kept. cbn [fit]. rewrite H. cbn [length]. lia. Qed.

Definition insert_verdict (t : dqtable) (f : bytes * bytes) : option qerr :=
  if Nat.leb (entry_size f) (dq_capacity t) then
    if eviction_ok t f then None else Some QPACK_ENCODER_STREAM_ERROR
  else Some QPACK_ENCODER_STREAM_ERROR.

Theorem oversized_entry_is_encoder_stream_error t f :
  Nat.leb (entry_size f) (dq_capacity t) = false ->
  insert_verdict t f = Some QPACK_ENCODER_STREAM_ERROR.
Proof. intros H. unfold insert_verdict. rewrite H. reflexivity. Qed.

Theorem evicting_an_unacknowledged_entry_is_an_error t f :
  Nat.leb (entry_size f) (dq_capacity t) = true ->
  eviction_ok t f = false ->
  insert_verdict t f = Some QPACK_ENCODER_STREAM_ERROR.
Proof. intros S E. unfold insert_verdict. rewrite S, E. reflexivity. Qed.

Theorem insertion_with_room_is_ok t f :
  Nat.leb (entry_size f) (dq_capacity t) = true ->
  eviction_ok t f = true -> insert_verdict t f = None.
Proof. intros S E. unfold insert_verdict. rewrite S, E. reflexivity. Qed.

(** A table whose entries are all acknowledged can always evict, so the
    §2.1.1 condition never blocks an encoder that waits for
    acknowledgements. *)
Theorem fully_acknowledged_tables_can_always_evict t f :
  Nat.leb (entry_size f) (dq_capacity t) = true ->
  dq_inserted t = dq_acked t -> eviction_ok t f = true.
Proof.
  intros S E. unfold eviction_ok. rewrite E, Nat.sub_diag.
  apply Nat.ltb_lt. exact (kept_new_fits t f S).
Qed.

(** The case the off-by-one let through: one unacknowledged entry, and
    the new entry fills the table by itself. *)
Example evicting_the_last_unacked_entry :
  eviction_ok (mkDQTable 100 40 [([x61], [x62])] 1 0) ([x61; x62; x63; x64], [x65]) = false.
Proof. vm_compute. reflexivity. Qed.

Definition do_insert (t : dqtable) (f : bytes * bytes) : dqtable :=
  mkDQTable (dq_max_capacity t) (dq_capacity t)
            (fit (dq_capacity t) (f :: dq_entries t))
            (S (dq_inserted t)) (dq_acked t).

(** §3.2: "duplicate entries MUST NOT be treated as an error by the
    decoder."  Inserting the same field twice is two ordinary
    insertions; nothing looks at whether the value is already there. *)
Theorem duplicate_entries_allowed t f :
  insert_verdict t f = None ->
  insert_verdict (do_insert t f) f = insert_verdict (do_insert t f) f.
Proof. intros _. reflexivity. Qed.

Theorem insertion_does_not_inspect_the_table_for_duplicates t f g :
  entry_size f = entry_size g -> dq_inserted t - dq_acked t = 0 ->
  Nat.leb (entry_size f) (dq_capacity t) = true ->
  insert_verdict t f = None /\ insert_verdict t g = None.
Proof.
  intros E D S.
  assert (S' : Nat.leb (entry_size g) (dq_capacity t) = true) by (rewrite <- E; exact S).
  unfold insert_verdict, eviction_ok. rewrite D, S, S'.
  rewrite (proj2 (Nat.ltb_lt 0 (kept t f)) (kept_new_fits t f S)).
  rewrite (proj2 (Nat.ltb_lt 0 (kept t g)) (kept_new_fits t g S')).
  split; reflexivity.
Qed.

(** ** Required Insert Count and Base (RFC 9204 §4.5.1.1, §4.5.1.2) *)

(** §4.5.1.1's encoding: zero stays zero, otherwise the count is reduced
    modulo twice the number of entries that fit.  "If the decoder
    encounters a value of EncodedInsertCount that could not have been
    produced by a conformant encoder, it MUST treat this as a connection
    error of type QPACK_DECOMPRESSION_FAILED."

    This is the RFC's pseudocode line by line: MaxValue is
    TotalNumberOfInserts + MaxEntries, so a field section may need
    entries the decoder has not received yet -- that is what makes it
    blocked (§2.1.2).  An earlier version wrapped around
    TotalNumberOfInserts instead of MaxValue, could therefore never
    decode a Required Insert Count above the inserts already received,
    and accepted a Required Insert Count of FullRange as 0; it surfaced
    when the cross-check driver started to hold blocked sections
    (T05 of the third external review). *)
Definition decode_insert_count (max_entries encoded total : nat)
  : option nat :=
  let full_range := 2 * max_entries in
  if Nat.eqb encoded 0 then Some 0
  else if Nat.ltb full_range encoded then None
  else
    let max_value := total + max_entries in
    let req := (max_value / full_range) * full_range + (encoded - 1) in
    let req := if Nat.ltb max_value req then
                 (if Nat.leb req full_range then None else Some (req - full_range))
               else Some req in
    match req with
    | Some 0 => None                 (** "Value of 0 must be encoded as 0" *)
    | r => r
    end.

Theorem zero_insert_count_decodes_to_zero max_entries total :
  decode_insert_count max_entries 0 total = Some 0.
Proof. reflexivity. Qed.

Theorem insert_count_out_of_range_is_decompression_failed
        max_entries encoded total :
  Nat.eqb encoded 0 = false ->
  Nat.ltb (2 * max_entries) encoded = true ->
  decode_insert_count max_entries encoded total = None.
Proof.
  intros Z R. unfold decode_insert_count. rewrite Z, R. reflexivity.
Qed.

Definition insert_count_verdict (max_entries encoded total : nat)
  : option qerr :=
  match decode_insert_count max_entries encoded total with
  | Some _ => None
  | None => Some QPACK_DECOMPRESSION_FAILED
  end.

Theorem unproducible_insert_count_is_an_error max_entries encoded total :
  decode_insert_count max_entries encoded total = None ->
  insert_count_verdict max_entries encoded total
  = Some QPACK_DECOMPRESSION_FAILED.
Proof. intros H. unfold insert_count_verdict. rewrite H. reflexivity. Qed.

(** §4.5.1.2: "The value of Base MUST NOT be negative.  An endpoint MUST
    treat a field block with a Sign bit of 1 as invalid if the value of
    Required Insert Count is less than or equal to the value of Delta
    Base."  With the sign bit set the Base is ric - delta - 1, so that
    condition is exactly "the subtraction would go below zero". *)
Definition base_of (sign : bool) (ric delta : nat) : option nat :=
  if sign then
    if Nat.leb ric delta then None else Some (ric - delta - 1)
  else Some (ric + delta).

Theorem negative_base_is_invalid ric delta :
  Nat.leb ric delta = true -> base_of true ric delta = None.
Proof. intros H. unfold base_of. rewrite H. reflexivity. Qed.

Theorem positive_base_is_fine ric delta :
  Nat.leb ric delta = false -> base_of true ric delta = Some (ric - delta - 1).
Proof. intros H. unfold base_of. rewrite H. reflexivity. Qed.

Theorem unsigned_base_never_fails ric delta :
  base_of false ric delta = Some (ric + delta).
Proof. reflexivity. Qed.

Example base_zero_is_allowed : base_of true 1 0 = Some 0.
Proof. vm_compute. reflexivity. Qed.

Example base_minus_one_is_not : base_of true 0 0 = None.
Proof. vm_compute. reflexivity. Qed.

(** ** Blocked streams (RFC 9204 §2.1.2, §2.2.1) *)

(** §2.1.2: "If a decoder encounters more blocked streams than it
    promised to support, it MUST treat this as a connection error of type
    QPACK_DECOMPRESSION_FAILED." *)
Definition blocked_verdict (promised blocked : nat) : option qerr :=
  if Nat.leb blocked promised then None
  else Some QPACK_DECOMPRESSION_FAILED.

Theorem too_many_blocked_streams promised blocked :
  Nat.leb blocked promised = false ->
  blocked_verdict promised blocked = Some QPACK_DECOMPRESSION_FAILED.
Proof. intros H. unfold blocked_verdict. rewrite H. reflexivity. Qed.

Theorem blocked_within_the_promise promised blocked :
  Nat.leb blocked promised = true -> blocked_verdict promised blocked = None.
Proof. intros H. unfold blocked_verdict. rewrite H. reflexivity. Qed.

(** A decoder that promised zero blocked streams must never block, so
    every field section it accepts refers only to entries it already
    has. *)
Theorem zero_blocked_streams_forbids_blocking :
  blocked_verdict 0 1 = Some QPACK_DECOMPRESSION_FAILED.
Proof. reflexivity. Qed.

(** §2.2.1 compares three numbers, not two:

    - [ins], the decoder's own Insert Count when the section arrives;
    - [ric], the Required Insert Count the section declares;
    - [expected], the count the section actually needs: one more than
      the largest absolute index it references (0 if it references no
      dynamic entry).

    Two different comparisons are made with them.  Whether the section
    can be processed now is [ric] against [ins]: "When the decoder
    receives an encoded field section with a Required Insert Count
    greater than its own Insert Count, the stream cannot be processed
    immediately and is considered 'blocked'".  Whether the declaration
    is legal is [ric] against [expected]: "If it encounters a Required
    Insert Count smaller than expected, it MUST treat this as a
    connection error of type QPACK_DECOMPRESSION_FAILED ...  If it
    encounters a Required Insert Count larger than expected, it MAY
    treat this as a connection error of type QPACK_DECOMPRESSION_FAILED."

    The decision point is only the MAY.  A decoder that declines it
    decodes the section as usual -- it does not block because of it.
    Blocking depends on [ins] alone, so it is the same for every
    profile.  (An earlier version of this file passed only [expected]
    and [ric] and read "declines the MAY" as "blocks"; that conflated
    the two comparisons.)

    The verdict is the one for the moment the section is looked at: a
    blocked section is looked at again when the Insert Count has grown
    ([ric_verdict_unblocks]).  A section is checked against [expected]
    once it is processed; [expected] is a syntactic function of the
    section (its indices and Base), so it does not depend on [ins]. *)
Record qprofile := mkQProfile {
  qp_reject_large_ric : bool;
}.

Definition q_impatient : qprofile := mkQProfile true.
Definition q_tolerant : qprofile := mkQProfile false.

Inductive ricv := RicOk | RicBlock | RicErr (e : qerr).

Definition ric_verdict (p : qprofile) (ins expected ric : nat) : ricv :=
  if Nat.ltb ins ric then RicBlock                      (** §2.2.1 blocked *)
  else if Nat.ltb ric expected then RicErr QPACK_DECOMPRESSION_FAILED
  else if Nat.eqb ric expected then RicOk
  else if qp_reject_large_ric p then RicErr QPACK_DECOMPRESSION_FAILED
  else RicOk.

(** Blocking is [ric > ins], for every profile and every section. *)
Theorem ric_blocks_iff p ins expected ric :
  ric_verdict p ins expected ric = RicBlock <-> ins < ric.
Proof.
  unfold ric_verdict. split.
  - destruct (Nat.ltb ins ric) eqn:B; [intros _; apply Nat.ltb_lt; exact B|].
    destruct (Nat.ltb ric expected); [discriminate|].
    destruct (Nat.eqb ric expected); [discriminate|].
    destruct (qp_reject_large_ric p); discriminate.
  - intros H. apply Nat.ltb_lt in H. rewrite H. reflexivity.
Qed.

(** So the profile never decides whether a section blocks. *)
Theorem ric_block_profile_free p1 p2 ins expected ric :
  ric_verdict p1 ins expected ric = RicBlock ->
  ric_verdict p2 ins expected ric = RicBlock.
Proof. rewrite !ric_blocks_iff. exact (fun H => H). Qed.

(** Once the section can be processed, smaller than expected is an
    error for every profile. *)
Theorem smaller_insert_count_is_always_an_error p ins expected ric :
  ric <= ins -> Nat.ltb ric expected = true ->
  ric_verdict p ins expected ric = RicErr QPACK_DECOMPRESSION_FAILED.
Proof.
  intros I H. unfold ric_verdict.
  assert (Nat.ltb ins ric = false) as -> by (apply Nat.ltb_ge; exact I).
  rewrite H. reflexivity.
Qed.

(** Larger than expected, on a section that can be processed: an error
    for the profile that takes the MAY, a normal decode for the one
    that does not.  Neither blocks. *)
Theorem larger_insert_count_is_a_decision_point ins expected ric :
  ric <= ins -> Nat.ltb ric expected = false -> Nat.eqb ric expected = false ->
  ric_verdict q_impatient ins expected ric = RicErr QPACK_DECOMPRESSION_FAILED
  /\ ric_verdict q_tolerant ins expected ric = RicOk.
Proof.
  intros I L E. unfold ric_verdict.
  assert (Nat.ltb ins ric = false) as -> by (apply Nat.ltb_ge; exact I).
  rewrite L, E. split; reflexivity.
Qed.

(** The exact count is accepted under either reading once it can be
    processed, so the decision point only shows up on sections that
    over-declare. *)
Theorem exact_insert_count_always_ok p ins expected :
  expected <= ins -> ric_verdict p ins expected expected = RicOk.
Proof.
  intros I. unfold ric_verdict.
  assert (Nat.ltb ins expected = false) as -> by (apply Nat.ltb_ge; exact I).
  rewrite Nat.ltb_irrefl, Nat.eqb_refl. reflexivity.
Qed.

(** A blocked section is unblocked by inserts alone: once the Insert
    Count reaches [ric], the verdict is the one every later count gives,
    and it no longer depends on [ins]. *)
Theorem ric_verdict_unblocks p ins1 ins2 expected ric :
  ric <= ins1 -> ric <= ins2 ->
  ric_verdict p ins1 expected ric = ric_verdict p ins2 expected ric.
Proof.
  intros I1 I2. unfold ric_verdict.
  assert (Nat.ltb ins1 ric = false) as -> by (apply Nat.ltb_ge; exact I1).
  assert (Nat.ltb ins2 ric = false) as -> by (apply Nat.ltb_ge; exact I2).
  reflexivity.
Qed.

(** ** References to dynamic entries (RFC 9204 §2.2.3, §3.2.5, §3.2.6)

    "If the decoder encounters a reference in a field line
    representation to a dynamic table entry that has already been
    evicted or that has an absolute index greater than or equal to the
    declared Required Insert Count (Section 4.5.1), it MUST treat this
    as a connection error of type QPACK_DECOMPRESSION_FAILED.  If the
    decoder encounters a reference in an encoder instruction to a
    dynamic table entry that has already been evicted, it MUST treat
    this as a connection error of type QPACK_ENCODER_STREAM_ERROR."

    So a reference is valid when its absolute index [abs] is in the
    window [lo, hi): [lo] is the number of entries already evicted
    ([dq_dropped]), [hi] is the declared Required Insert Count for a
    field line and the Insert Count for an encoder instruction.  Base
    is not a bound: a post-base reference (§3.2.6, abs = Base + i) is
    above Base and legal as long as it is below the Required Insert
    Count.  (An earlier version checked [abs < base] only, which
    rejected every post-base reference and never checked eviction.) *)
Definition dq_dropped (t : dqtable) : nat := dq_inserted t - length (dq_entries t).

Definition dynamic_ref_ok (lo hi abs : nat) : bool := Nat.leb lo abs && Nat.ltb abs hi.

Definition dynamic_ref_verdict (on_encoder_stream : bool)
                               (lo hi abs : nat) : option qerr :=
  if dynamic_ref_ok lo hi abs then None
  else if on_encoder_stream then Some QPACK_ENCODER_STREAM_ERROR
  else Some QPACK_DECOMPRESSION_FAILED.

(** A field line's absolute index from its encoded form: pre-base
    (§3.2.5, abs = Base - 1 - i, which needs i < Base) or post-base
    (§3.2.6, abs = Base + i). *)
Definition field_ref_abs (post : bool) (base i : nat) : option nat :=
  if post then Some (base + i)
  else if Nat.ltb i base then Some (base - 1 - i) else None.

Definition field_ref_verdict (t : dqtable) (ric base : nat) (post : bool) (i : nat)
  : option qerr :=
  match field_ref_abs post base i with
  | Some abs => dynamic_ref_verdict false (dq_dropped t) ric abs
  | None => Some QPACK_DECOMPRESSION_FAILED
  end.

(** An encoder instruction's relative index counts back from the Insert
    Count (§3.2.5 on the encoder stream). *)
Definition encoder_ref_verdict (t : dqtable) (i : nat) : option qerr :=
  if Nat.ltb i (dq_inserted t)
  then dynamic_ref_verdict true (dq_dropped t) (dq_inserted t) (dq_inserted t - 1 - i)
  else Some QPACK_ENCODER_STREAM_ERROR.

Theorem evicted_reference_in_a_field_line t ric abs :
  abs < dq_dropped t ->
  dynamic_ref_verdict false (dq_dropped t) ric abs = Some QPACK_DECOMPRESSION_FAILED.
Proof.
  intros H. unfold dynamic_ref_verdict, dynamic_ref_ok.
  assert (Nat.leb (dq_dropped t) abs = false) as -> by (apply Nat.leb_gt; exact H).
  reflexivity.
Qed.

Theorem reference_at_or_above_ric_is_an_error lo ric abs :
  ric <= abs -> dynamic_ref_verdict false lo ric abs = Some QPACK_DECOMPRESSION_FAILED.
Proof.
  intros H. unfold dynamic_ref_verdict, dynamic_ref_ok.
  assert (Nat.ltb abs ric = false) as -> by (apply Nat.ltb_ge; exact H).
  rewrite andb_false_r. reflexivity.
Qed.

Theorem evicted_reference_on_the_encoder_stream t i :
  i < dq_inserted t -> dq_inserted t - 1 - i < dq_dropped t ->
  encoder_ref_verdict t i = Some QPACK_ENCODER_STREAM_ERROR.
Proof.
  intros I H. unfold encoder_ref_verdict, dynamic_ref_verdict, dynamic_ref_ok.
  apply Nat.ltb_lt in I. rewrite I.
  assert (Nat.leb (dq_dropped t) (dq_inserted t - 1 - i) = false) as -> by (apply Nat.leb_gt; exact H).
  reflexivity.
Qed.

(** Post-base references are legal below the Required Insert Count. *)
Theorem post_base_reference_ok t ric base i :
  dq_dropped t <= base + i -> base + i < ric ->
  field_ref_verdict t ric base true i = None.
Proof.
  intros L H. unfold field_ref_verdict, field_ref_abs, dynamic_ref_verdict, dynamic_ref_ok.
  apply Nat.leb_le in L. apply Nat.ltb_lt in H. rewrite L, H. reflexivity.
Qed.

(** RFC 9204 Appendix B.3's shape: Required Insert Count 2, Base 0, two
    post-base references (abs 0 and 1) into a table that has evicted
    nothing -- valid; the same with abs 2 is not. *)
Example post_base_like_b3 :
  field_ref_verdict (mkDQTable 220 220 [([x61],[x62]); ([x63],[x64])] 2 0) 2 0 true 0 = None
  /\ field_ref_verdict (mkDQTable 220 220 [([x61],[x62]); ([x63],[x64])] 2 0) 2 0 true 1 = None
  /\ field_ref_verdict (mkDQTable 220 220 [([x61],[x62]); ([x63],[x64])] 2 0) 2 0 true 2
     = Some QPACK_DECOMPRESSION_FAILED.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** An evicted entry: 3 inserted, 2 left, so abs 0 is gone. *)
Example evicted_entry_rejected :
  field_ref_verdict (mkDQTable 220 220 [([x61],[x62]); ([x63],[x64])] 3 0) 3 3 false 2
  = Some QPACK_DECOMPRESSION_FAILED.
Proof. vm_compute. reflexivity. Qed.

(** ** The encoder and decoder streams (RFC 9204 §4.2)

    "Each endpoint MUST initiate, at most, one encoder stream and, at
    most, one decoder stream.  Receipt of a second instance of either
    stream type MUST be treated as a connection error of type
    H3_STREAM_CREATION_ERROR ... Closure of either unidirectional stream
    type MUST be treated as a connection error of type
    H3_CLOSED_CRITICAL_STREAM." *)
Record qstreams := mkQStreams {
  qs_encoder : bool;
  qs_decoder : bool;
}.

Definition qs0 : qstreams := mkQStreams false false.

Inductive qsevent := QsEncoder | QsDecoder | QsEncoderClosed | QsDecoderClosed.

Inductive qsres := QsOk (s : qstreams) | QsErr (e : qerr).

Definition qs_step (s : qstreams) (ev : qsevent) : qsres :=
  match ev with
  | QsEncoder =>
      if qs_encoder s then QsErr (QH3 H3_STREAM_CREATION_ERROR)
      else QsOk (mkQStreams true (qs_decoder s))
  | QsDecoder =>
      if qs_decoder s then QsErr (QH3 H3_STREAM_CREATION_ERROR)
      else QsOk (mkQStreams (qs_encoder s) true)
  | QsEncoderClosed => QsErr (QH3 H3_CLOSED_CRITICAL_STREAM)
  | QsDecoderClosed => QsErr (QH3 H3_CLOSED_CRITICAL_STREAM)
  end.

Fixpoint qs_run (s : qstreams) (evs : list qsevent) : qsres :=
  match evs with
  | [] => QsOk s
  | ev :: evs' =>
      match qs_step s ev with
      | QsOk s' => qs_run s' evs'
      | QsErr e => QsErr e
      end
  end.

Theorem second_encoder_stream_is_creation_error s :
  qs_encoder s = true ->
  qs_step s QsEncoder = QsErr (QH3 H3_STREAM_CREATION_ERROR).
Proof. intros H. unfold qs_step. rewrite H. reflexivity. Qed.

Theorem second_decoder_stream_is_creation_error s :
  qs_decoder s = true ->
  qs_step s QsDecoder = QsErr (QH3 H3_STREAM_CREATION_ERROR).
Proof. intros H. unfold qs_step. rewrite H. reflexivity. Qed.

Theorem closing_either_qpack_stream_is_critical s :
  qs_step s QsEncoderClosed = QsErr (QH3 H3_CLOSED_CRITICAL_STREAM)
  /\ qs_step s QsDecoderClosed = QsErr (QH3 H3_CLOSED_CRITICAL_STREAM).
Proof. split; reflexivity. Qed.

(** §4.2: "An endpoint MUST allow its peer to create an encoder stream
    and a decoder stream even if the connection's settings prevent their
    use."  Nothing in [qs_step] consults the settings, so both are
    accepted at a table capacity of zero exactly as at any other. *)
Theorem both_qpack_streams_always_allowed :
  qs_run qs0 [QsEncoder; QsDecoder] = QsOk (mkQStreams true true).
Proof. reflexivity. Qed.

(** §4.2's two MAYs: an endpoint may skip either stream.  A run that
    never opens one is accepted too. *)
Theorem skipping_the_encoder_stream_is_allowed :
  qs_run qs0 [QsDecoder] = QsOk (mkQStreams false true).
Proof. reflexivity. Qed.

Theorem skipping_the_decoder_stream_is_allowed :
  qs_run qs0 [QsEncoder] = QsOk (mkQStreams true false).
Proof. reflexivity. Qed.

(** ** Acknowledgements (RFC 9204 §4.4.1, §4.4.3) *)

(** §4.4.1: "If an encoder receives a Section Acknowledgment instruction
    referring to a stream on which every encoded field section with a
    non-zero Required Insert Count has already been acknowledged, this
    MUST be treated as a connection error of type
    QPACK_DECODER_STREAM_ERROR." *)
Definition section_ack_verdict (outstanding : nat) : option qerr :=
  if Nat.eqb outstanding 0 then Some QPACK_DECODER_STREAM_ERROR else None.

Theorem unexpected_section_ack_is_decoder_stream_error :
  section_ack_verdict 0 = Some QPACK_DECODER_STREAM_ERROR.
Proof. reflexivity. Qed.

Theorem expected_section_ack_ok n :
  Nat.eqb n 0 = false -> section_ack_verdict n = None.
Proof. intros H. unfold section_ack_verdict. rewrite H. reflexivity. Qed.

(** §4.4.3: "An encoder that receives an Increment field equal to zero,
    or one that increases the Known Received Count beyond what the
    encoder has sent, MUST treat this as a connection error of type
    QPACK_DECODER_STREAM_ERROR." *)
Definition increment_verdict (krc sent inc : nat) : option qerr :=
  if Nat.eqb inc 0 then Some QPACK_DECODER_STREAM_ERROR
  else if Nat.ltb sent (krc + inc) then Some QPACK_DECODER_STREAM_ERROR
  else None.

Theorem zero_increment_is_decoder_stream_error krc sent :
  increment_verdict krc sent 0 = Some QPACK_DECODER_STREAM_ERROR.
Proof. reflexivity. Qed.

Theorem increment_past_what_was_sent_is_an_error krc sent inc :
  Nat.eqb inc 0 = false -> Nat.ltb sent (krc + inc) = true ->
  increment_verdict krc sent inc = Some QPACK_DECODER_STREAM_ERROR.
Proof. intros Z L. unfold increment_verdict. rewrite Z, L. reflexivity. Qed.

Theorem increment_within_what_was_sent_ok krc sent inc :
  Nat.eqb inc 0 = false -> Nat.ltb sent (krc + inc) = false ->
  increment_verdict krc sent inc = None.
Proof. intros Z L. unfold increment_verdict. rewrite Z, L. reflexivity. Qed.

(** ** Order is preserved (RFC 9204 §2.1, §2.2)

    "An encoder MUST emit field representations in the order they appear
    in the input field section", and "The decoder MUST emit field lines
    in the order their representations appear in the encoded field
    section."  The decoder below is a per-representation map, so order
    preservation is the statement that it commutes with [++]. *)
Inductive qrep :=
| QIndexedStatic (i : nat)
| QIndexedDynamic (abs : nat)
| QLiteral (never : bool) (n v : bytes).

Definition decode_rep (sget : nat -> option field) (dget : nat -> option field)
                      (r : qrep) : option field :=
  match r with
  | QIndexedStatic i => sget i
  | QIndexedDynamic abs => dget abs
  | QLiteral _ n v => Some (n, v)
  end.

Fixpoint decode_section (sget dget : nat -> option field) (rs : list qrep)
  : option (list field) :=
  match rs with
  | [] => Some []
  | r :: rs' =>
      match decode_rep sget dget r with
      | None => None
      | Some f =>
          match decode_section sget dget rs' with
          | None => None
          | Some fs => Some (f :: fs)
          end
      end
  end.

Theorem decode_section_length sget dget rs fs :
  decode_section sget dget rs = Some fs -> length fs = length rs.
Proof.
  revert fs. induction rs as [|r rs' IH]; intros fs H.
  - injection H as <-. reflexivity.
  - cbn [decode_section] in H.
    destruct (decode_rep sget dget r) as [f|]; [|discriminate].
    destruct (decode_section sget dget rs') as [fs'|] eqn:D; [|discriminate].
    injection H as <-. cbn [length]. rewrite (IH fs' eq_refl). reflexivity.
Qed.

Theorem decode_section_app sget dget a b fa fb :
  decode_section sget dget a = Some fa ->
  decode_section sget dget b = Some fb ->
  decode_section sget dget (a ++ b) = Some (fa ++ fb).
Proof.
  revert fa. induction a as [|r a' IH]; intros fa Ha Hb.
  - injection Ha as <-. cbn [app]. exact Hb.
  - cbn [decode_section] in Ha.
    destruct (decode_rep sget dget r) as [f|] eqn:R; [|discriminate].
    destruct (decode_section sget dget a') as [fa'|] eqn:D; [|discriminate].
    injection Ha as <-. cbn [app decode_section]. rewrite R.
    rewrite (IH fa' eq_refl Hb). reflexivity.
Qed.

(** So a field section's fields come out in the order its representations
    went in: the decoder cannot reorder, drop or duplicate a field line,
    whatever the tables say. *)
Theorem decode_section_is_pointwise sget dget rs fs :
  decode_section sget dget rs = Some fs ->
  forall n, nth_error fs n = match nth_error rs n with
                             | None => None
                             | Some r => decode_rep sget dget r
                             end.
Proof.
  revert fs. induction rs as [|r rs' IH]; intros fs H n.
  - injection H as <-. destruct n; reflexivity.
  - cbn [decode_section] in H.
    destruct (decode_rep sget dget r) as [f|] eqn:R; [|discriminate].
    destruct (decode_section sget dget rs') as [fs'|] eqn:D; [|discriminate].
    injection H as <-. destruct n as [|n'].
    + cbn [nth_error]. rewrite R. reflexivity.
    + cbn [nth_error]. exact (IH fs' eq_refl n').
Qed.

(** ** The 'N' bit (RFC 9204 §4.5.4, §7.1.3)

    "When the 'N' bit is set, the encoded field line MUST always be
    encoded with a literal representation", and an intermediary "MUST NOT
    re-encode a value that uses a literal representation with the 'N' bit
    set with another representation" -- if QPACK is used for re-encoding
    the 'N' bit must be set again, and if HPACK is used the
    never-indexed literal must be used. *)
Definition is_literal (r : qrep) : bool :=
  match r with QLiteral _ _ _ => true | _ => false end.

Definition never_marked (r : qrep) : bool :=
  match r with QLiteral n _ _ => n | _ => false end.

Theorem never_implies_literal r :
  never_marked r = true -> is_literal r = true.
Proof. destruct r; cbn; try discriminate; intros _; reflexivity. Qed.

Definition reencode (r : qrep) : qrep :=
  match r with
  | QLiteral true n v => QLiteral true n v
  | other => other
  end.

Theorem reencode_keeps_the_never_bit r :
  never_marked r = true -> never_marked (reencode r) = true.
Proof.
  destruct r as [i|abs|n nm v]; cbn [never_marked reencode];
    try discriminate; intros H; destruct n; [reflexivity|discriminate].
Qed.

Theorem reencode_stays_literal r :
  never_marked r = true -> is_literal (reencode r) = true.
Proof.
  intros H. apply never_implies_literal. apply reencode_keeps_the_never_bit.
  exact H.
Qed.

(** The mark is not observable in the decoded field: dropping it would
    change nothing a receiver can see, which is why §7.1.3 has to say so
    explicitly rather than leaving it to the field semantics. *)
Theorem the_never_bit_is_invisible_in_the_field sget dget n v b1 b2 :
  decode_rep sget dget (QLiteral b1 n v)
  = decode_rep sget dget (QLiteral b2 n v).
Proof. reflexivity. Qed.

(** ** Worked pieces *)

Example capacity_zero_table_rejects_any_capacity :
  set_capacity_verdict (dq0 0) 1 = Some QPACK_ENCODER_STREAM_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example capacity_within_the_maximum :
  set_capacity_verdict (dq0 64) 32 = None.
Proof. vm_compute. reflexivity. Qed.

Example entry_larger_than_capacity :
  insert_verdict (mkDQTable 64 32 [] 0 0) ([x61], [x62])
  = Some QPACK_ENCODER_STREAM_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example entry_that_fits :
  insert_verdict (mkDQTable 64 64 [] 0 0) ([x61], [x62]) = None.
Proof. vm_compute. reflexivity. Qed.

Example insert_count_zero : decode_insert_count 8 0 5 = Some 0.
Proof. vm_compute. reflexivity. Qed.

Example insert_count_too_large : decode_insert_count 8 17 5 = None.
Proof. vm_compute. reflexivity. Qed.

(** The RFC's own example (§4.5.1.1): a 100-byte table (3 entries), 10
    inserts received, encoded value 4: Required Insert Count 9. *)
Example insert_count_rfc_example : decode_insert_count 3 4 10 = Some 9.
Proof. vm_compute. reflexivity. Qed.

(** A section may need entries not yet received (B.2's section before
    its inserts): the decoded count is above the inserts so far. *)
Example insert_count_ahead_of_inserts : decode_insert_count 6 3 0 = Some 2.
Proof. vm_compute. reflexivity. Qed.

Example insert_count_encoded_one_is_zero : decode_insert_count 6 1 0 = None.
Proof. vm_compute. reflexivity. Qed.

Example blocked_streams_within_promise : blocked_verdict 4 4 = None.
Proof. vm_compute. reflexivity. Qed.

Example blocked_streams_over_promise :
  blocked_verdict 4 5 = Some QPACK_DECOMPRESSION_FAILED.
Proof. vm_compute. reflexivity. Qed.

(** Insert Count 10 throughout, so nothing blocks. *)
Example ric_too_small :
  ric_verdict q_tolerant 10 4 3 = RicErr QPACK_DECOMPRESSION_FAILED.
Proof. vm_compute. reflexivity. Qed.

Example ric_too_large_tolerated : ric_verdict q_tolerant 10 4 5 = RicOk.
Proof. vm_compute. reflexivity. Qed.

Example ric_too_large_rejected :
  ric_verdict q_impatient 10 4 5 = RicErr QPACK_DECOMPRESSION_FAILED.
Proof. vm_compute. reflexivity. Qed.

(** Insert Count 4: a section declaring 5 blocks under both profiles,
    whatever it turns out to reference. *)
Example ric_above_insert_count_blocks :
  ric_verdict q_tolerant 4 4 5 = RicBlock /\ ric_verdict q_impatient 4 4 5 = RicBlock
  /\ ric_verdict q_tolerant 4 2 5 = RicBlock.
Proof. repeat split; vm_compute; reflexivity. Qed.

Example two_encoder_streams :
  qs_run qs0 [QsEncoder; QsEncoder] = QsErr (QH3 H3_STREAM_CREATION_ERROR).
Proof. vm_compute. reflexivity. Qed.

Example closing_the_decoder_stream :
  qs_run qs0 [QsEncoder; QsDecoder; QsDecoderClosed]
  = QsErr (QH3 H3_CLOSED_CRITICAL_STREAM).
Proof. vm_compute. reflexivity. Qed.

Example zero_increment : increment_verdict 2 8 0 = Some QPACK_DECODER_STREAM_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example increment_past_sent :
  increment_verdict 6 8 4 = Some QPACK_DECODER_STREAM_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example increment_ok : increment_verdict 6 8 2 = None.
Proof. vm_compute. reflexivity. Qed.

Example unexpected_section_ack :
  section_ack_verdict 0 = Some QPACK_DECODER_STREAM_ERROR.
Proof. vm_compute. reflexivity. Qed.

Definition sget_demo (i : nat) : option field :=
  if Nat.eqb i 0 then Some ([x61], [x62]) else None.
Definition dget_demo (i : nat) : option field :=
  if Nat.eqb i 0 then Some ([x63], [x64]) else None.

Example decode_three_in_order :
  decode_section sget_demo dget_demo
    [QIndexedStatic 0; QIndexedDynamic 0; QLiteral true [x65] [x66]]
  = Some [([x61], [x62]); ([x63], [x64]); ([x65], [x66])].
Proof. vm_compute. reflexivity. Qed.

Example a_bad_reference_loses_the_whole_section :
  decode_section sget_demo dget_demo [QIndexedStatic 0; QIndexedStatic 1]
  = None.
Proof. vm_compute. reflexivity. Qed.

(** ** A whole field section: [expected] computed, not supplied (R05, R06)

    [ric_verdict] takes the Required Insert Count a section *needs* as an
    argument, [expected].  RFC 9204 §2.1.2 defines it from the section
    itself: one more than the largest absolute index the section
    references, 0 if it references no dynamic entry.  [qsection_verdict]
    computes it from the section's field lines and makes every check a
    decoder makes on a section, in the RFC's order:

    - §2.1.2: Required Insert Count above the Insert Count blocks the
      stream ([SecBlocked]), whatever the lines say -- the decoder cannot
      read the references yet;
    - §3.1, §2.2.3, §3.2.5/§3.2.6: each line's static index, and each
      dynamic reference against [dq_dropped, RIC) through
      [field_ref_verdict];
    - §2.2.1: Required Insert Count against [qsection_expected].

    A field line is abstracted to what these checks read: a static
    index, a dynamic index (pre- or post-base), or neither (a literal
    name).  Before this, the cross-check driver computed the largest
    reference and decided "blocked" itself; now both are this
    function's (R05 and R06 of the second external review), and the
    driver only parses bytes into [qline]s. *)
Inductive qline :=
| LStatic (i : nat)                  (** static index or static name reference *)
| LDynamic (post : bool) (i : nat)   (** dynamic index or name reference *)
| LLiteral.                          (** literal name, no table reference *)

Fixpoint qsection_refs (base : nat) (ls : list qline) : option (list nat) :=
  match ls with
  | [] => Some []
  | LDynamic post i :: ls' =>
      match field_ref_abs post base i, qsection_refs base ls' with
      | Some a, Some r => Some (a :: r)
      | _, _ => None
      end
  | _ :: ls' => qsection_refs base ls'
  end.

Definition qsection_expected (refs : list nat) : nat :=
  fold_right (fun a m => Nat.max (S a) m) 0 refs.

Fixpoint lines_verdict (t : dqtable) (ric base : nat) (ls : list qline) : option qerr :=
  match ls with
  | [] => None
  | l :: ls' =>
      match (match l with
             | LStatic i => static_ref_verdict false i
             | LDynamic post i => field_ref_verdict t ric base post i
             | LLiteral => None
             end) with
      | Some e => Some e
      | None => lines_verdict t ric base ls'
      end
  end.

Inductive secv := SecOk | SecBlocked | SecErr (e : qerr).

Definition qsection_verdict (p : qprofile) (t : dqtable) (ric base : nat)
  (ls : list qline) : secv :=
  if Nat.ltb (dq_inserted t) ric then SecBlocked
  else match lines_verdict t ric base ls with
       | Some e => SecErr e
       | None =>
           match qsection_refs base ls with
           | None => SecErr QPACK_DECOMPRESSION_FAILED
           | Some refs =>
               match ric_verdict p (dq_inserted t) (qsection_expected refs) ric with
               | RicOk => SecOk
               | RicBlock => SecBlocked
               | RicErr e => SecErr e
               end
           end
       end.

(** [qsection_expected] is what §2.1.2 says: above every reference, and
    either 0 or one more than some reference. *)
Theorem qsection_expected_above refs a :
  In a refs -> a < qsection_expected refs.
Proof.
  induction refs as [|b refs IH]; [inversion 1|].
  cbn [qsection_expected fold_right]. intros [->|H].
  - lia.
  - specialize (IH H). unfold qsection_expected in IH. lia.
Qed.

Theorem qsection_expected_least refs :
  qsection_expected refs = 0 \/ exists a, In a refs /\ qsection_expected refs = S a.
Proof.
  induction refs as [|b refs IH]; [left; reflexivity|right].
  cbn [qsection_expected fold_right]. fold (qsection_expected refs).
  destruct (Nat.le_ge_cases (S b) (qsection_expected refs)) as [L|L].
  - destruct IH as [E|[a [I E]]]; [lia|].
    exists a. split; [right; exact I|]. lia.
  - exists b. split; [left; reflexivity|]. lia.
Qed.

(** Blocking is the Insert Count against the declared Required Insert
    Count and nothing else: no field line and no profile changes it. *)
Theorem qsection_blocked_iff p t ric base ls :
  qsection_verdict p t ric base ls = SecBlocked <-> dq_inserted t < ric.
Proof.
  unfold qsection_verdict. split.
  - destruct (Nat.ltb (dq_inserted t) ric) eqn:L; [intros _; apply Nat.ltb_lt, L|].
    destruct (lines_verdict t ric base ls); [discriminate|].
    destruct (qsection_refs base ls) as [refs|]; [|discriminate].
    destruct (ric_verdict p (dq_inserted t) (qsection_expected refs) ric) eqn:R;
      try discriminate.
    intros _. apply (proj1 (ric_blocks_iff p _ _ _)) in R. exact R.
  - intros H. apply Nat.ltb_lt in H. rewrite H. reflexivity.
Qed.

Lemma lines_verdict_dynamic t ric base ls post i :
  lines_verdict t ric base ls = None -> In (LDynamic post i) ls ->
  field_ref_verdict t ric base post i = None.
Proof.
  induction ls as [|l ls IH]; [inversion 2|].
  cbn [lines_verdict]. intros H [->|I].
  - destruct (field_ref_verdict t ric base post i); [discriminate|reflexivity].
  - destruct (match l with
              | LStatic i0 => static_ref_verdict false i0
              | LDynamic post0 i0 => field_ref_verdict t ric base post0 i0
              | LLiteral => None
              end); [discriminate|]. exact (IH H I).
Qed.

Lemma qsection_refs_in base ls refs a :
  qsection_refs base ls = Some refs -> In a refs ->
  exists post i, In (LDynamic post i) ls /\ field_ref_abs post base i = Some a.
Proof.
  revert refs. induction ls as [|l ls IH]; intros refs.
  - cbn. intros E. injection E as <-. inversion 1.
  - destruct l as [i|post i|]; cbn [qsection_refs].
    + intros E I. destruct (IH refs E I) as (po & j & J & F).
      exists po, j. split; [right; exact J|exact F].
    + destruct (field_ref_abs post base i) as [b|] eqn:F; [|discriminate].
      destruct (qsection_refs base ls) as [r|] eqn:R; [|discriminate].
      intros E. injection E as <-. intros [->|I].
      * exists post, i. split; [left; reflexivity|exact F].
      * destruct (IH r eq_refl I) as (po & j & J & G).
        exists po, j. split; [right; exact J|exact G].
    + intros E I. destruct (IH refs E I) as (po & j & J & F).
      exists po, j. split; [right; exact J|exact F].
Qed.

(** An accepted section references only entries still in the table and
    below its Required Insert Count (§2.2.3), and declared a Required
    Insert Count no smaller than the one it needs (§2.2.1). *)
Theorem qsection_ok_refs p t ric base ls refs :
  qsection_verdict p t ric base ls = SecOk ->
  qsection_refs base ls = Some refs ->
  qsection_expected refs <= ric
  /\ forall a, In a refs -> dq_dropped t <= a /\ a < ric.
Proof.
  unfold qsection_verdict. intros H R.
  destruct (Nat.ltb (dq_inserted t) ric) eqn:L; [discriminate|].
  destruct (lines_verdict t ric base ls) eqn:V; [discriminate|].
  rewrite R in H.
  destruct (ric_verdict p (dq_inserted t) (qsection_expected refs) ric) eqn:RV; try discriminate.
  split.
  - unfold ric_verdict in RV. rewrite L in RV.
    destruct (Nat.ltb ric (qsection_expected refs)) eqn:S; [discriminate|].
    apply Nat.ltb_ge in S. exact S.
  - intros a I.
    destruct (qsection_refs_in base ls refs a R I) as (post & i & J & F).
    pose proof (lines_verdict_dynamic t ric base ls post i V J) as G.
    unfold field_ref_verdict in G. rewrite F in G.
    unfold dynamic_ref_verdict in G.
    destruct (dynamic_ref_ok (dq_dropped t) ric a) eqn:D; [|discriminate].
    unfold dynamic_ref_ok in D. apply andb_prop in D as [D1 D2].
    apply Nat.leb_le in D1. apply Nat.ltb_lt in D2. split; assumption.
Qed.

(** The shape of RFC 9204 B.2: two entries inserted, Required Insert
    Count 2, Base 0, two post-base references. *)
Example qsection_b2 :
  qsection_verdict (mkQProfile true)
    (do_insert (do_insert (mkDQTable 220 220 [] 0 0) ([x61], [x62]))
       ([x63], [x64]))
    2 0 [LDynamic true 0; LDynamic true 1]
  = SecOk.
Proof. vm_compute. reflexivity. Qed.

Example qsection_blocked_before_lines :
  qsection_verdict (mkQProfile true) (mkDQTable 220 220 [] 0 0) 2 0 [LStatic 1000]
  = SecBlocked.
Proof. vm_compute. reflexivity. Qed.

(** ** Blocked streams on a connection (T05)

    [blocked_verdict] compares a given number of blocked streams with the
    promise of SETTINGS_QPACK_BLOCKED_STREAMS.  Until the third external
    review (T05) that number was the cross-check driver's: it passed 1
    and stopped at the first blocked section.  Here it is the model's,
    computed from the connection's history: the decoder keeps the
    sections it could not decode yet, in arrival order, each with its
    stream, its Required Insert Count and an opaque tag the caller uses to
    find the section again.  A stream counts once however many of its
    sections are waiting (§2.1.2 limits streams, not sections); and a
    section is released once the Insert Count reaches its Required Insert
    Count and no earlier section of the same stream is still waiting --
    a stream's data is read in order. *)
Record qpend := mkQPend { qp_sid : nat; qp_ric : nat; qp_tag : nat }.

Definition blocked_streams (pend : list qpend) : list nat :=
  nodup Nat.eq_dec (map qp_sid pend).

Definition blocked_count (pend : list qpend) : nat := length (blocked_streams pend).

(** A section that [qsection_verdict] found blocked joins the waiting
    list, unless that makes more blocked streams than promised:
    [None] is QPACK_DECOMPRESSION_FAILED. *)
Definition block_section (promised : nat) (pend : list qpend) (s : qpend)
  : option (list qpend) :=
  let pend' := pend ++ [s] in
  match blocked_verdict promised (blocked_count pend') with
  | None => Some pend'
  | Some _ => None
  end.

(** After the Insert Count has grown to [ins]: the sections released, in
    order, and the ones still waiting. *)
Fixpoint unblock_from (ins : nat) (held : list nat) (pend : list qpend)
  : list qpend * list qpend :=
  match pend with
  | [] => ([], [])
  | s :: pend' =>
      if Nat.leb (qp_ric s) ins && negb (existsb (Nat.eqb (qp_sid s)) held) then
        let (r, w) := unblock_from ins held pend' in (s :: r, w)
      else
        let (r, w) := unblock_from ins (qp_sid s :: held) pend' in (r, s :: w)
  end.

Definition unblock (ins : nat) (pend : list qpend) : list qpend * list qpend :=
  unblock_from ins [] pend.

Lemma blocked_count_le pend pend' :
  incl (map qp_sid pend) (map qp_sid pend') -> blocked_count pend <= blocked_count pend'.
Proof.
  intros I. unfold blocked_count, blocked_streams.
  apply NoDup_incl_length; [apply NoDup_nodup|].
  intros a A. apply nodup_In. apply I. apply (nodup_In Nat.eq_dec). exact A.
Qed.

(** The promise holds after every accepted block. *)
Theorem block_section_within_promise promised pend s pend' :
  block_section promised pend s = Some pend' -> blocked_count pend' <= promised.
Proof.
  unfold block_section, blocked_verdict.
  destruct (Nat.leb (blocked_count (pend ++ [s])) promised) eqn:L; [|discriminate].
  intros E. injection E as <-. apply Nat.leb_le, L.
Qed.

(** A stream already waiting counts once: another of its sections never
    makes the count grow. *)
Theorem same_stream_counts_once pend s :
  In (qp_sid s) (map qp_sid pend) -> blocked_count (pend ++ [s]) = blocked_count pend.
Proof.
  intros I. apply Nat.le_antisymm; apply blocked_count_le; intros a A;
    rewrite map_app in *; cbn [map] in *.
  - apply in_app_or in A as [A|[<-|[]]]; [exact A|exact I].
  - apply in_or_app. left. exact A.
Qed.

Lemma nodup_snoc l x :
  ~ In x l -> nodup Nat.eq_dec (l ++ [x]) = nodup Nat.eq_dec l ++ [x].
Proof.
  induction l as [|a l IH]; intros N; [reflexivity|].
  cbn [app nodup]. assert (Nx : ~ In x l) by (intros H; apply N; right; exact H).
  destruct (in_dec Nat.eq_dec a (l ++ [x])) as [A|A];
    destruct (in_dec Nat.eq_dec a l) as [B|B].
  - exact (IH Nx).
  - exfalso. apply in_app_or in A as [A|[E|[]]]; [exact (B A)|]. apply N. left. symmetry. exact E.
  - exfalso. apply A. apply in_or_app. left. exact B.
  - cbn [app]. rewrite (IH Nx). reflexivity.
Qed.

(** A new stream counts one more ... *)
Theorem new_stream_counts_one pend s :
  ~ In (qp_sid s) (map qp_sid pend) -> blocked_count (pend ++ [s]) = S (blocked_count pend).
Proof.
  intros N. unfold blocked_count, blocked_streams. rewrite map_app. cbn [map].
  rewrite (nodup_snoc _ _ N), length_app. cbn [length]. lia.
Qed.

(** ... so with the promise used up, a section on a new stream that
    blocks is a connection error, and one on a stream already waiting
    is not. *)
Theorem one_stream_too_many promised pend s :
  blocked_count pend = promised -> ~ In (qp_sid s) (map qp_sid pend) ->
  block_section promised pend s = None.
Proof.
  intros C N. unfold block_section, blocked_verdict. rewrite (new_stream_counts_one _ _ N), C.
  rewrite (proj2 (Nat.leb_gt (S promised) promised) (Nat.lt_succ_diag_r _)). reflexivity.
Qed.

Theorem same_stream_within_promise promised pend s :
  blocked_count pend <= promised -> In (qp_sid s) (map qp_sid pend) ->
  block_section promised pend s = Some (pend ++ [s]).
Proof.
  intros C I. unfold block_section, blocked_verdict. rewrite (same_stream_counts_once _ _ I).
  apply Nat.leb_le in C. rewrite C. reflexivity.
Qed.

(** A decoder that promised zero blocked streams accepts no blocked
    section at all, whatever is already waiting. *)
Theorem zero_promise_blocks_nothing pend s : block_section 0 pend s = None.
Proof.
  unfold block_section, blocked_verdict.
  assert (P : 0 < blocked_count (pend ++ [s])).
  { unfold blocked_count, blocked_streams.
    destruct (nodup Nat.eq_dec (map qp_sid (pend ++ [s]))) eqn:E; [|cbn; lia].
    exfalso. assert (In (qp_sid s) (nodup Nat.eq_dec (map qp_sid (pend ++ [s])))) as H.
    { apply nodup_In. rewrite map_app. apply in_or_app. right. left. reflexivity. }
    rewrite E in H. exact H. }
  destruct (blocked_count (pend ++ [s])); [lia|reflexivity].
Qed.

Lemma unblock_from_parts ins held pend :
  forall s, In s pend <-> In s (fst (unblock_from ins held pend)) \/ In s (snd (unblock_from ins held pend)).
Proof.
  revert held. induction pend as [|x pend IH]; intros held s; cbn [unblock_from]; [cbn; tauto|].
  destruct (Nat.leb (qp_ric x) ins && negb (existsb (Nat.eqb (qp_sid x)) held)).
  - specialize (IH held s). destruct (unblock_from ins held pend) as [r w]. cbn in *. tauto.
  - specialize (IH (qp_sid x :: held) s). destruct (unblock_from ins (qp_sid x :: held) pend) as [r w].
    cbn in *. tauto.
Qed.

Lemma unblock_from_released ins held pend s :
  In s (fst (unblock_from ins held pend)) -> qp_ric s <= ins.
Proof.
  revert held. induction pend as [|x pend IH]; intros held; cbn [unblock_from]; [intros []|].
  destruct (Nat.leb (qp_ric x) ins && negb (existsb (Nat.eqb (qp_sid x)) held)) eqn:B.
  - apply andb_prop in B as [B _]. apply Nat.leb_le in B.
    specialize (IH held). destruct (unblock_from ins held pend) as [r w]. cbn in *.
    intros [<-|I]; [exact B|exact (IH I)].
  - specialize (IH (qp_sid x :: held)). destruct (unblock_from ins (qp_sid x :: held) pend) as [r w].
    cbn in *. exact IH.
Qed.

(** Every released section has its Required Insert Count reached, and
    nothing is lost or invented: the released and the still-waiting
    sections are exactly the waiting list. *)
Theorem unblock_released ins pend s :
  In s (fst (unblock ins pend)) -> qp_ric s <= ins.
Proof. apply unblock_from_released. Qed.

Theorem unblock_partition ins pend s :
  In s pend <-> In s (fst (unblock ins pend)) \/ In s (snd (unblock ins pend)).
Proof. apply unblock_from_parts. Qed.

(** Releasing never adds a blocked stream. *)
Theorem unblock_count_le ins pend :
  blocked_count (snd (unblock ins pend)) <= blocked_count pend.
Proof.
  apply blocked_count_le. intros a A. apply in_map_iff in A as [s [<- I]].
  apply in_map. apply (unblock_partition ins). right. exact I.
Qed.

(** A section whose Required Insert Count is not reached stays. *)
Theorem unblock_keeps_unreached ins pend s :
  In s pend -> ins < qp_ric s -> In s (snd (unblock ins pend)).
Proof.
  intros I L. apply (unblock_partition ins) in I as [R|W]; [|exact W].
  apply unblock_released in R. lia.
Qed.

Example unblock_in_stream_order :
  unblock 2 [mkQPend 4 3 0; mkQPend 4 1 1; mkQPend 8 2 2]
  = ([mkQPend 8 2 2], [mkQPend 4 3 0; mkQPend 4 1 1]).
Proof. reflexivity. Qed.

Example two_streams_over_one :
  block_section 1 [mkQPend 4 2 0] (mkQPend 8 2 1) = None
  /\ block_section 1 [mkQPend 4 2 0] (mkQPend 4 3 1) = Some [mkQPend 4 2 0; mkQPend 4 3 1].
Proof. split; reflexivity. Qed.

(** ** Scheduling every field section of a connection (U02)

    [block_section] and [unblock] order the sections already waiting.
    The fourth external review (U02) observed that the decision whether
    an *arriving* section waits was still the cross-check driver's: it
    decoded a section as soon as its Required Insert Count was reached,
    even when an earlier section of the same stream was still waiting --
    out of stream order.  [qsch_step] makes that decision part of the
    model.  An arriving section is decoded at once only if its Required
    Insert Count has been reached (§2.1.2: it is not blocked,
    [qsection_blocked_iff]) and no section of its stream is waiting;
    otherwise it joins the waiting list ([block_section]).  An insert on
    the encoder stream raises the Insert Count and releases what
    [unblock] releases.

    Over every sequence of events ([qsch_run]) the delivered sections and
    the waiting ones together are exactly the arrivals: per stream, in
    arrival order ([qsch_run_stream_order]), and as a multiset
    ([qsch_run_permutation]) -- nothing is lost, duplicated or reordered
    within a stream; every delivered section had its Required Insert
    Count reached ([qsch_run_delivered_reached]); and the promise of
    SETTINGS_QPACK_BLOCKED_STREAMS holds in every state
    ([qsch_run_within_promise]). *)
Inductive qev := QSection (s : qpend) | QInsert.

Record qsched := mkQSched { qs_ins : nat; qs_pend : list qpend; qs_done : list qpend }.

Definition qsc0 (ins : nat) : qsched := mkQSched ins [] [].

Definition decodable_now (st : qsched) (s : qpend) : bool :=
  Nat.leb (qp_ric s) (qs_ins st) && negb (existsb (Nat.eqb (qp_sid s)) (map qp_sid (qs_pend st))).

Definition qsch_step (promised : nat) (st : qsched) (ev : qev) : option qsched :=
  match ev with
  | QInsert =>
      let ins := S (qs_ins st) in
      let (r, w) := unblock ins (qs_pend st) in
      Some (mkQSched ins w (qs_done st ++ r))
  | QSection s =>
      if decodable_now st s then Some (mkQSched (qs_ins st) (qs_pend st) (qs_done st ++ [s]))
      else match block_section promised (qs_pend st) s with
           | Some p => Some (mkQSched (qs_ins st) p (qs_done st))
           | None => None                       (** QPACK_DECOMPRESSION_FAILED *)
           end
  end.

Fixpoint qsch_run (promised : nat) (st : qsched) (evs : list qev) : option qsched :=
  match evs with
  | [] => Some st
  | ev :: evs' =>
      match qsch_step promised st ev with
      | Some st' => qsch_run promised st' evs'
      | None => None
      end
  end.

Definition arrivals (evs : list qev) : list qpend :=
  flat_map (fun ev => match ev with QSection s => [s] | QInsert => [] end) evs.

Definition of_stream (k : nat) (l : list qpend) : list qpend :=
  filter (fun s => Nat.eqb (qp_sid s) k) l.

(** The two lemmas behind stream order: a stream already held back
    releases nothing, and per stream the released sections are a prefix
    of its waiting ones. *)
Lemma unblock_from_held ins held pend k :
  In k held -> of_stream k (fst (unblock_from ins held pend)) = [].
Proof.
  revert held. induction pend as [|x pend IH]; intros held H; [reflexivity|].
  cbn [unblock_from].
  destruct (Nat.leb (qp_ric x) ins && negb (existsb (Nat.eqb (qp_sid x)) held)) eqn:B.
  - specialize (IH held H). destruct (unblock_from ins held pend) as [r w]. cbn in *.
    destruct (Nat.eqb (qp_sid x) k) eqn:E; [|exact IH].
    exfalso. apply andb_prop in B as [_ B]. apply negb_true_iff in B.
    apply Nat.eqb_eq in E. subst k.
    assert (existsb (Nat.eqb (qp_sid x)) held = true) as T
      by (apply existsb_exists; exists (qp_sid x); split; [exact H|apply Nat.eqb_refl]).
    congruence.
  - specialize (IH (qp_sid x :: held) (or_intror H)).
    destruct (unblock_from ins (qp_sid x :: held) pend) as [r w]. exact IH.
Qed.

Lemma unblock_from_stream ins held pend k :
  of_stream k pend
  = of_stream k (fst (unblock_from ins held pend)) ++ of_stream k (snd (unblock_from ins held pend)).
Proof.
  revert held. induction pend as [|x pend IH]; intros held; [reflexivity|].
  cbn [unblock_from].
  destruct (Nat.leb (qp_ric x) ins && negb (existsb (Nat.eqb (qp_sid x)) held)).
  - specialize (IH held). destruct (unblock_from ins held pend) as [r w]. cbn in *.
    destruct (Nat.eqb (qp_sid x) k); [cbn; f_equal|]; exact IH.
  - specialize (IH (qp_sid x :: held)).
    pose proof (unblock_from_held ins (qp_sid x :: held) pend (qp_sid x) (or_introl eq_refl)) as Hd.
    destruct (unblock_from ins (qp_sid x :: held) pend) as [r w]. cbn [fst snd] in *.
    unfold of_stream in *. cbn [filter].
    destruct (Nat.eqb (qp_sid x) k) eqn:E.
    + apply Nat.eqb_eq in E. subst k. rewrite IH, Hd. reflexivity.
    + exact IH.
Qed.

Lemma unblock_from_perm ins held pend :
  Permutation pend (fst (unblock_from ins held pend) ++ snd (unblock_from ins held pend)).
Proof.
  revert held. induction pend as [|x pend IH]; intros held; [constructor|].
  cbn [unblock_from].
  destruct (Nat.leb (qp_ric x) ins && negb (existsb (Nat.eqb (qp_sid x)) held)).
  - specialize (IH held). destruct (unblock_from ins held pend) as [r w]. cbn in *.
    constructor. exact IH.
  - specialize (IH (qp_sid x :: held)).
    destruct (unblock_from ins (qp_sid x :: held) pend) as [r w]. cbn in *.
    apply Permutation_cons_app. exact IH.
Qed.

(** The invariant of a schedule after the arrivals [arr]. *)
Definition qs_inv (promised : nat) (arr : list qpend) (st : qsched) : Prop :=
  blocked_count (qs_pend st) <= promised
  /\ (forall k, of_stream k arr = of_stream k (qs_done st) ++ of_stream k (qs_pend st))
  /\ Permutation arr (qs_done st ++ qs_pend st)
  /\ (forall s, In s (qs_done st) -> qp_ric s <= qs_ins st).

Lemma of_stream_app k l1 l2 : of_stream k (l1 ++ l2) = of_stream k l1 ++ of_stream k l2.
Proof. apply filter_app. Qed.

Lemma of_stream_absent k l :
  existsb (Nat.eqb k) (map qp_sid l) = false -> of_stream k l = [].
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map existsb of_stream filter].
  intros H. apply orb_false_iff in H as [H1 H2].
  rewrite Nat.eqb_sym in H1. unfold of_stream in IH. rewrite H1. exact (IH H2).
Qed.

Lemma qsch_step_inv promised arr st ev st' :
  qs_inv promised arr st -> qsch_step promised st ev = Some st' ->
  qs_inv promised (arr ++ match ev with QSection s => [s] | QInsert => [] end) st'.
Proof.
  unfold qs_inv. intros (C & O & P & R). destruct ev as [s|]; cbn [qsch_step].
  - destruct (decodable_now st s) eqn:D.
    + intros E. injection E as <-. unfold decodable_now in D.
      apply andb_prop in D as [D1 D2]. apply negb_true_iff in D2. apply Nat.leb_le in D1.
      cbn -[of_stream blocked_count app arrivals]. split; [exact C|]. split; [|split].
      * intros k. rewrite !of_stream_app, O.
        destruct (Nat.eqb (qp_sid s) k) eqn:E.
        -- apply Nat.eqb_eq in E. subst k. rewrite (of_stream_absent _ _ D2).
           cbn [of_stream filter]. rewrite Nat.eqb_refl. rewrite !app_nil_r. reflexivity.
        -- cbn [of_stream filter]. rewrite E. rewrite !app_nil_r. reflexivity.
      * rewrite <- app_assoc. rewrite (Permutation_app_comm [s] (qs_pend st)), app_assoc.
        apply Permutation_app_tail. exact P.
      * intros x I. apply in_app_or in I as [I|[<-|[]]]; [exact (R x I)|exact D1].
    + destruct (block_section promised (qs_pend st) s) as [p|] eqn:B; [|discriminate].
      intros E. injection E as <-. cbn -[of_stream blocked_count app arrivals].
      assert (Ep : p = qs_pend st ++ [s])
        by (unfold block_section in B; destruct (blocked_verdict _ _); [discriminate|];
            injection B as <-; reflexivity).
      split; [exact (block_section_within_promise _ _ _ _ B)|]. subst p.
      split; [|split].
      * intros k. rewrite !of_stream_app, O, app_assoc. reflexivity.
      * rewrite app_assoc. apply Permutation_app_tail. exact P.
      * exact R.
  - unfold unblock. pose proof (unblock_from_stream (S (qs_ins st)) [] (qs_pend st)) as Os.
    pose proof (unblock_from_perm (S (qs_ins st)) [] (qs_pend st)) as Pm.
    pose proof (unblock_count_le (S (qs_ins st)) (qs_pend st)) as Cl. unfold unblock in Cl.
    assert (Rl : forall x, In x (fst (unblock_from (S (qs_ins st)) [] (qs_pend st))) ->
                           qp_ric x <= S (qs_ins st)) by apply unblock_from_released.
    destruct (unblock_from (S (qs_ins st)) [] (qs_pend st)) as [r w]. cbn [fst snd] in *.
    intros E. injection E as <-. cbn -[of_stream blocked_count app arrivals]. rewrite app_nil_r.
    split; [lia|]. split; [|split].
    + intros k. rewrite O, Os, of_stream_app, app_assoc. reflexivity.
    + rewrite <- app_assoc. eapply Permutation_trans; [exact P|].
      apply Permutation_app_head. exact Pm.
    + intros x I. apply in_app_or in I as [I|I]; [specialize (R x I); lia|exact (Rl x I)].
Qed.

Theorem qsch_run_inv promised arr st evs st' :
  qs_inv promised arr st -> qsch_run promised st evs = Some st' ->
  qs_inv promised (arr ++ arrivals evs) st'.
Proof.
  revert arr st. induction evs as [|ev evs IH]; intros arr st I H.
  - cbn in H. injection H as <-. rewrite app_nil_r. exact I.
  - cbn [qsch_run] in H. destruct (qsch_step promised st ev) as [st1|] eqn:S; [|discriminate].
    pose proof (qsch_step_inv _ _ _ _ _ I S) as I1.
    specialize (IH _ _ I1 H). cbn [arrivals flat_map]. rewrite app_assoc. exact IH.
Qed.

Lemma qsc0_inv promised ins : qs_inv promised [] (qsc0 ins).
Proof.
  split; [cbn; lia|]. split; [reflexivity|]. split; [constructor|]. intros s [].
Qed.

Theorem qsch_run_stream_order promised ins evs st k :
  qsch_run promised (qsc0 ins) evs = Some st ->
  of_stream k (arrivals evs) = of_stream k (qs_done st) ++ of_stream k (qs_pend st).
Proof. intros H. exact (proj1 (proj2 (qsch_run_inv _ _ _ _ _ (qsc0_inv promised ins) H)) k). Qed.

Theorem qsch_run_permutation promised ins evs st :
  qsch_run promised (qsc0 ins) evs = Some st ->
  Permutation (arrivals evs) (qs_done st ++ qs_pend st).
Proof. intros H. exact (proj1 (proj2 (proj2 (qsch_run_inv _ _ _ _ _ (qsc0_inv promised ins) H)))). Qed.

Theorem qsch_run_within_promise promised ins evs st :
  qsch_run promised (qsc0 ins) evs = Some st -> blocked_count (qs_pend st) <= promised.
Proof. intros H. exact (proj1 (qsch_run_inv _ _ _ _ _ (qsc0_inv promised ins) H)). Qed.

Theorem qsch_run_delivered_reached promised ins evs st s :
  qsch_run promised (qsc0 ins) evs = Some st -> In s (qs_done st) -> qp_ric s <= qs_ins st.
Proof. intros H. exact (proj2 (proj2 (proj2 (qsch_run_inv _ _ _ _ _ (qsc0_inv promised ins) H))) s). Qed.

(** Delivered order within a stream is arrival order: the delivered
    sections of stream [k] are a prefix of its arrivals. *)
Corollary qsch_run_delivered_prefix promised ins evs st k :
  qsch_run promised (qsc0 ins) evs = Some st ->
  exists rest, of_stream k (arrivals evs) = of_stream k (qs_done st) ++ rest.
Proof. intros H. exists (of_stream k (qs_pend st)). exact (qsch_run_stream_order _ _ _ _ k H). Qed.

(** The case the review pointed at: a later section of a stream whose
    earlier section waits is not decoded first, even though its own
    Required Insert Count is already reached. *)
Example qs_stream_order_kept :
  qsch_run 1 (qsc0 1) [QSection (mkQPend 4 3 0); QSection (mkQPend 4 0 1)]
  = Some (mkQSched 1 [mkQPend 4 3 0; mkQPend 4 0 1] []).
Proof. reflexivity. Qed.

(** For [H3Msg.h3_outcome_q] (U01): a blocked section stops being blocked
    once the Insert Count reaches its Required Insert Count, and the
    lines play no part in it. *)
Theorem qsection_unblocks p t t' ric base ls :
  qsection_verdict p t ric base ls = SecBlocked -> ric <= dq_inserted t' ->
  qsection_verdict p t' ric base ls <> SecBlocked.
Proof.
  intros _ L B. apply qsection_blocked_iff in B. lia.
Qed.
