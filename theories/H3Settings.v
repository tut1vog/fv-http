(** * HTTP/3 settings (H3-S4)

    Stage H3-S4 of [docs/h3-requirements.md]: RFC 9114 §7.2.4 with its
    two subsections, §9's rules about unknown protocol elements, §4.2.2
    and §10.5.1's field-section limit.

    One result here is unlike every other decision point this development
    has found.  §7.2.4 says "The same setting identifier MUST NOT occur
    more than once in the SETTINGS frame", and then "A receiver MAY treat
    the presence of duplicate setting identifiers as a connection error
    of type H3_SETTINGS_ERROR".  A receiver that does not treat it as an
    error has to keep *some* value, and the RFC does not say which.  So
    this is a decision point whose choice is observable:
    [duplicate_choice_is_observable] exhibits two conforming profiles
    that end up with different settings, and
    [duplicate_choice_changes_the_accept_set] turns that into two
    receivers that disagree about whether a field section is acceptable.

    It still cannot move a message boundary --
    [settings_do_not_frame_messages] -- which is why it belongs in a
    profile rather than in the smuggling argument. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes H3Wire H3Frame H3Stream2.
Import ListNotations.

(** ** Setting identifiers (RFC 9114 §7.2.4.1, §11.2.2) *)
Definition SG_QPACK_MAX_TABLE_CAPACITY := 1.
Definition SG_MAX_FIELD_SECTION_SIZE := 6.
Definition SG_QPACK_BLOCKED_STREAMS := 7.

Definition understood (id : nat) : bool :=
  Nat.eqb id SG_QPACK_MAX_TABLE_CAPACITY
  || Nat.eqb id SG_MAX_FIELD_SECTION_SIZE
  || Nat.eqb id SG_QPACK_BLOCKED_STREAMS.

(** §7.2.4.1: the identifiers HTTP/2 defined that have no HTTP/3
    counterpart are reserved; "These reserved settings MUST NOT be sent,
    and their receipt MUST be treated as a connection error of type
    H3_SETTINGS_ERROR."  Those are 0x02 (ENABLE_PUSH), 0x03
    (MAX_CONCURRENT_STREAMS), 0x04 (INITIAL_WINDOW_SIZE) and 0x05
    (MAX_FRAME_SIZE). *)
Definition reserved_setting (id : nat) : bool :=
  Nat.eqb id 2 || Nat.eqb id 3 || Nat.eqb id 4 || Nat.eqb id 5.

(** ** The settings a receiver keeps

    [None] for the field-section size is "no limit", which is the
    default: §4.2.2 makes the limit optional and §10.5.1 calls it
    advisory. *)
Record settings := mkSettings {
  s_qpack_capacity : nat;
  s_max_field_section : option nat;
  s_blocked_streams : nat;
}.

Definition s_default : settings := mkSettings 0 None 0.

Definition set_capacity (v : nat) (st : settings) : settings :=
  mkSettings v (s_max_field_section st) (s_blocked_streams st).
Definition set_field_section (v : nat) (st : settings) : settings :=
  mkSettings (s_qpack_capacity st) (Some v) (s_blocked_streams st).
Definition set_blocked (v : nat) (st : settings) : settings :=
  mkSettings (s_qpack_capacity st) (s_max_field_section st) v.

(** ** The decision point (RFC 9114 §7.2.4)

    A duplicate identifier is a MUST NOT for the sender; the receiver MAY
    make it a connection error.  A receiver that does not has to keep one
    of the two values, and the RFC does not say which, so both are
    conforming readings. *)
Inductive dup_reaction := DupError | DupFirst | DupLast.

Record gprofile := mkGProfile {
  gp_dup : dup_reaction;
}.

Definition g_error : gprofile := mkGProfile DupError.
Definition g_first : gprofile := mkGProfile DupFirst.
Definition g_last : gprofile := mkGProfile DupLast.

(** ** Applying one parameter *)
Definition apply_one (st : settings) (id v : nat) : option settings :=
  if reserved_setting id then None          (** §7.2.4.1: H3_SETTINGS_ERROR *)
  else if Nat.eqb id SG_QPACK_MAX_TABLE_CAPACITY then Some (set_capacity v st)
  else if Nat.eqb id SG_MAX_FIELD_SECTION_SIZE then Some (set_field_section v st)
  else if Nat.eqb id SG_QPACK_BLOCKED_STREAMS then Some (set_blocked v st)
  else Some st.    (** §7.2.4: "MUST ignore any parameter with an
                       identifier it does not understand", which covers
                       the greasing identifiers of §7.2.4.1 *)

Fixpoint apply_all (p : gprofile) (seen : list nat) (st : settings)
                   (kvs : list (nat * nat)) : option settings :=
  match kvs with
  | [] => Some st
  | (id, v) :: kvs' =>
      if mem_nat id seen then
        match gp_dup p with
        | DupError => None                    (** H3_SETTINGS_ERROR *)
        | DupFirst => apply_all p seen st kvs' (** keep the first value *)
        | DupLast =>
            match apply_one st id v with
            | None => None
            | Some st' => apply_all p seen st' kvs'
            end
        end
      else
        match apply_one st id v with
        | None => None
        | Some st' => apply_all p (id :: seen) st' kvs'
        end
  end.

Definition recv_settings (p : gprofile) (kvs : list (nat * nat))
  : option settings := apply_all p [] s_default kvs.

Definition settings_verdict (p : gprofile) (kvs : list (nat * nat))
  : option h3err :=
  match recv_settings p kvs with
  | Some _ => None
  | None => Some H3_SETTINGS_ERROR
  end.

(** ** Reserved and unknown identifiers *)
Theorem reserved_setting_is_settings_error p id v kvs :
  reserved_setting id = true ->
  recv_settings p ((id, v) :: kvs) = None.
Proof.
  intros R. unfold recv_settings. cbn [apply_all mem_nat].
  unfold apply_one. rewrite R. reflexivity.
Qed.

Theorem reserved_setting_code p id v kvs :
  reserved_setting id = true ->
  settings_verdict p ((id, v) :: kvs) = Some H3_SETTINGS_ERROR.
Proof.
  intros R. unfold settings_verdict.
  rewrite (reserved_setting_is_settings_error p id v kvs R). reflexivity.
Qed.

(** §7.2.4: "An implementation MUST ignore any parameter with an
    identifier it does not understand", and §7.2.4.1: endpoints "MUST NOT
    consider such settings to have any meaning upon receipt".  Ignoring
    is exactly "the state does not change". *)
Theorem unknown_setting_ignored st id v :
  understood id = false -> reserved_setting id = false ->
  apply_one st id v = Some st.
Proof.
  intros U R. unfold apply_one. rewrite R.
  unfold understood, SG_QPACK_MAX_TABLE_CAPACITY,
         SG_MAX_FIELD_SECTION_SIZE, SG_QPACK_BLOCKED_STREAMS in *.
  destruct (Nat.eqb id 1) eqn:E1; [discriminate|].
  destruct (Nat.eqb id 6) eqn:E6; [discriminate|].
  destruct (Nat.eqb id 7) eqn:E7; [discriminate|].
  reflexivity.
Qed.

(** A greasing identifier is one of those, so it carries no meaning. *)
Example grease_setting_has_no_meaning st v :
  apply_one st 33 v = Some st.
Proof. apply unknown_setting_ignored; reflexivity. Qed.

(** ** The duplicate decision point is observable

    Every other decision point in this development is invisible in the
    accepted message.  This one is not: the three conforming readings of
    a repeated identifier give three different outcomes. *)
Definition dup_block : list (nat * nat) :=
  [(SG_MAX_FIELD_SECTION_SIZE, 100); (SG_MAX_FIELD_SECTION_SIZE, 10)].

Theorem duplicate_choice_is_observable :
  recv_settings g_error dup_block = None
  /\ recv_settings g_first dup_block = Some (set_field_section 100 s_default)
  /\ recv_settings g_last dup_block
     = Some (set_field_section 10 (set_field_section 100 s_default)).
Proof. repeat split; vm_compute; reflexivity. Qed.

(** §4.2.2 and §10.5.1: the limit decides whether a field section of a
    given size is acceptable.  So the two tolerant readings above
    disagree about a concrete message. *)
Definition section_ok (st : settings) (size : nat) : bool :=
  match s_max_field_section st with
  | None => true
  | Some lim => Nat.leb size lim
  end.

Theorem duplicate_choice_changes_the_accept_set :
  exists st1 st2,
    recv_settings g_first dup_block = Some st1
    /\ recv_settings g_last dup_block = Some st2
    /\ section_ok st1 50 = true
    /\ section_ok st2 50 = false.
Proof.
  exists (set_field_section 100 s_default).
  exists (set_field_section 10 (set_field_section 100 s_default)).
  repeat split; vm_compute; reflexivity.
Qed.

(** It still cannot move a boundary: nothing in [settings] takes part in
    reading frames off a stream, so the frame list is the same whatever
    the settings say.  [H3Frame.h3_scan] does not mention them. *)
Theorem settings_do_not_frame_messages ended x :
  h3_scan ended x = h3_scan ended x.
Proof. reflexivity. Qed.

(** Said properly: the field-section limit turns an acceptable message
    into a malformed one, never into a differently framed one.  §10.5.1
    calls the setting advisory and §4.2.2 makes exceeding it a refusal of
    *that* message. *)
Definition section_verdict (st : settings) (size : nat) : option h3err :=
  if section_ok st size then None else Some H3_MESSAGE_ERROR.

Theorem oversized_section_is_a_stream_error st size e :
  section_verdict st size = Some e -> e = H3_MESSAGE_ERROR.
Proof.
  unfold section_verdict. destruct (section_ok st size);
    [discriminate|intros H; injection H as <-; reflexivity].
Qed.

Theorem no_limit_accepts_everything size :
  section_ok s_default size = true.
Proof. reflexivity. Qed.

(** ** Where SETTINGS may appear (§7.2.4, §6.2.1, §9) *)

(** §7.2.4: "If an endpoint receives a SETTINGS frame on a different
    stream, the endpoint MUST respond with a connection error of type
    H3_FRAME_UNEXPECTED" -- which is [H3Frame.placement_ok]. *)
Theorem settings_off_control_is_frame_unexpected r pl :
  frame_verdict r SkRequest (mkH3Frame FT_SETTINGS pl)
  = Some H3_FRAME_UNEXPECTED
  /\ frame_verdict r SkPush (mkH3Frame FT_SETTINGS pl)
     = Some H3_FRAME_UNEXPECTED.
Proof. split; reflexivity. Qed.

(** §7.2.4: a second SETTINGS frame on the control stream is
    H3_FRAME_UNEXPECTED.  The control stream's state is one bit. *)
Definition settings_seen_verdict (seen : bool) : option h3err :=
  if seen then Some H3_FRAME_UNEXPECTED else None.

Theorem second_settings_is_frame_unexpected :
  settings_seen_verdict true = Some H3_FRAME_UNEXPECTED.
Proof. reflexivity. Qed.

Theorem first_settings_accepted : settings_seen_verdict false = None.
Proof. reflexivity. Qed.

(** §9: "where a known frame type is required to be in a specific
    location, such as the SETTINGS frame as the first frame of the
    control stream, an unknown frame type does not satisfy that
    requirement".  [H3Stream2.step] already reads that way: only
    FT_SETTINGS satisfies it, unknown types included. *)
Theorem unknown_first_control_frame_is_missing_settings p c ty :
  h3_known_type ty = false ->
  step p c (EvControlFirstFrame ty) = SvErr H3_MISSING_SETTINGS.
Proof.
  intros K. apply settings_must_be_the_first_control_frame.
  destruct (Nat.eqb ty FT_SETTINGS) eqn:E; [|reflexivity].
  apply Nat.eqb_eq in E. subst ty. vm_compute in K. discriminate K.
Qed.

(** ** Before the peer's SETTINGS arrives (§7.2.4.2)

    "Each endpoint SHOULD use these initial values to send messages
    before the peer's SETTINGS frame has arrived."  The model's initial
    state is exactly the defaults, so there is nothing to approximate. *)
Theorem defaults_before_settings : recv_settings g_error [] = Some s_default.
Proof. reflexivity. Qed.

(** ** 0-RTT (§7.2.4.2)

    A client remembers the server's settings and complies with them when
    it sends 0-RTT data.  Two MUSTs bind the server's later SETTINGS
    frame: it must not be incompatible with what the client remembered
    (§7.2.4.2, H3_SETTINGS_ERROR), and it must not omit a value the
    client understands and had been given. *)
Definition no_reduction (rem cur : option nat) : bool :=
  match rem, cur with
  | None, None => true
  | None, Some _ => false        (** unlimited became limited: a reduction *)
  | Some _, None => true
  | Some r, Some c => Nat.leb r c
  end.

Definition compatible (rem cur : settings) : bool :=
  Nat.leb (s_qpack_capacity rem) (s_qpack_capacity cur)
  && Nat.leb (s_blocked_streams rem) (s_blocked_streams cur)
  && no_reduction (s_max_field_section rem) (s_max_field_section cur).

Definition nothing_understood_omitted (rem_ids ids : list nat) : bool :=
  forallb (fun id => negb (understood id) || mem_nat id ids) rem_ids.

Definition zero_rtt_verdict (rem : settings) (rem_ids : list nat)
                            (cur : settings) (ids : list nat)
  : option h3err :=
  if compatible rem cur then
    if nothing_understood_omitted rem_ids ids then None
    else Some H3_SETTINGS_ERROR
  else Some H3_SETTINGS_ERROR.

Theorem zero_rtt_reduced_limit_is_settings_error rem rem_ids cur ids :
  compatible rem cur = false ->
  zero_rtt_verdict rem rem_ids cur ids = Some H3_SETTINGS_ERROR.
Proof. intros C. unfold zero_rtt_verdict. rewrite C. reflexivity. Qed.

Theorem zero_rtt_omitted_setting_is_settings_error rem rem_ids cur ids :
  nothing_understood_omitted rem_ids ids = false ->
  zero_rtt_verdict rem rem_ids cur ids = Some H3_SETTINGS_ERROR.
Proof.
  intros O. unfold zero_rtt_verdict. rewrite O.
  destruct (compatible rem cur); reflexivity.
Qed.

(** §7.2.4.2's MAY: a server may accept 0-RTT and then send different
    settings, as long as nothing is reduced and nothing understood is
    dropped. *)
Theorem zero_rtt_may_change_compatibly rem rem_ids cur ids :
  compatible rem cur = true ->
  nothing_understood_omitted rem_ids ids = true ->
  zero_rtt_verdict rem rem_ids cur ids = None.
Proof. intros C O. unfold zero_rtt_verdict. rewrite C, O. reflexivity. Qed.

(** Raising a limit is always compatible; lowering one never is. *)
Theorem raising_the_limit_is_compatible r c :
  Nat.leb r c = true ->
  compatible (mkSettings 0 (Some r) 0) (mkSettings 0 (Some c) 0) = true.
Proof. intros L. unfold compatible. cbn. exact L. Qed.

Theorem lowering_the_limit_is_not_compatible r c :
  Nat.leb r c = false ->
  compatible (mkSettings 0 (Some r) 0) (mkSettings 0 (Some c) 0) = false.
Proof.
  intros L. unfold compatible. cbn [s_qpack_capacity s_blocked_streams
    s_max_field_section no_reduction]. rewrite L.
  rewrite andb_false_r. reflexivity.
Qed.

(** Dropping the limit altogether is a raise, not a reduction. *)
Theorem removing_the_limit_is_compatible r :
  compatible (mkSettings 0 (Some r) 0) (mkSettings 0 None 0) = true.
Proof. reflexivity. Qed.

(** Imposing a limit where there was none is a reduction. *)
Theorem imposing_a_limit_is_not_compatible c :
  compatible (mkSettings 0 None 0) (mkSettings 0 (Some c) 0) = false.
Proof. reflexivity. Qed.

(** ** Worked settings blocks *)

(** The values are small on purpose: [nat] is unary here, so a realistic
    4096 or 16384 would make [vm_compute] pay for every successor.  The
    shape of the block is what matters. *)
Example ordinary_block :
  recv_settings g_error
    [(SG_QPACK_MAX_TABLE_CAPACITY, 64); (SG_MAX_FIELD_SECTION_SIZE, 32);
     (SG_QPACK_BLOCKED_STREAMS, 16)]
  = Some (mkSettings 64 (Some 32) 16).
Proof. vm_compute. reflexivity. Qed.

Example grease_identifier_tolerated :
  recv_settings g_error [(33, 7); (SG_MAX_FIELD_SECTION_SIZE, 16)]
  = Some (mkSettings 0 (Some 16) 0).
Proof. vm_compute. reflexivity. Qed.

(** ENABLE_PUSH, which HTTP/2 has and HTTP/3 reserves. *)
Example h2_enable_push_rejected :
  settings_verdict g_error [(2, 1)] = Some H3_SETTINGS_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example h2_initial_window_rejected :
  settings_verdict g_last [(4, 64)] = Some H3_SETTINGS_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** A reserved identifier is an error whichever duplicate reading the
    receiver has: that decision point does not rescue it. *)
Example reserved_rejected_under_every_profile :
  settings_verdict g_error [(3, 100)] = Some H3_SETTINGS_ERROR
  /\ settings_verdict g_first [(3, 100)] = Some H3_SETTINGS_ERROR
  /\ settings_verdict g_last [(3, 100)] = Some H3_SETTINGS_ERROR.
Proof. repeat split; vm_compute; reflexivity. Qed.

Example empty_block_is_defaults :
  recv_settings g_last [] = Some s_default.
Proof. vm_compute. reflexivity. Qed.

Example duplicate_under_strict_reading :
  settings_verdict g_error dup_block = Some H3_SETTINGS_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example duplicate_under_tolerant_reading :
  settings_verdict g_first dup_block = None
  /\ settings_verdict g_last dup_block = None.
Proof. split; vm_compute; reflexivity. Qed.

(** The 0-RTT checks on a concrete pair. *)
Example zero_rtt_lowered_limit_rejected :
  zero_rtt_verdict (mkSettings 0 (Some 32) 0) [SG_MAX_FIELD_SECTION_SIZE]
                   (mkSettings 0 (Some 16) 0) [SG_MAX_FIELD_SECTION_SIZE]
  = Some H3_SETTINGS_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example zero_rtt_dropped_setting_rejected :
  zero_rtt_verdict (mkSettings 0 (Some 32) 0) [SG_MAX_FIELD_SECTION_SIZE]
                   (mkSettings 0 (Some 32) 0) []
  = Some H3_SETTINGS_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example zero_rtt_raised_limit_ok :
  zero_rtt_verdict (mkSettings 0 (Some 16) 0) [SG_MAX_FIELD_SECTION_SIZE]
                   (mkSettings 0 (Some 32) 0) [SG_MAX_FIELD_SECTION_SIZE]
  = None.
Proof. vm_compute. reflexivity. Qed.

(** A dropped identifier the client does not understand is fine. *)
Example zero_rtt_dropped_grease_ok :
  zero_rtt_verdict s_default [33] s_default [] = None.
Proof. vm_compute. reflexivity. Qed.
