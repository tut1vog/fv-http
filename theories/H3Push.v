(** * Server push in HTTP/3 (H3-S6)

    Stage H3-S6 of [docs/h3-requirements.md]: RFC 9114 §4.6, §7.2.5,
    §7.2.7 and §10.4.

    §7.2.5 has a shape this development has not met before: a MUST whose
    precondition is a SHOULD.  "Clients SHOULD compare the request header
    sections for resources promised multiple times.  If a client receives
    a push ID that has already been promised and detects a mismatch, it
    MUST respond with a connection error of type
    H3_GENERAL_PROTOCOL_ERROR."  A client that does not compare never
    detects anything, so it never owes the error -- and it is still
    conforming.  [comparison_is_a_decision_point] exhibits the two
    readings on the same pair of promises: one tears the connection
    down, the other carries on.  Like §7.2.4's duplicate settings, this
    is a decision point whose choice is observable, and for the same
    reason it belongs in a profile. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Downgrade H2Wire H2Msg H2Push H3Frame
                           H3Stream2 H3Cancel.
Import ListNotations.

(** ** Push state

    [pz_max] is what MAX_PUSH_ID has allowed (§7.2.7), [pz_promised] the
    push IDs a PUSH_PROMISE has used, and [pz_sections] the field section
    each of those carried, which §7.2.5 needs in order to compare. *)
Record pushstate := mkPushState {
  px_max : option nat;
  px_promised : list nat;
  px_sections : list (nat * list field);
}.

Definition px0 : pushstate := mkPushState None [] [].

Definition allowed (st : pushstate) (pid : nat) : bool :=
  match px_max st with
  | None => false              (** §4.6: nothing before a MAX_PUSH_ID frame *)
  | Some m => Nat.leb pid m
  end.

Fixpoint section_of (pid : nat) (l : list (nat * list field))
  : option (list field) :=
  match l with
  | [] => None
  | (k, fl) :: l' => if Nat.eqb pid k then Some fl else section_of pid l'
  end.

Definition field_eqb (f g : field) : bool :=
  bytes_eqb (fst f) (fst g) && bytes_eqb (snd f) (snd g).

Fixpoint fields_eqb (a b : list field) : bool :=
  match a, b with
  | [], [] => true
  | f :: a', g :: b' => field_eqb f g && fields_eqb a' b'
  | _, _ => false
  end.

Lemma fields_eqb_refl a : fields_eqb a a = true.
Proof.
  induction a as [|f a' IH]; [reflexivity|].
  cbn [fields_eqb]. unfold field_eqb.
  rewrite (proj2 (bytes_eqb_eq (fst f) (fst f)) eq_refl).
  rewrite (proj2 (bytes_eqb_eq (snd f) (snd f)) eq_refl).
  cbn [andb]. exact IH.
Qed.

(** ** The decision point (RFC 9114 §7.2.5)
    Whether the client compares the field sections of a repeated promise. *)
Record cmpprofile := mkCmpProfile {
  cp_compare : bool;
}.

Definition cmp_strict : cmpprofile := mkCmpProfile true.
Definition cmp_trusting : cmpprofile := mkCmpProfile false.

(** ** PUSH_PROMISE

    The conditions in the order RFC 9114 states them: who may receive one
    at all (§7.2.5: a client MUST NOT send one, a server treats receipt
    as H3_FRAME_UNEXPECTED; on the control stream it is
    H3_FRAME_UNEXPECTED too), then the push ID against MAX_PUSH_ID
    (§7.2.5, H3_ID_ERROR), then the comparison. *)
Definition promise_verdict (p : cmpprofile) (r : h3role) (sk : skind)
                           (st : pushstate) (pid : nat) (fl : list field)
  : option h3err :=
  match sk with
  | SkRequest =>
      match r with
      | H3Server => Some H3_FRAME_UNEXPECTED
      | H3Client =>
          if negb (allowed st pid) then Some H3_ID_ERROR
          else match section_of pid (px_sections st) with
               | None => None
               | Some old =>
                   if cp_compare p then
                     if fields_eqb old fl then None
                     else Some H3_GENERAL_PROTOCOL_ERROR
                   else None
               end
      end
  | _ => Some H3_FRAME_UNEXPECTED
  end.

Definition record_promise (pid : nat) (fl : list field) (st : pushstate)
  : pushstate :=
  match section_of pid (px_sections st) with
  | Some _ => st
  | None => mkPushState (px_max st) (pid :: px_promised st)
                        ((pid, fl) :: px_sections st)
  end.

(** §7.2.5: "If a PUSH_PROMISE frame is received on the control stream,
    the client MUST respond with a connection error of type
    H3_FRAME_UNEXPECTED", and the same on a push stream (§4.1). *)
Theorem promise_off_request_stream_is_frame_unexpected p r st pid fl :
  promise_verdict p r SkControl st pid fl = Some H3_FRAME_UNEXPECTED
  /\ promise_verdict p r SkPush st pid fl = Some H3_FRAME_UNEXPECTED.
Proof. split; reflexivity. Qed.

(** §7.2.5: "A server MUST treat the receipt of a PUSH_PROMISE frame as a
    connection error of type H3_FRAME_UNEXPECTED." *)
Theorem server_rejects_promise p st pid fl :
  promise_verdict p H3Server SkRequest st pid fl = Some H3_FRAME_UNEXPECTED.
Proof. reflexivity. Qed.

(** §7.2.5 and §4.6: a push ID above what MAX_PUSH_ID advertised, or any
    push ID before a MAX_PUSH_ID frame at all, is H3_ID_ERROR. *)
Theorem promise_above_the_limit_is_id_error p st pid fl :
  allowed st pid = false ->
  promise_verdict p H3Client SkRequest st pid fl = Some H3_ID_ERROR.
Proof. intros A. unfold promise_verdict. rewrite A. reflexivity. Qed.

Theorem promise_before_max_push_id_is_id_error p pid fl :
  promise_verdict p H3Client SkRequest px0 pid fl = Some H3_ID_ERROR.
Proof. apply promise_above_the_limit_is_id_error. reflexivity. Qed.

(** §7.2.5: "A server MAY use the same push ID in multiple PUSH_PROMISE
    frames", provided the field sections match exactly. *)
Theorem repeated_promise_with_equal_sections_ok p st pid fl :
  allowed st pid = true -> section_of pid (px_sections st) = Some fl ->
  promise_verdict p H3Client SkRequest st pid fl = None.
Proof.
  intros A S. unfold promise_verdict. rewrite A. cbn [negb]. rewrite S.
  destruct (cp_compare p); [rewrite fields_eqb_refl|]; reflexivity.
Qed.

(** §7.2.5: a client that compares and finds a mismatch MUST raise
    H3_GENERAL_PROTOCOL_ERROR. *)
Theorem mismatched_repeat_is_general_protocol_error st pid old fl :
  allowed st pid = true -> section_of pid (px_sections st) = Some old ->
  fields_eqb old fl = false ->
  promise_verdict cmp_strict H3Client SkRequest st pid fl
  = Some H3_GENERAL_PROTOCOL_ERROR.
Proof.
  intros A S M. unfold promise_verdict. rewrite A. cbn [negb].
  rewrite S. cbn [cp_compare cmp_strict]. rewrite M. reflexivity.
Qed.

(** A client that does not compare never detects it, so it never owes the
    error.  Both readings conform, and they differ on the same input:
    this is §7.2.5's MUST sitting on top of §7.2.5's SHOULD. *)
Theorem comparison_is_a_decision_point st pid old fl :
  allowed st pid = true -> section_of pid (px_sections st) = Some old ->
  fields_eqb old fl = false ->
  promise_verdict cmp_strict H3Client SkRequest st pid fl
    = Some H3_GENERAL_PROTOCOL_ERROR
  /\ promise_verdict cmp_trusting H3Client SkRequest st pid fl = None.
Proof.
  intros A S M. split.
  - apply (mismatched_repeat_is_general_protocol_error st pid old fl);
      assumption.
  - unfold promise_verdict. rewrite A. cbn [negb]. rewrite S. reflexivity.
Qed.

(** The first promise for a push ID is recorded, and recording is what
    makes a later mismatch detectable. *)
Theorem first_promise_recorded st pid fl :
  section_of pid (px_sections st) = None ->
  section_of pid (px_sections (record_promise pid fl st)) = Some fl.
Proof.
  intros S. unfold record_promise. rewrite S.
  cbn [px_sections section_of]. rewrite Nat.eqb_refl. reflexivity.
Qed.

Theorem recording_keeps_the_first_section st pid fl fl' :
  section_of pid (px_sections st) = Some fl ->
  record_promise pid fl' st = st.
Proof. intros S. unfold record_promise. rewrite S. reflexivity. Qed.

(** ** Push streams (RFC 9114 §4.6)

    "A client MUST treat receipt of a push stream as a connection error of
    type H3_ID_ERROR when no MAX_PUSH_ID frame has been sent or when the
    stream references a push ID that is greater than the maximum push ID."
    A push ID that was never promised is an error for the same reason. *)
Definition push_stream_verdict (r : h3role) (st : pushstate) (pid : nat)
  : option h3err :=
  match r with
  | H3Server => Some H3_STREAM_CREATION_ERROR   (** §6.2.2: only servers push *)
  | H3Client =>
      if negb (allowed st pid) then Some H3_ID_ERROR
      else if mem_nat pid (px_promised st) then None else Some H3_ID_ERROR
  end.

Theorem push_stream_before_max_push_id_is_id_error pid :
  push_stream_verdict H3Client px0 pid = Some H3_ID_ERROR.
Proof. reflexivity. Qed.

Theorem push_stream_above_the_limit_is_id_error st pid :
  allowed st pid = false ->
  push_stream_verdict H3Client st pid = Some H3_ID_ERROR.
Proof. intros A. unfold push_stream_verdict. rewrite A. reflexivity. Qed.

Theorem unpromised_push_stream_is_id_error st pid :
  allowed st pid = true -> mem_nat pid (px_promised st) = false ->
  push_stream_verdict H3Client st pid = Some H3_ID_ERROR.
Proof.
  intros A M. unfold push_stream_verdict. rewrite A. cbn [negb]. rewrite M.
  reflexivity.
Qed.

Theorem promised_push_stream_ok st pid :
  allowed st pid = true -> mem_nat pid (px_promised st) = true ->
  push_stream_verdict H3Client st pid = None.
Proof.
  intros A M. unfold push_stream_verdict. rewrite A. cbn [negb]. rewrite M.
  reflexivity.
Qed.

Theorem client_cannot_push st pid :
  push_stream_verdict H3Server st pid = Some H3_STREAM_CREATION_ERROR.
Proof. reflexivity. Qed.

(** ** MAX_PUSH_ID (RFC 9114 §7.2.7) *)
Definition max_push_id_verdict (r : h3role) (sk : skind) (st : pushstate)
                               (v : nat) : option h3err :=
  match sk with
  | SkControl =>
      match r with
      (** "A server MUST NOT send a MAX_PUSH_ID frame.  A client MUST
          treat the receipt of a MAX_PUSH_ID frame as a connection error
          of type H3_FRAME_UNEXPECTED." *)
      | H3Client => Some H3_FRAME_UNEXPECTED
      | H3Server =>
          match px_max st with
          | None => None
          | Some m => if Nat.ltb v m then Some H3_ID_ERROR else None
          end
      end
  | _ => Some H3_FRAME_UNEXPECTED
  end.

Theorem max_push_id_off_control_is_frame_unexpected r st v :
  max_push_id_verdict r SkRequest st v = Some H3_FRAME_UNEXPECTED
  /\ max_push_id_verdict r SkPush st v = Some H3_FRAME_UNEXPECTED.
Proof. split; reflexivity. Qed.

Theorem client_rejects_max_push_id st v :
  max_push_id_verdict H3Client SkControl st v = Some H3_FRAME_UNEXPECTED.
Proof. reflexivity. Qed.

(** "A MAX_PUSH_ID frame cannot reduce the maximum push ID; receipt of a
    MAX_PUSH_ID frame that contains a smaller value than previously
    received MUST be treated as a connection error of type
    H3_ID_ERROR." *)
Theorem max_push_id_cannot_shrink st v m :
  px_max st = Some m -> Nat.ltb v m = true ->
  max_push_id_verdict H3Server SkControl st v = Some H3_ID_ERROR.
Proof. intros E L. unfold max_push_id_verdict. rewrite E, L. reflexivity. Qed.

Theorem max_push_id_may_grow st v m :
  px_max st = Some m -> Nat.ltb v m = false ->
  max_push_id_verdict H3Server SkControl st v = None.
Proof. intros E L. unfold max_push_id_verdict. rewrite E, L. reflexivity. Qed.

Theorem first_max_push_id_always_ok st v :
  px_max st = None -> max_push_id_verdict H3Server SkControl st v = None.
Proof. intros E. unfold max_push_id_verdict. rewrite E. reflexivity. Qed.

(** Repeating the same value is allowed: only a smaller one is an error. *)
Theorem max_push_id_repeat_ok st m :
  px_max st = Some m -> max_push_id_verdict H3Server SkControl st m = None.
Proof.
  intros E. apply (max_push_id_may_grow st m m E). apply Nat.ltb_irrefl.
Qed.

(** ** What may be pushed (RFC 9114 §4.6)

    "A server MAY push requests that have the following properties: the
    request is cacheable, the request is safe, the request does not
    include a request body."  That is [H2Push]'s check, unchanged -- the
    promised request is an ordinary HTTP/3 request, so the message layer
    is the shared one. *)
Definition pushable (m : bytes) (fs tr : list field) : bool :=
  safe_cacheable m && no_content_promised fs tr.

Theorem unsafe_method_not_pushable m fs tr :
  safe_cacheable m = false -> pushable m fs tr = false.
Proof. intros S. unfold pushable. rewrite S. reflexivity. Qed.

Theorem request_body_not_pushable m fs tr :
  no_content_promised fs tr = false -> pushable m fs tr = false.
Proof.
  intros N. unfold pushable. rewrite N. rewrite andb_false_r. reflexivity.
Qed.

(** §4.6: "Clients SHOULD send a CANCEL_PUSH frame upon receipt of a
    PUSH_PROMISE frame carrying a request that is not cacheable, is not
    known to be safe, that indicates the presence of a request body ...
    Any corresponding responses MUST NOT be used or cached."  The second
    sentence is the one with teeth, and it is a function of the promise
    alone. *)
Definition usable_push (st : pushstate) (pid : nat) (m : bytes)
                       (fs tr : list field) : bool :=
  pushable m fs tr
  && match push_stream_verdict H3Client st pid with
     | None => true
     | Some _ => false
     end.

Theorem unpushable_response_not_usable st pid m fs tr :
  pushable m fs tr = false -> usable_push st pid m fs tr = false.
Proof. intros H. unfold usable_push. rewrite H. reflexivity. Qed.

(** A response on a push stream the client would have rejected is not
    usable either, whatever the promise said. *)
Theorem rejected_push_stream_response_not_usable st pid m fs tr e :
  push_stream_verdict H3Client st pid = Some e ->
  usable_push st pid m fs tr = false.
Proof.
  intros H. unfold usable_push. rewrite H. rewrite andb_false_r. reflexivity.
Qed.

(** ** Worked pushes *)

Definition some_fields : list field := [([x61], [x62])].
Definition other_fields : list field := [([x61], [x63])].

Definition st8 : pushstate := mkPushState (Some 8) [] [].

Example promise_recorded_then_repeated :
  promise_verdict cmp_strict H3Client SkRequest st8 0 some_fields = None
  /\ promise_verdict cmp_strict H3Client SkRequest
       (record_promise 0 some_fields st8) 0 some_fields = None.
Proof. split; vm_compute; reflexivity. Qed.

Example mismatched_repeat_under_comparison :
  promise_verdict cmp_strict H3Client SkRequest
    (record_promise 0 some_fields st8) 0 other_fields
  = Some H3_GENERAL_PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example mismatched_repeat_without_comparison :
  promise_verdict cmp_trusting H3Client SkRequest
    (record_promise 0 some_fields st8) 0 other_fields = None.
Proof. vm_compute. reflexivity. Qed.

Example promise_id_too_large :
  promise_verdict cmp_strict H3Client SkRequest st8 9 some_fields
  = Some H3_ID_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example promise_at_server :
  promise_verdict cmp_strict H3Server SkRequest st8 0 some_fields
  = Some H3_FRAME_UNEXPECTED.
Proof. vm_compute. reflexivity. Qed.

Example promise_on_control_stream :
  promise_verdict cmp_strict H3Client SkControl st8 0 some_fields
  = Some H3_FRAME_UNEXPECTED.
Proof. vm_compute. reflexivity. Qed.

Example push_stream_needs_a_promise :
  push_stream_verdict H3Client st8 0 = Some H3_ID_ERROR
  /\ push_stream_verdict H3Client (record_promise 0 some_fields st8) 0 = None.
Proof. split; vm_compute; reflexivity. Qed.

Example push_stream_at_a_server :
  push_stream_verdict H3Server st8 0 = Some H3_STREAM_CREATION_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example max_push_id_shrinking :
  max_push_id_verdict H3Server SkControl st8 4 = Some H3_ID_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example max_push_id_growing :
  max_push_id_verdict H3Server SkControl st8 12 = None.
Proof. vm_compute. reflexivity. Qed.

Example max_push_id_at_a_client :
  max_push_id_verdict H3Client SkControl st8 12 = Some H3_FRAME_UNEXPECTED.
Proof. vm_compute. reflexivity. Qed.

Example get_is_pushable :
  pushable [x47; x45; x54] [] [] = true.
Proof. vm_compute. reflexivity. Qed.

Example post_is_not_pushable :
  pushable [x50; x4f; x53; x54] [] [] = false.
Proof. vm_compute. reflexivity. Qed.
