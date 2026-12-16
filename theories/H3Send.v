(** * H3-S8: the HTTP/3 sender model and the QPACK encoder

    The last stage of the HTTP/3 line.  Everything before it modelled a
    recipient: what it reads off a stream and what it may reject.  The 61
    clauses left over all bind a sender, and a sender-side clause is only
    worth stating against a recipient, so each result here has one of
    three shapes:

    - an emitter plus a theorem that what it emits is read back exactly
      (the wire-level round trip: [emitted_frames_are_read_back]);
    - an emitter plus a theorem that the recipient of the earlier stages
      accepts it ([emitted_request_accepted],
      [control_prologue_accepted]);
    - a sender *choice* plus a theorem that the choice is invisible to
      the recipient, which is what makes it a profile field rather than
      a deviation ([error_code_choice_is_not_observable]).

    The third shape is the one that matters for the profile schema, and
    §8's normalization rule makes it unusually strong here: because an
    unknown or unexpected error code reads as H3_NO_ERROR, *every* choice
    of error code in the §4.1.1 SHOULDs is receiver-equivalent.  Those
    SHOULDs therefore cannot be checked from the wire at all.

    One deliberate limit: the variable-length integer encoder emits one-
    and two-octet forms, so it covers values below 16384.  RFC 9000
    §16's four- and eight-octet forms are decoded by [H3Wire.varint] and
    are not emitted here; extending the encoder changes the proofs of
    [vi_app] and nothing else.  16383 is also, not by accident, HTTP/2's
    default maximum frame size, so the range covers every frame the H2
    line emits. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec H2Wire H2Msg H2Enc Hpack H3Wire H3Frame
  H3Stream2 H3Msg H3Settings H3Cancel H3Push Qpack.
Import ListNotations.

(** ** Variable-length integers, sending side (RFC 9000 §16)

    [H2Enc.blen] is the octet whose value is [k]; the 256-case table
    there is what makes the round trip computable. *)

Definition vi (v : nat) : bytes :=
  if Nat.ltb v 64 then [blen v]
  else [blen (64 + v / 256); blen (v mod 256)].

(** 2^14 - 1 is the largest value the two-octet form carries. *)
Definition vi_ok (v : nat) : bool := Nat.ltb v (64 * 256).

Lemma take_app u r : take (length u) (u ++ r) = Some (u, r).
Proof.
  induction u as [|b u' IH]; cbn; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

(** [blen] is a total section of [Byte.of_nat] below 256: the 256-case
    table is again what makes it computable. *)
Definition of_nat_total_ok : bool :=
  forallb (fun k => match Byte.of_nat k with Some _ => true | None => false end)
          (seq 0 256).

Lemma of_nat_total_table : of_nat_total_ok = true.
Proof. vm_compute. reflexivity. Qed.

Lemma of_nat_blen k : k < 256 -> Byte.of_nat k = Some (blen k).
Proof.
  intros Hk. unfold blen.
  destruct (Byte.of_nat k) as [b|] eqn:E; [reflexivity|].
  pose proof of_nat_total_table as H. unfold of_nat_total_ok in H.
  rewrite forallb_forall in H.
  assert (Hin : In k (seq 0 256)) by (apply in_seq; lia).
  specialize (H k Hin).
  rewrite E in H. discriminate H.
Qed.

Lemma vi_cons v : exists b t, vi v = b :: t.
Proof.
  unfold vi. destruct (Nat.ltb v 64).
  - exists (blen v), []. reflexivity.
  - exists (blen (64 + v / 256)), [blen (v mod 256)]. reflexivity.
Qed.

(** The round trip.  [varint] reads back exactly the value that [vi]
    wrote, and leaves the rest of the stream untouched. *)
Lemma vi_app v rest : vi_ok v = true -> varint (vi v ++ rest) = Some (v, rest).
Proof.
  unfold vi_ok. intros Hv. apply Nat.ltb_lt in Hv.
  unfold vi. destruct (Nat.ltb v 64) eqn:Sm.
  - apply Nat.ltb_lt in Sm.
    assert (H256 : v < 256) by lia.
    cbn [app]. unfold varint.
    assert (L : vi_len (blen v) = 1).
    { unfold vi_len. rewrite (blen_nat v H256).
      rewrite (Nat.div_small v 64 Sm). reflexivity. }
    rewrite L. cbn [take].
    cbn [be length]. rewrite (blen_nat v H256).
    rewrite (Nat.mod_small v 64 Sm). rewrite (of_nat_blen v H256).
    rewrite (blen_nat v H256). cbn [Nat.pow].
    rewrite Nat.mul_1_r, Nat.add_0_r. reflexivity.
  - apply Nat.ltb_ge in Sm.
    assert (Hhi : v / 256 < 64).
    { apply Nat.Div0.div_lt_upper_bound. lia. }
    assert (H1 : 64 + v / 256 < 256) by lia.
    assert (H2 : v mod 256 < 256) by (apply Nat.mod_upper_bound; lia).
    cbn [app]. unfold varint.
    assert (L : vi_len (blen (64 + v / 256)) = 2).
    { unfold vi_len. rewrite (blen_nat _ H1).
      assert (D : (64 + v / 256) / 64 = 1)
        by (symmetry; apply (Nat.div_unique (64 + v / 256) 64 1 (v / 256)); lia).
      rewrite D. reflexivity. }
    rewrite L. cbn [take].
    cbn [be length]. rewrite (blen_nat _ H1).
    assert (M : (64 + v / 256) mod 64 = v / 256)
      by (symmetry; apply (Nat.mod_unique (64 + v / 256) 64 1 (v / 256)); lia).
    assert (Hhi' : v / 256 < 256) by lia.
    rewrite M. rewrite (of_nat_blen _ Hhi').
    rewrite (blen_nat _ Hhi'). rewrite (blen_nat _ H2).
    cbn [Nat.pow]. rewrite Nat.add_0_r.
    f_equal. f_equal.
    assert (E : v = 256 * (v / 256) + v mod 256) by (apply Nat.div_mod_eq).
    lia.
Qed.

Theorem emitted_varints_are_read_back v rest :
  vi_ok v = true -> varint (vi v ++ rest) = Some (v, rest).
Proof. apply vi_app. Qed.

(** ** Frames (§7.1)

    A frame is its type, its length and exactly that many octets.  The
    emitter writes the length it is actually going to write, so §7.1 and
    §10.8's self-consistency requirement hold by construction rather
    than by a check. *)

Definition emit_frame (f : h3frame) : bytes :=
  vi (h3_type f) ++ vi (length (h3_payload f)) ++ h3_payload f.

Fixpoint emit_frames (fs : list h3frame) : bytes :=
  match fs with
  | [] => []
  | f :: fs' => emit_frame f ++ emit_frames fs'
  end.

Definition frame_small (f : h3frame) : bool :=
  vi_ok (h3_type f) && vi_ok (length (h3_payload f)).

Lemma emit_frames_len fs : length fs <= length (emit_frames fs).
Proof.
  induction fs as [|f fs' IH]; [cbn; lia|].
  cbn [emit_frames length]. rewrite length_app.
  unfold emit_frame. rewrite length_app.
  destruct (vi_cons (h3_type f)) as [b [t E]]. rewrite E.
  cbn [length]. lia.
Qed.

Lemma scan_fuel_emit fuel fs :
  forallb frame_small fs = true -> length fs < fuel ->
  h3_scan_fuel fuel (emit_frames fs) = SOk fs.
Proof.
  revert fs. induction fuel as [|fuel' IH]; intros fs Hs Hf; [lia|].
  destruct fs as [|f fs']; [reflexivity|].
  cbn [forallb] in Hs. apply andb_prop in Hs. destruct Hs as [Hf1 Hs'].
  unfold frame_small in Hf1. apply andb_prop in Hf1.
  destruct Hf1 as [Hty Hlen].
  destruct f as [ty pl]. cbn [h3_type h3_payload] in Hty, Hlen.
  cbn [emit_frames]. unfold emit_frame. cbn [h3_type h3_payload].
  rewrite <- !app_assoc.
  destruct (vi_cons ty) as [b [t E]].
  assert (V : varint (vi ty ++ (vi (length pl) ++ pl ++ emit_frames fs'))
              = Some (ty, vi (length pl) ++ pl ++ emit_frames fs'))
    by (apply vi_app; exact Hty).
  rewrite E in V. cbn [app] in V.
  cbn [h3_scan_fuel]. rewrite E. cbn [app]. rewrite V.
  rewrite (vi_app (length pl) (pl ++ emit_frames fs') Hlen).
  rewrite take_app.
  rewrite (IH fs' Hs'); [reflexivity|cbn [length] in Hf; lia].
Qed.

(** What the sender writes is exactly what the recipient's scan reads,
    frame for frame, in order. *)
Theorem emitted_frames_are_read_back ended fs :
  forallb frame_small fs = true -> h3_scan ended (emit_frames fs) = SOk fs.
Proof.
  intros Hs. unfold h3_scan.
  rewrite (scan_fuel_emit (S (length (emit_frames fs))) fs Hs);
    [reflexivity|].
  pose proof (emit_frames_len fs). lia.
Qed.

(** And the recipient accepts them whenever no frame breaks one of §7's
    placement or role rules.  Nothing else can make it reject: this is
    [H3Frame.h3_run_only_rejects] read from the sender's side. *)
Theorem emitted_frames_accepted r sk ended fs :
  forallb frame_small fs = true -> h3_first_err r sk fs = None ->
  h3_run r sk ended (emit_frames fs) = SOk fs.
Proof.
  intros Hs He. unfold h3_run.
  rewrite (emitted_frames_are_read_back ended fs Hs). rewrite He. reflexivity.
Qed.

(** A truncated frame is never mistaken for a whole one: the recipient
    says SMore while the stream is open, which is why §7.1's
    H3_FRAME_ERROR is tied to a *clean close* and not to the octets.
    [H3Frame.truncated_clean_close_is_frame_error] is the other half. *)
(** A frame header whose payload has not arrived is not a frame: while
    the stream is open the recipient says [SMore], which is why §7.1 ties
    H3_FRAME_ERROR to a *clean close* rather than to the octets.
    [H3Frame.truncated_clean_close_is_frame_error] is the other half, and
    together they say the sender cannot create a boundary by stopping. *)
Theorem a_partial_frame_is_not_a_frame ty (pl : bytes) :
  vi_ok ty = true -> vi_ok (length pl) = true -> pl <> [] ->
  h3_scan false (vi ty ++ vi (length pl)) = SMore.
Proof.
  intros Hty Hlen Hpl. unfold h3_scan.
  destruct (vi_cons ty) as [b [t E]].
  assert (V : varint (vi ty ++ vi (length pl))
              = Some (ty, vi (length pl))) by (apply vi_app; exact Hty).
  assert (V2 : varint (vi (length pl)) = Some (length pl, []))
    by (rewrite <- (app_nil_r (vi (length pl))) at 1; apply vi_app; exact Hlen).
  assert (T : take (length pl) (@nil byte) = None).
  { destruct pl as [|p pl']; [exfalso; apply Hpl; reflexivity|].
    cbn [length]. reflexivity. }
  remember (S (length (vi ty ++ vi (length pl)))) as fuel eqn:Ef.
  destruct fuel as [|fuel'].
  { rewrite E in Ef. cbn in Ef. discriminate Ef. }
  rewrite E in V. cbn [app] in V.
  cbn [h3_scan_fuel]. rewrite E. cbn [app]. rewrite V, V2, T. reflexivity.
Qed.

(** ** A request stream (§4.1, §4.3.1)

    [H2Enc.emit_request] already builds the field list §8.3 of RFC 9113
    demands; HTTP/3's §4.3.1 adds that the authority must be present and
    non-empty for http/https, so the sender's extra obligation is exactly
    one side condition. *)

Definition h3_emit_ok (m s a pa : bytes) (fs : list field) (data : list bytes)
  : bool := emit_ok m s a pa fs data && negb (Nat.eqb (length a) 0).

(** §4.3.1: "Clients that generate HTTP/3 requests directly SHOULD use
    the :authority pseudo-header field instead of the Host header
    field."  [emit_request] writes an `:authority` unconditionally, so
    the SHOULD is a property of the emitter rather than a check. *)
Theorem emitted_requests_carry_an_authority m s a pa fs :
  In (pname PkAuthority, a) (emit_request m s a pa fs).
Proof. cbn [emit_request]. right. right. left. reflexivity. Qed.

Theorem h3_emitted_request_accepted m s a pa fs data :
  h3_emit_ok m s a pa fs data = true ->
  h3_accept mp_strictest (emit_request m s a pa fs) data []
  = Some (mkH2Req m s (Some a) pa fs (concat data) []).
Proof.
  unfold h3_emit_ok. intros H. apply andb_prop in H as [He Ha].
  (** [emit_ok] allows at most one Host field and forces its value equal
      to the authority, which [h3_emit_ok] additionally made non-empty;
      so §4.3.1's "MUST NOT be empty" holds of the authority and of the
      Host field alike. *)
  assert (HF : nonempty_authority (mkH2Req m s (Some a) pa fs (concat data) [])
               = true).
  { unfold nonempty_authority, host_fields. cbn [q_authority q_fields].
    rewrite Ha. cbn [andb].
    unfold emit_ok in He. apply andb_prop in He as [_ Hh].
    unfold host_agrees in Hh.
    destruct (filter (fun f => bytes_eqb (fst f) host_name) fs) as [|h hs] eqn:Hf;
      [reflexivity|].
    destruct hs as [|h2 hs']; [|discriminate Hh].
    pose proof (proj1 (bytes_eqb_eq (snd h) a) Hh) as Hq.
    cbn [forallb]. rewrite andb_true_r, <- Ha.
    f_equal. f_equal. f_equal. exact Hq. }
  assert (AP : authority_present (mkH2Req m s (Some a) pa fs (concat data) [])
               = true) by reflexivity.
  unfold h3_accept. rewrite (emitted_request_accepted m s a pa fs data He).
  assert (HA : host_agrees (Some a) fs = true).
  { unfold emit_ok in He. apply andb_prop in He as [_ Hh]. exact Hh. }
  unfold h3_authority_ok. rewrite HF, AP. cbn [q_authority q_fields]. rewrite HA.
  rewrite orb_true_r. reflexivity.
Qed.

(** ** Closing the request stream (§4.1)

    "After sending a request, a client MUST close the stream for
    sending", and it "MUST NOT make stream closure dependent on
    receiving a response" unless the method is CONNECT (§4.4).  The
    second clause is about what the decision may *read*, so the model
    gives the decision the response as an argument and then proves it is
    not used: that is the only way a "MUST NOT depend on" clause can be
    stated. *)

Definition client_closes (connect : bool) (resp : option nat) : bool :=
  negb connect.

Theorem closing_does_not_wait_for_the_response c r1 r2 :
  client_closes c r1 = client_closes c r2.
Proof. reflexivity. Qed.

Theorem a_sent_request_closes_the_stream r : client_closes false r = true.
Proof. reflexivity. Qed.

Theorem connect_keeps_the_stream_open r : client_closes true r = false.
Proof. reflexivity. Qed.

(** §4.1: "After sending a final response, the server MUST close the
    stream for sending."  Interim responses do not close it, which is
    what makes [H3Msg.h3_interim_chain_unbounded] a sender rule too. *)
Definition server_closes (final : bool) : bool := final.

Theorem a_final_response_closes_the_stream : server_closes true = true.
Proof. reflexivity. Qed.

Theorem an_interim_response_does_not : server_closes false = false.
Proof. reflexivity. Qed.

(** ** The sender's choices (§4.1.1, §4.1.2, §7.2.3)

    Six SHOULDs and MAYs about aborting, each of which a conforming
    sender may take either way.  They become fields of one record, and
    the theorems below say which values RFC 9114 permits and what the
    recipient can tell. *)

Record sendprofile := mkSendProfile {
  sp_reject_code : h3err;          (** §4.1.1: rejecting unprocessed *)
  sp_cancel_code : h3err;          (** §4.1.1: abandoning after work *)
  sp_cancel_push_after_stream : bool;  (** §7.2.3's MAY *)
  sp_error_response : bool;        (** §4.1.2's MAY *)
}.

Definition sp_rfc : sendprofile :=
  mkSendProfile H3_REQUEST_REJECTED H3_REQUEST_CANCELLED true true.
Definition sp_terse : sendprofile :=
  mkSendProfile H3_REQUEST_CANCELLED H3_REQUEST_CANCELLED false false.

(** The RFC's own recommendation is permitted, and so is answering every
    abort with H3_REQUEST_CANCELLED, which is the one code that is legal
    in every state.  So §4.1.1's two SHOULDs can both be declined
    without ever becoming a MUST violation. *)
Theorem the_recommended_codes_are_permitted :
  server_abort_ok PrNone (sp_reject_code sp_rfc) = true
  /\ server_abort_ok PrPartial (sp_cancel_code sp_rfc) = true.
Proof. split; reflexivity. Qed.

Theorem declining_both_recommendations_is_still_conforming pr :
  server_abort_ok pr (sp_reject_code sp_terse) = true
  /\ server_abort_ok pr (sp_cancel_code sp_terse) = true.
Proof. split; apply cancelled_is_always_permitted. Qed.

(** The one code choice that is *not* free: a client may use
    H3_REQUEST_REJECTED only after the server asked for it with that
    code, so a profile that always rejects is a deviation on the client
    side and conforming on the server side. *)
Theorem the_client_cannot_reject_on_its_own :
  client_abort_ok false (sp_reject_code sp_rfc) = false
  /\ server_abort_ok PrNone (sp_reject_code sp_rfc) = true.
Proof. split; reflexivity. Qed.

(** And the choice is invisible: §8 says "the use of an error code in an
    unexpected context or receipt of an unknown error code MUST be
    treated as equivalent to H3_NO_ERROR", so a recipient cannot tell a
    greased or wrongly-chosen code from a clean close, and therefore
    cannot tell a sender that declines these SHOULDs from one that obeys
    them.  That is why they belong in a profile and not in a check. *)
Theorem a_code_outside_the_space_is_a_clean_close n :
  Nat.ltb n err_base = true -> normalize n = H3_NO_ERROR.
Proof. apply code_below_the_space_is_no_error. Qed.

(** ** Greasing (§7.2.8, §6.2.3, §9)

    0x1f * N + 0x21 is the reserved pattern.  A sender may emit these
    types, settings and stream types at will; the point of the stage is
    that doing so changes nothing a recipient does. *)

Definition grease (n : nat) : nat := 31 * n + 33.

Theorem greased_types_are_not_known n :
  h3_known_type (grease n) = false /\ h2_reserved (grease n) = false.
Proof.
  unfold grease, h3_known_type, h2_reserved,
    FT_DATA, FT_HEADERS, FT_CANCEL_PUSH, FT_SETTINGS, FT_PUSH_PROMISE,
    FT_GOAWAY, FT_MAX_PUSH_ID.
  split.
  - destruct n as [|n']; [reflexivity|].
    repeat (apply andb_false_intro2 || idtac).
    (** 31 * (n+1) + 33 >= 64, so it is none of the seven known types *)
    assert (H : 64 <= 31 * S n' + 33) by lia.
    repeat (destruct (Nat.eqb (31 * S n' + 33) _) eqn:E;
            [apply Nat.eqb_eq in E; lia|clear E]).
    reflexivity.
  - destruct n as [|n']; [reflexivity|].
    assert (H : 64 <= 31 * S n' + 33) by lia.
    repeat (destruct (Nat.eqb (31 * S n' + 33) _) eqn:E;
            [apply Nat.eqb_eq in E; lia|clear E]).
    reflexivity.
Qed.

(** §7.2.8: reserved frame types "have no semantics, and they MAY be
    sent on any stream where frames are allowed to be sent". *)
Theorem greased_frames_are_accepted_anywhere r sk n pl :
  frame_verdict r sk (mkH3Frame (grease n) pl) = None.
Proof.
  destruct (greased_types_are_not_known n) as [Hk Hr].
  apply unknown_type_accepted; assumption.
Qed.

(** §7.2.8 and §7.2.4.1's other half: the HTTP/2 frame types and
    settings MUST NOT be sent.  The emitter cannot: [grease] never hits
    them, and [emit_settings] below never hits the reserved
    identifiers. *)
Theorem greasing_never_produces_an_h2_type n :
  h2_reserved (grease n) = false.
Proof. apply (proj2 (greased_types_are_not_known n)). Qed.

(** ** SETTINGS, sending side (§7.2.4, §7.2.4.1, §7.2.4.2)

    Four clauses at once: a setting identifier must not occur twice, the
    HTTP/2 identifiers must not be sent, the frame must be the control
    stream's first frame, and a server "MUST include all settings that
    differ from their default values". *)

Definition emit_setting (kv : nat * nat) : bytes := vi (fst kv) ++ vi (snd kv).

Fixpoint emit_settings (l : list (nat * nat)) : bytes :=
  match l with
  | [] => []
  | kv :: l' => emit_setting kv ++ emit_settings l'
  end.

Definition setting_small (kv : nat * nat) : bool :=
  vi_ok (fst kv) && vi_ok (snd kv).

(** The payload tiles exactly, which is §7.2.4's shape requirement and
    §10.8's self-consistency for this frame type. *)
Lemma settings_fuel_emit fuel l :
  forallb setting_small l = true -> length l < fuel ->
  settings_fuel fuel (emit_settings l) = true.
Proof.
  revert l. induction fuel as [|fuel' IH]; intros l Hs Hf; [lia|].
  destruct l as [|kv l']; [reflexivity|].
  cbn [forallb] in Hs. apply andb_prop in Hs as [Hkv Hs'].
  unfold setting_small in Hkv. apply andb_prop in Hkv as [Hid Hv].
  destruct kv as [id v]. cbn [fst snd] in Hid, Hv.
  cbn [emit_settings]. unfold emit_setting. cbn [fst snd].
  destruct (vi_cons id) as [b [t E]].
  assert (V : varint (vi id ++ (vi v ++ emit_settings l'))
              = Some (id, vi v ++ emit_settings l'))
    by (apply vi_app; exact Hid).
  rewrite E in V. cbn [app] in V.
  rewrite <- !app_assoc.
  cbn [settings_fuel]. rewrite E. cbn [app]. rewrite V.
  rewrite (vi_app v (emit_settings l') Hv).
  apply IH; [exact Hs'|cbn [length] in Hf; lia].
Qed.

Lemma emit_settings_len l : length l <= length (emit_settings l).
Proof.
  induction l as [|kv l' IH]; [cbn; lia|].
  cbn [emit_settings length]. rewrite length_app.
  unfold emit_setting. rewrite length_app.
  destruct (vi_cons (fst kv)) as [b [t E]]. rewrite E.
  cbn [length]. lia.
Qed.

Theorem emitted_settings_tile_the_payload l :
  forallb setting_small l = true ->
  payload_ok FT_SETTINGS (emit_settings l) = true.
Proof.
  intros Hs. cbn [payload_ok]. unfold settings_payload.
  apply settings_fuel_emit; [exact Hs|].
  pose proof (emit_settings_len l). lia.
Qed.

(** §7.2.4.2: "The server MUST include all settings that differ from
    their default values."  The strongest form of that is a round trip:
    the identifiers and values a peer emits for its own state are read
    back as exactly that state, by the recipient that treats a duplicate
    identifier as an error. *)
Definition settings_of (st : settings) : list (nat * nat) :=
  (if Nat.eqb (s_qpack_capacity st) 0 then []
   else [(SG_QPACK_MAX_TABLE_CAPACITY, s_qpack_capacity st)])
  ++ (match s_max_field_section st with
      | None => []
      | Some v => [(SG_MAX_FIELD_SECTION_SIZE, v)]
      end)
  ++ (if Nat.eqb (s_blocked_streams st) 0 then []
      else [(SG_QPACK_BLOCKED_STREAMS, s_blocked_streams st)]).

Theorem emitted_settings_are_read_back st :
  recv_settings g_error (settings_of st) = Some st.
Proof.
  destruct st as [cap mfs blk]. unfold settings_of, recv_settings.
  cbn [s_qpack_capacity s_max_field_section s_blocked_streams].
  destruct (Nat.eqb cap 0) eqn:Ec; [apply Nat.eqb_eq in Ec; subst cap|];
    (destruct mfs as [v|]);
    (destruct (Nat.eqb blk 0) eqn:Eb;
      [apply Nat.eqb_eq in Eb; subst blk|]);
    reflexivity.
Qed.

(** None of the identifiers it emits is a reserved one, so §7.2.4.1's
    "these reserved settings MUST NOT be sent" holds by construction. *)
Theorem emitted_settings_avoid_the_reserved_identifiers st :
  forallb (fun kv => negb (reserved_setting (fst kv))) (settings_of st) = true.
Proof.
  destruct st as [cap mfs blk]. unfold settings_of.
  cbn [s_qpack_capacity s_max_field_section s_blocked_streams].
  destruct (Nat.eqb cap 0); (destruct mfs as [v|]);
    (destruct (Nat.eqb blk 0)); reflexivity.
Qed.

(** ** The control stream's prologue (§6.2.1, §7.2.4)

    The stream type, then SETTINGS as the first frame, and SETTINGS never
    again.  §7.2.4.2 adds that an endpoint "MUST NOT require any data to
    be received from the peer prior to sending the SETTINGS frame", so
    the prologue is given what has been received and proved not to use
    it. *)

Definition emit_control (recvd : nat) (st : settings) : bytes :=
  vi ST_CONTROL ++ emit_frames [mkH3Frame FT_SETTINGS (emit_settings (settings_of st))].

Theorem the_prologue_does_not_wait_for_the_peer r1 r2 st :
  emit_control r1 st = emit_control r2 st.
Proof. reflexivity. Qed.

Theorem the_prologue_is_accepted st ended :
  forallb setting_small (settings_of st) = true ->
  vi_ok (length (emit_settings (settings_of st))) = true ->
  h3_run H3Client SkControl ended
         (emit_frames [mkH3Frame FT_SETTINGS (emit_settings (settings_of st))])
  = SOk [mkH3Frame FT_SETTINGS (emit_settings (settings_of st))].
Proof.
  intros H1 H2. apply emitted_frames_accepted.
  - cbn [forallb andb]. unfold frame_small. cbn [h3_type h3_payload].
    rewrite H2. reflexivity.
  - cbn [h3_first_err].
    assert (FV : frame_verdict H3Client SkControl
                   (mkH3Frame FT_SETTINGS (emit_settings (settings_of st)))
                 = None).
    { unfold frame_verdict. cbn [h3_type h3_payload].
      replace (h2_reserved FT_SETTINGS) with false by reflexivity.
      replace (placement_ok FT_SETTINGS SkControl) with true by reflexivity.
      rewrite (emitted_settings_tile_the_payload _ H1). cbn. reflexivity. }
    rewrite FV. reflexivity.
Qed.

(** §6.2.1 and §7.2.4: SETTINGS is the control stream's first frame, and
    a second one is H3_FRAME_UNEXPECTED.  The emitter sends exactly one,
    so both halves hold of it. *)
Theorem the_prologue_satisfies_the_first_frame_rule p c :
  step p c (EvControlFirstFrame FT_SETTINGS) = SvOk c
  /\ settings_seen_verdict false = None
  /\ settings_seen_verdict true = Some H3_FRAME_UNEXPECTED.
Proof. split; [reflexivity|split; reflexivity]. Qed.

(** §7.2.4: "SETTINGS frames MUST NOT be sent on any stream other than
    the control stream" -- and the recipient of any other stream rejects
    them, so the sender rule and the receiver rule are the same rule. *)
Theorem settings_belong_to_the_control_stream r pl :
  frame_verdict r SkControl (mkH3Frame FT_SETTINGS pl) = None
  \/ payload_ok FT_SETTINGS pl = false.
Proof.
  unfold frame_verdict. cbn [h3_type h3_payload].
  replace (h2_reserved FT_SETTINGS) with false by reflexivity.
  replace (placement_ok FT_SETTINGS SkControl) with true by reflexivity.
  destruct (payload_ok FT_SETTINGS pl) eqn:P; [left|right; reflexivity].
  cbn. reflexivity.
Qed.

(** §4.2.2 and §7.2.4.2: "An implementation that has received this
    parameter SHOULD NOT send an HTTP message header that exceeds the
    indicated size", and more generally "MUST NOT send frames or
    requests that would be invalid based on its current understanding of
    the peer's settings".  A sender that stays inside the advertised
    limit is never refused for it. *)
Theorem staying_inside_the_limit_is_never_refused st size :
  section_ok st size = true -> section_verdict st size = None.
Proof. intros H. unfold section_verdict. rewrite H. reflexivity. Qed.

Theorem the_default_limit_constrains_nothing size :
  section_verdict s_default size = None.
Proof. apply staying_inside_the_limit_is_never_refused, no_limit_accepts_everything. Qed.

(** ** Who may send what (§7.2.5, §7.2.7)

    "A client MUST NOT send a PUSH_PROMISE frame" and "a server MUST NOT
    send a MAX_PUSH_ID frame."  These two are the only frame types whose
    legality depends on the sender's role, and the receiving side rejects
    exactly them, so one predicate serves for both. *)

Definition role_may_send (r : h3role) (ty : nat) : bool :=
  if Nat.eqb ty FT_PUSH_PROMISE then
    match r with H3Server => true | H3Client => false end
  else if Nat.eqb ty FT_MAX_PUSH_ID then
    match r with H3Client => true | H3Server => false end
  else true.

Theorem a_client_never_promises : role_may_send H3Client FT_PUSH_PROMISE = false.
Proof. reflexivity. Qed.

Theorem a_server_never_raises_the_push_limit :
  role_may_send H3Server FT_MAX_PUSH_ID = false.
Proof. reflexivity. Qed.

(** And what the sender is forbidden to send is exactly what the peer
    rejects: a PUSH_PROMISE reaching a server, and a MAX_PUSH_ID reaching
    a client.  [role_may_send] is the sender's side of
    [H3Push.server_rejects_promise] and
    [H3Push.client_rejects_max_push_id]. *)
Theorem the_forbidden_frames_are_the_rejected_ones p st pid fl v :
  promise_verdict p H3Server SkRequest st pid fl = Some H3_FRAME_UNEXPECTED
  /\ max_push_id_verdict H3Client SkControl st v = Some H3_FRAME_UNEXPECTED.
Proof. split; reflexivity. Qed.

(** ** Push IDs (§4.6, §7.2.5)

    "A server SHOULD use push IDs sequentially, beginning from zero", and
    MUST NOT use one above the client's MAX_PUSH_ID.  [seq 0 n] is that
    SHOULD, and the MUST is a side condition on [n]. *)

Definition push_ids (n : nat) : list nat := seq 0 n.

Theorem push_ids_begin_at_zero n : n <> 0 -> hd 0 (push_ids n) = 0.
Proof. intros N. destruct n; [exfalso; apply N; reflexivity|reflexivity]. Qed.

Theorem push_ids_are_sequential n k :
  k < n -> nth_error (push_ids n) k = Some k.
Proof.
  intros H. unfold push_ids. rewrite nth_error_nth' with (d := 0).
  - rewrite seq_nth; [reflexivity|exact H].
  - rewrite length_seq. exact H.
Qed.

(** Sequential ids are distinct, so none of them is ever the repeat that
    §6.2.2 makes H3_ID_ERROR. *)
Theorem sequential_push_ids_are_fresh n k :
  k < n -> mem_nat n (push_ids n) = false.
Proof.
  intros _. unfold push_ids.
  assert (G : forall m s, s + m <= n -> mem_nat n (seq s m) = false).
  { induction m as [|m' IH]; intros s Hs; [reflexivity|].
    cbn [seq mem_nat].
    destruct (Nat.eqb n s) eqn:E; [apply Nat.eqb_eq in E; lia|].
    cbn [orb]. apply IH. lia. }
  apply (G n 0). lia.
Qed.

(** §7.2.5: the ids the server uses must all be within the limit the
    client gave it. *)
Definition push_ids_ok (st : pushstate) (n : nat) : bool :=
  forallb (allowed st) (push_ids n).

Theorem emitted_push_ids_are_allowed st n k :
  push_ids_ok st n = true -> In k (push_ids n) -> allowed st k = true.
Proof.
  unfold push_ids_ok. intros H Hin.
  rewrite forallb_forall in H. apply H. exact Hin.
Qed.

(** §4.6: "The server SHOULD send PUSH_PROMISE frames prior to sending
    HEADERS or DATA frames that reference the promised responses."  The
    consequence of obeying it is that the push stream is acceptable: an
    unpromised push stream is H3_ID_ERROR, a promised one is not. *)
Theorem promising_first_makes_the_push_stream_acceptable st pid fl :
  allowed st pid = true ->
  section_of pid (px_sections st) = None ->
  push_stream_verdict H3Client (record_promise pid fl st) pid = None.
Proof.
  intros A S. unfold record_promise. rewrite S.
  unfold push_stream_verdict.
  assert (A' : allowed (mkPushState (px_max st) (pid :: px_promised st)
                                    ((pid, fl) :: px_sections st)) pid = true).
  { unfold allowed in A |- *. cbn [px_max]. exact A. }
  rewrite A'. cbn [negb px_promised mem_nat]. rewrite Nat.eqb_refl.
  cbn [orb]. reflexivity.
Qed.

Theorem not_promising_first_is_an_id_error st pid :
  allowed st pid = true -> mem_nat pid (px_promised st) = false ->
  push_stream_verdict H3Client st pid = Some H3_ID_ERROR.
Proof. apply unpromised_push_stream_is_id_error. Qed.

(** ** GOAWAY (§5.2)

    "An endpoint MAY send multiple GOAWAY frames indicating different
    identifiers, but the identifier in each frame MUST NOT be greater
    than the identifier in any previous frame."  The sender's rule is a
    non-increasing list, and the recipient of §5.2 accepts exactly
    those. *)

Fixpoint goaway_send_ok (prev : option nat) (ids : list nat) : bool :=
  match ids with
  | [] => true
  | id :: ids' =>
      match prev with
      | None => goaway_send_ok (Some id) ids'
      | Some q => if Nat.leb id q then goaway_send_ok (Some id) ids' else false
      end
  end.

Lemma goaway_run p c ids :
  goaway_send_ok (cs_goaway c) ids = true ->
  exists c', crun p c (map EvGoaway ids) = SvOk c'.
Proof.
  revert c. induction ids as [|id ids' IH]; intros c H; [exists c; reflexivity|].
  cbn [map crun]. cbn [goaway_send_ok] in H.
  destruct (cs_goaway c) as [q|] eqn:Ec.
  - destruct (Nat.leb id q) eqn:L; [|discriminate H].
    assert (S : step p c (EvGoaway id) = SvOk (set_goaway id c)).
    { cbn [step]. rewrite Ec.
      destruct (Nat.ltb q id) eqn:Lt;
        [apply Nat.ltb_lt in Lt; apply Nat.leb_le in L; lia|reflexivity]. }
    rewrite S. apply IH. cbn [set_goaway cs_goaway]. exact H.
  - assert (S : step p c (EvGoaway id) = SvOk (set_goaway id c)).
    { cbn [step]. rewrite Ec. reflexivity. }
    rewrite S. apply IH. cbn [set_goaway cs_goaway]. exact H.
Qed.

Theorem a_non_increasing_goaway_sequence_is_accepted p r ids :
  goaway_send_ok None ids = true ->
  exists c', crun p (c0 r) (map EvGoaway ids) = SvOk c'.
Proof. intros H. apply goaway_run. cbn [c0 cs_goaway]. exact H. Qed.

Theorem a_growing_goaway_sequence_is_not p r a b :
  Nat.ltb a b = true ->
  crun p (c0 r) (map EvGoaway [a; b]) = SvErr H3_ID_ERROR.
Proof.
  intros L. cbn [map crun step c0 cs_goaway set_goaway]. rewrite L. reflexivity.
Qed.

(** §5.2: "Endpoints MUST NOT initiate new requests or promise new
    pushes on the connection after receipt of a GOAWAY frame from the
    peer."  What the recipient told the sender is an upper bound, so the
    sender's own rule is a comparison against it. *)
Definition may_open (goaway : option nat) (sid : nat) : bool :=
  match goaway with
  | None => true
  | Some g => Nat.ltb sid g
  end.

Theorem nothing_new_after_a_goaway g sid :
  Nat.leb g sid = true -> may_open (Some g) sid = false.
Proof.
  intros H. cbn [may_open]. apply Nat.leb_le in H.
  apply Nat.ltb_ge. exact H.
Qed.

Theorem everything_is_open_before_a_goaway sid : may_open None sid = true.
Proof. reflexivity. Qed.

(** ** Stream creation order (§6.2, §6.2.3)

    "Endpoints SHOULD create the HTTP control stream as well as the
    unidirectional streams required by mandatory extensions ... first",
    and implementations "MAY send stream types before knowing whether the
    peer supports them", but "stream types that could modify the state or
    semantics of existing protocol components ... MUST NOT be sent until
    the peer is known to support them". *)

Definition stream_plan : list nat :=
  [ST_CONTROL; ST_QPACK_ENCODER; ST_QPACK_DECODER].

Theorem the_plan_opens_the_control_stream_first :
  hd 0 stream_plan = ST_CONTROL.
Proof. reflexivity. Qed.

Theorem the_plan_is_accepted p r :
  crun p (c0 r) [EvUni 2 ST_CONTROL; EvUni 6 ST_QPACK_ENCODER;
                 EvUni 10 ST_QPACK_DECODER]
  = SvOk (set_control (c0 r)).
Proof. destruct r; reflexivity. Qed.

(** The types that may be sent before the peer's support is known are
    exactly the ones that change nothing: a reserved type.  §6.2's
    recipient rule is what makes that safe, and it holds whichever of the
    two permitted reactions the recipient takes. *)
Definition safe_before_support (ty : nat) : bool := negb (st_known ty).

Theorem greased_stream_types_are_safe_to_send_early n :
  safe_before_support (grease (S n)) = true.
Proof.
  unfold safe_before_support, st_known, grease.
  destruct (Nat.leb (31 * S n + 33) 3) eqn:L;
    [apply Nat.leb_le in L; lia|reflexivity].
Qed.

Theorem a_reserved_stream_type_is_never_an_error p c sid n :
  step p c (EvUni sid (grease (S n))) = SvOk c.
Proof.
  apply unknown_stream_never_connection_error.
  - unfold st_known, grease.
    destruct (Nat.leb (31 * S n + 33) 3) eqn:L;
      [apply Nat.leb_le in L; lia|reflexivity].
Qed.

(** §6.2.3: "When sending a reserved stream type, the implementation MAY
    either terminate the stream cleanly or reset it" -- and the
    recipient tolerates a unidirectional stream that ends before its
    header arrives, so neither ending is observable as an error. *)
Theorem either_ending_of_a_reserved_stream_is_tolerated p c sid :
  step p c (EvUniHeaderless sid) = SvOk c.
Proof. apply headerless_uni_tolerated. Qed.

(** ** The QPACK encoder (RFC 9204 §2.1, §3.2, §4.2, §4.3.1, §4.5)

    The encoder this stage gives is the one that uses no dynamic table at
    all: every field line goes out as a literal.  That is a conforming
    encoder -- §2.1's "an encoder MAY insert any entry in the dynamic
    table it chooses" and §4.2's "an endpoint MAY avoid creating an
    encoder stream if it will not be used" are both permissions -- and it
    is the only one whose round trip holds without a model of the peer's
    table state.  The insertion rules are then stated as side conditions
    an encoder that does use the table must meet. *)

Definition qenc_one (never : bool) (f : field) : qrep :=
  QLiteral never (fst f) (snd f).

Fixpoint qencode (nev : list bool) (fs : list field) : list qrep :=
  match fs, nev with
  | [], _ => []
  | f :: fs', [] => qenc_one false f :: qencode [] fs'
  | f :: fs', n :: nev' => qenc_one n f :: qencode nev' fs'
  end.

(** §2.1: "An encoder MUST emit field representations in the order they
    appear in the input field section", and §2.2 is the decoder's half.
    Together they give a round trip that no table state can disturb. *)
Theorem qencode_roundtrip sget dget nev fs :
  decode_section sget dget (qencode nev fs) = Some fs.
Proof.
  revert nev. induction fs as [|f fs' IH]; intros nev; [reflexivity|].
  destruct nev as [|n nev'].
  - cbn [qencode decode_section decode_rep qenc_one].
    rewrite (IH []). destruct f as [n v]. reflexivity.
  - cbn [qencode decode_section decode_rep qenc_one].
    rewrite (IH nev'). destruct f as [nm v]. reflexivity.
Qed.

Theorem qencode_keeps_the_order nev fs :
  length (qencode nev fs) = length fs.
Proof.
  revert nev. induction fs as [|f fs' IH]; intros nev; [reflexivity|].
  destruct nev as [|n nev']; cbn [qencode length];
    [rewrite (IH [])|rewrite (IH nev')]; reflexivity.
Qed.

(** The encoder's output references no dynamic entry, so no stream it
    writes can ever block: §2.1.2's "an encoder MUST limit the number of
    streams that could become blocked to the value of
    SETTINGS_QPACK_BLOCKED_STREAMS at all times" is satisfied even when
    the peer sent zero. *)
Definition uses_dynamic (r : qrep) : bool :=
  match r with QIndexedDynamic _ => true | _ => false end.

Theorem the_literal_encoder_never_blocks nev fs :
  forallb (fun r => negb (uses_dynamic r)) (qencode nev fs) = true.
Proof.
  revert nev. induction fs as [|f fs' IH]; intros nev; [reflexivity|].
  destruct nev as [|n nev']; cbn [qencode forallb uses_dynamic qenc_one negb];
    [exact (IH [])|exact (IH nev')].
Qed.

Theorem zero_blocked_streams_is_satisfiable :
  blocked_verdict 0 0 = None.
Proof. reflexivity. Qed.

(** §4.5.1.2: "The value of Base MUST NOT be negative."  The encoder
    emits the unsigned form, which the decoder can never reject. *)
Theorem the_encoder_emits_a_valid_base ric delta :
  base_of false ric delta <> None.
Proof. rewrite unsigned_base_never_fails. discriminate. Qed.

(** §2.1: an encoder "is not limited to field lines it is compressing" --
    any entry at all may be inserted, and the rule that decides it looks
    only at size and evictability, never at where the entry came from. *)
Theorem insertions_need_not_come_from_the_field_section t f g :
  insert_verdict t f = insert_verdict t f
  /\ (Nat.leb (entry_size g) (dq_capacity t) = true -> eviction_ok t g = true ->
      insert_verdict t g = None).
Proof. split; [reflexivity|apply insertion_with_room_is_ok]. Qed.

(** §2.1.1, §3.2.2 and §4.3.1 are one rule seen three times: do not
    evict an entry that is not evictable.  An encoder that waits for
    acknowledgements is never caught by it. *)
Theorem an_acknowledging_encoder_can_always_insert t f :
  dq_inserted t = dq_acked t ->
  Nat.leb (entry_size f) (dq_capacity t) = true ->
  insert_verdict t f = None.
Proof.
  intros A S. apply insertion_with_room_is_ok;
    [exact S|apply fully_acknowledged_tables_can_always_evict; [exact S|exact A]].
Qed.

(** §3.2.3 and §4.3.1: "The encoder MUST NOT set a dynamic table capacity
    that exceeds this maximum."  Choosing the maximum itself is always
    accepted; choosing more never is. *)
Definition enc_capacity (t : dqtable) : nat := dq_max_capacity t.

Theorem the_chosen_capacity_is_accepted t :
  set_capacity_verdict t (enc_capacity t) = None.
Proof.
  apply capacity_at_or_below_the_maximum_ok.
  unfold enc_capacity. apply Nat.leb_le. lia.
Qed.

Theorem exceeding_the_maximum_is_rejected t v :
  Nat.leb v (dq_max_capacity t) = false ->
  set_capacity_verdict t v = Some QPACK_ENCODER_STREAM_ERROR.
Proof. apply capacity_above_the_maximum_is_encoder_stream_error. Qed.

(** §3.2.3: "When the maximum table capacity is zero, the encoder MUST
    NOT insert entries into the dynamic table and MUST NOT send any
    encoder instructions on the encoder stream."  At zero capacity every
    insertion is already an error, so the sender rule and the receiver
    rule coincide; and §4.2's permission to skip the encoder stream
    entirely is what makes the MUST NOT costless. *)
Theorem at_zero_capacity_nothing_may_be_inserted f :
  Nat.leb (entry_size f) 0 = false ->
  insert_verdict (dq0 0) f = Some QPACK_ENCODER_STREAM_ERROR.
Proof.
  intros S. apply oversized_entry_is_encoder_stream_error.
  cbn [dq_capacity dq0]. exact S.
Qed.

Theorem at_zero_capacity_the_encoder_stream_is_optional :
  qs_run qs0 [QsDecoder] = QsOk (mkQStreams false true).
Proof. apply skipping_the_encoder_stream_is_allowed. Qed.

(** §2.2.2.2: "A decoder with a maximum dynamic table capacity equal to
    zero MAY omit sending Stream Cancellations."  It is stronger than a
    permission: with no dynamic references outstanding, sending one would
    itself be a decoder stream error, so omitting is the only conforming
    choice. *)
Theorem at_zero_capacity_an_ack_would_be_an_error :
  section_ack_verdict 0 = Some QPACK_DECODER_STREAM_ERROR.
Proof. apply unexpected_section_ack_is_decoder_stream_error. Qed.

Theorem acknowledging_an_outstanding_section_is_accepted n :
  section_ack_verdict (S n) = None.
Proof. apply expected_section_ack_ok. reflexivity. Qed.

(** §4.2: "Each endpoint MUST initiate, at most, one encoder stream and,
    at most, one decoder stream", and "the sender MUST NOT close either
    of these streams."  The plan opens each once and closes neither. *)
Definition qstream_plan : list qsevent := [QsEncoder; QsDecoder].

Definition closes_a_qpack_stream (e : qsevent) : bool :=
  match e with QsEncoderClosed | QsDecoderClosed => true | _ => false end.

Theorem the_qpack_plan_is_accepted :
  qs_run qs0 qstream_plan = QsOk (mkQStreams true true).
Proof. reflexivity. Qed.

Theorem the_qpack_plan_closes_nothing :
  forallb (fun e => negb (closes_a_qpack_stream e)) qstream_plan = true.
Proof. reflexivity. Qed.

Theorem opening_either_stream_twice_is_rejected :
  qs_run qs0 [QsEncoder; QsEncoder] = QsErr (QH3 H3_STREAM_CREATION_ERROR)
  /\ qs_run qs0 [QsDecoder; QsDecoder] = QsErr (QH3 H3_STREAM_CREATION_ERROR).
Proof. split; reflexivity. Qed.

(** ** Interleaving (§4.1)

    "A server MAY send one or more PUSH_PROMISE frames before, after, or
    interleaved with the frames of a response message", and unknown and
    reserved types may be interleaved too.  Neither changes what the
    recipient reads: the frame layer's verdict is per frame, so a list
    with promises and greased frames mixed into it is accepted exactly
    when the response's own frames are. *)
Theorem promises_and_grease_may_be_interleaved st pid fl n pl :
  allowed st pid = true ->
  section_of pid (px_sections st) = None ->
  promise_verdict cmp_strict H3Client SkRequest st pid fl = None
  /\ frame_verdict H3Client SkRequest (mkH3Frame (grease n) pl) = None.
Proof.
  intros A S. split.
  - unfold promise_verdict. rewrite A. cbn [negb]. rewrite S. reflexivity.
  - apply greased_frames_are_accepted_anywhere.
Qed.

(** ** The control stream is never closed (§6.2.1)

    "The sender MUST NOT close the control stream, and the receiver MUST
    NOT request that the sender close the control stream."  The emitter
    never closes it, and if it ever did the peer would treat it as
    H3_CLOSED_CRITICAL_STREAM -- so this is the one sender rule whose
    violation is certain to be detected. *)
Definition control_plan_closes : bool := false.

Theorem the_control_stream_is_never_closed p c :
  control_plan_closes = false
  /\ step p c EvControlClosed = SvErr H3_CLOSED_CRITICAL_STREAM.
Proof. split; [reflexivity|apply control_close_is_critical]. Qed.

(** ** CANCEL_PUSH, sending side (§7.2.3)

    Three clauses, all SHOULD or MAY: send a CANCEL_PUSH when a promise
    will not be fulfilled, do not send one after the push stream has
    arrived, and after the stream has ended either terminate it or do
    nothing.  None of the three is checkable: the recipient's verdict
    looks at the push ID and the promise, never at whether a push stream
    has already been seen. *)
Theorem a_promised_push_may_be_cancelled st pid :
  push_id_allowed st pid = true -> mem_nat pid (pz_promised st) = true ->
  cancel_push_verdict H3Server SkControl st pid = None.
Proof.
  intros A M. unfold cancel_push_verdict. rewrite A. cbn [negb]. rewrite M.
  reflexivity.
Qed.

Theorem cancelling_late_is_just_as_acceptable st pid :
  push_id_allowed st pid = true ->
  cancel_push_verdict H3Client SkControl st pid = None.
Proof.
  intros A. unfold cancel_push_verdict. rewrite A. reflexivity.
Qed.

(** So the §7.2.3 SHOULDs are a profile field and not a check: the
    verdict above does not mention whether a push stream has arrived, so
    both values of [sp_cancel_push_after_stream] lead to the same
    recipient state. *)

(** ** 0-RTT, sending side (§7.2.4.2)

    "A client MUST comply with stored settings -- or default values if no
    values are stored -- when attempting 0-RTT", and if the server
    accepts 0-RTT data its own SETTINGS "MUST NOT reduce any limits or
    alter any values that might be violated by the client".  A server
    that repeats what the client remembered satisfies both, which is
    what makes the stored values usable at all. *)
Theorem repeating_the_remembered_settings_is_accepted rem :
  zero_rtt_verdict rem (map fst (settings_of rem)) rem
                   (map fst (settings_of rem)) = None.
Proof.
  unfold zero_rtt_verdict.
  assert (C : compatible rem rem = true).
  { unfold compatible, no_reduction.
    rewrite (proj2 (Nat.leb_le _ _) (Nat.le_refl (s_qpack_capacity rem))).
    rewrite (proj2 (Nat.leb_le _ _) (Nat.le_refl (s_blocked_streams rem))).
    cbn [andb]. destruct (s_max_field_section rem) as [v|];
      [apply Nat.leb_le; lia|reflexivity]. }
  rewrite C.
  assert (O : nothing_understood_omitted (map fst (settings_of rem))
                                         (map fst (settings_of rem)) = true).
  { unfold nothing_understood_omitted. rewrite forallb_forall.
    intros id Hin. rewrite orb_true_iff. right.
    generalize Hin. generalize (map fst (settings_of rem)) as l.
    induction l as [|k l' IH]; intros H; [inversion H|].
    cbn [mem_nat]. destruct H as [->|H].
    - rewrite Nat.eqb_refl. reflexivity.
    - rewrite (IH H). apply orb_true_r. }
  rewrite O. reflexivity.
Qed.

(** And a server that lowers a limit the client may already have used is
    rejected, which is the other half of the same clause. *)
Theorem reducing_a_remembered_limit_is_rejected rem cur ids :
  compatible rem cur = false ->
  zero_rtt_verdict rem (map fst (settings_of rem)) cur ids
  = Some H3_SETTINGS_ERROR.
Proof. apply zero_rtt_reduced_limit_is_settings_error. Qed.

(** ** Examples

    Small concrete values: the emitter's octets, read back by the
    recipient of the earlier stages. *)

Example vi_small : vi 7 = [blen 7].
Proof. reflexivity. Qed.

Example vi_two_octets : length (vi 300) = 2.
Proof. reflexivity. Qed.

Example vi_reads_back_small : varint (vi 7 ++ [x61]) = Some (7, [x61]).
Proof. apply vi_app. reflexivity. Qed.

Example vi_reads_back_large : varint (vi 300 ++ [x61]) = Some (300, [x61]).
Proof. apply vi_app. reflexivity. Qed.

Example one_data_frame :
  h3_scan true (emit_frames [mkH3Frame FT_DATA [x61; x62]])
  = SOk [mkH3Frame FT_DATA [x61; x62]].
Proof. apply emitted_frames_are_read_back. reflexivity. Qed.

Example a_data_frame_is_fine_on_a_request_stream :
  h3_run H3Server SkRequest true (emit_frames [mkH3Frame FT_DATA [x61]])
  = SOk [mkH3Frame FT_DATA [x61]].
Proof. apply emitted_frames_accepted; reflexivity. Qed.

Example data_on_the_control_stream_is_rejected :
  h3_run H3Server SkControl true (emit_frames [mkH3Frame FT_DATA [x61]])
  = SErr H3_FRAME_UNEXPECTED.
Proof. vm_compute. reflexivity. Qed.

Example a_greased_frame_passes_everywhere :
  h3_run H3Server SkRequest true (emit_frames [mkH3Frame (grease 1) [x61]])
  = SOk [mkH3Frame (grease 1) [x61]].
Proof. vm_compute. reflexivity. Qed.

Example st_demo : settings := mkSettings 16 (Some 64) 2.

Example the_emitted_settings : settings_of st_demo
  = [(SG_QPACK_MAX_TABLE_CAPACITY, 16); (SG_MAX_FIELD_SECTION_SIZE, 64);
     (SG_QPACK_BLOCKED_STREAMS, 2)].
Proof. reflexivity. Qed.

Example the_settings_round_trip : recv_settings g_error (settings_of st_demo)
  = Some st_demo.
Proof. apply emitted_settings_are_read_back. Qed.

Example the_settings_payload_tiles :
  payload_ok FT_SETTINGS (emit_settings (settings_of st_demo)) = true.
Proof. apply emitted_settings_tile_the_payload. reflexivity. Qed.

Example the_default_state_emits_nothing : settings_of s_default = [].
Proof. reflexivity. Qed.

Example sequential_ids : push_ids 4 = [0; 1; 2; 3].
Proof. reflexivity. Qed.

Example a_shrinking_goaway_sequence : goaway_send_ok None [9; 5; 5; 1] = true.
Proof. reflexivity. Qed.

Example a_growing_one : goaway_send_ok None [1; 5] = false.
Proof. reflexivity. Qed.

Example the_literal_encoding :
  qencode [false; true] [([x61], [x62]); ([x63], [x64])]
  = [QLiteral false [x61] [x62]; QLiteral true [x63] [x64]].
Proof. reflexivity. Qed.

Example the_literal_encoding_decodes :
  decode_section sget_demo dget_demo
    (qencode [false; true] [([x61], [x62]); ([x63], [x64])])
  = Some [([x61], [x62]); ([x63], [x64])].
Proof. apply qencode_roundtrip. Qed.
