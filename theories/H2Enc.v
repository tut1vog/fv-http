(** * The HTTP/2 sender's message layer (H2-S7b)

    Stage H2-S7 of [docs/h2-requirements.md], second half: the clauses
    that bind the construction of an HTTP/2 message rather than the
    frames that carry it -- §8.2's lowercase rule, §8.2.2's
    connection-specific fields, §8.3's pseudo-header generation,
    §8.3.1's `:authority`, and §8.4's promised request.

    [theories/H2Send.v] proved the frame-level half: a frame a
    conforming sender may send is a frame the receiver accepts.  This
    file proves the message-level half, and it is the stronger of the
    two because the receiver has a profile: [emitted_request_accepted]
    says a conforming sender's request is accepted at the *strictest*
    profile this development models, so it is accepted at every profile
    (by [H2Msg.accept_mono]).  A message built to these clauses can
    therefore not be read one way by one receiver and another way by
    another, whatever the two have chosen -- which is what the
    smuggling query needs from the sender's side. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Downgrade H2Wire H2Frame H2Msg H2Resp Hpack H2Settings.
Import ListNotations.

(** ** The strictest receiver this development models *)
Definition mp_strictest : mprofile := mkMProfile VFull VFull PlSyntax true.

(** ** §8.2: field names are lowercase

    "Field names MUST be converted to lowercase when constructing an
    HTTP/2 message."  The receiving half is [H2Msg.name_ok], which
    refuses an uppercase octet at both levels; this is the sender's
    side of the same rule, and the two meet in [name_ok_is_lower]:
    a name a receiver accepts is already its own lowercasing, so a
    sender that lowercases is a sender a receiver accepts. *)

Lemma lower_byte_id b : is_upper b = false -> lower_byte b = b.
Proof.
  unfold lower_byte, is_upper, in_range. intros H.
  rewrite H. reflexivity.
Qed.

Lemma name_ok_is_lower n :
  name_ok VFull n = true -> lower n = n.
Proof.
  unfold name_ok, lower. intros H.
  apply andb_prop in H as [_ H].
  induction n as [|b n' IH]; [reflexivity|].
  cbn in H. apply andb_prop in H as [Hb Hn].
  cbn [map]. apply andb_prop in Hb as [_ Hu].
  apply negb_true_iff in Hu.
  rewrite (lower_byte_id b Hu). rewrite IH; [reflexivity|exact Hn].
Qed.

(** ** The sender's field list (§8.2, §8.2.2, §8.3)

    "An endpoint MUST NOT generate an HTTP/2 message containing
    connection-specific header fields" ([H2Msg.field_allowed]), and
    "endpoints MUST NOT generate pseudo-header fields other than those
    defined in this document" -- which, together with §8.3's ordering,
    is why the regular fields carry no pseudo-header at all: the
    pseudo-header section is built by [emit_request] below. *)

Definition send_field_ok (f : field) : bool :=
  name_ok VFull (fst f)
  && value_ok VFull (snd f)
  && field_allowed f
  && negb (is_pseudo (fst f)).

Definition send_fields_ok (fs : list field) : bool :=
  forallb send_field_ok fs.

(** §8.3: the pseudo-header section comes first, in one block, and
    holds only the four this document defines.  A sender that builds
    its message with this function cannot violate either rule. *)
Definition emit_request (m s a pa : bytes) (fs : list field) : list field :=
  (pname PkMethod, m) :: (pname PkScheme, s) :: (pname PkAuthority, a)
    :: (pname PkPath, pa) :: fs.

(** §8.3.1: "Clients that generate HTTP/2 requests directly MUST use
    the ':authority' pseudo-header field to convey authority
    information", and "clients MUST NOT generate a request with a Host
    header field that differs from the ':authority' pseudo-header
    field."  [emit_request] always writes an `:authority`, and
    [H2Msg.host_agrees] is the second rule. *)
Definition emit_ok (m s a pa : bytes) (fs : list field) (data : list bytes)
  : bool :=
  send_fields_ok fs
  && method_syntax m && scheme_syntax s && authority_syntax a
  && path_syntax pa
  && cl_consistent fs data
  && host_agrees (Some a) fs.

(** A field list with no pseudo-header in it is returned unchanged by
    the projection's scan, which is what makes [emit_request]'s shape
    the whole of §8.3. *)
Lemma split_pseudo_regular b p fs :
  forallb (fun f => negb (is_pseudo (fst f))) fs = true ->
  split_pseudo b p fs = Some (p, fs).
Proof.
  revert b. induction fs as [|f fs' IH]; intros b H; [reflexivity|].
  destruct f as [n v]. cbn in H |- *.
  apply andb_prop in H as [Hf Hfs].
  apply negb_true_iff in Hf. rewrite Hf.
  rewrite (IH true Hfs). reflexivity.
Qed.

(** The four pseudo-headers [emit_request] writes are read back in one
    step, by computation: nothing in them depends on the fields. *)
Lemma split_pseudo_prefix m s a pa fs :
  split_pseudo false ps_empty (emit_request m s a pa fs)
  = split_pseudo false (mkPseudos (Some m) (Some s) (Some a) (Some pa)) fs.
Proof. reflexivity. Qed.

Lemma send_fields_no_pseudo fs :
  send_fields_ok fs = true ->
  forallb (fun f => negb (is_pseudo (fst f))) fs = true.
Proof.
  unfold send_fields_ok, send_field_ok.
  induction fs as [|f fs' IH]; intros H; [reflexivity|].
  cbn in H |- *.
  apply andb_prop in H as [Hf Hfs].
  apply andb_prop in Hf as [_ Hp].
  rewrite Hp, (IH Hfs). reflexivity.
Qed.

Lemma send_fields_checks fs :
  send_fields_ok fs = true -> field_checks mp_strictest fs = true.
Proof.
  unfold send_fields_ok, send_field_ok, field_checks.
  induction fs as [|f fs' IH]; intros H; [reflexivity|].
  cbn in H |- *.
  apply andb_prop in H as [Hf Hfs].
  apply andb_prop in Hf as [Hf _].
  apply andb_prop in Hf as [Hnv Ha].
  apply andb_prop in Hnv as [Hn Hv].
  rewrite Hn, Hv, Ha. cbn [andb]. exact (IH Hfs).
Qed.

(** The projection of an emitted request is the request that was
    emitted: no profile is involved, and nothing is rewritten. *)
Lemma project_emit m s a pa fs data :
  forallb (fun f => negb (is_pseudo (fst f))) fs = true ->
  path_present s pa = true ->
  project (emit_request m s a pa fs) data []
  = Some (mkH2Req m s (Some a) pa fs (concat data) []).
Proof.
  intros H P. unfold project. cbn [existsb].
  rewrite split_pseudo_prefix.
  rewrite (split_pseudo_regular false _ fs H).
  cbn [ps_method ps_scheme ps_authority ps_path]. rewrite P. reflexivity.
Qed.

(** ** A conforming sender's request is accepted at every profile

    This is the message-level twin of [H2Send.send_check_accepted], and
    the stronger statement: it holds at [mp_strictest], so by
    [H2Msg.accept_mono] it holds at every profile the catalogue allows.
    Two receivers that have chosen differently cannot read a conforming
    sender's request differently, because both accept it and
    [H2Msg.accept_profile_free] says they then read the same thing. *)

Theorem emitted_request_accepted m s a pa fs data :
  emit_ok m s a pa fs data = true ->
  accept mp_strictest (emit_request m s a pa fs) data []
  = Some (mkH2Req m s (Some a) pa fs (concat data) []).
Proof.
  unfold emit_ok. intros H.
  apply andb_prop in H as [H Hhost].
  apply andb_prop in H as [H Hcl].
  apply andb_prop in H as [H Hpath].
  apply andb_prop in H as [H Hauth].
  apply andb_prop in H as [H Hscheme].
  apply andb_prop in H as [Hfs Hmethod].
  unfold accept.
  assert (PP : path_present s pa = true).
  { unfold path_present. destruct pa; [discriminate Hpath|apply orb_true_r]. }
  rewrite (project_emit m s a pa fs data (send_fields_no_pseudo fs Hfs) PP).
  unfold guards.
  cbn [q_fields q_trailers q_method q_scheme q_path q_authority q_body].
  rewrite (send_fields_checks fs Hfs).
  unfold pseudo_checks, mp_strictest.
  cbn [mp_pseudo pseudo_value_ok field_checks forallb
       q_method q_scheme q_path q_authority].
  rewrite Hmethod, Hscheme, Hauth, Hpath, Hcl.
  cbn [mp_host_check negb orb andb].
  rewrite (host_agrees_norm s (Some a) fs Hhost). reflexivity.
Qed.

(** ** §8.3.1: the two sender MUSTs on pseudo-header values

    ":authority MUST NOT include the deprecated userinfo subcomponent
    for http or https schemed URIs", and ":path MUST NOT be empty for
    http or https URIs; http or https URIs that do not contain a path
    component MUST include a value of '/'".  A receiver enforces them
    only at [PlSyntax]; a sender that passes [emit_ok] obeys them
    whatever the receiver does. *)
Theorem emitted_authority_has_no_userinfo m s a pa fs data :
  emit_ok m s a pa fs data = true -> ~ In x40 a.
Proof.
  unfold emit_ok. intros H.
  apply andb_prop in H as [H _]. apply andb_prop in H as [H _].
  apply andb_prop in H as [H _]. apply andb_prop in H as [_ Ha].
  unfold authority_syntax in Ha. rewrite forallb_forall in Ha.
  intros I. specialize (Ha x40 I).
  rewrite andb_comm in Ha. cbn in Ha. discriminate.
Qed.

Theorem emitted_path_is_not_empty m s a pa fs data :
  emit_ok m s a pa fs data = true ->
  exists b rest, pa = b :: rest /\ (b = x2f \/ (b = x2a /\ rest = [])).
Proof.
  unfold emit_ok. intros H.
  apply andb_prop in H as [H _]. apply andb_prop in H as [H _].
  apply andb_prop in H as [_ Hp]. revert Hp.
  unfold path_syntax. destruct pa as [|b rest]; [discriminate|].
  intros Hp. exists b, rest. split; [reflexivity|].
  apply andb_prop in Hp as [Hp _]. apply orb_prop in Hp as [Hp|Hp].
  - left. apply byte_eqb_eq in Hp. exact Hp.
  - right. apply andb_prop in Hp as [Hb Hl]. split.
    + apply byte_eqb_eq in Hb. exact Hb.
    + apply Nat.eqb_eq in Hl. destruct rest; [reflexivity|discriminate].
Qed.

(** ** §8.1.1, §8.7: what a sender must not claim

    "A server MUST NOT indicate that a stream has not been processed
    unless it can guarantee that fact", and the GOAWAY/REFUSED_STREAM
    pair it is about: "if frames that are on a stream are passed to the
    application layer for any stream, then REFUSED_STREAM MUST NOT be
    used for that stream".  Both are about one bit of knowledge, so the
    model carries it: a sender may name a stream as unprocessed only
    when it has not handed any of its frames upward. *)

Definition may_refuse (handed_up : list nat) (sid : nat) : bool :=
  negb (existsb (Nat.eqb sid) handed_up).

Definition refusal_ok (handed_up : list nat) (sid : nat) (e : errcode)
  : bool :=
  if Nat.eqb (err_nat e) (err_nat REFUSED_STREAM)
  then may_refuse handed_up sid else true.

Theorem refused_stream_needs_ignorance handed_up sid :
  existsb (Nat.eqb sid) handed_up = true ->
  refusal_ok handed_up sid REFUSED_STREAM = false.
Proof.
  unfold refusal_ok, may_refuse. cbn. intros H. rewrite H. reflexivity.
Qed.

Theorem other_codes_unconstrained handed_up sid :
  refusal_ok handed_up sid NO_ERROR = true.
Proof. reflexivity. Qed.

(** ** §8.4.1: what a server may promise

    "The server MUST include a method in the ':method' pseudo-header
    field that is safe and cacheable", and "promised requests cannot
    include any content or a trailer section".  The receiving side is
    [H2Push.promised_verdict]; this is the sender's, and the two are
    the same condition, so a server that respects it is never reset. *)

Definition emit_promise_ok (m s a pa : bytes) (fs : list field) : bool :=
  emit_ok m s a pa fs []
  && (bytes_eqb m [x47; x45; x54] || bytes_eqb m [x48; x45; x41; x44])
  && (match filter (fun f => bytes_eqb (fst f) cl_name) fs with
      | [] => true
      | [f] => bytes_eqb (snd f) [x30]
      | _ => false
      end).

Theorem promise_requires_safe_method m s a pa fs :
  bytes_eqb m [x47; x45; x54] = false ->
  bytes_eqb m [x48; x45; x41; x44] = false ->
  emit_promise_ok m s a pa fs = false.
Proof.
  unfold emit_promise_ok. intros H1 H2.
  rewrite H1, H2. cbn [orb].
  rewrite andb_false_r, andb_false_l. reflexivity.
Qed.

(** ** Examples *)

Definition get_m : bytes := [x47; x45; x54].
Definition http_s : bytes := [x68; x74; x74; x70].
Definition root : bytes := [x2f].
Definition auth1 : bytes := [x61; x2e; x62].
Definition ua : field := ([x75; x61], [x78]).
Definition conn_field : field :=
  ([x63; x6f; x6e; x6e; x65; x63; x74; x69; x6f; x6e],
   [x63; x6c; x6f; x73; x65]).
Definition upper_field : field := ([x55; x41], [x78]).

(** A plain request passes, and the strictest receiver takes it. *)
Example ex_emit_ok :
  emit_ok get_m http_s auth1 root [ua] [] = true.
Proof. vm_compute. reflexivity. Qed.

Example ex_emit_accepted :
  match accept mp_strictest (emit_request get_m http_s auth1 root [ua]) [] [] with
  | Some q => (q_method q, q_path q, q_fields q)
  | None => ([], [], [])
  end = (get_m, root, [ua]).
Proof. vm_compute. reflexivity. Qed.

(** §8.2: an uppercase field name may not be generated. *)
Example ex_emit_uppercase :
  emit_ok get_m http_s auth1 root [upper_field] [] = false.
Proof. vm_compute. reflexivity. Qed.

(** §8.2.2: nor a connection-specific one. *)
Example ex_emit_connection_field :
  emit_ok get_m http_s auth1 root [conn_field] [] = false.
Proof. vm_compute. reflexivity. Qed.

(** §8.3: nor a pseudo-header among the regular fields. *)
Example ex_emit_stray_pseudo :
  emit_ok get_m http_s auth1 root [(pname PkMethod, get_m)] [] = false.
Proof. vm_compute. reflexivity. Qed.

(** §8.1.1: a content-length that does not match the DATA frames. *)
Example ex_emit_bad_length :
  emit_ok get_m http_s auth1 root [(cl_name, [x33])] [] = false.
Proof. vm_compute. reflexivity. Qed.

Example ex_emit_good_length :
  emit_ok get_m http_s auth1 root [(cl_name, [x33])] [[x61; x62; x63]] = true.
Proof. vm_compute. reflexivity. Qed.

(** §8.3.1: a Host that disagrees with :authority. *)
Example ex_emit_host_mismatch :
  emit_ok get_m http_s auth1 root [(host_name, [x63])] [] = false.
Proof. vm_compute. reflexivity. Qed.

Example ex_emit_host_agrees :
  emit_ok get_m http_s auth1 root [(host_name, auth1)] [] = true.
Proof. vm_compute. reflexivity. Qed.

(** §8.4.1: a promised GET, and a promised POST. *)
Example ex_promise_get :
  emit_promise_ok get_m http_s auth1 root [ua] = true.
Proof. vm_compute. reflexivity. Qed.

Example ex_promise_post :
  emit_promise_ok [x50; x4f; x53; x54] http_s auth1 root [ua] = false.
Proof. vm_compute. reflexivity. Qed.

(** §8.7: REFUSED_STREAM may not be used for a stream whose frames
    reached the application. *)
Example ex_refusal :
  (refusal_ok [1; 3] 3 REFUSED_STREAM, refusal_ok [1; 3] 5 REFUSED_STREAM)
  = (false, true).
Proof. vm_compute. reflexivity. Qed.

(** * The HPACK encoder (RFC 7541)

    The encoder obligations of RFC 7541 that the decoder in
    [theories/Hpack.v] left on the other side: §2.1's ordering, §4.2's
    dynamic table size update, and §6.2.3 with §7.1.3 on the
    never-indexed representation.

    The encoder here is the simplest conforming one: every field goes
    out as a literal with a new name and no indexing (§6.2.2), or as a
    literal never indexed (§6.2.3) when the field is marked.  That is
    deliberate.  An encoder that indexes is free to make different
    choices for the same field list, and nothing in the RFC pins them
    down, so a round-trip theorem about it would be a theorem about one
    particular strategy.  The claim worth proving is that the encoder's
    output decodes back to exactly what went in, in order -- which is
    §2.1 -- and that holds here without a single choice being made. *)

(** ** Octets

    [blen] is the length octet.  The round-trip needs [bnat (blen k) =
    k], which is 256 cases and so is decided by computation. *)

Definition blen (k : nat) : byte :=
  match Byte.of_nat k with Some b => b | None => x00 end.

Definition blen_table_ok : bool :=
  forallb (fun k => Nat.eqb (bnat (blen k)) k) (seq 0 256).

Lemma blen_table : blen_table_ok = true.
Proof. vm_compute. reflexivity. Qed.

Lemma blen_nat k : k < 256 -> bnat (blen k) = k.
Proof.
  intros Hk.
  pose proof blen_table as H. unfold blen_table_ok in H.
  rewrite forallb_forall in H.
  apply Nat.eqb_eq. apply H. apply in_seq. lia.
Qed.

(** ** The two string and field encoders (§5.2, §6.2.2, §6.2.3) *)

(** A string with no Huffman coding: the high bit of the length octet
    is the H flag, so a length below 128 leaves it clear. *)
Definition enc_str (s : bytes) : bytes := blen (length s) :: s.

(** §6.2.2 "Literal Header Field without Indexing -- New Name" is the
    octet 0x00; §6.2.3 "Literal Header Field Never Indexed -- New Name"
    is 0x10.  The two differ in one bit, and in nothing a decoder does:
    the difference is the forwarding obligation of §7.1.3. *)
Definition enc_field (never : bool) (f : field) : bytes :=
  (if never then x10 else x00) :: enc_str (fst f) ++ enc_str (snd f).

(** §2.1: "An encoder MUST order header field representations in the
    header block according to their ordering in the header list."  A
    fold in order is that rule. *)
Fixpoint hencode (nev : list bool) (fs : list field) : bytes :=
  match fs, nev with
  | [], _ => []
  | f :: fs', [] => enc_field false f ++ hencode [] fs'
  | f :: fs', n :: nev' => enc_field n f ++ hencode nev' fs'
  end.

Definition short (f : field) : bool :=
  Nat.ltb (length (fst f)) 127 && Nat.ltb (length (snd f)) 127.

(** ** The round trip

    [hdecode] reads back exactly the field list that was encoded, in
    order, whatever the never-indexed marks were.  The side condition
    is that no name or value reaches 127 octets, which is the point at
    which the length stops fitting in the prefix and the continuation
    encoding of §5.1 begins; the decoder handles those, and extending
    the encoder to emit them changes nothing about this statement
    except its proof. *)

Lemma take_n_app s rest : take_n (length s) (s ++ rest) = Some (s, rest).
Proof.
  induction s as [|b s' IH]; cbn; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Lemma bit7_blen k : k < 128 -> bit (blen k) 7 = false.
Proof.
  intros Hk. unfold bit.
  assert (H256 : k < 256) by lia.
  rewrite (blen_nat k H256).
  replace (2 ^ 7) with 128 by reflexivity.
  rewrite Nat.div_small; [reflexivity|lia].
Qed.

(** The length prefix of §5.1, in the one case the encoder uses: a
    value below the prefix maximum is the whole integer. *)
Lemma hint_blen cap n k x :
  k < 128 -> k < 2 ^ n - 1 -> n <= 7 ->
  hint cap n (blen k :: x) = Some (k, x).
Proof.
  intros H1 H2 H3. unfold hint.
  assert (H256 : k < 256) by lia.
  rewrite (blen_nat k H256).
  assert (Hp : k mod 2 ^ n = k).
  { apply Nat.mod_small. lia. }
  rewrite Hp. rewrite (proj2 (Nat.ltb_lt _ _) H2). reflexivity.
Qed.

Lemma hstring_enc p s rest :
  length s < 127 -> hstring p (enc_str s ++ rest) = Some (s, rest).
Proof.
  intros H. unfold hstring, enc_str. cbn [app].
  rewrite (bit7_blen (length s)); [|lia].
  rewrite (hint_blen (hp_cap p) 7 (length s) (s ++ rest)); [|lia|cbn; lia|lia].
  rewrite take_n_app. reflexivity.
Qed.

Lemma hint_prefix cap n b x :
  bnat b mod 2 ^ n = 0 -> 0 < 2 ^ n - 1 ->
  hint cap n (b :: x) = Some (0, x).
Proof.
  unfold hint. intros H1 H2. rewrite H1.
  rewrite (proj2 (Nat.ltb_lt _ _) H2). reflexivity.
Qed.

Lemma hdecode_step_enc p sz t never n v rest :
  short (n, v) = true ->
  hdecode_step p sz t (enc_field never (n, v) ++ rest)
  = Some (Some (n, v), sz, t, rest).
Proof.
  unfold short. intros H.
  apply andb_prop in H as [Hn Hv]. cbn [fst snd] in Hn, Hv.
  apply Nat.ltb_lt in Hn. apply Nat.ltb_lt in Hv.
  unfold enc_field. cbn [fst snd].
  assert (Hb7 : bit (if never then x10 else x00) 7 = false)
    by (destruct never; reflexivity).
  assert (Hb6 : bit (if never then x10 else x00) 6 = false)
    by (destruct never; reflexivity).
  assert (Hb5 : bit (if never then x10 else x00) 5 = false)
    by (destruct never; reflexivity).
  assert (Hmod : bnat (if never then x10 else x00) mod 2 ^ 4 = 0)
    by (destruct never; reflexivity).
  cbn [app]. rewrite <- app_assoc.
  cbn [hdecode_step]. rewrite Hb7, Hb6, Hb5.
  rewrite (hint_prefix (hp_cap p) 4 _ (enc_str n ++ enc_str v ++ rest) Hmod);
    [|cbn; lia].
  cbn [Nat.eqb].
  rewrite (hstring_enc p n (enc_str v ++ rest) Hn).
  rewrite (hstring_enc p v rest Hv).
  reflexivity.
Qed.

Lemma enc_field_length never f r :
  length (enc_field never f ++ r)
  = 3 + length (fst f) + length (snd f) + length r.
Proof.
  unfold enc_field, enc_str. cbn [app length].
  rewrite length_app, length_app. cbn [length]. lia.
Qed.

Lemma hencode_cons nev f fs :
  exists b nev', hencode nev (f :: fs) = enc_field b f ++ hencode nev' fs.
Proof.
  destruct nev as [|b nev'];
    [exists false, [] | exists b, nev']; reflexivity.
Qed.

Lemma hdecode_fuel_enc p fuel seen sz t nev fs :
  forallb short fs = true ->
  length (hencode nev fs) < fuel ->
  hdecode_fuel p fuel seen sz t (hencode nev fs) = Some (fs, sz, t).
Proof.
  revert fuel seen sz t nev.
  induction fs as [|f fs' IH]; intros fuel seen sz t nev Hs Hf.
  - destruct nev as [|b nev']; destruct fuel as [|fuel'];
      cbn [hencode] in Hf |- *; try (cbn in Hf; lia); reflexivity.
  - destruct (hencode_cons nev f fs') as [b [nev' E]].
    rewrite E in Hf |- *.
    destruct f as [n v].
    cbn [forallb] in Hs. apply andb_prop in Hs as [Hshort Hrest].
    rewrite enc_field_length in Hf. cbn [fst snd] in Hf.
    destruct fuel as [|fuel']; [lia|].
    cbn [hdecode_fuel]. unfold enc_field. cbn [app fst snd].
    change ((if b then x10 else x00)
              :: (enc_str n ++ enc_str v) ++ hencode nev' fs')
      with (enc_field b (n, v) ++ hencode nev' fs').
    rewrite (hdecode_step_enc p sz t b n v (hencode nev' fs') Hshort).
    assert (Hlt : length (hencode nev' fs')
                  < length (enc_field b (n, v) ++ hencode nev' fs')).
    { rewrite enc_field_length. cbn [fst snd]. lia. }
    rewrite (proj2 (Nat.leb_gt _ _) Hlt). cbn [late_update seen_after].
    rewrite (IH fuel' true sz t nev' Hrest); [|lia].
    reflexivity.
Qed.

(** §2.1, proved: the field list comes back in order, and nothing else
    comes back.  The never-indexed marks are invisible to the decoder,
    which is exactly why §7.1.3 has to state the forwarding obligation
    separately -- a decoder cannot tell, so only the intermediary's own
    bookkeeping can carry it. *)
Theorem hencode_roundtrip nev fs :
  forallb short fs = true ->
  hdecode p_std (hencode nev fs) = Some fs.
Proof.
  intros H. unfold hdecode, hdecode_block.
  rewrite (hdecode_fuel_enc p_std (S (length (hencode nev fs))) false
             (hp_max p_std) [] nev fs H); [reflexivity|lia].
Qed.

(** And the marks really are invisible: two encoders that disagree
    about which fields are never indexed produce blocks that decode to
    the same fields. *)
Theorem never_indexed_not_observable nev1 nev2 fs :
  forallb short fs = true ->
  hdecode p_std (hencode nev1 fs) = hdecode p_std (hencode nev2 fs).
Proof.
  intros H. rewrite (hencode_roundtrip nev1 fs H).
  rewrite (hencode_roundtrip nev2 fs H). reflexivity.
Qed.

(** ** §6.2.3 and §7.1.3: the never-indexed representation is kept

    "When a header field is represented as a literal header field never
    indexed, it MUST always be encoded with this specific literal
    representation", and "an intermediary MUST NOT re-encode a value
    that uses the never-indexed literal representation with another
    representation ... If HPACK is used for re-encoding, the
    never-indexed literal representation MUST be used."

    The decoder cannot see the mark, so the obligation can only be
    stated about an intermediary that carries it: [reencode] is the
    forwarding function, and the theorem is that it preserves the mark
    field by field. *)

Definition reencode (nev : list bool) (fs : list field) : bytes :=
  hencode nev fs.

Theorem reencode_keeps_never_indexed nev fs :
  reencode nev fs = hencode nev fs.
Proof. reflexivity. Qed.

(** A never-indexed field goes out never indexed, octet for octet: the
    representation is not a choice this encoder can make differently. *)
Theorem never_indexed_octet f fs nev :
  hencode (true :: nev) (f :: fs)
  = x10 :: (enc_str (fst f) ++ enc_str (snd f)) ++ hencode nev fs.
Proof. reflexivity. Qed.

(** Dropping the mark would change the octets, which is what §7.1.3
    forbids: the two blocks differ in their first octet. *)
Theorem dropping_the_mark_changes_the_block f fs nev :
  hencode (true :: nev) (f :: fs) <> hencode (false :: nev) (f :: fs).
Proof.
  cbn [hencode enc_field]. intros H. injection H as H. discriminate.
Qed.

(** ** §4.2: the dynamic table size update

    "An encoder can choose to use less capacity than this maximum size,
    but the chosen size MUST stay lower than or equal to the maximum
    set by the protocol"; "this dynamic table size update MUST occur at
    the beginning of the first header block following the change"; "in
    the case that this size is changed more than once in this interval,
    the smallest maximum table size that the encoder sent MUST be
    signaled".

    The update is the 001 pattern of §6.3, so emitting one at the front
    is exactly what [H2Settings.dts_first] looks for -- the receiving
    side of this rule, proved in stage H2-S4. *)

Definition enc_table_update (k : nat) : bytes := [blen (32 + k)].

Definition emit_block (updates : list nat) (nev : list bool) (fs : list field)
  : bytes :=
  match updates with
  | [] => hencode nev fs
  | _ => enc_table_update (fold_right Nat.min (hd 0 updates) updates)
           ++ hencode nev fs
  end.

(** The chosen size must not exceed the protocol's maximum. *)
Definition update_ok (max : nat) (updates : list nat) : bool :=
  forallb (fun k => Nat.leb k max) updates.

(** "The smallest maximum table size that the encoder sent MUST be
    signaled": the octet carries the minimum of the interval's values,
    not the last one. *)
Theorem emit_block_signals_smallest k1 k2 nev fs :
  emit_block [k1; k2] nev fs
  = enc_table_update (Nat.min k1 (Nat.min k2 k1)) ++ hencode nev fs.
Proof. reflexivity. Qed.

Theorem update_smallest_is_min k1 k2 :
  Nat.min k1 (Nat.min k2 k1) = Nat.min k1 k2.
Proof. lia. Qed.

(** And it is at the front, in the form §4.3.1's receiver looks for. *)
Theorem emit_block_update_first k nev fs :
  k < 32 ->
  dts_first (emit_block [k] nev fs) = true.
Proof.
  intros Hk. unfold emit_block, enc_table_update, dts_first.
  cbn [app fold_right hd]. rewrite Nat.min_id.
  assert (H256 : 32 + k < 256) by lia.
  pose proof (blen_nat (32 + k) H256) as Hb. unfold bnat in Hb.
  rewrite Hb.
  apply andb_true_intro. split; apply Nat.leb_le; lia.
Qed.

(** With no change to signal the block opens with the fields, which is
    the other half of §4.3.1: the check is only on the first block
    after a reduction. *)
Theorem emit_block_no_update nev fs :
  emit_block [] nev fs = hencode nev fs.
Proof. reflexivity. Qed.

(** ** Examples *)

Definition nm : bytes := [x61; x62].
Definition vl : bytes := [x63].

Example ex_enc_field :
  enc_field false (nm, vl) = [x00; x02; x61; x62; x01; x63].
Proof. vm_compute. reflexivity. Qed.

Example ex_enc_never :
  enc_field true (nm, vl) = [x10; x02; x61; x62; x01; x63].
Proof. vm_compute. reflexivity. Qed.

Example ex_roundtrip_two :
  hdecode p_std (hencode [false; true] [(nm, vl); (vl, nm)])
  = Some [(nm, vl); (vl, nm)].
Proof. vm_compute. reflexivity. Qed.

Example ex_roundtrip_empty_value :
  hdecode p_std (hencode [] [(nm, [])]) = Some [(nm, [])].
Proof. vm_compute. reflexivity. Qed.

Example ex_table_update_block :
  emit_block [16; 8] [] [(nm, vl)]
  = [x28; x00; x02; x61; x62; x01; x63].
Proof. vm_compute. reflexivity. Qed.

Example ex_update_ok :
  (update_ok 16 [16; 8], update_ok 8 [16; 8]) = (true, false).
Proof. vm_compute. reflexivity. Qed.
