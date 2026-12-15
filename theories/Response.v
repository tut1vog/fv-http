(** * Responses (RFC 9112 §4, §6.3; RFC 9110 §15)

    The response direction, as seen by a client reading one response to a
    request with a known method.  Two things differ from requests:

    - the message body length depends on the request method and on the
      status code (RFC 9112 §6.3 items 1 and 2), and
    - a response may be delimited by the server closing the connection
      (items 3 and 7), so the relation takes [eof]: whether the input is
      everything the connection will ever carry.

    The field section and the chunked coding are the request ones
    ([Spec.Fields], [Spec.Chunked]), at the same profile positions; the
    decision points that only responses have come in S2b.

    Results, mirroring the request side:
    - [spec_resp_sound]: the executable [spec_resp p] stays inside the
      RFC-level relation [RAllowed];
    - [spec_resp_complete]: every [Resp p] parse is found by [spec_resp p]
      with the same boundary and connection state, up to SP runs;
    - [Resp_mono]: a larger profile accepts more, with the same parse;
    - [resp_unique]: on one input, no two profiles split a response
      differently. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Viable Grammar Facts Spec SpRun Exec Sound Complete Mono Prefix Wait Dead.
Import ListNotations.

(** ** Fixed-length rules *)

Fixpoint fixed_len (r : rule) : option nat :=
  match r with
  | REps => Some 0
  | RRange _ _ => Some 1
  | RSeq a b =>
      match fixed_len a, fixed_len b with Some m, Some n => Some (m + n) | _, _ => None end
  | RAlt a b =>
      match fixed_len a, fixed_len b with
      | Some m, Some n => if m =? n then Some m else None
      | _, _ => None
      end
  | RStar _ => None
  end.

Lemma fixed_len_sound r w : matches r w -> forall n, fixed_len r = Some n -> length w = n.
Proof.
  induction 1 as [|lo hi c _|a b u v Ha IHa Hb IHb|a b u Ha IHa|a b u Hb IHb|a|a u v _ _ _ _];
    simpl; intros n E; try discriminate.
  - injection E as <-. reflexivity.
  - injection E as <-. reflexivity.
  - destruct (fixed_len a) as [m|], (fixed_len b) as [k|]; try discriminate.
    injection E as <-. rewrite length_app, (IHa m), (IHb k); reflexivity.
  - destruct (fixed_len a) as [m|], (fixed_len b) as [k|]; try discriminate.
    destruct (m =? k); [|discriminate]. injection E as <-. apply IHa. reflexivity.
  - destruct (fixed_len a) as [m|], (fixed_len b) as [k|]; try discriminate.
    destruct (m =? k) eqn:Q; [|discriminate]. apply Nat.eqb_eq in Q. subst k.
    injection E as <-. apply IHb. reflexivity.
Qed.

(** ** Status line (RFC 9112 §4) *)

(** status-code = 3DIGIT *)
Definition status_code : rule := RSeq DIGIT (RSeq DIGIT DIGIT).
(** reason-phrase = 1*( HTAB / SP / VCHAR / obs-text ), optional in
    status-line, so its star here. *)
Definition reason_phrase : rule := RStar (RAlts [HTAB_r; SP_r; VCHAR; obs_text]).

Lemma version_len v : matches HTTP_version v -> length v = 8.
Proof. intros H. exact (fixed_len_sound _ _ H 8 eq_refl). Qed.

Lemma status_len s : matches status_code s -> length s = 3.
Proof. intros H. exact (fixed_len_sound _ _ H 3 eq_refl). Qed.

(** ** Response profiles

    The decision points of a response parser.  [rp_base] supplies the line,
    field-section and framing points shared with requests (bare LF, bare
    CR, obs-fold, NUL, CTL, Transfer-Encoding with Content-Length, ...),
    read at the same positions; the request-only points of [rp_base]
    (leading empty lines, request-line whitespace, userinfo) are not used.
    A response profile is separate from a request profile because one
    implementation may parse requests and responses differently.

    RFC 9112 §5.2: a user agent MUST replace an obs-fold in a response by
    SP, while a proxy or gateway may instead discard the response; so both
    values of [unfold_obs_fold_fields] are RFC choices here too. *)
Record RProfile := mkRProfile {
  rp_base : Profile;
  (** RFC 9112 §4: "recipients MAY instead parse on whitespace-delimited
      word boundaries" in the status-line. *)
  lenient_status_line : bool;
}.

Definition rstrict : RProfile := mkRProfile strict false.
Definition rlenient : RProfile := mkRProfile lenient true.

Definition rprofile_le (rp rq : RProfile) : Prop :=
  profile_le (rp_base rp) (rp_base rq) /\
  (lenient_status_line rp = true -> lenient_status_line rq = true).

Lemma rprofile_le_lenient rp : rprofile_le rp rlenient.
Proof. split; [apply profile_le_lenient|reflexivity]. Qed.

Lemma rprofile_le_strict rp : rprofile_le rstrict rp.
Proof. split; [apply profile_le_strict|discriminate]. Qed.

(** The reason phrase is reported without surrounding whitespace, so that
    the strict and the word-boundary readings of a line agree on it. *)
Definition ltrim_lws (u : bytes) : bytes := snd (span is_lenient_ws u).
Definition trim_lws (u : bytes) : bytes := rev (ltrim_lws (rev (ltrim_lws u))).

Definition starts_lws (u : bytes) : bool :=
  match u with [] => true | b :: _ => is_lenient_ws b end.

(** status-line = HTTP-version SP status-code SP [ reason-phrase ].  The
    second SP is required even when the reason phrase is empty.  Under
    [lenient_status_line], any run of whitespace (SP, HTAB, VT, FF, CR)
    separates the version from the code, the code is followed by
    whitespace or the end of the line, and leading and trailing whitespace
    is ignored. *)
Inductive StatusLine (rp : RProfile) : bytes -> nat * nat -> nat -> bytes -> Prop :=
| SL_strict v s r :
    matches HTTP_version v -> matches status_code s -> matches reason_phrase r ->
    StatusLine rp (v ++ SP :: s ++ SP :: r) (version_of v) (decimal_value s) (trim_lws (SP :: r))
| SL_lenient w0 v w1 s rest :
    lenient_status_line rp = true ->
    matches (RStar lenient_ws) w0 -> matches (RPlus lenient_ws) w1 ->
    matches HTTP_version v -> matches status_code s ->
    starts_lws rest = true -> matches reason_phrase (trim_lws rest) ->
    StatusLine rp (w0 ++ v ++ w1 ++ s ++ rest) (version_of v) (decimal_value s) (trim_lws rest).

(** ** Messages *)

Record response := mkResponse {
  rsp_version : nat * nat;
  rsp_status : nat;
  rsp_reason : bytes;
  rsp_fields : list field;
  rsp_body : bytes;
  rsp_trailers : list field;
}.

(** What the connection carries after the response: more responses
    ([CKeep]), nothing ([CClose]), or bytes of another protocol
    ([CTunnel]: a 2xx answer to CONNECT, or 101 Switching Protocols). *)
Inductive conn := CKeep | CClose | CTunnel.

Definition s_HEAD : bytes := [x48; x45; x41; x44].

(** RFC 9112 §6.3 item 2 and RFC 9110 §15.2.2: after these the connection
    is no longer HTTP/1.1. *)
Definition tunnel (m : bytes) (st : nat) : bool :=
  (bytes_eqb m s_CONNECT && (200 <=? st) && (st <? 300)) || (st =? 101).

(** RFC 9112 §6.3 item 1: no content, whatever the header fields say
    (and §6.3: "A client MUST ignore any Content-Length or
    Transfer-Encoding header fields received in such a message"). *)
Definition no_body (m : bytes) (st : nat) : bool :=
  bytes_eqb m s_HEAD || ((100 <=? st) && (st <? 200)) || (st =? 204) || (st =? 304).

(** RFC 9112 §6.3 item 3, second half: Transfer-Encoding is present and
    chunked is not the final coding, so the response is delimited by the
    server closing the connection.  The other checks on Transfer-Encoding
    are the ones of the request side. *)
Definition TeClose (p : Profile) (minor : nat) (fs : list field) : Prop :=
  let te := field_values s_transfer_encoding fs in
  let els := list_elems te in
  te <> [] /\ els <> [] /\ Forall (matches transfer_coding) els /\
  last (map coding_name els) [] <> s_chunked /\
  (field_values s_content_length fs <> [] -> te_with_cl p = true) /\
  (minor = 0 -> te_in_http10 p = true).

(** ** Message body (RFC 9112 §6.3, response cases) *)
Inductive RBody (p : Profile) (eof : bool) (m : bytes) (st minor : nat) (fs : list field) :
  bytes -> bytes -> list field -> bytes -> conn -> Prop :=
| RB_tunnel x :
    tunnel m st = true ->
    RBody p eof m st minor fs x [] [] x CTunnel
| RB_nobody x :
    tunnel m st = false -> no_body m st = true ->
    RBody p eof m st minor fs x [] [] x CKeep
| RB_te_close x :
    tunnel m st = false -> no_body m st = false ->
    TeClose p minor fs -> eof = true ->
    RBody p eof m st minor fs x x [] [] CClose
| RB_eof x :
    (* item 7: neither field, so read until the connection closes *)
    tunnel m st = false -> no_body m st = false ->
    field_values s_transfer_encoding fs = [] -> field_values s_content_length fs = [] ->
    eof = true ->
    RBody p eof m st minor fs x x [] [] CClose
| RB_framed x body tr x' forced :
    (* items 3 (chunked), 4 and 5: framed as for a request *)
    tunnel m st = false -> no_body m st = false ->
    (field_values s_transfer_encoding fs <> [] \/ field_values s_content_length fs <> []) ->
    Body p minor fs x body tr x' forced ->
    RBody p eof m st minor fs x body tr x' (if forced then CClose else CKeep).

(** RFC 9112 §9.3: a connection may always be closed after a response; it
    stays open only if persistence applies; a tunnel is a tunnel. *)
Definition conn_ok (c0 : conn) (minor : nat) (fs : list field) (c : conn) : Prop :=
  match c0 with
  | CTunnel => c = CTunnel
  | CClose => c = CClose
  | CKeep => c = CClose \/ (c = CKeep /\ persistent minor fs = true)
  end.

(** ** One response *)
Inductive RHead (rp : RProfile) : bytes -> nat * nat -> nat -> bytes -> list field -> bytes -> Prop :=
| RH_intro x c x1 ver st rs fs x' :
    pline (rp_base rp) PStart x = LOk c x1 ->
    StatusLine rp c ver st rs ->
    Fields (rp_base rp) PFields None true x1 fs x' ->
    RHead rp x ver st rs fs x'.

Inductive Resp (rp : RProfile) (eof : bool) (m : bytes) :
  bytes -> response -> bytes -> conn -> Prop :=
| Rs_intro x maj minor st rs fs x1 body tr x' c0 c :
    RHead rp x (maj, minor) st rs fs x1 ->
    maj = 1 ->
    RBody (rp_base rp) eof m st minor fs x1 body tr x' c0 ->
    conn_ok c0 minor fs c ->
    Resp rp eof m x (mkResponse (maj, minor) st rs fs body tr) x' c.

(** ** Dead ends and liveness (validation V6, response direction)

    As for requests ([Spec.HeadDead], [Spec.BodyDead]): a client must not
    wait on a status-line or field name that no completion can make
    valid, on chunked content whose chunk-size line or data is dead, or
    after a complete header section that is not valid.  [sl_rule] covers
    every status-line under any response profile: lenient whitespace,
    version, whitespace, status code, then nothing or whitespace followed
    by reason-phrase octets and whitespace. *)
Definition reason_class : rule :=
  RAlts [HTAB_r; SP_r; VCHAR; obs_text; RChar x0b; RChar x0c; RChar CR].

Definition sl_rule : rule :=
  RSeq (RStar lenient_ws) (RSeq HTTP_version (RSeq (RPlus lenient_ws) (RSeq status_code
    (ROpt (RSeq lenient_ws (RStar reason_class)))))).

Definition status_dead (u : bytes) : bool := negb (viable sl_rule (norm u)).

Inductive RHeadDead : bytes -> Prop :=
| RHD_here u : split_lf u = None -> status_dead u = true -> RHeadDead u
| RHD_fields x b c x1 : next_line true x = LOk (b :: c) x1 -> FieldsDead x1 -> RHeadDead x.

(** A complete header section: a non-empty first line, then field lines up
    to an empty line, read with the most generous line reading. *)
Definition RHeadEnded (x : bytes) : Prop :=
  exists b c x1, next_line true x = LOk (b :: c) x1 /\ FieldsEnded x1.

(** The header section is valid for the most lenient profile and its
    framing is one under which the response can still complete. *)
Definition RHeadValid (m x : bytes) : Prop :=
  exists minor st rs fs x1, RHead rlenient x (1, minor) st rs fs x1 /\
    (tunnel m st = true \/ no_body m st = true \/ TeClose (rp_base rlenient) minor fs \/
     (field_values s_transfer_encoding fs = [] /\ field_values s_content_length fs = []) \/
     exists f, Framing (rp_base rlenient) minor fs f).

(** Chunked content (the final coding is chunked) that is dead. *)
Definition RBodyDead (m x : bytes) : Prop :=
  exists minor st rs fs x1, RHead rlenient x (1, minor) st rs fs x1 /\
    tunnel m st = false /\ no_body m st = false /\ field_values s_transfer_encoding fs <> [] /\
    last (map coding_name (list_elems (field_values s_transfer_encoding fs))) [] = s_chunked /\
    ChunksDead x1.

(** ** The RFC-level relation *)
Inductive routcome :=
| RAccept (r : response) (rest : bytes) (c : conn)
| RReject
| RNeedMore.

(** ** Recipient roles (RFC 9112 §5.1, §5.2)

    Two response rules depend on who receives the response:
    - §5.2: "A user agent that receives an obs-fold in a response message
      [...] MUST replace each received obs-fold with one or more SP octets
      prior to interpreting the field value."  A proxy or gateway may
      instead discard the message and answer 502.
    - §5.1: "A proxy MUST remove any such whitespace [between a field name
      and the colon] from a response message before forwarding."  A user
      agent may reject it.
    [rfloor ro] is the least a recipient in role [ro] must accept: the
    strict profile plus the choice that the role makes mandatory. *)
Inductive rrole := RoleUA | RoleProxy.

Definition strict_ua : Profile :=
  mkProfile false false false false false false true true false false false false
            false false false false false false false false false false false false.
Definition strict_px : Profile :=
  mkProfile false false false false false false false false false false false false
            false false false false false false false false false false true false.

Definition rfloor (ro : rrole) : RProfile :=
  mkRProfile (match ro with RoleUA => strict_ua | RoleProxy => strict_px end) false.

Lemma rprofile_le_floor_lenient ro : rprofile_le (rfloor ro) rlenient.
Proof. apply rprofile_le_lenient. Qed.

Lemma rprofile_le_strict_floor ro : rprofile_le rstrict (rfloor ro).
Proof. apply rprofile_le_strict. Qed.

(** A client may reject when no extension of the input (no extension at
    all once the connection has closed) is a well-formed response for the
    least its role must accept; it may wait only while the connection is
    open, nothing such is complete, and the input is live: a complete
    header section is valid with a framing that can still complete, and
    no partial line or chunked content is dead (validation V6). *)
Definition RAllowed (ro : rrole) (eof : bool) (m x : bytes) (o : routcome) : Prop :=
  match o with
  | RAccept r rest c => Resp rlenient eof m x r rest c
  | RReject =>
      ~ exists y e r rest c, Resp (rfloor ro) e m (x ++ y) r rest c /\ (eof = true -> y = [] /\ e = true)
  | RNeedMore => eof = false /\ (~ exists r rest c, Resp (rfloor ro) false m x r rest c) /\
      (RHeadEnded x -> RHeadValid m x) /\ ~ RHeadDead x /\ ~ RBodyDead m x
  end.

(** ** The executable layer *)

Definition te_close_b (p : Profile) (minor : nat) (fs : list field) : bool :=
  let te := field_values s_transfer_encoding fs in
  let els := list_elems te in
  negb (is_nil_list te) && negb (is_nil_list els) && forallb (matchb transfer_coding) els &&
  negb (bytes_eqb (last (map coding_name els) []) s_chunked) &&
  (is_nil_list (field_values s_content_length fs) || te_with_cl p) &&
  (negb (minor =? 0) || te_in_http10 p).

Definition statusline_exec (rp : RProfile) (c : bytes) : option (nat * nat * nat * bytes) :=
  let (w0, r0) := span is_lenient_ws c in
  let (v, r1) := span not_lws r0 in
  let (w1, r2) := span is_lenient_ws r1 in
  let (s, rest) := span not_lws r2 in
  if matchb HTTP_version v && matchb status_code s &&
     ((is_nil w0 && bytes_eqb w1 [SP] &&
       match rest with b :: r => byte_eqb b SP && matchb reason_phrase r | [] => false end)
      || (lenient_status_line rp && matchb (RPlus lenient_ws) w1 && matchb reason_phrase (trim_lws rest)))
  then Some (version_of v, decimal_value s, trim_lws rest) else None.

Definition rhead_exec (rp : RProfile) (fuel : nat) (x : bytes)
  : res (nat * nat * nat * bytes * list field) :=
  match pline (rp_base rp) PStart x with
  | LMore => if status_dead x then Err 0 else More
  | LBad => Err 0
  | LOk c x1 =>
      match statusline_exec rp c with
      | Some (ver, st, rs) =>
          res_map (fun fs => (ver, st, rs, fs)) (fields_loop (rp_base rp) PFields fuel None true x1)
      | None => Err 0
      end
  end.

Definition rbody_exec (p : Profile) (eof : bool) (fuel : nat) (m : bytes) (st minor : nat)
           (fs : list field) (x : bytes) : res (bytes * list field * conn) :=
  if tunnel m st then Ok ([], [], CTunnel) x
  else if no_body m st then Ok ([], [], CKeep) x
  else if te_close_b p minor fs
          || (is_nil_list (field_values s_transfer_encoding fs)
              && is_nil_list (field_values s_content_length fs))
  then (if eof then Ok (x, [], CClose) [] else @More (bytes * list field * conn))
  else res_map (fun bt : bytes * list field * bool => let '(b, tr, f) := bt in (b, tr, if f then CClose else CKeep)) (body_exec p fuel minor fs x).

Definition conn_exec (c0 : conn) (minor : nat) (fs : list field) : conn :=
  match c0 with CKeep => if persistent minor fs then CKeep else CClose | c => c end.

Definition resp_exec (rp : RProfile) (eof : bool) (fuel : nat) (m x : bytes) : res (response * conn) :=
  match rhead_exec rp fuel x with
  | Ok (maj, minor, st, rs, fs) x1 =>
      if negb (maj =? 1) then Err 0
      else res_map (fun '(b, tr, c0) => (mkResponse (maj, minor) st rs fs b tr, conn_exec c0 minor fs))
                   (rbody_exec (rp_base rp) eof fuel m st minor fs x1)
  | Err s => Err s
  | More => More
  | OutOfFuel => OutOfFuel
  end.

Definition spec_resp (rp : RProfile) (eof : bool) (m x : bytes) : routcome :=
  match resp_exec rp eof (S (length x)) m x with
  | Ok (r, c) rest => RAccept r rest c
  | Err _ => RReject
  | More | OutOfFuel => if eof then RReject else RNeedMore
  end.

Definition rsp_sim (r r' : response) : Prop :=
  rsp_version r = rsp_version r' /\ rsp_status r = rsp_status r' /\ rsp_reason r = rsp_reason r' /\
  fs_sim (rsp_fields r) (rsp_fields r') /\ rsp_body r = rsp_body r' /\
  fs_sim (rsp_trailers r) (rsp_trailers r').

Lemma rsp_sim_sym r r' : rsp_sim r r' -> rsp_sim r' r.
Proof. intros (A & B & C & D & E & F). repeat split; auto using fs_sim_sym. Qed.

Lemma rsp_sim_trans r1 r2 r3 : rsp_sim r1 r2 -> rsp_sim r2 r3 -> rsp_sim r1 r3.
Proof.
  intros (A & B & C & D & E & F) (A' & B' & C' & D' & E' & F').
  repeat split; try congruence; eauto using fs_sim_trans.
Qed.

(** ** Facts about the framing decision *)

Lemma forallb_matchb r l : forallb (matchb r) l = true <-> Forall (matches r) l.
Proof.
  rewrite forallb_forall, Forall_forall.
  split; intros H u Hu; apply matchb_spec; auto; apply H; auto.
Qed.

Lemma is_nil_list_iff {A} (l : list A) : is_nil_list l = true <-> l = [].
Proof. destruct l; simpl; split; congruence. Qed.

Lemma is_nil_list_len {A B} (l : list A) (l' : list B) :
  length l = length l' -> is_nil_list l = is_nil_list l'.
Proof. destruct l, l'; simpl; congruence. Qed.

Lemma te_close_b_iff p minor fs : te_close_b p minor fs = true <-> TeClose p minor fs.
Proof.
  unfold te_close_b, TeClose.
  rewrite !andb_true_iff, !negb_true_iff, !orb_true_iff, forallb_matchb.
  split.
  - intros [[[[[N1 N2] F] L] C] V]. repeat split; auto.
    + intros E. rewrite E in N1. discriminate.
    + intros E. rewrite E in N2. discriminate.
    + intros E. rewrite E in L. rewrite (proj2 (bytes_eqb_eq s_chunked s_chunked) eq_refl) in L.
      discriminate.
    + intros Hc. destruct C as [C|C]; auto. apply is_nil_list_iff in C. contradiction.
    + intros M. subst minor. destruct V as [V|V]; [discriminate|auto].
  - intros (N1 & N2 & F & L & C & V). repeat split; auto.
    + destruct (field_values s_transfer_encoding fs); [contradiction|reflexivity].
    + destruct (list_elems _); [contradiction|reflexivity].
    + destruct (bytes_eqb _ _) eqn:E; [apply bytes_eqb_eq in E; contradiction|reflexivity].
    + destruct (field_values s_content_length fs) eqn:E; [left; reflexivity|right; apply C; discriminate].
    + destruct minor; [right; auto|left; reflexivity].
Qed.

Lemma te_close_b_sim p minor fs fs' : fs_sim fs fs' -> te_close_b p minor fs = te_close_b p minor fs'.
Proof.
  intros Hs. unfold te_close_b.
  pose proof (field_values_sim s_transfer_encoding _ _ Hs) as Vte.
  pose proof (field_values_sim s_content_length _ _ Hs) as Vcl.
  assert (Els : map sq (list_elems (field_values s_transfer_encoding fs)) =
                map sq (list_elems (field_values s_transfer_encoding fs'))).
  { rewrite <- (list_elems_sq (field_values s_transfer_encoding fs)),
            <- (list_elems_sq (field_values s_transfer_encoding fs')), Vte. reflexivity. }
  rewrite (is_nil_list_len _ _ (map_sq_length _ _ Vte)),
          (is_nil_list_len _ _ (map_sq_length _ _ Els)),
          (map_sq_forallb _ _ _ Cl_transfer_coding Els),
          (map_sq_coding _ _ Els),
          (is_nil_list_len _ _ (map_sq_length _ _ Vcl)).
  reflexivity.
Qed.

Lemma Body_not_te_close p minor fs x b tr x' f :
  Body p minor fs x b tr x' f -> te_close_b p minor fs = false.
Proof.
  intros H. destruct (te_close_b p minor fs) eqn:E; [|reflexivity].
  apply te_close_b_iff in E as (N1 & _ & _ & L & _).
  destruct H as [? ? ? ? _ _ _ Hl|? ? ? ? Hte|? Hte]; try contradiction.
Qed.

Lemma span_rest P u l r : span P u = (l, r) -> hd_ok P r.
Proof.
  revert l r; induction u as [|b u IH]; intros l r E; simpl in E.
  - injection E as <- <-. exact I.
  - destruct (P b) eqn:Pb.
    + specialize (IH (fst (span P u)) (snd (span P u))).
      destruct (span P u) as [l0 r0]. injection E as <- <-. exact (IH eq_refl).
    + injection E as <- <-. exact Pb.
Qed.

Lemma status_not_lws : alpha_ok not_lws status_code = true. Proof. vm_compute. reflexivity. Qed.

(** ** Soundness of the executable layer *)
Section RSound.
  Variable rp : RProfile.
  Local Abbreviation p := (rp_base rp).

  Lemma statusline_exec_sound c ver st rs :
    statusline_exec rp c = Some (ver, st, rs) -> StatusLine rp c ver st rs.
  Proof.
    unfold statusline_exec.
    destruct (span is_lenient_ws c) as [w0 r0] eqn:S0.
    destruct (span not_lws r0) as [v r1] eqn:S1.
    destruct (span is_lenient_ws r1) as [w1 r2] eqn:S2.
    destruct (span not_lws r2) as [s rest] eqn:S3.
    pose proof (span_spec _ _ _ _ S0). pose proof (span_spec _ _ _ _ S1).
    pose proof (span_spec _ _ _ _ S2). pose proof (span_spec _ _ _ _ S3). subst.
    destruct (matchb HTTP_version v && matchb status_code s && (_ || _)) eqn:G; [|discriminate].
    intros H; injection H as <- <- <-.
    rewrite !andb_true_iff, orb_true_iff in G. destruct G as [[Gv Gs] [Gst|Gl]];
      apply matchb_spec in Gv, Gs.
    - rewrite !andb_true_iff in Gst. destruct Gst as [[G0 G1] Gr].
      apply is_nil_true in G0. apply bytes_eqb_eq in G1. subst w0 w1.
      destruct rest as [|b r]; [discriminate|]. apply andb_true_iff in Gr as [Gb Gr].
      apply byte_eqb_eq in Gb. subst b. apply matchb_spec in Gr. simpl.
      exact (SL_strict rp v s r Gv Gs Gr).
    - rewrite !andb_true_iff in Gl. destruct Gl as [[Gle G1] Gr]. apply matchb_spec in G1, Gr.
      apply SL_lenient; auto.
      + exact (lws_star w0 (span_forall _ _ _ _ S0)).
      + pose proof (span_rest _ _ _ _ S3) as Hd. destruct rest as [|b r]; [reflexivity|].
        simpl in Hd |- *. unfold not_lws in Hd. apply negb_false_iff in Hd. exact Hd.
  Qed.

  Lemma rhead_exec_sound n x ver st rs fs x' :
    rhead_exec rp n x = Ok (ver, st, rs, fs) x' -> RHead rp x ver st rs fs x'.
  Proof.
    unfold rhead_exec. destruct (pline p PStart x) as [c x1| |] eqn:E; try discriminate;
      [|destruct (status_dead x); discriminate].
    destruct (statusline_exec rp c) as [[[ver0 st0] rs0]|] eqn:S; [|discriminate].
    intros H. apply res_map_ok in H as [fs0 [Hf Heq]]. injection Heq as <- <- <- <-.
    eapply RH_intro; eauto using statusline_exec_sound, fields_loop_sound.
  Qed.

  Lemma rbody_exec_sound eof n m st minor fs x b tr x' c :
    rbody_exec p eof n m st minor fs x = Ok (b, tr, c) x' -> RBody p eof m st minor fs x b tr x' c.
  Proof.
    unfold rbody_exec.
    destruct (tunnel m st) eqn:Tu; [intros H; injection H as <- <- <- <-; apply RB_tunnel; auto|].
    destruct (no_body m st) eqn:Nb; [intros H; injection H as <- <- <- <-; apply RB_nobody; auto|].
    destruct (te_close_b p minor fs) eqn:Tc; simpl.
    - destruct eof; [|discriminate]. intros H; injection H as <- <- <- <-.
      apply RB_te_close; auto. apply te_close_b_iff; auto.
    - destruct (is_nil_list (field_values s_transfer_encoding fs)
                && is_nil_list (field_values s_content_length fs)) eqn:Nn.
      + destruct eof; [|discriminate]. intros H; injection H as <- <- <- <-.
        apply andb_true_iff in Nn as [N1 N2]. apply is_nil_list_iff in N1, N2.
        apply RB_eof; auto.
      + intros H. apply res_map_ok in H as [[[b0 tr0] f] [Hb Heq]]. injection Heq as <- <- Ec. subst c.
        apply RB_framed; auto; [|eapply body_exec_sound; eauto].
        destruct (field_values s_transfer_encoding fs); [|left; discriminate].
        destruct (field_values s_content_length fs); [discriminate|right; discriminate].
  Qed.

  Lemma conn_exec_ok c0 minor fs : conn_ok c0 minor fs (conn_exec c0 minor fs).
  Proof.
    destruct c0; simpl; auto. destruct (persistent minor fs) eqn:E; [right; auto|left; auto].
  Qed.

  Lemma resp_exec_sound eof n m x r x' c :
    resp_exec rp eof n m x = Ok (r, c) x' -> Resp rp eof m x r x' c.
  Proof.
    unfold resp_exec.
    destruct (rhead_exec rp n x) as [[[[[maj minor] st] rs] fs] x1| | |] eqn:H; try discriminate.
    destruct (negb (maj =? 1)) eqn:V; [discriminate|]. apply negb_false_iff, Nat.eqb_eq in V.
    intros E. apply res_map_ok in E as [[[b tr] c0] [Hb Heq]]. injection Heq as Er Ec. subst r c.
    econstructor; eauto using rhead_exec_sound, rbody_exec_sound, conn_exec_ok.
  Qed.
End RSound.

(** ** Completeness of the executable layer *)
Section RComplete.
  Variable rp : RProfile.
  Local Abbreviation p := (rp_base rp).

  Lemma statusline_exec_complete c ver st rs :
    StatusLine rp c ver st rs -> statusline_exec rp c = Some (ver, st, rs).
  Proof.
    intros H. unfold statusline_exec.
    destruct H as [v s r Hv Hs Hr|w0 v w1 s rest Hl H0 H1 Hv Hs Hst Hr].
    - pose proof (Forall_negb _ _ (alpha_ok_sound _ _ _ version_not_lws Hv)) as Fv.
      pose proof (Forall_negb _ _ (alpha_ok_sound _ _ _ status_not_lws Hs)) as Fs.
      pose proof (not_nullable_nonempty _ _ version_nn Hv) as Nv.
      assert (Ns : s <> []) by (intros E; subst s; discriminate (status_len _ Hs)).
      rewrite (span_stop is_lenient_ws (v ++ SP :: s ++ SP :: r)); [|apply hd_ok_app; auto].
      rewrite (span_take not_lws v (SP :: s ++ SP :: r));
        [|eapply Forall_impl; [|exact Fv]; intros b Hb; unfold not_lws; rewrite Hb; auto|reflexivity].
      rewrite (span_cons1 is_lenient_ws SP (s ++ SP :: r)); [|reflexivity|apply hd_ok_app; auto].
      rewrite (span_take not_lws s (SP :: r));
        [|eapply Forall_impl; [|exact Fs]; intros b Hb; unfold not_lws; rewrite Hb; auto|reflexivity].
      apply matchb_spec in Hv, Hs, Hr. rewrite Hv, Hs. simpl. rewrite Hr. reflexivity.
    - pose proof (Forall_negb _ _ (alpha_ok_sound _ _ _ version_not_lws Hv)) as Fv.
      pose proof (Forall_negb _ _ (alpha_ok_sound _ _ _ status_not_lws Hs)) as Fs.
      pose proof (not_nullable_nonempty _ _ version_nn Hv) as Nv.
      assert (Ns : s <> []) by (intros E; subst s; discriminate (status_len _ Hs)).
      pose proof (star_charclass _ _ lenient_ws_cc H0) as F0.
      destruct (plus_charclass _ _ lenient_ws_cc H1) as [N1 F1].
      rewrite (span_take is_lenient_ws w0 (v ++ w1 ++ s ++ rest)); [|exact F0|apply hd_ok_app; auto].
      rewrite (span_take not_lws v (w1 ++ s ++ rest));
        [|eapply Forall_impl; [|exact Fv]; intros b Hb; unfold not_lws; rewrite Hb; auto|].
      2:{ apply hd_ok_app; auto. eapply Forall_impl; [|exact F1]. intros b Hb.
          unfold not_lws. change (negb (matchb lenient_ws [b]) = false). rewrite Hb. reflexivity. }
      rewrite (span_take is_lenient_ws w1 (s ++ rest)); [|exact F1|apply hd_ok_app; auto].
      rewrite (span_take not_lws s rest);
        [|eapply Forall_impl; [|exact Fs]; intros b Hb; unfold not_lws; rewrite Hb; auto|].
      2:{ destruct rest as [|b t]; [exact I|]. simpl in Hst |- *. unfold not_lws. rewrite Hst. reflexivity. }
      apply matchb_spec in Hv, Hs, H1, Hr. rewrite Hv, Hs, Hl, H1, Hr. simpl.
      rewrite orb_true_r. reflexivity.
  Qed.

  Lemma RHead_length x ver st rs fs x' : RHead rp x ver st rs fs x' -> length x' < length x.
  Proof.
    intros [x0 c x1 ver0 st0 rs0 fs0 x0' E _ HF].
    unfold pline in E. llen E. pose proof (Fields_length _ _ _ _ _ _ _ HF). lia.
  Qed.

  Lemma rhead_exec_complete x ver st rs fs x' :
    RHead rp x ver st rs fs x' -> forall n, length x < n ->
    exists fs', rhead_exec rp n x = Ok (ver, st, rs, fs') x' /\ fs_sim fs fs'.
  Proof.
    intros [x0 c x1 ver0 st0 rs0 fs0 x0' E Hs HF] n Hlt.
    unfold rhead_exec. rewrite E, (statusline_exec_complete _ _ _ _ Hs).
    unfold pline in E. llen E.
    destruct (fields_loop_complete p _ _ _ _ _ _ HF None n I) as (fs' & E' & Hf); [lia|].
    rewrite E'. exists fs'. split; [reflexivity|exact Hf].
  Qed.

  Lemma rbody_exec_complete eof m st minor fs fs' x b tr x' c :
    RBody p eof m st minor fs x b tr x' c -> fs_sim fs fs' -> forall n, length x < n ->
    exists tr', rbody_exec p eof n m st minor fs' x = Ok (b, tr', c) x' /\ fs_sim tr tr'.
  Proof.
    intros H Hs n Hlt. unfold rbody_exec.
    pose proof (map_sq_nil _ _ (field_values_sim s_transfer_encoding _ _ Hs)) as Nte.
    pose proof (map_sq_nil _ _ (field_values_sim s_content_length _ _ Hs)) as Ncl.
    destruct H as [x Tu|x Tu Nb|x Tu Nb Tc E|x Tu Nb Hte Hcl E|x body tr x' f Tu Nb Hne Hb].
    - rewrite Tu. exists []. split; [reflexivity|constructor].
    - rewrite Tu, Nb. exists []. split; [reflexivity|constructor].
    - rewrite Tu, Nb. apply te_close_b_iff in Tc. rewrite <- (te_close_b_sim _ _ _ _ Hs), Tc. subst eof.
      exists []. split; [reflexivity|constructor].
    - rewrite Tu, Nb, (proj1 Nte Hte), (proj1 Ncl Hcl), orb_true_r. subst eof.
      exists []. split; [reflexivity|constructor].
    - rewrite Tu, Nb, <- (te_close_b_sim _ _ _ _ Hs), (Body_not_te_close _ _ _ _ _ _ _ _ Hb). simpl.
      assert (Nn : is_nil_list (field_values s_transfer_encoding fs')
                   && is_nil_list (field_values s_content_length fs') = false).
      { destruct Hne as [Ne|Ne].
        - destruct (field_values s_transfer_encoding fs') eqn:E; [|reflexivity].
          exfalso. apply Ne, Nte. reflexivity.
        - destruct (field_values s_content_length fs') eqn:E; [|apply andb_false_r].
          exfalso. apply Ne, Ncl. reflexivity. }
      rewrite Nn.
      destruct (body_exec_complete p _ _ _ _ _ _ _ _ Hb Hs n Hlt) as (tr' & Eb & Ht).
      rewrite Eb. exists tr'. split; [reflexivity|exact Ht].
  Qed.

  Theorem resp_exec_complete eof m x r x' c :
    Resp rp eof m x r x' c -> forall n, length x < n ->
    exists r' c', resp_exec rp eof n m x = Ok (r', c') x' /\ rsp_sim r r'.
  Proof.
    intros H n Hlt. inversion H as [x0 maj minor st rs fs x1 body tr x0' c0 c1 Hh Hmaj Hb Hc]; subst.
    unfold resp_exec. destruct (rhead_exec_complete _ _ _ _ _ _ Hh n Hlt) as (fs' & Eh & Hs). rewrite Eh.
    simpl. pose proof (RHead_length _ _ _ _ _ _ Hh).
    destruct (rbody_exec_complete _ _ _ _ _ _ _ _ _ _ _ Hb Hs n) as (tr' & Eb & Ht); [lia|].
    rewrite Eb. simpl. eexists. eexists. split; [reflexivity|]. repeat split; auto.
  Qed.
End RComplete.

(** ** Dead status-lines *)

Lemma span_fst_all P u l r : span P u = (l, r) -> Forall (fun b => P b = true) l.
Proof.
  revert l r; induction u as [|b u IH]; intros l r H; cbn in H; [injection H as <- _; constructor|].
  destruct (P b) eqn:Pb; [|injection H as <- _; constructor].
  destruct (span P u) as [l0 r0] eqn:E. injection H as <- _. constructor; [exact Pb|exact (IH _ _ eq_refl)].
Qed.

Lemma ltrim_lws_parts u : exists l, u = l ++ ltrim_lws u /\ Forall (fun b => is_lenient_ws b = true) l.
Proof.
  unfold ltrim_lws. destruct (span is_lenient_ws u) as [l r] eqn:E. exists l. cbn [snd].
  split; [exact (span_spec _ _ _ _ E)|exact (span_fst_all _ _ _ _ E)].
Qed.

Lemma trim_lws_parts u : exists l1 l2, u = l1 ++ trim_lws u ++ l2 /\
  Forall (fun b => is_lenient_ws b = true) l1 /\ Forall (fun b => is_lenient_ws b = true) l2.
Proof.
  destruct (ltrim_lws_parts u) as [l1 [E1 F1]].
  destruct (ltrim_lws_parts (rev (ltrim_lws u))) as [l2 [E2 F2]].
  exists l1, (rev l2). unfold trim_lws. split; [|split; [exact F1|apply Forall_rev; exact F2]].
  rewrite E1 at 1. f_equal. rewrite <- rev_app_distr, <- E2, rev_involutive. reflexivity.
Qed.

Lemma lws_reason_class b : is_lenient_ws b = true -> matchb reason_class [b] = true.
Proof. destruct b; vm_compute; first [reflexivity|discriminate]. Qed.

Lemma reason_class_ok : alpha_ok (fun b => matchb reason_class [b]) reason_phrase = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lws_one b : is_lenient_ws b = true -> matches lenient_ws [b].
Proof. intros H. apply matchb_spec. exact H. Qed.

Lemma rest_rule rest : starts_lws rest = true -> matches reason_phrase (trim_lws rest) ->
  matches (ROpt (RSeq lenient_ws (RStar reason_class))) rest.
Proof.
  intros Hs Hr. destruct rest as [|b r]; [apply MAltR; constructor|]. apply MAltL.
  cbn in Hs. change (b :: r) with ([b] ++ r). constructor; [exact (lws_one _ Hs)|].
  apply charclass_star_of.
  assert (F : Forall (fun c => matchb reason_class [c] = true) (b :: r)).
  { destruct (trim_lws_parts (b :: r)) as (l1 & l2 & E & F1 & F2). rewrite E.
    apply Forall_app. split; [|apply Forall_app; split].
    - eapply Forall_impl; [|exact F1]. exact lws_reason_class.
    - exact (alpha_ok_sound _ _ _ reason_class_ok Hr).
    - eapply Forall_impl; [|exact F2]. exact lws_reason_class. }
  inversion F. assumption.
Qed.

Lemma StatusLine_rule rp c ver st rs : StatusLine rp c ver st rs -> matches sl_rule c.
Proof.
  destruct 1 as [v s r Hv Hs Hr|w0 v w1 s rest _ H0 H1 Hv Hs Hst Hr]; unfold sl_rule.
  - apply (seq_m _ _ [] (v ++ SP :: s ++ SP :: r)); [constructor| |reflexivity].
    apply (seq_m _ _ v (SP :: s ++ SP :: r)); [exact Hv| |reflexivity].
    apply (seq_m _ _ [SP] (s ++ SP :: r)); [exact ws1_sp| |reflexivity].
    apply (seq_m _ _ s (SP :: r)); [exact Hs| |reflexivity].
    apply MAltL. change (SP :: r) with ([SP] ++ r). constructor; [apply lws_one; reflexivity|].
    apply charclass_star_of. exact (alpha_ok_sound _ _ _ reason_class_ok Hr).
  - repeat (apply MSeq; [assumption|]). apply rest_rule; assumption.
Qed.

Lemma cr_sp_sl : cr_sp_ok sl_rule = true. Proof. vm_compute. reflexivity. Qed.

Lemma status_dead_content rp x x' w bcr ver st rs :
  status_dead x = true -> (x' = x \/ x = x' ++ [CR]) -> StatusLine rp (sb bcr (x' ++ w)) ver st rs -> False.
Proof.
  intros D Hx R. destruct (norm_content x x' w bcr Hx) as [z Ez].
  pose proof (dead_viable _ _ _ _ cr_sp_sl (StatusLine_rule _ _ _ _ _ R) Ez) as V.
  unfold status_dead in D. rewrite V in D. discriminate.
Qed.

Lemma status_dead_app u w : status_dead u = true -> status_dead (u ++ w) = true.
Proof.
  unfold status_dead. destruct (norm_app u w) as [z ->]. intros H. apply negb_true_iff in H.
  apply negb_true_iff, not_true_iff_false. intros V. apply viable_prefix in V. congruence.
Qed.

Lemma rhead_dead_app rp n x y :
  pline (rp_base rp) PStart x = LMore -> status_dead x = true -> rhead_exec rp n (x ++ y) = Err 0.
Proof.
  intros L D. unfold pline in L. pose proof (line_more_split _ _ _ L) as Hx.
  unfold rhead_exec. destruct (pline (rp_base rp) PStart (x ++ y)) as [c x1| |] eqn:E.
  - unfold pline in E. destruct (line_app_more _ _ _ _ _ _ Hx E) as (x' & w & Hx' & ->).
    destruct (statusline_exec rp _) as [[[ver st] rs]|] eqn:S; [|reflexivity].
    exfalso. exact (status_dead_content rp x x' w _ ver st rs D Hx' (statusline_exec_sound rp _ _ _ _ S)).
  - reflexivity.
  - rewrite status_dead_app by exact D. reflexivity.
Qed.

(** ** Prefix stability of rejection *)
Section RPrefix.
  Variable rp : RProfile.
  Local Abbreviation p := (rp_base rp).

  Lemma rhead_exec_prefix n n' x y : n <= n' -> settled (rhead_exec rp n x) ->
    rhead_exec rp n' (x ++ y) = extend y (rhead_exec rp n x).
  Proof.
    intros Hle Hs. unfold rhead_exec in *.
    destruct (pline p PStart x) as [c x1| |] eqn:E; [|prefix_step E|].
    2: { destruct (status_dead x) eqn:D; [|destruct Hs]. exact (rhead_dead_app rp n' x y E D). }
    prefix_step E. destruct (statusline_exec rp c) as [[[ver st] rs]|]; [|reflexivity].
    rewrite extend_map. f_equal. apply fields_loop_prefix; [exact Hle|]. eapply settled_map; eauto.
  Qed.

  Lemma rbody_exec_err e e' n n' m st minor fs x y s : n <= n' ->
    rbody_exec p e n m st minor fs x = Err s -> rbody_exec p e' n' m st minor fs (x ++ y) = Err s.
  Proof.
    intros Hle. unfold rbody_exec.
    destruct (tunnel m st); [discriminate|]. destruct (no_body m st); [discriminate|].
    destruct (_ || _); [destruct e; discriminate|].
    intros E. rewrite (body_exec_prefix p n n' minor fs x y Hle).
    - destruct (body_exec p n minor fs x) as [a z| | |]; try discriminate. simpl in *. exact E.
    - destruct (body_exec p n minor fs x); try discriminate; exact I.
  Qed.

  Lemma resp_exec_err e e' n n' m x y s : n <= n' ->
    resp_exec rp e n m x = Err s -> resp_exec rp e' n' m (x ++ y) = Err s.
  Proof.
    intros Hle. unfold resp_exec.
    destruct (rhead_exec rp n x) as [[[[[maj minor] st] rs] fs] x1| s0| |] eqn:H; try discriminate.
    - rewrite (rhead_exec_prefix _ _ _ y Hle) by (rewrite H; exact I). rewrite H. simpl.
      destruct (negb (maj =? 1)); [auto|].
      intros E. destruct (rbody_exec p e n m st minor fs x1) as [a z|s1| |] eqn:Eb; try discriminate.
      simpl in E. injection E as ->.
      rewrite (rbody_exec_err e e' n n' m st minor fs x1 y s Hle Eb). reflexivity.
    - rewrite (rhead_exec_prefix _ _ _ y Hle) by (rewrite H; exact I). rewrite H. auto.
  Qed.
End RPrefix.

(** ** Monotonicity in the profile *)

Lemma lws_sub b : is_lenient_ws (sub_byte CR SP b) = is_lenient_ws b.
Proof.
  unfold sub_byte. destruct (byte_eqb b CR) eqn:E; [|reflexivity].
  apply byte_eqb_eq in E. subst. reflexivity.
Qed.

Lemma span_map f P u : (forall b, P (f b) = P b) ->
  span P (map f u) = (map f (fst (span P u)), map f (snd (span P u))).
Proof.
  intros H. induction u as [|b u IH]; [reflexivity|]. simpl. rewrite H.
  destruct (P b); [|reflexivity]. rewrite IH. destruct (span P u). reflexivity.
Qed.

Lemma ltrim_lws_map u : ltrim_lws (map (sub_byte CR SP) u) = map (sub_byte CR SP) (ltrim_lws u).
Proof. unfold ltrim_lws. rewrite span_map by exact lws_sub. reflexivity. Qed.

Lemma trim_lws_map u : trim_lws (map (sub_byte CR SP) u) = map (sub_byte CR SP) (trim_lws u).
Proof.
  unfold trim_lws. rewrite ltrim_lws_map, <- map_rev, ltrim_lws_map, map_rev. reflexivity.
Qed.

Lemma crf_status : alpha_ok crf status_code = true. Proof. vm_compute. reflexivity. Qed.
Lemma crf_reason : alpha_ok crf reason_phrase = true. Proof. vm_compute. reflexivity. Qed.

Section RMono.
  Variables rp rq : RProfile.
  Hypothesis Hle : rprofile_le rp rq.
  Local Abbreviation p := (rp_base rp).
  Local Abbreviation q := (rp_base rq).

  Lemma StatusLine_mono_cr c ver st rs :
    StatusLine rp c ver st rs -> StatusLine rq (qview p q PStart c) ver st rs.
  Proof.
    intros H. destruct H as [v s r Hv Hs Hr|w0 v w1 s rest Hl H0 H1 Hv Hs Hst Hr].
    - rewrite qview_crfree.
      + apply SL_strict; assumption.
      + apply crfree_app. split; [exact (crfree_of _ _ crf_version Hv)|].
        constructor; [reflexivity|]. apply crfree_app. split; [exact (crfree_of _ _ crf_status Hs)|].
        constructor; [reflexivity|exact (crfree_of _ _ crf_reason Hr)].
    - pose proof (proj2 Hle Hl) as Hl'. unfold qview. destruct (_ && _); [|apply SL_lenient; assumption].
      rewrite !map_app.
      rewrite (map_sub_id CR SP v) by (eapply crfree_of; [exact crf_version|eassumption]).
      rewrite (map_sub_id CR SP s) by (eapply crfree_of; [exact crf_status|eassumption]).
      assert (Et : trim_lws (map (sub_byte CR SP) rest) = trim_lws rest).
      { rewrite trim_lws_map. apply map_sub_id. exact (crfree_of _ _ crf_reason Hr). }
      rewrite <- Et. apply SL_lenient; auto using lws_star_map, lws_plus_map.
      + destruct rest as [|b t]; [reflexivity|]. simpl in Hst |- *. rewrite lws_sub. exact Hst.
      + rewrite Et. exact Hr.
  Qed.

  Lemma RHead_mono x ver st rs fs x' : RHead rp x ver st rs fs x' -> RHead rq x ver st rs fs x'.
  Proof.
    intros [x0 c x1 ver0 st0 rs0 fs0 x0' E Hs HF].
    eapply RH_intro; [exact (pline_mono p q (proj1 Hle) _ _ _ _ E)|exact (StatusLine_mono_cr _ _ _ _ Hs)|].
    exact (Fields_mono p q (proj1 Hle) _ _ _ _ _ _ HF).
  Qed.

  Lemma Body_mono' minor fs x b tr x' f : Body p minor fs x b tr x' f -> Body q minor fs x b tr x' f.
  Proof. apply Body_mono. exact (proj1 Hle). Qed.

  Lemma TeClose_mono minor fs : TeClose p minor fs -> TeClose q minor fs.
  Proof.
    destruct (proj1 Hle) as (_ & _ & _ & _ & _ & _ & _ & _ & Htc & _ & H10 & _).
    intros (N1 & N2 & F & L & C & V). repeat split; auto.
  Qed.

  Lemma RBody_mono eof m st minor fs x b tr x' c :
    RBody p eof m st minor fs x b tr x' c -> RBody q eof m st minor fs x b tr x' c.
  Proof.
    destruct 1; [eapply RB_tunnel|eapply RB_nobody|eapply RB_te_close|eapply RB_eof|eapply RB_framed]; eauto using TeClose_mono, Body_mono'.
  Qed.

  Theorem Resp_mono eof m x r x' c : Resp rp eof m x r x' c -> Resp rq eof m x r x' c.
  Proof.
    intros [x0 maj minor st rs fs x1 body tr x0' c0 c1 Hh Hmaj Hb Hc].
    econstructor; eauto using RHead_mono, RBody_mono.
  Qed.
End RMono.

(** ** Liveness: a client waits only on live input *)

Lemma sl_nonempty : matchb sl_rule [] = false. Proof. vm_compute. reflexivity. Qed.

Lemma rhead_ended rq x ver st rs fs x' : RHead rq x ver st rs fs x' -> RHeadEnded x.
Proof.
  intros [x0 c x1 ver0 st0 rs0 fs0 x0' E Hs HF]. unfold pline in E.
  destruct (line_generous _ _ _ _ _ E) as (c0 & E0 & Hc).
  destruct c0 as [|b c0].
  - exfalso. assert (c = []) by (apply Hc; reflexivity). subst c.
    apply StatusLine_rule, matchb_spec in Hs. rewrite sl_nonempty in Hs. discriminate.
  - exists b, c0, x1. split; [exact E0|exact (Fields_ended _ _ _ _ _ _ _ HF)].
Qed.

Lemma rhead_dead_not_ended x : RHeadDead x -> RHeadEnded x -> False.
Proof.
  intros HD (b0 & c0 & x0 & E & HF). destruct HD as [u Hu _|u b c x1 E' HD].
  - unfold next_line in E. rewrite Hu in E. discriminate.
  - rewrite E in E'. injection E' as _ _ <-. exact (fields_dead_not_ended _ HD HF).
Qed.

Section RLive.
  Variable rp : RProfile.
  Local Abbreviation p := (rp_base rp).

  Lemma rhead_more_not_dead n x : rhead_exec rp n x = More -> ~ RHeadDead x.
  Proof.
    intros H HD. unfold rhead_exec, pline in H. destruct HD as [u Hu D|u b c x1 E HD].
    - rewrite (line_of_split _ _ _ Hu), D in H. discriminate.
    - destruct (line_vs_generous (bare_lf p PStart) (bare_cr p PStart) _ _ _ E) as [L|(c' & L & _)];
        rewrite L in H; [discriminate|].
      destruct (statusline_exec rp c') as [[[ver st] rs]|]; [|discriminate].
      apply res_map_more in H. exact (fields_dead_not_more p PFields _ HD _ _ _ H).
  Qed.

  Lemma rhead_more_not_ended n x : rhead_exec rp n x = More -> ~ RHeadEnded x.
  Proof.
    intros H (b & c & x1 & E & HF). unfold rhead_exec, pline in H.
    destruct (line_vs_generous (bare_lf p PStart) (bare_cr p PStart) _ _ _ E) as [L|(c' & L & _)];
      rewrite L in H; [discriminate|].
    destruct (statusline_exec rp c') as [[[ver st] rs]|]; [|discriminate].
    apply res_map_more in H. exact (fields_loop_more p PFields _ _ _ _ H HF).
  Qed.

  Lemma resp_exec_no_oof eof m x : resp_exec rp eof (S (length x)) m x <> OutOfFuel.
  Proof.
    intros H. unfold resp_exec in H.
    destruct (rhead_exec rp (S (length x)) x) as [[[[[maj minor] st] rs] fs] x1| | |] eqn:Eh;
      try discriminate.
    - pose proof (RHead_length _ _ _ _ _ _ _ (rhead_exec_sound rp _ _ _ _ _ _ _ Eh)) as Hl.
      destruct (negb (maj =? 1)); [discriminate|]. apply res_map_oof in H. unfold rbody_exec in H.
      destruct (tunnel m st); [discriminate|]. destruct (no_body m st); [discriminate|].
      destruct (_ || _); [destruct eof; discriminate|].
      apply res_map_oof in H. unfold body_exec in H. cbv zeta in H.
      destruct (field_values s_transfer_encoding fs).
      + destruct (field_values s_content_length fs);
          repeat match goal with H : context [if ?c then _ else _] |- _ => destruct c end; discriminate.
      + repeat match goal with H : (if ?c then _ else _) = OutOfFuel |- _ => destruct c; [discriminate|] end.
        apply res_map_oof in H. pose proof (chunk_loop_fuel p _ _ H). lia.
    - unfold rhead_exec in Eh. destruct (pline p PStart x) as [c x1| |] eqn:L;
        [|discriminate|destruct (status_dead x); discriminate].
      destruct (statusline_exec rp c) as [[[ver st] rs]|]; [|discriminate].
      apply res_map_oof in Eh. pose proof (fields_loop_fuel p _ _ _ _ _ Eh).
      unfold pline in L. pose proof (line_length _ _ _ _ _ L). lia.
  Qed.

  Theorem resp_wait_live m x : resp_exec rp false (S (length x)) m x = More ->
    (RHeadEnded x -> RHeadValid m x) /\ ~ RHeadDead x /\ ~ RBodyDead m x.
  Proof.
    intros H. unfold resp_exec in H.
    destruct (rhead_exec rp (S (length x)) x) as [[[[[maj minor] st] rs] fs] x1| | |] eqn:Eh;
      try discriminate.
    - destruct (negb (maj =? 1)) eqn:Mj; [discriminate|]. apply negb_false_iff, Nat.eqb_eq in Mj. subst maj.
      apply res_map_more in H. pose proof (rhead_exec_sound rp _ _ _ _ _ _ _ Eh) as Hh.
      pose proof (rprofile_le_lenient rp) as Hle.
      split; [|split].
      + intros _. exists minor, st, rs, fs, x1. split; [exact (RHead_mono rp rlenient Hle _ _ _ _ _ _ Hh)|].
        unfold rbody_exec in H. destruct (tunnel m st); [discriminate|]. destruct (no_body m st); [discriminate|].
        destruct (te_close_b p minor fs) eqn:Tc.
        * right; right; left. apply te_close_b_iff in Tc. exact (TeClose_mono rp rlenient Hle _ _ Tc).
        * cbn [orb] in H.
          destruct (is_nil_list (field_values s_transfer_encoding fs) && is_nil_list (field_values s_content_length fs)) eqn:Nl.
          -- right; right; right; left. apply andb_true_iff in Nl as [N1 N2].
             apply is_nil_list_iff in N1, N2. split; assumption.
          -- apply res_map_more in H.
             destruct (body_exec_wait_framing p _ _ _ _ (or_introl H)) as ([[b tr] f] & x' & E).
             destruct (framing_exec_sound p _ _ _ _ _ _ _ E) as (_ & _ & _ & Hf).
             right; right; right; right. exists f. exact (Framing_mono p (rp_base rlenient) (proj1 Hle) _ _ _ Hf).
      + intros HD. exact (rhead_dead_not_ended _ HD (rhead_ended _ _ _ _ _ _ _ Hh)).
      + intros (minor' & st' & rs' & fs' & x1' & Hh' & Tn & Nb & Hte & Hlast & Hd).
        apply (RHead_mono rp rlenient Hle) in Hh.
        destruct (rhead_exec_complete rlenient _ _ _ _ _ _ Hh (S (length x))) as (fA & EA & SA); [lia|].
        destruct (rhead_exec_complete rlenient _ _ _ _ _ _ Hh' (S (length x))) as (fB & EB & SB); [lia|].
        rewrite EA in EB. injection EB as <- <- _ <- <-.
        pose proof (field_values_sim s_transfer_encoding _ _ SA) as VA.
        pose proof (field_values_sim s_transfer_encoding _ _ SB) as VB.
        rewrite <- VB in VA.
        assert (Hte0 : field_values s_transfer_encoding fs <> []) by (intros E0; apply Hte, (map_sq_nil _ _ VA), E0).
        assert (Els : map coding_name (list_elems (field_values s_transfer_encoding fs)) =
                      map coding_name (list_elems (field_values s_transfer_encoding fs'))).
        { apply map_sq_coding. rewrite <- !list_elems_sq, VA. reflexivity. }
        rewrite <- Els in Hlast.
        unfold rbody_exec in H. rewrite Tn, Nb in H.
        assert (Tc : te_close_b p minor fs = false).
        { apply not_true_iff_false. intros Tc. apply te_close_b_iff in Tc as (_ & _ & _ & L & _).
          exact (L Hlast). }
        rewrite Tc in H. cbn [orb] in H.
        destruct (field_values s_transfer_encoding fs) eqn:Ete; [contradiction|]. cbn [is_nil_list andb] in H.
        apply res_map_more in H. unfold body_exec in H. rewrite Ete in H. cbv zeta in H.
        repeat match goal with H : (if ?c then _ else _) = More |- _ => destruct c; [discriminate|] end.
        apply res_map_more in H. exact (chunks_dead_not_more p _ Hd _ H).
    - split; [intros HE; exfalso; exact (rhead_more_not_ended _ _ Eh HE)|].
      split; [exact (rhead_more_not_dead _ _ Eh)|].
      intros (minor' & st' & rs' & fs' & x1' & Hh' & _). exact (rhead_more_not_ended _ _ Eh (rhead_ended _ _ _ _ _ _ _ Hh')).
  Qed.
End RLive.

(** ** Main results *)

(** A response parser is sound for a role when it accepts at least what
    the role must accept. *)
Theorem spec_resp_sound ro (p : RProfile) eof m x :
  rprofile_le (rfloor ro) p -> RAllowed ro eof m x (spec_resp p eof m x).
Proof.
  intros Hfl.
  unfold spec_resp.
  destruct (resp_exec p eof (S (length x)) m x) as [[r c] rest|s| |] eqn:E; simpl.
  - eapply Resp_mono; [apply rprofile_le_lenient|]. eapply resp_exec_sound; eauto.
  - intros (y & e & r & rest & c & HR & He).
    apply (Resp_mono (rfloor ro) p Hfl) in HR.
    destruct (resp_exec_complete p _ _ _ _ _ _ HR (S (length (x ++ y)))) as (r' & c' & Hc & _); [lia|].
    rewrite (resp_exec_err p eof e (S (length x)) (S (length (x ++ y))) m x y s) in Hc;
      [discriminate|rewrite length_app; lia|exact E].
  - destruct eof; simpl.
    + intros (y & e & r & rest & c & HR & He). destruct (He eq_refl) as [-> ->].
      rewrite app_nil_r in HR. apply (Resp_mono (rfloor ro) p Hfl) in HR.
      destruct (resp_exec_complete p _ _ _ _ _ _ HR (S (length x))) as (r' & c' & Hc & _); [lia|].
      congruence.
    + split; [reflexivity|]. split; [|exact (resp_wait_live p m x E)]. intros (r & rest & c & HR).
      apply (Resp_mono (rfloor ro) p Hfl) in HR.
      destruct (resp_exec_complete p _ _ _ _ _ _ HR (S (length x))) as (r' & c' & Hc & _); [lia|].
      congruence.
  - destruct eof; simpl.
    + intros (y & e & r & rest & c & HR & He). destruct (He eq_refl) as [-> ->].
      rewrite app_nil_r in HR. apply (Resp_mono (rfloor ro) p Hfl) in HR.
      destruct (resp_exec_complete p _ _ _ _ _ _ HR (S (length x))) as (r' & c' & Hc & _); [lia|].
      congruence.
    + exfalso. exact (resp_exec_no_oof p false m x E).
Qed.

Theorem spec_resp_complete (p : RProfile) eof m x r rest c :
  Resp p eof m x r rest c ->
  exists r' c', spec_resp p eof m x = RAccept r' rest c' /\ rsp_sim r r'.
Proof.
  intros H. destruct (resp_exec_complete p _ _ _ _ _ _ H (S (length x))) as (r' & c' & Hc & Hs); [lia|].
  exists r', c'. unfold spec_resp. rewrite Hc. auto.
Qed.

(** No framing ambiguity in responses: for one request method and one
    connection state, two profiles never split a response differently. *)
Theorem resp_unique p q eof m x r1 rest1 c1 r2 rest2 c2 :
  Resp p eof m x r1 rest1 c1 -> Resp q eof m x r2 rest2 c2 -> rsp_sim r1 r2 /\ rest1 = rest2.
Proof.
  intros H1 H2.
  apply (Resp_mono p rlenient (rprofile_le_lenient p)) in H1.
  apply (Resp_mono q rlenient (rprofile_le_lenient q)) in H2.
  destruct (spec_resp_complete rlenient _ _ _ _ _ _ H1) as (r1' & c1' & E1 & S1).
  destruct (spec_resp_complete rlenient _ _ _ _ _ _ H2) as (r2' & c2' & E2 & S2).
  rewrite E1 in E2. inversion E2; subst. split; [|reflexivity].
  exact (rsp_sim_trans _ _ _ S1 (rsp_sim_sym _ _ S2)).
Qed.

(** ** Exchanges: interim responses, then a final one (RFC 9110 §15.2) *)

(** "A client MUST be able to parse one or more 1xx responses received
    prior to a final response, even if the client does not expect one."
    101 is not interim: it ends HTTP/1.1 on the connection. *)
Definition interim (st : nat) : bool := (100 <=? st) && (st <? 200) && negb (st =? 101).

(** [up] says whether the request offered Upgrade.  A 101 to a request
    that did not is unexpected; "A user agent MAY ignore unexpected 1xx
    responses" (RFC 9110 §15.2), and since a server "MUST NOT switch to a
    protocol that was not indicated by the client" (§7.8) the model reads
    it as an ignored interim response and goes on to the final one. *)
Definition interim_up (up : bool) (st : nat) : bool := interim st || (negb up && (st =? 101)).

Lemma interim_up_true st : interim_up true st = interim st.
Proof. unfold interim_up. simpl. apply orb_false_r. Qed.

Inductive Exchange (rp : RProfile) (eof : bool) (up : bool) (m : bytes) :
  bytes -> list response -> bytes -> conn -> Prop :=
| X_final x r x' c :
    Resp rp eof m x r x' c -> interim_up up (rsp_status r) = false ->
    Exchange rp eof up m x [r] x' c
| X_interim x r x1 c1 rs x' c :
    Resp rp eof m x r x1 c1 -> interim_up up (rsp_status r) = true ->
    Exchange rp eof up m x1 rs x' c ->
    Exchange rp eof up m x (r :: rs) x' c.

Fixpoint exchange_exec (rp : RProfile) (eof : bool) (fuel : nat) (up : bool) (m x : bytes)
  : res (list response * conn) :=
  match fuel with
  | 0 => OutOfFuel
  | S f =>
      match resp_exec rp eof (S (length x)) m x with
      | Ok (r, c) x1 =>
          if interim_up up (rsp_status r)
          then res_map (fun rc : list response * conn => (r :: fst rc, snd rc)) (exchange_exec rp eof f up m x1)
          else Ok ([r], c) x1
      | Err s => Err s
      | More => More
      | OutOfFuel => OutOfFuel
      end
  end.

Lemma Chunked_length p x d tr x' : Chunked p x d tr x' -> length x' < length x.
Proof.
  induction 1 as [x x1 zs ext tr x' E _ _ HF|x x1 hs ext d x2 data tr x' E _ _ _ _ Hx1 _ IH].
  - llen E. pose proof (Fields_length _ _ _ _ _ _ _ HF). lia.
  - llen E. subst x1. rewrite length_app in H. simpl in H. lia.
Qed.

Lemma Body_rest_le p minor fs x b tr x' f : Body p minor fs x b tr x' f -> length x' <= length x.
Proof.
  destruct 1 as [y body tr0 y' _ _ _ _ _ _ _ _ _ HC|y n body y' _ _ _ _ _ Hy _|y _ _].
  - pose proof (Chunked_length _ _ _ _ _ HC). lia.
  - subst y. rewrite length_app. lia.
  - lia.
Qed.

Lemma Resp_length rp eof m x r x' c : Resp rp eof m x r x' c -> length x' < length x.
Proof.
  intros [x0 maj minor st rs fs x1 body tr x0' c0 c1 Hh _ Hb _].
  pose proof (RHead_length _ _ _ _ _ _ _ Hh).
  destruct Hb as [| | | |y body0 tr0 y' f _ _ _ HB]; simpl; try lia.
  pose proof (Body_rest_le _ _ _ _ _ _ _ _ HB). lia.
Qed.

Theorem exchange_exec_sound rp eof n up m x rs x' c :
  exchange_exec rp eof n up m x = Ok (rs, c) x' -> Exchange rp eof up m x rs x' c.
Proof.
  revert x rs x' c. induction n as [|n IH]; intros x rs x' c H; [discriminate|].
  cbn [exchange_exec] in H.
  destruct (resp_exec rp eof (S (length x)) m x) as [[r c1] x1| | |] eqn:E; try discriminate.
  apply resp_exec_sound in E.
  destruct (interim_up up (rsp_status r)) eqn:I.
  - apply res_map_ok in H as [[rs0 c0] [Hr Heq]]. injection Heq as E1 E2. subst rs c.
    eapply X_interim; eauto.
  - injection H as <- <- <-. apply X_final; auto.
Qed.

Theorem exchange_exec_complete rp eof up m x rs x' c :
  Exchange rp eof up m x rs x' c -> forall n, length x < n ->
  exists rs' c', exchange_exec rp eof n up m x = Ok (rs', c') x' /\ Forall2 rsp_sim rs rs'.
Proof.
  induction 1 as [x r x' c H I|x r x1 c1 rs x' c H I _ IH]; intros [|n] Hlt; try lia; cbn [exchange_exec].
  - destruct (resp_exec_complete rp _ _ _ _ _ _ H (S (length x))) as (r' & c' & E & Hs); [lia|].
    rewrite E. assert (Hst : rsp_status r = rsp_status r') by apply Hs. rewrite <- Hst, I.
    exists [r'], c'. split; [reflexivity|]. constructor; [exact Hs|constructor].
  - destruct (resp_exec_complete rp _ _ _ _ _ _ H (S (length x))) as (r' & c' & E & Hs); [lia|].
    rewrite E. assert (Hst : rsp_status r = rsp_status r') by apply Hs. rewrite <- Hst, I.
    pose proof (Resp_length _ _ _ _ _ _ _ H).
    destruct (IH n) as (rs' & c'' & E' & Hs'); [lia|]. rewrite E'.
    exists (r' :: rs'), c''. split; [reflexivity|]. constructor; assumption.
Qed.

Definition spec_exchange (rp : RProfile) (eof : bool) (up : bool) (m x : bytes) : res (list response * conn) :=
  exchange_exec rp eof (S (length x)) up m x.

(** No framing ambiguity across an exchange: two profiles that both read
    a complete exchange read the same responses and stop at the same
    byte. *)
Theorem exchange_unique p q eof up m x rs1 rest1 c1 rs2 rest2 c2 :
  Exchange p eof up m x rs1 rest1 c1 -> Exchange q eof up m x rs2 rest2 c2 ->
  Forall2 rsp_sim rs1 rs2 /\ rest1 = rest2.
Proof.
  intros H1. revert q rs2 rest2 c2.
  induction H1 as [x r x' c H I|x r x1 c1' rs x' c H I _ IH]; intros q rs2 rest2 c2 H2;
    destruct H2 as [x0 r2 x2' c2' H2 I2|x0 r2 x21 c21 rs2' x2' c2' H2 I2 H2r].
  - destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ H H2) as [Hs ->]. split; [constructor; [exact Hs|constructor]|reflexivity].
  - destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ H H2) as [Hs _].
    assert (rsp_status r = rsp_status r2) by apply Hs. congruence.
  - destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ H H2) as [Hs _].
    assert (rsp_status r = rsp_status r2) by apply Hs. congruence.
  - destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ H H2) as [Hs <-].
    destruct (IH _ _ _ _ H2r) as [L ->]. split; [constructor; assumption|reflexivity].
Qed.
