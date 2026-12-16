(** * The translation layer: an HTTP/2 request re-serialized for an
      HTTP/1.1 back end.

    Step 4 of [docs/h2-h3-design.md] §11, and the layer where the design
    expects RFC-level ambiguity to live: six of the ten translation
    decision points have no clause at all in RFC 9113, not even a
    SHOULD, so every value of them is RFC-internal (§7).

    This file defines the serializer over those decision points and then
    *runs* the resulting bytes through the existing HTTP/1.1 receiver
    ([Stream.stream]), which is what [Downgrade.TransAgree] asks about.
    The four examples at the end are computed, not argued:

    - [ex_get_agrees], [ex_post_agrees]: the baseline translations put
      exactly one request on the back end's connection.
    - [ex_merged_trailer_cl_rejected]: merging a trailer [content-length]
      into the header section -- RFC 9110 §6.5.1 permits merging in
      principle -- does *not* smuggle against the HTTP/1.1 fragment
      formalized here: the back end sees two different content-lengths
      and answers 400.  So candidate witness 1 of §7 needs a back-end
      deviation (one that picks a content-length instead of rejecting),
      not just RFC-internal choices.  That is a negative result, and it
      narrows where the risk is.
    - [ex_cl_verbatim_smuggles]: a translator that copies the received
      content-length instead of recomputing it, applied to a message
      that carried none, puts the content on the wire with no framing;
      the back end then reads the content as a *second* request.  This is
      smuggling, computed in Rocq, and it is why [BfClVerbatim] is
      classified as a deviation rather than an RFC-internal choice (see
      the note below).

    The general statements these examples instantiate are in
    [DowngradeAgree]: at [BfClFromData] every back end reads exactly the
    translated request whenever its rendering is in the strict HTTP/1.1
    grammar ([DowngradeAgree.from_data_reads_one]), and the same holds
    for a whole multiplexed connection ([DowngradeAgree.trans_agree_h2]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Stream Downgrade H2Msg.
Import ListNotations.

(** ** The translation profile
    The [Downgrade.PointT] points that act on a single request. *)
Record tprofile := mkTProfile {
  tp_target : TargetForm;     (** [TTargetForm]: origin- or absolute-form *)
  tp_path : Recheck;          (** [TPathReencode] *)
  tp_trailers : TrailerMode;  (** [TTrailers] *)
  tp_body : BodyFraming;      (** [TBodyFraming] *)
  tp_conn : ConnFields;       (** [TConnectionFields] *)
  tp_te : TeMode;             (** [TTeTrailers] *)
}.

(** ** Bytes *)
Definition CRLF : bytes := [CR; LF].
Definition COLON_SP : bytes := [COLON; SP].

Definition s_http11 : bytes :=
  [x48; x54; x54; x50; x2f; x31; x2e; x31].                  (** HTTP/1.1 *)
Definition s_host : bytes := [x68; x6f; x73; x74].           (** host *)
Definition s_cl : bytes := cl_name.                          (** content-length *)
Definition s_te : bytes :=
  [x74; x72; x61; x6e; x73; x66; x65; x72; x2d;
   x65; x6e; x63; x6f; x64; x69; x6e; x67].                  (** transfer-encoding *)
Definition s_chunked : bytes := [x63; x68; x75; x6e; x6b; x65; x64].
Definition s_conn : bytes :=
  [x63; x6f; x6e; x6e; x65; x63; x74; x69; x6f; x6e].        (** connection *)
Definition s_close : bytes := [x63; x6c; x6f; x73; x65].
Definition s_keepalive : bytes :=
  [x6b; x65; x65; x70; x2d; x61; x6c; x69; x76; x65].
Definition s_sep : bytes := [x3a; x2f; x2f].                 (** :// *)

(** Decimal of a nat, most significant digit first. *)
Fixpoint digits (fuel n : nat) : bytes :=
  match fuel with
  | 0 => []
  | S fuel' =>
      let d := match Byte.of_nat (48 + n mod 10) with
               | Some b => b
               | None => x30
               end in
      if n <? 10 then [d] else digits fuel' (n / 10) ++ [d]
  end.

Definition dec (n : nat) : bytes := digits (S n) n.

Definition line (n v : bytes) : bytes := n ++ COLON_SP ++ v ++ CRLF.

(** Percent-encode the bytes a request-target cannot carry.  This is the
    [Normalize] value of [TPathReencode]; nginx takes [Verbatim] and Go
    takes this one ([docs/h2-h3-design.md] §7). *)
Definition pct (b : byte) : bytes :=
  let n := bnat b in
  let hex (k : nat) : byte :=
    match Byte.of_nat (if k <? 10 then 48 + k else 55 + k) with
    | Some c => c
    | None => x30
    end in
  [x25; hex (n / 16); hex (n mod 16)].

Definition reencode (r : Recheck) (p : bytes) : bytes :=
  match r with
  | RVerbatim => p
  | RChecked =>
      flat_map (fun b => if in_range 33 126 b && negb (byte_eqb b SP)
                         then [b] else pct b) p
  end.

(** ** The serializer *)

Definition target (t : tprofile) (q : h2req) : bytes :=
  let p := reencode (tp_path t) (q_path q) in
  match tp_target t with
  | TfOrigin => p
  | TfAbsolute =>
      match q_authority q with
      | None => p
      | Some a => q_scheme q ++ s_sep ++ a ++ p
      end
  end.

Definition drop_name (n : bytes) (fs : list field) : list field :=
  filter (fun f => negb (bytes_eqb (fst f) n)) fs.

(** RFC 9113 §8.3.1 MUST: the Host field is the [:authority] value, and
    it replaces any Host the client sent. *)
Definition host_line (q : h2req) : bytes :=
  match q_authority q with
  | None => []
  | Some a => line s_host a
  end.

Definition forwarded_fields (t : tprofile) (q : h2req) : list field :=
  let fs := drop_name s_host (q_fields q) in
  let fs := drop_name s_cl fs in
  match tp_te t with
  | TeDrop => drop_name te_name fs
  | TeForward => fs
  end.

Definition hex_digit (k : nat) : byte :=
  match Byte.of_nat (if k <? 10 then 48 + k else 87 + k) with
  | Some c => c
  | None => x30
  end.

Fixpoint hexdigits (fuel n : nat) : bytes :=
  match fuel with
  | 0 => []
  | S fuel' =>
      if n <? 16 then [hex_digit n]
      else hexdigits fuel' (n / 16) ++ [hex_digit (n mod 16)]
  end.

Definition hex (n : nat) : bytes := hexdigits (S n) n.

(** The chunked encoding of one content block plus an optional trailer
    section (RFC 9112 §7.1). *)
Definition chunked_body (body : bytes) (tr : list field) : bytes :=
  (if Nat.eqb (length body) 0 then []
   else hex (length body) ++ CRLF ++ body ++ CRLF)
  ++ [x30] ++ CRLF
  ++ flat_map (fun f => line (fst f) (snd f)) tr
  ++ CRLF.

Definition conn_line (t : tprofile) : bytes :=
  match tp_conn t with
  | CfClose => line s_conn s_close
  | CfKeepAlive => line s_conn s_keepalive
  | CfNone => []
  end.

Definition serialize (t : tprofile) (q : h2req) : bytes :=
  let merged :=
    match tp_trailers t with
    | TrMergeIfSafe => q_trailers q
    | _ => []
    end in
  let head :=
    q_method q ++ [SP] ++ target t q ++ [SP] ++ s_http11 ++ CRLF
    ++ host_line q
    ++ flat_map (fun f => line (fst f) (snd f)) (forwarded_fields t q)
    ++ flat_map (fun f => line (fst f) (snd f)) merged in
  match tp_body t with
  | BfClFromData =>
      head ++ line s_cl (dec (length (q_body q))) ++ conn_line t ++ CRLF
      ++ q_body q
  | BfClVerbatim =>
      (* copy the content-length the message carried, if any *)
      match filter (fun f => bytes_eqb (fst f) s_cl) (q_fields q) with
      | f :: _ => head ++ line s_cl (snd f) ++ conn_line t ++ CRLF ++ q_body q
      | [] => head ++ conn_line t ++ CRLF ++ q_body q
      end
  | BfChunked =>
      head ++ line s_te s_chunked ++ conn_line t ++ CRLF
      ++ chunked_body (q_body q)
           (match tp_trailers t with
            | TrChunked => q_trailers q
            | _ => []
            end)
  end.

(** ** Running the translated bytes through the HTTP/1.1 receiver
    [Downgrade.TransAgree] asks whether the back end takes exactly the
    requests the front end accepted.  Here is that composition, for one
    message, with the existing receiver of [theories/Stream.v]. *)

Definition front_then_back (p : mprofile) (t : tprofile) (b : Profile)
  (fs : list field) (data : list bytes) (tr : list field)
  : option (list request * stop) :=
  match accept p fs data tr with
  | None => None
  | Some q => Some (stream b (serialize t q))
  end.

(** The content the back end should see is the content the DATA frames
    carried; nothing in the message layer changes it. *)
Theorem accept_body_is_data p fs data tr q :
  accept p fs data tr = Some q -> q_body q = concat data.
Proof.
  unfold accept, project.
  destruct (existsb (fun f => is_pseudo (fst f)) tr); [discriminate|].
  destruct (split_pseudo false ps_empty fs) as [[ps regular]|]; [|discriminate].
  destruct (ps_method ps) as [m|]; [|discriminate].
  destruct (ps_scheme ps) as [sc|]; [|discriminate].
  destruct (ps_path ps) as [pa|]; [|discriminate].
  destruct (path_present sc pa); [|discriminate].
  destruct (guards p _ data); [|discriminate].
  intros H. injection H as <-. reflexivity.
Qed.

(** ** Four computed examples *)

Definition t_base := mkTProfile TfOrigin RVerbatim TrDiscard BfClFromData CfNone TeDrop.
Definition t_merge := mkTProfile TfOrigin RVerbatim TrMergeIfSafe BfClFromData CfNone TeDrop.
Definition t_verbatim := mkTProfile TfOrigin RVerbatim TrDiscard BfClVerbatim CfNone TeDrop.

Definition one_request (target : bytes) (blen : nat) (r : list request * stop)
  : bool :=
  match fst r with
  | [q] => bytes_eqb (req_target q) target && Nat.eqb (length (req_body q)) blen
  | _ => false
  end.

Definition s_post : bytes := [x50; x4f; x53; x54].
Definition s_get : bytes := [x47; x45; x54].

(** A plain GET: the back end takes exactly one request, with the path
    the front end accepted. *)
Example ex_get_agrees :
  match front_then_back p_loose t_base lenient fl_get [] [] with
  | Some r => one_request [x2f] 0 r
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Definition fl_post_nocl : list field :=
  [(pname PkMethod, s_post);
   (pname PkScheme, [x68; x74; x74; x70]);
   (pname PkPath, [x2f]);
   (pname PkAuthority, [x61])].

(** A POST whose content is five bytes: with the content-length
    recomputed from the DATA frames, the back end takes one request with
    a five-byte content. *)
Example ex_post_agrees :
  match front_then_back p_loose t_base lenient fl_post_nocl
          [[x41; x42; x43; x44; x45]] [] with
  | Some r => one_request [x2f] 5 r
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** Candidate witness 1 of [docs/h2-h3-design.md] §7, computed: merging a
    trailer [content-length] into the header section does not smuggle
    against this HTTP/1.1 fragment.  The back end sees two different
    content-lengths and answers 400 (RFC 9110 §8.6 as formalized in
    [Spec.B_length] with [cl_duplicates]), so no request is taken and
    nothing is left on the connection.  The witness therefore needs a
    back-end deviation -- one that picks a content-length rather than
    rejecting -- and is not available from RFC-internal choices alone. *)
Example ex_merged_trailer_cl_rejected :
  front_then_back p_loose t_merge lenient fl_post_nocl [[x41]]
    [(cl_name, [x35])] = Some ([], SReject 400).
Proof. vm_compute. reflexivity. Qed.

(** The same message with the strictest HTTP/1.1 back end: also 400, so
    the rejection is not an artefact of the lenient profile. *)
Example ex_merged_trailer_cl_rejected_strict :
  front_then_back p_loose t_merge strict fl_post_nocl [[x41]]
    [(cl_name, [x35])] = Some ([], SReject 400).
Proof. vm_compute. reflexivity. Qed.

(** An HTTP/1.1 request, as bytes: what an attacker would like the back
    end to take as a second request. *)
Definition evil_request : bytes :=
  s_get ++ [SP] ++ [x2f; x65; x76; x69; x6c] ++ [SP] ++ s_http11 ++ CRLF
  ++ line s_host [x61] ++ CRLF.

(** Smuggling, computed: a translator that copies the received
    content-length instead of recomputing it puts the content on the
    wire with no framing when the message carried no content-length.
    The back end takes the front end's request, and then takes the
    content as a second request -- two requests where the front end saw
    one.  This is why [Downgrade.BfClVerbatim] applied to a message
    without a content-length is a deviation and not an RFC-internal
    choice: the translated message no longer carries the content it was
    given. *)
Example ex_cl_verbatim_smuggles :
  match front_then_back p_loose t_verbatim lenient fl_post_nocl
          [evil_request] [] with
  | Some (rs, _) =>
      Nat.eqb (length rs) 2
      && match rs with
         | [_; r2] => bytes_eqb (req_target r2) [x2f; x65; x76; x69; x6c]
         | _ => false
         end
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** The contrast: recomputing the content-length on the very same
    message keeps the content inside the request. *)
Example ex_cl_from_data_does_not_smuggle :
  match front_then_back p_loose t_base lenient fl_post_nocl
          [evil_request] [] with
  | Some r => one_request [x2f] (length evil_request) r
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.
