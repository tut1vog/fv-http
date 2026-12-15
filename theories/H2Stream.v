(** * Progressive forwarding, and candidate witness 2.

    The last open item of [docs/h2-h3-design.md] §7.  A front end that
    forwards a message as it arrives cannot recompute the content-length
    -- it has not seen the content yet -- so it copies the one the
    message carried and starts sending.  RFC 9113 §8.1.1 requires the
    content-length to equal the sum of the DATA payload lengths and
    requires an intermediary not to forward a malformed message, and in
    the same section it acknowledges the gap:

      "Endpoints that progressively process messages might have
       performed some processing before identifying a request or
       response as malformed. [...] intermediaries might forward
       incomplete messages before detecting errors."

    So detection is a MUST and partial forwarding is contemplated by the
    same paragraph.  [Downgrade.H2ClCheckTiming] is that decision point
    ([ClAtEnd] vs [ClProgressive]), and the question is what reaches the
    back end before the front end knows.

    [ex_progressive_smuggles] answers it by computation: with a
    content-length of 0 and content on the stream, a progressively
    forwarding front end puts the content on the back end's connection
    outside the request it belongs to, and the back end reads it as a
    second request.  The front end does detect the malformed message --
    [ex_progressive_detects] -- but only after the bytes are gone.  So
    candidate witness 2 stands, and unlike the [BfClVerbatim] witness of
    [H2Trans] it needs no choice that contradicts a MUST: forwarding
    before the content is complete is what streaming means.

    [ex_progressive_capped_safe] is the mitigation: a front end that
    stops forwarding content once it reaches the content-length it
    announced keeps the extra bytes off the wire, and the back end takes
    one request.  RFC 9113 does not ask for this cap anywhere; it is the
    concrete advice this analysis produces.

    The witness is outside [Downgrade.TransAgree]'s shape: that query
    serializes only messages the front end accepted, so it is the
    [ClAtEnd] question, settled in general by
    [DowngradeAgree.trans_agree_h2]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Stream Downgrade
  H2Msg H2Trans.
Import ListNotations.

(** ** The content-length the message carried *)
Definition cl_of (fs : list field) : option nat :=
  match filter (fun f => bytes_eqb (fst f) cl_name) fs with
  | [f] => decimal (snd f)
  | _ => None
  end.

(** ** The guards other than the content-length check
    A progressive front end applies these before forwarding; the
    content-length check is the one it can only do at the end. *)
Definition guards_nocl (p : mprofile) (q : h2req) : bool :=
  field_checks p (q_fields q)
  && field_checks p (q_trailers q)
  && pseudo_checks (mp_pseudo p) q
  && (negb (mp_host_check p) || host_agrees_n (q_scheme q) (q_authority q) (q_fields q)).

Lemma guards_split p q data :
  guards p q data = guards_nocl p q && cl_consistent (q_fields q) data.
Proof.
  unfold guards, guards_nocl.
  destruct (field_checks p (q_fields q)), (field_checks p (q_trailers q)),
           (pseudo_checks (mp_pseudo p) q), (cl_consistent (q_fields q) data),
           (negb (mp_host_check p) || host_agrees_n (q_scheme q) (q_authority q) (q_fields q));
    reflexivity.
Qed.

(** ** Progressive serialization
    The header section goes out with the content-length the message
    carried, then the content as it arrives.  [cap] is the mitigation:
    stop forwarding content at the announced length. *)
Fixpoint take_bytes (n : nat) (u : bytes) : bytes :=
  match n, u with
  | 0, _ => []
  | S n', [] => []
  | S n', b :: u' => b :: take_bytes n' u'
  end.

Definition serialize_progressive (cap : bool) (t : tprofile) (q : h2req)
  : bytes :=
  let head :=
    q_method q ++ [SP] ++ target t q ++ [SP] ++ s_http11 ++ CRLF
    ++ host_line q
    ++ flat_map (fun f => line (fst f) (snd f)) (forwarded_fields t q) in
  match cl_of (q_fields q) with
  | None =>
      (* nothing announced: the front end has to choose a framing before
         it knows the length; chunked is the only honest one, and that is
         [H2Trans.BfChunked].  Copying nothing is the deviation already
         exhibited by [H2Trans.ex_cl_verbatim_smuggles]. *)
      head ++ conn_line t ++ CRLF ++ q_body q
  | Some n =>
      head ++ line s_cl (dec n) ++ conn_line t ++ CRLF
      ++ (if cap then take_bytes n (q_body q) else q_body q)
  end.

(** What the front end forwards, and whether it later found the message
    malformed.  [None] means it rejected before forwarding anything. *)
Definition front_progressive (p : mprofile) (cap : bool) (t : tprofile)
  (fs : list field) (data : list bytes) (tr : list field)
  : option (bytes * bool) :=
  match project fs data tr with
  | None => None
  | Some q =>
      if guards_nocl p q then
        Some (serialize_progressive cap t q,
              negb (cl_consistent (q_fields q) data))
      else None
  end.

(** A front end that waits ([ClAtEnd]) forwards nothing of a malformed
    message: that is exactly [H2Msg.accept]. *)
Theorem at_end_forwards_nothing p fs data tr q :
  project fs data tr = Some q ->
  cl_consistent (q_fields q) data = false ->
  accept p fs data tr = None.
Proof.
  intros P H. unfold accept. rewrite P, guards_split, H, andb_false_r.
  reflexivity.
Qed.

(** ** Candidate witness 2, computed *)

Definition fl_cl0 : list field :=
  [(pname PkMethod, s_post);
   (pname PkScheme, [x68; x74; x74; x70]);
   (pname PkPath, [x2f]);
   (pname PkAuthority, [x61]);
   (cl_name, [x30])].                      (** content-length: 0 *)

(** The message is malformed (content-length 0, content present), and the
    front end does find out. *)
Example ex_progressive_detects :
  match front_progressive p_loose false t_base fl_cl0 [evil_request] [] with
  | Some (_, detected) => detected
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** But the content is already on the back end's connection, outside the
    request: the back end takes two requests, the second one the
    attacker's. *)
Example ex_progressive_smuggles :
  match front_progressive p_loose false t_base fl_cl0 [evil_request] [] with
  | Some (x, _) =>
      match fst (stream lenient x) with
      | [_; r2] => bytes_eqb (req_target r2) [x2f; x65; x76; x69; x6c]
      | _ => false
      end
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** The mitigation: cap the forwarded content at the announced length. *)
Example ex_progressive_capped_safe :
  match front_progressive p_loose true t_base fl_cl0 [evil_request] [] with
  | Some (x, _) => Nat.eqb (length (fst (stream lenient x))) 1
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** And the front end that waits forwards nothing at all. *)
Example ex_at_end_rejects : accept p_loose fl_cl0 [evil_request] [] = None.
Proof. vm_compute. reflexivity. Qed.
