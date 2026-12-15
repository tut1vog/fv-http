(** * HAProxy 3.5.0 header lines: a byte-level model and its refinement.

    [hstep]/[hrun] transcribe the header states of [h1_headers_to_hdr_list]
    (src/h1.c, tag v3.5.0), from [H1_MSG_HDR_FIRST] to [H1_MSG_LAST_LF],
    with the configuration of [HapReqLine]: the "untrusted" hardening
    profile and [err_pos = -2].  So a non-token byte in a name, NUL in a
    value ([HTTP_VIO_HDR_VALUE_NUL] is not accepted), obs-fold
    ([HTTP_HRD_REJ_HDR_FOLD]) and CTLs other than HTAB in a value
    ([HTTP_HRD_REJ_CTL_IN_HDR]) are rejected.

    When a line is complete ([http_msg_complete_header], reached when the
    first byte of the next line shows it is not folded), its value is
    trimmed and the C code indexes it: [index] transcribes that block.
    It drops names with '_' ([HTTP_HRD_DEL_USCORE_HDR_NAM] /
    [..._TLR_NAM], both in the untrusted profile), parses
    Transfer-Encoding ([h1_parse_xfer_enc_header]), Content-Length
    ([http_parse_cont_len_header], with [HTTP_HRD_REJ_CL_LEAD_ZERO] and
    [HTTP_HRD_REJ_CL_DUP]), Connection ([h1_parse_connection_header],
    which with [H1_MF_CLEAN_CONN_HDR] removes "close" and "keep-alive"),
    Upgrade ([h1_parse_upgrade_header], which drops "h2c" and "h2"), and
    checks Host ([http_authority_has_forbidden_char]; a second Host with
    the same value is dropped, a different one rejected).  The same
    machine reads trailers ([h1_parse_msg_tlrs], [H1_MF_HDRS_ONLY], no
    [H1_MF_CLEAN_CONN_HDR]): the flag [tlr] selects that mode.

    The model sees the whole input at once.  The limits on the number of
    header lines ([tune.http.maxhdr]) and on the buffer size are
    implementation limits and are left out: they only add rejections.

    Main result:
    - [hap_headers_refines]: HAProxy reads a field section exactly as
      [Spec.Fields hap_profile] does, and then folds [index] over the
      fields: the syntax of a field section is the RFC's, with bare LF and
      without obs-fold, bare CR, NUL or CTLs.  Everything HAProxy does
      beyond the RFC there is in [index]. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Deviation HapReqLine.
Import ListNotations.

(** ** Words of a list-valued field *)

(** [http_find_hdr_value_end]: the bytes up to the first comma outside a
    quoted string, and what follows (empty, or starting with that comma).
    [q]: inside a quoted string; [e]: right after a backslash in one. *)
Definition cons1 (b : byte) (p : bytes * bytes) : bytes * bytes := (b :: fst p, snd p).

Fixpoint fve (q e : bool) (x : bytes) : bytes * bytes :=
  match x with
  | [] => ([], [])
  | b :: x' =>
      if e then cons1 b (fve q false x')
      else if q then
        if byte_eqb b x5c then cons1 b (fve true true x')
        else if byte_eqb b x22 then cons1 b (fve false false x')
        else cons1 b (fve true false x')
      else if byte_eqb b x22 then cons1 b (fve true false x')
      else if byte_eqb b COMMA then ([], x)
      else cons1 b (fve false false x')
  end.

(** Skipping [HTTP_IS_LWS] bytes: on the left, and (reversed) on the right
    as [while (word.len && HTTP_IS_LWS(word.ptr[word.len-1])) word.len--]. *)
Fixpoint lskip (u : bytes) : bytes :=
  match u with
  | b :: u' => if hap_lws b then lskip u' else u
  | [] => []
  end.
Definition rtrim_lws (u : bytes) : bytes := rev (lskip (rev u)).

(** [isteqi]: ASCII case-insensitive equality with a lowercase literal. *)
Definition ieq (u s : bytes) : bool := bytes_eqb (lower u) s.
Definition ieq2 (u v : bytes) : bool := bytes_eqb (lower u) (lower v).

Definition s_upgrade : bytes := [x75; x70; x67; x72; x61; x64; x65].
Definition s_websocket : bytes := [x77; x65; x62; x73; x6f; x63; x6b; x65; x74].
Definition s_webtransport : bytes := [x77; x65; x62; x74; x72; x61; x6e; x73; x70; x6f; x72; x74].
Definition s_h2c : bytes := [x68; x32; x63].
Definition s_h2 : bytes := [x68; x32].

(** ** The message flags the header loop sets *)

Record ix := mkIx {
  ix_te : bool;          (* H1_MF_XFER_ENC *)
  ix_tec : bool;         (* H1_MF_TE_CHUNKED *)
  ix_chnk : bool;        (* H1_MF_CHNK: chunked is the last coding seen *)
  ix_teo : bool;         (* H1_MF_TE_OTHER *)
  ix_clen : option N;    (* H1_MF_CLEN with h1m->body_len *)
  ix_clo : bool;         (* H1_MF_CONN_CLO *)
  ix_kal : bool;         (* H1_MF_CONN_KAL *)
  ix_upg : bool;         (* H1_MF_CONN_UPG *)
  ix_upghdr : bool;      (* H1_MF_UPG_HDR *)
  ix_ws : bool;          (* H1_MF_UPG_WEBSOCKET *)
  ix_host : option bytes; (* hdr[host_idx].v *)
  ix_resp : bool          (* H1_MF_RESP *)
}.

Definition ix0 : ix := mkIx false false false false None false false false false false None false.
(** The response direction: no Host check. *)
Definition ix0r : ix := mkIx false false false false None false false false false false None true.

Definition set_te (s : ix) (te tec chnk teo : bool) : ix :=
  mkIx te tec chnk teo (ix_clen s) (ix_clo s) (ix_kal s) (ix_upg s) (ix_upghdr s) (ix_ws s) (ix_host s) (ix_resp s).
Definition set_clen (s : ix) (n : N) : ix :=
  mkIx (ix_te s) (ix_tec s) (ix_chnk s) (ix_teo s) (Some n) (ix_clo s) (ix_kal s) (ix_upg s) (ix_upghdr s) (ix_ws s) (ix_host s) (ix_resp s).
Definition set_conn (s : ix) (clo kal upg : bool) : ix :=
  mkIx (ix_te s) (ix_tec s) (ix_chnk s) (ix_teo s) (ix_clen s) clo kal upg (ix_upghdr s) (ix_ws s) (ix_host s) (ix_resp s).
Definition set_upghdr (s : ix) (b ws : bool) : ix :=
  mkIx (ix_te s) (ix_tec s) (ix_chnk s) (ix_teo s) (ix_clen s) (ix_clo s) (ix_kal s) (ix_upg s) b ws (ix_host s) (ix_resp s).
Definition set_host (s : ix) (h : bytes) : ix :=
  mkIx (ix_te s) (ix_tec s) (ix_chnk s) (ix_teo s) (ix_clen s) (ix_clo s) (ix_kal s) (ix_upg s) (ix_upghdr s) (ix_ws s) (Some h) (ix_resp s).

(** ** Transfer-Encoding: [h1_parse_xfer_enc_header], request direction *)

(** One word, already trimmed.  [None] stands for a negative return:
    both -1 and -2 reject a request. *)
Definition te_word (s : ix) (w : bytes) : option ix :=
  let s := set_te s (ix_te s) (ix_tec s) false (ix_teo s) in      (* flags &= ~H1_MF_CHNK *)
  if is_nil w then None
  else if ieq w s_chunked then
    if ix_tec s then None else Some (set_te s (ix_te s) true true (ix_teo s))
  else if ix_tec s then None                                         (* -2 *)
  else Some (set_te s (ix_te s) (ix_tec s) (ix_chnk s) true).

(** The loop [while (++word.ptr < e)]: [x] starts at [word.ptr].  A comma
    that is the last byte of the value makes the last element empty. *)
Fixpoint te_loop (fuel : nat) (s : ix) (x : bytes) : option ix :=
  match fuel with
  | 0 => Some s
  | S f =>
      match x with
      | [] => Some s
      | c :: x' =>
          if hap_lws c then te_loop f s x'
          else
            let (w, r) := fve false false x in
            match r with
            | [_] => None
            | _ =>
                match te_word s (rtrim_lws w) with
                | None => None
                | Some s' => te_loop f s' (tl r)
                end
            end
      end
  end.

Definition te_parse (s : ix) (v : bytes) : option ix :=
  if is_nil v then None
  else te_loop (S (length v)) (set_te s true (ix_tec s) (ix_chnk s) (ix_teo s)) v.

(** ** Content-Length: [http_parse_cont_len_header] *)

Definition ullong_max : N := 18446744073709551615.
Definition rej_cl_lead_zero : bool := true.   (* http_harden(HTTP_HRD_REJ_CL_LEAD_ZERO) *)
Definition rej_cl_dup : bool := true.         (* http_harden(HTTP_HRD_REJ_CL_DUP) *)

Definition dval (b : byte) : N := N.of_nat (bnat b) - 48.
Definition is_dig (b : byte) : bool := rng 48 57 b.

(** The digit loop from [word.ptr]: the value, the digits kept as the
    cleaned word, and what follows.  [first]: [n == word.ptr]. *)
Fixpoint cl_digits (fuel : nat) (first : bool) (cl : N) (w : bytes) (x : bytes) : option (N * bytes * bytes) :=
  match fuel with
  | 0 => None
  | S f =>
      match x with
      | c :: x' =>
          if is_dig c then
            if (cl =? 0)%N && negb first && rej_cl_lead_zero then None
            else if (ullong_max / 10 <? cl)%N then None
            else if (ullong_max <? cl * 10 + dval c)%N then None
            else cl_digits f false (cl * 10 + dval c)%N (c :: w) x'
          else if first then None else Some (cl, rev w, x)
      | [] => if first then None else Some (cl, rev w, [])
      end
  end.

(** Trailing LWS up to the comma or the end: [Some true] at a comma,
    [Some false] at the end, [None] on any other byte. *)
Fixpoint cl_tail (x : bytes) : option (bool * bytes) :=
  match x with
  | [] => Some (false, [])
  | c :: x' => if hap_lws c then cl_tail x' else if byte_eqb c COMMA then Some (true, x') else None
  end.

(** The outer [while (1)].  [prev]: [check_prev] with [*body_len]. *)
Fixpoint cl_loop (fuel : nat) (prev : option N) (x : bytes) : option (N * bytes) :=
  match fuel with
  | 0 => None
  | S f =>
      match x with
      | [] => None
      | c :: x' =>
          if hap_lws c then cl_loop f prev x'
          else
            match cl_digits (S (length x)) true 0 [] x with
            | None => None
            | Some (cl, w, r) =>
                match cl_tail r with
                | None => None
                | Some (more, r') =>
                    match prev with
                    | Some b => if negb (cl =? b)%N || rej_cl_dup then None else
                                if more then cl_loop f (Some cl) r' else Some (cl, w)
                    | None => if more then cl_loop f (Some cl) r' else Some (cl, w)
                    end
                end
            end
      end
  end.

(** The value, the cleaned word and the return value ([> 0]: index it,
    [0]: skip it).  [prev]: the length of an earlier Content-Length. *)
Definition cl_parse (prev : option N) (v : bytes) : option (N * bytes * bool) :=
  match cl_loop (S (length v)) prev v with
  | None => None
  | Some (cl, w) => Some (cl, w, match prev with None => true | Some _ => false end)
  end.

(** ** Connection and Upgrade: rewriting a list in place

    Both functions walk the words like [te_loop] and rebuild the value:
    while nothing was removed, the kept prefix of the original value is
    kept as is ([value->len = n - value->ptr]); after a removal, kept
    words are appended with a comma.  [out] is the rebuilt value and [p]
    the offset of [p] in the original; the C test
    [value->ptr + value->len == p] is [length out = p]. *)
Fixpoint list_rw (keep : bytes -> bool) (orig : bytes) (fuel : nat) (off : nat) (p : nat) (out : bytes) (x : bytes)
  : bytes :=
  match fuel with
  | 0 => out
  | S f =>
      match x with
      | [] => out
      | c :: x' =>
          if hap_lws c then list_rw keep orig f (S off) p out x'
          else
            let (w0, r) := fve false false x in
            let w := rtrim_lws w0 in
            let n := off + length w0 in
            let out' :=
              if keep w then
                if length out =? p then firstn n orig
                else out ++ (if is_nil out then [] else [COMMA]) ++ w
              else out in
            list_rw keep orig f (S n) n out' (tl r)
      end
  end.

(** The words a function looks at, with the flags they set. *)
Fixpoint list_words (fuel : nat) (x : bytes) : list bytes :=
  match fuel with
  | 0 => []
  | S f =>
      match x with
      | [] => []
      | c :: x' =>
          if hap_lws c then list_words f x'
          else let (w0, r) := fve false false x in rtrim_lws w0 :: list_words f (tl r)
      end
  end.

Definition conn_keep (clean : bool) (w : bytes) : bool :=
  negb (clean && (ieq w s_keep_alive || ieq w s_close)).

(** [h1_parse_connection_header]: the flags and the value left. *)
Definition conn_parse (clean : bool) (s : ix) (v : bytes) : ix * bytes :=
  let ws := list_words (S (length v)) v in
  let s' := set_conn s (ix_clo s || existsb (fun w => ieq w s_close) ws)
                       (ix_kal s || existsb (fun w => ieq w s_keep_alive) ws)
                       (ix_upg s || existsb (fun w => ieq w s_upgrade) ws) in
  (s', if clean then list_rw (conn_keep clean) v (S (length v)) 0 0 [] v else v).

(** [h1_parse_upgrade_header]: [value->len = 0] always, then rebuilt;
    "h2c" and "h2" go with [H1_MF_CLEAN_CONN_HDR]; other tokens stay
    ([HTTP_HRD_REJ_UNEXP_REQ_UPG] is not in the untrusted profile). *)
Definition upg_keep (clean : bool) (w : bytes) : bool :=
  ieq w s_websocket || negb (clean && (ieq w s_h2c || ieq w s_h2)).

Definition upg_parse (clean : bool) (s : ix) (v : bytes) : ix * bytes :=
  let v' := list_rw (upg_keep clean) v (S (length v)) 0 0 [] v in
  (set_upghdr s (ix_upghdr s || negb (is_nil v'))
     (ix_ws s || existsb (fun w => ieq w s_websocket) (list_words (S (length v)) v)), v').

(** ** Host: [http_authority_has_forbidden_char] *)

Definition auth_bad (b : byte) : bool :=
  (bnat b <? 33) || (126 <? bnat b) ||
  existsb (byte_eqb b) [x2c; x23; x2f; x25; x3f; x40; x5b; x5c; x5d].

Fixpoint auth_scan (first : bool) (brackets : bool) (u : bytes) : bool :=
  match u with
  | [] => brackets
  | c :: u' =>
      if auth_bad c then
        if (byte_eqb c x5b && first) ||
           (byte_eqb c x5d && match u' with [] => true | d :: _ => byte_eqb d COLON end)
        then auth_scan false (negb brackets) u'
        else true
      else auth_scan false brackets u'
  end.

Definition auth_forbidden (u : bytes) : bool := auth_scan true false u.

(** ** Indexing one complete field line *)

Definition has_us (n : bytes) : bool := existsb (fun b => byte_eqb b x5f) n.

(** [tlr]: trailers ([h1m->state == H1_MSG_TRAILERS], no
    [H1_MF_CLEAN_CONN_HDR]).  The result: [None] rejects; otherwise the
    new flags and the fields added to [hdr] (none when skipped). *)
Definition index (tlr : bool) (s : ix) (f : field) : option (ix * list field) :=
  let (n, v) := f in
  if has_us n then Some (s, [])
  else if ieq n s_transfer_encoding then
    match te_parse s v with None => None | Some s' => Some (s', [(n, v)]) end
  else if ieq n s_content_length then
    match cl_parse (ix_clen s) v with
    | None => None
    | Some (cl, w, true) => Some (set_clen s cl, [(n, w)])
    | Some (cl, w, false) => Some (s, [])
    end
  else if ieq n s_connection then
    let (s', v') := conn_parse (negb tlr) s v in
    if is_nil v' then Some (s', []) else Some (s', [(n, v')])
  else if ieq n s_upgrade then
    let (s', v') := upg_parse (negb tlr) s v in
    if is_nil v' then Some (s', []) else Some (s', [(n, v')])
  else if negb (ix_resp s) && ieq n s_host then
    match ix_host s with
    | None => if auth_forbidden v then None else Some (set_host s v, [(n, v)])
    | Some h => if ieq2 v h then Some (s, []) else None
    end
  else Some (s, [(n, v)]).

Fixpoint index_all (tlr : bool) (s : ix) (fs : list field) : option (ix * list field) :=
  match fs with
  | [] => Some (s, [])
  | f :: fs' =>
      match index tlr s f with
      | None => None
      | Some (s1, o) =>
          match index_all tlr s1 fs' with
          | None => None
          | Some (s2, out) => Some (s2, o ++ out)
          end
      end
  end.

(** ** The line machine *)

(** Value trimming at [http_msg_complete_header]: [sov] skips LWS, then
    [while (eol - 1 > sov && HTTP_IS_LWS(start[eol - 1])) eol--], which
    never removes the first byte. *)
Fixpoint rskip1 (rv : bytes) : bytes :=
  match rv with
  | b :: ((_ :: _) as rv') => if hap_lws b then rskip1 rv' else rv
  | _ => rv
  end.
Definition ctrim (u : bytes) : bytes := rev (rskip1 (rev (lskip u))).

Inductive hst :=
| HFirst                     (* H1_MSG_HDR_FIRST, or the start of a line *)
| HName (n : bytes)          (* H1_MSG_HDR_NAME, name reversed *)
| HL1Sp (n : bytes)          (* H1_MSG_HDR_L1_SP *)
| HL1Lf (n : bytes)          (* H1_MSG_HDR_L1_LF *)
| HL1Lws (n : bytes)         (* H1_MSG_HDR_L1_LWS: an empty value, line ended *)
| HVal (n v : bytes)         (* H1_MSG_HDR_VAL, value from sov, reversed *)
| HL2Lf (n v : bytes)        (* H1_MSG_HDR_L2_LF *)
| HL2Lws (n v : bytes)       (* H1_MSG_HDR_L2_LWS: line ended *)
| HLastLf.                   (* H1_MSG_LAST_LF *)

Inductive hstep_res :=
| HNx (st : hst)
| HFin                       (* the empty line is complete *)
| HBad
| HEmit (f : field) (k : hstep_res).  (* a line is complete; then [k] *)

(** [HTTP_IS_TOKEN] names; ':' ends the name, which must not be empty. *)
Definition name_step (n : bytes) (c : byte) : hstep_res :=
  if hap_tok c then HNx (HName (c :: n))
  else if byte_eqb c COLON then (if is_nil n then HBad else HNx (HL1Sp n))
  else HBad.

(** [http_msg_hdr_val2]: NUL and CTLs other than HTAB are rejected. *)
Definition val_step (n v : bytes) (c : byte) : hstep_res :=
  if (bnat c <? 32) || (bnat c =? 127) then
    if byte_eqb c x00 then HBad
    else if byte_eqb c CR then HNx (HL2Lf n v)
    else if byte_eqb c LF then HNx (HL2Lws n v)
    else if byte_eqb c HTAB then HNx (HVal n (c :: v))
    else HBad
  else HNx (HVal n (c :: v)).

(** Where a line starts: a name, or the empty line. *)
Definition first_step (c : byte) : hstep_res :=
  if negb (hap_crlf c) then name_step [] c
  else if byte_eqb c CR then HNx HLastLf
  else HFin.

Definition hstep (st : hst) (c : byte) : hstep_res :=
  match st with
  | HFirst => first_step c
  | HName n => name_step n c
  | HL1Sp n =>
      if hap_spht c then HNx (HL1Sp n)
      else if negb (hap_crlf c) then val_step n [] c
      else if byte_eqb c CR then HNx (HL1Lf n)
      else HNx (HL1Lws n)
  | HL1Lf n => if byte_eqb c LF then HNx (HL1Lws n) else HBad
  | HL1Lws n =>
      if hap_spht c then HBad                          (* HTTP_HRD_REJ_HDR_FOLD *)
      else HEmit (rev n, []) (first_step c)
  | HVal n v => val_step n v c
  | HL2Lf n v => if byte_eqb c LF then HNx (HL2Lws n v) else HBad
  | HL2Lws n v =>
      if hap_spht c then HBad                          (* HTTP_HRD_REJ_HDR_FOLD *)
      else HEmit (rev n, ctrim (rev v)) (first_step c)
  | HLastLf => if byte_eqb c LF then HFin else HBad
  end.

Inductive hres := HDone (s : ix) (fs : list field) (rest : bytes) | HErr | HMore.

Fixpoint hrun (tlr : bool) (fuel : nat) (st : hst) (s : ix) (acc : list field) (x : bytes) : hres :=
  match fuel with
  | 0 => HMore
  | S f =>
      match x with
      | [] => HMore
      | c :: x' =>
          let fix go (k : hstep_res) (s : ix) (acc : list field) : hres :=
            match k with
            | HNx st' => hrun tlr f st' s acc x'
            | HFin => HDone s (rev acc) x'
            | HBad => HErr
            | HEmit fl k' =>
                match index tlr s fl with
                | None => HErr
                | Some (s', o) => go k' s' (rev o ++ acc)
                end
            end in
          go (hstep st c) s acc
      end
  end.

Definition hap_headers (tlr : bool) (s : ix) (x : bytes) : hres := hrun tlr (S (length x)) HFirst s [] x.

(** ** Running the model *)

Fixpoint hgo (tlr : bool) (f : nat) (x' : bytes) (k : hstep_res) (s : ix) (acc : list field) : hres :=
  match k with
  | HNx st' => hrun tlr f st' s acc x'
  | HFin => HDone s (rev acc) x'
  | HBad => HErr
  | HEmit fl k' =>
      match index tlr s fl with
      | None => HErr
      | Some (s', o) => hgo tlr f x' k' s' (rev o ++ acc)
      end
  end.

Lemma hrun_cons tlr f st s acc c x : hrun tlr (S f) st s acc (c :: x) = hgo tlr f x (hstep st c) s acc.
Proof.
  simpl. generalize (hstep st c) s acc. induction h as [st'| | |fl k IH]; intros s0 acc0; try reflexivity.
  simpl. destruct (index tlr s0 fl) as [[s' o]|]; [apply IH|reflexivity].
Qed.

Section Smoke.
  Local Open Scope string_scope.
  Import String.StringSyntax.
  Example hdr_smoke :
    hap_headers false ix0 (s2b "Host: a" ++ [CR; LF] ++ s2b "Transfer-Encoding: gzip , chunked" ++ [LF; CR; LF])
    = HDone (mkIx true true true true None false false false false false (Some (s2b "a")) false)
            [(s2b "Host", s2b "a"); (s2b "Transfer-Encoding", s2b "gzip , chunked")] [].
  Proof. vm_compute. reflexivity. Qed.
  Example hdr_us :
    hap_headers false ix0 (s2b "A_b: 1" ++ [CR; LF] ++ s2b "Connection: close, foo" ++ [CR; LF; CR; LF])
    = HDone (mkIx false false false false None true false false false false None false) [(s2b "Connection", s2b "foo")] [].
  Proof. vm_compute. reflexivity. Qed.
  Example hdr_fold : hap_headers false ix0 (s2b "a: b" ++ [CR; LF; SP] ++ s2b "c" ++ [CR; LF; CR; LF]) = HErr.
  Proof. vm_compute. reflexivity. Qed.
  Example hdr_cl : hap_headers false ix0 (s2b "Content-Length: 05" ++ [CR; LF; CR; LF]) = HErr.
  Proof. vm_compute. reflexivity. Qed.
  Example hdr_cl2 : hap_headers false ix0 (s2b "Content-Length: 5" ++ [CR; LF] ++ s2b "content-length: 5" ++ [CR; LF; CR; LF]) = HErr.
  Proof. vm_compute. reflexivity. Qed.
  Example hdr_host2 : hap_headers false ix0 (s2b "Host: a" ++ [CR; LF] ++ s2b "host: A" ++ [CR; LF; CR; LF])
    = HDone (mkIx false false false false None false false false false false (Some (s2b "a")) false) [(s2b "Host", s2b "a")] [].
  Proof. vm_compute. reflexivity. Qed.
End Smoke.

(** ** Byte classes of a field line *)

(** A value byte: HTAB, SP, VCHAR or obs-text. *)
Definition vb (b : byte) : bool := hap_spht b || ((32 <? bnat b) && negb (bnat b =? 127)).

Lemma vb_wsp b : is_sp_htab b = true -> matchb WSP [b] = true.
Proof. destruct b; vm_compute; intros H; first [reflexivity | discriminate H]. Qed.
Lemma vb_vc b : vb b = true -> is_sp_htab b = false -> matchb field_vchar [b] = true.
Proof. destruct b; vm_compute; intros H1 H2; first [reflexivity | discriminate H1 | discriminate H2]. Qed.
Lemma vb_inner b : vb b = true -> matchb (RAlts [SP_r; HTAB_r; field_vchar]) [b] = true.
Proof. destruct b; vm_compute; intros H1; first [reflexivity | discriminate H1]. Qed.

Lemma first_nonws r : Forall (fun b => is_sp_htab b = true) r \/
  exists w b m, r = w ++ b :: m /\ Forall (fun b => is_sp_htab b = true) w /\ is_sp_htab b = false.
Proof.
  induction r as [|a r IH]; [left; constructor|].
  destruct (is_sp_htab a) eqn:Ea.
  - destruct IH as [H | (w & b & m & -> & Hw & Hb)]; [left; constructor; assumption|].
    right. exists (a :: w), b, m. split; [reflexivity|split; [constructor; assumption|exact Hb]].
  - right. exists [], a, r. split; [reflexivity|split; [constructor|exact Ea]].
Qed.

Lemma ows_of w : Forall (fun b => is_sp_htab b = true) w -> matches OWS w.
Proof. intros H. apply charclass_star_of. eapply Forall_impl; [|exact H]. exact vb_wsp. Qed.

Lemma vc_one b : vb b = true -> is_sp_htab b = false -> matches (field_content_g field_vchar) [b].
Proof.
  intros H1 H2. change [b] with ([b] ++ []). constructor; [apply matchb_spec, vb_vc; assumption|].
  apply MAltR. constructor.
Qed.

Lemma flr_all r : all vb r -> matches field_line_rest r.
Proof.
  intros Hr'. unfold all in Hr'. unfold field_line_rest, field_line_rest_g.
  destruct (first_nonws r) as [Hw | (w1 & b & m & -> & Hw1 & Hb)].
  - rewrite <- (app_nil_r r). constructor; [apply ows_of; exact Hw|].
    change (@nil byte) with (@nil byte ++ []). constructor; constructor.
  - apply Forall_app in Hr' as [_ Hbm]. constructor; [apply ows_of; exact Hw1|].
    destruct (first_nonws (rev (b :: m))) as [Hw | (w2 & e & m' & E & Hw2 & He)].
    + exfalso. apply Forall_rev in Hw. rewrite rev_involutive in Hw.
      inversion Hw; subst. congruence.
    + apply (f_equal (@rev byte)) in E. rewrite rev_involutive, rev_app_distr in E. simpl in E.
      rewrite E in Hbm |- *.
      apply Forall_app in Hbm as [Hm' _]. apply Forall_app in Hm' as [Hm' He'].
      inversion He' as [|? ? He1 _]; subst.
      constructor; [|apply ows_of; apply Forall_rev; exact Hw2].
      set (mr := rev m') in *. clearbody mr.
      destruct mr as [|b0 mm].
      * change ([] ++ [e]) with ([e] ++ []). constructor; [apply vc_one; assumption|constructor].
      * simpl in E. injection E as Eb _. subst b. inversion Hm' as [|? ? Hb0 Hmm]; subst.
        destruct mm as [|c mm'].
        -- change ([b0] ++ [e]) with ([b0] ++ [e] ++ []).
           constructor; [apply vc_one; assumption|].
           constructor; [apply vc_one; assumption|constructor].
        -- replace ((b0 :: c :: mm') ++ [e]) with (((b0 :: c :: mm') ++ [e]) ++ []) by apply app_nil_r.
           constructor; [|constructor].
           change ((b0 :: c :: mm') ++ [e]) with ([b0] ++ ((c :: mm') ++ [e])).
           constructor; [apply matchb_spec, vb_vc; assumption|].
           apply MAltL. constructor; [|apply matchb_spec, vb_vc; assumption].
           apply plus_of; [discriminate|]. eapply Forall_impl; [|exact Hmm]. exact vb_inner.
Qed.

Lemma flr_vb : alpha_ok vb field_line_rest = true.
Proof. vm_compute. reflexivity. Qed.

Lemma flr_iff r : matches field_line_rest r <-> all vb r.
Proof. split; [apply alpha_ok_sound, flr_vb|apply flr_all]. Qed.

Lemma name_iff n : matches field_name n <-> ne_all hap_tok n.
Proof.
  split.
  - intros H. split; [exact (not_nullable_nonempty _ _ token_nn H)|].
    pose proof (alpha_ok_sound _ _ _ (eq_refl : alpha_ok hap_tok field_name = true) H). exact H0.
  - intros [Hn Ha]. apply plus_of; [exact Hn|]. eapply Forall_impl; [|exact Ha].
    intros b Hb. change (is_tchar b = true). rewrite <- hap_tok_tchar. exact Hb.
Qed.

(** ** Lines as [pline hap_profile] reads them *)

Definition hpos (tlr : bool) : Pos := if tlr then PTrailer else PFields.

Lemma hpos_lf tlr : bare_lf hap_profile (hpos tlr) = true. Proof. destruct tlr; reflexivity. Qed.
Lemma hpos_cr tlr : bare_cr hap_profile (hpos tlr) = false. Proof. destruct tlr; reflexivity. Qed.

Lemma pline_hap tlr c e y : all nocrlf c -> eol_ok e -> pline hap_profile (hpos tlr) (c ++ e ++ y) = LOk c y.
Proof.
  intros Hc He. unfold pline, line, next_line. rewrite hpos_lf, hpos_cr, (no_crlf_split c e y Hc He).
  destruct He as [-> | ->]; simpl; [rewrite strip_cr_app'; reflexivity|].
  rewrite app_nil_r, strip_cr_no by exact Hc. reflexivity.
Qed.

Lemma pline_hap_inv tlr x c y : pline hap_profile (hpos tlr) x = LOk c y -> all nocrlf c ->
  exists e, eol_ok e /\ x = c ++ e ++ y.
Proof.
  unfold pline, line, next_line. rewrite hpos_lf, hpos_cr. intros H Hc.
  destruct (split_lf x) as [[raw z]|] eqn:E; [|discriminate].
  apply split_lf_spec in E as [-> Hn].
  destruct (strip_cr raw) as [c0|] eqn:S.
  - injection H as <- <-. unfold strip_cr in S. destruct (rev raw) as [|c1 r] eqn:R; [discriminate|].
    destruct (byte_eqb c1 CR) eqn:Ec; [|discriminate]. apply byte_eqb_eq in Ec. subst c1.
    injection S as <-. assert (Hr : raw = rev r ++ [CR]) by (rewrite <- (rev_involutive raw), R; reflexivity).
    subst raw. exists [CR; LF]. split; [left; reflexivity|]. rewrite <- app_assoc. reflexivity.
  - injection H as <- <-. exists [LF]. split; [right; reflexivity|reflexivity].
Qed.

Lemma vb_nocrlf b : vb b = true -> nocrlf b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma tok_nocrlf b : hap_tok b = true -> nocrlf b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma fline_nocrlf n r : all hap_tok n -> all vb r -> all nocrlf (n ++ COLON :: r).
Proof.
  intros Hn Hr. apply all_app. split; [eapply all_impl; [exact tok_nocrlf|exact Hn]|].
  constructor; [reflexivity|]. eapply all_impl; [exact vb_nocrlf|exact Hr].
Qed.

(** ** Trimming *)

Lemma lws_spht b : nocrlf b = true -> hap_lws b = is_sp_htab b.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma lskip_ltrim u : all nocrlf u -> lskip u = ltrim u.
Proof.
  induction 1 as [|b u Hb _ IH]; [reflexivity|]. simpl. rewrite (lws_spht b Hb). destruct (is_sp_htab b); auto.
Qed.

Lemma rskip1_keep b rv : nocrlf b = true -> is_sp_htab b = false -> all nocrlf rv ->
  rskip1 (rv ++ [b]) = ltrim rv ++ [b].
Proof.
  intros Hb Hs. induction 1 as [|a rv Ha _ IH].
  - reflexivity.
  - change ((a :: rv) ++ [b]) with (a :: (rv ++ [b])).
    destruct (rv ++ [b]) as [|a' rv'] eqn:E; [destruct rv; discriminate|].
    cbn [rskip1]. rewrite (lws_spht a Ha). simpl ltrim. destruct (is_sp_htab a); [exact IH|simpl; rewrite E; reflexivity].
Qed.

Lemma ltrim_app_nws w d : is_sp_htab d = false -> ltrim (w ++ [d]) = ltrim w ++ [d].
Proof. intros Hd. induction w as [|a w IH]; simpl; [rewrite Hd; reflexivity|]. destruct (is_sp_htab a); [exact IH|reflexivity]. Qed.

Lemma ctrim_trim d u : nocrlf d = true -> is_sp_htab d = false -> all nocrlf u -> ctrim (d :: u) = trim (d :: u).
Proof.
  intros Hd Hs Hu. unfold ctrim, trim, rtrim. rewrite lskip_ltrim by (constructor; assumption).
  simpl ltrim. rewrite Hs. f_equal. simpl rev. rewrite rskip1_keep; [|exact Hd|exact Hs|apply all_rev; exact Hu].
  rewrite ltrim_app_nws by exact Hs. reflexivity.
Qed.

Lemma ltrim_ws w r : Forall (fun b => is_sp_htab b = true) w -> ltrim (w ++ r) = ltrim r.
Proof. induction 1 as [|b w Hb _ IH]; [reflexivity|]. simpl. rewrite Hb. exact IH. Qed.

Lemma trim_ws w : Forall (fun b => is_sp_htab b = true) w -> trim w = [].
Proof. intros H. unfold trim, rtrim. rewrite <- (app_nil_r w), ltrim_ws by exact H. reflexivity. Qed.

Lemma trim_lead w r : Forall (fun b => is_sp_htab b = true) w -> trim (w ++ r) = trim r.
Proof. intros H. unfold trim. rewrite ltrim_ws by exact H. reflexivity. Qed.

(** ** Loops *)

Lemma hrun_next tlr f st s acc c x st' : hstep st c = HNx st' -> hrun tlr (S f) st s acc (c :: x) = hrun tlr f st' s acc x.
Proof. intros E. rewrite hrun_cons, E. reflexivity. Qed.

Section HLoop.
  Variables (tlr : bool) (A : Type) (S : A -> hst) (P : byte -> bool) (nx : A -> byte -> A) (E : A -> byte -> hstep_res).
  Hypothesis HS : forall a b, hstep (S a) b = if P b then HNx (S (nx a b)) else E a b.

  Lemma hloop_fwd u : forall a s acc y f, all P u -> length (u ++ y) < f ->
    exists f', length y < f' /\ hrun tlr f (S a) s acc (u ++ y) = hrun tlr f' (S (fold_left nx u a)) s acc y.
  Proof.
    induction u as [|b u IH]; intros a s acc y f Hu Hl.
    - exists f. split; [exact Hl|reflexivity].
    - inversion Hu as [|? ? Hb Hu']; subst. destruct f as [|f]; [simpl in Hl; lia|].
      rewrite <- app_comm_cons, (hrun_next tlr f (S a) s acc b (u ++ y) (S (nx a b))) by (rewrite HS, Hb; reflexivity).
      exact (IH (nx a b) s acc y f Hu' ltac:(simpl in Hl; lia)).
  Qed.

  Lemma hloop_back x : forall a f s acc s' fs r, hrun tlr f (S a) s acc x = HDone s' fs r ->
    exists u b y f', f' < f /\ x = u ++ b :: y /\ all P u /\ P b = false /\
      hgo tlr f' y (E (fold_left nx u a) b) s acc = HDone s' fs r.
  Proof.
    induction x as [|c x IH]; intros a f s acc s' fs r H.
    - destruct f; discriminate.
    - destruct f as [|f0]; [discriminate|]. rewrite hrun_cons, HS in H. destruct (P c) eqn:Ep.
      + simpl in H. destruct (IH _ _ _ _ _ _ _ H) as (u & b & y & f' & Hf & -> & Hu & Hb & H').
        exists (c :: u), b, y, f'. split; [lia|split; [reflexivity|split; [constructor; assumption|split; assumption]]].
      + exists [], c, x, f0. split; [lia|split; [reflexivity|split; [constructor|split; [assumption|exact H]]]].
  Qed.
End HLoop.

Definition name_exit (n : bytes) (c : byte) : hstep_res :=
  if byte_eqb c COLON then (if is_nil n then HBad else HNx (HL1Sp n)) else HBad.
Lemma nf_name n c : hstep (HName n) c = if hap_tok c then HNx (HName (c :: n)) else name_exit n c.
Proof. destruct c; reflexivity. Qed.

Definition l1_exit (n : bytes) (c : byte) : hstep_res :=
  if negb (hap_crlf c) then val_step n [] c else if byte_eqb c CR then HNx (HL1Lf n) else HNx (HL1Lws n).
Lemma nf_l1 n c : hstep (HL1Sp n) c = if hap_spht c then HNx (HL1Sp n) else l1_exit n c.
Proof. reflexivity. Qed.

Definition val_exit (n v : bytes) (c : byte) : hstep_res :=
  if byte_eqb c CR then HNx (HL2Lf n v) else if byte_eqb c LF then HNx (HL2Lws n v) else HBad.
Lemma nf_val n v c : hstep (HVal n v) c = if vb c then HNx (HVal n (c :: v)) else val_exit n v c.
Proof. destruct c; reflexivity. Qed.

Lemma first_tok c : hap_tok c = true -> first_step c = HNx (HName [c]).
Proof. destruct c; vm_compute; intros H; first [reflexivity | discriminate H]. Qed.
Lemma tok_not_colon : hap_tok COLON = false. Proof. reflexivity. Qed.
Lemma vb_first d : vb d = true -> hap_spht d = false -> l1_exit [] d = l1_exit [] d.
Proof. reflexivity. Qed.
Lemma l1_val n d : vb d = true -> hap_spht d = false -> l1_exit n d = HNx (HVal n [d]).
Proof. destruct d; vm_compute; intros H1 H2; first [reflexivity | discriminate H1 | discriminate H2]. Qed.
Lemma spht_is b : hap_spht b = is_sp_htab b. Proof. reflexivity. Qed.

(** ** One field line, forwards *)

Lemma eol_l2 tlr n v e c y f s acc : eol_ok e -> hap_spht c = false -> length (e ++ c :: y) < f ->
  exists f', length y < f' /\
  hrun tlr f (HVal n v) s acc (e ++ c :: y) = hgo tlr f' y (HEmit (rev n, ctrim (rev v)) (first_step c)) s acc.
Proof.
  intros [-> | ->] Hc Hl.
  - destruct f as [|[|[|f]]]; simpl in Hl; try lia. exists f. split; [simpl; lia|].
    cbn [app]. rewrite (hrun_next _ _ _ _ _ _ _ (HL2Lf n v)) by reflexivity.
    rewrite (hrun_next _ _ _ _ _ _ _ (HL2Lws n v)) by reflexivity.
    rewrite hrun_cons. simpl hstep. rewrite Hc. reflexivity.
  - destruct f as [|[|f]]; simpl in Hl; try lia. exists f. split; [simpl; lia|].
    cbn [app]. rewrite (hrun_next _ _ _ _ _ _ _ (HL2Lws n v)) by reflexivity.
    rewrite hrun_cons. simpl hstep. rewrite Hc. reflexivity.
Qed.

Lemma eol_l1 tlr n e c y f s acc : eol_ok e -> hap_spht c = false -> length (e ++ c :: y) < f ->
  exists f', length y < f' /\
  hrun tlr f (HL1Sp n) s acc (e ++ c :: y) = hgo tlr f' y (HEmit (rev n, []) (first_step c)) s acc.
Proof.
  intros [-> | ->] Hc Hl.
  - destruct f as [|[|[|f]]]; simpl in Hl; try lia. exists f. split; [simpl; lia|].
    cbn [app]. rewrite (hrun_next _ _ _ _ _ _ _ (HL1Lf n)) by reflexivity.
    rewrite (hrun_next _ _ _ _ _ _ _ (HL1Lws n)) by reflexivity.
    rewrite hrun_cons. simpl hstep. rewrite Hc. reflexivity.
  - destruct f as [|[|f]]; simpl in Hl; try lia. exists f. split; [simpl; lia|].
    cbn [app]. rewrite (hrun_next _ _ _ _ _ _ _ (HL1Lws n)) by reflexivity.
    rewrite hrun_cons. simpl hstep. rewrite Hc. reflexivity.
Qed.

Lemma hgo_first tlr f y c s acc : hgo tlr f y (first_step c) s acc = hrun tlr (S f) HFirst s acc (c :: y).
Proof. rewrite hrun_cons. reflexivity. Qed.

Lemma hgo_emit tlr f y fl c s acc :
  hgo tlr f y (HEmit fl (first_step c)) s acc =
  match index tlr s fl with
  | None => HErr
  | Some (s1, o) => hrun tlr (S f) HFirst s1 (rev o ++ acc) (c :: y)
  end.
Proof. cbn [hgo]. destruct (index tlr s fl) as [[s1 o]|]; [apply hgo_first|reflexivity]. Qed.

Lemma line_fwd tlr n r e c y s acc f :
  ne_all hap_tok n -> all vb r -> eol_ok e -> hap_spht c = false ->
  length ((n ++ COLON :: r) ++ e ++ c :: y) < f ->
  exists f', length (c :: y) < S f' /\
  hrun tlr f HFirst s acc ((n ++ COLON :: r) ++ e ++ c :: y) =
  match index tlr s (n, trim r) with
  | None => HErr
  | Some (s1, o) => hrun tlr (S f') HFirst s1 (rev o ++ acc) (c :: y)
  end.
Proof.
  intros [Hn0 Hn] Hr He Hc Hl.
  destruct n as [|a n]; [congruence|]. inversion Hn as [|? ? Ha Hn']; subst.
  destruct f as [|f]; [simpl in Hl; lia|]. rewrite <- !app_assoc. cbn [app].
  rewrite (hrun_next tlr f HFirst s acc a _ (HName [a]) (first_tok a Ha)).
  match goal with |- context [hrun _ f _ _ _ ?z] => assert (L1 : length z < f) by (rewrite <- !app_assoc in Hl; simpl in Hl; lia) end.
  destruct (hloop_fwd tlr bytes HName hap_tok (fun a b => b :: a) name_exit nf_name n [a] s acc _ f Hn' L1)
    as (f1 & Hf1 & ->). rewrite fold_cons_rev.
  destruct f1 as [|f1]; [simpl in Hf1; lia|].
  rewrite (hrun_next _ _ _ _ _ _ _ (HL1Sp (rev n ++ [a]))) by (rewrite nf_name; unfold name_exit; simpl; destruct (rev n); reflexivity).
  destruct (first_nonws r) as [Hw | (w & d & m & -> & Hw & Hd)].
  - match goal with |- context [hrun _ f1 _ _ _ ?z] => assert (L2 : length z < f1) by (simpl in Hf1; lia) end.
    destruct (hloop_fwd tlr unit (fun _ => HL1Sp (rev n ++ [a])) hap_spht (fun a _ => a) (fun _ b => l1_exit (rev n ++ [a]) b)
                (fun _ b => nf_l1 _ b) r tt s acc _ f1 Hw L2) as (f2 & Hf2 & E2).
    rewrite E2. clear E2.
    destruct (eol_l1 tlr (rev n ++ [a]) e c y f2 s acc He Hc Hf2) as (f3 & Hf3 & ->).
    exists f3. split; [simpl; lia|].
    rewrite trim_ws by exact Hw. rewrite hgo_emit, rev_app_distr, rev_involutive. reflexivity.
  - unfold all in Hr. apply Forall_app in Hr as [Hrw Hrdm]. inversion Hrdm as [|? ? Hdv Hm]; subst.
    match goal with |- context [hrun _ f1 _ _ _ ?z] => assert (L2 : length z < f1) by (simpl in Hf1; lia) end.
    rewrite <- app_assoc in L2.
    destruct (hloop_fwd tlr unit (fun _ => HL1Sp (rev n ++ [a])) hap_spht (fun a _ => a) (fun _ b => l1_exit (rev n ++ [a]) b)
                (fun _ b => nf_l1 _ b) w tt s acc _ f1 Hw L2) as (f2 & Hf2 & E2).
    rewrite <- app_assoc. rewrite E2. clear E2.
    destruct f2 as [|f2]; [simpl in Hf2; lia|]. cbn [app].
    rewrite (hrun_next _ _ _ _ _ _ _ (HVal (rev n ++ [a]) [d])) by (rewrite nf_l1, spht_is, Hd; apply l1_val; [exact Hdv|rewrite spht_is; exact Hd]).
    match goal with |- context [hrun _ f2 _ _ _ ?z] => assert (L3 : length z < f2) by (simpl in Hf2; lia) end.
    destruct (hloop_fwd tlr bytes (HVal (rev n ++ [a])) vb (fun a b => b :: a) (val_exit (rev n ++ [a])) (nf_val _) m [d] s acc _ f2 Hm L3)
      as (f3 & Hf3 & ->). rewrite fold_cons_rev.
    destruct (eol_l2 tlr (rev n ++ [a]) (rev m ++ [d]) e c y f3 s acc He Hc Hf3) as (f4 & Hf4 & ->).
    exists f4. split; [simpl; lia|].
    rewrite trim_lead by exact Hw. rewrite !rev_app_distr, !rev_involutive. cbn [rev app].
    rewrite ctrim_trim; [|apply vb_nocrlf, Hdv|rewrite <- spht_is; exact Hd|eapply all_impl; [exact vb_nocrlf|exact Hm]].
    rewrite hgo_emit. reflexivity.
Qed.

(** ** The field section, forwards *)

Lemma xline_rfc p pos x : xline rfc_hdev p pos x = pline p pos x.
Proof. reflexivity. Qed.

Lemma value_ok_hap tlr r : value_ok hap_profile (hpos tlr) r <-> all vb r.
Proof. unfold value_ok, frule, fvalue. destruct tlr; simpl; apply flr_iff. Qed.

Lemma vtrim_hap tlr r : vtrim rfc_hdev hap_profile (hpos tlr) r = trim r.
Proof. unfold vtrim, fvalue. destruct tlr; reflexivity. Qed.

Lemma xfields_head tlr x fs r : XFields rfc_hdev hap_profile (hpos tlr) x fs r ->
  exists c y, x = c :: y /\ hap_spht c = false.
Proof.
  intros H. inversion H as [x0 x' E | x0 x1 n r0 fs0 x' E Hn Hv _ | x0 x1 x2 n r0 r' fs0 x' Hx _ _ _ _ _]; subst;
    [| |discriminate Hx].
  - destruct (pline_hap_inv tlr x [] r E (Forall_nil _)) as (e & [-> | ->] & ->); eexists _, _; split; reflexivity.
  - rewrite xline_rfc in E. apply name_iff in Hn. apply value_ok_hap in Hv.
    destruct (pline_hap_inv tlr x _ x1 E (fline_nocrlf n r0 (proj2 Hn) Hv)) as (e & He & ->).
    destruct Hn as [Hn0 Hn]. destruct n as [|a n]; [congruence|]. inversion Hn; subst.
    exists a, (n ++ COLON :: r0 ++ e ++ x1). split; [rewrite <- !app_assoc; reflexivity|].
    destruct a; vm_compute in H2 |- *; first [reflexivity | discriminate H2].
Qed.

Lemma eol_end tlr e y s acc f : eol_ok e -> length (e ++ y) < f -> hrun tlr f HFirst s acc (e ++ y) = HDone s (rev acc) y.
Proof.
  intros [-> | ->] Hl.
  - destruct f as [|[|f]]; simpl in Hl; try lia. reflexivity.
  - destruct f as [|f]; simpl in Hl; try lia. reflexivity.
Qed.

Theorem hap_fields_fwd tlr x fs0 r : XFields rfc_hdev hap_profile (hpos tlr) x fs0 r ->
  forall s s' out acc f, index_all tlr s fs0 = Some (s', out) -> length x < f ->
  hrun tlr f HFirst s acc x = HDone s' (rev acc ++ out) r.
Proof.
  induction 1 as [x x' E | x x1 n r0 fs x' E Hn Hv HX IH | ? ? ? ? ? ? ? ? Hxd _ _ _ _ _ _]; try discriminate Hxd; intros s s' out acc f Hi Hl.
  - simpl in Hi. injection Hi as <- <-. rewrite app_nil_r.
    destruct (pline_hap_inv tlr x [] x' E (Forall_nil _)) as (e & He & ->). cbn [app] in *. apply eol_end; assumption.
  - rewrite xline_rfc in E. apply name_iff in Hn. apply value_ok_hap in Hv.
    destruct (pline_hap_inv tlr x _ x1 E (fline_nocrlf n r0 (proj2 Hn) Hv)) as (e & He & ->).
    destruct (xfields_head tlr _ _ _ HX) as (c & y & -> & Hc).
    unfold rfc_hdev, name_kept in Hi. cbn [keep_bad_names ignore_bad_names] in Hi. rewrite vtrim_hap in Hi.
    cbn [app index_all] in Hi.
    destruct (index tlr s (n, trim r0)) as [[s1 o]|] eqn:Ei; [|discriminate].
    destruct (index_all tlr s1 fs) as [[s2 out']|] eqn:Ea; [|discriminate]. injection Hi as <- <-.
    destruct (line_fwd tlr n r0 e c y s acc f Hn Hv He Hc Hl) as (f' & Hf' & ->). match goal with |- context [index ?a ?b ?c] => replace (index a b c) with (Some (s1, o)) by (symmetry; exact Ei) end.
    rewrite (IH s1 s2 out' (rev o ++ acc) (S f') Ea Hf'). rewrite rev_app_distr, rev_involutive, app_assoc. reflexivity.
Qed.

(** ** The field section, backwards *)

Lemma hstep_l2lws n v c : hap_spht c = false -> hstep (HL2Lws n v) c = HEmit (rev n, ctrim (rev v)) (first_step c).
Proof. intros H. simpl. rewrite H. reflexivity. Qed.
Lemma hstep_l1lws n c : hap_spht c = false -> hstep (HL1Lws n) c = HEmit (rev n, []) (first_step c).
Proof. intros H. simpl. rewrite H. reflexivity. Qed.

(** After a line: the first byte of the next one shows it is not folded,
    the line is indexed, and the next line starts there. *)
Definition After (tlr : bool) (f : nat) (fl : field) (z : bytes) (s : ix) (acc : list field) (s' : ix) (fs : list field) (r : bytes) : Prop :=
  exists c y f' s1 o, z = c :: y /\ hap_spht c = false /\ f' < f /\ index tlr s fl = Some (s1, o) /\
    hrun tlr (S f') HFirst s1 (rev o ++ acc) (c :: y) = HDone s' fs r.

Lemma lws_back tlr f st fl z s acc s' fs r :
  (forall c, hap_spht c = true -> hstep st c = HBad) ->
  (forall c, hap_spht c = false -> hstep st c = HEmit fl (first_step c)) ->
  hrun tlr f st s acc z = HDone s' fs r -> After tlr f fl z s acc s' fs r.
Proof.
  intros H1 H2 H. destruct f as [|f]; [discriminate|]. destruct z as [|c y]; [discriminate|].
  rewrite hrun_cons in H. destruct (hap_spht c) eqn:Ec; [rewrite H1 in H by exact Ec; discriminate|].
  rewrite H2 in H by exact Ec. rewrite hgo_emit in H.
  destruct (index tlr s fl) as [[s1 o]|] eqn:Ei; [|discriminate].
  exists c, y, f, s1, o. repeat split; auto.
Qed.

Lemma l2_back tlr f n v z s acc s' fs r : hrun tlr f (HL2Lws n v) s acc z = HDone s' fs r ->
  After tlr f (rev n, ctrim (rev v)) z s acc s' fs r.
Proof.
  apply lws_back; intros c Hc; simpl; rewrite Hc; reflexivity.
Qed.

Lemma l1lws_back tlr f n z s acc s' fs r : hrun tlr f (HL1Lws n) s acc z = HDone s' fs r ->
  After tlr f (rev n, []) z s acc s' fs r.
Proof.
  apply lws_back; intros c Hc; simpl; rewrite Hc; reflexivity.
Qed.

Lemma After_mono tlr f g fl z s acc s' fs r : f <= g -> After tlr f fl z s acc s' fs r -> After tlr g fl z s acc s' fs r.
Proof. intros Hle (c & y & f' & s1 & o & H1 & H2 & H3 & H4 & H5). exists c, y, f', s1, o. repeat split; auto. lia. Qed.

Lemma val_back tlr n v x f s acc s' fs r : hrun tlr f (HVal n v) s acc x = HDone s' fs r ->
  exists m e z, x = m ++ e ++ z /\ all vb m /\ eol_ok e /\ After tlr f (rev n, ctrim (rev v ++ m)) z s acc s' fs r.
Proof.
  intros H. destruct (hloop_back tlr bytes (HVal n) vb (fun a b => b :: a) (val_exit n) (nf_val n) x v f s acc s' fs r H)
    as (m & b & y & f' & Hf & -> & Hm & Hb & Hc). rewrite fold_cons_rev in Hc.
  unfold val_exit in Hc. exists m.
  replace (rev v ++ m) with (rev (rev m ++ v)) by (rewrite rev_app_distr, rev_involutive; reflexivity).
  destruct (byte_eqb b CR) eqn:Ecr.
  - apply byte_eqb_eq in Ecr. subst b. simpl in Hc.
    destruct f' as [|f1]; [discriminate|]. destruct y as [|b2 y]; [discriminate|].
    rewrite hrun_cons in Hc. simpl hstep in Hc. destruct (byte_eqb b2 LF) eqn:El; [|discriminate].
    apply byte_eqb_eq in El. subst b2. simpl in Hc. apply l2_back in Hc.
    exists [CR; LF], y. split; [reflexivity|split; [exact Hm|split; [left; reflexivity|]]].
    eapply After_mono; [|exact Hc]. lia.
  - destruct (byte_eqb b LF) eqn:Elf; [|discriminate]. apply byte_eqb_eq in Elf. subst b. simpl in Hc.
    apply l2_back in Hc. exists [LF], y. split; [reflexivity|split; [exact Hm|split; [right; reflexivity|]]].
    eapply After_mono; [|exact Hc]. lia.
Qed.

Lemma l1_exit_cases n b : hap_spht b = false ->
  l1_exit n b = (if byte_eqb b CR then HNx (HL1Lf n) else if byte_eqb b LF then HNx (HL1Lws n)
                 else if vb b then HNx (HVal n [b]) else HBad).
Proof. destruct b; vm_compute; intros H; first [reflexivity | discriminate H]. Qed.

Lemma l1sp_back tlr n x f s acc s' fs r : hrun tlr f (HL1Sp n) s acc x = HDone s' fs r ->
  exists v e z, x = v ++ e ++ z /\ all vb v /\ eol_ok e /\ After tlr f (rev n, trim v) z s acc s' fs r.
Proof.
  intros H. destruct (hloop_back tlr unit (fun _ => HL1Sp n) hap_spht (fun a _ => a) (fun _ b => l1_exit n b)
                        (fun _ b => nf_l1 n b) x tt f s acc s' fs r H) as (w & b & y & f' & Hf & -> & Hw & Hb & Hc).
  assert (Hwv : all vb w) by (eapply all_impl; [|exact Hw]; intros c Hc'; unfold vb; rewrite Hc'; reflexivity).
  assert (Hws : Forall (fun b => is_sp_htab b = true) w) by exact Hw.
  rewrite (l1_exit_cases n b Hb) in Hc.
  destruct (byte_eqb b CR) eqn:Ecr.
  - apply byte_eqb_eq in Ecr. subst b. simpl in Hc.
    destruct f' as [|f1]; [discriminate|]. destruct y as [|b2 y]; [discriminate|].
    rewrite hrun_cons in Hc. simpl hstep in Hc. destruct (byte_eqb b2 LF) eqn:El; [|discriminate].
    apply byte_eqb_eq in El. subst b2. simpl in Hc. apply l1lws_back in Hc.
    exists w, [CR; LF], y. split; [reflexivity|split; [exact Hwv|split; [left; reflexivity|]]].
    rewrite trim_ws by exact Hws. eapply After_mono; [|exact Hc]. lia.
  - destruct (byte_eqb b LF) eqn:Elf.
    + apply byte_eqb_eq in Elf. subst b. simpl in Hc. apply l1lws_back in Hc.
      exists w, [LF], y. split; [reflexivity|split; [exact Hwv|split; [right; reflexivity|]]].
      rewrite trim_ws by exact Hws. eapply After_mono; [|exact Hc]. lia.
    + destruct (vb b) eqn:Ev; [|discriminate]. simpl in Hc.
      destruct (val_back tlr n [b] y f' s acc s' fs r Hc) as (m & e & z & -> & Hm & He & Ha).
      exists (w ++ b :: m), e, z. split; [rewrite <- !app_assoc; reflexivity|].
      split; [apply all_app; split; [exact Hwv|constructor; assumption]|split; [exact He|]].
      rewrite trim_lead by exact Hws. simpl rev in Ha.
      assert (Hbs : is_sp_htab b = false) by exact Hb.
      rewrite <- ctrim_trim; [|apply vb_nocrlf, Ev|exact Hbs|eapply all_impl; [exact vb_nocrlf|exact Hm]].
      eapply After_mono; [|exact Ha]. lia.
Qed.

Lemma first_back tlr x f s acc s' fs r : hrun tlr f HFirst s acc x = HDone s' fs r ->
  (exists e, eol_ok e /\ x = e ++ r /\ s' = s /\ fs = rev acc) \/
  (exists n v e z, x = (n ++ COLON :: v) ++ e ++ z /\ ne_all hap_tok n /\ all vb v /\ eol_ok e /\
     After tlr (pred f) (n, trim v) z s acc s' fs r).
Proof.
  intros H. destruct f as [|f]; [discriminate|]. cbn [pred]. destruct x as [|c y]; [discriminate|].
  rewrite hrun_cons in H. simpl hstep in H. unfold first_step in H.
  destruct (hap_crlf c) eqn:Ecl; simpl negb in H; cbv iota in H.
  - destruct (byte_eqb c CR) eqn:Ecr.
    + apply byte_eqb_eq in Ecr. subst c. simpl in H.
      destruct f as [|f]; [discriminate|]. destruct y as [|b y]; [discriminate|].
      rewrite hrun_cons in H. simpl hstep in H. destruct (byte_eqb b LF) eqn:El; [|discriminate].
      apply byte_eqb_eq in El. subst b. simpl in H. injection H as <- <- <-.
      left. exists [CR; LF]. split; [left; reflexivity|repeat split].
    + assert (c = LF) by (destruct c; vm_compute in Ecl, Ecr |- *; first [reflexivity | discriminate Ecl | discriminate Ecr]).
      subst c. simpl in H. injection H as <- <- <-. left. exists [LF]. split; [right; reflexivity|repeat split].
  - unfold name_step in H. destruct (hap_tok c) eqn:Et.
    + simpl in H.
      destruct (hloop_back tlr bytes HName hap_tok (fun a b => b :: a) name_exit nf_name y [c] f s acc s' fs r H)
        as (u & b & y2 & f' & Hf & -> & Hu & Hb & Hc). rewrite fold_cons_rev in Hc.
      unfold name_exit in Hc. destruct (byte_eqb b COLON) eqn:Eco; [|discriminate].
      apply byte_eqb_eq in Eco. subst b.
      replace (is_nil (rev u ++ [c])) with false in Hc by (destruct (rev u); reflexivity). simpl in Hc.
      destruct (l1sp_back tlr _ _ _ _ _ _ _ _ Hc) as (v & e & z & -> & Hv & He & Ha).
      right. exists (c :: u), v, e, z. split; [rewrite <- !app_assoc; reflexivity|].
      split; [split; [discriminate|constructor; assumption]|split; [exact Hv|split; [exact He|]]].
      rewrite rev_app_distr, rev_involutive in Ha. eapply After_mono; [|exact Ha]. lia.
    + destruct (byte_eqb c COLON); simpl in H; discriminate.
Qed.

Theorem hap_fields_back tlr f : forall x s acc s' fs r, hrun tlr f HFirst s acc x = HDone s' fs r ->
  exists fs0 out, XFields rfc_hdev hap_profile (hpos tlr) x fs0 r /\ index_all tlr s fs0 = Some (s', out) /\
    fs = rev acc ++ out.
Proof.
  induction f as [f IH] using lt_wf_ind. intros x s acc s' fs r H.
  destruct (first_back tlr x f s acc s' fs r H) as [(e & He & -> & -> & ->) | (n & v & e & z & -> & Hn & Hv & He & Ha)].
  - exists [], []. split; [apply XF_end; exact (pline_hap tlr [] e r (Forall_nil _) He)|].
    split; [reflexivity|rewrite app_nil_r; reflexivity].
  - destruct Ha as (c & y & f' & s1 & o & -> & Hc & Hf & Ei & Hr).
    assert (Hlt : S f' < f) by (destruct f; simpl in Hf; lia).
    destruct (IH (S f') Hlt _ _ _ _ _ _ Hr) as (fs0 & out & HX & Hi & ->).
    exists ((n, trim v) :: fs0), (o ++ out). split; [|split].
    + assert (Hk : name_kept rfc_hdev n = true) by reflexivity.
      assert (Hvt : vtrim rfc_hdev hap_profile (hpos tlr) v = trim v) by apply vtrim_hap.
      pose proof (XF_line rfc_hdev hap_profile (hpos tlr) ((n ++ COLON :: v) ++ e ++ c :: y) (c :: y) n v fs0 r) as HL.
      rewrite Hk, Hvt in HL. apply HL; [| |apply value_ok_hap; exact Hv|exact HX].
      * rewrite xline_rfc. apply pline_hap; [|exact He].
        apply fline_nocrlf; [exact (proj2 Hn)|exact Hv].
      * unfold name_ok, rfc_hdev; cbn. apply name_iff. exact Hn.
    + cbn [index_all]. rewrite Ei, Hi. reflexivity.
    + rewrite rev_app_distr, rev_involutive, app_assoc. reflexivity.
Qed.

(** ** Refinement of the field section *)

Lemma hap_unfold tlr : unfold_obs_fold hap_profile (hpos tlr) = false.
Proof. destruct tlr; reflexivity. Qed.

(** The HAProxy header (or trailer) machine accepts exactly the field
    sections of the RFC relation [Fields] under [hap_profile]; the fields it
    hands on are the RFC's fields folded through [index_all] (the per-field
    checks and rewrites of [h1_headers_to_hdr_list]). *)
Theorem hap_headers_refines tlr s x s' fs r first :
  hap_headers tlr s x = HDone s' fs r <->
  exists fs0, Fields hap_profile (hpos tlr) None first x fs0 r /\ index_all tlr s fs0 = Some (s', fs).
Proof.
  split.
  - intros H. destruct (hap_fields_back tlr _ x s [] s' fs r H) as (fs0 & out & HX & Hi & ->).
    exists fs0. split; [|exact Hi]. exact (xfields_fields _ _ _ _ _ HX None first [] eq_refl).
  - intros (fs0 & HF & Hi).
    destruct (fields_xfields _ _ _ _ _ _ _ (hap_unfold tlr) eq_refl (ltac:(destruct tlr; reflexivity)) HF) as (o & fs' & Ho & -> & HX).
    injection Ho as <-. unfold hap_headers.
    exact (hap_fields_fwd tlr x fs' r HX s s' fs [] (S (length x)) Hi (Nat.lt_succ_diag_r _)).
Qed.
