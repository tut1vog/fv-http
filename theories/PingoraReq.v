(** * Pingora 0.9.1: a request, from the first byte to the end of its body.

    [pg_req] composes, from Pingora 0.9.1 (tag 0.9.1, commit f86ffda5) and
    httparse 1.10.1 with Pingora's default build (feature [patched_http1]
    off, so [httparse::Request::parse] with the default [ParserConfig]):
    - the request head: [httparse::Request::parse] ([hp_req]): empty lines
      (CRLF or LF) skipped; a method token and one SP; a target of bytes
      0x21-0x7E and 0x80-0xFF that is valid UTF-8, and one SP; exactly
      "HTTP/1.0" or "HTTP/1.1"; CRLF or LF; field lines with a token name,
      the colon right after it, a value of HTAB, SP, 0x21-0x7E, 0x80-0xFF
      trimmed of SP/HTAB at both ends, CRLF or LF; at most 256 of them.
    - the retry in [HttpSession::read_request] (pingora-core
      src/protocols/http/v1/server.rs): on [Error::Token] or
      [Error::Version], [escape_illegal_request_line] percent-encodes the
      target and the head is parsed again ([pg_head], [esc_default]).
    - the checks after the head: [validate_request] (Host and authority,
      [validate_content_length], Transfer-Encoding in HTTP/1.0, chunked not
      last), and the 405 that pingora-proxy answers to CONNECT unless
      [allow_connect_method_proxying] is set ([pe_connect]).
    - the body: [init_body_reader]: chunked if the last coding of the last
      Transfer-Encoding line is "chunked" ([PingoraChunked.pg_chunked]),
      else Content-Length (the reconciled value of every line and list
      element), else none.  Content-Length is dropped when
      Transfer-Encoding is present.
    - keep-alive: [respect_keepalive] and [parse_connection_header]
      (common.rs): only the first Connection line is read.

    The model sees the whole input at once.  What it leaves out only makes
    Pingora reject more: the 1 MiB header-size limit (checked between
    reads, so whether it fires depends on how the bytes arrive), the
    parsing of the target into an [http::Uri] ([RequestHeader::build]),
    and the CONNECT-target and "ambiguous authority" checks of
    [validate_request_authority] (pingora-core
    src/protocols/http/authority.rs).

    Main results:
    - [pg_req_agree]: framing agreement.  For every escape function of the
      shape [EscOk] (which [esc_default] has, [esc_default_ok]) and with
      CONNECT refused (the default), when Pingora and a receiver with any
      profile both accept a request they read the same method and body,
      stop at the same byte, and, unless Pingora escaped the target, read
      the same target.
    - [pg_dev_*]: each deviation is used.  Pingora accepts and no profile
      does (or, for keep-alive, no profile may keep the connection).
    - [pg_connect_desync]: with [allow_connect_method_proxying] on,
      Pingora reads the content of a CONNECT request, which RFC 9110
      §9.3.6 says has none: every profile reads that content as the start
      of the next request. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Deviation Exec Main Mono Complete Ambiguity
  HapReqLine HapHeaders HapReq PingoraChunked.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** Byte classes of httparse *)

(** [is_method_token] and [TOKEN_MAP] are both tchar: [hap_tok]. *)
(** [URI_MAP]: 0x21-0x7E and 0x80-0xFF. *)
Definition hp_uri (b : byte) : bool := ((33 <=? bnat b) && (bnat b <=? 126)) || (128 <=? bnat b).
(** [HEADER_VALUE_MAP]: HTAB, 0x20-0x7E, 0x80-0xFF: HAProxy's [vb]. *)

(** [str::from_utf8]: well-formed UTF-8 (no overlong forms, no
    surrogates, at most U+10FFFF). *)
Definition rngb (lo hi : nat) (b : byte) : bool := (lo <=? bnat b) && (bnat b <=? hi).
Definition cont_b (b : byte) : bool := rngb 128 191 b.

Fixpoint utf8_ok_f (fuel : nat) (u : bytes) : bool :=
  match fuel with
  | 0 => is_nil u
  | S f =>
      match u with
      | [] => true
      | b :: u' =>
          if bnat b <? 128 then utf8_ok_f f u'
          else if rngb 194 223 b then
            match u' with c :: u2 => cont_b c && utf8_ok_f f u2 | [] => false end
          else if rngb 224 239 b then
            match u' with
            | c1 :: c2 :: u3 =>
                (if bnat b =? 224 then rngb 160 191 c1
                 else if bnat b =? 237 then rngb 128 159 c1 else cont_b c1)
                && cont_b c2 && utf8_ok_f f u3
            | _ => false
            end
          else if rngb 240 244 b then
            match u' with
            | c1 :: c2 :: c3 :: u4 =>
                (if bnat b =? 240 then rngb 144 191 c1
                 else if bnat b =? 244 then rngb 128 143 c1 else cont_b c1)
                && cont_b c2 && cont_b c3 && utf8_ok_f f u4
            | _ => false
            end
          else false
      end
  end.

Definition utf8_ok (u : bytes) : bool := utf8_ok_f (length u) u.

(** ** httparse::Request::parse *)

Inductive herr := ETok | EVer | EOther.

Inductive hres (A : Type) := HOk (a : A) (rest : bytes) | HPart | HFail (e : herr).
Arguments HOk {A}. Arguments HPart {A}. Arguments HFail {A}.

(** [skip_empty_lines] *)
Fixpoint hp_skip (x : bytes) : hres unit :=
  match x with
  | [] => HPart
  | b :: x' =>
      if byte_eqb b CR then
        match x' with
        | [] => HPart
        | c :: x'' => if byte_eqb c LF then hp_skip x'' else HFail EOther
        end
      else if byte_eqb b LF then hp_skip x'
      else HOk tt x
  end.

(** [parse_method] (the "GET " and "POST " fast paths give what
    [parse_token] gives) *)
Fixpoint hp_tok_run (acc : bytes) (x : bytes) : hres bytes :=
  match x with
  | [] => HPart
  | b :: x' =>
      if byte_eqb b SP then HOk (rev acc) x'
      else if hap_tok b then hp_tok_run (b :: acc) x'
      else HFail ETok
  end.

Definition hp_method (x : bytes) : hres bytes :=
  match x with
  | [] => HPart
  | b :: x' => if hap_tok b then hp_tok_run [b] x' else HFail ETok
  end.

(** [parse_uri] *)
Fixpoint hp_uri_run (acc : bytes) (x : bytes) : hres bytes :=
  match x with
  | [] => HPart
  | b :: x' =>
      if hp_uri b then hp_uri_run (b :: acc) x'
      else if byte_eqb b SP then
        if is_nil acc then HFail ETok
        else if utf8_ok (rev acc) then HOk (rev acc) x' else HFail ETok
      else HFail ETok
  end.

(** [parse_version]: eight bytes "HTTP/1.0" or "HTTP/1.1"; fewer bytes are
    checked against "HTTP/1." as far as they go. *)
Definition s_http1_ : bytes := s2b "HTTP/1.".

Fixpoint is_prefix (u v : bytes) : bool :=
  match u, v with
  | [], _ => true
  | a :: u', b :: v' => byte_eqb a b && is_prefix u' v'
  | _, [] => false
  end.

Definition hp_version (x : bytes) : hres bytes :=
  if 8 <=? length x then
    let v := firstn 8 x in
    if bytes_eqb v http10 || bytes_eqb v http11 then HOk v (skipn 8 x) else HFail EVer
  else if is_prefix x s_http1_ then HPart else HFail EVer.

(** [newline!] *)
Definition hp_nl (x : bytes) : hres unit :=
  match x with
  | [] => HPart
  | b :: x' =>
      if byte_eqb b CR then
        match x' with
        | [] => HPart
        | c :: y => if byte_eqb c LF then HOk tt y else HFail EOther
        end
      else if byte_eqb b LF then HOk tt x'
      else HFail EOther
  end.

(** Field name: token bytes up to the colon. *)
Fixpoint hp_name (acc : bytes) (x : bytes) : hres bytes :=
  match x with
  | [] => HPart
  | b :: x' =>
      if byte_eqb b COLON then HOk (rev acc) x'
      else if hap_tok b then hp_name (b :: acc) x'
      else HFail EOther
  end.

(** Field value: [vb] bytes up to CR LF or LF, trailing SP/HTAB trimmed. *)
Fixpoint hp_vrun (acc : bytes) (x : bytes) : hres bytes :=
  match x with
  | [] => HPart
  | b :: x' =>
      if vb b then hp_vrun (b :: acc) x'
      else if byte_eqb b CR then
        match x' with
        | [] => HPart
        | c :: y => if byte_eqb c LF then HOk (rtrim (rev acc)) y else HFail EOther
        end
      else if byte_eqb b LF then HOk (rtrim (rev acc)) x'
      else HFail EOther
  end.

Fixpoint hp_value (x : bytes) : hres bytes :=
  match x with
  | [] => HPart
  | b :: x' => if is_sp_htab b then hp_value x' else hp_vrun [] x
  end.

Definition max_headers : nat := 256.

Fixpoint hp_hdrs (fuel cnt : nat) (acc : list field) (x : bytes) : hres (list field) :=
  match fuel with
  | 0 => HPart
  | S f =>
      match x with
      | [] => HPart
      | b :: x' =>
          if byte_eqb b CR then
            match x' with
            | [] => HPart
            | c :: y => if byte_eqb c LF then HOk (rev acc) y else HFail EOther
            end
          else if byte_eqb b LF then HOk (rev acc) x'
          else if negb (hap_tok b) then HFail EOther
          else match hp_name [b] x' with
               | HOk n y =>
                   match hp_value y with
                   | HOk v z =>
                       if max_headers <=? cnt then HFail EOther   (* TooManyHeaders *)
                       else hp_hdrs f (S cnt) ((n, v) :: acc) z
                   | HPart => HPart
                   | HFail e => HFail e
                   end
               | HPart => HPart
               | HFail e => HFail e
               end
      end
  end.

Definition hp_headers (x : bytes) : hres (list field) := hp_hdrs (S (length x)) 0 [] x.

Definition hbind {A B} (r : hres A) (k : A -> bytes -> hres B) : hres B :=
  match r with HOk a y => k a y | HPart => HPart | HFail e => HFail e end.

Definition hp_req (x : bytes) : hres (bytes * bytes * bytes * list field) :=
  hbind (hp_skip x) (fun _ x0 =>
  hbind (hp_method x0) (fun m x1 =>
  hbind (hp_uri_run [] x1) (fun u x2 =>
  hbind (hp_version x2) (fun v x3 =>
  hbind (hp_nl x3) (fun _ x4 =>
  hbind (hp_headers x4) (fun fs x5 => HOk (m, u, v, fs) x5)))))).

(** ** The target escape: [escape_illegal_request_line]

    The regex [^\w+ (?P<uri>.+) HTTP/\d(?:\.\d)?] runs on the buffer.  [.]
    stops at LF, so the match stays on the first line; the greedy [.+]
    takes the longest target, that is, the last " HTTP/" followed by a
    digit on the line; the target must be valid UTF-8 for [.] to match it.
    [percent_encode] with [CONTROLS], SP, "<", ">" and DQUOTE encodes those bytes and
    every byte from 0x80.  No change: no retry.

    Two approximations, neither of which changes an outcome: [\w] and
    [\d] are Unicode classes in the regex; here [\w] is ASCII
    alphanumerics, "_" and every byte from 0x80, and [\d] is ASCII.  A
    method byte from 0x80 fails [hp_method] after the escape anyway. *)

Definition word_b (b : byte) : bool :=
  rngb 48 57 b || rngb 65 90 b || rngb 97 122 b || byte_eqb b x5f || (128 <=? bnat b).

Definition esc_b (b : byte) : bool :=
  (bnat b <? 32) || (bnat b =? 127) || byte_eqb b SP || byte_eqb b x3c || byte_eqb b x3e
  || byte_eqb b x22 || (128 <=? bnat b).

Definition hexd (n : nat) : byte :=
  match Byte.of_nat (if n <? 10 then 48 + n else 55 + n) with Some b => b | None => x30 end.

Definition pct (b : byte) : bytes :=
  if esc_b b then [x25; hexd (bnat b / 16); hexd (bnat b mod 16)] else [b].

Definition pct_encode (u : bytes) : bytes := flat_map pct u.

Definition s_sp_http : bytes := s2b " HTTP/".

(** Does the line continue with " HTTP/" and a digit at this point? *)
Definition http_at (l : bytes) : bool :=
  is_prefix s_sp_http l && match skipn 6 l with d :: _ => rngb 48 57 d | [] => false end.

(** The longest target: the last cut [k >= 1] of [l] where " HTTP/" and a
    digit follow and the target is valid UTF-8. *)
Fixpoint last_cut (k : nat) (l : bytes) : option nat :=
  match k with
  | 0 => None
  | S k' =>
      if http_at (skipn k l) && utf8_ok (firstn k l) then Some k else last_cut k' l
  end.

Definition esc_default (x : bytes) : option bytes :=
  let (w, r) := span word_b x in
  if is_nil w then None else
  match r with
  | b :: r' =>
      if negb (byte_eqb b SP) then None else
      let l := match split_lf r' with Some (l, _) => l | None => r' end in
      match last_cut (length l) l with
      | None => None
      | Some k =>
          let u := firstn k r' in
          let u' := pct_encode u in
          if bytes_eqb u u' then None
          else Some (w ++ SP :: u' ++ skipn k r')
      end
  | [] => None
  end.

(** The read loop: parse; on [Token] or [Version], escape and parse again,
    until the escape changes nothing.  The flag says whether an escape
    took place. *)
Fixpoint pg_head (fuel : nat) (esc : bytes -> option bytes) (x : bytes)
  : hres (bytes * bytes * bytes * list field * bool) :=
  match hp_req x with
  | HOk (m, u, v, fs) y => HOk (m, u, v, fs, false) y
  | HPart => HPart
  | HFail EOther => HFail EOther
  | HFail e =>
      match fuel with
      | 0 => HFail e
      | S f =>
          match esc x with
          | None => HFail e
          | Some x' =>
              match pg_head f esc x' with
              | HOk (m, u, v, fs, _) y => HOk (m, u, v, fs, true) y
              | o => o
              end
          end
      end
  end.

(** ** After the head *)

Definition s_GET : bytes := s2b "GET".
Definition s_CONNECT_ : bytes := s2b "CONNECT".

Definition has_byte (c : byte) (u : bytes) : bool := existsb (fun b => byte_eqb b c) u.

(** [validate_request_authority_fields] and the absolute-form branch of
    [validate_request_authority]: at most one Host line, no "@" in it, and
    an http(s) absolute-form target whose authority has no "@" and equals
    Host when there is one. *)
Definition authority_ok (m u : bytes) (fs : list field) : bool :=
  let hs := field_values s_host fs in
  (length hs <=? 1) && negb (existsb (has_byte x40) hs) &&
  (bytes_eqb m s_CONNECT_ ||
   match target_authority u with
   | None => true
   | Some a => negb (has_byte x40 a) && match hs with [h] => bytes_eqb h a | _ => true end
   end).

(** [is_chunked_encoding_from_headers]: the last Transfer-Encoding line,
    the text after its last comma, trimmed, is "chunked" in any case. *)
Fixpoint after_last_comma (u : bytes) : bytes :=
  match u with
  | [] => []
  | b :: u' => if has_byte COMMA u' then after_last_comma u' else if byte_eqb b COMMA then u' else u
  end.

Definition te_chunked (tes : list bytes) : bool :=
  match rev tes with
  | t :: _ => bytes_eqb (lower (trim (after_last_comma t))) s_chunked
  | [] => false
  end.

(** [content_length_parse_all]: every line visible ASCII (or HTAB), every
    comma-separated element, trimmed, all digits ([from_digits], which
    fails on u64 overflow), all equal. *)
Definition vis_ascii (b : byte) : bool := byte_eqb b HTAB || ((32 <=? bnat b) && (bnat b <? 127)).
Definition is_dig (b : byte) : bool := rngb 48 57 b.

Definition u64_max : N := 18446744073709551615%N.

Fixpoint from_digits_acc (acc : N) (u : bytes) : option N :=
  match u with
  | [] => Some acc
  | b :: u' =>
      if is_dig b then
        let a := (acc * 10 + N.of_nat (bnat b - 48))%N in
        if (u64_max <? a)%N then None else from_digits_acc a u'
      else None
  end.

Definition from_digits (u : bytes) : option N :=
  match u with [] => None | _ => from_digits_acc 0 u end.

Inductive clres := CLNone | CLBad | CLOk (n : N).

Fixpoint cl_all (prev : option N) (es : list bytes) : option (option N) :=
  match es with
  | [] => Some prev
  | e :: es' =>
      match from_digits e with
      | None => None
      | Some n =>
          match prev with
          | Some p => if (p =? n)%N then cl_all prev es' else None
          | None => cl_all (Some n) es'
          end
      end
  end.

Definition cl_parse (vals : list bytes) : clres :=
  match vals with
  | [] => CLNone
  | _ =>
      if forallb (forallb vis_ascii) vals then
        match cl_all None (cl_elems vals) with
        | Some (Some n) => CLOk n
        | _ => CLBad
        end
      else CLBad
  end.

(** [parse_connection_header] on the first Connection line, then
    [respect_keepalive]: [Some true] keep-alive, [Some false] close. *)
Definition s_keep_alive_ : bytes := s_keep_alive.
Definition s_close_ : bytes := s_close.

Definition conn_close_token (v : bytes) : bool :=
  existsb (fun t => bytes_eqb (lower t) s_close) (filter (fun t => negb (is_nil t)) (map trim (split_on COMMA v))).

Definition conn_keepalive (v : bytes) : option bool :=
  if bytes_eqb (lower v) s_close then Some false
  else if bytes_eqb (lower v) s_keep_alive then Some true
  else if conn_close_token v && utf8_ok v then Some false
  else None.

Definition keepalive (v : bytes) (fs : list field) : bool :=
  match match field_values s_connection fs with c :: _ => conn_keepalive c | [] => None end with
  | Some k => k
  | None => bytes_eqb v http11
  end.

Record PgEnv := mkPgEnv { pe_esc : bytes -> option bytes; pe_connect : bool }.

(** The default: the escape above, CONNECT refused. *)
Definition pg_default : PgEnv := mkPgEnv esc_default false.

Inductive preq :=
| PAccept (m u v : bytes) (fs : list field) (body rest : bytes) (close escaped : bool)
| PReject
| PNeedMore.

Definition pg_req (env : PgEnv) (x : bytes) : preq :=
  match pg_head 4 (pe_esc env) x with
  | HPart => PNeedMore
  | HFail _ => PReject
  | HOk (m, u, v, fs, escd) x1 =>
      let tes := field_values s_transfer_encoding fs in
      let cls := field_values s_content_length fs in
      let both := negb (is_nil_list tes) && negb (is_nil_list cls) in
      let close := both || negb (keepalive v fs) in
      if negb (authority_ok m u fs) then PReject
      else if negb (is_nil_list tes) then
        if bytes_eqb v http10 then PReject
        else if negb (te_chunked tes) then PReject
        else if bytes_eqb m s_CONNECT_ && negb (pe_connect env) then PReject
        else match pg_chunked x1 with
             | PDone b r => PAccept m u v fs b r close escd
             | PErr => PReject
             | PMore => PNeedMore
             end
      else match cl_parse cls with
           | CLBad => PReject
           | CLNone =>
               if bytes_eqb m s_CONNECT_ && negb (pe_connect env) then PReject
               else PAccept m u v fs [] x1 close escd
           | CLOk n =>
               if bytes_eqb m s_CONNECT_ && negb (pe_connect env) then PReject
               else let k := N.to_nat n in
                    if length x1 <? k then PNeedMore
                    else PAccept m u v fs (firstn k x1) (skipn k x1) close escd
           end
  end.

(** *** Smoke tests *)

Definition req_of (ls : list String.string) (body : bytes) : bytes :=
  flat_map (fun l => s2b l ++ crlf) ls ++ crlf ++ body.

Example pg_smoke_get :
  pg_req pg_default (req_of ["GET / HTTP/1.1"; "Host: a"] []) =
  PAccept (s2b "GET") (s2b "/") http11 [(s2b "Host", s2b "a")] [] [] false false.
Proof. vm_compute. reflexivity. Qed.

Example pg_smoke_cl :
  pg_req pg_default (req_of ["POST / HTTP/1.1"; "Host: a"; "Content-Length: 2, 2"] (s2b "hiGET")) =
  PAccept (s2b "POST") (s2b "/") http11 [(s2b "Host", s2b "a"); (s2b "Content-Length", s2b "2, 2")]
    (s2b "hi") (s2b "GET") false false.
Proof. vm_compute. reflexivity. Qed.

Example pg_smoke_escape :
  pg_req pg_default (req_of ["GET /a b HTTP/1.1"; "Host: a"] []) =
  PAccept (s2b "GET") (s2b "/a%20b") http11 [(s2b "Host", s2b "a")] [] [] false true.
Proof. vm_compute. reflexivity. Qed.

Example pg_smoke_te10 :
  pg_req pg_default (req_of ["POST / HTTP/1.0"; "Transfer-Encoding: chunked"] (s2b "0" ++ crlf ++ crlf)) = PReject.
Proof. vm_compute. reflexivity. Qed.

Example pg_smoke_teclose :
  pg_req pg_default (req_of ["POST / HTTP/1.1"; "Host: a"; "Content-Length: 3"; "Transfer-Encoding: chunked"]
                       (s2b "0" ++ crlf ++ crlf)) =
  PAccept (s2b "POST") (s2b "/") http11
    [(s2b "Host", s2b "a"); (s2b "Content-Length", s2b "3"); (s2b "Transfer-Encoding", s2b "chunked")]
    [] [] true false.
Proof. vm_compute. reflexivity. Qed.

Example pg_smoke_connect :
  pg_req pg_default (req_of ["CONNECT a:1 HTTP/1.1"; "Host: a:1"] []) = PReject.
Proof. vm_compute. reflexivity. Qed.

(** ** What httparse accepts *)

Lemma beq_t a b : byte_eqb a b = true -> a = b.
Proof. apply byte_eqb_eq. Qed.

Lemma eol_crlf : eol_ok [CR; LF]. Proof. left. reflexivity. Qed.
Lemma eol_lf : eol_ok [LF]. Proof. right. reflexivity. Qed.

Lemma hp_skip_ok : forall n x y, length x < n -> hp_skip x = HOk tt y ->
  exists lead, x = lead ++ y /\ Lead lead.
Proof.
  induction n as [|n IH]; intros x y Hl H; [lia|].
  destruct x as [|b x']; [discriminate|]. cbn [hp_skip] in H.
  destruct (byte_eqb b CR) eqn:Ec.
  - apply beq_t in Ec. subst b. destruct x' as [|c x'']; [discriminate|].
    destruct (byte_eqb c LF) eqn:El; [|discriminate]. apply beq_t in El. subst c.
    destruct (IH x'' y ltac:(simpl in Hl; lia) H) as (lead & -> & Hld).
    exists ([CR; LF] ++ lead). split; [reflexivity|]. apply Lead_cons; [exact eol_crlf|exact Hld].
  - destruct (byte_eqb b LF) eqn:El.
    + apply beq_t in El. subst b.
      destruct (IH x' y ltac:(simpl in Hl; lia) H) as (lead & -> & Hld).
      exists ([LF] ++ lead). split; [reflexivity|]. apply Lead_cons; [exact eol_lf|exact Hld].
    + injection H as <-. exists []. split; [reflexivity|constructor].
Qed.

Lemma hp_tok_run_ok : forall x acc m y, hp_tok_run acc x = HOk m y ->
  exists t, x = t ++ SP :: y /\ all hap_tok t /\ m = rev acc ++ t.
Proof.
  induction x as [|b x IH]; intros acc m y H; [discriminate|]. cbn [hp_tok_run] in H.
  destruct (byte_eqb b SP) eqn:Es.
  - apply beq_t in Es. subst b. injection H as <- <-. exists []. rewrite app_nil_r. split; [reflexivity|split; [constructor|reflexivity]].
  - destruct (hap_tok b) eqn:Et; [|discriminate].
    destruct (IH _ _ _ H) as (t & -> & Ht & ->). exists (b :: t). split; [reflexivity|split].
    + constructor; assumption.
    + simpl. rewrite <- app_assoc. reflexivity.
Qed.

Lemma hp_method_ok x m y : hp_method x = HOk m y -> x = m ++ SP :: y /\ ne_all hap_tok m.
Proof.
  destruct x as [|b x]; intros H; [discriminate|]. cbn [hp_method] in H.
  destruct (hap_tok b) eqn:Et; [|discriminate].
  destruct (hp_tok_run_ok _ _ _ _ H) as (t & -> & Ht & ->). simpl.
  split; [reflexivity|split; [discriminate|constructor; assumption]].
Qed.

Lemma hp_uri_run_ok : forall x acc u y, hp_uri_run acc x = HOk u y ->
  exists t, x = t ++ SP :: y /\ all hp_uri t /\ u = rev acc ++ t /\ u <> [].
Proof.
  induction x as [|b x IH]; intros acc u y H; [discriminate|]. cbn [hp_uri_run] in H.
  destruct (hp_uri b) eqn:Eu.
  - destruct (IH _ _ _ H) as (t & -> & Ht & -> & Hne). exists (b :: t). split; [reflexivity|split].
    + constructor; assumption.
    + split; [simpl; rewrite <- app_assoc; reflexivity|]. exact Hne.
  - destruct (byte_eqb b SP) eqn:Es; [|discriminate]. apply beq_t in Es. subst b.
    destruct (is_nil acc) eqn:En; [discriminate|].
    destruct (utf8_ok (rev acc)); [|discriminate]. injection H as <- <-.
    exists []. rewrite app_nil_r. split; [reflexivity|split; [constructor|split; [reflexivity|]]].
    destruct acc; [discriminate|]. simpl. intros E. apply app_eq_nil in E as [_ E]. discriminate.
Qed.

Lemma hp_version_ok x v y : hp_version x = HOk v y -> x = v ++ y /\ (v = http10 \/ v = http11).
Proof.
  unfold hp_version. intros H.
  destruct (8 <=? length x); [|destruct (is_prefix x s_http1_); discriminate].
  destruct (bytes_eqb (firstn 8 x) http10) eqn:E1.
  - injection H as <- <-. split; [exact (eq_sym (firstn_skipn 8 x))|left; apply bytes_eqb_eq; exact E1].
  - destruct (bytes_eqb (firstn 8 x) http11) eqn:E2; [|discriminate].
    injection H as <- <-. split; [exact (eq_sym (firstn_skipn 8 x))|right; apply bytes_eqb_eq; exact E2].
Qed.

Lemma hp_nl_ok x y : hp_nl x = HOk tt y -> exists e, eol_ok e /\ x = e ++ y.
Proof.
  destruct x as [|b x]; intros H; [discriminate|]. cbn [hp_nl] in H.
  destruct (byte_eqb b CR) eqn:Ec.
  - apply beq_t in Ec. subst b. destruct x as [|c x]; [discriminate|].
    destruct (byte_eqb c LF) eqn:El; [|discriminate]. apply beq_t in El. subst c.
    injection H as <-. exists [CR; LF]. split; [exact eol_crlf|reflexivity].
  - destruct (byte_eqb b LF) eqn:El; [|discriminate]. apply beq_t in El. subst b.
    injection H as <-. exists [LF]. split; [exact eol_lf|reflexivity].
Qed.

Lemma hp_name_ok : forall x acc n y, hp_name acc x = HOk n y ->
  exists t, x = t ++ COLON :: y /\ all hap_tok t /\ n = rev acc ++ t.
Proof.
  induction x as [|b x IH]; intros acc n y H; [discriminate|]. cbn [hp_name] in H.
  destruct (byte_eqb b COLON) eqn:Es.
  - apply beq_t in Es. subst b. injection H as <- <-. exists []. rewrite app_nil_r. split; [reflexivity|split; [constructor|reflexivity]].
  - destruct (hap_tok b) eqn:Et; [|discriminate].
    destruct (IH _ _ _ H) as (t & -> & Ht & ->). exists (b :: t). split; [reflexivity|split].
    + constructor; assumption.
    + simpl. rewrite <- app_assoc. reflexivity.
Qed.

Lemma hp_vrun_ok : forall x acc v y, hp_vrun acc x = HOk v y ->
  exists t e, x = t ++ e ++ y /\ all vb t /\ eol_ok e /\ v = rtrim (rev acc ++ t).
Proof.
  induction x as [|b x IH]; intros acc v y H; [discriminate|]. cbn [hp_vrun] in H.
  destruct (vb b) eqn:Ev.
  - destruct (IH _ _ _ H) as (t & e & -> & Ht & He & ->). exists (b :: t), e. split; [reflexivity|split].
    + constructor; assumption.
    + split; [exact He|]. simpl. rewrite <- app_assoc. reflexivity.
  - destruct (byte_eqb b CR) eqn:Ec.
    + apply beq_t in Ec. subst b. destruct x as [|c x]; [discriminate|].
      destruct (byte_eqb c LF) eqn:El; [|discriminate]. apply beq_t in El. subst c.
      injection H as <- <-. exists [], [CR; LF]. rewrite app_nil_r. split; [reflexivity|split; [constructor|split; [exact eol_crlf|reflexivity]]].
    + destruct (byte_eqb b LF) eqn:El; [|discriminate]. apply beq_t in El. subst b.
      injection H as <- <-. exists [], [LF]. rewrite app_nil_r. split; [reflexivity|split; [constructor|split; [exact eol_lf|reflexivity]]].
Qed.

Lemma spht_vb b : is_sp_htab b = true -> vb b = true.
Proof. destruct b; vm_compute; intros H; first [reflexivity | discriminate H]. Qed.

Lemma ltrim_ws_app w t : Forall (fun b => is_sp_htab b = true) w ->
  (t = [] \/ exists b t', t = b :: t' /\ is_sp_htab b = false) -> ltrim (w ++ t) = t.
Proof.
  intros Hw Ht. induction Hw as [|b w Hb _ IH].
  - destruct Ht as [->|(b & t' & -> & Hb)]; [reflexivity|]. simpl. rewrite Hb. reflexivity.
  - simpl. rewrite Hb. exact IH.
Qed.

Lemma hp_value_ok : forall x v y, hp_value x = HOk v y ->
  exists r e, x = r ++ e ++ y /\ all vb r /\ eol_ok e /\ v = trim r.
Proof.
  induction x as [|b x IH]; intros v y H; [discriminate|]. cbn [hp_value] in H.
  destruct (is_sp_htab b) eqn:Ew.
  - destruct (IH _ _ H) as (r & e & -> & Hr & He & ->). exists (b :: r), e. split; [reflexivity|split].
    + constructor; [apply spht_vb; exact Ew|exact Hr].
    + split; [exact He|]. unfold trim. simpl. rewrite Ew. reflexivity.
  - destruct (hp_vrun_ok _ _ _ _ H) as (t & e & Ex & Ht & He & ->). exists t, e.
    split; [exact Ex|split; [exact Ht|split; [exact He|]]].
    simpl. unfold trim. f_equal. symmetry. apply (ltrim_ws_app [] t (Forall_nil _)).
    destruct t as [|c t']; [left; reflexivity|right]. exists c, t'. split; [reflexivity|].
    injection Ex as <- _. exact Ew.
Qed.

Lemma xf_line_hp x n r z fs y :
  pline hap_profile PFields x = LOk (n ++ COLON :: r) z -> ne_all hap_tok n -> all vb r ->
  XFields rfc_hdev hap_profile PFields z fs y -> XFields rfc_hdev hap_profile PFields x ((n, trim r) :: fs) y.
Proof.
  intros E Hn Hr HX.
  exact (XF_line rfc_hdev hap_profile PFields x z n r fs y E (proj2 (name_iff n) Hn) (proj2 (value_ok_hap false r) Hr) HX).
Qed.

Lemma pline_hpf c e y : all nocrlf c -> eol_ok e -> pline hap_profile PFields (c ++ e ++ y) = LOk c y.
Proof. exact (pline_hap false c e y). Qed.

Lemma hp_hdrs_ok : forall f cnt acc x fs y, hp_hdrs f cnt acc x = HOk fs y ->
  exists fs', fs = rev acc ++ fs' /\ XFields rfc_hdev hap_profile PFields x fs' y.
Proof.
  induction f as [|f IH]; intros cnt acc x fs y H; [discriminate|].
  destruct x as [|b x']; [discriminate|]. cbn [hp_hdrs] in H.
  destruct (byte_eqb b CR) eqn:Ec.
  - apply beq_t in Ec. subst b. destruct x' as [|c x'']; [discriminate|].
    destruct (byte_eqb c LF) eqn:El; [|discriminate]. apply beq_t in El. subst c.
    injection H as <- <-. exists []. rewrite app_nil_r. split; [reflexivity|].
    apply XF_end. exact (pline_hpf [] [CR; LF] x'' (Forall_nil _) eol_crlf).
  - destruct (byte_eqb b LF) eqn:El.
    + apply beq_t in El. subst b. injection H as <- <-. exists []. rewrite app_nil_r. split; [reflexivity|].
      apply XF_end. exact (pline_hpf [] [LF] x' (Forall_nil _) eol_lf).
    + destruct (hap_tok b) eqn:Et; [|discriminate]. cbn [negb] in H.
      destruct (hp_name [b] x') as [n y1| |] eqn:En; try discriminate.
      destruct (hp_value y1) as [v z| |] eqn:Ev; try discriminate.
      destruct (max_headers <=? cnt); [discriminate|].
      destruct (IH _ _ _ _ _ H) as (fs'' & -> & HX).
      destruct (hp_name_ok _ _ _ _ En) as (t & -> & Ht & ->).
      destruct (hp_value_ok _ _ _ Ev) as (r & e & -> & Hr & He & ->).
      exists ((rev [b] ++ t, trim r) :: fs''). split; [simpl; rewrite <- app_assoc; reflexivity|].
      apply xf_line_hp with (z := z).
      * replace (b :: t ++ COLON :: r ++ e ++ z) with ((rev [b] ++ t ++ COLON :: r) ++ e ++ z)
          by (simpl; rewrite <- !app_assoc; reflexivity).
        replace (rev [b] ++ t ++ COLON :: r) with ((rev [b] ++ t) ++ COLON :: r) by (rewrite <- app_assoc; reflexivity).
        apply pline_hpf; [|exact He]. apply fline_nocrlf; [constructor; assumption|exact Hr].
      * split; [discriminate|constructor; assumption].
      * exact Hr.
      * exact HX.
Qed.

Definition PgRL (x : bytes) (m u v x4 : bytes) : Prop :=
  exists lead eol, x = lead ++ m ++ SP :: u ++ SP :: v ++ eol ++ x4 /\ Lead lead /\
    ne_all hap_tok m /\ ne_all hp_uri u /\ (v = http10 \/ v = http11) /\ eol_ok eol.

Lemma hp_req_ok x m u v fs y : hp_req x = HOk (m, u, v, fs) y ->
  exists x4, PgRL x m u v x4 /\ XFields rfc_hdev hap_profile PFields x4 fs y.
Proof.
  unfold hp_req, hbind. intros H.
  destruct (hp_skip x) as [[] x0| |] eqn:E0; try discriminate.
  destruct (hp_method x0) as [m0 x1| |] eqn:E1; try discriminate.
  destruct (hp_uri_run [] x1) as [u0 x2| |] eqn:E2; try discriminate.
  destruct (hp_version x2) as [v0 x3| |] eqn:E3; try discriminate.
  destruct (hp_nl x3) as [[] x4| |] eqn:E4; try discriminate.
  destruct (hp_headers x4) as [fs0 x5| |] eqn:E5; try discriminate.
  injection H as <- <- <- <- <-.
  destruct (hp_skip_ok (S (length x)) x x0 (Nat.lt_succ_diag_r _) E0) as (lead & -> & Hld).
  destruct (hp_method_ok _ _ _ E1) as (-> & Hm).
  destruct (hp_uri_run_ok _ _ _ _ E2) as (t & -> & Ht & Eu & Hne). simpl in Eu. subst u0.
  destruct (hp_version_ok _ _ _ E3) as (-> & Hv).
  destruct (hp_nl_ok _ _ E4) as (e & He & ->).
  destruct (hp_hdrs_ok _ _ _ _ _ _ E5) as (fs' & Efs & HX). simpl in Efs. subst fs0.
  exists x4. split; [|exact HX].
  exists lead, e. split; [reflexivity|]. simpl in Hne.
  split; [exact Hld|split; [exact Hm|split; [split; [exact Hne|exact Ht]|split; [exact Hv|exact He]]]].
Qed.

(** *** The request line in RFC terms *)

Lemma tok_nocrlf' b : hap_tok b = true -> nocrlf b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma uri_nocrlf' b : hp_uri b = true -> nocrlf b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma tok_nlws b : hap_tok b = true -> not_lws b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma uri_nlws b : hp_uri b = true -> not_lws b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma tok_tchar b : hap_tok b = true -> matchb tchar [b] = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma ver_all v : v = http10 \/ v = http11 -> all nocrlf v /\ all not_lws v /\ v <> [].
Proof. intros [-> | ->]; vm_compute; repeat split; repeat constructor; discriminate. Qed.

Lemma pg_line_nocrlf m u v : all hap_tok m -> all hp_uri u -> (v = http10 \/ v = http11) ->
  all nocrlf (m ++ SP :: u ++ SP :: v).
Proof.
  intros Hm Hu Hv. apply all_app. split; [eapply all_impl; [exact tok_nocrlf'|exact Hm]|].
  constructor; [reflexivity|]. apply all_app. split; [eapply all_impl; [exact uri_nocrlf'|exact Hu]|].
  constructor; [reflexivity|]. exact (proj1 (ver_all v Hv)).
Qed.

Lemma pg_rl_exec m u v : ne_all hap_tok m -> ne_all hp_uri u -> (v = http10 \/ v = http11) ->
  reqline_exec lenient (m ++ SP :: u ++ SP :: v) =
  if matchb request_target u && matchb HTTP_version v then Some (m, u, version_of v) else None.
Proof.
  intros Hm Hu Hv. unfold reqline_exec.
  destruct (ne_cons _ _ Hm) as (bm & m' & Em & Hbm & _).
  destruct (ne_cons _ _ Hu) as (bu & u' & Eu & Hbu & _).
  destruct (ver_all v Hv) as (_ & Hvl & Hvne).
  rewrite (span_stop is_lenient_ws (m ++ SP :: u ++ SP :: v)) by (rewrite Em; simpl; apply nlws_not, tok_nlws, Hbm).
  rewrite (span_app not_lws m (SP :: u ++ SP :: v)) by
    ((eapply all_impl; [exact tok_nlws|exact (proj2 Hm)]) || reflexivity).
  change (SP :: u ++ SP :: v) with ([SP] ++ u ++ SP :: v).
  rewrite (span_app is_lenient_ws [SP] (u ++ SP :: v)) by
    ((repeat constructor) || (rewrite Eu; simpl; apply nlws_not, uri_nlws, Hbu)).
  rewrite (span_app not_lws u (SP :: v)) by
    ((eapply all_impl; [exact uri_nlws|exact (proj2 Hu)]) || reflexivity).
  change (SP :: v) with ([SP] ++ v).
  rewrite (span_app is_lenient_ws [SP] v) by
    ((repeat constructor) || (destruct Hv as [-> | ->]; reflexivity)).
  rewrite (span_all not_lws v) by exact Hvl.
  simpl.
  assert (Mm : matchb method_r m = true) by (apply matchb_spec, plus_of; [exact (proj1 Hm)|];
    eapply Forall_impl; [|exact (proj2 Hm)]; intros b Hb; apply tok_tchar, Hb).
  rewrite Mm. simpl.
  destruct (matchb request_target u), (matchb HTTP_version v); reflexivity.
Qed.

Theorem pg_rl_agree p x m u v x4 rl fs x2 :
  PgRL x m u v x4 -> Head p x rl fs x2 ->
  rl = (m, u, version_of v) /\ matches request_target u /\ Fields p PFields None true x4 fs x2.
Proof.
  intros (lead & eol & -> & Hld & Hm & Hu & Hv & He).
  assert (Hc : all nocrlf (m ++ SP :: u ++ SP :: v)) by (apply pg_line_nocrlf; [exact (proj2 Hm)|exact (proj2 Hu)|exact Hv]).
  revert rl fs x2. induction Hld as [|e l Hel _ IH]; intros rl fs x2 H; simpl in H.
  - assert (Ex : m ++ SP :: u ++ SP :: v ++ eol ++ x4 = (m ++ SP :: u ++ SP :: v) ++ eol ++ x4)
      by (rewrite <- !app_assoc; cbn [app]; rewrite <- !app_assoc; reflexivity).
    rewrite Ex in H.
    inversion H as [x0 x1' rl0 fs0 x0' _ E0 _ | x0 c x1' rl0 fs0 x0' E0 Hr HF]; subst.
    + destruct (pline_line p _ eol x4 Hc He) as [E1|E1]; rewrite E1 in E0; [injection E0 as E0 _|discriminate].
      destruct m; [destruct Hm; congruence|discriminate].
    + destruct (pline_line p _ eol x4 Hc He) as [E1|E1]; rewrite E1 in E0; [|discriminate].
      injection E0 as <- <-.
      apply (ReqLine_mono p lenient (profile_le_lenient p)) in Hr.
      apply reqline_exec_complete in Hr. rewrite pg_rl_exec in Hr by assumption.
      destruct (matchb request_target u) eqn:Mt; [|discriminate].
      destruct (matchb HTTP_version v) eqn:Mv; [|discriminate].
      injection Hr as <-. apply matchb_spec in Mt. auto.
  - rewrite <- app_assoc in H.
    inversion H as [x0 x1' rl0 fs0 x0' _ E0 Hh | x0 c x1' rl0 fs0 x0' E0 Hr HF]; subst.
    + match type of E0 with pline _ _ (e ++ ?y) = _ => destruct (pline_eol p e y Hel) as [E1|E1] end;
        rewrite E1 in E0; [|discriminate].
      injection E0 as <-. exact (IH _ _ _ Hh).
    + match type of E0 with pline _ _ (e ++ ?y) = _ => destruct (pline_eol p e y Hel) as [E1|E1] end;
        rewrite E1 in E0; [|discriminate].
      injection E0 as <- _. exfalso. exact (ReqLine_nonempty p _ _ Hr eq_refl).
Qed.

(** *** The escape *)

(** A byte that can start and fill the method word of an escaped line:
    not SP, CR, LF, and not request-line whitespace. *)
Definition wordish (b : byte) : bool := negb (byte_eqb b SP) && nocrlf b && not_lws b.

(** What the framing argument needs from an escape: it rewrites only the
    first line, after a first word that it keeps, or it produces a buffer
    with no line end at all. *)
Definition EscOk (esc : bytes -> option bytes) : Prop :=
  forall x x', esc x = Some x' ->
    (exists w r1 r1' t, x = w ++ SP :: r1 ++ LF :: t /\ x' = w ++ SP :: r1' ++ LF :: t /\
       ne_all wordish w /\ ~ In LF r1 /\ ~ In LF r1') \/ ~ In LF x'.

Lemma run_split (P : byte -> bool) : forall a s1 r1 c s2 r2,
  all P a -> all P c -> P s1 = false -> P s2 = false -> a ++ s1 :: r1 = c ++ s2 :: r2 ->
  a = c /\ s1 = s2 /\ r1 = r2.
Proof.
  induction a as [|b a IH]; intros s1 r1 c s2 r2 Ha Hc H1 H2 E.
  - destruct c as [|d c]; simpl in E.
    + injection E as -> ->. auto.
    + injection E as -> _. inversion Hc; subst. congruence.
  - destruct c as [|d c]; simpl in E.
    + injection E as -> _. inversion Ha; subst. congruence.
    + injection E as -> E. inversion Ha; inversion Hc; subst.
      destruct (IH _ _ _ _ _ H4 H8 H1 H2 E) as (-> & -> & ->). auto.
Qed.

Definition nolf (b : byte) : bool := negb (byte_eqb b LF).

Lemma nolf_all u : ~ In LF u -> all nolf u.
Proof.
  induction u as [|b u IH]; intros H; constructor.
  - unfold nolf. rewrite (beq_false b LF); [reflexivity|]. intros ->. apply H. left. reflexivity.
  - apply IH. intros Hi. apply H. right. exact Hi.
Qed.

Lemma lf_split r1 t1 r2 t2 : ~ In LF r1 -> ~ In LF r2 -> r1 ++ LF :: t1 = r2 ++ LF :: t2 -> r1 = r2 /\ t1 = t2.
Proof.
  intros H1 H2 E. destruct (run_split nolf _ LF _ _ LF _ (nolf_all _ H1) (nolf_all _ H2) eq_refl eq_refl E) as (-> & _ & ->). auto.
Qed.

Lemma wordish_nolf b : wordish b = true -> nolf b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma wordish_sp b : wordish b = true -> byte_eqb b SP = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma tok_wordish b : hap_tok b = true -> wordish b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Definition nosp (b : byte) : bool := negb (byte_eqb b SP).

Lemma word_split w1 r1 w2 r2 : all wordish w1 -> all wordish w2 ->
  w1 ++ SP :: r1 = w2 ++ SP :: r2 -> w1 = w2 /\ r1 = r2.
Proof.
  intros H1 H2 E.
  destruct (run_split nosp _ SP _ _ SP _ (all_impl _ _ _ (fun b H => f_equal negb (wordish_sp b H)) H1)
              (all_impl _ _ _ (fun b H => f_equal negb (wordish_sp b H)) H2) (eq_refl : nosp SP = false) (eq_refl : nosp SP = false) E) as (-> & _ & ->).
  auto.
Qed.

Lemma all_nolf u : all nolf u -> ~ In LF u.
Proof.
  induction 1 as [|b u Hb _ IH]; [intros []|]. intros [->|Hi]; [discriminate Hb|exact (IH Hi)].
Qed.

Lemma nocrlf_nolf b : nocrlf b = true -> nolf b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma hp_req_lf x a y : hp_req x = HOk a y -> In LF x.
Proof.
  destruct a as [[[m u] v] fs]. intros H. destruct (hp_req_ok _ _ _ _ _ _ H) as (x4 & (lead & eol & -> & _ & _ & _ & _ & He) & _).
  apply in_app_iff. right. apply in_app_iff. right. right. apply in_app_iff. right. right. apply in_app_iff. right.
  apply in_app_iff. left. destruct He as [-> | ->]; [right; left|left]; reflexivity.
Qed.

Definition HeadRes (x : bytes) (m u v : bytes) (fs : list field) (escd : bool) (y : bytes) : Prop :=
  (escd = false /\ hp_req x = HOk (m, u, v, fs) y) \/
  (escd = true /\ exists w r1 r1' t, x = w ++ SP :: r1 ++ LF :: t /\ ne_all wordish w /\
     ~ In LF r1 /\ ~ In LF r1' /\ hp_req (w ++ SP :: r1' ++ LF :: t) = HOk (m, u, v, fs) y).

Lemma head_step esc (Hesc : EscOk esc) x x' m u v fs e1 y :
  esc x = Some x' -> HeadRes x' m u v fs e1 y -> HeadRes x m u v fs true y.
Proof.
  intros Ex HR. right. split; [reflexivity|].
  destruct (Hesc _ _ Ex) as [(w & r1 & r1' & t & Ex1 & Ex2 & Hw & H1 & H1')|Hno];
  destruct HR as [(_ & Ehp)|(_ & w2 & r2 & r2' & t2 & E2 & Hw2 & H2 & H2' & Ehp)].
  - exists w, r1, r1', t. subst x'. auto.
  - rewrite Ex2 in E2. destruct (word_split _ _ _ _ (proj2 Hw) (proj2 Hw2) E2) as (<- & E3).
    destruct (lf_split _ _ _ _ H1' H2 E3) as (_ & <-). exists w, r1, r2', t. auto.
  - exfalso. exact (Hno (hp_req_lf _ _ _ Ehp)).
  - exfalso. apply Hno. rewrite E2. apply in_app_iff. right. right. apply in_app_iff. right. left. reflexivity.
Qed.

Lemma pg_head_cases esc (Hesc : EscOk esc) : forall f x m u v fs escd y,
  pg_head f esc x = HOk (m, u, v, fs, escd) y -> HeadRes x m u v fs escd y.
Proof.
  induction f as [|f IH]; intros x m u v fs escd y H; cbn [pg_head] in H.
  - destruct (hp_req x) as [[[[m0 u0] v0] fs0] y0| |[| |]] eqn:E; try discriminate.
    injection H as <- <- <- <- <- <-. left. auto.
  - destruct (hp_req x) as [[[[m0 u0] v0] fs0] y0| |e] eqn:E; try discriminate.
    + injection H as <- <- <- <- <- <-. left. auto.
    + assert (Hk : exists x' e1, esc x = Some x' /\ pg_head f esc x' = HOk (m, u, v, fs, e1) y /\ escd = true).
      { destruct e; [| |discriminate];
          (destruct (esc x) as [x'|]; [|discriminate]);
          (destruct (pg_head f esc x') as [[[[[m1 u1] v1] fs1] e1] y1| |] eqn:Eh; try discriminate);
          injection H as <- <- <- <- <- <-; exists x', e1; auto. }
      destruct Hk as (x' & e1 & Ex & Eh & ->).
      exact (head_step esc Hesc x x' m u v fs e1 y Ex (IH _ _ _ _ _ _ _ Eh)).
Qed.

(** *** The receiver's reading of an escaped line *)

Lemma split_lf_line l t : ~ In LF l -> split_lf (l ++ LF :: t) = Some (l, t).
Proof.
  induction l as [|b l IH]; intros H; simpl.
  - reflexivity.
  - rewrite (beq_false b LF) by (intros ->; apply H; left; reflexivity).
    rewrite IH by (intros Hi; apply H; right; exact Hi). reflexivity.
Qed.

Lemma wordish_nocrlf b : wordish b = true -> nocrlf b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma wordish_nlws b : wordish b = true -> not_lws b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma strip_cr_word w r1 c0 : w <> [] -> strip_cr (w ++ SP :: r1) = Some c0 -> exists r'', c0 = w ++ SP :: r''.
Proof.
  intros Hw H. unfold strip_cr in H. destruct (rev r1) as [|z rr] eqn:Er.
  - assert (r1 = []) by (rewrite <- (rev_involutive r1), Er; reflexivity). subst r1.
    rewrite rev_app_distr in H. simpl in H. discriminate H.
  - assert (Hr : r1 = rev rr ++ [z]) by (rewrite <- (rev_involutive r1), Er; reflexivity). subst r1.
    replace (w ++ SP :: rev rr ++ [z]) with ((w ++ SP :: rev rr) ++ [z]) in H by (rewrite <- app_assoc; reflexivity).
    rewrite rev_app_distr in H. simpl in H. destruct (byte_eqb z CR); [|discriminate].
    injection H as <-. rewrite rev_involutive. exists (rev rr). reflexivity.
Qed.

Lemma pline_first p w r1 t c x1 : ne_all wordish w -> ~ In LF r1 ->
  pline p PStart (w ++ SP :: r1 ++ LF :: t) = LOk c x1 -> x1 = t /\ exists r'', c = w ++ SP :: r''.
Proof.
  intros [Hne Hw] Hr E. unfold pline, line, next_line in E.
  replace (w ++ SP :: r1 ++ LF :: t) with ((w ++ SP :: r1) ++ LF :: t) in E by (rewrite <- app_assoc; reflexivity).
  rewrite split_lf_line in E.
  2:{ intros Hi. apply in_app_iff in Hi as [Hi|[Hi|Hi]]; [|discriminate|exact (Hr Hi)].
      exact (all_nolf _ (all_impl _ _ _ wordish_nolf Hw) Hi). }
  assert (Hm : forall r'', (if bare_cr p PStart then map (sub_byte CR SP) (w ++ SP :: r'') else w ++ SP :: r'')
                           = w ++ SP :: (if bare_cr p PStart then map (sub_byte CR SP) r'' else r'')).
  { intros r''. destruct (bare_cr p PStart); [|reflexivity]. rewrite map_app. simpl.
    rewrite map_sub_nocr by exact (all_impl _ _ _ wordish_nocrlf Hw). reflexivity. }
  destruct (strip_cr (w ++ SP :: r1)) as [c0|] eqn:Es.
  - destruct (strip_cr_word _ _ _ Hne Es) as (r'' & ->). injection E as <- <-. rewrite Hm. eauto.
  - destruct (bare_lf p PStart); [|discriminate]. injection E as <- <-. rewrite Hm. eauto.
Qed.

Lemma method_nlws : alpha_ok not_lws method_r = true. Proof. vm_compute. reflexivity. Qed.
Lemma lws_star : alpha_ok is_lenient_ws (RStar lenient_ws) = true. Proof. vm_compute. reflexivity. Qed.
Lemma lws_plus : alpha_ok is_lenient_ws (RPlus lenient_ws) = true. Proof. vm_compute. reflexivity. Qed.

Lemma rfc_method_esc p w r'' rl : ne_all wordish w -> ReqLine p (w ++ SP :: r'') rl -> fst (fst rl) = w.
Proof.
  intros [Hne Hw] H. pose proof (all_impl _ _ _ wordish_nlws Hw) as Hwl.
  inversion H as [m t v Hm Ht Hv E | w0 m w1 t w2 v w3 _ H0 H1 H2 H3 Hm Ht Hv E]; subst; simpl.
  - pose proof (alpha_ok_sound _ _ _ method_nlws Hm) as Fm.
    destruct (run_split not_lws m SP _ w SP r'' Fm Hwl eq_refl eq_refl E) as (-> & _). reflexivity.
  - pose proof (alpha_ok_sound _ _ _ method_nlws Hm) as Fm.
    pose proof (alpha_ok_sound _ _ _ lws_star H0) as F0.
    pose proof (alpha_ok_sound _ _ _ lws_plus H1) as F1.
    destruct w0 as [|a w0].
    + destruct w1 as [|s w1]; [exfalso; exact (not_nullable_nonempty _ _ (eq_refl : nullable (RPlus lenient_ws) = false) H1 eq_refl)|].
      inversion F1 as [|? ? Hs _]; subst.
      simpl in E. destruct (run_split not_lws m s _ w SP r'' Fm Hwl (lws_not s Hs) eq_refl E) as (-> & _). reflexivity.
    + exfalso. destruct w as [|b w]; [congruence|]. simpl in E. injection E as -> _.
      inversion F0 as [|? ? Ha _]; subst. inversion Hwl as [|? ? Hb _]; subst.
      unfold not_lws in Hb. rewrite Ha in Hb. discriminate.
Qed.

Lemma head_agree q x m u v fs escd y rl fsq x2 :
  HeadRes x m u v fs escd y -> Head q x rl fsq x2 ->
  fst (fst rl) = m /\ fsq = fs /\ x2 = y /\ (escd = false -> snd (fst rl) = u).
Proof.
  intros [(-> & Ehp)|(-> & w & r1 & r1' & t & -> & Hw & H1 & H1' & Ehp)] HH;
    destruct (hp_req_ok _ _ _ _ _ _ Ehp) as (x4 & HRL & HX).
  - destruct (pg_rl_agree q _ _ _ _ _ _ _ _ HRL HH) as (-> & _ & HF).
    destruct (hap_det q false x4 fs y HX None true fsq x2 HF) as (o & Ho & -> & ->).
    injection Ho as <-. simpl. auto.
  - (* Pingora's line: the word, then the escaped rest; the fields start at t *)
    destruct HRL as (lead & eol & Ex & Hld & Hm & Hu & Hv & He).
    assert (Hl0 : lead = []).
    { destruct Hld as [|e l He0 _]; [reflexivity|]. exfalso.
      destruct w as [|b w]; [destruct Hw; congruence|]. destruct Hw as [_ Hw]. inversion Hw as [|? ? Hb _]; subst.
      destruct He0 as [-> | ->]; simpl in Ex; injection Ex as Eb _; subst b; discriminate Hb. }
    subst lead. simpl in Ex.
    destruct (word_split _ _ _ _ (all_impl _ _ _ tok_wordish (proj2 Hm)) (proj2 Hw) (eq_sym Ex)) as (-> & E2).
    assert (Ex4 : x4 = t).
    { destruct He as [-> | ->].
      - replace (u ++ SP :: v ++ [CR; LF] ++ x4) with ((u ++ SP :: v ++ [CR]) ++ LF :: x4) in E2
          by (repeat (rewrite <- !app_assoc; simpl); reflexivity).
        refine (proj2 (lf_split _ _ _ _ _ H1' E2)).
        apply all_nolf. apply all_app. split; [exact (all_impl _ _ _ (fun b H => nocrlf_nolf b (uri_nocrlf' b H)) (proj2 Hu))|].
        constructor; [reflexivity|]. apply all_app. split; [exact (all_impl _ _ _ nocrlf_nolf (proj1 (ver_all v Hv)))|].
        repeat constructor.
      - replace (u ++ SP :: v ++ [LF] ++ x4) with ((u ++ SP :: v) ++ LF :: x4) in E2
          by (repeat (rewrite <- !app_assoc; simpl); reflexivity).
        refine (proj2 (lf_split _ _ _ _ _ H1' E2)).
        apply all_nolf. apply all_app. split; [exact (all_impl _ _ _ (fun b H => nocrlf_nolf b (uri_nocrlf' b H)) (proj2 Hu))|].
        constructor; [reflexivity|]. exact (all_impl _ _ _ nocrlf_nolf (proj1 (ver_all v Hv))). }
    subst x4.
    inversion HH as [x0 x1' rl0 fs0 x0' _ E0 _ | x0 c x1' rl0 fs0 x0' E0 Hr HF]; subst.
    + destruct (pline_first _ _ _ _ _ _ Hw H1 E0) as (_ & r'' & Ec). destruct w; [destruct Hw; congruence|discriminate Ec].
    + destruct (pline_first _ _ _ _ _ _ Hw H1 E0) as (-> & r'' & ->).
      pose proof (rfc_method_esc _ _ _ _ Hw Hr) as Em.
      destruct (hap_det q false t fs y HX None true fsq x2 HF) as (o & Ho & -> & ->).
      injection Ho as <-. split; [exact Em|split; [reflexivity|split; [reflexivity|discriminate]]].
Qed.

(** *** Content-Length *)

Lemma from_digits_acc_val : forall u acc n, from_digits_acc acc u = Some n ->
  N.to_nat n = fold_left (fun a b => a * 10 + (bnat b - 48)) u (N.to_nat acc).
Proof.
  induction u as [|b u IH]; intros acc n H; simpl in H.
  - injection H as <-. reflexivity.
  - destruct (is_dig b); [|discriminate].
    destruct (u64_max <? acc * 10 + N.of_nat (bnat b - 48))%N; [discriminate|].
    rewrite (IH _ _ H). simpl. f_equal. rewrite N2Nat.inj_add, N2Nat.inj_mul, Nat2N.id. reflexivity.
Qed.

Lemma from_digits_val u n : from_digits u = Some n -> decimal_value u = N.to_nat n.
Proof.
  unfold from_digits, decimal_value. destruct u as [|b u]; [discriminate|].
  intros H. rewrite (from_digits_acc_val _ _ _ H). reflexivity.
Qed.

Lemma cl_all_ok : forall es prev n, cl_all prev es = Some (Some n) ->
  (forall k, prev = Some k -> k = n) /\ Forall (fun e => from_digits e = Some n) es.
Proof.
  induction es as [|e es IH]; intros prev n H; simpl in H.
  - injection H as ->. split; [intros k E; injection E; auto|constructor].
  - destruct (from_digits e) as [k|] eqn:Ek; [|discriminate].
    destruct prev as [p0|].
    + destruct (p0 =? k)%N eqn:Ep; [|discriminate]. apply N.eqb_eq in Ep. subst k.
      destruct (IH _ _ H) as (Hp & Hf). split; [exact Hp|]. constructor; [|exact Hf].
      rewrite Ek. f_equal. apply Hp. reflexivity.
    + destruct (IH _ _ H) as (Hp & Hf). split; [discriminate|]. constructor; [|exact Hf].
      rewrite Ek. f_equal. apply Hp. reflexivity.
Qed.

Lemma cl_parse_none vals : cl_parse vals = CLNone -> vals = [].
Proof.
  destruct vals as [|v vals]; [auto|]. unfold cl_parse.
  destruct (forallb _ _); [|discriminate]. destruct (cl_all _ _) as [[|]|]; discriminate.
Qed.

Lemma cl_parse_ok vals n : cl_parse vals = CLOk n ->
  vals <> [] /\ Forall (fun e => decimal_value e = N.to_nat n) (cl_elems vals).
Proof.
  destruct vals as [|v vals]; [discriminate|]. unfold cl_parse.
  destruct (forallb _ _); [|discriminate]. destruct (cl_all None _) as [[k|]|] eqn:E; try discriminate.
  intros Hk. injection Hk as ->. split; [discriminate|].
  destruct (cl_all_ok _ _ _ E) as (_ & Hf). eapply Forall_impl; [|exact Hf].
  intros e He. exact (from_digits_val _ _ He).
Qed.

Lemma s_CONNECT_eq : s_CONNECT_ = s_CONNECT. Proof. reflexivity. Qed.


(** ** The theorem: what Pingora accepts, every profile frames alike *)

(** Whenever Pingora (CONNECT refused, any escape that only rewrites the
    first line's tail) accepts a request and some profile [q] of the
    specification accepts the same bytes, both agree on the method, the
    fields, the body and where the next request starts; and when Pingora
    did not have to escape the line, on the target too. *)
Theorem pg_req_agree env q x m u v fs b r c escd rq r' c' :
  EscOk (pe_esc env) -> pe_connect env = false ->
  pg_req env x = PAccept m u v fs b r c escd -> Req q x rq r' c' ->
  req_method rq = m /\ req_fields rq = fs /\ req_body rq = b /\ r' = r /\
  (escd = false -> req_target rq = u).
Proof.
  intros Hesc Hcon H HR. unfold pg_req in H. rewrite Hcon in H.
  destruct (pg_head 4 (pe_esc env) x) as [[[[[m0 u0] v0] fs0] e0] x1| |] eqn:Eh; try discriminate.
  pose proof (pg_head_cases _ Hesc _ _ _ _ _ _ _ _ Eh) as HRs.
  inversion HR as [x0 m1 t maj minor fs1 x1' body tr x'' forced close HH _ _ _ _ HB _]; subst.
  destruct (head_agree _ _ _ _ _ _ _ _ _ _ _ HRs HH) as (Em & -> & -> & Et). simpl in Em, Et. subst m1.
  destruct (negb (authority_ok m0 u0 fs0)); [discriminate|].
  unfold ReqBody in HB. simpl.
  destruct (negb (is_nil_list (field_values s_transfer_encoding fs0))) eqn:Ete.
  - destruct (bytes_eqb v0 http10); [discriminate|]. destruct (negb (te_chunked _)); [discriminate|].
    destruct (bytes_eqb m0 s_CONNECT_) eqn:Ecn; [discriminate|].
    rewrite s_CONNECT_eq in Ecn. rewrite Ecn in HB.
    destruct (pg_chunked x1) as [b0 r0| |] eqn:Ec; try discriminate.
    injection H as <- <- <- <- <- <- <- <-.
    inversion HB as [x2 body0 tr0 x3 _ _ _ _ _ _ _ _ _ HC | x2 n0 body0 x3 Hte | x2 Hte]; subst.
    + destruct (pg_chunked_agree _ _ _ _ _ _ _ Ec HC) as (-> & ->). auto.
    + rewrite Hte in Ete. discriminate.
    + rewrite Hte in Ete. discriminate.
  - destruct (cl_parse (field_values s_content_length fs0)) as [| |n] eqn:Ecl; [| discriminate |].
    + destruct (bytes_eqb m0 s_CONNECT_) eqn:Ecn; [discriminate|].
      rewrite s_CONNECT_eq in Ecn. rewrite Ecn in HB.
      injection H as <- <- <- <- <- <- <- <-. apply cl_parse_none in Ecl.
      inversion HB as [x2 body0 tr0 x3 Hte | x2 n0 body0 x3 _ Hne | x2 _ _]; subst.
      * exfalso. apply Hte. destruct (field_values s_transfer_encoding fs0); [reflexivity|discriminate Ete].
      * rewrite Ecl in Hne. exfalso. apply Hne. reflexivity.
      * auto.
    + destruct (bytes_eqb m0 s_CONNECT_) eqn:Ecn; [discriminate|].
      rewrite s_CONNECT_eq in Ecn. rewrite Ecn in HB.
      destruct (length x1 <? N.to_nat n); [discriminate|]. injection H as <- <- <- <- <- <- <- <-.
      destruct (cl_parse_ok _ _ Ecl) as (Hne & Hf).
      inversion HB as [x2 body1 tr0 x3 Hte | x2 n0 body1 x3 _ Hne' _ Hv _ Ex Hl | x2 _ Hcl]; subst.
      * exfalso. apply Hte. destruct (field_values s_transfer_encoding fs0); [reflexivity|discriminate Ete].
      * destruct (cl_elems (field_values s_content_length fs0)) as [|e es]; [congruence|].
        inversion Hv as [|? ? Hv1 _]; inversion Hf as [|? ? Hf1 _]; subst.
        assert (Hlen : length body = N.to_nat n) by (rewrite <- Hf1; exact (eq_sym Hv1)).
        rewrite <- Hlen, firstn_app, skipn_app, Nat.sub_diag, firstn_all, skipn_all. simpl. rewrite app_nil_r. auto.
      * exfalso. exact (Hne Hcl).
Qed.

(** *** The default escape keeps the method and touches only line one *)

Lemma firstn_In_aux {A} (a : A) n l : In a (firstn n l) -> In a l.
Proof. intros H. rewrite <- (firstn_skipn n l). apply in_app_iff. left. exact H. Qed.
Lemma skipn_In_aux {A} (a : A) n l : In a (skipn n l) -> In a l.
Proof. intros H. rewrite <- (firstn_skipn n l). apply in_app_iff. right. exact H. Qed.

Lemma span_all p u l r : span p u = (l, r) -> all p l.
Proof.
  revert l r; induction u as [|b u IH]; intros l r H; simpl in H.
  - injection H as <- <-. constructor.
  - destruct (p b) eqn:Hp; [|injection H as <- <-; constructor].
    destruct (span p u) as [l0 r0] eqn:E. injection H as <- <-. constructor; [exact Hp|]. exact (IH _ _ eq_refl).
Qed.

Lemma word_wordish b : word_b b = true -> wordish b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma split_lf_none_nolf : forall x, split_lf x = None -> ~ In LF x.
Proof.
  induction x as [|b x IH]; intros H Hi; [exact Hi|]. simpl in H.
  destruct (byte_eqb b LF) eqn:E; [discriminate|].
  destruct (split_lf x) as [[r z]|]; [discriminate|].
  destruct Hi as [Hb|Hi]; [subst b; vm_compute in E; discriminate|exact (IH eq_refl Hi)].
Qed.

Lemma last_cut_le : forall k l k', last_cut k l = Some k' -> k' <= k.
Proof.
  induction k as [|k IH]; intros l k' H; simpl in H; [discriminate|].
  destruct (_ && _); [injection H as <-; lia|]. specialize (IH _ _ H). lia.
Qed.

Lemma pct_lf b : existsb (byte_eqb LF) (pct b) = true -> b = LF.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma pct_encode_nolf u : ~ In LF u -> ~ In LF (pct_encode u).
Proof.
  intros Hu Hi. unfold pct_encode in Hi. apply in_flat_map in Hi as (b & Hb & Hp).
  assert (E : b = LF).
  { apply pct_lf. apply existsb_exists. exists LF. split; [exact Hp|]. vm_compute. reflexivity. }
  subst b. exact (Hu Hb).
Qed.

Lemma esc_default_ok : EscOk esc_default.
Proof.
  intros x x' H. unfold esc_default in H.
  destruct (span word_b x) as [w r] eqn:Es.
  pose proof (span_spec _ _ _ _ Es) as Ex. pose proof (span_all _ _ _ _ Es) as Hw.
  destruct (is_nil w) eqn:Ew; [discriminate|].
  assert (Hne : ne_all wordish w).
  { split; [destruct w; discriminate|]. exact (all_impl _ _ _ word_wordish Hw). }
  destruct r as [|b r']; [discriminate|].
  destruct (negb (byte_eqb b SP)) eqn:Eb; [discriminate|].
  assert (b = SP) by (apply byte_eqb_eq; destruct (byte_eqb b SP); [reflexivity|discriminate]). subst b.
  destruct (split_lf r') as [[l t]|] eqn:El.
  - apply split_lf_spec in El as (Er & Hl).
    destruct (last_cut (length l) l) as [k|] eqn:Ek; [|discriminate].
    apply last_cut_le in Ek.
    destruct (bytes_eqb _ _); [discriminate|]. injection H as <-.
    left. exists w, l, (pct_encode (firstn k l) ++ skipn k l), t.
    subst x r'. rewrite firstn_app, skipn_app.
    replace (k - length l) with 0 by lia. simpl. rewrite app_nil_r.
    split; [reflexivity|]. split; [rewrite <- !app_assoc; reflexivity|].
    split; [exact Hne|]. split; [exact Hl|].
    + intros Hi. apply in_app_iff in Hi as [Hi|Hi].
      * refine (pct_encode_nolf _ _ Hi). intros Hi'. apply Hl. exact (firstn_In_aux _ _ _ Hi').
      * apply Hl. exact (skipn_In_aux _ _ _ Hi).
  - pose proof (split_lf_none_nolf _ El) as Hr.
    destruct (last_cut (length r') r') as [k|]; [|discriminate].
    destruct (bytes_eqb _ _); [discriminate|]. injection H as <-.
    right. intros Hi. apply in_app_iff in Hi as [Hi|[Hi|Hi]].
    + exact (all_nolf _ (all_impl _ _ _ wordish_nolf (proj2 Hne)) Hi).
    + discriminate.
    + apply in_app_iff in Hi as [Hi|Hi].
      * refine (pct_encode_nolf _ _ Hi). intros Hi'. apply Hr. exact (firstn_In_aux _ _ _ Hi').
      * apply Hr. exact (skipn_In_aux _ _ _ Hi).
Qed.

(** So, for the default configuration: *)
Corollary pg_default_agree q x m u v fs b r c escd rq r' c' :
  pg_req pg_default x = PAccept m u v fs b r c escd -> Req q x rq r' c' ->
  req_method rq = m /\ req_fields rq = fs /\ req_body rq = b /\ r' = r /\
  (escd = false -> req_target rq = u).
Proof. apply pg_req_agree; [exact esc_default_ok|reflexivity]. Qed.

(** ** Deviations

    Each input below is accepted by Pingora (the model), and either no
    profile accepts it ([HapReq.no_profile]: [Req p] implies
    [Req lenient], which [spec] decides), or every profile that accepts it
    disagrees with Pingora.  Which ones were also run on a build of
    Pingora 0.9.1 is recorded in docs/pingora-profile.md. *)

Definition pg_accepts (o : preq) : Prop := match o with PAccept _ _ _ _ _ _ _ _ => True | _ => False end.

Ltac pg_witness := split; [vm_compute; exact I|apply no_profile; intros r rest c; vm_compute; discriminate].

(** A target byte that request-target does not allow (httparse's URI map
    takes 0x21-0x7E and 0x80-0xFF): here a DQUOTE. *)
Definition w_pg_target : bytes := req_of ["GET /a""b HTTP/1.1"; "Host: a"] [].
Theorem pg_dev_target : pg_accepts (pg_req pg_default w_pg_target) /\
  forall p, ~ exists r rest c, Req p w_pg_target r rest c.
Proof. pg_witness. Qed.

(** A fragment: httparse takes "#", Pingora strips it from the target. *)
Definition w_pg_frag : bytes := req_of ["GET /a#b HTTP/1.1"; "Host: a"] [].
Theorem pg_dev_frag : pg_accepts (pg_req pg_default w_pg_frag) /\
  forall p, ~ exists r rest c, Req p w_pg_frag r rest c.
Proof. pg_witness. Qed.

(** A space inside the target: httparse fails with [Version], Pingora
    percent-encodes the middle of the line and parses again. *)
Definition w_pg_space : bytes := req_of ["GET /a b HTTP/1.1"; "Host: a"] [].
Example pg_space_escaped :
  pg_req pg_default w_pg_space =
  PAccept (s2b "GET") (s2b "/a%20b") http11 [(s2b "Host", s2b "a")] [] [] false true.
Proof. vm_compute. reflexivity. Qed.
Theorem pg_dev_space : pg_accepts (pg_req pg_default w_pg_space) /\
  forall p, ~ exists r rest c, Req p w_pg_space r rest c.
Proof. pg_witness. Qed.

(** No Host in an HTTP/1.1 request (RFC 9112 §3.2). *)
Definition w_pg_nohost : bytes := req_of ["GET / HTTP/1.1"] [].
Theorem pg_dev_nohost : pg_accepts (pg_req pg_default w_pg_nohost) /\
  forall p, ~ exists r rest c, Req p w_pg_nohost r rest c.
Proof. pg_witness. Qed.

(** Transfer-Encoding: only the element after the last comma of the last
    line is looked at, so an element that is not a transfer-coding before
    it goes through. *)
Definition w_pg_te : bytes :=
  req_of ["POST / HTTP/1.1"; "Host: a"; "Transfer-Encoding: @, chunked"] (s2b "0" ++ crlf ++ crlf).
Theorem pg_dev_te : pg_accepts (pg_req pg_default w_pg_te) /\
  forall p, ~ exists r rest c, Req p w_pg_te r rest c.
Proof. pg_witness. Qed.

(** Persistence: Pingora reads only the first Connection line.  With
    "Connection: foo" then "Connection: close" it keeps the connection
    open; every profile that accepts the request must close it
    (RFC 9112 §9.3: "close" is among the connection options). *)
Definition w_pg_conn : bytes := req_of ["GET / HTTP/1.1"; "Host: a"; "Connection: foo"; "Connection: close"] [].
Theorem pg_dev_conn :
  (match pg_req pg_default w_pg_conn with PAccept _ _ _ _ _ _ c _ => c = false | _ => False end) /\
  (exists rq rest c, Req lenient w_pg_conn rq rest c) /\
  (forall p rq rest c, Req p w_pg_conn rq rest c -> c = true).
Proof.
  split; [vm_compute; reflexivity|split].
  - assert (Hs : exists rq rest c, spec lenient w_pg_conn = OAccept rq rest c)
      by (do 3 eexists; vm_compute; reflexivity).
    destruct Hs as (rq & rest & c & E). exists rq, rest, c. exact (spec_accept _ _ _ _ _ E).
  - intros p rq rest c HR. destruct c; [reflexivity|exfalso].
    destruct (pg_req pg_default w_pg_conn) as [m u v fs b r c0 e| |] eqn:E;
      [|vm_compute in E; discriminate|vm_compute in E; discriminate].
    destruct (pg_default_agree _ _ _ _ _ _ _ _ _ _ _ _ _ E HR) as (_ & Ef & _).
    vm_compute in E. injection E as _ _ _ <- _ _ _ _.
    inversion HR as [x0 m1 t maj minor fs1 x1 body tr x' forced close _ _ _ _ _ _ Hc]; subst.
    simpl in Ef. subst fs1. destruct (Hc eq_refl) as (_ & Hp). vm_compute in Hp. discriminate Hp.
Qed.

(** CONNECT with [allow_connect_method_proxying]: Pingora's body reader
    takes Content-Length bytes as the body, while every profile leaves
    them in the stream (RFC 9110 §9.3.6).  This is why [pg_req_agree]
    needs [pe_connect env = false]. *)
Theorem pg_dev_connect :
  (match pg_req (mkPgEnv esc_default true) w_connect with
   | PAccept _ _ _ _ b r _ _ => b = s2b "X" /\ r = [] | _ => False end) /\
  (exists rq c, Req lenient w_connect rq (s2b "X") c) /\
  (forall p rq rest c, Req p w_connect rq rest c -> rest = s2b "X").
Proof.
  destruct connect_body_agrees as (_ & (rq & c & H & _) & H2).
  split; [vm_compute; auto|split; [eauto|exact H2]].
Qed.

(** ** The profile closest to Pingora

    Bare LF in the start-line and fields (httparse), not in trailers or
    chunk lines; empty lines before the request-line skipped; one SP
    between the words; no obs-fold in the header section (httparse
    refuses it); a trailer section that is read and dropped line by line,
    so a folded trailer line goes through; TE with CL processed by TE
    (CL removed, connection closed); a repeated Content-Length list
    replaced by its value; TE refused in HTTP/1.0; codings before chunked
    not looked at; no bare CR, NUL or CTL in fields; userinfo refused;
    no parameters on chunked; no whitespace before the colon. *)
Definition pingora_profile : Profile :=
  {| bare_lf_start := true; bare_lf_fields := true; bare_lf_trailer := false;
     skip_leading_empty := true; lenient_request_line := false; consume_ws_lines := false;
     unfold_obs_fold_fields := false; unfold_obs_fold_trailer := true;
     te_with_cl := true; cl_duplicates := true; te_in_http10 := false; other_codings := true;
     bare_cr_start := false; bare_cr_fields := false; bare_cr_trailer := false; bare_cr_chunk := false;
     nul_sp_fields := false; nul_sp_trailer := false; ctl_fields := false; ctl_trailer := false;
     userinfo_ok := false; chunked_params := false; ws_colon := false; comp_params := true |}.

(** On the requests both accept, the profile frames as Pingora does
    ([pg_default_agree] says so for any profile); the examples check that
    it accepts what Pingora accepts at each decision point. *)
Definition w_pg_tecl : bytes :=
  req_of ["POST / HTTP/1.1"; "Host: a"; "Content-Length: 3"; "Transfer-Encoding: chunked"]
    (s2b "1" ++ crlf ++ s2b "x" ++ crlf ++ s2b "0" ++ crlf ++ crlf).
Example pg_profile_tecl :
  (match pg_req pg_default w_pg_tecl with PAccept _ _ _ _ b r c _ => b = s2b "x" /\ r = [] /\ c = true | _ => False end) /\
  (match spec pingora_profile w_pg_tecl with OAccept rq r c => req_body rq = s2b "x" /\ r = [] /\ c = true | _ => False end).
Proof. vm_compute. auto. Qed.

Definition w_pg_cl2 : bytes := req_of ["POST / HTTP/1.1"; "Host: a"; "Content-Length: 1, 1"] (s2b "xy").
Example pg_profile_cl2 :
  (match pg_req pg_default w_pg_cl2 with PAccept _ _ _ _ b r _ _ => b = s2b "x" /\ r = s2b "y" | _ => False end) /\
  (match spec pingora_profile w_pg_cl2 with OAccept rq r _ => req_body rq = s2b "x" /\ r = s2b "y" | _ => False end).
Proof. vm_compute. auto. Qed.

Definition w_pg_lf : bytes := s2b "GET / HTTP/1.1" ++ [LF] ++ s2b "Host: a" ++ [LF; LF].
Example pg_profile_lf :
  pg_accepts (pg_req pg_default w_pg_lf) /\
  (match spec pingora_profile w_pg_lf with OAccept _ r _ => r = [] | _ => False end).
Proof. vm_compute. auto. Qed.

Definition w_pg_gzip : bytes :=
  req_of ["POST / HTTP/1.1"; "Host: a"; "Transfer-Encoding: gzip;q=1, chunked"] (s2b "0" ++ crlf ++ crlf).
Example pg_profile_gzip :
  pg_accepts (pg_req pg_default w_pg_gzip) /\
  (match spec pingora_profile w_pg_gzip with OAccept _ r _ => r = [] | _ => False end).
Proof. vm_compute. auto. Qed.

Definition w_pg_fold_tr : bytes :=
  req_of ["POST / HTTP/1.1"; "Host: a"; "Transfer-Encoding: chunked"]
    (s2b "0" ++ crlf ++ s2b "a: b" ++ crlf ++ s2b " c" ++ crlf ++ crlf).
Example pg_profile_fold_tr :
  pg_accepts (pg_req pg_default w_pg_fold_tr) /\
  (match spec pingora_profile w_pg_fold_tr with OAccept _ r _ => r = [] | _ => False end).
Proof. vm_compute. auto. Qed.

(** And where Pingora refuses, the profile refuses too. *)
Example pg_profile_te10 :
  pg_req pg_default (req_of ["POST / HTTP/1.0"; "Transfer-Encoding: chunked"] (s2b "0" ++ crlf ++ crlf)) = PReject /\
  match spec pingora_profile (req_of ["POST / HTTP/1.0"; "Transfer-Encoding: chunked"] (s2b "0" ++ crlf ++ crlf))
  with OAccept _ _ _ => False | _ => True end.
Proof. vm_compute. auto. Qed.

Example pg_profile_userinfo :
  pg_req pg_default (req_of ["GET http://u@a/ HTTP/1.1"; "Host: a"] []) = PReject /\
  match spec pingora_profile (req_of ["GET http://u@a/ HTTP/1.1"; "Host: a"] []) with OAccept _ _ _ => False | _ => True end.
Proof. vm_compute. auto. Qed.
