(** * curl 8.24.0 as an HTTP/1.1 client: reading a response

    A function model of the code that reads a response in curl 8.24.0
    (tag curl-8_24_0, commit e84766b6), with the command line's defaults
    and a request sent as HTTP/1.1 without Upgrade:

    - [clines] follows [http_parse_headers] (http.c:4295): a line ends at
      the first LF; a complete line is passed on only once the next byte
      is known, and if that byte is SP/HTAB the line is folded
      ([Curl_http_to_fold]: drop the LF, one CR and trailing blanks, then
      skip the blanks that follow and put one SP).  The status line is
      never folded.  A line that starts with CR must be exactly CRLF
      ("Invalid header termination").  Every line goes through
      [Curl_verify_header] ([CurlCore.verify_header]).
    - [cstatus] follows the status-line part of [http_rw_hd] (http.c:4142)
      and [http_statusline] (http.c:3585), including the
      [checkhttpprefix] fallback that reads any other line starting with
      "HTTP/" (any case) as "HTTP/1.0 200".
    - [interp_line] follows the framing handlers of [http_header_c]
      (Content-Length, Connection) and [http_header_t]
      (Transfer-Encoding, through [Curl_build_unencoding_stack] in
      content_encoding.c:817).  Other handlers do not change the framing;
      they can only fail the transfer, which this model does not do.
    - [on_final] and [cbody] follow [http_on_response] (http.c:3962),
      [http_size] (http.c:3676) and the chunked writer
      ([CurlCore.chunk_run]).
    - [curl_resp] reads interim responses until a final one, as
      [http_on_1xx_response] does; a 101 is final ([http_on_101_upgrade]:
      "silently accept this as the final response").  If the connection
      closes inside a header section whose status line was read, the
      transfer succeeds with what was read ([Curl_http_done]).

    The model leaves out the limits on the total size of a header section
    (300 KiB) and on the number of header lines (5000). *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Response CurlCore.
Import ListNotations.
Import String.StringSyntax.

Fixpoint s2b (s : String.string) : bytes :=
  match s with
  | String.EmptyString => []
  | String.String a s' => Ascii.byte_of_ascii a :: s2b s'
  end.

(** Witness strings may use the escapes \r, \n, \t and \xHH. *)
Definition hexd (b : byte) : nat :=
  let n := bnat b in if n <=? 57 then n - 48 else if n <=? 70 then n - 55 else n - 87.

Fixpoint unesc (u : bytes) : bytes :=
  match u with
  | x5c :: x72 :: u' => CR :: unesc u'
  | x5c :: x6e :: u' => LF :: unesc u'
  | x5c :: x74 :: u' => HTAB :: unesc u'
  | x5c :: x78 :: h1 :: h2 :: u' =>
      match Byte.of_nat (hexd h1 * 16 + hexd h2) with Some b => b :: unesc u' | None => unesc u' end
  | b :: u' => b :: unesc u'
  | [] => []
  end.

Definition w2b (s : String.string) : bytes := unesc (s2b s).

Local Open Scope string_scope.

(** ** Status line *)

Definition s_HTTP_slash : bytes := s2b "HTTP/".

(** The digits of a three-digit code at [i] of [hd]. *)
Definition code_at (hd : bytes) (i : nat) : nat :=
  (bnat (at_ hd i) - 48) * 100 + (bnat (at_ hd (S i)) - 48) * 10 + (bnat (at_ hd (S (S i))) - 48).

Definition digits3 (hd : bytes) (i : nat) : bool :=
  isdigit (at_ hd i) && isdigit (at_ hd (S i)) && isdigit (at_ hd (S (S i))).

Inductive sline := SFine (ver code : nat) | SAlias | SFail.

(** [hd] is the whole first line, LF included, and starts with "HTTP/" in
    some case (checked before, by [checkprotoprefix]). *)
Definition parse_status (hd : bytes) : sline :=
  if bytes_eqb (firstn 5 hd) s_HTTP_slash then
    let c := at_ hd 5 in
    if byte_eqb c x31 then
      if byte_eqb (at_ hd 6) x2e && (byte_eqb (at_ hd 7) x30 || byte_eqb (at_ hd 7) x31) &&
         isblank (at_ hd 8) && digits3 hd 9
      then SFine (10 + (bnat (at_ hd 7) - 48)) (code_at hd 9)
      else SFail                       (* "Unsupported HTTP/1 subversion" *)
    else if byte_eqb c x32 || byte_eqb c x33 then
      if isblank (at_ hd 6) && digits3 hd 7 && isblank (at_ hd 10)
      then SFine ((bnat c - 48) * 10) (code_at hd 7)
      else SAlias
    else SFail                         (* "Unsupported HTTP version" *)
  else SAlias.

(** The status line after [http_statusline]: HTTP/2 and HTTP/3 are not
    accepted on a connection that sent HTTP/1.1 ("Version mismatch", or
    "Unsupported HTTP version" without HTTP/2 support); the fallback reads
    "HTTP/1.0 200". *)
Definition cstatus (hd : bytes) : option (nat * nat) :=
  if verify_header hd 1 then
    match parse_status hd with
    | SFine ver code => if (ver =? 10) || (ver =? 11) then Some (ver, code) else None
    | SAlias => Some (10, 200)
    | SFail => None
    end
  else None.

(** ** Header lines *)

(** [Curl_http_to_fold] on a line without its LF: drop one CR, then the
    trailing SP/HTAB. *)
Definition strip_cr1 (u : bytes) : bytes :=
  match rev u with c :: r => if byte_eqb c CR then rev r else u | [] => [] end.

Fixpoint rdrop_blanks_rev (u : bytes) : bytes :=
  match u with b :: u' => if isblank b then rdrop_blanks_rev u' else u | [] => [] end.

Definition to_fold (u : bytes) : bytes := rev (rdrop_blanks_rev (rev (strip_cr1 u))).

(** The outcome of reading a header section: the field lines passed on
    (without their LF, in order), and how it ended.  [LTrunc] is the
    connection closing inside the section; [pend] says whether curl still
    held an unfinished or unchecked line then. *)
Inductive lres :=
| LEnd (ls : list bytes) (rest : bytes)
| LTrunc (ls : list bytes) (pend : bool)
| LNeed (ls : list bytes)
| LBad (ls : list bytes).

Definition lcons (l : bytes) (r : lres) : lres :=
  match r with
  | LEnd ls x => LEnd (l :: ls) x
  | LTrunc ls p => LTrunc (l :: ls) p
  | LNeed ls => LNeed (l :: ls)
  | LBad ls => LBad (l :: ls)
  end.

Definition eof_end (eof pend : bool) : lres := if eof then LTrunc [] pend else LNeed [].

(** [n]: field lines passed on so far ([k->headerline] is [n + 1]);
    [pend]: a complete line waiting for the next byte. *)
Fixpoint clines (fuel : nat) (eof : bool) (n : nat) (pend : option bytes) (x : bytes) : lres :=
  match fuel with
  | 0 => LNeed []
  | S f =>
      match pend with
      | None =>
          match split_lf x with
          | None => eof_end eof (negb (is_nil x))
          | Some (r, x') =>
              match r with
              | [] => LEnd [] x'
              | b :: r' =>
                  if byte_eqb b CR then (if is_nil r' then LEnd [] x' else LBad [])
                  else clines f eof n (Some r) x'
              end
          end
      | Some acc =>
          match x with
          | [] => eof_end eof true
          | b :: _ =>
              if isblank b then
                match drop_blanks x with
                | [] => eof_end eof true
                | y =>
                    match split_lf y with
                    | None => eof_end eof true
                    | Some (r2, y') => clines f eof n (Some (to_fold acc ++ SP :: r2)) y'
                    end
                end
              else if verify_header (acc ++ [LF]) (n + 2)
              then lcons acc (clines f eof (S n) None x)
              else LBad []
          end
      end
  end.

(** ** What the field lines say about framing *)

Record hst := mkH {
  h_size : option N;       (** [k->size], [None] for -1 *)
  h_chunk : bool;          (** [k->chunk]: a chunked decoder was added *)
  h_ignore_cl : bool;      (** [k->ignore_cl] *)
  h_close : bool;          (** [conn->bits.close] *)
}.

Definition set_size (h : hst) (n : N) : hst := mkH (Some n) (h_chunk h) (h_ignore_cl h) (h_close h).
Definition set_close (h : hst) (c : bool) : hst := mkH (h_size h) (h_chunk h) (h_ignore_cl h) c.
Definition set_chunk (h : hst) : hst := mkH (h_size h) true (h_ignore_cl h) (h_close h).
Definition set_te_close (h : hst) : hst := mkH (h_size h) (h_chunk h) true true.

Definition s_content_length_c : bytes := s2b "Content-Length:".
Definition s_content_type_c : bytes := s2b "Content-Type:".
Definition s_connection_c : bytes := s2b "Connection:".
Definition s_transfer_encoding_c : bytes := s2b "Transfer-Encoding:".
Definition s_chunked_c : bytes := s2b "chunked".
Definition s_identity_c : bytes := s2b "identity".
Definition s_close_c : bytes := s2b "close".
Definition s_keep_alive_c : bytes := s2b "keep-alive".

(** Content-Length (http.c:3096): a comma-separated list of one value,
    blanks allowed around each element; an element above
    [CURL_OFF_T_MAX] makes curl close the connection and ignore the rest
    of the line ("Overflow Content-Length: value"); a value different from
    one seen before fails. *)
Fixpoint cl_loop (fuel : nat) (v : bytes) (h : hst) : option hst :=
  match fuel with
  | 0 => None
  | S f =>
      match str_numblanks v with
      | NumOverflow => Some (set_close h true)
      | NumNoNum => None
      | NumOk n v2 =>
          if match h_size h with None => true | Some k => (k =? n)%N end then
            let h' := set_size h n in
            match drop_blanks v2 with
            | b :: v4 =>
                if byte_eqb b COMMA then cl_loop f v4 h'
                else if isnewline b then Some h' else None
            | [] => None
            end
          else None
      end
  end.

(** [Curl_build_unencoding_stack] for Transfer-Encoding with the default
    options: elements are separated by commas (quotes mean nothing); an
    element's name ends at its last byte above SP, where bytes are signed
    [char]s, so bytes from 0x80 up count as below SP; "chunked" adds the
    chunked decoder once (a second one is ignored, http #13451);
    "identity" is skipped unless a chunked came before it on the same
    line; anything else fails ("Unsolicited Transfer-Encoding"). *)
Definition above_sp (b : byte) : bool := (32 <? bnat b) && (bnat b <? 128).

Fixpoint namelen_go (i : nat) (best : nat) (u : bytes) : nat :=
  match u with
  | [] => best
  | b :: u' => namelen_go (S i) (if above_sp b then S i else best) u'
  end.

Fixpoint skip_blank_comma (u : bytes) : bytes :=
  match u with
  | b :: u' => if isblank b || byte_eqb b COMMA then skip_blank_comma u' else u
  | [] => []
  end.

Definition not_comma (b : byte) : bool := negb (byte_eqb b COMMA).

Fixpoint te_loop (fuel : nat) (v : bytes) (has_chunked : bool) (h : hst) : option hst :=
  match fuel with
  | 0 => None
  | S f =>
      let v1 := skip_blank_comma v in
      let (seg, v2) := span not_comma v1 in
      let nl := namelen_go 0 0 seg in
      let name := firstn nl seg in
      let step :=
        if nl =? 0 then Some (h, has_chunked)
        else if (nl =? 7) && ci_prefix s_chunked_c name then Some (set_chunk h, true)
        else if has_chunked then None
        else if (nl =? 8) && ci_prefix s_identity_c name then Some (h, has_chunked)
        else None in
      match step with
      | None => None
      | Some (h', hc') => match v2 with [] => Some h' | _ => te_loop f v2 hc' h' end
      end
  end.

(** [Curl_compareheader] (http.c:1366) for "Connection:": the value up to
    the first CR or LF, trimmed of blanks, scanned token by token; a token
    matches if it starts with the word (any case) followed by a comma, a
    blank, a line end or the end of the value.  The scan stops at an empty
    token, so a leading comma hides the rest of the value. *)
Fixpoint cmp_tokens (fuel : nat) (w u : bytes) : bool :=
  match fuel with
  | 0 => false
  | S f =>
      (ci_prefix w u &&
       match skipn (length w) u with
       | [] => true
       | b :: _ => byte_eqb b COMMA || isblank b || isnewline b
       end) ||
      (let (tok, r) := span not_comma u in
       match tok, r with
       | _ :: _, _ :: r' =>
           (* skip blanks and commas; stop if that runs past the value *)
           cmp_tokens f w (skip_blank_comma r')
       | _, _ => false
       end)
  end.

Fixpoint trim_blanks_r (u : bytes) : bytes := rev (drop_blanks (rev u)).

Definition compareheader (hd w : bytes) : bool :=
  let v := fst (span (fun b => negb (isnewline b)) (skipn (length s_connection_c) hd)) in
  match v with
  | [] => false
  | _ => let t := trim_blanks_r (drop_blanks v) in
         (length w <=? length t) && cmp_tokens (S (length t)) w t
  end.

(** [HD_IS_AND_SAYS(hd, hdlen, "Connection:", w)]. *)
Definition conn_says (hd w : bytes) : bool :=
  ci_prefix s_connection_c hd && (length s_connection_c + length w <? length hd) && compareheader hd w.

Definition bodyless (code : nat) : bool := (100 <=? code) && (code <? 200) || (code =? 204) || (code =? 304).

(** One field line ([hd] includes its LF) through [http_header]. *)
Definition interp_line (ver code : nat) (head : bool) (h : hst) (hd : bytes) : option hst :=
  match hd with
  | [] => Some h
  | b :: _ =>
      if ci_eqb b x63 then           (* 'c': http_header_c *)
        if negb (bodyless code) && negb (h_ignore_cl h) && ci_prefix s_content_length_c hd then
          cl_loop (length hd) (skipn (length s_content_length_c) hd) h
        else if ci_prefix s_content_type_c hd && (200 <=? code) then Some h
        else if conn_says hd s_close_c then Some (set_close h true)
        else if (ver =? 10) && conn_says hd s_keep_alive_c then Some (set_close h false)
        else Some h
      else if ci_eqb b x74 then      (* 't': http_header_t *)
        if negb (bodyless code) && negb head && negb (code =? 304) && ci_prefix s_transfer_encoding_c hd then
          match te_loop (length hd) (skipn (length s_transfer_encoding_c) hd) false h with
          | None => None
          | Some h' => Some (if h_chunk h' then h' else set_te_close h')
          end
        else Some h
      else Some h
  end.

Fixpoint interp (ver code : nat) (head : bool) (h : hst) (ls : list bytes) : option hst :=
  match ls with
  | [] => Some h
  | l :: ls' =>
      match interp_line ver code head h (l ++ [LF]) with
      | Some h' => interp ver code head h' ls'
      | None => None
      end
  end.

(** The state after the status line ([http_statusline]): HTTP/1.0 closes;
    204 and 304 have size 0.  [close] is the connection's state so far. *)
Definition hst0 (ver code : nat) (close : bool) : hst :=
  mkH (if (code =? 204) || (code =? 304) then Some 0%N else None) false false (close || (ver =? 10)).

(** ** The body *)

Inductive bres := BOk (body : bytes) (trailers : list bytes) (rest : bytes) | BErr | BMore.

Fixpoint chunk_data (os : list chout) : bytes :=
  match os with
  | [] => []
  | OData b :: os' => b :: chunk_data os'
  | _ :: os' => chunk_data os'
  end.

Fixpoint chunk_trailers (os : list chout) : list bytes :=
  match os with
  | [] => []
  | OTrailer l :: os' => l :: chunk_trailers os'
  | _ :: os' => chunk_trailers os'
  end.

Definition cchunked (eof : bool) (headerline : nat) (x : bytes) : bres :=
  match chunk_run headerline (ChHex []) x with
  | (ChDone, os, r) => BOk (chunk_data os) (chunk_trailers os) r
  | (ChFailed, _, _) => BErr
  | _ => if eof then BErr else BMore
  end.

(** How the body is delimited after a final response's header section:
    [None] for no body, [Some None] for chunked, [Some (Some (Some n))] for
    a length, [Some (Some None)] for "until the connection closes". *)
Inductive framing := FNone | FChunked | FLength (n : N) | FClose.

Definition cframing (head : bool) (h : hst) : framing :=
  let size := if h_ignore_cl h || h_chunk h then None else h_size h in
  if head then FNone
  else match size with
       | Some 0%N => FNone
       | _ => if h_chunk h then FChunked
              else match size with Some n => FLength n | None => FClose end
       end.

Definition cbody (eof : bool) (headerline : nat) (f : framing) (x : bytes) : bres :=
  match f with
  | FNone => BOk [] [] x
  | FChunked => cchunked eof headerline x
  | FLength n =>
      if (N.of_nat (length x) <? n)%N then (if eof then BErr else BMore)
      else BOk (firstn (N.to_nat n) x) [] (skipn (N.to_nat n) x)
  | FClose => if eof then BOk x [] [] else BMore
  end.

(** ** A whole exchange *)

Inductive cresp :=
| CAccept (codes : list nat) (ver code : nat) (lines : list bytes) (body : bytes) (trailers : list bytes)
          (rest : bytes) (close : bool) (trunc : bool)
| CErr
| CMore.

Definition s_HEAD_c : bytes := s2b "HEAD".

Definition cons_code (k : nat) (r : cresp) : cresp :=
  match r with
  | CAccept ks v c ls b tr x cl t => CAccept (k :: ks) v c ls b tr x cl t
  | o => o
  end.

(** [close]: the connection's [close] bit from earlier responses of this
    exchange.  [head]: the request was HEAD (curl -I). *)
Fixpoint curl_go (fuel : nat) (eof head close : bool) (x : bytes) : cresp :=
  match fuel with
  | 0 => CErr
  | S f =>
      match split_lf x with
      | None =>
          (* the first line is incomplete: not HTTP at all fails at once
             ("Received HTTP/0.9 when not allowed"), else wait *)
          if eof || negb (checkprefixmax s_HTTP_slash x) then CErr else CMore
      | Some (r, x1) =>
          let hd := r ++ [LF] in
          if negb (ci_prefix s_HTTP_slash hd) then CErr
          else match cstatus hd with
          | None => CErr
          | Some (ver, code) =>
              let h0 := hst0 ver code close in
              match clines (S (length x1)) eof 0 None x1 with
              | LBad _ => CErr
              | LNeed ls => match interp ver code head h0 ls with None => CErr | Some _ => CMore end
              | LTrunc ls pend =>
                  (* Curl_http_done: success, unless all that was read
                     belongs to interim responses *)
                  match interp ver code head h0 ls with
                  | None => CErr
                  | Some h =>
                      if pend && (100 <=? code) && (code <=? 199) then CErr
                      else CAccept [] ver code ls [] [] [] true true
                  end
              | LEnd ls x2 =>
                  match interp ver code head h0 ls with
                  | None => CErr
                  | Some h =>
                      if code <? 100 then CErr
                      else if code =? 101 then
                        (* not asked for: the final response, read until the
                           connection closes *)
                        if eof then CAccept [] ver code ls x2 [] [] true false else CMore
                      else if code <? 200 then cons_code code (curl_go f eof head (h_close h) x2)
                      else
                        let close' := h_close h ||
                          (match h_size h with None => true | Some _ => false end &&
                           negb (h_chunk h) && (ver =? 11) && negb head) in
                        match cbody eof (S (length ls)) (cframing head h) x2 with
                        | BOk b tr x3 => CAccept [] ver code ls b tr x3 close' false
                        | BErr => CErr
                        | BMore => CMore
                        end
                  end
              end
          end
      end
  end.

Definition curl_resp (eof : bool) (m x : bytes) : cresp :=
  curl_go (S (length x)) eof (bytes_eqb m s_HEAD_c) false x.
