(** * curl 8.24.0: functional specifications of small C functions

    Each definition here follows one C function or macro of curl 8.24.0
    (tag curl-8_24_0, commit e84766b6) closely enough to be its
    specification: [CurlResp.v] builds the model of the whole response
    reader on top of them, and the VST proofs in [vst/] show that the C
    code computes them.  The file needs only the Rocq standard library and
    [Bytes.v], so that the VST development, which uses another Rocq
    version, compiles it as it is.

    C strings: curl's parsers read NUL-terminated buffers.  A [bytes] value
    stands for the buffer before its terminator; reading past its end
    yields NUL ([at]).

    Paths are relative to lib/ in the curl tree. *)

From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes.
Import ListNotations.

(** ** Character classes (curl_ctype.h) *)

Definition NUL : byte := x00.

(** [ISBLANK]: SP or HTAB. *)
Definition isblank (b : byte) : bool := is_sp_htab b.
(** [ISNEWLINE]: CR or LF. *)
Definition isnewline (b : byte) : bool := byte_eqb b CR || byte_eqb b LF.
Definition isdigit (b : byte) : bool := (48 <=? bnat b) && (bnat b <=? 57).
Definition isxdigit (b : byte) : bool :=
  isdigit b || ((65 <=? bnat b) && (bnat b <=? 70)) || ((97 <=? bnat b) && (bnat b <=? 102)).

(** The byte at index [i] of a C string. *)
Definition at_ (u : bytes) (i : nat) : byte := nth i u NUL.

(** Drop leading SP/HTAB ([curlx_str_passblanks]). *)
Fixpoint drop_blanks (u : bytes) : bytes :=
  match u with b :: u' => if isblank b then drop_blanks u' else u | [] => [] end.

(** ** [curl_strnequal] (strequal.c) on a literal prefix

    [curl_strnequal(p, u, length p)]: ASCII case-insensitive, and a NUL in
    [u] never equals a byte of the literal. *)
Definition ci_eqb (a b : byte) : bool := byte_eqb (lower_byte a) (lower_byte b).

Fixpoint ci_prefix (p u : bytes) : bool :=
  match p, u with
  | [], _ => true
  | a :: p', b :: u' => ci_eqb a b && ci_prefix p' u'
  | _ :: _, [] => false
  end.

(** [checkprefixmax(prefix, plen, buffer, blen)] (http.c:2972): compare at
    most [blen] bytes. *)
Definition checkprefixmax (p u : bytes) : bool := ci_prefix (firstn (length u) p) u.

(** ** [str_num_base] (curlx/strparse.c): an unsigned number in base 10 or
    16, at most [max].  Digits are read greedily; a value above [max] is
    [STRE_OVERFLOW], no digit at all [STRE_NO_NUM].  Leading zeros count
    like any digit. *)
Inductive numres := NumOk (n : N) (rest : bytes) | NumNoNum | NumOverflow.

Definition digit_ok (base : N) (b : byte) : bool :=
  if (base =? 16)%N then isxdigit b else isdigit b.

Definition hexval (b : byte) : N :=
  let n := bnat b in
  N.of_nat (if n <=? 57 then n - 48 else if n <=? 70 then n - 55 else n - 87).

Definition digits_value (base : N) (u : bytes) : N :=
  fold_left (fun acc b => (acc * base + hexval b)%N) u 0%N.

Definition str_num_base (base max : N) (u : bytes) : numres :=
  let (ds, rest) := span (digit_ok base) u in
  match ds with
  | [] => NumNoNum
  | _ => if (max <? digits_value base ds)%N then NumOverflow else NumOk (digits_value base ds) rest
  end.

(** [CURL_OFF_T_MAX] with a 64-bit [curl_off_t]. *)
Definition OFF_T_MAX : N := 9223372036854775807%N.

(** [curlx_str_numblanks]: blanks, then a decimal number up to
    [CURL_OFF_T_MAX]. *)
Definition str_numblanks (u : bytes) : numres := str_num_base 10 OFF_T_MAX (drop_blanks u).

(** ** [Curl_verify_header] (http.c:3697)

    [hd] is a whole header line, terminator included ([hdlen] bytes);
    [headerline] counts the lines of the header section so far, the
    status line being 1.  A CR may stand only at index [hdlen - 2] or
    later (for a line ending in CRLF, right before the LF); there must be
    no NUL; a field line needs a colon somewhere, except that a line
    starting with SP/HTAB after the first field line is taken as a
    continuation.  The C computes [hdlen - 2] in [size_t], so below two
    bytes any CR is refused. *)
Fixpoint index_of (c : byte) (u : bytes) : option nat :=
  match u with
  | [] => None
  | b :: u' => if byte_eqb b c then Some 0 else option_map S (index_of c u')
  end.

Definition verify_header (hd : bytes) (headerline : nat) : bool :=
  let hdlen := length hd in
  let cr_ok := match index_of CR hd with
               | Some i => negb ((hdlen <? 2) || (i + 2 <? hdlen))
               | None => true
               end in
  cr_ok && negb (existsb (byte_eqb NUL) hd) &&
  ((headerline <? 2) || (isblank (at_ hd 0) && (2 <? headerline)) || existsb (byte_eqb COLON) hd).

(** ** The chunked decoder ([httpchunk_readwrite], http_chunks.c:108)

    One state per [enum ChunkyState]; [ChHex] carries [hexbuffer] (its
    length is [hexindex]), [ChLf] and [ChData] the chunk size left to
    read ([datasize]), [ChTrailer] the trailer line read so far.

    [chunk_iter] is one iteration of the [while(blen)] loop on the byte
    [*buf]: the new state, whether the byte was consumed, and what was
    written to the next writer (a body byte, or a trailer line, which the
    C passes to [Curl_verify_header] first).  Options at their defaults:
    no [--raw] ([http_te_skip]), body not ignored. *)

Inductive chst :=
| ChHex (hex : bytes)
| ChLf (size : N)
| ChData (left : N)
| ChPostLf
| ChTrailer (tr : bytes)
| ChTrailerCr
| ChTrailerPostCr
| ChStop
| ChDone
| ChFailed.

Inductive chout := ONone | OData (b : byte) | OTrailer (line : bytes).

(** [CHUNK_MAXNUM_LEN] (http_chunks.h:40) and [DYN_H1_TRAILER]
    (curlx/dynbuf.h:75).  A [dynbuf] refuses to grow to [toobig] bytes
    counting the terminating NUL. *)
Definition CHUNK_MAXNUM_LEN : nat := 17.
Definition DYN_H1_TRAILER : nat := 4096.

Definition chunk_iter (headerline : nat) (st : chst) (c : byte) : chst * bool * chout :=
  match st with
  | ChHex hex =>
      if isxdigit c then
        if CHUNK_MAXNUM_LEN <=? length hex then (ChFailed, false, ONone)
        else (ChHex (hex ++ [c]), true, ONone)
      else
        match hex with
        | [] => (ChFailed, false, ONone)
        | _ => match str_num_base 16 OFF_T_MAX hex with
               | NumOk n _ => (ChLf n, false, ONone)
               | _ => (ChFailed, false, ONone)
               end
        end
  | ChLf n =>
      if byte_eqb c LF then
        if (n =? 0)%N then (ChTrailer [], true, ONone) else (ChData n, true, ONone)
      else (ChLf n, true, ONone)
  | ChData k =>
      if (k =? 1)%N then (ChPostLf, true, OData c) else (ChData (k - 1), true, OData c)
  | ChPostLf =>
      if byte_eqb c LF then (ChHex [], true, ONone)
      else if byte_eqb c CR then (ChPostLf, true, ONone)
      else (ChFailed, false, ONone)
  | ChTrailer tr =>
      if isnewline c then
        match tr with
        | [] => (ChTrailerPostCr, false, ONone)
        | _ =>
            if DYN_H1_TRAILER <? length tr + 3 then (ChFailed, false, ONone)
            else if verify_header (tr ++ [CR; LF]) headerline
            then (ChTrailerCr, negb (byte_eqb c LF), OTrailer (tr ++ [CR; LF]))
            else (ChFailed, false, ONone)
        end
      else if DYN_H1_TRAILER <? length tr + 2 then (ChFailed, false, ONone)
      else (ChTrailer (tr ++ [c]), true, ONone)
  | ChTrailerCr =>
      if byte_eqb c LF then (ChTrailerPostCr, true, ONone) else (ChFailed, false, ONone)
  | ChTrailerPostCr =>
      if negb (isnewline c) then (ChTrailer [], false, ONone)
      else if byte_eqb c CR then (ChStop, true, ONone)
      else (ChStop, false, ONone)
  | ChStop =>
      if byte_eqb c LF then (ChDone, true, ONone) else (ChFailed, false, ONone)
  | ChDone => (ChDone, false, ONone)
  | ChFailed => (ChFailed, false, ONone)
  end.

(** At most three iterations in a row do not consume their byte
    (TRAILER -> POSTCR -> STOP, or POSTCR -> TRAILER -> TRAILER_CR), so a
    byte is always consumed within four, unless the decoder stops. *)
Definition stopped (st : chst) : bool :=
  match st with ChDone | ChFailed => true | _ => false end.

Fixpoint chunk_byte_go (fuel : nat) (headerline : nat) (st : chst) (c : byte) (acc : list chout)
  : chst * list chout :=
  match fuel with
  | 0 => (ChFailed, acc)
  | S f =>
      if stopped st then (st, acc)
      else
        let '(st', used, o) := chunk_iter headerline st c in
        let acc' := match o with ONone => acc | _ => acc ++ [o] end in
        if used then (st', acc') else chunk_byte_go f headerline st' c acc'
  end.

(** The decoder on one byte: the state after it is consumed (or the
    decoder stopped on it), and what it wrote. *)
Definition chunk_byte (headerline : nat) (st : chst) (c : byte) : chst * list chout :=
  chunk_byte_go 4 headerline st c [].

(** The decoder on a whole buffer: the final state, the outputs, and the
    bytes left over once it stopped ([ChDone]: "Leftovers after
    chunking"). *)
Fixpoint chunk_run (headerline : nat) (st : chst) (x : bytes) : chst * list chout * bytes :=
  match x with
  | [] => (st, [], [])
  | c :: x' =>
      if stopped st then (st, [], x)
      else
        let '(st1, o1) := chunk_byte headerline st c in
        let '(st2, o2, r) := chunk_run headerline st1 x' in
        (st2, o1 ++ o2, r)
  end.

(** ** What the field lines say about framing ([struct SingleRequest]
    and the close bit of [struct connectdata]) *)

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
