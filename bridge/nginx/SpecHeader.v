(** * ngx_http_parse_header_line: a model of the C code

    Independent of C, CompCert and VST.  Bytes are their unsigned values
    (a [Z] in [0,255]).

    C contract (nginx-1.31.10, src/http/ngx_http_parse.c; the same in 1.31.9):
      ngx_int_t ngx_http_parse_header_line(ngx_http_request_t *r,
                                           ngx_buf_t *b,
                                           ngx_uint_t allow_underscores);
    Parses one header line from [b->pos .. b->last), resuming from the state
    saved in [r] by the previous call.  Returns
      NGX_OK (0)                         one header line parsed;
      NGX_HTTP_PARSE_HEADER_DONE (1)     the empty line that ends the headers;
      NGX_AGAIN (-2)                     the buffer ended; state saved in [r];
      NGX_HTTP_PARSE_INVALID_HEADER (14) the line is malformed.
    While parsing it records, as pointers into the buffer, where the name
    and value start and end, the hash of the lowercased name, and up to 32
    lowercased name bytes in [r->lowcase_header].

    [run] mirrors the C state machine one byte at a time.  Pointers are
    offsets into one buffer [s]; the C sees [s] as [buf .. b->last).
    [Verif_header.v] proves the C code computes exactly this. *)

From Stdlib Require Import ZArith List Bool Lia.
From NginxFV Require Import SpecHash.
Import ListNotations.
Open Scope Z_scope.

Definition NGX_OK : Z := 0.
Definition NGX_AGAIN : Z := -2.
Definition HEADER_DONE : Z := 1.
Definition INVALID_HEADER : Z := 14.

Inductive pst :=
  | SStart | SName | SSpBefore | SValue | SSpAfter | SIgnore | SAlmost | SHAlmost.

(** The C enum values of [state]. *)
Definition pst_code (q : pst) : Z :=
  match q with
  | SStart => 0 | SName => 1 | SSpBefore => 2 | SValue => 3
  | SSpAfter => 4 | SIgnore => 5 | SAlmost => 6 | SHAlmost => 7
  end.

(** The static [lowcase] table: letters to lower case; digits and [-] kept;
    everything else (including [_]) maps to 0. *)
Definition lowc (c : Z) : Z :=
  if (65 <=? c) && (c <=? 90) then c + 32
  else if ((97 <=? c) && (c <=? 122)) || ((48 <=? c) && (c <=? 57)) || (c =? 45)
  then c else 0.

Definition lowcase_table : list Z := map lowc (map Z.of_nat (seq 0 256)).

(** [l] with index [i] replaced by [x]. *)
Definition upd (l : list Z) (i x : Z) : list Z :=
  firstn (Z.to_nat i) l ++ x :: skipn (Z.to_nat (i + 1)) l.

(** [s[h .. h+len)]. *)
Definition slice (s : list Z) (h len : Z) : list Z :=
  firstn (Z.to_nat len) (skipn (Z.to_nat h) s).

(** The C locals [state], [hash], [i] and the fields of [*r] the function
    writes.  [None]: the field still holds its value from before the call. *)
Record pm := PM {
  st  : pst;
  hsh : Z;              (* hash, over unbounded integers; the C is mod 2^64 *)
  idx : Z;              (* i = r->lowcase_index *)
  lc  : list Z;         (* r->lowcase_header, 32 bytes *)
  inv : option Z;       (* r->invalid_header *)
  hns : option Z;       (* r->header_name_start *)
  hne : option Z;       (* r->header_name_end *)
  hvs : option Z;       (* r->header_start *)
  hve : option Z        (* r->header_end *)
}.

Definition set_st q m  := PM q (hsh m) (idx m) (lc m) (inv m) (hns m) (hne m) (hvs m) (hve m).
Definition set_inv v m := PM (st m) (hsh m) (idx m) (lc m) (Some v) (hns m) (hne m) (hvs m) (hve m).
Definition set_hns k m := PM (st m) (hsh m) (idx m) (lc m) (inv m) (Some k) (hne m) (hvs m) (hve m).
Definition set_hne k m := PM (st m) (hsh m) (idx m) (lc m) (inv m) (hns m) (Some k) (hvs m) (hve m).
Definition set_hvs k m := PM (st m) (hsh m) (idx m) (lc m) (inv m) (hns m) (hne m) (Some k) (hve m).
Definition set_hve k m := PM (st m) (hsh m) (idx m) (lc m) (inv m) (hns m) (hne m) (hvs m) (Some k).

(** [hash = ngx_hash(0, c); r->lowcase_header[0] = c; i = 1;] *)
Definition first c m :=
  PM (st m) (hstep 0 c) 1 (upd (lc m) 0 c) (inv m) (hns m) (hne m) (hvs m) (hve m).

(** [hash = ngx_hash(hash, c); r->lowcase_header[i++] = c; i &= 31;] *)
Definition push c m :=
  PM (st m) (hstep (hsh m) c) ((idx m + 1) mod 32) (upd (lc m) (idx m) c)
     (inv m) (hns m) (hne m) (hvs m) (hve m).

(** [hash = 0; i = 0; r->invalid_header = 1;] *)
Definition reset m :=
  PM (st m) 0 0 (lc m) (Some 1) (hns m) (hne m) (hvs m) (hve m).

(** The IIS check [p - r->header_name_start == 4 &&
    ngx_strncmp(r->header_name_start, "HTTP", 4) == 0] at offset [k]. *)
Definition http_line (s : list Z) (k : Z) (m : pm) : bool :=
  match hns m with
  | Some h => (k - h =? 4) && (if list_eq_dec Z.eq_dec (slice s h 4) [72; 84; 84; 80] then true else false)
  | None => false
  end.

(** Result of one iteration: continue the loop, [goto done],
    [goto header_done], or [return NGX_HTTP_PARSE_INVALID_HEADER]. *)
Inductive res := RCont (m : pm) | RDone (m : pm) | RHDone (m : pm) | RInval (m : pm).

(** One iteration of the [for] loop, on byte [c] at offset [k].  [au]:
    [allow_underscores != 0]; [up]: [r->upstream != NULL]. *)
Definition step (au up : bool) (s : list Z) (k c : Z) (m : pm) : res :=
  match st m with
  | SStart =>
      let m := set_inv 0 (set_hns k m) in
      if c =? 13 then RCont (set_st SHAlmost (set_hve k m))
      else if c =? 10 then RHDone (set_hve k m)
      else
        let m := set_st SName m in
        if negb (lowc c =? 0) then RCont (first (lowc c) m)
        else if c =? 95 then (if au then RCont (first c m) else RCont (reset m))
        else if (c <=? 32) || (c =? 127) || (c =? 58) then RInval (set_hve k m)
        else RCont (reset m)
  | SName =>
      if negb (lowc c =? 0) then RCont (push (lowc c) m)
      else if c =? 95 then (if au then RCont (push c m) else RCont (set_inv 1 m))
      else if c =? 58 then RCont (set_st SSpBefore (set_hne k m))
      else if (c =? 47) && up && http_line s k m then RCont (set_st SIgnore m)
      else if (c <=? 32) || (c =? 127) then RInval (set_hve k m)
      else RCont (set_inv 1 m)
  | SSpBefore =>
      if c =? 32 then RCont m
      else if c =? 13 then RCont (set_st SAlmost (set_hve k (set_hvs k m)))
      else if c =? 10 then RDone (set_hve k (set_hvs k m))
      else if c =? 0 then RInval (set_hve k m)
      else RCont (set_st SValue (set_hvs k m))
  | SValue =>
      if c =? 32 then RCont (set_st SSpAfter (set_hve k m))
      else if c =? 13 then RCont (set_st SAlmost (set_hve k m))
      else if c =? 10 then RDone (set_hve k m)
      else if c =? 0 then RInval (set_hve k m)
      else RCont m
  | SSpAfter =>
      if c =? 32 then RCont m
      else if c =? 13 then RCont (set_st SAlmost m)
      else if c =? 10 then RDone m
      else if c =? 0 then RInval (set_hve k m)
      else RCont (set_st SValue m)
  | SIgnore => if c =? 10 then RCont (set_st SStart m) else RCont m
  | SAlmost => if c =? 10 then RDone m else if c =? 13 then RCont m else RInval m
  | SHAlmost => if c =? 10 then RHDone m else RInval m
  end.

(** How a call ends.  [OAgain]: the buffer ran out.  [ODone k] /
    [OHDone k]: the line ended with the LF at offset [k]. *)
Inductive out := OAgain (m : pm) | ODone (k : Z) (m : pm) | OHDone (k : Z) (m : pm)
               | OInval (m : pm).

Fixpoint run (au up : bool) (s : list Z) (k : Z) (l : list Z) (m : pm) : out :=
  match l with
  | [] => OAgain m
  | c :: l' =>
      match step au up s k c m with
      | RCont m' => run au up s (k + 1) l' m'
      | RDone m' => ODone k m'
      | RHDone m' => OHDone k m'
      | RInval m' => OInval m'
      end
  end.

(** The state saved in [*r] by the previous call: [r->state], [header_hash],
    [lowcase_index], [lowcase_header], and (only read in [sw_name]) the
    offset of [header_name_start]. *)
Definition init (st0 : pst) (h0 i0 : Z) (lc0 : list Z) (hs0 : Z) : pm :=
  PM st0 h0 i0 lc0 None
     (match st0 with SName => Some hs0 | _ => None end) None None None.

(** The call on buffer [s] with [b->pos] at offset [pos]. *)
Definition parse (au up : bool) (s : list Z) (pos : Z) (m0 : pm) : out :=
  run au up s pos (skipn (Z.to_nat pos) s) m0.

Definition ret_code (o : out) : Z :=
  match o with
  | OAgain _ => NGX_AGAIN | ODone _ _ => NGX_OK
  | OHDone _ _ => HEADER_DONE | OInval _ => INVALID_HEADER
  end.

Definition out_m (o : out) : pm :=
  match o with OAgain m | ODone _ m | OHDone _ m | OInval m => m end.

(** ** Sanity checks *)

From Stdlib Require Import String Ascii.
Definition str (s : string) : list Z :=
  map (fun c => Z.of_N (N_of_ascii c)) (list_ascii_of_string s).
(** Rocq strings have no escapes: [CR], [LF] and [NUL] are spelled out. *)
Definition CR : string := String (ascii_of_nat 13) EmptyString.
Definition LF : string := String (ascii_of_nat 10) EmptyString.
Definition NUL : string := String (ascii_of_nat 0) EmptyString.
Local Open Scope string_scope.

Definition lc0 : list Z := repeat 0 32.
Definition fresh : pm := init SStart 0 0 lc0 0.
Definition ex_p (s : string) (up : bool) : out := parse false up (str s) 0 fresh.
Definition ex_pu (s : string) (up : bool) : out := parse true up (str s) 0 fresh.

(** Where the pointers end up, the result, and the name hash. *)
Definition summary (o : out) :=
  (ret_code o, hns (out_m o), hne (out_m o), hvs (out_m o), hve (out_m o),
   inv (out_m o), hsh (out_m o), idx (out_m o)).

Example ex_host :
  summary (ex_p ("Host: a.b" ++ CR ++ LF) false) =
  (NGX_OK, Some 0, Some 4, Some 6, Some 9, Some 0, hash (str "host"), 4).
Proof. reflexivity. Qed.

Example ex_host_pos : match ex_p ("Host: a.b" ++ CR ++ LF) false with ODone k _ => k = 10 | _ => False end.
Proof. reflexivity. Qed.

Example ex_trailing_sp :
  summary (ex_p ("X:  v  w  " ++ LF) false) =
  (NGX_OK, Some 0, Some 1, Some 4, Some 8, Some 0, hash (str "x"), 1).
Proof. reflexivity. Qed.

Example ex_empty_value :
  summary (ex_p ("X:" ++ CR ++ LF) false) = (NGX_OK, Some 0, Some 1, Some 2, Some 2, Some 0, hash (str "x"), 1).
Proof. reflexivity. Qed.

(** A name ended by CR or LF, without a ':', is invalid (1.31.9+). *)
Example ex_no_colon : ret_code (ex_p ("Xy" ++ CR ++ LF) false) = INVALID_HEADER.
Proof. reflexivity. Qed.
Example ex_no_colon_lf : ret_code (ex_p ("Xy" ++ LF) false) = INVALID_HEADER.
Proof. reflexivity. Qed.
Example ex_no_colon_hve : hve (out_m (ex_p ("Xy" ++ CR ++ LF) false)) = Some 2.
Proof. reflexivity. Qed.

Example ex_end : summary (ex_p (CR ++ LF) false) = (HEADER_DONE, Some 0, None, None, Some 0, Some 0, 0, 0).
Proof. reflexivity. Qed.

Example ex_again : ret_code (ex_p "Host: a" false) = NGX_AGAIN.  Proof. reflexivity. Qed.
Example ex_space_name : ret_code (ex_p ("Ho st: a" ++ CR ++ LF) false) = INVALID_HEADER. Proof. reflexivity. Qed.
Example ex_colon_first : ret_code (ex_p (":a: b" ++ CR ++ LF) false) = INVALID_HEADER. Proof. reflexivity. Qed.
Example ex_bare_cr : ret_code (ex_p ("a: b" ++ CR ++ "c" ++ LF) false) = INVALID_HEADER. Proof. reflexivity. Qed.
Example ex_nul_value : ret_code (ex_p ("a: b" ++ NUL ++ LF) false) = INVALID_HEADER.
Proof. reflexivity. Qed.

(** Underscores: kept in the key when allowed, otherwise the header is
    marked invalid and the [_] is left out of the hash. *)
Example ex_us_allowed :
  summary (ex_pu ("a_b: c" ++ LF) false) = (NGX_OK, Some 0, Some 3, Some 5, Some 6, Some 0, hash (str "a_b"), 3).
Proof. reflexivity. Qed.
Example ex_us_denied :
  summary (ex_p ("a_b: c" ++ LF) false) = (NGX_OK, Some 0, Some 3, Some 5, Some 6, Some 1, hash (str "ab"), 2).
Proof. reflexivity. Qed.

(** Other bytes above 0x20 are accepted in a name, marked invalid. *)
Example ex_at :
  summary (ex_p ("a@b: c" ++ LF) false) = (NGX_OK, Some 0, Some 3, Some 5, Some 6, Some 1, hash (str "ab"), 2).
Proof. reflexivity. Qed.

(** IIS duplicate status line: skipped for upstream responses only. *)
Example ex_iis_up : ret_code (ex_p ("HTTP/1.1 200 OK" ++ CR ++ LF ++ "X: y" ++ CR ++ LF) true) = NGX_OK.
Proof. reflexivity. Qed.
Example ex_iis_up_hns : hns (out_m (ex_p ("HTTP/1.1 200 OK" ++ CR ++ LF ++ "X: y" ++ CR ++ LF) true)) = Some 17.
Proof. reflexivity. Qed.
Example ex_iis_client : ret_code (ex_p ("HTTP/1.1 200 OK" ++ CR ++ LF ++ "X: y" ++ CR ++ LF) false) = INVALID_HEADER.
Proof. reflexivity. Qed.
