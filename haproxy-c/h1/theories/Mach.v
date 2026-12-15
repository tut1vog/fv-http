(** * The label machine of [h1_headers_to_hdr_list]

    One state per label of the C function, one transition per run of C
    code from a label to the next [goto].  The machine reads the buffer
    as the C code does (signed chars, the class table, offsets from the
    start of the buffer), so that each transition is checked against the
    Clight code by symbolic execution ([Rq]), and the machine is compared
    with the protocol models separately (pure Coq).

    Profile: the request side of a frontend with the default settings,
    [h1m] as [h1m_init_req] leaves it plus [H1_MF_NO_PHDR] and
    [H1_MF_CLEAN_CONN_HDR] (mux_h1.c), so [err_pos = -2]; a path that
    needs another setting ends in [Unsup], and the C proof claims nothing
    there. *)

From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Steps Run Ist Glob Callee.
Import ListNotations.
Local Open Scope Z_scope.

Inductive lbl :=
| RqBefore | RqBeforeCr | RqMeth | RqMethSp | RqUri | RqUri2 | RqUriSp | RqVer
| Req09Uri | Req09UriE | Req09Ver | RqLineEol | RqLineEnd | InvalidChar
| HdrFirst | LastLf | Ood | Invalid | Full | Unsup.

Definition lbl_id (L : lbl) : ident :=
  match L with
  | RqBefore => _http_msg_rqbefore | RqBeforeCr => _http_msg_rqbefore_cr
  | RqMeth => _http_msg_rqmeth | RqMethSp => _http_msg_rqmeth_sp
  | RqUri => _http_msg_rquri | RqUri2 => _http_msg_rquri2 | RqUriSp => _http_msg_rquri_sp
  | RqVer => _http_msg_rqver | Req09Uri => _http_msg_req09_uri | Req09UriE => _http_msg_req09_uri_e
  | Req09Ver => _http_msg_req09_ver | RqLineEol => _http_msg_rqline_eol
  | RqLineEnd => _http_msg_rqline_end | InvalidChar => _invalid_char
  | HdrFirst => _http_msg_hdr_first | LastLf => _http_msg_last_lf
  | Ood => _http_msg_ood | Invalid => _http_msg_invalid | Full => _http_output_full
  | Unsup => _restart
  end.

(** The start line pointers [sl.rq]: offsets in the buffer, lengths, and
    the method once [find_http_meth] has run. *)
Record sls := mkSl { mp : Z; ml : Z; up : Z; ul : Z; vp : Z; vl : Z; meth : option Z }.

Record rq := mkRq {
  st : Z;          (* the [state] variable *)
  pi : Z;          (* [ptr], from the start of the buffer *)
  sk : Z;          (* [skip]; [start] is at the same offset *)
  sol : Z; hc : Z; (* [sol], [hdr_count] *)
  sl : sls;
  flags : int;     (* [h1m->flags] *)
  found : int; fixed : int  (* [http_hdng_chk] *)
}.

Definition set_st (s : rq) z := mkRq z (pi s) (sk s) (sol s) (hc s) (sl s) (flags s) (found s) (fixed s).
Definition set_pi (s : rq) z := mkRq (st s) z (sk s) (sol s) (hc s) (sl s) (flags s) (found s) (fixed s).
Definition set_sl (s : rq) l := mkRq (st s) (pi s) (sk s) (sol s) (hc s) l (flags s) (found s) (fixed s).
Definition set_sol (s : rq) z := mkRq (st s) (pi s) (sk s) z (hc s) (sl s) (flags s) (found s) (fixed s).
Definition set_flags (s : rq) f := mkRq (st s) (pi s) (sk s) (sol s) (hc s) (sl s) f (found s) (fixed s).
Definition set_hd (s : rq) fo fx := mkRq (st s) (pi s) (sk s) (sol s) (hc s) (sl s) (flags s) fo fx.

Definition sl_m (l : sls) p q := mkSl p q (up l) (ul l) (vp l) (vl l) (meth l).
Definition sl_u (l : sls) p q := mkSl (mp l) (ml l) p q (vp l) (vl l) (meth l).
Definition sl_v (l : sls) p q := mkSl (mp l) (ml l) (up l) (ul l) p q (meth l).
Definition sl_meth (l : sls) z := mkSl (mp l) (ml l) (up l) (ul l) (vp l) (vl l) (Some z).

Section MACH.
Variable x : list byte.      (* the buffer, from [start] to [stop] *)
Variable hnum : int.         (* [hdr_num] *)
Variable rules : int.        (* [http_hdng_chk.rules] *)

Definition nb : Z := Z.of_nat (length x).
Definition bat (i : Z) : byte := nth (Z.to_nat i) x Byte.zero.
Definition sgn (i : Z) : Z := Byte.signed (bat i).
(** [http_char_classes[(uint8_t)c] & k] *)
Definition cls (i k : Z) : bool := negb (Int.eq (Int.and (Int.repr (ccv (bat i))) (Int.repr k)) Int.zero).
Definition sub (p l : Z) : list byte := firstn (Z.to_nat l) (skipn (Z.to_nat p) x).

(** [EAT_AND_JUMP_OR_RETURN(ptr, end, more, http_msg_ood, state, where)] *)
Definition eat (L : lbl) (w : Z) (s : rq) : lbl * rq :=
  if pi s + 1 <? nb then (L, set_pi s (pi s + 1)) else (Ood, set_st (set_pi s (pi s + 1)) w).

(** [http_msg_rqline_eol] (skip_update is 0) *)
Definition rqline_eol (s : rq) : lbl * rq :=
  let l := sl s in
  let f1 := if (vl l =? 8) && ((49 <? sgn (vp l + 5)) || ((sgn (vp l + 5) =? 49) && (49 <=? sgn (vp l + 7))))
            then Int.or (flags s) (Int.repr 16) else flags s in
  let s1 := set_flags s f1 in
  if negb (Int.ltu (Int.repr (hc s)) hnum) then (Full, set_st s1 6)
  else if Int.eq (Int.and f1 (Int.repr 1024)) Int.zero then (Unsup, s1)
  else if negb (Int.ltu (Int.repr (hc s)) hnum) then (Full, set_st s1 6)
  else
    let s2 := set_sol s1 (pi s - sk s) in
    if sgn (pi s) =? 13 then eat RqLineEnd 7 s2 else (RqLineEnd, s2).

(** [http_msg_rquri2]; [err_pos] is -2, so '#' and bytes >= 128 go to [invalid_char]. *)
Definition rquri2 (s : rq) : lbl * rq :=
  let i := pi s in
  if (sgn i - 33) mod 256 <=? 93 then
    if sgn i =? 35 then (InvalidChar, s) else eat RqUri2 4 s
  else if cls i 8 then eat RqUriSp 5 (set_sl s (sl_u (sl s) (up (sl s)) (i - up (sl s))))
  else if 128 <=? Byte.unsigned (bat i) then (InvalidChar, s)
  else if cls i 16 then (Req09UriE, s)
  else (Invalid, set_st s 4).

Definition rstep (L : lbl) (s : rq) : lbl * rq :=
  let i := pi s in
  let l := sl s in
  match L with
  | RqBefore =>
      if cls i 32 then
        (RqMeth, mkRq 2 i i 0 0 (sl_m l i (ml l)) (flags s) (found s) (fixed s))
      else if negb (cls i 16) then (Invalid, set_st s 0)
      else if sgn i =? 10 then eat RqBefore 0 s
      else eat RqBeforeCr 1 s
  | RqBeforeCr =>
      if negb (sgn i =? 10) then (Invalid, set_st s 1) else eat RqBefore 0 s
  | RqMeth =>
      if cls i 32 then
        if islower_z (Byte.unsigned (bat i)) then
          let '(fo, fx, r) := harden rules (found s) (fixed s) (Int.repr 2) in
          let s1 := set_hd s fo fx in
          if negb (Int.eq r Int.zero) then (Invalid, set_st s1 2) else eat RqMeth 2 s1
        else eat RqMeth 2 s
      else if cls i 8 then
        eat RqMethSp 3 (set_sl s (sl_meth (sl_m l (mp l) (i - mp l)) (fmeth (sub (sk s) (i - mp l)))))
      else if cls i 16 then
        (RqLineEol, set_sl s (sl_v (sl_u (sl_meth (sl_m l (mp l) (i - mp l)) (fmeth (sub (mp l) (i - mp l)))) i 0) i 0))
      else (Invalid, set_st s 2)
  | RqMethSp =>
      if negb (cls i 4) then (RqUri, set_sl s (sl_u l i (ul l)))
      else if cls i 8 then eat RqMethSp 3 s
      else (Req09Uri, s)
  | Req09Uri => (RqLineEol, set_sl s (sl_v (sl_u l i 0) i 0))
  | Req09UriE => (RqLineEol, set_sl s (sl_v (sl_u l (up l) (i - up l)) i 0))
  | Req09Ver => (RqLineEol, set_sl s (sl_v l i 0))
  | RqUri => if nb <=? i then (Ood, set_st s 4) else rquri2 s
  | RqUri2 => rquri2 s
  | InvalidChar => (Invalid, set_st s 4)
  | RqUriSp =>
      if negb (cls i 4) then (RqVer, set_sl s (sl_v l i (vl l)))
      else if cls i 8 then eat RqUriSp 5 s
      else (Req09Ver, s)
  | RqVer =>
      if cls i 64 then eat RqVer 6 s
      else if cls i 16 then rqline_eol (set_sl s (sl_v l (vp l) (i - vp l)))
      else (Invalid, set_st s 6)
  | RqLineEol => rqline_eol s
  | RqLineEnd =>
      if vl l =? 0 then (LastLf, s)
      else if negb (sgn i =? 10) then (Invalid, set_st s 7)
      else eat HdrFirst 16 s
  | _ => (L, s)
  end.

End MACH.
