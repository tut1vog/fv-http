(** * The label machine: [http_msg_complete_header]

    The block that ends a header line: it trims the value, then (in a
    [do { ... } while (0)]) drops or checks the field, calls the parsers of
    Transfer-Encoding, Content-Length, Connection and Upgrade, checks Host,
    and appends the field to [hdr[]]; then it looks at the first byte of
    the next line.

    The four list parsers are long functions of their own.  Here they are
    abstract: [ccs] gives what each returns and writes, as functions of
    the bytes of the value and of the state they read, and the Clight
    proof of this block ([HdC]) assumes that each C function behaves as
    its entry in [ccs] says (the hypotheses of section [HC]).  The
    relation between these functions and the models of [HapHeaders] is a
    separate, pure statement. *)

From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Steps Run Ist Glob Callee Mach MachH.
Import ListNotations.
Local Open Scope Z_scope.

(** What the callees do, on the bytes of the value [v]. *)
Record ccs := mkCcs {
  (** [h1_parse_xfer_enc_header(h1m, v)]: return value, [h1m->flags]. *)
  te_c : list byte -> int -> Z * int;
  (** [http_parse_cont_len_header(&v, &body_len, not_first)], given the
      [http_hdng_chk] rules, found and fixed: return value, [body_len],
      [v.ptr] (offset from the old one), [v.len], found, fixed. *)
  cl_c : list byte -> int64 -> Z -> int -> int -> int -> Z * int64 * Z * Z * int * int;
  (** [h1_parse_connection_header(h1m, &v)], given [h1m->flags]: the new
      flags, [v.len], and the bytes of the old value afterwards (the
      function rewrites them in place). *)
  conn_c : list byte -> int -> int * Z * list byte;
  (** [h1_parse_upgrade_header(h1m, &v)], given flags, rules, found and
      fixed: flags, [v.len], the bytes of the old value, found, fixed. *)
  upg_c : list byte -> int -> int -> int -> int -> int * Z * list byte * int * int;
  (** [http_authority_has_forbidden_char(v)] is not 0. *)
  auth_c : list byte -> bool
}.

Definition sub (x : list byte) (a l : Z) : list byte := firstn (Z.to_nat l) (skipn (Z.to_nat a) x).
Definition rplc (x : list byte) (a : Z) (ys : list byte) : list byte :=
  firstn (Z.to_nat a) x ++ ys ++ skipn (Z.to_nat a + length ys) x.

Definition s_te : list byte := s2bytes [116;114;97;110;115;102;101;114;45;101;110;99;111;100;105;110;103].
Definition s_cl : list byte := s2bytes [99;111;110;116;101;110;116;45;108;101;110;103;116;104].
Definition s_conn : list byte := s2bytes [99;111;110;110;101;99;116;105;111;110].
Definition s_upg : list byte := s2bytes [117;112;103;114;97;100;101].
Definition s_host : list byte := s2bytes [104;111;115;116].

Definition has_us_b (n : list byte) : bool := existsb (fun b => Z.eqb (Byte.signed b) 95) n.

Definition iand (a : int) (k : Z) : bool := negb (Int.eq (Int.and a (Int.repr k)) Int.zero).

Definition hset_fl (s : hs) fl := mkHs (hpi s) (hsol s) (hcol s) (hsov s) (heol s) (hhc s) (hst s) fl (hfound s) (hfixed s) (hidx s) (hl s) (hcl s) (hbl s).
Definition hset_len (s : hs) l := mkHs (hpi s) (hsol s) (hcol s) (hsov s) (heol s) (hhc s) (hst s) (hflags s) (hfound s) (hfixed s) (hidx s) (hl s) l l.
Definition hset_idx (s : hs) i := mkHs (hpi s) (hsol s) (hcol s) (hsov s) (heol s) (hhc s) (hst s) (hflags s) (hfound s) (hfixed s) i (hl s) (hcl s) (hbl s).
Definition hadd (s : hs) (h : hdrent) := mkHs (hpi s) (hsol s) (hcol s) (hsov s) (heol s) (hhc s + 1) (hst s) (hflags s) (hfound s) (hfixed s) (hidx s) (hl s ++ [h]) (hcl s) (hbl s).

Section MACHC.
Variable cc : ccs.
Variable sk : Z.
Variable rules : int.
Variable h1st : int.
Variable hnum : int.

(** [while (sov < eol && HTTP_IS_LWS(start[sov])) sov++] *)
Fixpoint trim1 (x : list byte) (f : nat) (i e : Z) : Z :=
  match f with
  | O => i
  | S f' => if (i <? e) && cls x (sk + i) 4 then trim1 x f' (i + 1) e else i
  end.

(** [while (eol - 1 > sov && HTTP_IS_LWS(start[eol - 1])) eol--] *)
Fixpoint trim2 (x : list byte) (f : nat) (e i : Z) : Z :=
  match f with
  | O => e
  | S f' => if (i <? e - 1) && cls x (sk + e - 1) 4 then trim2 x f' (e - 1) i else e
  end.

(** How the [do { } while (0)] ends. *)
Inductive dres := DSkip (s : hs) (x : list byte) | DAdd (s : hs) (x : list byte) (v : Z * Z) | DOut (L : hlbl) (s : hs) (x : list byte).

(** From the check of unregistered names to [http_set_hdr]. *)
Definition hchain (x : list byte) (s : hs) (np nl vp vl : Z) : dres :=
  let nm := sub x np nl in
  let vb := sub x vp vl in
  (* unregistered names: not in the profile *)
  if negb (Int.eq h1st (Int.repr 29)) && iand rules 64 then DOut HUnsup s x else
  if Int.eq h1st (Int.repr 29) && iand rules 128 then DOut HUnsup s x else
  if ieqb nm s_te then
    let rf := te_c cc vb (hflags s) in
    let s := hset_fl s (snd rf) in
    if Int.lt (Int.repr (fst rf)) (Int.repr 0) then DOut HInvalid (hset_pi (hset_st s 24) vp) x
    else if Int.eq (Int.repr (fst rf)) (Int.repr 0) then DSkip s x else DAdd s x (vp, vl)
  else if ieqb nm s_cl then
    let '(r, bl, off, len, fo, fx) :=
      cl_c cc vb (hbl s) (if iand (hflags s) 1 then 1 else 0) rules (hfound s) (hfixed s) in
    let s := hset_hd s fo fx in
    if Int.lt (Int.repr r) (Int.repr 0) then DOut HInvalid (hset_pi (hset_st s 24) (vp + off)) x
    else if Int.eq (Int.repr r) (Int.repr 0) then DSkip s x
    else DAdd (hset_len (hset_fl s (Int.or (hflags s) Int.one)) bl) x (vp + off, len)
  else if ieqb nm s_conn then
    let '(fl, len, ys) := conn_c cc vb (hflags s) in
    let s := hset_fl s fl in
    let x := rplc x vp ys in
    if Int64.eq (Int64.repr len) Int64.zero then DSkip s x else DAdd s x (vp, len)
  else if ieqb nm s_upg then
    let '(fl, len, ys, fo, fx) := upg_c cc vb (hflags s) rules (hfound s) (hfixed s) in
    let s := hset_hd (hset_fl s fl) fo fx in
    let x := rplc x vp ys in
    if Int64.eq (Int64.repr len) Int64.zero then DSkip s x else DAdd s x (vp, len)
  else if negb (iand (hflags s) 4) && ieqb nm s_host then
    if hidx s =? -1 then
      let s := hset_idx s (hhc s) in
      if auth_c cc vb then DOut HInvalid (hset_pi (hset_st s 24) vp) x else DAdd s x (vp, vl)
    else
      let '(_, _, hp, hln) := nth (Z.to_nat (hidx s)) (hl s) (0, 0, 0, 0) in
      if negb (ieqb vb (sub x hp hln)) then DOut HInvalid (hset_pi (hset_st s 24) vp) x
      else
        let '(s, r) := hharden rules s 1 in
        if r then DOut HInvalid (hset_pi (hset_st s 24) vp) x else DSkip s x
  else DAdd s x (vp, vl).

(** The [do { } while (0)] block, from [h1m->err_pos >= 0] (false:
    [err_pos] is -2) to [http_set_hdr].  [np], [nl], [vp], [vl]: the name
    and value, as offsets from the buffer start. *)
Definition hbody (x : list byte) (s : hs) (np nl vp vl : Z) : dres :=
  let nm := sub x np nl in
  let '(s, us) :=
    if iand (hfound s) 4 then
      if negb (Int.eq h1st (Int.repr 29)) then
        if has_us_b nm then hharden rules s 16 else (s, false)
      else if has_us_b nm then hharden rules s 32 else (s, false)
    else (s, false) in
  if us then DSkip s x else hchain x s np nl vp vl.

(** After the block: [sol = ptr - start], then the next line. *)
Definition htail (x : list byte) (s : hs) : hlbl * hs :=
  let s := hset_sol s (hpi s - sk) in
  let c := sgn x (hpi s) in
  if negb (cls x (hpi s) 16) then (HdrName, s)
  else if c =? 13 then
    if hpi s + 1 <? nb x then (LastLf', hset_pi s (hpi s + 1))
    else (HOod, hset_st (hset_pi s (hpi s + 1)) 25)
  else (LastLf', s).

Definition hcomplete (x : list byte) (s : hs) : hlbl * hs * list byte :=
  let sov := trim1 x (Z.to_nat (heol s - hsov s)) (hsov s) (heol s) in
  let eol := trim2 x (Z.to_nat (heol s - sov)) (heol s) sov in
  let s := hset_sov (hset_eol s eol) sov in
  if Int.unsigned hnum <=? hhc s then (HFull, hset_st s 24, x)
  else
    match hbody x s (sk + hsol s) (hcol s - hsol s) (sk + sov) (eol - sov) with
    | DOut L s' x' => (L, s', x')
    | DSkip s' x' => let '(L, s'') := htail x' s' in (L, s'', x')
    | DAdd s' x' (vp, vl) =>
        let s'' := hadd s' (sk + hsol s, hcol s - hsol s, vp, vl) in
        let '(L, s3) := htail x' s'' in (L, s3, x')
    end.

End MACHC.
