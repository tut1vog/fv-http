(** * The label machine, header part

    The labels from [http_msg_hdr_first] on.  Same conventions as [Mach]:
    one transition per run of C code from a label to the next [goto],
    offsets from the start of the buffer, and [HUnsup] where the code
    leaves the profile (header folding, header names turned to lower
    case, which the profile does not ask for).

    The request line is fixed by now: [sk] is the offset of [start]. *)

From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Steps Run Ist Glob Callee Mach.
Import ListNotations.
Local Open Scope Z_scope.

Inductive hlbl :=
| HdrFirst' | HdrName | HdrL1Sp | HdrL1Lf | HdrL1Lws | HdrVal | HdrVal2 | HdrL2Lf | HdrL2Lws
| Complete | LastLf' | HOod | HInvalid | HFull | HUnsup.

Definition hlbl_id (L : hlbl) : ident :=
  match L with
  | HdrFirst' => _http_msg_hdr_first | HdrName => _http_msg_hdr_name
  | HdrL1Sp => _http_msg_hdr_l1_sp | HdrL1Lf => _http_msg_hdr_l1_lf
  | HdrL1Lws => _http_msg_hdr_l1_lws | HdrVal => _http_msg_hdr_val
  | HdrVal2 => _http_msg_hdr_val2 | HdrL2Lf => _http_msg_hdr_l2_lf
  | HdrL2Lws => _http_msg_hdr_l2_lws | Complete => _http_msg_complete_header
  | LastLf' => _http_msg_last_lf | HOod => _http_msg_ood | HInvalid => _http_msg_invalid
  | HFull => _http_output_full | HUnsup => _restart
  end.

(** A header kept in [hdr[]]: offsets and lengths of name and value. *)
Definition hdrent : Type := (Z * Z * Z * Z)%type.

Record hs := mkHs {
  hpi : Z; hsol : Z; hcol : Z; hsov : Z; heol : Z;  (* [ptr], [sol], [col], [sov], [eol] *)
  hhc : Z; hst : Z;                                 (* [hdr_count], [state] *)
  hflags : int; hfound : int; hfixed : int;         (* [h1m->flags], [http_hdng_chk] *)
  hidx : Z;                                         (* [host_idx] *)
  hl : list hdrent;                                 (* [hdr[0 .. hdr_count)] *)
  hcl : int64; hbl : int64                          (* [h1m->curr_len], [h1m->body_len] *)
}.

Definition hset_pi (s : hs) z := mkHs z (hsol s) (hcol s) (hsov s) (heol s) (hhc s) (hst s) (hflags s) (hfound s) (hfixed s) (hidx s) (hl s) (hcl s) (hbl s).
Definition hset_sol (s : hs) z := mkHs (hpi s) z (hcol s) (hsov s) (heol s) (hhc s) (hst s) (hflags s) (hfound s) (hfixed s) (hidx s) (hl s) (hcl s) (hbl s).
Definition hset_col (s : hs) z := mkHs (hpi s) (hsol s) z (hsov s) (heol s) (hhc s) (hst s) (hflags s) (hfound s) (hfixed s) (hidx s) (hl s) (hcl s) (hbl s).
Definition hset_sov (s : hs) z := mkHs (hpi s) (hsol s) (hcol s) z (heol s) (hhc s) (hst s) (hflags s) (hfound s) (hfixed s) (hidx s) (hl s) (hcl s) (hbl s).
Definition hset_eol (s : hs) z := mkHs (hpi s) (hsol s) (hcol s) (hsov s) z (hhc s) (hst s) (hflags s) (hfound s) (hfixed s) (hidx s) (hl s) (hcl s) (hbl s).
Definition hset_st (s : hs) z := mkHs (hpi s) (hsol s) (hcol s) (hsov s) (heol s) (hhc s) z (hflags s) (hfound s) (hfixed s) (hidx s) (hl s) (hcl s) (hbl s).
Definition hset_hd (s : hs) fo fx := mkHs (hpi s) (hsol s) (hcol s) (hsov s) (heol s) (hhc s) (hst s) (hflags s) fo fx (hidx s) (hl s) (hcl s) (hbl s).

Definition isupper_z (c : Z) : bool := (65 <=? c) && (c <=? 90).

Section MACHH.
Variable x : list byte.      (* the input from [start] (the bytes not yet parsed) *)
Variable sk : Z.             (* [start] *)
Variable rules : int.        (* [http_hdng_chk.rules] *)
Variable h1st : int.         (* [h1m->state] *)

Local Notation nb := (nb x).
Local Notation bat := (bat x).
Local Notation sgn := (sgn x).
Local Notation cls := (cls x).

Definition heat (L : hlbl) (w : Z) (s : hs) : hlbl * hs :=
  if hpi s + 1 <? nb then (L, hset_pi s (hpi s + 1)) else (HOod, hset_st (hset_pi s (hpi s + 1)) w).

(** [http_harden(flag)] on the machine state. *)
Definition hharden (s : hs) (flag : Z) : hs * bool :=
  let '(fo, fx, r) := harden rules (hfound s) (hfixed s) (Int.repr flag) in
  (hset_hd s fo fx, negb (Int.eq r Int.zero)).

(** [http_msg_hdr_val2]; [hdr_val] falls through into it in the C code. *)
Definition hval2 (s : hs) : hlbl * hs :=
  let i := hpi s in
  if (Byte.unsigned (bat i) <? 32) || (sgn i =? 127) then
    if sgn i =? 0 then (HInvalid, hset_st s 22)
    else if cls i 16 then
      let s1 := hset_eol s (i - sk) in
      if sgn i =? 13 then heat HdrL2Lf 23 s1 else (HdrL2Lf, s1)
    else if negb (sgn i =? 9) then
      let '(s1, r) := hharden s 1024 in
      if r then (HInvalid, hset_st s1 22) else heat HdrVal2 22 s1
    else heat HdrVal2 22 s
  else heat HdrVal2 22 s
.

Definition hstep (L : hlbl) (s : hs) : hlbl * hs :=
  let i := hpi s in
  match L with
  | HdrFirst' =>
      let s1 := hset_sol s (i - sk) in
      if negb (cls i 16) then (HdrName, s1)
      else if sgn i =? 13 then heat LastLf' 25 s1 else (LastLf', s1)
  | HdrName =>
      if cls i 32 then
        if isupper_z (Byte.unsigned (bat i)) && negb (Int.eq (Int.and (hflags s) (Int.repr 8)) Int.zero)
        then (HUnsup, s)
        else if sgn i =? 95 then
          let '(s1, r) := hharden s (if Int.eq h1st (Int.repr 29) then 8 else 4) in
          if r then (HInvalid, hset_st s1 2) else heat HdrName 17 s1
        else heat HdrName 17 s
      else if sgn i =? 58 then
        let s1 := hset_col s (i - sk) in
        if i - sk <=? hsol s then (HInvalid, hset_st s1 17) else heat HdrL1Sp 19 s1
      else (HInvalid, hset_st s 17)
  | HdrL1Sp =>
      if cls i 8 then heat HdrL1Sp 19 s
      else
        let s1 := hset_sov s (i - sk) in
        if negb (cls i 16) then (HdrVal, s1)
        else if sgn i =? 13 then heat HdrL1Lf 20 s1 else (HdrL1Lf, s1)
  | HdrL1Lf => if negb (sgn i =? 10) then (HInvalid, hset_st s 20) else heat HdrL1Lws 21 s
  | HdrL1Lws =>
      if cls i 8 then
        let '(s1, r) := hharden s 512 in
        if r then (HInvalid, hset_st s1 21) else (HUnsup, s1)
      else (Complete, hset_eol s (hsov s))
  | HdrVal => if nb <=? i then (HOod, hset_st s 22) else hval2 s
  | HdrVal2 => hval2 s
  | HdrL2Lf => if negb (sgn i =? 10) then (HInvalid, hset_st s 23) else heat HdrL2Lws 24 s
  | HdrL2Lws =>
      if cls i 8 then
        let '(s1, r) := hharden s 512 in
        if r then (HInvalid, hset_st s1 24) else (HUnsup, s1)
      else (Complete, s)
  | _ => (L, s)
  end.

End MACHH.
