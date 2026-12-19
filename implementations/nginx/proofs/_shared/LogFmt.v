(** * The conversions of an nginx log format (ngx_vslprintf, nginx-1.31.10
    src/core/ngx_string.c:165-481), as nginx/ngx_log_error_core-ideal-general
    reads them: [fmt_convs s] lists the arguments the format [s] reads, or
    is [None] for a format the ideal does not cover.  Imported by
    [LogCore] (the general ideal) and by the callers' fixed-arity
    stand-ins, which state the conversions of their format literal. *)

From Stdlib Require Import ZArith List.
From compcert Require Import Integers.
Import ListNotations.
Local Open Scope Z.

Inductive conv := CV | CI | CUI.

(** The scanner's state: plain text; after [%] and in the width; in the
    flags ([sg]: no [u], [X] or [x] seen); after [.] and in the precision. *)
Inductive st := Plain | Width | Flags (sg : bool) | Frac (sg : bool).

Definition is_digit (z : Z) : bool := andb (48 <=? z) (z <=? 57).

(** The conversion character [z], with sign [sg]: [Some (Some c)] reads one
    argument of kind [c], [Some None] reads none ([%%]), [None] is not
    covered. *)
Definition conv_of (sg : bool) (z : Z) : option (option conv) :=
  if z =? 86 then Some (Some CV)                          (* V *)
  else if z =? 105 then Some (Some (if sg then CI else CUI))  (* i *)
  else if z =? 37 then Some None                          (* % *)
  else None.

Definition push (o : option conv) (r : option (list conv)) : option (list conv) :=
  match o, r with
  | Some c, Some l => Some (c :: l)
  | None, r => r
  | _, None => None
  end.

Fixpoint scan (q : st) (s : list byte) : option (list conv) :=
  match s with
  | [] => match q with Plain => Some [] | _ => None end
  | c :: s' =>
      let z := Byte.unsigned c in
      match q with
      | Plain => if z =? 37 then scan Width s' else scan Plain s'
      | Width =>
          if is_digit z then scan Width s'
          else if z =? 117 then scan (Flags false) s'                    (* u *)
          else if z =? 109 then scan (Flags true) s'                     (* m *)
          else if orb (z =? 88) (z =? 120) then scan (Flags false) s'    (* X x *)
          else if z =? 46 then scan (Frac true) s'                       (* . *)
          else match conv_of true z with Some o => push o (scan Plain s') | None => None end
      | Flags sg =>
          if z =? 117 then scan (Flags false) s'
          else if z =? 109 then scan (Flags sg) s'
          else if orb (z =? 88) (z =? 120) then scan (Flags false) s'
          else if z =? 46 then scan (Frac sg) s'
          else match conv_of sg z with Some o => push o (scan Plain s') | None => None end
      | Frac sg =>
          if is_digit z then scan (Frac sg) s'
          else match conv_of sg z with Some o => push o (scan Plain s') | None => None end
      end
  end.

(** The conversions of the format [s], in order, or [None]. *)
Definition fmt_convs (s : list byte) : option (list conv) := scan Plain s.
