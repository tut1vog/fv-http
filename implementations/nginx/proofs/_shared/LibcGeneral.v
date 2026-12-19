(** * The libc general ideals, rendered in VST

    The vault's general ideals of the libc string and allocation functions
    ([libc/memcpy-ideal-general], [libc/memmove-ideal-general],
    [libc/memset-ideal-general], [libc/strlen-ideal-general],
    [libc/strcmp-ideal-general], [libc/strncmp-ideal-general],
    [libc/strchr-ideal-general], [libc/free-ideal-general]) are stated in
    ACSL.  This file renders each as a VST funspec, for any [compspecs], with
    the parameter types of the libc headers (musl include/string.h and
    include/stdlib.h, glibc string/string.h and stdlib/stdlib.h, LP64):

    - [\valid] / [\valid_read] of a range: ownership of it ([data_at_],
      [data_at], [memory_block]) at a readable or writable share.  Ownership
      of an empty range still requires a pointer (field_compatible), as
      the ideals' [pre-valid] asks ("valid also when n is 0").
    - [\separated]: the separating conjunction.
    - [assigns]: the frame rule; everything not in the precondition is
      unchanged.
    - [post-copied] of [memcpy] and [memmove] ("each of the n bytes, read as
      unsigned char, is at the same offset of dest"): for any complete type
      [t] of [n] bytes, the value of type [t] the source holds is held by
      the destination (C11 6.2.6.1p4: a value is determined by its object
      representation; 6.5p6: memcpy and memmove copy the effective type).
      This also covers pointers, which CompCert's memory keeps as pointer
      fragments in each byte.  [memmove] is rendered for the overlapping
      case its callers need: [m] elements moved inside one array.
    - [post-set] of [memset]: [n] bytes of value [(unsigned char)c].
    - C strings: a readable array of [char] (either signedness) that holds a
      NUL; the string is the prefix before the first NUL ([cstr]).  The
      comparisons are on the bytes as [unsigned char].
    - [free]: the block [p] (NULL, or [n] bytes from [malloc] with their
      bookkeeping [mtok]) is given up.  [mtok sh p n] is abstract: the
      allocator's record that [p] starts a live block of [n] bytes, held at
      the share [sh] the block was handed out with.

    The renderings ask for no more than the ideals give: each precondition
    implies the ideal's precondition, and each postcondition follows from
    the ideal's postcondition, read in CompCert's memory model. *)

Require Import VST.floyd.proofauto.

(** ** C strings as byte lists *)

Definition tch (sg : signedness) : type := Tint I8 sg noattr.

(** The C value of byte [b] in an array of [char] of signedness [sg]. *)
Definition cval (sg : signedness) (b : byte) : val :=
  match sg with Signed => Vbyte b | Unsigned => Vubyte b end.

(** The string: the bytes before the first NUL. *)
Fixpoint cstr (l : list byte) : list byte :=
  match l with
  | [] => []
  | b :: l' => if Byte.eq_dec b Byte.zero then [] else b :: cstr l'
  end.

Definition ub (b : byte) : Z := Byte.unsigned b.

(** [strcmp]: the sign at the first index [k] with [l[k] <> r[k]] or
    [l[k] = 0], as unsigned char. *)
Fixpoint scmp (l r : list byte) : Datatypes.comparison :=
  match l, r with
  | a :: l', b :: r' =>
      if Z.eq_dec (ub a) (ub b)
      then (if Byte.eq_dec a Byte.zero then Eq else scmp l' r')
      else Z.compare (ub a) (ub b)
  | _, _ => Eq
  end.

(** [strncmp]: the same, at an index below [n], and [Eq] when there is none. *)
Fixpoint sncmp (n : nat) (l r : list byte) : Datatypes.comparison :=
  match n with
  | O => Eq
  | S n' =>
      match l, r with
      | a :: l', b :: r' =>
          if Z.eq_dec (ub a) (ub b)
          then (if Byte.eq_dec a Byte.zero then Eq else sncmp n' l' r')
          else Z.compare (ub a) (ub b)
      | _, _ => Eq
      end
  end.

(** [strchr]: the first index holding [c] or the NUL; [Some k] if it holds
    [c] (also when [c] is the NUL), [None] if it is the NUL. *)
Fixpoint schr (c : byte) (l : list byte) : option Z :=
  match l with
  | [] => None
  | b :: l' =>
      if Byte.eq_dec b c then Some 0
      else if Byte.eq_dec b Byte.zero then None
      else option_map Z.succ (schr c l')
  end.

(** ** The renderings *)

Section General.
Context {cs : compspecs}.

(** [libc/memcpy-ideal-general]. *)
Definition memcpy_general : funspec :=
  WITH shd : share, shs : share, tv : {t : type & reptype t}, dst : val, src : val
  PRE [ tptr tvoid, tptr tvoid, tulong ]
    PROP (writable_share shd; readable_share shs;
          complete_legal_cosu_type (projT1 tv) = true)
    PARAMS (dst; src; Vlong (Int64.repr (sizeof (projT1 tv))))
    SEP (data_at_ shd (projT1 tv) dst; data_at shs (projT1 tv) (projT2 tv) src)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (dst)
    SEP (data_at shd (projT1 tv) (projT2 tv) dst; data_at shs (projT1 tv) (projT2 tv) src).

(** [libc/memmove-ideal-general], for [m] elements of type [t] moved from
    index [j] to index [k] of one array of [L] elements (the regions may
    overlap). *)
Definition memmove_general : funspec :=
  WITH sh : share, tv : {t : type & list (reptype t)}, p : val, L : Z, k : Z, j : Z, m : Z
  PRE [ tptr tvoid, tptr tvoid, tulong ]
    PROP (writable_share sh; complete_legal_cosu_type (projT1 tv) = true;
          0 <= k; 0 <= j; 0 <= m; k + m <= L; j + m <= L; Zlength (projT2 tv) = L)
    PARAMS (offset_val (sizeof (projT1 tv) * k) p; offset_val (sizeof (projT1 tv) * j) p;
            Vlong (Int64.repr (sizeof (projT1 tv) * m)))
    SEP (data_at sh (tarray (projT1 tv) L) (projT2 tv) p)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (offset_val (sizeof (projT1 tv) * k) p)
    SEP (data_at sh (tarray (projT1 tv) L)
           (sublist 0 k (projT2 tv) ++ sublist j (j + m) (projT2 tv) ++ sublist (k + m) L (projT2 tv)) p).

(** [libc/memset-ideal-general]. *)
Definition memset_general : funspec :=
  WITH sh : share, p : val, c : int, n : Z
  PRE [ tptr tvoid, tint, tulong ]
    PROP (writable_share sh; 0 <= n)
    PARAMS (p; Vint c; Vlong (Int64.repr n))
    SEP (memory_block sh n p)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (p)
    SEP (data_at sh (tarray tuchar n) (Zrepeat (Vint (Int.zero_ext 8 c)) n) p).

(** [libc/strlen-ideal-general]. *)
Definition strlen_general : funspec :=
  WITH sh : share, sg : signedness, p : val, l : list byte
  PRE [ tptr tschar ]
    PROP (readable_share sh; In Byte.zero l)
    PARAMS (p)
    SEP (data_at sh (tarray (tch sg) (Zlength l)) (map (cval sg) l) p)
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (Zlength (cstr l))))
    SEP (data_at sh (tarray (tch sg) (Zlength l)) (map (cval sg) l) p).

(** [libc/strcmp-ideal-general]. *)
Definition strcmp_general : funspec :=
  WITH sh1 : share, sg1 : signedness, p1 : val, l1 : list byte,
       sh2 : share, sg2 : signedness, p2 : val, l2 : list byte
  PRE [ tptr tschar, tptr tschar ]
    PROP (readable_share sh1; readable_share sh2; In Byte.zero l1; In Byte.zero l2)
    PARAMS (p1; p2)
    SEP (data_at sh1 (tarray (tch sg1) (Zlength l1)) (map (cval sg1) l1) p1;
         data_at sh2 (tarray (tch sg2) (Zlength l2)) (map (cval sg2) l2) p2)
  POST [ tint ]
    EX r : int,
    PROP (Z.compare (Int.signed r) 0 = scmp l1 l2)
    RETURN (Vint r)
    SEP (data_at sh1 (tarray (tch sg1) (Zlength l1)) (map (cval sg1) l1) p1;
         data_at sh2 (tarray (tch sg2) (Zlength l2)) (map (cval sg2) l2) p2).

(** [libc/strncmp-ideal-general]: each side is readable up to [n] bytes or
    up to and including its NUL. *)
Definition strncmp_general : funspec :=
  WITH sh1 : share, sg1 : signedness, p1 : val, l1 : list byte,
       sh2 : share, sg2 : signedness, p2 : val, l2 : list byte, n : Z
  PRE [ tptr tschar, tptr tschar, tulong ]
    PROP (readable_share sh1; readable_share sh2; 0 <= n <= Int64.max_unsigned;
          n <= Zlength l1 \/ In Byte.zero l1; n <= Zlength l2 \/ In Byte.zero l2)
    PARAMS (p1; p2; Vlong (Int64.repr n))
    SEP (data_at sh1 (tarray (tch sg1) (Zlength l1)) (map (cval sg1) l1) p1;
         data_at sh2 (tarray (tch sg2) (Zlength l2)) (map (cval sg2) l2) p2)
  POST [ tint ]
    EX r : int,
    PROP (Z.compare (Int.signed r) 0 = sncmp (Z.to_nat n) l1 l2)
    RETURN (Vint r)
    SEP (data_at sh1 (tarray (tch sg1) (Zlength l1)) (map (cval sg1) l1) p1;
         data_at sh2 (tarray (tch sg2) (Zlength l2)) (map (cval sg2) l2) p2).

(** [libc/strchr-ideal-general]. *)
Definition strchr_general : funspec :=
  WITH sh : share, sg : signedness, p : val, l : list byte, c : int
  PRE [ tptr tschar, tint ]
    PROP (readable_share sh; In Byte.zero l)
    PARAMS (p; Vint c)
    SEP (data_at sh (tarray (tch sg) (Zlength l)) (map (cval sg) l) p)
  POST [ tptr tschar ]
    PROP ()
    RETURN (match schr (Byte.repr (Int.unsigned c)) l with
            | Some k => offset_val k p | None => nullval end)
    SEP (data_at sh (tarray (tch sg) (Zlength l)) (map (cval sg) l) p).

(** [libc/free-ideal-general]. *)
Definition free_general (mtok : share -> val -> Z -> mpred) : funspec :=
  WITH sh : share, p : val, n : Z
  PRE [ tptr tvoid ]
    PROP (writable_share sh)
    PARAMS (p)
    SEP (if eq_dec p nullval then emp else (memory_block sh n p * mtok sh p n)%logic)
  POST [ tvoid ]
    PROP () RETURN () SEP ().

End General.
