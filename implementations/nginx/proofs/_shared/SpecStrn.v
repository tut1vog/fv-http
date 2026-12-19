(** * ngx_strstrn and ngx_strcasestrn (nginx-1.31.10 src/core/ngx_string.c:731, :754):
      the model and the contracts

    The comment above them (ngx_string.c:725-729): "ngx_strstrn() and
    ngx_strcasestrn() are intended to search for static substring with
    known length in null-terminated string. The argument n must be length
    of the second substring - 1."

    [findsub ci t s]: the index of the first occurrence of [t] in [s]
    (bytes equal, or equal up to the case of A-Z when [ci]), or [None].
    The contracts search [t] = the [n + 1] bytes of [s2] in the string
    [cstr l1] of [s1], the bytes before its first NUL. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import LibcGeneral.

(** ASCII lower case: A-Z to a-z ([c | 0x20]), the rest unchanged. *)
Definition lc (z : Z) : Z := if andb (65 <=? z) (z <=? 90) then z + 32 else z.

Definition beq (ci : bool) (a b : byte) : bool :=
  if ci then lc (ub a) =? lc (ub b) else ub a =? ub b.

(** [t] is a prefix of [s]. *)
Fixpoint pre_eq (ci : bool) (t s : list byte) : bool :=
  match t, s with
  | [], _ => true
  | a :: t', b :: s' => beq ci a b && pre_eq ci t' s'
  | _ :: _, [] => false
  end.

Fixpoint findsub (ci : bool) (t s : list byte) : option Z :=
  match s with
  | [] => None
  | b :: s' => if pre_eq ci t s then Some 0 else option_map Z.succ (findsub ci t s')
  end.

(** What the search returns: [p1 + i] for the first occurrence at [i], or NULL. *)
Definition found (ci : bool) (t : list byte) (l1 : list byte) (p1 : val) : val :=
  match findsub ci t (cstr l1) with Some i => offset_val i p1 | None => nullval end.

(** The bytes of the needle: not NUL; for the case-insensitive search
    also ASCII (1..127: [*s2] is read as [char] and widened to
    [ngx_uint_t], which sign-extends a byte above 127 on a signed-char
    platform). *)
Definition needle_ok (ci : bool) (b : byte) : Prop :=
  if ci then 0 < Byte.signed b else b <> Byte.zero.

(** [ngx_strncasecmp] (ngx_string.c:841), as [ngx_strcasestrn] calls it:
    0 exactly when the two strings agree on [n] bytes up to the case of
    A-Z, or up to a common NUL. *)
Fixpoint ncase (k : nat) (l1 l2 : list byte) : bool :=
  match k with
  | O => true
  | S k' =>
      match l1, l2 with
      | a :: l1', b :: l2' =>
          if lc (ub a) =? lc (ub b) then (if ub a =? 0 then true else ncase k' l1' l2') else false
      | _, _ => true
      end
  end.

Section Specs.
Context {cs : compspecs}.

(** The contract of [ngx_strstrn] ([ci = false]) and [ngx_strcasestrn]
    ([ci = true]).  [s1] is the start of a readable array [l1] of
    [unsigned char] that holds a NUL; [s2] is a readable array [l2] of
    [char] whose first [n + 1] bytes are the needle. *)
Definition strstrn_fs (ci : bool) : funspec :=
  WITH sh1 : share, p1 : val, l1 : list byte, sh2 : share, p2 : val, l2 : list byte, n : Z
  PRE [ tptr tuchar, tptr tschar, tulong ]
    PROP (readable_share sh1; readable_share sh2; In Byte.zero l1;
          0 <= n; n + 1 <= Zlength l2; Forall (needle_ok ci) (sublist 0 (n + 1) l2))
    PARAMS (p1; p2; Vlong (Int64.repr n))
    SEP (data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) p1;
         data_at sh2 (tarray tschar (Zlength l2)) (map Vbyte l2) p2)
  POST [ tptr tuchar ]
    PROP ()
    RETURN (found ci (sublist 0 (n + 1) l2) l1 p1)
    SEP (data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) p1;
         data_at sh2 (tarray tschar (Zlength l2)) (map Vbyte l2) p2).

(** [ngx_strncasecmp(s1, s2, n)] (assumed: nginx/ngx_strncasecmp-ideal-strcasestrn).
    Each side is readable for [n] bytes or up to and including a NUL: the
    function stops at the first difference or common NUL. *)
Definition strncasecmp_fs : funspec :=
  WITH sh1 : share, p1 : val, l1 : list byte, sh2 : share, p2 : val, l2 : list byte, n : Z
  PRE [ tptr tuchar, tptr tuchar, tulong ]
    PROP (readable_share sh1; readable_share sh2; 0 <= n <= Int64.max_unsigned;
          n <= Zlength l1 \/ In Byte.zero l1; n <= Zlength l2 \/ In Byte.zero l2)
    PARAMS (p1; p2; Vlong (Int64.repr n))
    SEP (data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) p1;
         data_at sh2 (tarray tschar (Zlength l2)) (map Vbyte l2) p2)
  POST [ tlong ]
    EX v : int64,
    PROP (v = Int64.zero <-> ncase (Z.to_nat n) l1 l2 = true)
    RETURN (Vlong v)
    SEP (data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) p1;
         data_at sh2 (tarray tschar (Zlength l2)) (map Vbyte l2) p2).

End Specs.
