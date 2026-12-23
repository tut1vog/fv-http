(** * IV112-IV114: specifications of the buffer functions, of
    [h1_skip_chunk_crlf] and of [h1_parse_chunk_size]

    All on a buffer that may wrap ([Ring.ring]).  [b_slow_realign_ofs]
    (src/buf.c) is not verified: its specification is assumed (H8k8). *)
Require Import VST.floyd.proofauto.
Require Import FvHap.Clight.hap_chunk_nogoto.
Require Import FvHap.Verif.Specs FvHap.Verif.Ring.
Require HapFV.HapOct HapFV.HapChunk.
Local Open Scope logic.

Definition b_orig_spec :=
 DECLARE _b_orig WITH b : val, size : Z, area : val, dat : Z, head : Z
  PRE [ tptr t_buffer ] PROP (isptr area) PARAMS (b) SEP (bufst b size area dat head)
  POST [ tptr tschar ] PROP () RETURN (area) SEP (bufst b size area dat head).

Definition b_wrap_spec :=
 DECLARE _b_wrap WITH b : val, size : Z, area : val, dat : Z, head : Z
  PRE [ tptr t_buffer ] PROP (isptr area; 0 <= size <= Int.max_signed) PARAMS (b) SEP (bufst b size area dat head)
  POST [ tptr tschar ] PROP () RETURN (offset_val size area) SEP (bufst b size area dat head).

Definition b_data_spec :=
 DECLARE _b_data WITH b : val, size : Z, area : val, dat : Z, head : Z
  PRE [ tptr t_buffer ] PROP () PARAMS (b) SEP (bufst b size area dat head)
  POST [ tulong ] PROP () RETURN (Vlong (Int64.repr dat)) SEP (bufst b size area dat head).

Definition __b_peek_ofs_spec :=
 DECLARE ___b_peek_ofs WITH b : val, size : Z, area : val, dat : Z, head : Z, ofs : Z
  PRE [ tptr t_buffer, tulong ] PROP () PARAMS (b; Vlong (Int64.repr ofs)) SEP (bufst b size area dat head)
  POST [ tulong ] PROP () RETURN (Vlong (Int64.repr (head + ofs))) SEP (bufst b size area dat head).

Definition __b_peek_spec :=
 DECLARE ___b_peek WITH b : val, size : Z, area : val, dat : Z, head : Z, ofs : Z
  PRE [ tptr t_buffer, tulong ] PROP (isptr area; 0 <= head; 0 <= ofs; head + ofs <= Int.max_signed)
    PARAMS (b; Vlong (Int64.repr ofs)) SEP (bufst b size area dat head)
  POST [ tptr tschar ] PROP () RETURN (offset_val (head + ofs) area) SEP (bufst b size area dat head).

Definition b_peek_ofs_spec :=
 DECLARE _b_peek_ofs WITH b : val, size : Z, area : val, dat : Z, head : Z, ofs : Z
  PRE [ tptr t_buffer, tulong ] PROP (0 <= head < size; 0 <= ofs <= size; 2 * size <= Int.max_signed)
    PARAMS (b; Vlong (Int64.repr ofs)) SEP (bufst b size area dat head)
  POST [ tulong ] PROP () RETURN (Vlong (Int64.repr (rpos size head ofs))) SEP (bufst b size area dat head).

Definition b_peek_spec :=
 DECLARE _b_peek WITH b : val, size : Z, area : val, dat : Z, head : Z, ofs : Z
  PRE [ tptr t_buffer, tulong ] PROP (isptr area; 0 <= head < size; 0 <= ofs <= size; 2 * size <= Int.max_signed)
    PARAMS (b; Vlong (Int64.repr ofs)) SEP (bufst b size area dat head)
  POST [ tptr tschar ] PROP () RETURN (offset_val (rpos size head ofs) area) SEP (bufst b size area dat head).

(** ** The CRLF after the data *)

(** The octet at which [h1_skip_chunk_crlf] stops on an error: 0 or 1. *)
Definition crlf_bad (x : HapFV.HapOct.octs) : Z :=
  match x with a :: _ => if HapFV.HapOct.oct_eqb a HapFV.HapOct.oCR then 1 else 0 | [] => 0 end.

(** The value it returns then: the opposite of the number of octets from
    there to the end, less [size] when the pointer had wrapped: the C code
    subtracts an address that has not wrapped.  Its only caller,
    [h1_parse_chunk], reads the sign. *)
Definition crlf_err (size head s len k : Z) : Z := k - (len - s) - (if zlt (head + s + k) size then 0 else size).

Definition h1_skip_chunk_crlf_spec :=
 DECLARE _h1_skip_chunk_crlf
  WITH b : val, size : Z, area : val, head : Z, cv : list val, l : list byte, s : Z
  PRE [ tptr t_buffer, tint, tint ]
    PROP (0 <= s <= Zlength l) PARAMS (b; Vint (Int.repr s); Vint (Int.repr (Zlength l)))
    SEP (ringat b size area head cv l)
  POST [ tint ]
    EX r : Z,
    PROP (HapFV.HapChunk.CrlfRet (tobs (sublist s (Zlength l) l)) r; - (2 * size) <= r <= 2; r <= Zlength l - s;
          r < 0 -> r = crlf_err size head s (Zlength l) (crlf_bad (tobs (sublist s (Zlength l) l))))
    RETURN (Vint (Int.repr r))
    SEP (ringat b size area head cv l).

(** ** The size line, on a buffer that may wrap *)

(** The per-thread scratch buffer, as large as the input buffer. *)
Definition trashb (gv : globals) (size : Z) : mpred :=
  EX ta : val, EX ts : val, EX td : val, EX th : val,
  data_at Ews t_buffer (ts, (ta, (td, th))) (gv _trash) * data_at_ Ews (tarray tschar size) ta.

(** Assumed (src/buf.c: four [memcpy] through [swap]): the octets in use
    are moved so that they start at [ofs]; the rest of the area may hold
    anything. *)
Definition b_slow_realign_ofs_spec :=
 DECLARE _b_slow_realign_ofs
  WITH b : val, size : Z, area : val, head : Z, cv : list val, l : list byte, swap : val, ofs : Z
  PRE [ tptr t_buffer, tptr tschar, tulong ]
    PROP (0 <= ofs < size) PARAMS (b; swap; Vlong (Int64.repr ofs))
    SEP (ringat b size area head cv l; data_at_ Ews (tarray tschar size) swap)
  POST [ tvoid ]
    EX cv' : list val,
    PROP () RETURN () SEP (ringat b size area ofs cv' l; data_at_ Ews (tarray tschar size) swap).

(** [r > 0]: octets of the line; 0: more is needed; [r < 0]: [- r] octets
    remain from the one the parser stopped at.  [start] is an offset in the
    logical sequence, and the buffer may have been realigned. *)
Definition h1_parse_chunk_size_spec :=
 DECLARE _h1_parse_chunk_size
  WITH b : val, size : Z, l : list byte, s : Z, res : val, gv : globals, shr : share
  PRE [ tptr t_buffer, tint, tint, tptr tulong ]
    PROP (0 <= s <= Zlength l; writable_share shr)
    PARAMS (b; Vint (Int.repr s); Vint (Int.repr (Zlength l)); res) GLOBALS (gv)
    SEP (ring b size l; classes Ers gv; trashb gv size; data_at_ shr tulong res)
  POST [ tint ]
    EX r : Z, EX n : N, EX v : val,
    PROP (HapFV.HapChunk.SizeRet (tobs (sublist s (Zlength l) l)) r n; - (Zlength l - s) <= r <= Zlength l - s;
          0 < r -> v = Vlong (Int64.repr (Z.of_N n)))
    RETURN (Vint (Int.repr r))
    SEP (ring b size l; classes Ers gv; trashb gv size; data_at shr tulong v res).
