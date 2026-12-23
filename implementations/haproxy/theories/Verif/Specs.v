(** * VST function specifications for the HAProxy v3.5.0 chunk parser.

    The proofs are about the Clight of c/hap_chunk_nogoto.c (see README:
    goto-free copy).  Inputs are arrays of C [char] (signed on x86-64);
    the model ([HapFV.HapChunk]) reads them through
    [tobs], which maps each octet to the standard library byte with the
    same value. *)
Require Import VST.floyd.proofauto.
Require Import FvHap.Clight.hap_chunk_nogoto.
Require FvHap.Model.Conv.
Require HapFV.HapOct HapFV.HapChunk.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Local Open Scope logic.

(* ------------------------------------------------------------------ *)
(** ** Octets *)

Definition ub (c : byte) : Z := Byte.unsigned c.
Definition tob (c : byte) := FvHap.Model.Conv.zb (ub c).
Definition tobs (l : list byte) : HapFV.HapOct.octs := map tob l.

(** ** The character class table [http_char_classes] *)

Fixpoint init_octets (d : list init_data) : list Z :=
  match d with
  | Init_int8 i :: r => Int.unsigned i :: init_octets r
  | Init_space k :: r => repeat 0 (Z.to_nat k) ++ init_octets r
  | _ => nil
  end.

(** The table's contents, read off the program's initializer. *)
Definition cls : list Z := init_octets (gvar_init v_http_char_classes).

Lemma Zlength_cls : Zlength cls = 256.
Proof. reflexivity. Qed.

Definition classes (sh : share) (gv : globals) : mpred :=
  data_at sh (tarray tuchar 256) (map (fun z => Vint (Int.repr z)) cls) (gv _http_char_classes).

(* ------------------------------------------------------------------ *)
(** ** Results *)

(** [h1_parse_chunk_ext] returns the (negative) index of the CR that ends
    the extensions, 0 when it runs out of input, and a positive value
    (the opposite of the faulty byte's index) on a syntax error. *)
Definition ext_ret (e : HapFV.HapChunk.xsres) (r : Z) : Prop :=
  match e with
  | HapFV.HapChunk.XCR z => r = - (Zlength z + 1)
  | HapFV.HapChunk.XMore => r = 0
  | HapFV.HapChunk.XErr => 0 < r
  end.

Definition hex2i_res (c : Z) : Z :=
  match HapFV.HapOct.hc_hexv (FvHap.Model.Conv.zb c) with
  | Some d => Z.of_N d
  | None => -1
  end.

(* ------------------------------------------------------------------ *)
(** ** Function specifications *)

(** [hex2i] is called with a C [char] promoted to [int]. *)
Definition hex2i_spec :=
 DECLARE _hex2i
  WITH c : byte
  PRE [ tint ]
    PROP ()
    PARAMS (Vint (Int.repr (Byte.signed c)))
    SEP ()
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr (hex2i_res (ub c))))
    SEP ().

(** [h1_parse_chunk_ext(end, ridx)]: [end] is one past an array of [n]
    bytes and the scan starts at index [i] ([ridx = i - n < 0]). *)
Definition h1_parse_chunk_ext_spec :=
 DECLARE _h1_parse_chunk_ext
  WITH sh : share, p : val, l : list byte, i : Z, sht : share, gv : globals
  PRE [ tptr tschar, tlong ]
    PROP (readable_share sh; readable_share sht;
          0 <= i < Zlength l; Zlength l <= Ptrofs.max_signed)
    PARAMS (offset_val (Zlength l) p; Vlong (Int64.repr (i - Zlength l)))
    GLOBALS (gv)
    SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv)
  POST [ tlong ]
    EX r : Z,
    PROP (ext_ret (HapFV.HapChunk.xscan (HapFV.HapChunk.XTop false)
                     (tobs (sublist i (Zlength l) l))) r;
          - Zlength l <= r <= Zlength l)
    RETURN (Vlong (Int64.repr r))
    SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv).

(** [h1_chunk_size_line(end, avail, &ridx, &chunk)], the size line parser
    split out of [h1_parse_chunk_size] (see [scripts/nogoto_chunk_size.c]):
    [end] is one past [avail] contiguous bytes [l].  It returns 1 with the
    size and the index of the byte after the LF, 0 when more data is
    needed, and -1 on an error with the index [- d] of the byte it stopped
    at ([n]: the number of bytes). *)
Definition line_post (n : Z) (x : HapFV.HapChunk.sizeres) (r : Z) (vr vc : val) : Prop :=
  match x with
  | HapFV.HapChunk.SzLine m z =>
      r = 1 /\ vr = Vlong (Int64.repr (- Zlength z)) /\ vc = Vlong (Int64.repr (Z.of_N m))
  | HapFV.HapChunk.SzWait => r = 0
  | HapFV.HapChunk.SzBad => r = -1 /\ exists d, 0 < d <= n /\ vr = Vlong (Int64.repr (- d))
  end.

Definition h1_chunk_size_line_spec :=
 DECLARE _h1_chunk_size_line
  WITH sh : share, p : val, l : list byte, sht : share, gv : globals,
       shw : share, pr : val, pc : val
  PRE [ tptr tschar, tlong, tptr tlong, tptr tulong ]
    PROP (readable_share sh; readable_share sht; writable_share shw;
          Zlength l <= Ptrofs.max_signed)
    PARAMS (offset_val (Zlength l) p; Vlong (Int64.repr (Zlength l)); pr; pc)
    GLOBALS (gv)
    SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv;
         data_at_ shw tlong pr; data_at_ shw tulong pc)
  POST [ tint ]
    EX r : Z, EX vr : val, EX vc : val,
    PROP (line_post (Zlength l) (HapFV.HapChunk.size_line (tobs l)) r vr vc)
    RETURN (Vint (Int.repr r))
    SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv;
         data_at shw tlong vr pr; data_at shw tulong vc pc).
