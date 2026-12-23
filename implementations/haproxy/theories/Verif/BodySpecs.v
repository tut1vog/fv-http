(** * Specifications: the body stages on [struct h1m], the input buffer and
    the HTX message

    [h1m h q ...]: the parser's fields read as those of [q]
    ([curr_len] and [body_len] modulo 2^64).  [htxp hb dst d f]: the message
    [*dst] with flags [f]; its blocks, and the buffer [hb] it lives in, are
    the predicate [HB hb p d], a parameter that nothing here opens: [d] is
    the payload the blocks hold.

    Proved: [h1_parse_chunk], [h1_parse_msg_chunks], [h1_parse_msg_data].
    Assumed (H8k8 in docs/pc-evidence.tsv): [htx_used_space],
    [htx_set_eom], [buf_room_for_htx_data], [h1_copy_msg_data],
    [h1_parse_full_contig_chunks], and [b_slow_realign_ofs] ([BufSpecs]). *)
Require Import VST.floyd.proofauto.
Require Import FvHap.Clight.hap_chunk_nogoto.
Require Import FvHap.Verif.Specs FvHap.Verif.ExtLemmas FvHap.Verif.Ring FvHap.Verif.BufSpecs.
Require HapFV.HapOct HapFV.HapChunk.
Require Import HapFV.HapState HapFV.HapBody.
Local Open Scope logic.

Definition t_h1m := Tstruct _h1m noattr.
Definition t_htx := Tstruct _htx noattr.

(** [enum h1m_state] *)
Definition zst (s : hmst) : Z :=
  match s with MHdr k => Z.of_nat k | MSize => 26 | MData => 27 | MCrlf => 28 | MTlr => 29 | MDone => 30 end.

Definition zlen (x : HapFV.HapOct.octs) : Z := Zlength x.

Definition h1m (h : val) (q : hapreq) (nx ec ep es : val) : mpred :=
  data_at Ews t_h1m (Vint (Int.repr (zst (q_state q))), (Vint (Int.repr (Z.of_N (q_flags q))),
    (Vlong (Int64.repr (Z.of_N (q_curr q))), (Vlong (Int64.repr (Z.of_N (q_body q))), (nx, (ec, (ep, es))))))) h.

Definition clean (f : int) : Prop := Int.and f Int.one = Int.zero.
Definition flagged (f : int) : Prop := Int.and f Int.one = Int.one.

(** What the fields say of an error: [err_state], and [err_pos] counted
    from the buffer's head, [used] octets of this call included. *)
Definition err_rep (err : option (hmst * nat)) (ofs used : Z) (f' : int) (ep es ep' es' : val) (ret : Z) : Prop :=
  match err with
  | None => ret = used /\ clean f' /\ ep' = ep /\ es' = es
  | Some (s, p) => ret = 0 /\ flagged f' /\ es' = Vint (Int.repr (zst s)) /\ ep' = Vint (Int.repr (ofs + used + Z.of_nat p))
  end.

(** The data that one call maps: before, offset [ofs] of the octets [l];
    after, the same buffer with [zlen (b_used h)] more octets read.  The
    octets not consumed are kept; those consumed may be lost, because
    [h1_copy_msg_data] can swap the two buffers. *)
Definition BRep (l l' : list byte) (ofs used : Z) (q' : hapreq) : Prop :=
  Zlength l' = Zlength l /\ ofs + used <= Zlength l /\ W l' (ofs + used) = q_buf q'.

Definition pay_rep (err : option (hmst * nat)) (d d' : HapFV.HapOct.octs) (h : list hapev) : Prop :=
  err = None -> d' = d ++ b_pay h.

Definition BPre (l : list byte) (ofs : Z) (q : hapreq) (f : int) : Prop :=
  0 <= ofs <= Zlength l /\ W l ofs = q_buf q /\ q_err q = None /\ BInv q /\ clean f /\ (q_curr q < 2 ^ 64)%N.

Section Specs.
Variable HB : val -> val -> HapFV.HapOct.octs -> mpred.
Variable C : hstages.

Definition htxp (hb dst : val) (d : HapFV.HapOct.octs) (f : int) : mpred :=
  EX p : val, data_at Ews (tptr t_htx) p dst * field_at Ews t_htx (DOT _flags) (Vint f) p * HB hb p d.

(** ** Assumed *)

(** Its value is only subtracted from the room left. *)
Definition htx_used_space_spec :=
 DECLARE _htx_used_space
  WITH p : val, f : int, hb : val, d : HapFV.HapOct.octs
  PRE [ tptr t_htx ] PROP () PARAMS (p) SEP (field_at Ews t_htx (DOT _flags) (Vint f) p; HB hb p d)
  POST [ tuint ] EX u : int, PROP () RETURN (Vint u) SEP (field_at Ews t_htx (DOT _flags) (Vint f) p; HB hb p d).

(** Sets HTX_FL_EOM; no payload. *)
Definition htx_set_eom_spec :=
 DECLARE _htx_set_eom
  WITH p : val, f : int, hb : val, d : HapFV.HapOct.octs
  PRE [ tptr t_htx ] PROP () PARAMS (p) SEP (field_at Ews t_htx (DOT _flags) (Vint f) p; HB hb p d)
  POST [ tint ] EX r : int, EX f' : int, PROP (clean f -> clean f') RETURN (Vint r)
    SEP (field_at Ews t_htx (DOT _flags) (Vint f') p; HB hb p d).

Definition buf_room_spec :=
 DECLARE _buf_room_for_htx_data
  WITH b : val, size : Z, l : list byte
  PRE [ tptr t_buffer ] PROP () PARAMS (b) SEP (ring b size l)
  POST [ tulong ] EX r : int64, PROP () RETURN (Vlong r) SEP (ring b size l).

(** It copies the first [k] of the [cnt] octets asked for, [k] being what
    the room allows; the octets that follow stay. *)
Definition h1_copy_msg_data_spec :=
 DECLARE _h1_copy_msg_data
  WITH dst : val, b : val, hb : val, size : Z, l : list byte, ofs : Z, cnt : Z, mx : int64, ty : int,
       d : HapFV.HapOct.octs, f : int
  PRE [ tptr (tptr t_htx), tptr t_buffer, tulong, tulong, tulong, tptr t_buffer, tint ]
    PROP (0 <= ofs; 0 <= cnt; ofs + cnt <= Zlength l; clean f)
    PARAMS (dst; b; Vlong (Int64.repr ofs); Vlong (Int64.repr cnt); Vlong mx; hb; Vint ty)
    SEP (htxp hb dst d f; ring b size l)
  POST [ tulong ]
    EX k : Z, EX l' : list byte, EX f' : int,
    PROP (0 <= k <= cnt; Zlength l' = Zlength l; W l' (ofs + k) = W l (ofs + k); clean f')
    RETURN (Vlong (Int64.repr k))
    SEP (htxp hb dst (d ++ tobs (sublist ofs (ofs + k) l)) f'; ring b size l').

(** The chunk functions: one contract.  [Q] is what each says more of how
    it stopped. *)
Definition chunk_post (h b dst mxp hb : val) (size : Z) (l : list byte) (ofs : Z) (q : hapreq) (nx ec ep es : val)
  (d : HapFV.HapOct.octs) (shm : share) (Q : Z -> hapreq -> Prop) (ret : Z) : mpred :=
  EX ev : list hapev, EX q' : hapreq, EX l' : list byte, EX d' : HapFV.HapOct.octs, EX f' : int, EX ep' : val, EX es' : val, EX mx' : int64,
  !! (BodyRun C q ev q' /\ BRep l l' ofs (zlen (b_used ev)) q' /\ (q_curr q' < 2 ^ 64)%N /\
      err_rep (q_err q') ofs (zlen (b_used ev)) f' ep es ep' es' ret /\ pay_rep (q_err q') d d' ev /\ Q ret q') &&
  (h1m h q' nx ec ep' es' * htxp hb dst d' f' * ring b size l' * data_at shm tulong (Vlong mx') mxp).

Definition is_body (q : hapreq) : Prop := q_state q = MSize \/ q_state q = MData \/ q_state q = MCrlf.

(** The optimized loop for contiguous chunks. *)
Definition full_contig_spec :=
 DECLARE _h1_parse_full_contig_chunks
  WITH h : val, dst : val, b : val, ofs : Z, mxp : val, hb : val, size : Z, l : list byte, q : hapreq,
       nx : val, ec : val, ep : val, es : val, d : HapFV.HapOct.octs, f : int, mx : int64, shm : share, gv : globals
  PRE [ tptr t_h1m, tptr (tptr t_htx), tptr t_buffer, tulong, tptr tulong, tptr t_buffer ]
    PROP (BPre l ofs q f; q_state q = MSize; hflag F_CHNK (q_flags q) = true; writable_share shm)
    PARAMS (h; dst; b; Vlong (Int64.repr ofs); mxp; hb) GLOBALS (gv)
    SEP (h1m h q nx ec ep es; htxp hb dst d f; ring b size l; data_at shm tulong (Vlong mx) mxp; classes Ers gv)
  POST [ tulong ]
    EX ret : Z, PROP (0 <= ret <= Zlength l) RETURN (Vlong (Int64.repr ret))
    SEP (chunk_post h b dst mxp hb size l ofs q nx ec ep es d shm (fun _ q' => q_err q' = None -> q_state q' = MSize \/ q_state q' = MData \/ q_state q' = MTlr) ret; classes Ers gv).

(** ** Proved *)

(** [h1_parse_chunk]: at most a size line, some data, and a CRLF. *)
Definition h1_parse_chunk_spec :=
 DECLARE _h1_parse_chunk
  WITH h : val, dst : val, b : val, ofs : Z, mxp : val, hb : val, size : Z, l : list byte, q : hapreq,
       nx : val, ec : val, ep : val, es : val, d : HapFV.HapOct.octs, f : int, mx : int64, shm : share, gv : globals
  PRE [ tptr t_h1m, tptr (tptr t_htx), tptr t_buffer, tulong, tptr tulong, tptr t_buffer ]
    PROP (BPre l ofs q f; is_body q; hflag F_CHNK (q_flags q) = true; writable_share shm)
    PARAMS (h; dst; b; Vlong (Int64.repr ofs); mxp; hb) GLOBALS (gv)
    SEP (h1m h q nx ec ep es; htxp hb dst d f; ring b size l; data_at shm tulong (Vlong mx) mxp; classes Ers gv; trashb gv size)
  POST [ tulong ]
    EX ret : Z, PROP (0 <= ret <= Zlength l) RETURN (Vlong (Int64.repr ret))
    SEP (chunk_post h b dst mxp hb size l ofs q nx ec ep es d shm
           (fun ret q' => q_err q' = None -> BStop C q' \/ q_state q' = MSize /\ 0 < ret) ret; classes Ers gv; trashb gv size).

(** [h1_parse_msg_chunks]: as many as the buffer and the room allow. *)
Definition h1_parse_msg_chunks_spec :=
 DECLARE _h1_parse_msg_chunks
  WITH h : val, dst : val, b : val, ofs : Z, mx : int64, hb : val, size : Z, l : list byte, q : hapreq,
       nx : val, ec : val, ep : val, es : val, d : HapFV.HapOct.octs, f : int, gv : globals
  PRE [ tptr t_h1m, tptr (tptr t_htx), tptr t_buffer, tulong, tulong, tptr t_buffer ]
    PROP (BPre l ofs q f; is_body q; hflag F_CHNK (q_flags q) = true)
    PARAMS (h; dst; b; Vlong (Int64.repr ofs); Vlong mx; hb) GLOBALS (gv)
    SEP (h1m h q nx ec ep es; htxp hb dst d f; ring b size l; classes Ers gv; trashb gv size)
  POST [ tulong ]
    EX ret : Z, EX ev : list hapev, EX q' : hapreq, EX l' : list byte, EX d' : HapFV.HapOct.octs, EX f' : int, EX ep' : val, EX es' : val,
    PROP (0 <= ret <= Zlength l; BodyRun C q ev q'; BRep l l' ofs (zlen (b_used ev)) q'; (q_curr q' < 2 ^ 64)%N;
          err_rep (q_err q') ofs (zlen (b_used ev)) f' ep es ep' es' ret; pay_rep (q_err q') d d' ev; q_err q' = None -> BStop C q')
    RETURN (Vlong (Int64.repr ret))
    SEP (h1m h q' nx ec ep' es'; htxp hb dst d' f'; ring b size l'; classes Ers gv; trashb gv size).

(** How a call of [h1_parse_msg_data] ends.
    - [BOk]: no error.
    - [BErr]: a stage failed.  [err_pos] is where, except on a full buffer
      ([ofs = 0], no room) and at a size line: the caller's check then
      writes 0 over it.
    - [BLimit]: no stage failed: a size line that waits fills the whole
      buffer, and the C code gives up.  The model waits. *)
Inductive bend := BOk | BErr | BLimit.
Definition data_post (e : bend) (ofs : Z) (ev : list hapev) (q' : hapreq) (f' : int) (ep es ep' es' : val) (ret : Z)
  (d d' : HapFV.HapOct.octs) : Prop :=
  let used := zlen (b_used ev) in
  match e with
  | BOk => q_err q' = None /\ ret = used /\ clean f' /\ ep' = ep /\ es' = es /\ d' = d ++ b_pay ev /\
           (BStop C q' \/ q_state q' = MData /\ q_curr q' = 0%N /\ q_buf q' = nil)
  | BErr => exists s p, q_err q' = Some (s, p) /\ ret = 0 /\ flagged f' /\ es' = Vint (Int.repr (zst s)) /\
           (ep' = Vint (Int.repr (ofs + used + Z.of_nat p)) \/ ofs = 0 /\ s = MSize /\ ep' = Vint (Int.repr 0))
  | BLimit => q_err q' = None /\ ofs = 0 /\ used = 0 /\ ret = 0 /\ q_state q' = MSize /\ BWait C q' /\ flagged f' /\
           es' = Vint (Int.repr (zst MSize)) /\ ep' = Vint (Int.repr 0) /\ d' = d ++ b_pay ev
  end.

(** [h1_parse_msg_data] for a request: a body that is counted or chunked. *)
Definition h1_parse_msg_data_spec :=
 DECLARE _h1_parse_msg_data
  WITH h : val, dst : val, b : val, ofs : Z, mx : int64, hb : val, size : Z, l : list byte, q : hapreq,
       nx : val, ec : val, ep : val, es : val, d : HapFV.HapOct.octs, f : int, gv : globals
  PRE [ tptr t_h1m, tptr (tptr t_htx), tptr t_buffer, tulong, tulong, tptr t_buffer ]
    PROP (BPre l ofs q f; (q_flags q < 2 ^ 32)%N;
          (hflag F_CLEN (q_flags q) = true /\ hflag F_CHNK (q_flags q) = false /\ q_state q = MData) \/
          (hflag F_CLEN (q_flags q) = false /\ hflag F_CHNK (q_flags q) = true /\ is_body q))
    PARAMS (h; dst; b; Vlong (Int64.repr ofs); Vlong mx; hb) GLOBALS (gv)
    SEP (h1m h q nx ec ep es; htxp hb dst d f; ring b size l; classes Ers gv; trashb gv size)
  POST [ tulong ]
    EX ret : Z, EX e : bend, EX ev : list hapev, EX q' : hapreq, EX l' : list byte, EX d' : HapFV.HapOct.octs, EX f' : int, EX ep' : val, EX es' : val,
    PROP (0 <= ret <= Zlength l; BodyRun C q ev q'; BRep l l' ofs (zlen (b_used ev)) q'; (q_curr q' < 2 ^ 64)%N;
          data_post e ofs ev q' f' ep es ep' es' ret d d')
    RETURN (Vlong (Int64.repr ret))
    SEP (h1m h q' nx ec ep' es'; htxp hb dst d' f'; ring b size l'; classes Ers gv; trashb gv size).
End Specs.
