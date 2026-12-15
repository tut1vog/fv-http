(** * [http_msg_complete_header]: the callee contracts and the invariant

    The four list parsers and [http_authority_has_forbidden_char] are
    called with the regions they write ([W]) and read ([RO]: the [struct
    ist] of the value, the whole input buffer, the character tables and
    the string literals), disjoint as a whole.  Each contract says what
    the function returns and leaves in [W], as given by [cc : ccs], and
    that it changes nothing outside [W]. *)

From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Sep2 Steps Run Ist Glob Callee Mach MachH MachC Lbl RqBase HdBase.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

(** The string literals other than the method names, with their blocks
    in the global environment. *)
Definition lits2 : list (block * list byte) :=
  [(21%positive, s2bytes [119;101;98;116;114;97;110;115;112;111;114;116]);
   (22%positive, s_cl); (24%positive, s2bytes [107;101;101;112;45;97;108;105;118;101]);
   (25%positive, s_upg); (26%positive, s_host); (28%positive, s2bytes [58;112;97;116;104]);
   (30%positive, s2bytes [104;116;116;112;58;47;47]); (31%positive, s2bytes [99;104;117;110;107;101;100]);
   (33%positive, s2bytes [58;115;116;97;116;117;115]); (34%positive, s2bytes [104;50]);
   (35%positive, s_te); (37%positive, s2bytes [104;116;116;112;115;58;47;47]);
   (38%positive, s2bytes [99;108;111;115;101]); (40%positive, s_conn); (42%positive, s2bytes [104;50;99]);
   (43%positive, s2bytes [58;109;101;116;104;111;100]); (44%positive, s2bytes [56;48]);
   (45%positive, s2bytes [119;101;98;115;111;99;107;101;116]); (46%positive, s2bytes [52;52;51]);
   (47%positive, [])].

Definition g2_regions : list massert :=
  mb Readable b_ist_lc 0 lc_mv :: map (fun '(b, s) => mb Readable b 0 (map Byte s ++ [Byte Byte.zero])) lits2.

(** [struct h1m], every field given. *)
Definition h1cells (st fl : int) (cl bl : int64) (nx ec ep es : int) : list cell :=
  [(Mint32, Vint st); (Mint32, Vint fl); (Mint64, Vlong cl); (Mint64, Vlong bl);
   (Mint32, Vint nx); (Mint32, Vint ec); (Mint32, Vint ep); (Mint32, Vint es)].

(** A call that returns [v] and rewrites the regions [W] into [W']. *)
Definition cpost (k : cont) (m : mem) (W W' : list massert) (v : val) (S : state) : Prop :=
  exists m', S = Returnstate v k m' /\ m' |= seps W' /\
             Mem.unchanged_on (fun b o => ~ m_footprint (seps W) b o) m m'.

(** A [struct ist] in memory, as [ist2] and struct copies leave it. *)
Definition istc (b : block) (o n : Z) : list cell := [(Mptr, Vptr b (Ptrofs.repr o)); (Mint64, Vlong (Int64.repr n))].

Definition RO (pv : permission) (vb : block) (vo : Z) (bs : block) (bo : Z) (q : permission) (X : list byte) (a l : Z) : list massert :=
  [mb pv vb vo (cmv (istc bs (bo + a) l)); mb q bs bo (map Byte X); mb Readable b_cc 0 cc_mv] ++ g2_regions.

Section CONTRACTS.
Variable cc : ccs.

(** The value is [X[a .. a+l)], inside the buffer [X] at [bs + bo]. *)
Definition vok (X : list byte) (a l : Z) : Prop := 0 <= a /\ 0 <= l /\ a + l <= Z.of_nat (length X).

Definition te_ok : Prop :=
  forall k m pm b1 o1 st fl cl bl nx ec ep es pv vb vo bs bo q X a l,
  is_call_cont k -> perm_order pm Writable -> (8 | o1) -> (8 | vo) -> vok X a l ->
  m |= seps ([mb pm b1 o1 (cmv (h1cells st fl cl bl nx ec ep es))] ++ RO pv vb vo bs bo q X a l) ->
  reaches (Callstate (Internal f_h1_parse_xfer_enc_header) [Vptr b1 (Ptrofs.repr o1); Vptr vb (Ptrofs.repr vo)] k m)
    (cpost k m [mb pm b1 o1 (cmv (h1cells st fl cl bl nx ec ep es))]
       [mb pm b1 o1 (cmv (h1cells st (snd (te_c cc (sub X a l) fl)) cl bl nx ec ep es))]
       (Vint (Int.repr (fst (te_c cc (sub X a l) fl))))).

Definition cl_ok : Prop :=
  forall k m pv vb vo pl lb lo bl nf rules found fixed bs bo q X a l,
  is_call_cont k -> perm_order pv Writable -> perm_order pl Writable -> (8 | vo) -> (8 | lo) -> vok X a l ->
  m |= seps ([mb pv vb vo (cmv (istc bs (bo + a) l)); mb pl lb lo (cmv [(Mint64, Vlong bl)]);
              mb Writable b_hdng 0 (cmv (hdng_c rules found fixed))] ++
             [mb q bs bo (map Byte X); mb Readable b_cc 0 cc_mv] ++ g2_regions) ->
  let '(r, bl', off, len, fo, fx) := cl_c cc (sub X a l) bl nf rules found fixed in
  reaches (Callstate (Internal f_http_parse_cont_len_header)
             [Vptr vb (Ptrofs.repr vo); Vptr lb (Ptrofs.repr lo); Vint (Int.repr nf)] k m)
    (cpost k m [mb pv vb vo (cmv (istc bs (bo + a) l)); mb pl lb lo (cmv [(Mint64, Vlong bl)]);
                mb Writable b_hdng 0 (cmv (hdng_c rules found fixed))]
       [mb pv vb vo (cmv (istc bs (bo + a + off) len)); mb pl lb lo (cmv [(Mint64, Vlong bl')]);
        mb Writable b_hdng 0 (cmv (hdng_c rules fo fx))]
       (Vint (Int.repr r))).

Definition conn_ok : Prop :=
  forall k m pm b1 o1 st fl cl bl nx ec ep es pv vb vo bs bo q X a l,
  is_call_cont k -> perm_order pm Writable -> perm_order pv Writable -> perm_order q Writable ->
  (8 | o1) -> (8 | vo) -> vok X a l ->
  m |= seps ([mb pm b1 o1 (cmv (h1cells st fl cl bl nx ec ep es));
              mb pv vb vo (cmv (istc bs (bo + a) l)); mb q bs bo (map Byte X)] ++
             [mb Readable b_cc 0 cc_mv] ++ g2_regions) ->
  let '(fl', len, ys) := conn_c cc (sub X a l) fl in
  length ys = Z.to_nat l /\
  reaches (Callstate (Internal f_h1_parse_connection_header) [Vptr b1 (Ptrofs.repr o1); Vptr vb (Ptrofs.repr vo)] k m)
    (cpost k m [mb pm b1 o1 (cmv (h1cells st fl cl bl nx ec ep es));
                mb pv vb vo (cmv (istc bs (bo + a) l)); mb q bs bo (map Byte X)]
       [mb pm b1 o1 (cmv (h1cells st fl' cl bl nx ec ep es));
        mb pv vb vo (cmv (istc bs (bo + a) len)); mb q bs bo (map Byte (rplc X a ys))]
       Vundef).

Definition upg_ok : Prop :=
  forall k m pm b1 o1 st fl cl bl nx ec ep es pv vb vo bs bo q X a l rules found fixed,
  is_call_cont k -> perm_order pm Writable -> perm_order pv Writable -> perm_order q Writable ->
  (8 | o1) -> (8 | vo) -> vok X a l ->
  m |= seps ([mb pm b1 o1 (cmv (h1cells st fl cl bl nx ec ep es));
              mb pv vb vo (cmv (istc bs (bo + a) l)); mb q bs bo (map Byte X);
              mb Writable b_hdng 0 (cmv (hdng_c rules found fixed))] ++
             [mb Readable b_cc 0 cc_mv] ++ g2_regions) ->
  let '(fl', len, ys, fo, fx) := upg_c cc (sub X a l) fl rules found fixed in
  length ys = Z.to_nat l /\
  reaches (Callstate (Internal f_h1_parse_upgrade_header) [Vptr b1 (Ptrofs.repr o1); Vptr vb (Ptrofs.repr vo)] k m)
    (cpost k m [mb pm b1 o1 (cmv (h1cells st fl cl bl nx ec ep es));
                mb pv vb vo (cmv (istc bs (bo + a) l)); mb q bs bo (map Byte X);
                mb Writable b_hdng 0 (cmv (hdng_c rules found fixed))]
       [mb pm b1 o1 (cmv (h1cells st fl' cl bl nx ec ep es));
        mb pv vb vo (cmv (istc bs (bo + a) len)); mb q bs bo (map Byte (rplc X a ys));
        mb Writable b_hdng 0 (cmv (hdng_c rules fo fx))]
       Vundef).

Definition auth_ok : Prop :=
  forall k m pv vb vo bs bo q X a l,
  is_call_cont k -> (8 | vo) -> vok X a l ->
  m |= seps (RO pv vb vo bs bo q X a l) ->
  reaches (Callstate (Internal f_http_authority_has_forbidden_char) [Vptr vb (Ptrofs.repr vo)] k m)
    (cpost k m [] [] (Vint (if auth_c cc (sub X a l) then Int.one else Int.zero))).

End CONTRACTS.
