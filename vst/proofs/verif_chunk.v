(** * VST: curl's chunked decoder computes [CurlCore.chunk_run]

    [c/curl.c] holds [httpchunk_readwrite] of curl 8.24.0
    (lib/http_chunks.c:108-375), the decoder of a chunked response body,
    copied verbatim, with [Curl_httpchunk_reset], [Curl_httpchunk_read]
    and the [dynbuf] functions it calls.  [body_httpchunk_readwrite]
    proves that on any buffer, from any state of the decoder, the C
    function ends where [CurlCore.chunk_run] ends: the same state, the
    same body bytes and trailer lines handed to the next writer, the same
    number of bytes consumed, and an error code exactly when the model
    fails.  This covers the 17-digit limit on the chunk size
    ([CHUNK_MAXNUM_LEN]), the reading of the size through [curlx_str_hex]
    (limit 2^63 - 1), chunk extensions skipped up to LF, the CR before
    the LF after the data, the 4096-byte limit on a trailer line
    ([DYN_H1_TRAILER]) and [Curl_verify_header] on each trailer line.

    What the proof assumes, as specs of functions whose code is not in
    [c/curl.c]:
    - [curlx_dyn_addn] appends to the buffer, or fails and frees it when
      the result would not fit in [toobig] bytes counting the NUL; it
      never runs out of memory (the C code reallocs);
    - [Curl_client_write] and [Curl_cwriter_write], the writers that take
      the decoded body and the trailer lines, accept every write: they
      are modelled by an abstract predicate [sink], to which a write
      appends;
    - [Curl_bump_headersize] accepts every trailer line, that is, the
      trailers stay under curl's limit on the total header size;
    - [data->set.http_te_skip] is off ([--raw] not given), and
      [ch->ignore_body] is off: the decoder writes the body. *)

Require Import VST.floyd.proofauto.
Require Import CurlC.curl.
From FvHttp Require Bytes CurlCore.
Require Import CurlV.verif_strnum CurlV.verif_verify_header CurlV.chunk_steps.

Definition Tch := Tstruct _Curl_chunker noattr.
Definition Tce := Tstruct _Curl_easy noattr.
Definition Tdb := Tstruct _dynbuf noattr.
Definition TOOBIG : Z := 4096.


(** ** Helpers on memory *)

Lemma mb_join sh p n m : 0 <= n -> 0 <= m ->
  memory_block sh n p * memory_block sh m (offset_val n p) |-- memory_block sh (n + m) p.
Proof.
  intros Hn Hm.
  assert_PROP (isptr p /\ size_compatible' n p /\ size_compatible' m (offset_val n p)) as HH
    by entailer!.
  destruct HH as (Hp & H & H0).
  destruct p; try contradiction.
  match goal with |- context [Vptr ?x ?y] => rename x into bb, y into ofs end.
  unfold size_compatible' in *. simpl in *.
  pose proof (Ptrofs.unsigned_range ofs).
  rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr n), Ptrofs.unsigned_repr in H0 by rep_lia.
  rewrite <- (Ptrofs.repr_unsigned ofs). rewrite memory_block_split by lia.
  apply derives_refl'. f_equal. simpl. f_equal. rewrite Ptrofs.add_unsigned, !Ptrofs.repr_unsigned.
  rewrite (Ptrofs.unsigned_repr n) by rep_lia. reflexivity.
Qed.

(** ** [struct dynbuf] (lib/curlx/dynbuf.h) *)

(** The buffer [bufr] is [b]: NULL with nothing in it, or an allocation
    of [a] bytes that holds [cs], a NUL, and anything after. *)
Definition dyn_rep (b : val) (cs : list byte) (p : val) : mpred :=
  match b with
  | Vptr _ _ =>
      EX a : Z, !!(Zlength cs < a <= TOOBIG) &&
      (data_at Ews Tdb (b, (Vlong (Int64.repr (Zlength cs)), (Vlong (Int64.repr a), Vlong (Int64.repr TOOBIG)))) p *
       data_at Ews (tarray tschar (Zlength cs + 1)) (map Vbyte (cs ++ [Byte.zero])) b *
       memory_block Ews (a - (Zlength cs + 1)) (offset_val (Zlength cs + 1) b))
  | _ => !!(b = nullval /\ cs = []) &&
      data_at Ews Tdb (nullval, (Vlong (Int64.repr 0), (Vlong (Int64.repr 0), Vlong (Int64.repr TOOBIG)))) p
  end.


Lemma dyn_rep_null p :
  dyn_rep nullval [] p =
  data_at Ews Tdb (nullval, (Vlong (Int64.repr 0), (Vlong (Int64.repr 0), Vlong (Int64.repr TOOBIG)))) p.
Proof. unfold dyn_rep, nullval; simpl. apply pred_ext; entailer!!. Qed.

(** A byte array splits off its first [j] bytes; the rest is a memory block. *)
Lemma arr_mb sh (vs : list val) n j p : 0 <= j <= n -> Zlength vs = n ->
  data_at sh (tarray tschar n) vs p |--
  data_at sh (tarray tschar j) (sublist 0 j vs) p * memory_block sh (n - j) (offset_val j p).
Proof.
  intros Hj Hl.
  assert_PROP (field_compatible (tarray tschar n) [] p) as FC by entailer!.
  rewrite <- (sublist_same 0 n vs) at 1 by lia. rewrite <- (sublist_rejoin 0 j n) by lia.
  rewrite (split2_data_at_Tarray_app j n) by list_solve.
  rewrite field_address0_offset by auto with field_compatible.
  sep_apply (data_at_memory_block sh (tarray tschar (n - j))). rewrite sizeof_tarray_tschar by lia.
  replace (nested_field_offset (tarray tschar n) (SUB j)) with j by (simpl; lia). cancel.
Qed.

Lemma reset_mem bb ofs cs a : 0 < Zlength cs -> Zlength cs < a ->
  data_at Ews (tarray tschar (Zlength cs + 1))
    (upd_Znth 0 (map Vbyte (cs ++ [Byte.zero])) (Vint (Int.repr 0))) (Vptr bb ofs) *
  memory_block Ews (a - (Zlength cs + 1)) (offset_val (Zlength cs + 1) (Vptr bb ofs))
  |-- data_at Ews (tarray tschar 1) [Vbyte Byte.zero] (Vptr bb ofs) *
      memory_block Ews (a - 1) (offset_val 1 (Vptr bb ofs)).
Proof.
  intros H1 H2.
  sep_apply (arr_mb Ews (upd_Znth 0 (map Vbyte (cs ++ [Byte.zero])) (Vint (Int.repr 0))) (Zlength cs + 1) 1);
    [list_solve | list_solve |].
  replace (sublist 0 1 _) with [Vbyte Byte.zero] by list_solve.
  cancel. replace (a - 1) with ((Zlength cs + 1 - 1) + (a - (Zlength cs + 1))) by lia.
  replace (offset_val (Zlength cs + 1) (Vptr bb ofs)) with (offset_val (Zlength cs + 1 - 1) (offset_val 1 (Vptr bb ofs)))
    by (rewrite offset_offset_val; f_equal; lia).
  apply mb_join; lia.
Qed.

Definition dyn_reset_spec :=
 DECLARE _curlx_dyn_reset
  WITH b : val, cs : list byte, p : val
  PRE [ tptr Tdb ]
    PROP () PARAMS (p) SEP (dyn_rep b cs p)
  POST [ tvoid ]
    PROP () RETURN () SEP (dyn_rep b [] p).

Definition dyn_ptr_spec :=
 DECLARE _curlx_dyn_ptr
  WITH b : val, cs : list byte, p : val
  PRE [ tptr Tdb ]
    PROP () PARAMS (p) SEP (dyn_rep b cs p)
  POST [ tptr tschar ]
    PROP () RETURN (b) SEP (dyn_rep b cs p).

Definition dyn_len_spec :=
 DECLARE _curlx_dyn_len
  WITH b : val, cs : list byte, p : val
  PRE [ tptr Tdb ]
    PROP () PARAMS (p) SEP (dyn_rep b cs p)
  POST [ tulong ]
    PROP () RETURN (Vlong (Int64.repr (Zlength cs))) SEP (dyn_rep b cs p).

(** Assumed: [curlx_dyn_addn] (dynbuf.c:166 and [dyn_nappend], 69-121)
    without running out of memory. *)
Definition dyn_addn_spec :=
 DECLARE _curlx_dyn_addn
  WITH b : val, cs : list byte, p : val, sh : share, ms : list byte, base : val, i : Z, n : Z
  PRE [ tptr Tdb, tptr tvoid, tulong ]
    PROP (readable_share sh; 0 <= i; 1 <= n; i + n <= Zlength ms; Zlength ms <= Ptrofs.max_signed)
    PARAMS (p; offset_val i base; Vlong (Int64.repr n))
    SEP (dyn_rep b cs p; data_at sh (tarray tschar (Zlength ms)) (map Vbyte ms) base)
  POST [ tint ]
    EX b' : val,
    PROP (if TOOBIG <? Zlength cs + n + 1 then b' = nullval else isptr b')
    RETURN (Vint (Int.repr (if TOOBIG <? Zlength cs + n + 1 then 100 else 0)))
    SEP (dyn_rep b' (if TOOBIG <? Zlength cs + n + 1 then [] else cs ++ sublist i (i + n) ms) p;
         data_at sh (tarray tschar (Zlength ms)) (map Vbyte ms) base).

Definition sotouz_spec :=
 DECLARE _curlx_sotouz
  WITH z : Z
  PRE [ tlong ]
    PROP (0 <= z <= Int64.max_signed) PARAMS (Vlong (Int64.repr z)) SEP ()
  POST [ tulong ]
    PROP () RETURN (Vlong (Int64.repr z)) SEP ().

(** Assumed: the header size limit is not reached. *)
Definition bump_spec :=
 DECLARE _Curl_bump_headersize
  WITH data : val, n : Z
  PRE [ tptr Tce, tulong, tuchar ]
    PROP () PARAMS (data; Vlong (Int64.repr n); Vint (Int.repr 0)) SEP ()
  POST [ tint ]
    PROP () RETURN (Vint (Int.repr 0)) SEP ().

(** ** The decoder's state *)

Definition st_code (s : CurlCore.chst) : Z :=
  match s with
  | CurlCore.ChHex _ => 0 | CurlCore.ChLf _ => 1 | CurlCore.ChData _ => 2
  | CurlCore.ChPostLf => 3 | CurlCore.ChStop => 4 | CurlCore.ChTrailer _ => 5
  | CurlCore.ChTrailerCr => 6 | CurlCore.ChTrailerPostCr => 7
  | CurlCore.ChDone => 8 | CurlCore.ChFailed => 9
  end.

(** What the fields hold in each state.  [mid] is the byte the loop is on
    when the C state is between two iterations on that byte: only then
    may an empty trailer have a buffer (after [CHUNK_TRAILER_POSTCR] went
    back to [CHUNK_TRAILER] on a byte that is not a newline, which the
    next iteration appends).  [left] is [datasize] once done: the bytes
    left over in the buffer. *)
Definition ch_ok (cur : CurlCore.chst) (mid : option byte) (left : Z)
    (ds hi : val) (hb : list val) (b : val) (tr : list byte) : Prop :=
  Zlength hb = 18 /\
  match cur with
  | CurlCore.ChHex h =>
      exists hcs, map cb hcs = h /\ Zlength hcs <= 17 /\ hi = Vint (Int.repr (Zlength hcs)) /\
        sublist 0 (Zlength hcs) hb = map Vbyte hcs /\
        Forall (fun x => CurlCore.isxdigit (cb x) = true) hcs /\ b = nullval /\ tr = []
  | CurlCore.ChLf n => ds = Vlong (Int64.repr (Z.of_N n)) /\ (n <= CurlCore.OFF_T_MAX)%N /\ b = nullval /\ tr = []
  | CurlCore.ChData n => ds = Vlong (Int64.repr (Z.of_N n)) /\ (n <= CurlCore.OFF_T_MAX)%N /\ (0 < n)%N /\
                         b = nullval /\ tr = []
  | CurlCore.ChPostLf => b = nullval /\ tr = []
  | CurlCore.ChTrailer t =>
      map cb tr = t /\ (t = [] -> b = nullval \/ exists c, mid = Some c /\ CurlCore.isnewline (cb c) = false)
  | CurlCore.ChTrailerCr | CurlCore.ChTrailerPostCr | CurlCore.ChStop => tr = []
  | CurlCore.ChDone => ds = Vlong (Int64.repr left)
  | CurlCore.ChFailed => True
  end.

Definition ch_rep (cur : CurlCore.chst) (mid : option byte) (left : Z) (ch : val) : mpred :=
  EX ds : val, EX lc : val, EX hi : val, EX hb : list val, EX b : val, EX tr : list byte, EX ic : Z,
  !!(ch_ok cur mid left ds hi hb b tr /\ 0 <= ic <= 255 /\ field_compatible Tch [] ch) &&
  (field_at Ews Tch [StructField _datasize] ds ch *
   field_at Ews Tch [StructField _state] (Vint (Int.repr (st_code cur))) ch *
   field_at Ews Tch [StructField _last_code] lc ch *
   dyn_rep b tr (field_address Tch [StructField _trailer] ch) *
   field_at Ews Tch [StructField _hexindex] hi ch *
   field_at Ews Tch [StructField _hexbuffer] hb ch *
   field_at Ews Tch [StructField _ignore_body] (Vint Int.zero) ch *
   field_at Ews Tch [StructField _in_connect] (Vint (Int.repr ic)) ch).

Definition reset_spec :=
 DECLARE _Curl_httpchunk_reset
  WITH data : val, ch : val, b : val, cs : list byte, ib : Z
  PRE [ tptr Tce, tptr Tch, tuchar ]
    PROP (field_compatible Tch [] ch; 0 <= ib <= 255)
    PARAMS (data; ch; Vint (Int.repr ib))
    SEP (field_at_ Ews Tch [StructField _hexindex] ch; field_at_ Ews Tch [StructField _state] ch;
         field_at_ Ews Tch [StructField _last_code] ch; field_at_ Ews Tch [StructField _ignore_body] ch;
         dyn_rep b cs (field_address Tch [StructField _trailer] ch))
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (field_at Ews Tch [StructField _hexindex] (Vint (Int.repr 0)) ch;
         field_at Ews Tch [StructField _state] (Vint (Int.repr 0)) ch;
         field_at Ews Tch [StructField _last_code] (Vint (Int.repr 0)) ch;
         field_at Ews Tch [StructField _ignore_body] (Vint (Int.repr ib)) ch;
         dyn_rep b [] (field_address Tch [StructField _trailer] ch)).

Definition crlf : list byte := [Byte.repr 13; Byte.repr 10; Byte.zero].

(** ** Bytes: the C tests and the model's classes *)

Lemma all_bytes (P : byte -> bool) :
  forallb (fun z => P (Byte.repr z)) (map Z.of_nat (seq 0 256)) = true -> forall b, P b = true.
Proof.
  intros H b. rewrite forallb_forall in H.
  assert (R : 0 <= Byte.unsigned b < 256) by (pose proof (Byte.unsigned_range b) as R; exact R).
  rewrite <- (Byte.repr_unsigned b). apply H. apply in_map_iff.
  exists (Z.to_nat (Byte.unsigned b)). split; [rewrite Z2Nat.id; [reflexivity|lia]|apply in_seq; lia].
Qed.

Definition rng (lo hi z : Z) : bool := andb (lo <=? z) (z <=? hi).
Definition xd (z : Z) : bool := orb (orb (rng 48 57 z) (rng 97 102 z)) (rng 65 70 z).

Definition byte_facts (b : byte) : bool :=
  forallb id
  [Bool.eqb (Bytes.byte_eqb (cb b) Bytes.LF) (Byte.signed b =? 10);
   Bool.eqb (Bytes.byte_eqb (cb b) Bytes.CR) (Byte.signed b =? 13);
   Bool.eqb (CurlCore.isnewline (cb b)) (orb (Byte.signed b =? 10) (Byte.signed b =? 13));
   Bool.eqb (CurlCore.isxdigit (cb b)) (xd (Byte.signed b));
   if xd (Byte.signed b) then negb (Byte.signed b =? 0) else true].

Lemma byte_facts_ok b : byte_facts b = true.
Proof. apply all_bytes. vm_compute. reflexivity. Qed.

Lemma cb_lf b : Bytes.byte_eqb (cb b) Bytes.LF = (Byte.signed b =? 10).
Proof. pose proof (byte_facts_ok b) as H. unfold byte_facts in H. simpl in H. unfold id in H. rewrite !andb_true_iff in H. apply Bool.eqb_prop. tauto. Qed.
Lemma cb_cr b : Bytes.byte_eqb (cb b) Bytes.CR = (Byte.signed b =? 13).
Proof. pose proof (byte_facts_ok b) as H. unfold byte_facts in H. simpl in H. unfold id in H. rewrite !andb_true_iff in H. apply Bool.eqb_prop. tauto. Qed.
Lemma cb_nl b : CurlCore.isnewline (cb b) = orb (Byte.signed b =? 10) (Byte.signed b =? 13).
Proof. pose proof (byte_facts_ok b) as H. unfold byte_facts in H. simpl in H. unfold id in H. rewrite !andb_true_iff in H. apply Bool.eqb_prop. tauto. Qed.
Lemma cb_xd b : CurlCore.isxdigit (cb b) = xd (Byte.signed b).
Proof. pose proof (byte_facts_ok b) as H. unfold byte_facts in H. simpl in H. unfold id in H. rewrite !andb_true_iff in H. apply Bool.eqb_prop. tauto. Qed.
Lemma xd_nz b : xd (Byte.signed b) = true -> b <> Byte.zero.
Proof.
  intros H E. pose proof (byte_facts_ok b) as F. unfold byte_facts in F. simpl in F. unfold id in F.
  rewrite !andb_true_iff in F. destruct F as (_ & _ & _ & _ & F & _). rewrite H in F. subst. discriminate.
Qed.

Lemma iter_hex hl h c : CurlCore.chunk_iter hl (CurlCore.ChHex h) c =
  if CurlCore.isxdigit c then
    if (CurlCore.CHUNK_MAXNUM_LEN <=? length h)%nat then (CurlCore.ChFailed, false, CurlCore.ONone)
    else (CurlCore.ChHex (h ++ [c]), true, CurlCore.ONone)
  else match h with
       | [] => (CurlCore.ChFailed, false, CurlCore.ONone)
       | _ => match CurlCore.str_num_base 16 CurlCore.OFF_T_MAX h with
              | CurlCore.NumOk n _ => (CurlCore.ChLf n, false, CurlCore.ONone)
              | _ => (CurlCore.ChFailed, false, CurlCore.ONone)
              end
       end.
Proof. reflexivity. Qed.

(** ** [chunk_run] on the C buffer *)

Definition run_of (hl : Z) (st : CurlCore.chst) (bs : list byte) :=
  CurlCore.chunk_run (Z.to_nat hl) st (map cb bs).

Lemma bs_split k (bs : list byte) : 0 <= k < Zlength bs ->
  map cb bs = map cb (sublist 0 k bs) ++ cb (Znth k bs) :: map cb (sublist (k + 1) (Zlength bs) bs).
Proof.
  intros H. rewrite <- (sublist_same 0 (Zlength bs) bs) at 1 by lia.
  rewrite (sublist_split 0 k (Zlength bs)) by lia. rewrite (sublist_split k (k + 1) (Zlength bs)) by lia.
  rewrite sublist_len_1 by lia. rewrite !map_app. reflexivity.
Qed.

Lemma bs_snoc k (bs : list byte) : 0 <= k < Zlength bs ->
  map cb (sublist 0 (k + 1) bs) = map cb (sublist 0 k bs) ++ [cb (Znth k bs)].
Proof.
  intros H. rewrite (sublist_split 0 k (k + 1)) by lia. rewrite sublist_len_1 by lia.
  rewrite map_app. reflexivity.
Qed.

Section Run.
Variables (hl : Z) (st : CurlCore.chst) (bs : list byte) (k : Z) (s0 cur : CurlCore.chst)
  (os1 acc : list CurlCore.chout).
Hypotheses (Hk : 0 <= k < Zlength bs) (Hr : run_of hl st (sublist 0 k bs) = (s0, os1, []))
  (Hs0 : CurlCore.stopped s0 = false) (Hb : at_byte (Z.to_nat hl) s0 (cb (Znth k bs)) cur acc)
  (Hs : CurlCore.stopped cur = false).

Lemma run_used cur' o :
  CurlCore.chunk_iter (Z.to_nat hl) cur (cb (Znth k bs)) = (cur', true, o) ->
  run_of hl st (sublist 0 (k + 1) bs) = (cur', os1 ++ acc ++ oout o, []).
Proof. intros Hi. unfold run_of in *. rewrite bs_snoc by lia. eapply at_byte_used; eauto. Qed.

Lemma run_fail :
  CurlCore.chunk_iter (Z.to_nat hl) cur (cb (Znth k bs)) = (CurlCore.ChFailed, false, CurlCore.ONone) ->
  fst (run_of hl st bs) = (CurlCore.ChFailed, os1 ++ acc).
Proof. intros Hi. unfold run_of in *. rewrite (bs_split k) by lia. eapply at_byte_fail; eauto. Qed.

Lemma run_done :
  CurlCore.chunk_iter (Z.to_nat hl) cur (cb (Znth k bs)) = (CurlCore.ChDone, true, CurlCore.ONone) ->
  run_of hl st bs = (CurlCore.ChDone, os1 ++ acc, map cb (sublist (k + 1) (Zlength bs) bs)).
Proof. intros Hi. unfold run_of in *. rewrite (bs_split k) by lia. eapply at_byte_done; eauto. Qed.

End Run.

Lemma add_buf buf k p : isptr buf -> 0 <= p <= Int64.max_unsigned ->
  force_val (sem_binary_operation' Oadd (tptr tschar) tulong (offset_val k buf) (Vlong (Int64.repr p))) =
  offset_val (k + p) buf.
Proof.
  intros H Hp. destruct buf; try contradiction. simpl. f_equal.
  rewrite Ptrofs.add_assoc. f_equal. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by lia.
  rewrite ptrofs_add_repr. reflexivity.
Qed.

Lemma ltb_len {A} (tr : list A) n m : (n <? length tr + m)%nat = (Z.of_nat n <? Zlength tr + Z.of_nat m).
Proof. rewrite Zlength_correct. destruct (Nat.ltb_spec n (length tr + m)); destruct (Z.ltb_spec (Z.of_nat n) (Z.of_nat (length tr) + Z.of_nat m)); lia. Qed.

Lemma dyn_rep_ptr b tr p : tr <> [] -> dyn_rep b tr p |-- !!(isptr b).
Proof. intros H. unfold dyn_rep. destruct b; try (entailer!!; tauto); Intros a; entailer!!. Qed.

Lemma crlf_cb : map cb [Byte.repr 13; Byte.repr 10] = [Bytes.CR; Bytes.LF].
Proof. reflexivity. Qed.

(** The NUL after the contents, split off. *)
Lemma arr_snoc sh cs z p :
  data_at sh (tarray tschar (Zlength cs + 1)) (map Vbyte (cs ++ [z])) p =
  sepcon (data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) p)
    (data_at sh (tarray tschar 1) [Vbyte z] (field_address0 (tarray tschar (Zlength cs + 1)) (SUB (Zlength cs)) p)).
Proof.
  pose proof (Zlength_nonneg cs).
  rewrite map_app. rewrite (split2_data_at_Tarray_app (Zlength cs) (Zlength cs + 1)) by list_solve.
  replace (Zlength cs + 1 - Zlength cs) with 1 by lia. reflexivity.
Qed.

Lemma dyn_fold bb ofs cs a p : Zlength cs < a <= TOOBIG ->
  data_at Ews Tdb (Vptr bb ofs, (Vlong (Int64.repr (Zlength cs)), (Vlong (Int64.repr a), Vlong (Int64.repr TOOBIG)))) p *
  data_at Ews (tarray tschar (Zlength cs + 1)) (map Vbyte (cs ++ [Byte.zero])) (Vptr bb ofs) *
  memory_block Ews (a - (Zlength cs + 1)) (offset_val (Zlength cs + 1) (Vptr bb ofs))
  |-- dyn_rep (Vptr bb ofs) cs p.
Proof. intros H. unfold dyn_rep. Exists a. entailer!!. Qed.

(** A piece of [p] bytes of chunk data, from byte [k] on. *)
Lemma run_data_piece hl st bs k s0 os1 acc n p :
  0 <= k -> 1 <= p -> k + p <= Zlength bs -> p <= Z.of_N n ->
  run_of hl st (sublist 0 k bs) = (s0, os1, []) -> CurlCore.stopped s0 = false ->
  at_byte (Z.to_nat hl) s0 (cb (Znth k bs)) (CurlCore.ChData n) acc ->
  run_of hl st (sublist 0 (k + p) bs) =
   (if p =? Z.of_N n then CurlCore.ChPostLf else CurlCore.ChData (n - Z.to_N p),
    os1 ++ acc ++ map CurlCore.OData (map cb (sublist k (k + p) bs)), []).
Proof.
  intros H1 H2 H3 H4 Hr Hs0 Hb.
  assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) (CurlCore.ChData n) (cb (Znth k bs)) =
     (if (n =? 1)%N then CurlCore.ChPostLf else CurlCore.ChData (n - 1), true, CurlCore.OData (cb (Znth k bs))))
    by (simpl; destruct (n =? 1)%N; reflexivity).
  pose proof (run_used hl st bs k s0 (CurlCore.ChData n) os1 acc ltac:(lia) Hr Hs0 Hb eq_refl _ _ Hi) as R1.
  simpl oout in R1.
  rewrite (sublist_split k (k + 1) (k + p)) by lia. rewrite sublist_len_1 by lia.
  destruct (Z.eq_dec p 1) as [E|E].
  - subst p. rewrite R1. rewrite sublist_nil. simpl map.
    destruct (N.eqb_spec n 1); destruct (Z.eqb_spec 1 (Z.of_N n)); try lia; reflexivity.
  - assert (Hn1 : (n =? 1)%N = false) by (apply N.eqb_neq; lia). rewrite Hn1 in R1.
    rewrite (sublist_split 0 (k + 1) (k + p)) by lia. unfold run_of in *. rewrite map_app.
    rewrite (run_app _ _ _ _ _ _ R1).
    assert (Hl : length (map cb (sublist (k + 1) (k + p) bs)) = Z.to_nat (p - 1)).
    { rewrite length_map, <- ZtoNat_Zlength, Zlength_sublist by lia. f_equal. lia. }
    rewrite run_data by (rewrite Hl; lia).
    rewrite Hl. cbv zeta.
    replace (N.of_nat (Z.to_nat (p - 1)) =? n - 1)%N with (p =? Z.of_N n).
    + rewrite !map_app, <- !app_assoc. simpl. do 2 f_equal.
      destruct (p =? Z.of_N n); [reflexivity|]. f_equal. lia.
    + destruct (Z.eqb_spec p (Z.of_N n)); destruct (N.eqb_spec (N.of_nat (Z.to_nat (p - 1))) (n - 1)); lia.
Qed.

Section Sink.

(** The writers after the decoder: [sink w os] holds what the writer
    chain [w] ([NULL]: the client writers) was given, as decoder outputs. *)
Variable sink : val -> list CurlCore.chout -> mpred.
Hypothesis sink_valid : forall w os, isptr w -> sink w os |-- valid_pointer w.

Definition wout (t : Z) (bs : list byte) : list CurlCore.chout :=
  if t =? 1 then map CurlCore.OData (map cb bs) else [CurlCore.OTrailer (map cb bs)].

(** Assumed: the writers accept every write. *)
Definition client_write_spec :=
 DECLARE _Curl_client_write
  WITH data : val, t : Z, sh : share, ms : list byte, base : val, i : Z, n : Z, os : list CurlCore.chout
  PRE [ tptr Tce, tint, tptr tschar, tulong ]
    PROP (readable_share sh; t = 1 \/ t = 68 \/ t = 84; 0 <= i; 0 <= n; i + n <= Zlength ms;
          Zlength ms <= Ptrofs.max_signed)
    PARAMS (data; Vint (Int.repr t); offset_val i base; Vlong (Int64.repr n))
    SEP (sink nullval os; data_at sh (tarray tschar (Zlength ms)) (map Vbyte ms) base)
  POST [ tint ]
    PROP () RETURN (Vint (Int.repr 0))
    SEP (sink nullval (os ++ wout t (sublist i (i + n) ms));
         data_at sh (tarray tschar (Zlength ms)) (map Vbyte ms) base).

Definition cwriter_write_spec :=
 DECLARE _Curl_cwriter_write
  WITH data : val, w : val, t : Z, sh : share, ms : list byte, base : val, i : Z, n : Z,
       os : list CurlCore.chout
  PRE [ tptr Tce, tptr (Tstruct _Curl_cwriter noattr), tint, tptr tschar, tulong ]
    PROP (readable_share sh; t = 1 \/ t = 68 \/ t = 84; 0 <= i; 0 <= n; i + n <= Zlength ms;
          Zlength ms <= Ptrofs.max_signed)
    PARAMS (data; w; Vint (Int.repr t); offset_val i base; Vlong (Int64.repr n))
    SEP (sink w os; data_at sh (tarray tschar (Zlength ms)) (map Vbyte ms) base)
  POST [ tint ]
    PROP () RETURN (Vint (Int.repr 0))
    SEP (sink w (os ++ wout t (sublist i (i + n) ms));
         data_at sh (tarray tschar (Zlength ms)) (map Vbyte ms) base).


Definition readwrite_spec :=
 DECLARE _httpchunk_readwrite
  WITH gv : globals, sh : share, shd : share, data : val, ch : val, w : val, buf : val,
       bs : list byte, pc : val, st : CurlCore.chst, hl : Z, os0 : list CurlCore.chout, left0 : Z
  PRE [ tptr Tce, tptr Tch, tptr (Tstruct _Curl_cwriter noattr), tptr tschar, tulong, tptr tulong ]
    PROP (readable_share sh; readable_share shd; Int.min_signed <= hl <= Int.max_signed;
          Zlength bs <= Ptrofs.max_signed; w = nullval \/ isptr w)
    PARAMS (data; ch; w; buf; Vlong (Int64.repr (Zlength bs)); pc)
    GLOBALS (gv)
    SEP (ch_rep st None left0 ch; data_at_ Ews tulong pc;
         data_at sh (tarray tschar (Zlength bs)) (map Vbyte bs) buf;
         field_at shd Tce [StructField _http_te_skip; StructField _set] (Vint Int.zero) data;
         field_at shd Tce [StructField _headerline; StructField _req] (Vint (Int.repr hl)) data;
         sink w os0;
         data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable);
         data_at Ers (tarray tschar 3) (map Vbyte crlf) (gv ___stringlit_1))
  POST [ tint ]
    EX rc : Z, EX k : Z,
    PROP ((fst (fst (run_of hl st bs)) = CurlCore.ChFailed -> rc <> 0) /\
          (fst (fst (run_of hl st bs)) <> CurlCore.ChFailed ->
             rc = 0 /\ k = Zlength bs - Zlength (snd (run_of hl st bs))))
    RETURN (Vint (Int.repr rc))
    SEP (ch_rep (fst (fst (run_of hl st bs))) None
           (if CurlCore.stopped st then left0 else Zlength (snd (run_of hl st bs))) ch;
         data_at Ews tulong (Vlong (Int64.repr k)) pc;
         data_at sh (tarray tschar (Zlength bs)) (map Vbyte bs) buf;
         field_at shd Tce [StructField _http_te_skip; StructField _set] (Vint Int.zero) data;
         field_at shd Tce [StructField _headerline; StructField _req] (Vint (Int.repr hl)) data;
         sink w (os0 ++ snd (fst (run_of hl st bs)));
         data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable);
         data_at Ers (tarray tschar 3) (map Vbyte crlf) (gv ___stringlit_1)).

Definition Gprog : funspecs :=
  [str_hex_spec; str_num_base_spec; verify_header_spec; dyn_reset_spec; dyn_ptr_spec; dyn_len_spec;
   dyn_addn_spec; sotouz_spec; bump_spec; client_write_spec; cwriter_write_spec; reset_spec;
   readwrite_spec].

(** ** The small functions *)

Lemma body_dyn_ptr : semax_body Vprog Gprog f_curlx_dyn_ptr dyn_ptr_spec.
Proof.
  start_function. unfold dyn_rep. destruct b; Intros; try (subst; discriminate).
  all: try Intros a; repeat dowhile0; forward; [entailer!! .. | ]; try forward.
  all: try (Exists a); try (rewrite H; unfold dyn_rep; simpl); entailer!!.
Qed.

Lemma body_dyn_len : semax_body Vprog Gprog f_curlx_dyn_len dyn_len_spec.
Proof.
  start_function. unfold dyn_rep. destruct b; Intros; try (subst; discriminate).
  all: try Intros a; repeat dowhile0; forward; [entailer!! .. | ]; try forward.
  all: try (Exists a); try (rewrite H; unfold dyn_rep; simpl); entailer!!.
Qed.

Lemma body_dyn_reset : semax_body Vprog Gprog f_curlx_dyn_reset dyn_reset_spec.
Proof.
  start_function. unfold dyn_rep. destruct b; Intros; try (subst; discriminate).
  - subst cs. repeat dowhile0. forward.
    match goal with |- semax _ ?P _ _ => forward_if P end.
    + exfalso. auto.
    + forward. entailer!!.
    + forward. rewrite H, dyn_rep_null. entailer!!.
  - Intros a. repeat dowhile0. forward.
    match goal with |- context [Vptr ?x ?y] => rename x into bb, y into ofs end.
    forward_if (PROP () LOCAL (temp _s p)
      SEP (data_at Ews Tdb (Vptr bb ofs, (Vlong (Int64.repr (Zlength cs)), (Vlong (Int64.repr a), Vlong (Int64.repr TOOBIG)))) p;
           data_at Ews (tarray tschar 1) [Vbyte Byte.zero] (Vptr bb ofs);
           memory_block Ews (a - 1) (offset_val 1 (Vptr bb ofs)))).
    + forward. forward; [entailer!!; list_solve|]. entailer!!. pose proof (Zlength_nonneg cs). apply reset_mem; lia.
    + forward. unfold TOOBIG in *.
      match goal with Hz : Int64.repr (Zlength cs) = Int64.zero |- _ =>
        apply (f_equal Int64.unsigned) in Hz; rewrite Int64.unsigned_repr in Hz by rep_lia; simpl in Hz end.
      assert (cs = []) by (apply Zlength_nil_inv; auto).
      subst cs. entailer!!. apply derives_refl.
    + forward. unfold dyn_rep. Exists a. entailer!!. pose proof (Zlength_nonneg cs). rewrite Zlength_nil. lia.
Qed.

Lemma body_sotouz : semax_body Vprog Gprog f_curlx_sotouz sotouz_spec.
Proof.
  start_function. repeat dowhile0. forward. apply prop_right.
  change (Int.signed (Int.not (Int.repr 0))) with (-1). rewrite Z.land_m1_r. reflexivity.
Qed.

Lemma body_reset : semax_body Vprog Gprog f_Curl_httpchunk_reset reset_spec.
Proof.
  start_function. forward. forward. forward.
  forward_call (b, cs, field_address Tch [StructField _trailer] ch).
  forward.
  replace (Int.zero_ext 8 (Int.repr ib)) with (Int.repr ib)
    by (rewrite zero_ext_inrange; [reflexivity|rewrite Int.unsigned_repr by rep_lia; simpl; lia]).
  replace (Int.zero_ext 8 (Int.repr 0)) with (Int.repr 0) by reflexivity.
  entailer!!.
Qed.

(** ** The decoder *)

Lemma run_stopped hl st bs : CurlCore.stopped st = true -> run_of hl st bs = (st, [], map cb bs).
Proof. intros H. unfold run_of. destruct (map cb bs) eqn:E; simpl; [reflexivity|]. rewrite H. reflexivity. Qed.

Lemma st_code_range st : 0 <= st_code st <= 9.
Proof. destruct st; simpl; lia. Qed.

Lemma st_code_8 st : st_code st = 8 -> st = CurlCore.ChDone.
Proof. destruct st; simpl; congruence. Qed.
Lemma st_code_9 st : st_code st = 9 -> st = CurlCore.ChFailed.
Proof. destruct st; simpl; congruence. Qed.
Lemma st_code_stopped st : st_code st <> 8 -> st_code st <> 9 -> CurlCore.stopped st = false.
Proof. destruct st; simpl; congruence. Qed.

Definition mid_of (k : Z) (bs : list byte) : option byte :=
  if k <? Zlength bs then Some (Znth k bs) else None.

(** [hexbuffer] holding the digits [s] and a NUL: a C string, and the rest. *)
Lemma hexbuf_eq ch s hb : Zlength hb = 18 -> Zlength s < 18 -> sublist 0 (Zlength s) hb = map Vbyte s ->
  Znth (Zlength s) hb = Vbyte Byte.zero -> ~ In Byte.zero s ->
  field_at Ews Tch (DOT _hexbuffer) hb ch =
  sepcon (cstring Ews s (field_address Tch (DOT _hexbuffer) ch))
  (data_at Ews (tarray tschar (18 - (Zlength s + 1))) (sublist (Zlength s + 1) 18 hb)
    (field_address0 (tarray tschar 18) (SUB (Zlength s + 1)) (field_address Tch (DOT _hexbuffer) ch))).
Proof.
  intros H1 H2 H3 H4 H5. pose proof (Zlength_nonneg s).
  rewrite field_at_data_at. unfold cstring. rewrite prop_true_andp by auto.
  change (nested_field_type Tch (DOT _hexbuffer)) with (tarray tschar 18).
  replace hb with (map Vbyte (s ++ [Byte.zero]) ++ sublist (Zlength s + 1) 18 hb) at 1.
  - rewrite (split2_data_at_Tarray_app (Zlength s + 1) 18); [reflexivity | list_solve | list_solve].
  - rewrite <- (sublist_same 0 18 hb) at 2 by lia.
    rewrite (sublist_split 0 (Zlength s + 1) 18) by lia. f_equal.
    rewrite (sublist_split 0 (Zlength s) (Zlength s + 1)) by lia. rewrite sublist_len_1 by lia.
    rewrite H3, H4, map_app. reflexivity.
Qed.

Lemma ds_eq ch v : field_at Ews Tch (DOT _datasize) v ch = data_at Ews tlong v (field_address Tch (DOT _datasize) ch).
Proof. rewrite field_at_data_at. reflexivity. Qed.

Lemma hexbuf_addr ch : field_compatible Tch [] ch ->
  force_val (sem_add_ptr_int tschar Signed (offset_val 49 ch) (Vint (Int.repr 0))) =
  field_address Tch (DOT _hexbuffer) ch.
Proof.
  intros H. rewrite field_address_offset by auto with field_compatible.
  destruct ch; try (destruct H; contradiction). simpl. f_equal.
  rewrite Ptrofs.add_assoc. f_equal.
Qed.

Lemma hex_nz (hcs : list byte) : Forall (fun x => CurlCore.isxdigit (cb x) = true) hcs -> ~ In Byte.zero hcs.
Proof.
  intros H Hin. rewrite Forall_forall in H. specialize (H _ Hin). rewrite cb_xd in H.
  apply xd_nz in H. auto.
Qed.

Lemma num_ok_le b m u n r : CurlCore.str_num_base b m u = CurlCore.NumOk n r -> (n <= m)%N.
Proof.
  unfold CurlCore.str_num_base. destruct (Bytes.span _ u) as [ds rest].
  destruct ds as [|d ds]; [discriminate|]. destruct (N.ltb_spec m (CurlCore.digits_value b (d :: ds))); [discriminate|].
  intros E; inversion E; subst. auto.
Qed.

(** The loop invariant: [k] bytes consumed; [chunk_run] on them reaches
    [s0] with outputs [os1]; then some iterations on byte [k] went from
    [s0] to [cur] with outputs [acc]. *)
Definition inv gv sh shd data ch w buf bs pc st hl os0 v_p : environ -> mpred :=
  @exp (environ -> mpred) _ Z (fun k =>
  @exp (environ -> mpred) _ CurlCore.chst (fun cur =>
  @exp (environ -> mpred) _ CurlCore.chst (fun s0 =>
  @exp (environ -> mpred) _ (list CurlCore.chout) (fun os1 =>
  @exp (environ -> mpred) _ (list CurlCore.chout) (fun acc =>
  PROP (0 <= k <= Zlength bs; run_of hl st (sublist 0 k bs) = (s0, os1, []);
        CurlCore.stopped s0 = false; CurlCore.stopped cur = false;
        (k < Zlength bs -> at_byte (Z.to_nat hl) s0 (cb (Znth k bs)) cur acc);
        (k = Zlength bs -> cur = s0 /\ acc = []))
  LOCAL (temp _buf (offset_val k buf); temp _blen (Vlong (Int64.repr (Zlength bs - k)));
         temp _data data; temp _ch ch; temp _cw_next w; temp _pconsumed pc;
         lvar _p (tptr tschar) v_p; gvars gv)
  SEP (ch_rep cur (mid_of k bs) 0 ch; data_at Ews tulong (Vlong (Int64.repr k)) pc;
       data_at_ Tsh (tptr tschar) v_p;
       data_at sh (tarray tschar (Zlength bs)) (map Vbyte bs) buf;
       field_at shd Tce [StructField _http_te_skip; StructField _set] (Vint Int.zero) data;
       field_at shd Tce [StructField _headerline; StructField _req] (Vint (Int.repr hl)) data;
       sink w (os0 ++ os1 ++ acc);
       data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable);
       data_at Ers (tarray tschar 3) (map Vbyte crlf) (gv ___stringlit_1))))))).

Lemma ch_ok_weaken st m l l' ds hi hb b tr :
  CurlCore.stopped st = false -> ch_ok st None l ds hi hb b tr -> ch_ok st m l' ds hi hb b tr.
Proof.
  intros Hs [H1 H2]. split; auto. destruct st; simpl in *; try discriminate; auto.
  destruct H2 as [H2 H3]. split; auto. intros E. destruct (H3 E) as [|(c & Hc & _)]; [auto|discriminate].
Qed.

Lemma ch_ok_none st m l ds hi hb b tr :
  ch_ok st m l ds hi hb b tr -> (st = CurlCore.ChTrailer [] -> b = nullval) -> ch_ok st None l ds hi hb b tr.
Proof.
  intros [H1 H2] Ht. split; auto. destruct st; auto.
  destruct H2 as [H2 H3]. split; auto. intros E. subst. left. apply Ht. rewrite E. reflexivity.
Qed.

(** Instantiate [ch_rep] with the fields as they are now. *)
Ltac ch_exists :=
  unfold ch_rep;
  match goal with |- context [field_at Ews Tch (DOT _datasize) ?ds ?chp] =>
  match goal with |- context [field_at Ews Tch (DOT _last_code) ?lc chp] =>
  match goal with |- context [field_at Ews Tch (DOT _hexindex) ?hi chp] =>
  match goal with |- context [field_at Ews Tch (DOT _hexbuffer) ?hb chp] =>
  match goal with |- context [dyn_rep ?b ?tr (field_address Tch (DOT _trailer) chp)] =>
  match goal with |- context [field_at Ews Tch (DOT _in_connect) (Vint (Int.repr ?ic)) chp] =>
    Exists ds lc hi hb b tr ic
  end end end end end end.

(** A [return CURLE_RECV_ERROR] after [state = CHUNK_FAILED] and
    [last_code = ...]; [Rf] says the model fails too. *)
(** Settle C comparisons of small integers. *)
Ltac byte_cmp :=
  repeat match goal with
  | |- context [Int.eq (Int.repr ?a) (Int.repr ?b)] =>
      let E := fresh in destruct (Z.eq_dec a b) as [E|E];
      [rewrite E, Int.eq_true
      | rewrite Int.eq_false by (let Hx := fresh in intro Hx; apply repr_inj_signed in Hx;
                                 [contradiction | rep_lia | rep_lia])]
  | |- context [Int.lt (Int.repr ?a) (Int.repr ?b)] =>
      unfold Int.lt; rewrite (Int.signed_repr a) by rep_lia; rewrite (Int.signed_repr b) by rep_lia
  | |- context [zlt ?a ?b] => destruct (zlt a b)
  | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
  | |- context [?a <=? ?b] => destruct (Z.leb_spec a b)
  end; simpl; try reflexivity; try lia.

(** An [if] followed by more code: copy the code into both branches. *)
Ltac if_dup := repeat (apply -> seq_assoc; abbreviate_semax); apply semax_if_seq; forward_if.

(** Close the invariant after a step that consumed the byte. *)
Ltac used_fin :=
  repeat match goal with |- _ /\ _ => split end;
  try (intros; apply at_byte_start);
  try (do 2 f_equal; lia);
  try (simpl oout; rewrite ?app_nil_r, ?app_assoc; cancel).

(** Close the invariant after a step that left the byte for the next one. *)
Ltac mid_fin Hb Hs Hi :=
  try (refine (at_byte_mid _ _ _ _ _ _ _ Hb Hs _ Hi); reflexivity);
  try (simpl oout; rewrite ?app_nil_r, ?app_assoc; cancel).

(** A branch that the values rule out. *)
Ltac bad_branch :=
  exfalso; unfold Int.zero, Int.one in *;
  first [ assumption | lia
        | match goal with Hx : Int.repr ?a = Int.repr ?b |- _ =>
            apply repr_inj_signed in Hx; [lia|rep_lia|rep_lia] end
        | match goal with Hx : Int.repr ?a <> Int.repr ?a |- _ => apply Hx; reflexivity end
        | match goal with Hx : _ <> _ |- _ => apply Hx; reflexivity end
        | match goal with Hx : isptr ?q, Hy : ?q = nullval |- _ => rewrite Hy in Hx; contradiction end
        | auto ].

Ltac fail_ret_rc Rf rc :=
  try dowhile0; forward; forward; try dowhile0; forward;
  match goal with |- context [data_at Ews tulong (Vlong (Int64.repr ?kk)) _] => Exists rc kk end;
  rewrite Rf; simpl fst; simpl snd; ch_exists; entailer!!;
  match goal with Hx : ch_ok _ _ _ _ _ _ _ _ |- _ => destruct Hx; split; [auto|exact I] end.

Ltac fail_ret Rf := fail_ret_rc Rf 56.

Lemma body_httpchunk_readwrite : semax_body Vprog Gprog f_httpchunk_readwrite readwrite_spec.
Proof.
  start_function.
  forward.
  unfold ch_rep. Intros ds lc hi hb b tr ic.
  pose proof (st_code_range st) as Rst.
  forward. forward.
  forward_if.
  { match goal with Hx : st_code st = 8 |- _ => apply st_code_8 in Hx end. subst st. forward.
    rewrite run_stopped by reflexivity. simpl fst; simpl snd.
    Exists 0 0. unfold ch_rep. Exists ds lc hi hb b tr ic. entailer!!.
    - split; [reflexivity|]. rewrite Zlength_map. lia.
    - rewrite app_nil_r. cancel. }
  forward.
  forward_if.
  { match goal with Hx : st_code st = 9 |- _ => apply st_code_9 in Hx end. subst st. forward.
    rewrite run_stopped by reflexivity. simpl fst; simpl snd.
    Exists 56 0. unfold ch_rep. Exists ds lc hi hb b tr ic. entailer!!.
    all: try (rewrite app_nil_r; cancel). }
  assert (Hns : CurlCore.stopped st = false) by (apply st_code_stopped; auto).
  forward. forward_if (temp _t'3 (Vint Int.zero)).
  { inversion H7. }
  { forward. entailer!!. }
  match goal with |- semax _ ?P _ _ => forward_if P end.
  { exfalso. auto. }
  { forward. entailer!!. }
  assert_PROP (isptr buf) as Pbuf by entailer!.
  forward_while (inv gv sh shd data ch w buf bs pc st hl os0 v_p).
  { Exists 0 st st (@nil CurlCore.chout) (@nil CurlCore.chout). unfold ch_rep.
    Exists ds lc hi hb b tr ic. rewrite sublist_nil.
    assert (P1 : 0 < Zlength bs -> at_byte (Z.to_nat hl) st (cb (Znth 0 bs)) st []) by (intros; apply at_byte_start).
    assert (P2 : 0 = Zlength bs -> st = st /\ @nil CurlCore.chout = []) by auto.
    assert (P3 : ch_ok st (mid_of 0 bs) 0 ds hi hb b tr) by (eapply ch_ok_weaken; eauto).
    entailer!!.
    all: try (simpl app; rewrite app_nil_r; cancel).
    all: rewrite isptr_offset_val_zero; auto. }
  { entailer!!. }
  { assert (Hk : k < Zlength bs).
    { destruct (zlt k (Zlength bs)); auto. assert (k = Zlength bs) by lia. subst k.
      rewrite Z.sub_diag in HRE. contradiction. }
    specialize (H11 Hk). clear H12.
    unfold ch_rep. Intros ds' lc' hi' hb' b' tr' ic'.
    assert_PROP (field_compatible (tarray tschar (Zlength bs)) [] buf) as FCb by entailer!.
    assert (Efa : offset_val k buf = field_address (tarray tschar (Zlength bs)) (SUB k) buf)
      by (rewrite arr_field_address by (auto; lia); simpl; f_equal; lia).
    assert (Hc : Znth k (map Vbyte bs) = Vbyte (Znth k bs)) by (rewrite Znth_map by lia; reflexivity).
    pose proof (byte_signed_range (Znth k bs)) as Rc.
    forward.
    assert (repable_signed (st_code cur)) by (pose proof (st_code_range cur); rep_lia).
    forward_if.
    all: try match goal with Hx : st_code ?cc = _ |- _ => destruct cc; simpl in Hx; try discriminate end.
    all: try (simpl in H10; discriminate).
    - (* CHUNK_HEX *)
      set (z := Byte.signed (Znth k bs)) in *.
      forward. try rewrite Hc.
      forward_if (temp _t'6 (Vint (Int.repr (Z.b2z (rng 48 57 z))))).
      { forward. try rewrite Hc. forward. entailer!!. unfold rng; byte_cmp. }
      { forward. entailer!!. unfold rng; byte_cmp. }
      forward_if (temp _t'7 (Vint (Int.repr (Z.b2z (orb (rng 48 57 z) (rng 97 102 z)))))).
      { forward. entailer!!. unfold rng in *.
        match goal with Hx : ((_ <=? z) && _)%bool = true |- _ => rewrite Hx end. reflexivity. }
      { forward. try rewrite Hc.
        forward_if (temp _t'7 (Vint (Int.repr (Z.b2z (orb (rng 48 57 z) (rng 97 102 z)))))).
        - forward. try rewrite Hc. forward. forward. entailer!!. unfold rng in *; byte_cmp.
        - forward. entailer!!. unfold rng in *; byte_cmp.
        - entailer!!. }
      forward_if (temp _t'8 (Vint (Int.repr (Z.b2z (xd z))))).
      { forward. entailer!!. unfold xd, rng in *.
        match goal with Hx : (_ || _)%bool = true |- _ => rewrite Hx end. reflexivity. }
      { forward. try rewrite Hc.
        forward_if (temp _t'8 (Vint (Int.repr (Z.b2z (xd z))))).
        - forward. try rewrite Hc. forward. forward. entailer!!. unfold xd, rng in *; byte_cmp.
        - forward. entailer!!. unfold xd, rng in *; byte_cmp.
        - entailer!!. }
      destruct H12 as [Hhb (hcs & Hhex & Hlen & Hhi & Hsub & Hxd & Hb' & Htr)]. subst hi' b' tr' hex.
      pose proof (cb_xd (Znth k bs)) as Hx. fold z in Hx.
      destruct (xd z) eqn:Xz.
      + (* a hex digit *)
        if_dup; [|bad_branch].
        pose proof (Zlength_nonneg hcs) as Lh.
        forward.
        { entailer!!. rep_lia. }
        forward_if.
        * (* the 18th digit: CHUNKE_TOO_LONG_HEX *)
          assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) (CurlCore.ChHex (map cb hcs)) (cb (Znth k bs)) =
                       (CurlCore.ChFailed, false, CurlCore.ONone)).
          { rewrite iter_hex, Hx, length_map.
            replace (CurlCore.CHUNK_MAXNUM_LEN <=? length hcs)%nat with true; [reflexivity|].
            symmetry. apply Nat.leb_le. unfold CurlCore.CHUNK_MAXNUM_LEN. rewrite Zlength_correct in *. lia. }
          pose proof (run_fail hl st bs k s0 _ os1 acc ltac:(lia) H8 H9 H11 H10 Hi) as Rf.
          fail_ret Rf.
        * (* stored in hexbuffer *)
          assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) (CurlCore.ChHex (map cb hcs)) (cb (Znth k bs)) =
                       (CurlCore.ChHex (map cb hcs ++ [cb (Znth k bs)]), true, CurlCore.ONone)).
          { rewrite iter_hex, Hx, length_map.
            replace (CurlCore.CHUNK_MAXNUM_LEN <=? length hcs)%nat with false; [reflexivity|].
            symmetry. apply Nat.leb_gt. unfold CurlCore.CHUNK_MAXNUM_LEN. rewrite Zlength_correct in *. lia. }
          pose proof (run_used hl st bs k s0 _ os1 acc ltac:(lia) H8 H9 H11 H10 _ _ Hi) as Ru.
          forward. forward. forward. try rewrite Hc.
          forward.
          forward. forward. forward. forward. forward.
          replace (Int.zero_ext 8 (Int.add (Int.repr (Zlength hcs)) (Int.repr 1))) with (Int.repr (Zlength hcs + 1))
            by (rewrite add_repr, zero_ext_inrange; [reflexivity|rewrite Int.unsigned_repr by rep_lia; simpl; lia]).
          Exists (k + 1, CurlCore.ChHex (map cb hcs ++ [cb (Znth k bs)]),
            CurlCore.ChHex (map cb hcs ++ [cb (Znth k bs)]), os1 ++ acc ++ oout CurlCore.ONone,
            @nil CurlCore.chout). simpl fst; simpl snd.
          ch_exists. entailer!!. all: used_fin.
          split; [list_solve|]. exists (hcs ++ [Znth k bs]).
          rewrite map_app, Zlength_app, Zlength_cons, Zlength_nil.
          split; [reflexivity|]. split; [lia|]. split; [reflexivity|].
          split; [|split; [apply Forall_app; split; auto|auto]].
          rewrite map_app. rewrite (sublist_split 0 (Zlength hcs) (Zlength hcs + 1)) by list_solve.
          rewrite sublist_upd_Znth_l by lia. rewrite Hsub. f_equal.
          rewrite sublist_len_1 by list_solve. rewrite upd_Znth_same by list_solve. reflexivity.
      + (* not a hex digit: the size is read *)
        if_dup; [bad_branch|].
        pose proof (Zlength_nonneg hcs) as Lh.
        forward.
        { entailer!!. rep_lia. }
        forward_if.
        * (* no digit at all *)
          assert (hcs = []) by (apply Zlength_nil_inv; apply repr_inj_signed in H12; rep_lia).
          subst hcs.
          assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) (CurlCore.ChHex (map cb [])) (cb (Znth k bs)) =
                       (CurlCore.ChFailed, false, CurlCore.ONone)) by (rewrite iter_hex, Hx; reflexivity).
          pose proof (run_fail hl st bs k s0 _ os1 acc ltac:(lia) H8 H9 H11 H10 Hi) as Rf.
          fail_ret Rf.
        * forward. forward. forward.
          rewrite hexbuf_addr by auto.
          assert (Hnz : ~ In Byte.zero hcs) by (apply hex_nz; auto).
          set (hb2 := upd_Znth (Zlength hcs) hb' (Vint (Int.repr 0))).
          assert (HB1 : Zlength hb2 = 18) by (subst hb2; list_solve).
          assert (HB2 : Zlength hcs < 18) by lia.
          assert (HB3 : sublist 0 (Zlength hcs) hb2 = map Vbyte hcs)
            by (subst hb2; rewrite sublist_upd_Znth_l by lia; auto).
          assert (HB4 : Znth (Zlength hcs) hb2 = Vbyte Byte.zero) by (subst hb2; rewrite upd_Znth_same by lia; reflexivity).
          rewrite (hexbuf_eq ch hcs hb2 HB1 HB2 HB3 HB4 Hnz).
          rewrite ds_eq. sep_apply (data_at_data_at_ Ews tlong ds' (field_address Tch (DOT _datasize) ch)).
          forward_call (gv, Ews, Tsh, Ews, v_p, field_address Tch (DOT _hexbuffer) ch, hcs,
                        field_address Tch (DOT _datasize) ch, 9223372036854775807).
          { entailer!!. simpl. rewrite field_address_offset by auto with field_compatible.
            destruct ch; try (destruct H4; contradiction). reflexivity. }
          rewrite <- ds_eq.
          sep_apply (derives_refl' _ _ (eq_sym (hexbuf_eq ch hcs hb2 HB1 HB2 HB3 HB4 Hnz))).
          assert (Hne : map cb hcs <> []).
          { intros Emp. apply map_eq_nil in Emp. subst hcs. match goal with Hx : Zlength _ <> 0 |- _ => apply Hx; reflexivity end. }
          unfold model. change (Z.to_N 16) with 16%N. change (Z.to_N 9223372036854775807) with CurlCore.OFF_T_MAX.
          destruct (CurlCore.str_num_base 16 CurlCore.OFF_T_MAX (map cb hcs)) as [n rest| |] eqn:Em;
            simpl res_code; simpl res_num.
          -- (* CHUNK_LF *)
            assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) (CurlCore.ChHex (map cb hcs)) (cb (Znth k bs)) =
                         (CurlCore.ChLf n, false, CurlCore.ONone)).
            { rewrite iter_hex, Hx. destruct (map cb hcs) eqn:Em'; [contradiction|]. rewrite Em. reflexivity. }
            forward_if; [bad_branch|].
            forward. forward.
            Exists (k, CurlCore.ChLf n, s0, os1, acc ++ oout CurlCore.ONone). simpl fst; simpl snd.
            ch_exists. entailer!!.
            ++ split; [intros; mid_fin H11 H10 Hi|].
               split; [list_solve|]. repeat split; auto. eapply num_ok_le; eauto.
            ++ mid_fin H11 H10 Hi.
          -- assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) (CurlCore.ChHex (map cb hcs)) (cb (Znth k bs)) =
                          (CurlCore.ChFailed, false, CurlCore.ONone))
               by (rewrite iter_hex, Hx; destruct (map cb hcs) eqn:Em'; [contradiction|]; rewrite Em; reflexivity).
             pose proof (run_fail hl st bs k s0 _ os1 acc ltac:(lia) H8 H9 H11 H10 Hi) as Rf.
             forward_if; [|bad_branch]. fail_ret Rf.
          -- assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) (CurlCore.ChHex (map cb hcs)) (cb (Znth k bs)) =
                          (CurlCore.ChFailed, false, CurlCore.ONone))
               by (rewrite iter_hex, Hx; destruct (map cb hcs) eqn:Em'; [contradiction|]; rewrite Em; reflexivity).
             pose proof (run_fail hl st bs k s0 _ os1 acc ltac:(lia) H8 H9 H11 H10 Hi) as Rf.
             forward_if; [|bad_branch]. fail_ret Rf.
    - (* CHUNK_LF *)
      destruct H12 as [Hhb (Hds & Hn & Hb' & Htr)]. subst ds' b' tr'.
      assert (Hn' : 0 <= Z.of_N size <= Int64.max_signed)
        by (unfold CurlCore.OFF_T_MAX in Hn; split; [lia|]; change Int64.max_signed with 9223372036854775807; lia).
      forward. try rewrite Hc.
      pose proof (cb_lf (Znth k bs)) as Hlf.
      destruct (Z.eqb_spec (Byte.signed (Znth k bs)) 10) as [E10|E10].
      + destruct (N.eqb_spec size 0) as [Z0|Z0].
        * (* LF, size 0: CHUNK_TRAILER *)
          subst size.
          assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) (CurlCore.ChLf 0) (cb (Znth k bs)) =
                       (CurlCore.ChTrailer [], true, CurlCore.ONone)) by (simpl; rewrite Hlf; reflexivity).
          pose proof (run_used hl st bs k s0 _ os1 acc ltac:(lia) H8 H9 H11 H10 _ _ Hi) as Ru.
          if_dup; [|bad_branch].
          forward. if_dup; [|bad_branch].
          forward. forward. forward. forward. forward. forward.
          Exists (k + 1, CurlCore.ChTrailer [], CurlCore.ChTrailer [], os1 ++ acc ++ oout CurlCore.ONone,
            @nil CurlCore.chout). simpl fst; simpl snd.
          ch_exists. entailer!!. all: used_fin.
          split; [exact Hhb|]. split; [reflexivity|]. intros _. left. reflexivity.
        * (* LF, size > 0: CHUNK_DATA *)
          assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) (CurlCore.ChLf size) (cb (Znth k bs)) =
                       (CurlCore.ChData size, true, CurlCore.ONone))
            by (simpl; rewrite Hlf; destruct (N.eqb_spec size 0); [contradiction|reflexivity]).
          pose proof (run_used hl st bs k s0 _ os1 acc ltac:(lia) H8 H9 H11 H10 _ _ Hi) as Ru.
          if_dup; [|bad_branch].
          forward. if_dup.
          { exfalso. apply Z0. apply (f_equal Int64.unsigned) in H15.
            rewrite Int64.unsigned_repr in H15 by rep_lia. simpl in H15. lia. }
          forward. dowhile0. forward. forward. forward. forward. forward.
          Exists (k + 1, CurlCore.ChData size, CurlCore.ChData size, os1 ++ acc ++ oout CurlCore.ONone,
            @nil CurlCore.chout). simpl fst; simpl snd.
          ch_exists. entailer!!. all: used_fin.
          split; [exact Hhb|]. repeat split; auto. lia.
      + (* not LF: stay in CHUNK_LF *)
        assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) (CurlCore.ChLf size) (cb (Znth k bs)) =
                     (CurlCore.ChLf size, true, CurlCore.ONone))
          by (simpl; rewrite Hlf; reflexivity).
        pose proof (run_used hl st bs k s0 _ os1 acc ltac:(lia) H8 H9 H11 H10 _ _ Hi) as Ru.
        if_dup; [bad_branch|].
        forward. forward. forward. forward. forward.
        Exists (k + 1, CurlCore.ChLf size, CurlCore.ChLf size, os1 ++ acc ++ oout CurlCore.ONone,
          @nil CurlCore.chout). simpl fst; simpl snd.
        ch_exists. entailer!!. all: used_fin.
        split; [exact Hhb|]. repeat split; auto.
    - (* CHUNK_DATA *)
      match goal with Hx : CurlCore.stopped (CurlCore.ChData ?x) = false |- _ => rename x into dn end.
      destruct H12 as [Hhb (Hds & Hn & Hn0 & Hb' & Htr)]. subst ds' b' tr'.
      assert (Hn' : 0 < Z.of_N dn <= Int64.max_signed)
        by (unfold CurlCore.OFF_T_MAX in Hn; split; [lia|]; change Int64.max_signed with 9223372036854775807; lia).
      set (p := Z.min (Z.of_N dn) (Zlength bs - k)).
      forward. forward.
      forward_if (temp _piece (Vlong (Int64.repr p))).
      { forward. forward_call (Z.of_N dn). forward. entailer!!.
        unfold Int64.lt in *. rewrite !Int64.signed_repr in * by rep_lia.
        destruct (zlt _ _); [|discriminate]. subst p. rewrite Z.min_l by lia. reflexivity. }
      { forward. entailer!!.
        unfold Int64.lt in *. rewrite !Int64.signed_repr in * by rep_lia.
        destruct (zlt _ _); [discriminate|]. subst p. rewrite Z.min_r by lia. reflexivity. }
      assert (Hp : 1 <= p <= Zlength bs - k /\ p <= Z.of_N dn) by (subst p; lia).
      pose proof (run_data_piece hl st bs k s0 os1 acc dn p ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) H8 H9 H11) as Rp.
      forward.
      forward_if (temp _t'12 (Vint (Int.repr 1))).
      { forward. forward. entailer!!. }
      { bad_branch. }
      if_dup; [|bad_branch].
      destruct H1 as [Hw|Hw].
      + subst w. if_dup; [bad_branch|].
        forward_call (data, 1, sh, bs, buf, k, p, os0 ++ os1 ++ acc).
        if_dup; [bad_branch|].
        forward. forward. forward. forward. forward. forward. try dowhile0. forward.
        rewrite !sub64_repr, add64_repr. rewrite add_buf by (auto; rep_lia).
        unfold wout; rewrite Z.eqb_refl.
        if_dup.
        * (* the chunk is over: CHUNK_POSTLF *)
          assert (Ep : p = Z.of_N dn).
          { match goal with Hx : Int64.repr _ = Int64.zero |- _ =>
              apply (f_equal Int64.signed) in Hx; rewrite Int64.signed_repr in Hx by rep_lia;
              change (Int64.signed Int64.zero) with 0 in Hx end. lia. }
          rewrite (proj2 (Z.eqb_eq _ _) Ep) in Rp.
          forward. forward.
          Exists (k + p, CurlCore.ChPostLf, CurlCore.ChPostLf,
            os1 ++ acc ++ map CurlCore.OData (map cb (sublist k (k + p) bs)), @nil CurlCore.chout).
          simpl fst; simpl snd.
          ch_exists. entailer!!. all: used_fin.
          split; [exact Hhb|]. auto.
        * (* more data to come *)
          assert (Ep : p <> Z.of_N dn).
          { intros Ep. match goal with Hx : Int64.repr (Z.of_N dn - p) <> _ |- _ => apply Hx end.
            rewrite Ep, Z.sub_diag. reflexivity. }
          rewrite (proj2 (Z.eqb_neq _ _) Ep) in Rp.
          forward.
          Exists (k + p, CurlCore.ChData (dn - Z.to_N p), CurlCore.ChData (dn - Z.to_N p),
            os1 ++ acc ++ map CurlCore.OData (map cb (sublist k (k + p) bs)), @nil CurlCore.chout).
          simpl fst; simpl snd.
          ch_exists. entailer!!. all: used_fin.
          split; [exact Hhb|]. rewrite N2Z.inj_sub, Z2N.id by lia. repeat split; auto; lia.
      + if_dup; [|bad_branch].
        forward_call (data, w, 1, sh, bs, buf, k, p, os0 ++ os1 ++ acc).
        if_dup; [bad_branch|].
        forward. forward. forward. forward. forward. forward. try dowhile0. forward.
        rewrite !sub64_repr, add64_repr. rewrite add_buf by (auto; rep_lia).
        unfold wout; rewrite Z.eqb_refl.
        if_dup.
        * (* the chunk is over: CHUNK_POSTLF *)
          assert (Ep : p = Z.of_N dn).
          { match goal with Hx : Int64.repr _ = Int64.zero |- _ =>
              apply (f_equal Int64.signed) in Hx; rewrite Int64.signed_repr in Hx by rep_lia;
              change (Int64.signed Int64.zero) with 0 in Hx end. lia. }
          rewrite (proj2 (Z.eqb_eq _ _) Ep) in Rp.
          forward. forward.
          Exists (k + p, CurlCore.ChPostLf, CurlCore.ChPostLf,
            os1 ++ acc ++ map CurlCore.OData (map cb (sublist k (k + p) bs)), @nil CurlCore.chout).
          simpl fst; simpl snd.
          ch_exists. entailer!!. all: used_fin.
          split; [exact Hhb|]. auto.
        * (* more data to come *)
          assert (Ep : p <> Z.of_N dn).
          { intros Ep. match goal with Hx : Int64.repr (Z.of_N dn - p) <> _ |- _ => apply Hx end.
            rewrite Ep, Z.sub_diag. reflexivity. }
          rewrite (proj2 (Z.eqb_neq _ _) Ep) in Rp.
          forward.
          Exists (k + p, CurlCore.ChData (dn - Z.to_N p), CurlCore.ChData (dn - Z.to_N p),
            os1 ++ acc ++ map CurlCore.OData (map cb (sublist k (k + p) bs)), @nil CurlCore.chout).
          simpl fst; simpl snd.
          ch_exists. entailer!!. all: used_fin.
          split; [exact Hhb|]. rewrite N2Z.inj_sub, Z2N.id by lia. repeat split; auto; lia.
    - (* CHUNK_POSTLF *)
      destruct H12 as [Hhb (Hb' & Htr)]. subst b' tr'.
      forward. try rewrite Hc.
      pose proof (cb_lf (Znth k bs)) as Hlf. pose proof (cb_cr (Znth k bs)) as Hcr.
      destruct (Z.eqb_spec (Byte.signed (Znth k bs)) 10) as [E10|E10];
      [|destruct (Z.eqb_spec (Byte.signed (Znth k bs)) 13) as [E13|E13]].
      + (* LF: next chunk, CHUNK_HEX *)
        assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) CurlCore.ChPostLf (cb (Znth k bs)) =
                     (CurlCore.ChHex [], true, CurlCore.ONone)) by (simpl; rewrite Hlf; reflexivity).
        pose proof (run_used hl st bs k s0 _ os1 acc ltac:(lia) H8 H9 H11 H10 _ _ Hi) as Ru.
        if_dup; [|bad_branch].
        forward.
        forward_call (data, ch, nullval, @nil byte, 0).
        forward. forward. forward. forward. forward.
        Exists (k + 1, CurlCore.ChHex [], CurlCore.ChHex [], os1 ++ acc ++ oout CurlCore.ONone,
          @nil CurlCore.chout). simpl fst; simpl snd.
        ch_exists. entailer!!. all: used_fin.
        split; [exact Hhb|]. exists (@nil byte). rewrite Zlength_nil, sublist_nil.
        split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [constructor|]. auto.
      + (* CR: skipped *)
        assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) CurlCore.ChPostLf (cb (Znth k bs)) =
                     (CurlCore.ChPostLf, true, CurlCore.ONone)) by (simpl; rewrite Hlf, Hcr; reflexivity).
        pose proof (run_used hl st bs k s0 _ os1 acc ltac:(lia) H8 H9 H11 H10 _ _ Hi) as Ru.
        if_dup; [bad_branch|].
        forward. if_dup; [bad_branch|].
        forward. forward. forward. forward. forward.
        Exists (k + 1, CurlCore.ChPostLf, CurlCore.ChPostLf, os1 ++ acc ++ oout CurlCore.ONone,
          @nil CurlCore.chout). simpl fst; simpl snd.
        ch_exists. entailer!!. all: used_fin.
        split; [exact Hhb|]. auto.
      + (* anything else: bad chunk *)
        assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) CurlCore.ChPostLf (cb (Znth k bs)) =
                     (CurlCore.ChFailed, false, CurlCore.ONone)) by (simpl; rewrite Hlf, Hcr; reflexivity).
        pose proof (run_fail hl st bs k s0 _ os1 acc ltac:(lia) H8 H9 H11 H10 Hi) as Rf.
        if_dup; [bad_branch|].
        forward. if_dup; [|bad_branch].
        fail_ret Rf.
    - (* CHUNK_TRAILER *)
      match goal with Hx : CurlCore.stopped (CurlCore.ChTrailer ?x) = false |- _ => rename x into t end.
      destruct H12 as [Hhb (Htr & Hmid)]. subst t.
      forward. try rewrite Hc.
      forward_if (temp _t'22 (Vint (Int.repr (Z.b2z (orb (Byte.signed (Znth k bs) =? 13) (Byte.signed (Znth k bs) =? 10)))))).
      { forward. entailer!!. byte_cmp. }
      { forward. try rewrite Hc. forward. entailer!!. byte_cmp. }
      pose proof (cb_nl (Znth k bs)) as Hn.
      assert (Hlen : length (map cb tr') = Z.to_nat (Zlength tr')) by (rewrite length_map, Zlength_correct; lia).
      destruct (orb (Byte.signed (Znth k bs) =? 13) (Byte.signed (Znth k bs) =? 10)) eqn:Enl.
      + (* CR or LF: the end of a trailer line *)
        rewrite orb_comm in Enl. rewrite Enl in Hn.
        if_dup; [|bad_branch].
        forward_call (b', tr', field_address Tch (DOT _trailer) ch).
        destruct tr' as [|x0 tr0] eqn:Etr.
        * (* no trailer line: the final CRLF *)
          assert (Hb0 : b' = nullval).
          { destruct (Hmid eq_refl) as [|(c' & Hc' & Hnl)]; auto. exfalso.
            unfold mid_of in Hc'. rewrite (proj2 (Z.ltb_lt _ _) Hk) in Hc'. inversion Hc'; subst c'.
            rewrite Hn in Hnl. discriminate. }
          subst b'.
          assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) (CurlCore.ChTrailer (map cb [])) (cb (Znth k bs)) =
                       (CurlCore.ChTrailerPostCr, false, CurlCore.ONone))
            by (cbn [CurlCore.chunk_iter]; rewrite Hn; reflexivity).
          if_dup; [bad_branch|].
          forward. forward.
          Exists (k, CurlCore.ChTrailerPostCr, s0, os1, acc ++ oout CurlCore.ONone). simpl fst; simpl snd.
          ch_exists. entailer!!. all: mid_fin H11 H10 Hi.
          split; [intros; mid_fin H11 H10 Hi | split; [exact Hhb | reflexivity]].
        * (* a trailer line *)
          rewrite <- Etr in *.
          sep_apply (dyn_rep_ptr b' tr' (field_address Tch (DOT _trailer) ch) ltac:(subst tr'; discriminate)).
          Intros.
          if_dup.
          { destruct b'; try contradiction. unfold dyn_rep. Intros a. entailer!!. }
          2: bad_branch.
          forward_call (b', tr', field_address Tch (DOT _trailer) ch, Ers, crlf, gv ___stringlit_1, 0, 2).
          Intros b2.
          assert (E2 : (CurlCore.DYN_H1_TRAILER <? length (cb x0 :: map cb tr0) + 3)%nat = (TOOBIG <? Zlength tr' + 2 + 1))
            by (rewrite Etr; change (cb x0 :: map cb tr0) with (map cb (x0 :: tr0)); rewrite ltb_len, Zlength_map; f_equal; lia).
          destruct (TOOBIG <? Zlength tr' + 2 + 1) eqn:Etb.
          -- (* too long *)
            assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) (CurlCore.ChTrailer (map cb tr')) (cb (Znth k bs)) =
                         (CurlCore.ChFailed, false, CurlCore.ONone))
              by (rewrite Etr; cbn [CurlCore.chunk_iter map]; rewrite Hn, E2; reflexivity).
            pose proof (run_fail hl st bs k s0 _ os1 acc ltac:(lia) H8 H9 H11 H10 Hi) as Rf.
            forward_if; [|bad_branch]. fail_ret_rc Rf 100.
          -- forward_if; [bad_branch|].
            change (sublist 0 (0 + 2) crlf) with [Byte.repr 13; Byte.repr 10].
            set (cs := tr' ++ [Byte.repr 13; Byte.repr 10]).
            assert (Ecs : map cb cs = map cb tr' ++ [Bytes.CR; Bytes.LF]) by (unfold cs; rewrite map_app, crlf_cb; reflexivity).
            assert (Lcs : Zlength cs = Zlength tr' + 2) by (unfold cs; list_solve).
            clearbody cs.
            forward_call (b2, cs, field_address Tch (DOT _trailer) ch).
            forward_call (b2, cs, field_address Tch (DOT _trailer) ch).
            destruct b2 as [| | | | |tb tofs]; try contradiction. unfold dyn_rep. Intros a.
            rewrite arr_snoc. flatten_sepcon_in_SEP.
            forward_call (shd, Ews, data, hl, Vptr tb tofs, cs).
            { apply Z.ltb_ge in Etb. pose proof (Zlength_nonneg tr'). unfold TOOBIG in *. repeat split; auto; rep_lia. }
            assert (Hiv : CurlCore.chunk_iter (Z.to_nat hl) (CurlCore.ChTrailer (map cb tr')) (cb (Znth k bs)) =
              if CurlCore.verify_header (map cb cs) (Z.to_nat hl)
              then (CurlCore.ChTrailerCr, negb (Bytes.byte_eqb (cb (Znth k bs)) Bytes.LF), CurlCore.OTrailer (map cb cs))
              else (CurlCore.ChFailed, false, CurlCore.ONone))
              by (rewrite Ecs, Etr; cbn [CurlCore.chunk_iter map]; rewrite Hn, E2; reflexivity).
            destruct (CurlCore.verify_header (map cb cs) (Z.to_nat hl)) eqn:Ev.
            2: { pose proof (run_fail hl st bs k s0 _ os1 acc ltac:(lia) H8 H9 H11 H10 Hiv) as Rf.
                 forward_if; [|bad_branch].
                 sep_apply (derives_refl' _ _ (eq_sym (arr_snoc Ews cs Byte.zero (Vptr tb tofs)))).
                 sep_apply (dyn_fold tb tofs cs a (field_address Tch (DOT _trailer) ch) ltac:(unfold TOOBIG in *; lia)).
                 fail_ret_rc Rf 8. }
            forward_if; [bad_branch|].
            forward.
            if_dup; [|bad_branch].
            forward. forward.
            { entailer!!; rep_lia. }
            forward_if (temp _hd_type (Vint (Int.repr (if ic' =? 0 then 68 else 84)))).
            { forward. entailer!!. destruct (Z.eqb_spec ic' 0); [|reflexivity].
              subst ic'. exfalso. match goal with Hx : typed_true _ _ |- _ => inversion Hx end. }
            { forward. entailer!!. destruct (Z.eqb_spec ic' 0); [reflexivity|]. exfalso.
              match goal with Hx : typed_false _ _ |- _ => unfold typed_false in Hx; simpl in Hx end.
              rewrite Int.eq_false in * by (intro Ei; apply repr_inj_unsigned in Ei; rep_lia).
              discriminate. }
            set (ht := if ic' =? 0 then 68 else 84).
            assert (Ht : ht = 68 \/ ht = 84) by (subst ht; destruct (ic' =? 0); auto).
            clearbody ht.
            assert (Hw1 : wout ht (sublist 0 (0 + Zlength cs) cs) = [CurlCore.OTrailer (map cb cs)])
              by (rewrite Z.add_0_l, sublist_same by lia; unfold wout; destruct Ht as [-> | ->]; reflexivity).
            destruct H1 as [Hw|Hw].
            ** subst w. if_dup; [bad_branch|].
            forward_call (data, ht, Ews, cs, Vptr tb tofs, 0, Zlength cs, os0 ++ os1 ++ acc).
            { pose proof (Zlength_nonneg cs). unfold TOOBIG in *. repeat split; auto; rep_lia. }
            try dowhile0.
            forward_if; [bad_branch|].
            forward_call (data, Zlength cs).
            forward_if; [bad_branch|].
            rewrite Hw1.
            sep_apply (derives_refl' _ _ (eq_sym (arr_snoc Ews cs Byte.zero (Vptr tb tofs)))).
            sep_apply (dyn_fold tb tofs cs a (field_address Tch (DOT _trailer) ch) ltac:(unfold TOOBIG in *; lia)).
            forward_call (Vptr tb tofs, cs, field_address Tch (DOT _trailer) ch).
            forward. forward. try rewrite Hc.
            change (Zlength crlf) with 3.
            rewrite cb_lf in Hiv.
            if_dup.
            ++ (* LF: the byte stays for CHUNK_TRAILER_CR *)
              assert (E10 : Byte.signed (Znth k bs) = 10) by lia.
              rewrite (proj2 (Z.eqb_eq _ _) E10) in Hiv. simpl negb in Hiv.
              forward.
              Exists (k, CurlCore.ChTrailerCr, s0, os1, acc ++ oout (CurlCore.OTrailer (map cb cs))). simpl fst; simpl snd.
              ch_exists. entailer!!. all: mid_fin H11 H10 Hiv.
              split; [intros; mid_fin H11 H10 Hiv | split; [exact Hhb | reflexivity]].
            ++ (* CR: consumed *)
              assert (E10 : Byte.signed (Znth k bs) <> 10) by lia.
              rewrite (proj2 (Z.eqb_neq _ _) E10) in Hiv. simpl negb in Hiv.
              pose proof (run_used hl st bs k s0 _ os1 acc ltac:(lia) H8 H9 H11 H10 _ _ Hiv) as Ru.
              forward. forward. forward. forward. forward.
              Exists (k + 1, CurlCore.ChTrailerCr, CurlCore.ChTrailerCr,
                os1 ++ acc ++ oout (CurlCore.OTrailer (map cb cs)), @nil CurlCore.chout). simpl fst; simpl snd.
              ch_exists. entailer!!. all: used_fin.
              split; [exact Hhb | reflexivity].
            ** if_dup; [|bad_branch].
            forward_call (data, w, ht, Ews, cs, Vptr tb tofs, 0, Zlength cs, os0 ++ os1 ++ acc).
            { pose proof (Zlength_nonneg cs). unfold TOOBIG in *. repeat split; auto; rep_lia. }
            try dowhile0.
            forward_if; [bad_branch|].
            forward_call (data, Zlength cs).
            forward_if; [bad_branch|].
            rewrite Hw1.
            sep_apply (derives_refl' _ _ (eq_sym (arr_snoc Ews cs Byte.zero (Vptr tb tofs)))).
            sep_apply (dyn_fold tb tofs cs a (field_address Tch (DOT _trailer) ch) ltac:(unfold TOOBIG in *; lia)).
            forward_call (Vptr tb tofs, cs, field_address Tch (DOT _trailer) ch).
            forward. forward. try rewrite Hc.
            change (Zlength crlf) with 3.
            rewrite cb_lf in Hiv.
            if_dup.
            ++ (* LF: the byte stays for CHUNK_TRAILER_CR *)
              assert (E10 : Byte.signed (Znth k bs) = 10) by lia.
              rewrite (proj2 (Z.eqb_eq _ _) E10) in Hiv. simpl negb in Hiv.
              forward.
              Exists (k, CurlCore.ChTrailerCr, s0, os1, acc ++ oout (CurlCore.OTrailer (map cb cs))). simpl fst; simpl snd.
              ch_exists. entailer!!. all: mid_fin H11 H10 Hiv.
              split; [intros; mid_fin H11 H10 Hiv | split; [exact Hhb | reflexivity]].
            ++ (* CR: consumed *)
              assert (E10 : Byte.signed (Znth k bs) <> 10) by lia.
              rewrite (proj2 (Z.eqb_neq _ _) E10) in Hiv. simpl negb in Hiv.
              pose proof (run_used hl st bs k s0 _ os1 acc ltac:(lia) H8 H9 H11 H10 _ _ Hiv) as Ru.
              forward. forward. forward. forward. forward.
              Exists (k + 1, CurlCore.ChTrailerCr, CurlCore.ChTrailerCr,
                os1 ++ acc ++ oout (CurlCore.OTrailer (map cb cs)), @nil CurlCore.chout). simpl fst; simpl snd.
              ch_exists. entailer!!. all: used_fin.
              split; [exact Hhb | reflexivity].

      + (* any other byte: appended *)
        rewrite orb_comm in Enl. rewrite Enl in Hn.
        if_dup; [bad_branch|].
        forward_call (b', tr', field_address Tch (DOT _trailer) ch, sh, bs, buf, k, 1).
        Intros b2.
        destruct (TOOBIG <? Zlength tr' + 1 + 1) eqn:Etb.
        all: assert (E1 : (CurlCore.DYN_H1_TRAILER <? length (map cb tr') + 2)%nat = (TOOBIG <? Zlength tr' + 1 + 1))
               by (rewrite ltb_len, Zlength_map; f_equal; lia).
        all: rewrite Etb in E1.
        * assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) (CurlCore.ChTrailer (map cb tr')) (cb (Znth k bs)) =
                       (CurlCore.ChFailed, false, CurlCore.ONone))
            by (cbn [CurlCore.chunk_iter]; rewrite Hn, E1; reflexivity).
          pose proof (run_fail hl st bs k s0 _ os1 acc ltac:(lia) H8 H9 H11 H10 Hi) as Rf.
          forward_if; [|bad_branch]. fail_ret_rc Rf 100.
        * assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) (CurlCore.ChTrailer (map cb tr')) (cb (Znth k bs)) =
                       (CurlCore.ChTrailer (map cb tr' ++ [cb (Znth k bs)]), true, CurlCore.ONone))
            by (cbn [CurlCore.chunk_iter]; rewrite Hn, E1; reflexivity).
          pose proof (run_used hl st bs k s0 _ os1 acc ltac:(lia) H8 H9 H11 H10 _ _ Hi) as Ru.
          forward_if; [bad_branch|].
          forward. forward. forward. forward. forward.
          rewrite sublist_len_1 by lia.
          Exists (k + 1, CurlCore.ChTrailer (map cb tr' ++ [cb (Znth k bs)]),
            CurlCore.ChTrailer (map cb tr' ++ [cb (Znth k bs)]), os1 ++ acc ++ oout CurlCore.ONone,
            @nil CurlCore.chout). simpl fst; simpl snd.
          ch_exists. entailer!!. all: used_fin.
          split; [exact Hhb|]. rewrite map_app. split; [reflexivity|]. intros Hx. exfalso.
          apply app_eq_nil in Hx. destruct Hx; discriminate.
    - (* CHUNK_TRAILER_CR *)
      forward. try rewrite Hc.
      forward_if.
      + assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) CurlCore.ChTrailerCr (cb (Znth k bs)) =
                     (CurlCore.ChTrailerPostCr, true, CurlCore.ONone))
          by (simpl; rewrite cb_lf; replace (Byte.signed (Znth k bs) =? 10) with true by lia; reflexivity).
        pose proof (run_used hl st bs k s0 CurlCore.ChTrailerCr os1 acc ltac:(lia) H8 H9 H11 H10 _ _ Hi) as Ru.
        forward. forward. forward. forward. forward. forward.
        Exists (k + 1, CurlCore.ChTrailerPostCr, CurlCore.ChTrailerPostCr, os1 ++ acc ++ oout CurlCore.ONone,
          @nil CurlCore.chout). simpl fst; simpl snd.
        ch_exists. entailer!!. all: used_fin.
      + assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) CurlCore.ChTrailerCr (cb (Znth k bs)) =
                     (CurlCore.ChFailed, false, CurlCore.ONone))
          by (simpl; rewrite cb_lf; replace (Byte.signed (Znth k bs) =? 10) with false by lia; reflexivity).
        pose proof (run_fail hl st bs k s0 CurlCore.ChTrailerCr os1 acc ltac:(lia) H8 H9 H11 H10 Hi) as Rf.
        fail_ret Rf.
    - (* CHUNK_TRAILER_POSTCR *)
      forward. try rewrite Hc.
      forward_if (temp _t'23 (Vint (Int.repr (Z.b2z (andb (negb (Byte.signed (Znth k bs) =? 13))
                                                        (negb (Byte.signed (Znth k bs) =? 10))))))).
      { forward. try rewrite Hc. forward. entailer!!. byte_cmp. }
      { forward. entailer!!. byte_cmp. }
      assert (Hn : CurlCore.isnewline (cb (Znth k bs)) = orb (Byte.signed (Znth k bs) =? 10) (Byte.signed (Znth k bs) =? 13))
        by apply cb_nl.
      pose proof (cb_cr (Znth k bs)) as Hcr.
      destruct (Z.eqb_spec (Byte.signed (Znth k bs)) 13) as [E13|E13];
      [|destruct (Z.eqb_spec (Byte.signed (Znth k bs)) 10) as [E10|E10]]; simpl in Hn, Hcr;
        rewrite ?orb_true_r in Hn; cbn [negb andb orb Z.b2z].
      + (* CR: consumed, CHUNK_STOP *)
        assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) CurlCore.ChTrailerPostCr (cb (Znth k bs)) =
                     (CurlCore.ChStop, true, CurlCore.ONone)) by (simpl; rewrite Hn, Hcr; reflexivity).
        pose proof (run_used hl st bs k s0 _ os1 acc ltac:(lia) H8 H9 H11 H10 _ _ Hi) as Ru.
        forward_if; [exfalso; auto|].
        forward. try rewrite Hc.
        if_dup; [|exfalso; rewrite E13 in *; auto].
        forward. forward. forward. forward. forward. forward.
        Exists (k + 1, CurlCore.ChStop, CurlCore.ChStop, os1 ++ acc ++ oout CurlCore.ONone,
          @nil CurlCore.chout). simpl fst; simpl snd.
        ch_exists. entailer!!. all: used_fin.
      + (* LF: CHUNK_STOP, the byte stays *)
        assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) CurlCore.ChTrailerPostCr (cb (Znth k bs)) =
                     (CurlCore.ChStop, false, CurlCore.ONone)) by (simpl; rewrite Hn, Hcr; reflexivity).
        forward_if; [exfalso; auto|].
        forward. try rewrite Hc.
        if_dup; [exfalso; lia|].
        forward. forward.
        Exists (k, CurlCore.ChStop, s0, os1, acc ++ oout CurlCore.ONone). simpl fst; simpl snd.
        ch_exists. entailer!!. all: mid_fin H11 H10 Hi.
      + (* not a newline: back to CHUNK_TRAILER *)
        assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) CurlCore.ChTrailerPostCr (cb (Znth k bs)) =
                     (CurlCore.ChTrailer [], false, CurlCore.ONone)) by (simpl; rewrite Hn, Hcr; reflexivity).
        forward_if; [|bad_branch].
        forward. forward.
        Exists (k, CurlCore.ChTrailer [], s0, os1, acc ++ oout CurlCore.ONone). simpl fst; simpl snd.
        ch_exists. entailer!!.
        * split; [intros; mid_fin H11 H10 Hi|].
          destruct H12 as [Hhb Htr]. subst tr'. split; [exact Hhb|]. split; [reflexivity|].
          intros _. right. exists (Znth k bs). split; [unfold mid_of; rewrite (proj2 (Z.ltb_lt _ _) Hk); reflexivity|].
          rewrite Hn. reflexivity.
        * mid_fin H11 H10 Hi.
    - (* CHUNK_STOP *)
      forward. try rewrite Hc.
      forward_if.
      + assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) CurlCore.ChStop (cb (Znth k bs)) = (CurlCore.ChDone, true, CurlCore.ONone))
          by (simpl; rewrite cb_lf; replace (Byte.signed (Znth k bs) =? 10) with true by lia; reflexivity).
        pose proof (run_done hl st bs k s0 CurlCore.ChStop os1 acc ltac:(lia) H8 H9 H11 H10 Hi) as Rd.
        forward. forward. forward. forward. forward. dowhile0. forward.
        Exists 0 (k + 1). rewrite Rd, Hns. simpl fst; simpl snd.
        unfold ch_rep. Exists (Vlong (Int64.repr (Zlength bs - k - 1))) lc' hi' hb' b' tr' ic'.
        rewrite Zlength_map, Zlength_sublist by lia.
        entailer!!.
        split; [apply H12|]. simpl. do 2 f_equal. lia.
      + assert (Hi : CurlCore.chunk_iter (Z.to_nat hl) CurlCore.ChStop (cb (Znth k bs)) = (CurlCore.ChFailed, false, CurlCore.ONone))
          by (simpl; rewrite cb_lf; replace (Byte.signed (Znth k bs) =? 10) with false by lia; reflexivity).
        pose proof (run_fail hl st bs k s0 CurlCore.ChStop os1 acc ltac:(lia) H8 H9 H11 H10 Hi) as Rf.
        fail_ret Rf.
    - (* no other state *)
      exfalso. destruct cur; simpl st_code in *; congruence. }
  assert (k = Zlength bs).
  { apply (f_equal Int64.unsigned) in HRE. rewrite Int64.unsigned_repr in HRE by rep_lia. simpl in HRE. lia. }
  subst k. destruct (H12 eq_refl); subst cur acc.
  rewrite sublist_same in H8 by lia.
  unfold ch_rep, mid_of. rewrite Z.ltb_irrefl. Intros ds' lc' hi' hb' b' tr' ic'.
  forward.
  unfold run_of in *. rewrite H8. simpl fst; simpl snd. rewrite Hns.
  Exists 0 (Zlength bs). unfold ch_rep. Exists ds' lc' hi' hb' b' tr' ic'. entailer!!.
  - match goal with Hx : CurlCore.stopped _ = false |- _ => simpl in Hx; discriminate end.
  - rewrite app_nil_r. cancel.
Admitted.

End Sink.
