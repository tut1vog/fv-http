(** * HPACK: the field-encoding layer (RFC 7541)

    [docs/h2-h3-design.md] §5 argued that HPACK can be a parameter: the
    no-smuggling query has an H2 front end on one side and an HTTP/1.1
    back end on the other, and the back end does not decode HPACK, so
    nothing in the query needs two HPACK decoders to agree.
    [Locality.pipeline_profile_free] is stated for an arbitrary decoder
    for exactly that reason.

    What is left to check is the other half of that argument: that HPACK
    adds no decision point to the search slice of [Locality.rfc_slice].
    That is not free, because HPACK is the one layer here that carries
    *state*: the dynamic table.  A field block's meaning depends on the
    table, the table depends on every earlier block on the connection,
    and its maximum size is an implementation choice (RFC 7541 §4.2 with
    [SETTINGS_HEADER_TABLE_SIZE]).  A smaller table evicts entries
    earlier, so a priori two conforming decoders could read the same
    bytes as different fields -- which is exactly the shape of a
    smuggling primitive.

    Two decision points live here, and the results below say what each
    can do:

    - the cap on continuation octets of an integer (§5.1):
      [int_cap_irrelevant], reject-only;
    - the dynamic table's maximum size (§4.2): [decode_max_monotone],
      *monotone* -- a larger table accepts everything a smaller one
      accepts and decodes it identically.  Eviction removes the oldest
      entries and indices count from the newest, so the entries a
      smaller table still holds sit at the same indices in a larger one.

    So the field-encoding layer behaves like the wire layer: its choices
    decide whether, never what.  [hpack_adds_no_point] is that
    conclusion, and [f_layer_pipeline_profile_free] instantiates
    [Locality.pipeline] with this decoder, which closes the parameter
    [Locality] left open.

    The Huffman code, the static table and the test vectors are not
    transcribed here: [theories/HpackTables.v] is generated from the text
    of RFC 7541 by [scripts/gen-hpack.py].  The vectors of Appendix C are
    checked by computation at the end of this file, so the decoder is
    confronted with the RFC's own examples rather than with examples
    chosen to suit it. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec H2Wire H2Msg Locality HpackTables.
Import ListNotations.

(** ** Bits *)

Definition bit (b : byte) (k : nat) : bool := Nat.odd (bnat b / 2 ^ k).

(** The eight bits of an octet, most significant first. *)
Definition byte_bits (b : byte) : list bool :=
  [bit b 7; bit b 6; bit b 5; bit b 4; bit b 3; bit b 2; bit b 1; bit b 0].

Definition bits (x : bytes) : list bool := flat_map byte_bits x.

(** ** The Huffman code (§5.2, Appendix B)

    The table is a list of bit strings.  Two computational facts about
    it, both checked on the generated table rather than assumed. *)

Fixpoint is_bit_prefix (p q : list bool) : bool :=
  match p, q with
  | [], _ => true
  | _, [] => false
  | a :: p', b :: q' => Bool.eqb a b && is_bit_prefix p' q'
  end.

(** No code is a prefix of another.  This is what makes decoding
    deterministic: at most one symbol can match at any point, so there is
    no "where does this symbol end" question -- the Huffman counterpart
    of [H2Wire.assemble_profile_free]. *)
Definition prefix_free (t : list (list bool)) : bool :=
  forallb (fun i =>
    forallb (fun j =>
      if Nat.eqb i j then true
      else negb (is_bit_prefix (nth i t []) (nth j t [])))
      (seq 0 (length t)))
    (seq 0 (length t)).

Theorem huff_prefix_free : prefix_free huff_table = true.
Proof. vm_compute. reflexivity. Qed.

Theorem huff_table_length : length huff_table = 257.
Proof. reflexivity. Qed.

(** ** Huffman decoding

    [code] is the bits read since the last symbol.  A symbol is emitted
    as soon as [code] matches a row, which by [huff_prefix_free] is the
    only choice available.  Row 256 is EOS, whose appearance in a string
    literal is a decoding error (§5.2). *)

Fixpoint bits_eqb (p q : list bool) : bool :=
  match p, q with
  | [], [] => true
  | a :: p', b :: q' => Bool.eqb a b && bits_eqb p' q'
  | _, _ => false
  end.

Fixpoint find_from (i : nat) (t : list (list bool)) (code : list bool)
  : option nat :=
  match t with
  | [] => None
  | c :: t' => if bits_eqb c code then Some i else find_from (S i) t' code
  end.

Definition find_sym (code : list bool) : option nat :=
  find_from 0 huff_table code.

(** Padding: up to 7 bits, all taken from the most significant bits of
    the EOS code, which are ones (§5.2).  [verify] is the decision point:
    a decoder that does not check accepts a longer or non-one padding. *)
Definition pad_ok (verify : bool) (code : list bool) : bool :=
  if verify then Nat.leb (length code) 7 && forallb (fun b => b) code
  else true.

Fixpoint huff_fuel (verify : bool) (fuel : nat) (code : list bool)
  (acc : bytes) (bs : list bool) : option bytes :=
  match bs with
  | [] => if pad_ok verify code then Some (rev acc) else None
  | b :: bs' =>
      match fuel with
      | 0 => None
      | S f =>
          let code' := code ++ [b] in
          match find_sym code' with
          | Some i =>
              if Nat.eqb i 256 then None          (** EOS, §5.2 *)
              else match Byte.of_nat i with
                   | Some sym => huff_fuel verify f [] (sym :: acc) bs'
                   | None => None
                   end
          | None =>
              if Nat.leb 30 (length code') then None
              else huff_fuel verify f code' acc bs'
          end
      end
  end.

Definition huff (verify : bool) (x : bytes) : option bytes :=
  huff_fuel verify (length (bits x)) [] [] (bits x).

(** Padding validation only rejects: two decoders that disagree about it
    and both succeed produce the same string. *)
Lemma huff_fuel_pad_irrelevant v1 v2 fuel code acc bs r1 r2 :
  huff_fuel v1 fuel code acc bs = Some r1 ->
  huff_fuel v2 fuel code acc bs = Some r2 ->
  r1 = r2.
Proof.
  revert code acc bs r1 r2.
  induction fuel as [|f IH]; intros code acc bs r1 r2 H1 H2.
  - destruct bs as [|b bs']; [|discriminate].
    cbn [huff_fuel] in H1, H2.
    destruct (pad_ok v1 code); [|discriminate].
    destruct (pad_ok v2 code); [|discriminate].
    injection H1 as <-. injection H2 as <-. reflexivity.
  - destruct bs as [|b bs'].
    + cbn [huff_fuel] in H1, H2.
      destruct (pad_ok v1 code); [|discriminate].
      destruct (pad_ok v2 code); [|discriminate].
      injection H1 as <-. injection H2 as <-. reflexivity.
    + cbn [huff_fuel] in H1, H2.
      destruct (find_sym (code ++ [b])) as [i|] eqn:F.
      * destruct (Nat.eqb i 256); [discriminate|].
        destruct (Byte.of_nat i); [|discriminate].
        exact (IH _ _ _ _ _ H1 H2).
      * destruct (Nat.leb 30 (length (code ++ [b]))); [discriminate|].
        exact (IH _ _ _ _ _ H1 H2).
Qed.

Theorem huff_pad_irrelevant v1 v2 x r1 r2 :
  huff v1 x = Some r1 -> huff v2 x = Some r2 -> r1 = r2.
Proof. unfold huff. apply huff_fuel_pad_irrelevant. Qed.

(** ** Integer representation (§5.1)

    [cap] bounds the number of continuation octets.  RFC 7541 §5.1 asks
    for integers up to 2^32-1 and makes a longer encoding a decoding
    error, without fixing where an implementation stops, so [cap] is a
    decision point. *)

Fixpoint int_cont (cap : nat) (mult acc : nat) (x : bytes)
  : option (nat * bytes) :=
  match x with
  | [] => None
  | b :: x' =>
      match cap with
      | 0 => None
      | S c =>
          let v := bnat b in
          let acc' := acc + (v mod 128) * mult in
          if Nat.ltb v 128 then Some (acc', x')
          else int_cont c (mult * 128) acc' x'
      end
  end.

(** [n] is the width of the prefix in the first octet. *)
Definition hint (cap n : nat) (x : bytes) : option (nat * bytes) :=
  match x with
  | [] => None
  | b :: x' =>
      let m := 2 ^ n - 1 in
      let p := bnat b mod 2 ^ n in
      if Nat.ltb p m then Some (p, x') else int_cont cap 1 m x'
  end.

Lemma int_cont_cap_irrelevant c1 c2 mult acc x r1 r2 :
  int_cont c1 mult acc x = Some r1 ->
  int_cont c2 mult acc x = Some r2 ->
  r1 = r2.
Proof.
  revert c2 mult acc x r1 r2.
  induction c1 as [|c1 IH]; intros c2 mult acc x r1 r2 H1 H2.
  - destruct x; discriminate.
  - destruct x as [|b x']; [discriminate|].
    destruct c2 as [|c2]; [discriminate|].
    cbn [int_cont] in H1, H2.
    destruct (Nat.ltb (bnat b) 128).
    + injection H1 as E1. injection H2 as E2. subst. reflexivity.
    + exact (IH _ _ _ _ _ _ H1 H2).
Qed.

Theorem int_cap_irrelevant c1 c2 n x r1 r2 :
  hint c1 n x = Some r1 -> hint c2 n x = Some r2 -> r1 = r2.
Proof.
  unfold hint. destruct x as [|b x']; [discriminate|].
  destruct (Nat.ltb (bnat b mod 2 ^ n) (2 ^ n - 1)).
  - intros H1 H2. injection H1 as E1. injection H2 as E2. subst. reflexivity.
  - apply int_cont_cap_irrelevant.
Qed.

(** ** String literals (§5.2) *)

Fixpoint take_n (n : nat) (x : bytes) : option (bytes * bytes) :=
  match n, x with
  | 0, _ => Some ([], x)
  | S n', [] => None
  | S n', b :: x' =>
      match take_n n' x' with
      | None => None
      | Some (u, r) => Some (b :: u, r)
      end
  end.

Lemma take_n_shorter n x u r : take_n n x = Some (u, r) -> length r <= length x.
Proof.
  revert x u r. induction n as [|n IH]; intros x u r H.
  - cbn in H. injection H as _ <-. apply Nat.le_refl.
  - destruct x as [|b x']; [discriminate|]. cbn in H.
    destruct (take_n n x') as [[u' r']|] eqn:T; [|discriminate].
    injection H as _ <-. cbn. apply Nat.le_le_succ_r. eapply IH; eassumption.
Qed.

(** Huffman padding is always validated.  RFC 7541 §5.2: "A padding
    strictly longer than 7 bits MUST be treated as a decoding error" and
    "A padding not corresponding to the most significant bits of the code
    for the EOS symbol MUST be treated as a decoding error."  Two MUSTs,
    so not a decision point; an earlier version had a profile field
    [hp_pad] that let a decoder skip the check (finding X7 of the
    independent-case check).  [huff]'s own flag stays, and
    [huff_pad_irrelevant] still says the check can only reject. *)
Record hprofile := mkHProfile {
  hp_cap : nat;        (** continuation octets allowed, §5.1 *)
  hp_max : nat;        (** dynamic table maximum, §4.2 *)
}.

Definition hstring (p : hprofile) (x : bytes) : option (bytes * bytes) :=
  match x with
  | [] => None
  | b :: _ =>
      let h := bit b 7 in
      match hint (hp_cap p) 7 x with
      | None => None
      | Some (n, x') =>
          match take_n n x' with
          | None => None
          | Some (s, rest) =>
              if h then
                match huff true s with
                | None => None
                | Some d => Some (d, rest)
                end
              else Some (s, rest)
          end
      end
  end.


(** ** The tables (§2.3, §4.1)

    The dynamic table is newest-first.  An entry's size is the sum of the
    lengths of its name and value plus 32 (§4.1). *)

Definition entry_size (f : bytes * bytes) : nat :=
  length (fst f) + length (snd f) + 32.

Fixpoint table_size (t : list (bytes * bytes)) : nat :=
  match t with [] => 0 | f :: t' => entry_size f + table_size t' end.

(** Eviction (§4.3, §4.4): entries go from the oldest end until the table
    fits.  Since the list is newest-first, what is kept is the longest
    prefix that fits, which is how [fit] is written -- structurally, so
    that the monotonicity proof below is an induction on the table. *)
Fixpoint fit (max : nat) (t : list (bytes * bytes))
  : list (bytes * bytes) :=
  match t with
  | [] => []
  | f :: t' =>
      if Nat.leb (entry_size f) max
      then f :: fit (max - entry_size f) t'
      else []
  end.

Definition insert (max : nat) (f : bytes * bytes)
  (t : list (bytes * bytes)) : list (bytes * bytes) :=
  fit max (f :: t).

(** Index 1 to 61 is static, 62 and up the dynamic table, newest first
    (§2.3.3).  Index 0 is not a valid field index (§6.1). *)
Definition lookup (t : list (bytes * bytes)) (i : nat)
  : option (bytes * bytes) :=
  if Nat.eqb i 0 then None
  else if Nat.leb i 61 then nth_error static_table (i - 1)
  else nth_error t (i - 62).

(** ** [fit] is monotone in the maximum and in the table

    These four lemmas are everything the dynamic table contributes to the
    locality argument. *)

Definition Pre (t1 t2 : list (bytes * bytes)) : Prop :=
  exists u, t2 = t1 ++ u.

Lemma Pre_refl t : Pre t t.
Proof. exists []. symmetry. apply app_nil_r. Qed.

Lemma Pre_trans t1 t2 t3 : Pre t1 t2 -> Pre t2 t3 -> Pre t1 t3.
Proof.
  intros [u ->] [v ->]. exists (u ++ v). symmetry. apply app_assoc.
Qed.

Lemma Pre_cons f t1 t2 : Pre t1 t2 -> Pre (f :: t1) (f :: t2).
Proof. intros [u ->]. exists u. reflexivity. Qed.

Lemma Pre_nil t : Pre [] t.
Proof. exists t. reflexivity. Qed.

(** A larger maximum keeps at least as much. *)
Lemma fit_max_mono max1 max2 t :
  max1 <= max2 -> Pre (fit max1 t) (fit max2 t).
Proof.
  revert max1 max2. induction t as [|f t' IH]; intros max1 max2 Hm.
  - cbn. apply Pre_refl.
  - cbn. destruct (Nat.leb (entry_size f) max1) eqn:E1.
    + apply Nat.leb_le in E1.
      assert (E2 : Nat.leb (entry_size f) max2 = true)
        by (apply Nat.leb_le; lia).
      rewrite E2. apply Pre_cons. apply IH. lia.
    + apply Pre_nil.
Qed.

(** A larger table keeps at least as much, at the same indices. *)
Lemma fit_table_mono max t1 t2 :
  Pre t1 t2 -> Pre (fit max t1) (fit max t2).
Proof.
  revert max t2. induction t1 as [|f t1' IH]; intros max t2 [u E].
  - cbn in E. subst t2. cbn. apply Pre_nil.
  - cbn in E. subst t2. cbn.
    destruct (Nat.leb (entry_size f) max); [|apply Pre_refl].
    apply Pre_cons. apply IH. exists u. reflexivity.
Qed.

Lemma lookup_Pre t1 t2 i f :
  Pre t1 t2 -> lookup t1 i = Some f -> lookup t2 i = Some f.
Proof.
  intros [u ->] H. unfold lookup in H |- *.
  destruct (Nat.eqb i 0); [discriminate|].
  destruct (Nat.leb i 61); [exact H|].
  rewrite nth_error_app1; [exact H|].
  apply nth_error_Some. rewrite H. discriminate.
Qed.

(** ** The field block (§6)

    The five representations of §6.1 to §6.3, dispatched on the leading
    bits of the first octet.  [sz] is the table's current maximum, which
    starts at the profile's and is changed by §6.3 updates. *)

Definition hdecode_step (p : hprofile) (sz : nat)
  (t : list (bytes * bytes)) (x : bytes)
  : option (option (bytes * bytes) * nat * list (bytes * bytes) * bytes) :=
  match x with
  | [] => None
  | b :: _ =>
      if bit b 7 then
        (** §6.1 indexed field *)
        match hint (hp_cap p) 7 x with
        | None => None
        | Some (i, x') =>
            match lookup t i with
            | None => None
            | Some f => Some (Some f, sz, t, x')
            end
        end
      else if bit b 6 then
        (** §6.2.1 literal with incremental indexing *)
        match hint (hp_cap p) 6 x with
        | None => None
        | Some (i, x') =>
            match (if Nat.eqb i 0 then hstring p x'
                   else match lookup t i with
                        | None => None
                        | Some f => Some (fst f, x')
                        end) with
            | None => None
            | Some (n, x'') =>
                match hstring p x'' with
                | None => None
                | Some (v, rest) =>
                    Some (Some (n, v), sz, insert sz (n, v) t, rest)
                end
            end
        end
      else if bit b 5 then
        (** §6.3 dynamic table size update *)
        match hint (hp_cap p) 5 x with
        | None => None
        | Some (newsz, x') =>
            if Nat.leb newsz (hp_max p)
            then Some (None, newsz, fit newsz t, x')
            else None
        end
      else
        (** §6.2.2 without indexing and §6.2.3 never indexed.  They differ
            only in the forwarding obligation of §7.1.3, which is a
            translation-layer question, not a decoding one. *)
        match hint (hp_cap p) 4 x with
        | None => None
        | Some (i, x') =>
            match (if Nat.eqb i 0 then hstring p x'
                   else match lookup t i with
                        | None => None
                        | Some f => Some (fst f, x')
                        end) with
            | None => None
            | Some (n, x'') =>
                match hstring p x'' with
                | None => None
                | Some (v, rest) => Some (Some (n, v), sz, t, rest)
                end
            end
        end
  end.

(** RFC 7541 §4.2: a dynamic table size update "MUST occur at the
    beginning of the first header block following the change to the
    dynamic table size"; in a field block it may only come before the
    first field representation (§6.3, and h2spec treats one later as a
    decoding error).  [seen] says a field has already been decoded in
    this block, and [late_update] is that error.  Before the revision
    an update was accepted anywhere in the block (finding X6 of the
    independent-case check). *)
Definition late_update (seen : bool) (out : option (bytes * bytes)) : bool :=
  match out with None => seen | Some _ => false end.

Definition seen_after (seen : bool) (out : option (bytes * bytes)) : bool :=
  match out with None => seen | Some _ => true end.

Fixpoint hdecode_fuel (p : hprofile) (fuel : nat) (seen : bool) (sz : nat)
  (t : list (bytes * bytes)) (x : bytes)
  : option (list (bytes * bytes) * nat * list (bytes * bytes)) :=
  match x with
  | [] => Some ([], sz, t)
  | _ =>
      match fuel with
      | 0 => None
      | S f =>
          match hdecode_step p sz t x with
          | None => None
          | Some (out, sz', t', rest) =>
              if Nat.leb (length x) (length rest) then None
              else if late_update seen out then None
              else match hdecode_fuel p f (seen_after seen out) sz' t' rest with
                   | None => None
                   | Some (fs, sz'', t'') =>
                       Some (match out with
                             | None => fs
                             | Some fv => fv :: fs
                             end, sz'', t'')
                   end
          end
      end
  end.

Definition hdecode_block (p : hprofile) (sz : nat)
  (t : list (bytes * bytes)) (x : bytes)
  : option (list (bytes * bytes) * nat * list (bytes * bytes)) :=
  hdecode_fuel p (S (length x)) false sz t x.

(** One field block on a fresh connection, in the shape
    [Locality.pipeline] asks for.  [Spec.field] is a pair of byte
    strings, so nothing is converted. *)
Definition hdecode (p : hprofile) (x : bytes) : option (list field) :=
  match hdecode_block p (hp_max p) [] x with
  | None => None
  | Some (fs, _, _) => Some fs
  end.

(** ** The dynamic table maximum is monotone

    This is the one result of this file that is not of the form "the
    choice can only reject": a larger table does accept more.  What it
    does not do is decode the same bytes differently. *)

Lemma hdecode_step_mono p1 p2 sz1 sz2 t1 t2 x out sz1' t1' rest :
  hp_cap p1 = hp_cap p2 ->
  hp_max p1 <= hp_max p2 -> sz1 <= sz2 -> Pre t1 t2 ->
  hdecode_step p1 sz1 t1 x = Some (out, sz1', t1', rest) ->
  exists sz2' t2',
    hdecode_step p2 sz2 t2 x = Some (out, sz2', t2', rest)
    /\ sz1' <= sz2' /\ Pre t1' t2'.
Proof.
  intros Hc Hmax Hsz Ht H.
  assert (Hs : forall y, hstring p1 y = hstring p2 y)
    by (intros y; unfold hstring; rewrite Hc; reflexivity).
  destruct x as [|b x0]; [discriminate|].
  unfold hdecode_step in H |- *. rewrite <- Hc.
  destruct (bit b 7).
  - destruct (hint (hp_cap p1) 7 (b :: x0)) as [[i y]|]; [|discriminate].
    destruct (lookup t1 i) as [f|] eqn:L; [|discriminate].
    rewrite (lookup_Pre t1 t2 i f Ht L).
    injection H as <- <- <- <-.
    exists sz2, t2. split; [reflexivity|split; assumption].
  - destruct (bit b 6).
    + destruct (hint (hp_cap p1) 6 (b :: x0)) as [[i y]|]; [|discriminate].
      destruct (Nat.eqb i 0).
      * rewrite <- Hs.
        destruct (hstring p1 y) as [[n y']|]; [|discriminate].
        rewrite <- Hs.
        destruct (hstring p1 y') as [[v r]|]; [|discriminate].
        injection H as <- <- <- <-.
        exists sz2, (insert sz2 (n, v) t2).
        split; [reflexivity|split; [assumption|]].
        unfold insert.
        apply (Pre_trans _ (fit sz2 ((n, v) :: t1))).
        -- apply fit_max_mono, Hsz.
        -- apply fit_table_mono, Pre_cons, Ht.
      * destruct (lookup t1 i) as [f|] eqn:L; [|discriminate].
        rewrite (lookup_Pre t1 t2 i f Ht L), <- Hs.
        destruct (hstring p1 y) as [[v r]|]; [|discriminate].
        injection H as <- <- <- <-.
        exists sz2, (insert sz2 (fst f, v) t2).
        split; [reflexivity|split; [assumption|]].
        unfold insert.
        apply (Pre_trans _ (fit sz2 ((fst f, v) :: t1))).
        -- apply fit_max_mono, Hsz.
        -- apply fit_table_mono, Pre_cons, Ht.
    + destruct (bit b 5).
      * destruct (hint (hp_cap p1) 5 (b :: x0)) as [[n y]|]; [|discriminate].
        destruct (Nat.leb n (hp_max p1)) eqn:E; [|discriminate].
        apply Nat.leb_le in E.
        assert (E2 : Nat.leb n (hp_max p2) = true)
          by (apply Nat.leb_le; lia).
        rewrite E2. injection H as <- <- <- <-.
        exists n, (fit n t2).
        split; [reflexivity|split; [apply Nat.le_refl|]].
        apply fit_table_mono, Ht.
      * destruct (hint (hp_cap p1) 4 (b :: x0)) as [[i y]|]; [|discriminate].
        destruct (Nat.eqb i 0).
        -- rewrite <- Hs.
           destruct (hstring p1 y) as [[n y']|]; [|discriminate].
           rewrite <- Hs.
           destruct (hstring p1 y') as [[v r]|]; [|discriminate].
           injection H as <- <- <- <-.
           exists sz2, t2. split; [reflexivity|split; assumption].
        -- destruct (lookup t1 i) as [f|] eqn:L; [|discriminate].
           rewrite (lookup_Pre t1 t2 i f Ht L), <- Hs.
           destruct (hstring p1 y) as [[v r]|]; [|discriminate].
           injection H as <- <- <- <-.
           exists sz2, t2. split; [reflexivity|split; assumption].
Qed.

Lemma hdecode_fuel_mono p1 p2 fuel seen sz1 sz2 t1 t2 x fs sz1' t1' :
  hp_cap p1 = hp_cap p2 ->
  hp_max p1 <= hp_max p2 -> sz1 <= sz2 -> Pre t1 t2 ->
  hdecode_fuel p1 fuel seen sz1 t1 x = Some (fs, sz1', t1') ->
  exists sz2' t2',
    hdecode_fuel p2 fuel seen sz2 t2 x = Some (fs, sz2', t2')
    /\ sz1' <= sz2' /\ Pre t1' t2'.
Proof.
  revert seen sz1 sz2 t1 t2 x fs sz1' t1'.
  induction fuel as [|f IH];
    intros seen sz1 sz2 t1 t2 x fs sz1' t1' Hc Hmax Hsz Ht H.
  - destruct x as [|b x0]; [|discriminate].
    cbn [hdecode_fuel] in H. injection H as <- <- <-.
    exists sz2, t2. split; [reflexivity|split; assumption].
  - destruct x as [|b x0].
    + cbn [hdecode_fuel] in H. injection H as <- <- <-.
      exists sz2, t2. split; [reflexivity|split; assumption].
    + cbn [hdecode_fuel] in H.
      destruct (hdecode_step p1 sz1 t1 (b :: x0))
        as [[[[out sz1''] t1''] rest]|] eqn:S; [|discriminate].
      destruct (hdecode_step_mono p1 p2 sz1 sz2 t1 t2 (b :: x0)
                  out sz1'' t1'' rest Hc Hmax Hsz Ht S)
        as [sz2'' [t2'' [S2 [Hsz2 Ht2]]]].
      cbn [hdecode_fuel]. rewrite S2.
      destruct (Nat.leb (length (b :: x0)) (length rest)); [discriminate|].
      destruct (late_update seen out); [discriminate|].
      destruct (hdecode_fuel p1 f (seen_after seen out) sz1'' t1'' rest)
        as [[[fs0 szr] tr]|] eqn:R; [|discriminate].
      destruct (IH (seen_after seen out) sz1'' sz2'' t1'' t2'' rest fs0 szr tr
                  Hc Hmax Hsz2 Ht2 R) as [sz2r [t2r [R2 [H1 H2]]]].
      rewrite R2. injection H as <- <- <-.
      exists sz2r, t2r. split; [reflexivity|split; assumption].
Qed.

(** A decoder with a larger dynamic table accepts every block a smaller
    one accepts, and reads it as the same fields.  So the table maximum
    cannot be used to make two conforming decoders disagree about field
    content: it can only make one of them fail. *)
Theorem decode_max_monotone p1 p2 x fs :
  hp_cap p1 = hp_cap p2 ->
  hp_max p1 <= hp_max p2 ->
  hdecode p1 x = Some fs -> hdecode p2 x = Some fs.
Proof.
  intros Hc Hmax H. unfold hdecode, hdecode_block in H |- *.
  destruct (hdecode_fuel p1 (S (length x)) false (hp_max p1) [] x)
    as [[[fs0 sz0] t0]|] eqn:E; [|discriminate].
  injection H as <-.
  destruct (hdecode_fuel_mono p1 p2 (S (length x)) false (hp_max p1) (hp_max p2)
              [] [] x fs0 sz0 t0 Hc Hmax Hmax (Pre_refl []) E)
    as [sz2 [t2 [E2 _]]].
  rewrite E2. reflexivity.
Qed.

(** ** The other two points only reject

    [int_cap_irrelevant] and [huff_pad_irrelevant] are about one integer
    and one string; these lift them to a whole field block. *)

Lemma hstring_profile_free p1 p2 y a b :
  hstring p1 y = Some a -> hstring p2 y = Some b -> a = b.
Proof.
  unfold hstring. destruct y as [|c y0]; [discriminate|].
  destruct (hint (hp_cap p1) 7 (c :: y0)) as [[n1 z1]|] eqn:I1;
    [|discriminate].
  destruct (hint (hp_cap p2) 7 (c :: y0)) as [[n2 z2]|] eqn:I2;
    [|discriminate].
  assert (E : (n1, z1) = (n2, z2))
    by (eapply int_cap_irrelevant; eassumption).
  injection E as <- <-.
  destruct (take_n n1 z1) as [[u r]|]; [|discriminate].
  destruct (bit c 7).
  - destruct (huff true u) as [d1|]; [|discriminate].
    intros H1 H2. injection H1 as <-. injection H2 as <-. reflexivity.
  - intros H1 H2. injection H1 as <-. injection H2 as <-. reflexivity.
Qed.

Lemma hdecode_step_free p1 p2 sz t x a b :
  hdecode_step p1 sz t x = Some a -> hdecode_step p2 sz t x = Some b ->
  a = b.
Proof.
  unfold hdecode_step. destruct x as [|c x0]; [discriminate|].
  (** The same five-way dispatch in both runs: it reads bits of the
      first octet, which no decision point touches. *)
  destruct (bit c 7).
  - destruct (hint (hp_cap p1) 7 (c :: x0)) as [[i1 y1]|] eqn:I1;
      [|discriminate].
    destruct (hint (hp_cap p2) 7 (c :: x0)) as [[i2 y2]|] eqn:I2;
      [|discriminate].
    assert (E : (i1, y1) = (i2, y2))
      by (eapply int_cap_irrelevant; eassumption).
    injection E as <- <-.
    destruct (lookup t i1); [|discriminate].
    intros H1 H2. injection H1 as <-. injection H2 as <-. reflexivity.
  - destruct (bit c 6).
    + destruct (hint (hp_cap p1) 6 (c :: x0)) as [[i1 y1]|] eqn:I1;
        [|discriminate].
      destruct (hint (hp_cap p2) 6 (c :: x0)) as [[i2 y2]|] eqn:I2;
        [|discriminate].
      assert (E : (i1, y1) = (i2, y2))
        by (eapply int_cap_irrelevant; eassumption).
      injection E as <- <-.
      destruct (Nat.eqb i1 0).
      * destruct (hstring p1 y1) as [[n1 z1]|] eqn:S1; [|discriminate].
        destruct (hstring p2 y1) as [[n2 z2]|] eqn:S2; [|discriminate].
        assert (E2 : (n1, z1) = (n2, z2))
          by (eapply hstring_profile_free; eassumption).
        injection E2 as <- <-.
        destruct (hstring p1 z1) as [[v1 r1]|] eqn:T1; [|discriminate].
        destruct (hstring p2 z1) as [[v2 r2]|] eqn:T2; [|discriminate].
        assert (E3 : (v1, r1) = (v2, r2))
          by (eapply hstring_profile_free; eassumption).
        injection E3 as <- <-.
        intros H1 H2. injection H1 as <-. injection H2 as <-. reflexivity.
      * destruct (lookup t i1) as [f|]; [|discriminate].
        destruct (hstring p1 y1) as [[v1 r1]|] eqn:T1; [|discriminate].
        destruct (hstring p2 y1) as [[v2 r2]|] eqn:T2; [|discriminate].
        assert (E3 : (v1, r1) = (v2, r2))
          by (eapply hstring_profile_free; eassumption).
        injection E3 as <- <-.
        intros H1 H2. injection H1 as <-. injection H2 as <-. reflexivity.
    + destruct (bit c 5).
      * destruct (hint (hp_cap p1) 5 (c :: x0)) as [[n1 y1]|] eqn:I1;
          [|discriminate].
        destruct (hint (hp_cap p2) 5 (c :: x0)) as [[n2 y2]|] eqn:I2;
          [|discriminate].
        assert (E : (n1, y1) = (n2, y2))
          by (eapply int_cap_irrelevant; eassumption).
        injection E as <- <-.
        destruct (Nat.leb n1 (hp_max p1)); [|discriminate].
        destruct (Nat.leb n1 (hp_max p2)); [|discriminate].
        intros H1 H2. injection H1 as <-. injection H2 as <-. reflexivity.
      * destruct (hint (hp_cap p1) 4 (c :: x0)) as [[i1 y1]|] eqn:I1;
          [|discriminate].
        destruct (hint (hp_cap p2) 4 (c :: x0)) as [[i2 y2]|] eqn:I2;
          [|discriminate].
        assert (E : (i1, y1) = (i2, y2))
          by (eapply int_cap_irrelevant; eassumption).
        injection E as <- <-.
        destruct (Nat.eqb i1 0).
        -- destruct (hstring p1 y1) as [[n1 z1]|] eqn:S1; [|discriminate].
           destruct (hstring p2 y1) as [[n2 z2]|] eqn:S2; [|discriminate].
           assert (E2 : (n1, z1) = (n2, z2))
             by (eapply hstring_profile_free; eassumption).
           injection E2 as <- <-.
           destruct (hstring p1 z1) as [[v1 r1]|] eqn:T1; [|discriminate].
           destruct (hstring p2 z1) as [[v2 r2]|] eqn:T2; [|discriminate].
           assert (E3 : (v1, r1) = (v2, r2))
             by (eapply hstring_profile_free; eassumption).
           injection E3 as <- <-.
           intros H1 H2. injection H1 as <-. injection H2 as <-. reflexivity.
        -- destruct (lookup t i1) as [f|]; [|discriminate].
           destruct (hstring p1 y1) as [[v1 r1]|] eqn:T1; [|discriminate].
           destruct (hstring p2 y1) as [[v2 r2]|] eqn:T2; [|discriminate].
           assert (E3 : (v1, r1) = (v2, r2))
             by (eapply hstring_profile_free; eassumption).
           injection E3 as <- <-.
           intros H1 H2. injection H1 as <-. injection H2 as <-. reflexivity.
Qed.

Lemma hdecode_fuel_free p1 p2 fuel seen sz t x a b :
  hdecode_fuel p1 fuel seen sz t x = Some a ->
  hdecode_fuel p2 fuel seen sz t x = Some b ->
  a = b.
Proof.
  revert seen sz t x a b.
  induction fuel as [|f IH]; intros seen sz t x a b H1 H2.
  - destruct x as [|c x0]; [|discriminate].
    cbn [hdecode_fuel] in H1, H2.
    injection H1 as <-. injection H2 as <-. reflexivity.
  - destruct x as [|c x0].
    + cbn [hdecode_fuel] in H1, H2.
      injection H1 as <-. injection H2 as <-. reflexivity.
    + cbn [hdecode_fuel] in H1, H2.
      destruct (hdecode_step p1 sz t (c :: x0))
        as [[[[o1 s1] u1] r1]|] eqn:S1; [|discriminate].
      destruct (hdecode_step p2 sz t (c :: x0))
        as [[[[o2 s2] u2] r2]|] eqn:S2; [|discriminate].
      assert (E : (o1, s1, u1, r1) = (o2, s2, u2, r2))
        by (eapply hdecode_step_free; eassumption).
      injection E as <- <- <- <-.
      destruct (Nat.leb (length (c :: x0)) (length r1)); [discriminate|].
      destruct (late_update seen o1); [discriminate|].
      destruct (hdecode_fuel p1 f (seen_after seen o1) s1 u1 r1) as [[[g1 q1] w1]|] eqn:R1;
        [|discriminate].
      destruct (hdecode_fuel p2 f (seen_after seen o1) s1 u1 r1) as [[[g2 q2] w2]|] eqn:R2;
        [|discriminate].
      assert (E2 : (g1, q1, w1) = (g2, q2, w2))
        by (eapply IH; eassumption).
      injection E2 as <- <- <-.
      injection H1 as <-. injection H2 as <-. reflexivity.
Qed.

(** ** The field-encoding layer adds no point to the search slice

    The two decision points of this layer, together: one can only
    reject, and the other is monotone.  So fixing them at the loosest
    conforming value loses no counterexample, exactly as
    [Locality.m_slice_irrelevant] does for the message layer -- which is
    why [Locality.rfc_slice] has no F-layer entry. *)
Lemma hdecode_same_max p1 p2 x fs1 fs2 :
  hp_max p1 = hp_max p2 ->
  hdecode p1 x = Some fs1 -> hdecode p2 x = Some fs2 -> fs1 = fs2.
Proof.
  unfold hdecode, hdecode_block. intros Hm H1 H2.
  destruct (hdecode_fuel p1 (S (length x)) false (hp_max p1) [] x)
    as [[[g1 q1] w1]|] eqn:R1; [|discriminate].
  rewrite Hm in R1.
  destruct (hdecode_fuel p2 (S (length x)) false (hp_max p2) [] x)
    as [[[g2 q2] w2]|] eqn:R2; [|discriminate].
  assert (E : (g1, q1, w1) = (g2, q2, w2))
    by (eapply hdecode_fuel_free; eassumption).
  injection E as <- <- <-.
  injection H1 as <-. injection H2 as <-. reflexivity.
Qed.

(** Any two HPACK decoders that accept the same field block read the same
    fields from it, whatever their two decision points.  The proof
    raises the smaller table to the larger one with
    [decode_max_monotone], then uses [hdecode_same_max]. *)
Theorem hpack_adds_no_point p1 p2 x fs1 fs2 :
  hdecode p1 x = Some fs1 -> hdecode p2 x = Some fs2 -> fs1 = fs2.
Proof.
  intros H1 H2.
  destruct (Nat.le_ge_cases (hp_max p1) (hp_max p2)) as [Hle|Hle].
  - set (q := mkHProfile (hp_cap p1) (hp_max p2)).
    assert (Hq : hdecode q x = Some fs1)
      by (apply (decode_max_monotone p1 q x fs1); auto).
    exact (hdecode_same_max q p2 x fs1 fs2 (eq_refl _) Hq H2).
  - set (q := mkHProfile (hp_cap p2) (hp_max p1)).
    assert (Hq : hdecode q x = Some fs2)
      by (apply (decode_max_monotone p2 q x fs2); auto).
    symmetry.
    exact (hdecode_same_max q p1 x fs2 fs1 (eq_refl _) Hq H1).
Qed.

(** ** Closing the parameter [Locality] left open

    [Locality.pipeline_profile_free] holds for one decoder; this is the
    same statement for two runs that use *different* HPACK decoders, so
    the two points of this layer join the wire and message points on
    the list of points a downgrade counterexample cannot use.  With it,
    [Locality.rfc_slice] accounts for every point of the catalogue that
    the H2 front end reads. *)
Theorem f_layer_adds_no_point h1 h2 ok1 ok2 v1 v2 mp1 mp2 sid x q1 q2 :
  pipeline (hdecode h1) ok1 v1 mp1 sid x = Some q1 ->
  pipeline (hdecode h2) ok2 v2 mp2 sid x = Some q2 ->
  q1 = q2.
Proof.
  unfold pipeline.
  destruct (front ok1 v1 sid x) as [m1| | |] eqn:E1; try discriminate.
  destruct (front ok2 v2 sid x) as [m2| | |] eqn:E2; try discriminate.
  assert (m1 = m2) as <- by
    (exact (front_profile_free ok1 ok2 v1 v2 sid x m1 m2 E1 E2)).
  unfold decode_all.
  destruct (hdecode h1 (m_header m1)) as [f1|] eqn:D1; [|discriminate].
  destruct (hdecode h2 (m_header m1)) as [f2|] eqn:D2; [|discriminate].
  assert (f1 = f2) as <- by (exact (hpack_adds_no_point h1 h2 _ f1 f2 D1 D2)).
  destruct (m_trailer m1) as [tb|].
  - destruct (hdecode h1 tb) as [t1|] eqn:T1; [|discriminate].
    destruct (hdecode h2 tb) as [t2|] eqn:T2; [|discriminate].
    assert (t1 = t2) as <- by (exact (hpack_adds_no_point h1 h2 _ t1 t2 T1 T2)).
    intros H1 H2. exact (accept_profile_free mp1 mp2 _ _ _ q1 q2 H1 H2).
  - intros H1 H2. exact (accept_profile_free mp1 mp2 _ _ _ q1 q2 H1 H2).
Qed.

(** ** Connection-level compression state (RFC 9113 §4.3)

    [hdecode] and therefore [Locality.pipeline] decode every field block
    against a fresh table, which is the state of a new connection.  On a
    real connection "each field block is processed as a discrete unit"
    against the one decoding context of the connection, and "a receiver
    MUST terminate the connection with a connection error of type
    COMPRESSION_ERROR if it does not decompress a field block" -- the
    trailer section of a request is decoded in the table its header
    section left behind, and a block that is then discarded as malformed
    still updates the table.  This section threads that state:

    - [hstate] is the decoder's state between field blocks: the table
      size limit currently in force and the dynamic table;
    - [pipeline_st] decodes the header block, then the trailer block in
      the state the header block left, and returns the new state
      separately from the request, so a malformed request still
      advances the state ([pipeline_st_malformed_keeps_state]);
    - [pipeline_st_profile_free]: from *any* connection state, two front
      ends that both decode and accept the same stream bytes read the
      same request and leave the same state.  The fresh-table
      [f_layer_adds_no_point] is the special case of the first block of
      a connection, up to the trailer-section difference noted above.

    Still one stream at a time: interleaving of several streams' blocks
    on one connection is the sequence [run] over blocks in arrival
    order, and [run_st_profile_free] is the statement for that. *)

Definition hstate : Type := (nat * list (bytes * bytes))%type.

Definition hstate0 (p : hprofile) : hstate := (hp_max p, []).

Definition hdecode_st (p : hprofile) (st : hstate) (x : bytes)
  : option (list field * hstate) :=
  match hdecode_block p (fst st) (snd st) x with
  | None => None
  | Some (fs, sz, t) => Some (fs, (sz, t))
  end.

(** The fresh-table decoder is the stateful one from [hstate0]. *)
Theorem hdecode_st_init p x :
  hdecode p x = option_map fst (hdecode_st p (hstate0 p) x).
Proof.
  unfold hdecode, hdecode_st, hstate0. cbn [fst snd].
  destruct (hdecode_block p (hp_max p) [] x) as [[[fs sz] t]|]; reflexivity.
Qed.

Theorem hdecode_st_free p1 p2 st x a b :
  hdecode_st p1 st x = Some a -> hdecode_st p2 st x = Some b -> a = b.
Proof.
  unfold hdecode_st, hdecode_block.
  destruct (hdecode_fuel p1 (S (length x)) false (fst st) (snd st) x) as [[[g1 q1] w1]|] eqn:R1;
    [|discriminate].
  destruct (hdecode_fuel p2 (S (length x)) false (fst st) (snd st) x) as [[[g2 q2] w2]|] eqn:R2;
    [|discriminate].
  assert (E : (g1, q1, w1) = (g2, q2, w2)) by (eapply hdecode_fuel_free; eassumption).
  injection E as <- <- <-. intros H1 H2. congruence.
Qed.

Definition decode_all_st (p : hprofile) (st : hstate) (m : h2msg)
  : option (list field * list bytes * list field * hstate) :=
  match hdecode_st p st (m_header m) with
  | None => None
  | Some (fs, st1) =>
      match m_trailer m with
      | None => Some (fs, m_data m, [], st1)
      | Some tb =>
          match hdecode_st p st1 tb with
          | None => None
          | Some (tr, st2) => Some (fs, m_data m, tr, st2)
          end
      end
  end.

Lemma decode_all_st_free p1 p2 st m a b :
  decode_all_st p1 st m = Some a -> decode_all_st p2 st m = Some b -> a = b.
Proof.
  unfold decode_all_st.
  destruct (hdecode_st p1 st (m_header m)) as [[f1 s1]|] eqn:D1; [|discriminate].
  destruct (hdecode_st p2 st (m_header m)) as [[f2 s2]|] eqn:D2; [|discriminate].
  assert (E : (f1, s1) = (f2, s2)) by (eapply hdecode_st_free; eassumption).
  injection E as <- <-.
  destruct (m_trailer m) as [tb|].
  - destruct (hdecode_st p1 s1 tb) as [[t1 u1]|] eqn:T1; [|discriminate].
    destruct (hdecode_st p2 s1 tb) as [[t2 u2]|] eqn:T2; [|discriminate].
    assert (E : (t1, u1) = (t2, u2)) by (eapply hdecode_st_free; eassumption).
    injection E as <- <-. intros H1 H2. congruence.
  - intros H1 H2. congruence.
Qed.

(** The front end on one stream of a connection in state [st]: the state
    after the stream's field blocks (or [None]: a decoding failure, a
    connection error), and the request if the message layer accepts it. *)
Definition pipeline_st (h : hprofile) (ok : nat -> bool) (verify : bool)
  (p : mprofile) (st : hstate) (sid : nat) (x : bytes)
  : option hstate * option h2req :=
  match front ok verify sid x with
  | AOk m =>
      match decode_all_st h st m with
      | Some (fs, data, tr, st') => (Some st', accept p fs data tr)
      | None => (None, None)
      end
  | _ => (None, None)
  end.

(** §4.3: the decoded blocks update the state whether or not the message
    layer then accepts the request. *)
Theorem pipeline_st_malformed_keeps_state h ok verify p st sid x m fs data tr st' :
  front ok verify sid x = AOk m ->
  decode_all_st h st m = Some (fs, data, tr, st') ->
  accept p fs data tr = None ->
  pipeline_st h ok verify p st sid x = (Some st', None).
Proof. intros F D A. unfold pipeline_st. rewrite F, D, A. reflexivity. Qed.

Theorem pipeline_st_profile_free h1 h2 ok1 ok2 v1 v2 mp1 mp2 st sid x s1 q1 s2 q2 :
  pipeline_st h1 ok1 v1 mp1 st sid x = (Some s1, Some q1) ->
  pipeline_st h2 ok2 v2 mp2 st sid x = (Some s2, Some q2) ->
  s1 = s2 /\ q1 = q2.
Proof.
  unfold pipeline_st.
  destruct (front ok1 v1 sid x) as [m1| | |] eqn:E1; try discriminate.
  destruct (front ok2 v2 sid x) as [m2| | |] eqn:E2; try discriminate.
  assert (m1 = m2) as <- by
    (exact (front_profile_free ok1 ok2 v1 v2 sid x m1 m2 E1 E2)).
  destruct (decode_all_st h1 st m1) as [[[[f1 d1] t1] u1]|] eqn:D1; [|discriminate].
  destruct (decode_all_st h2 st m1) as [[[[f2 d2] t2] u2]|] eqn:D2; [|discriminate].
  assert (E : (f1, d1, t1, u1) = (f2, d2, t2, u2)) by (eapply decode_all_st_free; eassumption).
  injection E as <- <- <- <-.
  intros H1 H2. injection H1 as <- A1. injection H2 as <- A2. split; [reflexivity|].
  exact (accept_profile_free mp1 mp2 _ _ _ q1 q2 A1 A2).
Qed.

(** A sequence of field blocks on one connection, from any state: two
    decoders that both accept it read the same field lists and end in
    the same state. *)
Fixpoint run_st (p : hprofile) (st : hstate) (xs : list bytes)
  : option (list (list field) * hstate) :=
  match xs with
  | [] => Some ([], st)
  | x :: xs' =>
      match hdecode_st p st x with
      | None => None
      | Some (fs, st1) =>
          match run_st p st1 xs' with
          | None => None
          | Some (rest, st2) => Some (fs :: rest, st2)
          end
      end
  end.

Theorem run_st_profile_free p1 p2 st xs a b :
  run_st p1 st xs = Some a -> run_st p2 st xs = Some b -> a = b.
Proof.
  revert st a b. induction xs as [|x xs IH]; intros st a b H1 H2.
  - cbn in H1, H2. congruence.
  - cbn [run_st] in H1, H2.
    destruct (hdecode_st p1 st x) as [[f1 s1]|] eqn:D1; [|discriminate].
    destruct (hdecode_st p2 st x) as [[f2 s2]|] eqn:D2; [|discriminate].
    assert (E : (f1, s1) = (f2, s2)) by (eapply hdecode_st_free; eassumption).
    injection E as <- <-.
    destruct (run_st p1 s1 xs) as [[r1 w1]|] eqn:R1; [|discriminate].
    destruct (run_st p2 s1 xs) as [[r2 w2]|] eqn:R2; [|discriminate].
    assert (E : (r1, w1) = (r2, w2)) by (eapply IH; eassumption).
    injection E as <- <-. congruence.
Qed.



(** ** The RFC's own test vectors (Appendix C)

    A decoder can be profile-free and still wrong.  These are the
    examples published with RFC 7541, extracted from its text by
    [scripts/gen-hpack.py]; the dynamic table carries across the three
    requests of C.3 and C.4, as it does on a real connection. *)

(** A decoder with the default table size of RFC 9113 §6.5.2 (4096), a
    generous integer cap and padding validated. *)
Definition p_std := mkHProfile 8 4096.

Fixpoint run_fuel (p : hprofile) (sz : nat) (t : list (bytes * bytes))
  (xs : list bytes) : option (list (list (bytes * bytes))) :=
  match xs with
  | [] => Some []
  | x :: xs' =>
      match hdecode_block p sz t x with
      | None => None
      | Some (fs, sz', t') =>
          match run_fuel p sz' t' xs' with
          | None => None
          | Some rest => Some (fs :: rest)
          end
      end
  end.

(** A sequence of field blocks on one connection. *)
Definition run (p : hprofile) (xs : list bytes)
  : option (list (list (bytes * bytes))) :=
  run_fuel p (hp_max p) [] xs.

(** [run] (the RFC Appendix C harness) is [run_st] from the initial
    state. *)
Theorem run_is_run_st p xs :
  run p xs = option_map fst (run_st p (hstate0 p) xs).
Proof.
  unfold run, hstate0. generalize (hp_max p) as sz. generalize (@nil (bytes * bytes)) as t.
  induction xs as [|x xs IH]; intros t sz; [reflexivity|].
  cbn [run_fuel run_st]. unfold hdecode_st. cbn [fst snd].
  destruct (hdecode_block p sz t x) as [[[fs sz'] t']|]; [|reflexivity].
  rewrite (IH t' sz'). destruct (run_st p (sz', t') xs) as [[rest st2]|]; reflexivity.
Qed.

(** C.2: the four representations, each on a fresh connection. *)
Example rfc_c21 : hdecode p_std v_c21_bytes = Some v_c21_fields.
Proof. vm_compute. reflexivity. Qed.

Example rfc_c22 : hdecode p_std v_c22_bytes = Some v_c22_fields.
Proof. vm_compute. reflexivity. Qed.

Example rfc_c23 : hdecode p_std v_c23_bytes = Some v_c23_fields.
Proof. vm_compute. reflexivity. Qed.

Example rfc_c24 : hdecode p_std v_c24_bytes = Some v_c24_fields.
Proof. vm_compute. reflexivity. Qed.

(** C.3: three requests on one connection, no Huffman.  The second and
    third resolve indices into entries the first and second added, so
    this exercises insertion, eviction order and indexing together. *)
Example rfc_c3 :
  run p_std [v_c31_bytes; v_c32_bytes; v_c33_bytes]
  = Some [v_c31_fields; v_c32_fields; v_c33_fields].
Proof. vm_compute. reflexivity. Qed.

(** C.4: the same three requests with Huffman-coded literals, so this is
    where the generated code table is exercised. *)
Example rfc_c4 :
  run p_std [v_c41_bytes; v_c42_bytes; v_c43_bytes]
  = Some [v_c41_fields; v_c42_fields; v_c43_fields].
Proof. vm_compute. reflexivity. Qed.

(** ** §4.2: a size update after a field is a decoding error

    "This dynamic table size update MUST occur at the beginning of the
    first header block following the change to the dynamic table
    size."  Once a field has been decoded in the block, a size update
    ends the decoding (finding X6 of the independent-case check). *)
Theorem update_after_field_is_error p fuel sz t x sz' t' rest :
  hdecode_step p sz t x = Some (None, sz', t', rest) ->
  hdecode_fuel p (S fuel) true sz t x = None.
Proof.
  intros H. destruct x as [|b x0]; [discriminate|].
  cbn [hdecode_fuel]. rewrite H.
  destruct (Nat.leb _ _); reflexivity.
Qed.

(** [:method GET] then an update to size 0: rejected.  The same two
    representations the other way round decode. *)
Example ex_update_at_end : hdecode p_std [x82; x20] = None.
Proof. vm_compute. reflexivity. Qed.

Example ex_update_at_start :
  hdecode p_std [x20; x82] = Some [([x3a; x6d; x65; x74; x68; x6f; x64], [x47; x45; x54])].
Proof. vm_compute. reflexivity. Qed.
