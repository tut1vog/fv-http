(** * ngx_http_alloc_large_header_buffer: pre-parser-state and
    post-relocate, field by field

    [body_alloc_large] (Verif_alloc_large.v) proves that, when field [i] of
    [*r] is [orig ov i] before the call, a successful copy leaves it equal
    to [reloc_fields rl O b->start hs f ov i].  This file states what the
    two are:
    - before: any value ([orig ov i = Znth i ov]).  Only when the function
      can relocate ([r->state <> 0], the line shorter than
      [large_client_header_buffers.size], and a buffer that holds it at the
      head of hc->free or allowed by the limit) does the contract require
      [fields_at] and [fields_ok] (pre-parser-state): a field of the parser
      that was run is then NULL or [hs + z] with [0 <= z <= P]
      ([pre_request_line], [pre_header_line], [pre_in_buffer]), the start
      of the line is [Some O] ([pre_line_start]), and nothing is said of
      the other parser's fields ([pre_others]); on the other paths the
      requirement is void ([pre_unread]);
    - after (post-relocate): every request-line field (header-line field)
      that pointed to [old + k] = [hs + O + k] points to [b->start + k], and
      NULL stays NULL ([post_relocate_request_line],
      [post_relocate_header_line]); the other fields are unchanged
      ([post_relocate_others]).

    It also records why the contract requires [nest_ok] of a request line.
    What the code computes is [reloc_code]
    ([Verif_alloc_large_relocs.reloc_if], proved with no assumption on the
    nesting), which is [reloc_fields] under [nest_ok] ([relocate_nested]).
    Without it the code leaves schema_end (host_end) pointing into the old
    buffer ([relocate_stale_schema_end], [relocate_stale_host_end]).  The
    request-line parser never leaves such a state on NGX_AGAIN
    ([SpecRequestLineNest.parse_nest], restated as [parser_schema_host]). *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import Verif_alloc_large_defs Verif_alloc_large_lib
  SpecRequestLine SpecRequestLineNest.

(** The request-line fields: http_protocol.data, uri_start, uri_end,
    uri_ext, args_start, request_start, request_end, method_end,
    schema_start, schema_end, host_start, host_end. *)
Definition rl_fields : list Z := [0; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15].
(** The header-line fields: header_name_start, header_name_end,
    header_start, header_end. *)
Definition hl_fields : list Z := [1; 2; 3; 4].

Lemma mine_in rl i :
  mine rl i = true -> In i (if rl =? 0 then hl_fields else rl_fields).
Proof.
  unfold mine. destruct (rl =? 0); intro M.
  - apply andb_true_iff in M. destruct M as [A B]. apply Z.leb_le in A, B.
    assert (H : i = 1 \/ i = 2 \/ i = 3 \/ i = 4) by lia.
    repeat destruct H as [->|H]; subst; simpl; tauto.
  - apply orb_true_iff in M. destruct M as [M|M].
    + apply Z.eqb_eq in M. subst. simpl. tauto.
    + apply andb_true_iff in M. destruct M as [A B]. apply Z.leb_le in A, B.
      assert (H : i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10 \/ i = 11 \/ i = 12 \/
                  i = 13 \/ i = 14 \/ i = 15) by lia.
      repeat destruct H as [->|H]; subst; simpl; tauto.
Qed.

Theorem pre_request_line rl hs f ov :
  rl <> 0 -> fields_at rl hs f ov ->
  forall i, In i rl_fields -> orig ov i = pval hs (Znth i f).
Proof.
  intros Nrl H i Hi. unfold orig. apply H. unfold mine.
  rewrite (proj2 (Z.eqb_neq rl 0) Nrl).
  simpl in Hi. decompose [or] Hi; try subst i; try contradiction; reflexivity.
Qed.

Theorem pre_header_line hs f ov :
  fields_at 0 hs f ov ->
  forall i, In i hl_fields -> orig ov i = pval hs (Znth i f).
Proof.
  intros H i Hi. unfold orig. apply H. unfold mine.
  simpl in Hi. decompose [or] Hi; try subst i; try contradiction; reflexivity.
Qed.

(** Such a field is NULL or in [hs, hs + P]. *)
Theorem pre_in_buffer rl hs P f ov i :
  fields_ok P f -> fields_at rl hs f ov -> mine rl i = true ->
  orig ov i = nullval \/ exists z, 0 <= z <= P /\ orig ov i = offset_val z hs.
Proof.
  intros Hfo Hat M. unfold orig. rewrite (Hat i M).
  destruct (Znth i f) as [z|] eqn:E; [right | left; reflexivity].
  exists z. split; [exact (fields_ok_bound P f Hfo i z E) | reflexivity].
Qed.

(** The start of the line, which the contract gives as [hs + O], is
    [Some O] in [f]. *)
Theorem pre_line_start rl hs P O f ov :
  isptr hs -> 0 <= O <= P -> P <= Int64.max_signed ->
  fields_ok P f -> fields_at rl hs f ov -> Znth (old_ix rl) ov = offset_val O hs ->
  Znth (old_ix rl) f = Some O.
Proof. exact (line_start rl hs P O f ov). Qed.

(** [fields_at] says nothing of the other parser's fields: they may be
    changed to any values. *)
Theorem pre_others rl hs f ov ov' :
  fields_at rl hs f ov ->
  (forall i, In i (if rl =? 0 then hl_fields else rl_fields) -> Znth i ov' = Znth i ov) ->
  fields_at rl hs f ov'.
Proof.
  intros H E i M. rewrite (E i (mine_in rl i M)). exact (H i M).
Qed.

(** On the paths that cannot relocate the contract's requirement on the
    fields of the parser that was run is void: it holds of every [f] and
    [ov].  These are post-crlf and post-state-zero ([st = 0]),
    post-too-long ([size <= P - O]), the head of hc->free shorter than the
    line ([len < P - O]: post-memory, "too large header to copy"), and
    post-limit (hc->free empty, [num <= nbusy]).  [cl] is hc->free and
    [len] the length of its first buffer. *)
Theorem pre_unread rl st P O size hs f ov (cl : val) len nbusy num :
  st = 0 \/ size <= P - O \/ (cl <> nullval /\ len < P - O) \/
  (cl = nullval /\ num <= nbusy) ->
  (st <> 0 -> P - O < size ->
   (cl <> nullval -> P - O <= len) -> (cl = nullval -> nbusy < num) ->
   fields_ok P f /\ fields_at rl hs f ov /\ (rl <> 0 -> nest_ok f)).
Proof.
  intros [E|[E|[[E1 E2]|[E1 E2]]]] N L A B;
    [contradiction | lia | specialize (A E1); lia | specialize (B E1); lia].
Qed.

Theorem post_relocate_request_line rl O nb hs f ov :
  rl <> 0 ->
  forall i, In i rl_fields -> reloc_fields rl O nb hs f ov i = reloc O nb (Znth i f).
Proof.
  intros Nrl i Hi. unfold reloc_fields, mine.
  rewrite (proj2 (Z.eqb_neq rl 0) Nrl).
  simpl in Hi. decompose [or] Hi; try subst i; try contradiction; reflexivity.
Qed.

Theorem post_relocate_header_line O nb hs f ov :
  forall i, In i hl_fields -> reloc_fields 0 O nb hs f ov i = reloc O nb (Znth i f).
Proof.
  intros i Hi. unfold reloc_fields, mine.
  simpl in Hi. decompose [or] Hi; try subst i; try contradiction; reflexivity.
Qed.

Theorem post_relocate_others rl O nb hs f ov i :
  0 <= i < 16 -> ~ In i (if rl =? 0 then hl_fields else rl_fields) ->
  reloc_fields rl O nb hs f ov i = orig ov i.
Proof.
  intros R N. unfold reloc_fields, orig, mine.
  assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/
          i = 9 \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15) by lia.
  destruct (Z.eqb_spec rl 0); simpl in N;
    repeat destruct H as [->|H]; subst; simpl; auto; exfalso; apply N; simpl; tauto.
Qed.

(** What the code computes is post-relocate when the start of the line is
    [hs + O] ([pre_line_start]) and, for a request line, the fields are
    nested: the contract's precondition where the function relocates. *)
Theorem relocate_nested rl O nb hs f ov :
  isptr nb -> Znth (old_ix rl) f = Some O -> (rl <> 0 -> nest_ok f) ->
  forall i, reloc_code rl O nb hs f ov i = reloc_fields rl O nb hs f ov i.
Proof. exact (reloc_code_fields rl O nb hs f ov). Qed.

(** Without the nesting: request_start at offset 0, schema_start NULL and
    schema_end at offset 1 of the old buffer [hs] (host_start NULL and
    host_end at offset 1).  After the copy to [nb] (another object) the code
    leaves schema_end (host_end) at [hs + 1], in the old buffer, where
    post-relocate requires [nb + 1]. *)
Definition stale_f (i : Z) : list (option Z) :=
  map (fun j => if j =? 9 then Some 0 else if j =? i then Some 1 else None)
      [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15].

Theorem relocate_stale_schema_end (b1 b2 : block) (ov : list val) :
  b1 <> b2 ->
  fields_ok 1 (stale_f 13) /\ ~ nest_ok (stale_f 13) /\
  reloc_code 1 0 (Vptr b2 Ptrofs.zero) (Vptr b1 Ptrofs.zero) (stale_f 13) ov 13
    = offset_val 1 (Vptr b1 Ptrofs.zero) /\
  reloc_fields 1 0 (Vptr b2 Ptrofs.zero) (Vptr b1 Ptrofs.zero) (stale_f 13) ov 13
    = offset_val 1 (Vptr b2 Ptrofs.zero) /\
  offset_val 1 (Vptr b1 Ptrofs.zero) <> offset_val 1 (Vptr b2 Ptrofs.zero).
Proof.
  intros N. split; [|split; [|split; [reflexivity|split; [reflexivity|]]]].
  - split; [reflexivity|]. unfold stale_f. simpl. repeat constructor; lia.
  - intros [A _]. apply A; [discriminate|reflexivity].
  - simpl. intro E. inv E. contradiction.
Qed.

Theorem relocate_stale_host_end (b1 b2 : block) (ov : list val) :
  b1 <> b2 ->
  fields_ok 1 (stale_f 15) /\ ~ nest_ok (stale_f 15) /\
  reloc_code 1 0 (Vptr b2 Ptrofs.zero) (Vptr b1 Ptrofs.zero) (stale_f 15) ov 15
    = offset_val 1 (Vptr b1 Ptrofs.zero) /\
  reloc_fields 1 0 (Vptr b2 Ptrofs.zero) (Vptr b1 Ptrofs.zero) (stale_f 15) ov 15
    = offset_val 1 (Vptr b2 Ptrofs.zero) /\
  offset_val 1 (Vptr b1 Ptrofs.zero) <> offset_val 1 (Vptr b2 Ptrofs.zero).
Proof.
  intros N. split; [|split; [|split; [reflexivity|split; [reflexivity|]]]].
  - split; [reflexivity|]. unfold stale_f. simpl. repeat constructor; lia.
  - intros [_ A]. apply A; [discriminate|reflexivity].
  - simpl. intro E. inv E. contradiction.
Qed.

(** The request-line parser never leaves that state: on every NGX_AGAIN
    from a nested state (a new request is one, [nest_fresh]), schema_end is
    set only with schema_start and host_end only with host_start. *)
Theorem parser_schema_host bs pos s0 :
  0 <= pos <= Z.of_nat (length bs) -> nest pos s0 ->
  r_rc (parse bs pos s0) = NGX_AGAIN ->
  let s := r_st (parse bs pos s0) in
  (s_se s <> PNull -> s_ss s <> PNull) /\ (s_he s <> PNull -> s_hs s <> PNull).
Proof.
  intros H N R s. destruct (parse_nest bs pos s0 H N R) as (_ & _ & _ & A & B & _). auto.
Qed.
