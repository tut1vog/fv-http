(** * ngx_http_parse_status_line: a model of the C code

    Independent of C, CompCert and VST.  Bytes are their unsigned values
    (a [Z] in [0,255]); pointers into the buffer are offsets.

    C contract (nginx-1.31.10, src/http/ngx_http_parse.c; the function and
    ngx_http_status_t are identical in 1.31.0-1.31.10):
      ngx_int_t ngx_http_parse_status_line(ngx_http_request_t *r,
                                           ngx_buf_t *b,
                                           ngx_http_status_t *status);
    Parses the status line of an upstream response in [b->pos .. b->last),
    resuming from [r->state], [r->http_major], [r->http_minor] and
    [*status].  In [sw_start] it stores [status->line_start = p] before it
    looks at the byte (nginx 1.31.0 and later).  It returns
      NGX_OK (0)      after the LF; [b->pos] is past it, [r->state = 0],
                      [status->code] is the code, [status->start ..
                      status->end) the code and the reason phrase,
                      [status->http_version = major * 1000 + minor];
      NGX_AGAIN (-2)  the buffer ended; [b->pos = b->last], state saved;
      NGX_ERROR (-1)  not a status line; [b->pos] and [r->state] are NOT
                      written, the other fields keep what was parsed.

    [run] mirrors the C state machine one byte at a time.
    [Verif_status_line.v] proves the C code computes exactly [parse].

    Results:
    - [parse_concat], [feed_concat]: feeding the line in two pieces, or in
      any number of pieces, gives the result of feeding it at once.  The
      only difference is on NGX_ERROR: [b->pos] and [r->state] keep what
      the last NGX_AGAIN stored ([split_error_differs]); callers have to
      restore both (CVE-2026-42946).
    - [again_state], [again_state_parse]: the saved state is [sw_start]
      only if no byte was consumed, so while [r->state == 0], [b->pos] is
      the first byte of the line.
    - [parse_ptrs]: every [status->start] / [status->end] written points
      into the buffer; [parse_pos]: [b->pos] ends in [[pos, last]].
    - [parse_line_start], [feed_line_start], [split_error_line_start]:
      from [sw_start] at [pos] with a byte to read, every call returns with
      [status->line_start = pos], the first byte of the line, also after a
      split; a caller that sets [b->pos = status->line_start] after
      NGX_ERROR reads the whole line again.
    - [parse_ok]: from a zeroed [*status], on NGX_OK
      [0 <= code <= 999], [count = 3], [start + 3 <= end < b->pos],
      [1000 <= http_version <= 999999].
    - [parse_wf]: the invariant [wf] is kept over NGX_AGAIN.
    - [spaced_code] and the examples: what is accepted beyond RFC 9112
      (spaces between the digits of the code, code 000, version 999.999,
      no reason phrase, NUL in the reason phrase), and what a stale
      [status->count], [status->code] or [status->end] does. *)

From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
Open Scope Z_scope.

Definition NGX_OK : Z := 0.
Definition NGX_ERROR : Z := -1.
Definition NGX_AGAIN : Z := -2.
(** [ngx_uint_t] arithmetic is modulo [2^64]. *)
Definition M64 : Z := 18446744073709551616.

Inductive sst :=
  | SStart | SH | SHT | SHTT | SHTTP | SFirstMajor | SMajor | SFirstMinor | SMinor
  | SStatus | SSpaceAfter | SText | SAlmost.

(** The C enum values of [state]. *)
Definition sst_code (q : sst) : Z :=
  match q with
  | SStart => 0 | SH => 1 | SHT => 2 | SHTT => 3 | SHTTP => 4 | SFirstMajor => 5
  | SMajor => 6 | SFirstMinor => 7 | SMinor => 8 | SStatus => 9 | SSpaceAfter => 10
  | SText => 11 | SAlmost => 12
  end.

(** Everything the function keeps between two bytes. *)
Record st := St {
  s_q : sst;               (* the local [state] *)
  s_major : Z;             (* r->http_major *)
  s_minor : Z;             (* r->http_minor *)
  s_code : Z;              (* status->code *)
  s_count : Z;             (* status->count *)
  s_start : option Z;      (* status->start; [None]: not written, the caller's value *)
  s_end : option Z;        (* status->end; [None]: NULL *)
  s_ls : option Z          (* status->line_start; [None]: not written, the caller's value *)
}.

Definition setq (s : st) (q : sst) : st :=
  St q (s_major s) (s_minor s) (s_code s) (s_count s) (s_start s) (s_end s) (s_ls s).

Definition is_digit (c : Z) : bool := (48 <=? c) && (c <=? 57).

(** Result of one iteration on the byte at offset [k]: go on, [goto done],
    or [return NGX_ERROR]; each with the fields as they are then. *)
Inductive res := RCont (s : st) | RDone (s : st) | RInval (s : st).

Definition step (k : Z) (s : st) (c : Z) : res :=
  match s_q s with
  | SStart =>
      (* status->line_start = p; *)
      let s' := St SStart (s_major s) (s_minor s) (s_code s) (s_count s) (s_start s)
                   (s_end s) (Some k) in
      if c =? 72 then RCont (setq s' SH) else RInval s'
  | SH => if c =? 84 then RCont (setq s SHT) else RInval s
  | SHT => if c =? 84 then RCont (setq s SHTT) else RInval s
  | SHTT => if c =? 80 then RCont (setq s SHTTP) else RInval s
  | SHTTP => if c =? 47 then RCont (setq s SFirstMajor) else RInval s
  | SFirstMajor =>
      if (49 <=? c) && (c <=? 57)
      then RCont (St SMajor (c - 48) (s_minor s) (s_code s) (s_count s) (s_start s) (s_end s) (s_ls s))
      else RInval s
  | SMajor =>
      if c =? 46 then RCont (setq s SFirstMinor)
      else if negb (is_digit c) then RInval s
      else if s_major s >? 99 then RInval s
      else RCont (St SMajor (s_major s * 10 + (c - 48)) (s_minor s) (s_code s) (s_count s)
                    (s_start s) (s_end s) (s_ls s))
  | SFirstMinor =>
      if is_digit c
      then RCont (St SMinor (s_major s) (c - 48) (s_code s) (s_count s) (s_start s) (s_end s) (s_ls s))
      else RInval s
  | SMinor =>
      if c =? 32 then RCont (setq s SStatus)
      else if negb (is_digit c) then RInval s
      else if s_minor s >? 99 then RInval s
      else RCont (St SMinor (s_major s) (s_minor s * 10 + (c - 48)) (s_code s) (s_count s)
                    (s_start s) (s_end s) (s_ls s))
  | SStatus =>
      if c =? 32 then RCont s
      else if negb (is_digit c) then RInval s
      else
        let code' := (s_code s * 10 + (c - 48)) mod M64 in
        let count' := (s_count s + 1) mod M64 in
        if count' =? 3
        then RCont (St SSpaceAfter (s_major s) (s_minor s) code' count' (Some (k - 2)) (s_end s) (s_ls s))
        else RCont (St SStatus (s_major s) (s_minor s) code' count' (s_start s) (s_end s) (s_ls s))
  | SSpaceAfter =>
      if (c =? 32) || (c =? 46) then RCont (setq s SText)
      else if c =? 13 then RCont (setq s SAlmost)
      else if c =? 10 then RDone s
      else RInval s
  | SText =>
      if c =? 13 then RCont (setq s SAlmost)
      else if c =? 10 then RDone s
      else RCont s
  | SAlmost =>
      let s' := St SAlmost (s_major s) (s_minor s) (s_code s) (s_count s) (s_start s)
                   (Some (k - 1)) (s_ls s) in
      if c =? 10 then RDone s' else RInval s'
  end.

(** How the loop ends.  [OAgain k s]: the buffer ended at offset [k];
    [ODone k s]: [goto done] at the LF at [k]; [OInval s]: [return NGX_ERROR]. *)
Inductive out := OAgain (k : Z) (s : st) | ODone (k : Z) (s : st) | OInval (s : st).

Fixpoint run (k : Z) (l : list Z) (s : st) : out :=
  match l with
  | [] => OAgain k s
  | c :: l' =>
      match step k s c with
      | RCont s' => run (k + 1) l' s'
      | RDone s' => ODone k s'
      | RInval s' => OInval s'
      end
  end.

(** What a call leaves behind.  For [r_pos], [r_state] and [r_version],
    [None] means the field is not written.  [r_st] holds [r->http_major],
    [r->http_minor] and [status->{code,count,start,end}]; its [s_q] is the
    state a later call on the same line resumes from. *)
Record result := Result {
  r_rc : Z;
  r_pos : option Z;        (* b->pos, as an offset *)
  r_state : option Z;      (* r->state *)
  r_st : st;
  r_version : option Z     (* status->http_version *)
}.

Definition r_major (r : result) := s_major (r_st r).
Definition r_minor (r : result) := s_minor (r_st r).
Definition r_code (r : result) := s_code (r_st r).
Definition r_count (r : result) := s_count (r_st r).
Definition r_start (r : result) := s_start (r_st r).
Definition r_end (r : result) := s_end (r_st r).
Definition r_line_start (r : result) := s_ls (r_st r).

(** The code after the loop, and the code after [done:]. *)
Definition finish (o : out) : result :=
  match o with
  | OAgain k s => Result NGX_AGAIN (Some k) (Some (sst_code (s_q s))) s None
  | ODone k s =>
      Result NGX_OK (Some (k + 1)) (Some 0)
        (St SStart (s_major s) (s_minor s) (s_code s) (s_count s) (s_start s)
            (match s_end s with None => Some k | e => e end) (s_ls s))
        (Some (s_major s * 1000 + s_minor s))
  | OInval s => Result NGX_ERROR None None s None
  end.

(** The call on buffer [bs] with [b->pos] at offset [pos] and saved fields [s0]. *)
Definition parse (bs : list Z) (pos : Z) (s0 : st) : result :=
  finish (run pos (skipn (Z.to_nat pos) bs) s0).

(** What the caller sees in [b->pos] and [r->state] after the call. *)
Definition pos_after (pos : Z) (r : result) : Z :=
  match r_pos r with Some k => k | None => pos end.
Definition state_after (q0 : sst) (r : result) : Z :=
  match r_state r with Some z => z | None => sst_code q0 end.

(** ** Chunking *)

Lemma run_app k l1 l2 s :
  run k (l1 ++ l2) s =
  match run k l1 s with OAgain k' s' => run k' l2 s' | o => o end.
Proof.
  revert k s. induction l1 as [|c l1 IH]; intros k s; simpl; [reflexivity|].
  destruct (step k s c); auto.
Qed.

Lemma run_again_pos k l s k' s' :
  run k l s = OAgain k' s' -> k' = k + Z.of_nat (length l).
Proof.
  revert k s. induction l as [|c l IH]; intros k s; simpl.
  - intro E. injection E as <- <-. lia.
  - destruct (step k s c) eqn:S; try discriminate.
    intro E. apply IH in E. lia.
Qed.

Lemma skipn_app_exact (l1 l2 : list Z) : skipn (length l1) (l1 ++ l2) = l2.
Proof. induction l1; simpl; auto. Qed.

Lemma skipn_app_le (n : nat) (l1 l2 : list Z) :
  (n <= length l1)%nat -> skipn n (l1 ++ l2) = skipn n l1 ++ l2.
Proof.
  revert l1. induction n as [|n IH]; intros l1 H; simpl; [reflexivity|].
  destruct l1 as [|a l1]; simpl in *; [lia|]. apply IH. lia.
Qed.

(** The first call sees [l1], returns NGX_AGAIN and saves [s1]; the second
    call sees the same buffer with [l2] appended and starts where the first
    stopped.  Its result is the result of one call on [l1 ++ l2].  A first
    call that does not return NGX_AGAIN has the result of one call on
    [l1 ++ l2] already: the bytes after the line are not read. *)
Theorem parse_concat l1 l2 pos s0 :
  0 <= pos <= Z.of_nat (length l1) ->
  parse (l1 ++ l2) pos s0 =
  match run pos (skipn (Z.to_nat pos) l1) s0 with
  | OAgain k1 s1 => parse (l1 ++ l2) (Z.of_nat (length l1)) s1
  | o => finish o
  end.
Proof.
  intro H. unfold parse.
  rewrite skipn_app_le by lia. rewrite run_app.
  destruct (run pos (skipn (Z.to_nat pos) l1) s0) as [k1 s1| |] eqn:E; auto.
  apply run_again_pos in E. rewrite length_skipn in E.
  rewrite Nat2Z.id, skipn_app_exact. f_equal. f_equal. lia.
Qed.

(** After the first call ([NGX_AGAIN]) the caller sees [b->pos] at the end
    of [l1] and the saved state in [r->state]. *)
Lemma parse_again l1 pos s0 k1 s1 :
  0 <= pos <= Z.of_nat (length l1) ->
  run pos (skipn (Z.to_nat pos) l1) s0 = OAgain k1 s1 ->
  parse l1 pos s0 = Result NGX_AGAIN (Some (Z.of_nat (length l1))) (Some (sst_code (s_q s1))) s1 None.
Proof.
  intros H E. unfold parse. rewrite E. simpl.
  apply run_again_pos in E. rewrite length_skipn in E.
  f_equal. f_equal. lia.
Qed.

(** No transition leads back to [sw_start]. *)
Lemma step_not_start k s c s' : step k s c = RCont s' -> s_q s' <> SStart.
Proof.
  unfold step. destruct (s_q s) eqn:Q;
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
  intro E; try discriminate; injection E as <-; simpl; try rewrite Q; discriminate.
Qed.

(** [r->state == 0] after NGX_AGAIN means that no byte was consumed. *)
Theorem again_state k l s k' s' :
  run k l s = OAgain k' s' -> s_q s' = SStart -> l = [] /\ s' = s.
Proof.
  destruct l as [|c l]; simpl.
  - intros E _. injection E as <- <-. auto.
  - destruct (step k s c) eqn:S; try discriminate.
    intros E Q. exfalso.
    assert (G : forall l k s, s_q s <> SStart -> run k l s = OAgain k' s' -> s_q s' <> SStart).
    { clear. induction l as [|c l IH]; intros k s H; simpl.
      - intro E. injection E as <- <-. auto.
      - destruct (step k s c) eqn:S; try discriminate.
        apply IH. eapply step_not_start; eauto. }
    eapply G; eauto. eapply step_not_start; eauto.
Qed.

(** The same for a call: NGX_AGAIN with [r->state = 0] means that the call
    started in [sw_start] with [b->pos = b->last].  So as long as
    [r->state == 0], [b->pos] is still at the first byte of the status
    line; the callers save it there ([r->header_name_start]) and restore it
    when the parser returns NGX_ERROR. *)
Corollary again_state_parse bs pos s0 :
  0 <= pos <= Z.of_nat (length bs) ->
  r_rc (parse bs pos s0) = NGX_AGAIN -> r_state (parse bs pos s0) = Some 0 ->
  pos = Z.of_nat (length bs) /\ s_q s0 = SStart /\ r_st (parse bs pos s0) = s0.
Proof.
  intro H. unfold parse.
  destruct (run pos (skipn (Z.to_nat pos) bs) s0) as [k s|k s|s] eqn:E; simpl;
    intros R Q; try discriminate R.
  assert (Qs : s_q s = SStart) by (destruct (s_q s); simpl in Q; congruence).
  destruct (again_state _ _ _ _ _ E Qs) as [Hn Hs]. subst s.
  apply (f_equal (@length Z)) in Hn. rewrite length_skipn in Hn. simpl in Hn.
  repeat split; auto. lia.
Qed.

(** Where resumption differs: on NGX_ERROR the function writes neither
    [b->pos] nor [r->state].  After one call on the whole input they are
    what the caller passed; after a split they are what the NGX_AGAIN call
    stored, i.e. the end of [l1] and a state that is not [sw_start] (when
    that call consumed a byte). *)
Theorem split_error_differs l1 l2 pos s0 k1 s1 :
  0 <= pos < Z.of_nat (length l1) ->
  run pos (skipn (Z.to_nat pos) l1) s0 = OAgain k1 s1 ->
  r_rc (parse (l1 ++ l2) pos s0) = NGX_ERROR ->
  let whole := parse (l1 ++ l2) pos s0 in
  let second := parse (l1 ++ l2) (Z.of_nat (length l1)) s1 in
  second = whole /\
  pos_after pos whole = pos /\ state_after (s_q s0) whole = sst_code (s_q s0) /\
  pos_after (Z.of_nat (length l1)) second = Z.of_nat (length l1) /\
  state_after (s_q s1) second = sst_code (s_q s1) /\ sst_code (s_q s1) <> 0.
Proof.
  intros H E R whole second.
  assert (W : second = whole).
  { subst second whole. rewrite (parse_concat l1 l2 pos s0) by lia. rewrite E. reflexivity. }
  assert (N : r_pos whole = None /\ r_state whole = None).
  { revert R. subst whole. unfold parse.
    destruct (run pos (skipn (Z.to_nat pos) (l1 ++ l2)) s0); simpl; intro R;
    [discriminate R | discriminate R | auto]. }
  destruct N as [N1 N2]. split; [exact W|].
  unfold pos_after, state_after. rewrite W, N1, N2.
  repeat split; auto.
  intro Z0. assert (Q : s_q s1 = SStart) by (destruct (s_q s1); simpl in Z0; congruence).
  destruct (again_state _ _ _ _ _ E Q) as [Hn _].
  apply (f_equal (@length Z)) in Hn. rewrite length_skipn in Hn. simpl in Hn. lia.
Qed.

(** ** Positions and pointers *)

Lemma run_pos k l s :
  match run k l s with
  | OAgain k' _ => k' = k + Z.of_nat (length l)
  | ODone k' _ => k <= k' < k + Z.of_nat (length l)
  | OInval _ => True
  end.
Proof.
  revert k s. induction l as [|c l IH]; intros k s; simpl; [lia|].
  destruct (step k s c) eqn:S; auto; [|lia].
  specialize (IH (k + 1) s0). destruct (run (k + 1) l s0); auto; lia.
Qed.

(** [b->pos] after the call is in [[pos, last]]: at [last] on NGX_AGAIN,
    one past the LF on NGX_OK, unchanged on NGX_ERROR. *)
Theorem parse_pos bs pos s0 :
  0 <= pos <= Z.of_nat (length bs) ->
  let r := parse bs pos s0 in
  pos <= pos_after pos r <= Z.of_nat (length bs) /\
  (r_rc r = NGX_AGAIN -> r_pos r = Some (Z.of_nat (length bs))) /\
  (r_rc r = NGX_OK -> pos < pos_after pos r) /\
  (r_rc r = NGX_ERROR -> r_pos r = None /\ r_state r = None).
Proof.
  intros H r. subst r. unfold parse, pos_after.
  pose proof (run_pos pos (skipn (Z.to_nat pos) bs) s0) as P.
  rewrite length_skipn in P.
  destruct (run _ _ _); simpl; repeat split; try discriminate; try lia.
  intros _. f_equal. lia.
Qed.

(** The fewest bytes of a status line that have been consumed when the
    machine is in a given state.  A caller that resumes in state [q] on the
    buffer the line started in has [min_pos q <= pos]. *)
Definition min_pos (q : sst) : Z :=
  match q with
  | SSpaceAfter | SText => 10
  | SAlmost => 11
  | _ => sst_code q
  end.

(** Offsets written to [status->start] / [status->end] /
    [status->line_start] during a run from offset [k0] on [n] bytes are in
    the buffer; values not written are kept. *)
Definition ptrs_ok (n : Z) (s0 s : st) : Prop :=
  (s_start s = s_start s0 \/ exists a, s_start s = Some a /\ 0 <= a /\ a + 2 < n) /\
  (s_end s = s_end s0 \/ exists e, s_end s = Some e /\ 0 <= e < n) /\
  (s_ls s = s_ls s0 \/ exists l, s_ls s = Some l /\ 0 <= l < n).

Lemma step_min k s c s' : min_pos (s_q s) <= k -> step k s c = RCont s' -> min_pos (s_q s') <= k + 1.
Proof.
  unfold step. destruct (s_q s) eqn:Q; simpl; intro H;
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
  intro E; try discriminate; injection E as <-; simpl; try rewrite Q; simpl; lia.
Qed.

Lemma step_ptrs n k s0 s c :
  min_pos (s_q s) <= k -> 0 <= k < n -> ptrs_ok n s0 s ->
  match step k s c with RCont s' | RDone s' | RInval s' => ptrs_ok n s0 s' end.
Proof.
  intros M K (P1 & P2 & P3). unfold step. destruct (s_q s) eqn:Q; simpl in M;
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
  (split; [|split]); simpl; auto;
  right; eexists; (split; [reflexivity|lia]).
Qed.

Lemma run_ptrs n l k s0 s :
  min_pos (s_q s) <= k -> 0 <= k -> k + Z.of_nat (length l) <= n -> ptrs_ok n s0 s ->
  match run k l s with OAgain _ s' | ODone _ s' | OInval s' => ptrs_ok n s0 s' end.
Proof.
  revert k s. induction l as [|c l IH]; intros k s M K N P; simpl; [exact P|].
  simpl length in N. rewrite Nat2Z.inj_succ in N.
  pose proof (step_ptrs n k s0 s c M ltac:(lia) P) as SP.
  destruct (step k s c) eqn:S; auto.
  apply IH; auto; try lia. eapply step_min; eauto.
Qed.

(** Memory safety of the stored pointers: when the caller resumes on the
    buffer the line started in ([min_pos]), every [status->start] and
    [status->end] the call writes points at a byte of the buffer (and
    [start + 2] too); fields it does not write keep their value. *)
Theorem parse_ptrs bs pos s0 :
  0 <= pos <= Z.of_nat (length bs) -> min_pos (s_q s0) <= pos ->
  ptrs_ok (Z.of_nat (length bs)) s0 (r_st (parse bs pos s0)).
Proof.
  intros H M. unfold parse.
  pose proof (run_ptrs (Z.of_nat (length bs)) (skipn (Z.to_nat pos) bs) pos s0 s0 M ltac:(lia)) as P.
  rewrite length_skipn in P.
  specialize (P ltac:(lia) (conj (or_introl eq_refl) (conj (or_introl eq_refl) (or_introl eq_refl)))).
  pose proof (run_pos pos (skipn (Z.to_nat pos) bs) s0) as RP. rewrite length_skipn in RP.
  destruct (run _ _ _) as [k s|k s|s]; simpl; auto.
  destruct P as (P1 & P2 & P3). split; [|split]; simpl; auto.
  destruct (s_end s) eqn:E.
  - destruct P2 as [P2|P2]; [left; congruence | right; exact P2].
  - right. eexists. split; [reflexivity|lia].
Qed.

(** ** The invariant kept by the function from a zeroed [*status] *)

Definition bytes_ok (l : list Z) : Prop := Forall (fun c => 0 <= c <= 255) l.

Definition ver_ok (s : st) : Prop := 1 <= s_major s <= 999 /\ 0 <= s_minor s <= 999.

(** [wf k s]: the fields are what the function itself leaves at offset [k]
    of a status line that started with [status->code = status->count = 0]
    and [status->end = NULL] (the callers zero [*status] and [r->state]
    before the first call, see ngx_http_proxy_reinit_request). *)
Definition wf (k : Z) (s : st) : Prop :=
  s_end s = None /\ min_pos (s_q s) <= k /\
  match s_q s with
  | SStart | SH | SHT | SHTT | SHTTP | SFirstMajor => s_code s = 0 /\ s_count s = 0
  | SMajor | SFirstMinor => s_code s = 0 /\ s_count s = 0 /\ 1 <= s_major s <= 999
  | SMinor => s_code s = 0 /\ s_count s = 0 /\ ver_ok s
  | SStatus =>
      ver_ok s /\
      ((s_count s = 0 /\ s_code s = 0) \/ (s_count s = 1 /\ 0 <= s_code s <= 9) \/
       (s_count s = 2 /\ 0 <= s_code s <= 99))
  | SSpaceAfter | SText =>
      ver_ok s /\ s_count s = 3 /\ 0 <= s_code s <= 999 /\
      exists a, s_start s = Some a /\ 0 <= a /\ a + 3 <= k
  | SAlmost =>
      ver_ok s /\ s_count s = 3 /\ 0 <= s_code s <= 999 /\
      exists a, s_start s = Some a /\ 0 <= a /\ a + 4 <= k
  end.

(** What the callers establish before the first call. *)
Lemma wf_init pos mj mn st0 ls0 : 0 <= pos -> wf pos (St SStart mj mn 0 0 st0 None ls0).
Proof. intro. unfold wf. simpl. auto. Qed.

Ltac zb :=
  repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H
  | H : (_ && _) = false |- _ => apply andb_false_iff in H
  | H : (_ || _) = true |- _ => apply orb_true_iff in H
  | H : (_ || _) = false |- _ => apply orb_false_iff in H; destruct H
  | H : negb _ = true |- _ => apply negb_true_iff in H
  | H : negb _ = false |- _ => apply negb_false_iff in H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
  | H : (_ >? _) = true |- _ => rewrite Z.gtb_ltb in H; apply Z.ltb_lt in H
  | H : (_ >? _) = false |- _ => rewrite Z.gtb_ltb in H; apply Z.ltb_ge in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
  end.

Lemma step_wf k s c s' : 0 <= c <= 255 -> wf k s -> step k s c = RCont s' -> wf (k + 1) s'.
Proof.
  intros Hc (He & Hm & Hw). unfold step, wf, ver_ok, is_digit in *.
  destruct (s_q s) eqn:Q; simpl in Hm;
  repeat match goal with |- context [if ?b then _ else _] =>
    let E := fresh "E" in destruct b eqn:E end;
  intro S; try discriminate; injection S as <-; simpl; rewrite ?Q; simpl;
  zb; unfold M64 in *;
  try (split; [exact He|]); try (split; [lia|]); try tauto; try lia.
  (* sw_space_after_status, sw_status_text, sw_almost_done *)
  all: try (destruct Hw as (Hv & C1 & C2 & a & A1 & A2);
            split; [exact Hv|]; split; [exact C1|]; split; [exact C2|];
            exists a; split; [exact A1|lia]).
  - (* sw_status, the third digit *)
    destruct Hw as [Hv [[C1 C2]|[[C1 C2]|[C1 C2]]]]; rewrite C1 in E1;
      vm_compute in E1; try discriminate E1.
    split; [exact Hv|]. rewrite C1. split; [reflexivity|].
    rewrite Z.mod_small by lia. split; [lia|].
    eexists. split; [reflexivity|lia].
  - (* sw_status, the first or second digit *)
    destruct Hw as [Hv [[C1 C2]|[[C1 C2]|[C1 C2]]]]; rewrite C1 in *; (split; [exact Hv|]).
    + right; left. split; [reflexivity|]. rewrite C2. rewrite Z.mod_small by lia. lia.
    + right; right. split; [reflexivity|]. rewrite Z.mod_small by lia. lia.
    + exfalso. apply E1. reflexivity.
Qed.

Lemma bytes_ok_skipn n l : bytes_ok l -> bytes_ok (skipn n l).
Proof.
  unfold bytes_ok. intro H. rewrite Forall_forall in *. intros x Hx.
  apply H. rewrite <- (firstn_skipn n l). apply in_or_app. right. exact Hx.
Qed.

Lemma run_wf l k s :
  bytes_ok l -> wf k s ->
  match run k l s with
  | OAgain k' s' => wf k' s'
  | ODone k' s' =>
      k <= k' /\ ver_ok s' /\ s_count s' = 3 /\ 0 <= s_code s' <= 999 /\
      exists a, s_start s' = Some a /\ 0 <= a /\
        match s_end s' with None => a + 3 <= k' | Some e => e = k' - 1 /\ a + 3 <= e end
  | OInval _ => True
  end.
Proof.
  revert k s. induction l as [|c l IH]; intros k s Hl Hw; simpl; [exact Hw|].
  inversion Hl as [|? ? Hc Hl']; subst.
  destruct (step k s c) as [s'|s'|s'] eqn:S; auto.
  - specialize (IH (k + 1) s' Hl' (step_wf _ _ _ _ Hc Hw S)).
    destruct (run (k + 1) l s') as [k' s''|k' s''|s'']; auto.
    destruct IH as (? & ?). split; [lia|auto].
  - destruct Hw as (He & Hm & Hw). unfold step in S.
    destruct (s_q s) eqn:Q;
    repeat match type of S with context [if ?b then _ else _] => destruct b end;
    try discriminate; injection S as <-; simpl;
    destruct Hw as (Hv & C1 & C2 & a & A1 & A2);
    (split; [lia|]); (split; [exact Hv|]); (split; [exact C1|]); (split; [exact C2|]);
    exists a; (split; [exact A1|]); (split; [tauto|]); rewrite ?He; lia.
Qed.

(** The invariant is kept from call to call: after NGX_AGAIN the saved
    fields satisfy [wf] at the new [b->pos]. *)
Theorem parse_wf bs pos s0 :
  bytes_ok bs -> 0 <= pos <= Z.of_nat (length bs) -> wf pos s0 ->
  r_rc (parse bs pos s0) = NGX_AGAIN ->
  wf (Z.of_nat (length bs)) (r_st (parse bs pos s0)) /\
  r_pos (parse bs pos s0) = Some (Z.of_nat (length bs)) /\
  r_state (parse bs pos s0) = Some (sst_code (s_q (r_st (parse bs pos s0)))).
Proof.
  intros Hb Hp Hw. unfold parse.
  pose proof (run_wf _ pos s0 (bytes_ok_skipn (Z.to_nat pos) bs Hb) Hw) as R.
  pose proof (run_pos pos (skipn (Z.to_nat pos) bs) s0) as P. rewrite length_skipn in P.
  destruct (run pos (skipn (Z.to_nat pos) bs) s0) as [k s|k s|s]; simpl; intro E;
    try discriminate E.
  replace (Z.of_nat (length bs)) with k by lia. auto.
Qed.

(** NGX_OK from a line that started with a zeroed [*status]: the code has
    exactly three digits, so [0 <= code <= 999]; [start .. end) is inside
    the consumed bytes and at least three bytes long; [end] is the LF or
    the CR before it; the version is [major * 1000 + minor] with
    [1 <= major <= 999] and [0 <= minor <= 999]. *)
Theorem parse_ok bs pos s0 :
  bytes_ok bs -> 0 <= pos <= Z.of_nat (length bs) -> wf pos s0 ->
  let r := parse bs pos s0 in
  r_rc r = NGX_OK ->
  exists k a e,
    r_pos r = Some (k + 1) /\ pos <= k < Z.of_nat (length bs) /\ r_state r = Some 0 /\
    r_start r = Some a /\ r_end r = Some e /\
    0 <= a /\ a + 3 <= e /\ (e = k \/ e = k - 1) /\
    r_count r = 3 /\ 0 <= r_code r <= 999 /\
    r_version r = Some (r_major r * 1000 + r_minor r) /\
    1 <= r_major r <= 999 /\ 0 <= r_minor r <= 999.
Proof.
  intros Hb Hp Hw r. subst r. unfold parse, r_start, r_end, r_count, r_code, r_major, r_minor.
  pose proof (run_wf _ pos s0 (bytes_ok_skipn (Z.to_nat pos) bs Hb) Hw) as R.
  pose proof (run_pos pos (skipn (Z.to_nat pos) bs) s0) as P. rewrite length_skipn in P.
  destruct (run pos (skipn (Z.to_nat pos) bs) s0) as [k s|k s|s]; simpl; intro E;
    try discriminate E.
  destruct R as (Hk & (Hv1 & Hv2) & C1 & C2 & a & A1 & A2 & A3).
  destruct (s_end s) as [e|] eqn:He.
  - exists k, a, e. repeat split; auto; try lia.
  - exists k, a, k. repeat split; auto; try lia.
Qed.

(** The bytes [status->end] delimits: the line ends at the LF at
    [b->pos - 1]; a CR before it is not part of the status line. *)
Lemma run_done_lf k l s k' s' :
  run k l s = ODone k' s' -> nth (Z.to_nat (k' - k)) l 0 = 10 /\ k <= k'.
Proof.
  revert k s. induction l as [|c l IH]; intros k s; simpl; [discriminate|].
  destruct (step k s c) as [s1|s1|s1] eqn:HS; try discriminate.
  - intro E. apply IH in E. destruct E as [E1 E2]. split; [|lia].
    replace (Z.to_nat (k' - k)) with (S (Z.to_nat (k' - (k + 1)))) by lia. exact E1.
  - intro E. injection E as <- <-. rewrite Z.sub_diag. simpl. split; [|lia].
    unfold step in HS. destruct (s_q s);
    repeat match type of HS with context [if ?b then _ else _] =>
      let B := fresh "B" in destruct b eqn:B end; try discriminate;
    zb; auto.
Qed.

(** ** Any number of pieces *)

(** nginx reads the response into one buffer.  After each read it calls the
    parser on all the bytes read so far, with [b->pos] and the fields where
    the previous call left them, and stops at the first result that is not
    NGX_AGAIN.  [feed seen pos s chunks] is the result of the last call. *)
Fixpoint feed (seen : list Z) (pos : Z) (s : st) (chunks : list (list Z)) : result :=
  match chunks with
  | [] => parse seen pos s
  | c :: cs =>
      let r := parse (seen ++ c) pos s in
      if r_rc r =? NGX_AGAIN
      then feed (seen ++ c) (Z.of_nat (length (seen ++ c))) (r_st r) cs
      else r
  end.

(** Splitting the input into pieces in any way gives the result of one call
    on the whole input. *)
Theorem feed_concat chunks seen pos s :
  0 <= pos <= Z.of_nat (length seen) ->
  feed seen pos s chunks = parse (seen ++ concat chunks) pos s.
Proof.
  revert seen pos s. induction chunks as [|c cs IH]; intros seen pos s H.
  - simpl. rewrite app_nil_r. reflexivity.
  - cbn [feed concat]. cbv zeta. rewrite app_assoc.
    rewrite (parse_concat (seen ++ c) (concat cs) pos s) by (rewrite length_app; lia).
    remember (parse (seen ++ c) pos s) as r eqn:Er. unfold parse in Er.
    destruct (run pos (skipn (Z.to_nat pos) (seen ++ c)) s) as [k1 s1|k1 s1|s1];
      subst r; cbn [finish r_rc r_st].
    + change (NGX_AGAIN =? NGX_AGAIN) with true. cbv iota. apply IH. lia.
    + reflexivity.
    + reflexivity.
Qed.

(** ** [status->line_start] (nginx 1.31.0 and later) *)

(** Only [sw_start] writes [status->line_start]. *)
Lemma step_ls k s c :
  s_q s <> SStart ->
  match step k s c with RCont s' | RDone s' | RInval s' => s_ls s' = s_ls s end.
Proof.
  unfold step. destruct (s_q s) eqn:Q; intro H; [congruence| ..];
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
  reflexivity.
Qed.

Lemma run_ls k l s :
  s_q s <> SStart ->
  match run k l s with OAgain _ s' | ODone _ s' | OInval s' => s_ls s' = s_ls s end.
Proof.
  revert k s. induction l as [|c l IH]; intros k s H; simpl; [reflexivity|].
  pose proof (step_ls k s c H) as E.
  destruct (step k s c) as [s'|s'|s'] eqn:S; auto.
  specialize (IH (k + 1) s' (step_not_start _ _ _ _ S)).
  destruct (run (k + 1) l s'); congruence.
Qed.

Lemma finish_rc o : r_rc (finish o) = NGX_AGAIN \/ r_rc (finish o) = NGX_OK \/ r_rc (finish o) = NGX_ERROR.
Proof. destruct o; simpl; auto. Qed.

(** A call that starts in [sw_start] at [b->pos = pos] with at least one
    byte to read returns (NGX_AGAIN, NGX_OK or NGX_ERROR) with
    [status->line_start = buf + pos]: the byte at [pos] is the first byte
    of the line, and no later state writes the field. *)
Theorem parse_line_start bs pos s0 :
  0 <= pos < Z.of_nat (length bs) -> s_q s0 = SStart ->
  let r := parse bs pos s0 in
  (r_rc r = NGX_AGAIN \/ r_rc r = NGX_OK \/ r_rc r = NGX_ERROR) /\
  r_line_start r = Some pos.
Proof.
  intros H Q r. subst r. split; [apply finish_rc|]. unfold parse.
  destruct (skipn (Z.to_nat pos) bs) as [|c l] eqn:E.
  { apply (f_equal (@length Z)) in E. rewrite length_skipn in E. simpl in E. lia. }
  cbn [run]. unfold step at 1. rewrite Q.
  destruct (c =? 72); [|reflexivity].
  match goal with |- context [run (pos + 1) l ?s'] =>
    pose proof (run_ls (pos + 1) l s' ltac:(discriminate)) as R end.
  destruct (run (pos + 1) l _); exact R.
Qed.

(** The same for the line fed in pieces (any number, any sizes) from
    [sw_start] at [pos]: as soon as the buffer holds a byte at [pos],
    [status->line_start] is [pos], whatever the call returns.  [feed] of a
    prefix of the chunks is the result of the call on that prefix, so this
    holds for every call of the feed that has a byte to read. *)
Theorem feed_line_start chunks seen pos s :
  0 <= pos <= Z.of_nat (length seen) -> s_q s = SStart ->
  pos < Z.of_nat (length (seen ++ concat chunks)) ->
  r_line_start (feed seen pos s chunks) = Some pos.
Proof.
  intros H Q L. rewrite feed_concat by exact H.
  apply (parse_line_start _ _ _ (conj (proj1 H) L) Q).
Qed.

(** After a split: the NGX_AGAIN call saves [status->line_start = pos],
    and the call on the grown buffer, which starts at [b->pos = |l1|], also
    returns with [status->line_start = pos], whatever it returns.  On
    NGX_ERROR it leaves [b->pos] at [|l1|] ([split_error_differs]); a
    caller that sets [b->pos = status->line_start] is back at [pos] and
    reads [skipn pos (l1 ++ l2)], the input of the single call on the
    whole line. *)
Theorem split_error_line_start l1 l2 pos s0 k1 s1 :
  0 <= pos < Z.of_nat (length l1) -> s_q s0 = SStart ->
  run pos (skipn (Z.to_nat pos) l1) s0 = OAgain k1 s1 ->
  let second := parse (l1 ++ l2) (Z.of_nat (length l1)) s1 in
  s_ls s1 = Some pos /\ r_line_start second = Some pos /\
  (r_rc second = NGX_ERROR -> pos_after (Z.of_nat (length l1)) second = Z.of_nat (length l1)).
Proof.
  intros H Q E second.
  assert (W : second = parse (l1 ++ l2) pos s0).
  { subst second. rewrite (parse_concat l1 l2 pos s0) by lia. rewrite E. reflexivity. }
  split; [|split].
  - pose proof (parse_line_start l1 pos s0 H Q) as (_ & P).
    unfold parse in P. rewrite E in P. exact P.
  - rewrite W. apply parse_line_start; auto. rewrite length_app. lia.
  - intro R. rewrite W in R |- *.
    destruct (parse_pos (l1 ++ l2) pos s0 ltac:(rewrite length_app; lia)) as (_ & _ & _ & P).
    specialize (P R). unfold pos_after. rewrite <- W in P |- *. rewrite (proj1 P). reflexivity.
Qed.

(** ** Sanity checks *)

From Stdlib Require Import String Ascii.
Definition str (s : string) : list Z :=
  map (fun c => Z.of_N (N_of_ascii c)) (list_ascii_of_string s).
Definition CRLF : string := String (ascii_of_nat 13) (String (ascii_of_nat 10) EmptyString).
Definition LFs : string := String (ascii_of_nat 10) EmptyString.
Definition NULs : string := String (ascii_of_nat 0) EmptyString.
Local Open Scope string_scope.

(** A first call: [r->state = 0], [*status] zeroed, [r->http_major] and
    [r->http_minor] still those of the client's request line (1.1). *)
Definition z0 : st := St SStart 1 1 0 0 None None None.
Definition ex (s : string) : result := parse (str s) 0 z0.

(** ["200"] is at offsets 9..11, the CR at 15: the caller's status line is
    ["200 OK"]. *)
Example ex_ok : ex ("HTTP/1.1 200 OK" ++ CRLF ++ "Server: x") =
  Result NGX_OK (Some 17) (Some 0) (St SStart 1 1 200 3 (Some 9) (Some 15) (Some 0)) (Some 1001).
Proof. reflexivity. Qed.

(** A bare LF ends the line; [status->end] is then the LF itself. *)
Example ex_lf : ex ("HTTP/1.0 404 Not Found" ++ LFs) =
  Result NGX_OK (Some 23) (Some 0) (St SStart 1 0 404 3 (Some 9) (Some 22) (Some 0)) (Some 1000).
Proof. reflexivity. Qed.

(** No reason phrase and no space after the code. *)
Example ex_no_reason : ex ("HTTP/1.1 204" ++ CRLF) =
  Result NGX_OK (Some 14) (Some 0) (St SStart 1 1 204 3 (Some 9) (Some 12) (Some 0)) (Some 1001).
Proof. reflexivity. Qed.

(** IIS sub-status: the code is 403, [".1 Forbidden"] is reason phrase. *)
Example ex_iis : r_code (ex ("HTTP/1.1 403.1 Forbidden" ++ CRLF)) = 403.
Proof. reflexivity. Qed.

(** *** Accepted beyond RFC 9112 ([status-line = HTTP-version SP status-code SP [reason-phrase]],
    [HTTP-version = "HTTP/" DIGIT "." DIGIT], [status-code = 3DIGIT]) *)

(** Spaces between the digits of the code are skipped, but [status->start]
    is always two bytes before the third digit: the code is 200 and the
    status line the caller copies is ["0 0 OK"] (offsets 11..17). *)
Example ex_spaced_code : ex ("HTTP/1.1 2 0 0 OK" ++ CRLF) =
  Result NGX_OK (Some 19) (Some 0) (St SStart 1 1 200 3 (Some 11) (Some 17) (Some 0)) (Some 1001).
Proof. reflexivity. Qed.

(** With two spaces before the last digit the copied line starts with them. *)
Example ex_spaced_code2 : ex ("HTTP/1.1 50  3 x" ++ CRLF) =
  Result NGX_OK (Some 18) (Some 0) (St SStart 1 1 503 3 (Some 11) (Some 16) (Some 0)) (Some 1001).
Proof. reflexivity. Qed.

(** Any number of spaces before the code. *)
Example ex_spaces : r_code (ex ("HTTP/1.1     200 OK" ++ CRLF)) = 200.
Proof. reflexivity. Qed.

(** Every three-digit code is accepted, 000 and 999 included; a fourth
    digit is an error. *)
Example ex_000 : (r_rc (ex ("HTTP/1.1 000 x" ++ CRLF)), r_code (ex ("HTTP/1.1 000 x" ++ CRLF))) = (NGX_OK, 0).
Proof. reflexivity. Qed.
Example ex_999 : (r_rc (ex ("HTTP/1.1 999" ++ LFs)), r_code (ex ("HTTP/1.1 999" ++ LFs))) = (NGX_OK, 999).
Proof. reflexivity. Qed.
Example ex_0200 : r_rc (ex ("HTTP/1.1 0200 OK" ++ CRLF)) = NGX_ERROR.
Proof. reflexivity. Qed.
Example ex_20 : r_rc (ex ("HTTP/1.1 20 OK" ++ CRLF)) = NGX_ERROR.
Proof. reflexivity. Qed.

(** Version numbers have one to three digits each (the major one does not
    start with 0); [http_version] is [major * 1000 + minor]. *)
Example ex_ver_max : r_version (ex ("HTTP/999.999 200 OK" ++ CRLF)) = Some 999999.
Proof. reflexivity. Qed.
Example ex_ver_101 : r_version (ex ("HTTP/1.01 200 OK" ++ CRLF)) = Some 1001.
Proof. reflexivity. Qed.
Example ex_ver_20 : r_version (ex ("HTTP/2.0 200 OK" ++ CRLF)) = Some 2000.
Proof. reflexivity. Qed.
(** [1.999] is 1999, below [NGX_HTTP_VERSION_20 = 2000] but not a version. *)
Example ex_ver_1999 : r_version (ex ("HTTP/1.999 200 OK" ++ CRLF)) = Some 1999.
Proof. reflexivity. Qed.
Example ex_ver_4digits : r_rc (ex ("HTTP/1.1000 200 OK" ++ CRLF)) = NGX_ERROR.
Proof. reflexivity. Qed.
Example ex_ver_major4 : r_rc (ex ("HTTP/1000.1 200 OK" ++ CRLF)) = NGX_ERROR.
Proof. reflexivity. Qed.
Example ex_ver_09 : r_rc (ex ("HTTP/0.9 200 OK" ++ CRLF)) = NGX_ERROR.
Proof. reflexivity. Qed.

(** The reason phrase is any bytes up to CR LF or LF, NUL included; a CR
    that is not followed by LF is an error. *)
Example ex_nul : r_rc (ex ("HTTP/1.1 200 O" ++ NULs ++ "K" ++ CRLF)) = NGX_OK.
Proof. reflexivity. Qed.
Example ex_cr : r_rc (ex ("HTTP/1.1 200 O" ++ String (ascii_of_nat 13) "K" ++ CRLF)) = NGX_ERROR.
Proof. reflexivity. Qed.
Example ex_tab : r_rc (ex ("HTTP/1.1 200" ++ String (ascii_of_nat 9) "OK" ++ CRLF)) = NGX_ERROR.
Proof. reflexivity. Qed.

(** *** Resumption *)

(** The buffer ends inside the code: 11 bytes consumed, state [sw_status]
    saved, two digits counted. *)
Example ex_again : ex "HTTP/1.1 20" =
  Result NGX_AGAIN (Some 11) (Some 9) (St SStatus 1 1 20 2 None None (Some 0)) None.
Proof. reflexivity. Qed.

(** The next call, on the grown buffer, gives the result of [ex_ok]. *)
Example ex_resume :
  parse (str ("HTTP/1.1 200 OK" ++ CRLF ++ "Server: x")) 11 (St SStatus 1 1 20 2 None None (Some 0)) =
  ex ("HTTP/1.1 200 OK" ++ CRLF ++ "Server: x").
Proof. reflexivity. Qed.

(** One byte at a time. *)
Example ex_feed :
  feed [] 0 z0 (map (fun c => [c]) (str ("HTTP/1.1 200 OK" ++ CRLF))) =
  Result NGX_OK (Some 17) (Some 0) (St SStart 1 1 200 3 (Some 9) (Some 15) (Some 0)) (Some 1001).
Proof. reflexivity. Qed.

(** NGX_ERROR after NGX_AGAIN (the case of CVE-2026-42946): the second call
    writes neither [b->pos] nor [r->state], so the caller still sees
    [b->pos] at offset 11 and [r->state = 9]; [status->code = 20] and
    [status->count = 2] stay behind, and so do the upstream's version
    numbers in [r->http_major] / [r->http_minor]. *)
Example ex_error_after_again :
  let r := parse (str "HTTP/2.0 20X") 11 (St SStatus 2 0 20 2 None None (Some 0)) in
  r = Result NGX_ERROR None None (St SStatus 2 0 20 2 None None (Some 0)) None /\
  pos_after 11 r = 11 /\ state_after SStatus r = 9.
Proof. repeat split. Qed.

(** The scgi / uwsgi fallback to headers without a status line (nginx
    1.31.0 and later): ["HTT"] gives NGX_AGAIN with [b->pos] at 3, ["P-X"]
    then NGX_ERROR; [b->pos] is still 3 but [status->line_start] is 0, the
    first byte of the line, where the caller restarts. *)
Example ex_line_start_fallback :
  let r := feed [] 0 z0 [str "HTT"; str "P-X: v"] in
  (r_rc r, pos_after 3 r, r_line_start r) = (NGX_ERROR, 3, Some 0).
Proof. reflexivity. Qed.

(** An error after the CR has already stored [status->end]. *)
Example ex_error_end : r_end (ex ("HTTP/1.1 200 OK" ++ String (ascii_of_nat 13) "X")) = Some 15.
Proof. reflexivity. Qed.

(** *** Why the callers reset [*status] before a new status line *)

(** With [status->count = 3] left from an earlier line, the count never
    equals 3 again and a correct line is rejected. *)
Example ex_stale_count :
  r_rc (parse (str ("HTTP/1.1 200 OK" ++ CRLF)) 0 (St SStart 1 1 0 3 None None None)) = NGX_ERROR.
Proof. reflexivity. Qed.

(** With [status->code] left (and only the count reset) the code has six
    digits.  [$upstream_status] and the HTTP/2 and HTTP/3 [:status] have
    room for three. *)
Example ex_stale_code :
  r_code (parse (str ("HTTP/1.1 404 x" ++ CRLF)) 0 (St SStart 1 1 200 0 None None None)) = 200404.
Proof. reflexivity. Qed.

(** With [status->end] left non-NULL, the line that ends in a bare LF keeps
    the old value: here [end = 5 < start = 9]. *)
Example ex_stale_end :
  let r := parse (str ("HTTP/1.1 200 OK" ++ LFs)) 0 (St SStart 1 1 0 0 None (Some 5) None) in
  (r_rc r, r_start r, r_end r) = (NGX_OK, Some 9, Some 5).
Proof. reflexivity. Qed.

(** Why [min_pos] is needed: resumed in [sw_status] with two digits counted
    on a buffer that does not hold them, [status->start = p - 2] is two
    bytes before the buffer. *)
Example ex_before_buffer :
  r_start (parse (str ("0" ++ LFs)) 0 (St SStatus 1 1 20 2 None None None)) = Some (-2).
Proof. reflexivity. Qed.

(** *** Spaces inside the code, in general *)

Local Close Scope string_scope.

Definition sp (n : nat) : list Z := repeat 32 n.

Lemma run_sp n k l s :
  s_q s = SStatus -> run k (sp n ++ l) s = run (k + Z.of_nat n) l s.
Proof.
  intro Q. unfold sp. revert k. induction n as [|n IH]; intro k.
  - simpl. rewrite Z.add_0_r. reflexivity.
  - cbn [repeat app run]. unfold step. rewrite Q. change (32 =? 32) with true. cbv iota.
    rewrite IH. f_equal. lia.
Qed.

Lemma run_digit k d l mj mn cd cnt sta en ls :
  0 <= d <= 9 ->
  run k ((48 + d) :: l) (St SStatus mj mn cd cnt sta en ls) =
  if (cnt + 1) mod M64 =? 3
  then run (k + 1) l (St SSpaceAfter mj mn ((cd * 10 + d) mod M64) ((cnt + 1) mod M64) (Some (k - 2)) en ls)
  else run (k + 1) l (St SStatus mj mn ((cd * 10 + d) mod M64) ((cnt + 1) mod M64) sta en ls).
Proof.
  intro H. cbn [run]. unfold step, is_digit.
  cbn [s_q s_major s_minor s_code s_count s_start s_end s_ls].
  destruct (Z.eqb_spec (48 + d) 32); [lia|].
  destruct (Z.leb_spec 48 (48 + d)); [|lia]. destruct (Z.leb_spec (48 + d) 57); [|lia].
  cbn [andb negb]. replace (48 + d - 48) with d by lia.
  destruct ((cnt + 1) mod M64 =? 3); reflexivity.
Qed.

(** Any digits [a b c] with any number of spaces before each of them: the
    code is [abc], and [status->start] is two bytes before the third digit
    whatever is there.  It is the first digit only if [n2 = n3 = 0]. *)
Theorem spaced_code a b c n1 n2 n3 :
  0 <= a <= 9 -> 0 <= b <= 9 -> 0 <= c <= 9 ->
  let p3 := 9 + Z.of_nat n1 + 1 + Z.of_nat n2 + 1 + Z.of_nat n3 in
  parse (str "HTTP/1.1 "%string ++ sp n1 ++ [48 + a] ++ sp n2 ++ [48 + b] ++ sp n3 ++ [48 + c] ++ [10]) 0 z0 =
  Result NGX_OK (Some (p3 + 2)) (Some 0)
    (St SStart 1 1 (100 * a + 10 * b + c) 3 (Some (p3 - 2)) (Some (p3 + 1)) (Some 0)) (Some 1001).
Proof.
  intros Ha Hb Hc p3. unfold parse. change (Z.to_nat 0) with 0%nat. cbn [skipn].
  rewrite run_app.
  change (run 0 (str "HTTP/1.1 "%string) z0) with (OAgain 9 (St SStatus 1 1 0 0 None None (Some 0))).
  cbv iota beta.
  rewrite run_sp by reflexivity. cbn [app].
  rewrite run_digit by lia.
  change ((0 + 1) mod M64 =? 3) with false. cbv iota.
  rewrite run_sp by reflexivity. cbn [app].
  rewrite run_digit by lia.
  change (((0 + 1) mod M64 + 1) mod M64 =? 3) with false. cbv iota.
  rewrite run_sp by reflexivity. cbn [app].
  rewrite run_digit by lia.
  change ((((0 + 1) mod M64 + 1) mod M64 + 1) mod M64 =? 3) with true. cbv iota.
  change ((((0 + 1) mod M64 + 1) mod M64 + 1) mod M64) with 3.
  cbn [run]. unfold step. cbn [s_q s_major s_minor s_code s_count s_start s_end s_ls].
  change ((10 =? 32) || (10 =? 46)) with false. change (10 =? 13) with false.
  change (10 =? 10) with true. cbv iota.
  cbn [finish s_major s_minor s_code s_count s_start s_end].
  assert (Ecode : (((0 * 10 + a) mod M64 * 10 + b) mod M64 * 10 + c) mod M64 = 100 * a + 10 * b + c).
  { unfold M64. rewrite (Z.mod_small (0 * 10 + a)) by lia.
    rewrite (Z.mod_small ((0 * 10 + a) * 10 + b)) by lia. rewrite Z.mod_small by lia. lia. }
  rewrite Ecode. subst p3.
  repeat (f_equal; try lia).
Qed.

(** ** [status->start] is write-only *)

(** The function never reads [status->start].  [Verif_status_line.v] states
    the C contract for an arbitrary value of the field at entry, which is
    [None] in the model.  In the runs above the field holds what an earlier
    call stored.  [parse_start_indep] connects the two: the value at entry
    changes nothing but the field itself, and only when the call does not
    write it. *)
Definition with_start (a : option Z) (s : st) : st :=
  St (s_q s) (s_major s) (s_minor s) (s_code s) (s_count s) a (s_end s) (s_ls s).
Definition keep_start (a0 a : option Z) : option Z :=
  match a with Some x => Some x | None => a0 end.
(** [s1] is [s2] with [a0] where [s2] has no start. *)
Definition same_but_start (a0 : option Z) (s1 s2 : st) : Prop :=
  s1 = with_start (keep_start a0 (s_start s2)) s2.

Lemma step_start a0 k s1 s2 c :
  same_but_start a0 s1 s2 ->
  match step k s1 c, step k s2 c with
  | RCont t1, RCont t2 | RDone t1, RDone t2 | RInval t1, RInval t2 => same_but_start a0 t1 t2
  | _, _ => False
  end.
Proof.
  unfold same_but_start. intros ->. destruct s2 as [q mj mn cd cnt sta en ls].
  unfold step, with_start, setq. cbn [s_q s_major s_minor s_code s_count s_start s_end s_ls].
  destruct q; cbn [s_q s_major s_minor s_code s_count s_start s_end s_ls];
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
  reflexivity.
Qed.

Lemma run_start a0 l k s1 s2 :
  same_but_start a0 s1 s2 ->
  match run k l s1, run k l s2 with
  | OAgain k1 t1, OAgain k2 t2 | ODone k1 t1, ODone k2 t2 => k1 = k2 /\ same_but_start a0 t1 t2
  | OInval t1, OInval t2 => same_but_start a0 t1 t2
  | _, _ => False
  end.
Proof.
  revert k s1 s2. induction l as [|c l IH]; intros k s1 s2 H; simpl; [auto|].
  pose proof (step_start a0 k s1 s2 c H) as HS.
  destruct (step k s1 c) as [t1|t1|t1], (step k s2 c) as [t2|t2|t2]; try contradiction.
  - apply IH. exact HS.
  - split; [reflexivity | exact HS].
  - exact HS.
Qed.

Theorem parse_start_indep bs pos s a0 :
  let r0 := parse bs pos (with_start None s) in
  let r := parse bs pos (with_start a0 s) in
  r_rc r = r_rc r0 /\ r_pos r = r_pos r0 /\ r_state r = r_state r0 /\
  r_version r = r_version r0 /\
  r_st r = with_start (keep_start a0 (r_start r0)) (r_st r0).
Proof.
  unfold parse, r_start.
  assert (H : same_but_start a0 (with_start a0 s) (with_start None s)) by reflexivity.
  pose proof (run_start a0 (skipn (Z.to_nat pos) bs) pos _ _ H) as R.
  destruct (run pos (skipn (Z.to_nat pos) bs) (with_start a0 s)) as [k1 t1|k1 t1|t1],
           (run pos (skipn (Z.to_nat pos) bs) (with_start None s)) as [k2 t2|k2 t2|t2];
    try contradiction; simpl.
  - destruct R as [-> ->]. repeat split.
  - destruct R as [-> ->]. repeat split.
  - rewrite R. repeat split.
Qed.

(** ** [status->line_start] is write-only *)

(** [status->line_start] is write-only too: its value at entry ([None] in
    the model, anything in [Verif_status_line.v]) changes nothing but the
    field itself, and only when the call does not write it. *)
Definition with_ls (a : option Z) (s : st) : st :=
  St (s_q s) (s_major s) (s_minor s) (s_code s) (s_count s) (s_start s) (s_end s) a.
Definition same_but_ls (a0 : option Z) (s1 s2 : st) : Prop :=
  s1 = with_ls (keep_start a0 (s_ls s2)) s2.

Lemma step_ls_indep a0 k s1 s2 c :
  same_but_ls a0 s1 s2 ->
  match step k s1 c, step k s2 c with
  | RCont t1, RCont t2 | RDone t1, RDone t2 | RInval t1, RInval t2 => same_but_ls a0 t1 t2
  | _, _ => False
  end.
Proof.
  unfold same_but_ls. intros ->. destruct s2 as [q mj mn cd cnt sta en ls].
  unfold step, with_ls, setq. cbn [s_q s_major s_minor s_code s_count s_start s_end s_ls].
  destruct q; cbn [s_q s_major s_minor s_code s_count s_start s_end s_ls];
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
  reflexivity.
Qed.

Lemma run_ls_indep a0 l k s1 s2 :
  same_but_ls a0 s1 s2 ->
  match run k l s1, run k l s2 with
  | OAgain k1 t1, OAgain k2 t2 | ODone k1 t1, ODone k2 t2 => k1 = k2 /\ same_but_ls a0 t1 t2
  | OInval t1, OInval t2 => same_but_ls a0 t1 t2
  | _, _ => False
  end.
Proof.
  revert k s1 s2. induction l as [|c l IH]; intros k s1 s2 H; simpl; [auto|].
  pose proof (step_ls_indep a0 k s1 s2 c H) as HS.
  destruct (step k s1 c) as [t1|t1|t1], (step k s2 c) as [t2|t2|t2]; try contradiction.
  - apply IH. exact HS.
  - split; [reflexivity | exact HS].
  - exact HS.
Qed.

Theorem parse_line_start_indep bs pos s a0 :
  let r0 := parse bs pos (with_ls None s) in
  let r := parse bs pos (with_ls a0 s) in
  r_rc r = r_rc r0 /\ r_pos r = r_pos r0 /\ r_state r = r_state r0 /\
  r_version r = r_version r0 /\
  r_st r = with_ls (keep_start a0 (r_line_start r0)) (r_st r0).
Proof.
  unfold parse, r_line_start.
  assert (H : same_but_ls a0 (with_ls a0 s) (with_ls None s)) by reflexivity.
  pose proof (run_ls_indep a0 (skipn (Z.to_nat pos) bs) pos _ _ H) as R.
  destruct (run pos (skipn (Z.to_nat pos) bs) (with_ls a0 s)) as [k1 t1|k1 t1|t1],
           (run pos (skipn (Z.to_nat pos) bs) (with_ls None s)) as [k2 t2|k2 t2|t2];
    try contradiction; simpl.
  - destruct R as [-> ->]. repeat split.
  - destruct R as [-> ->]. repeat split.
  - rewrite R. repeat split.
Qed.
