(** * ngx_http_parse_chunked: a model of the C code

    Independent of C, CompCert and VST.  Bytes are their unsigned values
    (a [Z] in [0,255]).

    C contract (nginx-1.30.6, src/http/ngx_http_parse.c):
      ngx_int_t ngx_http_parse_chunked(ngx_http_request_t *r, ngx_buf_t *b,
                                       ngx_http_chunked_t *ctx,
                                       ngx_uint_t keep_trailers);
    Parses the framing of a chunked body in [b->pos .. b->last), resuming
    from [ctx->state] and [ctx->size].  It does not consume chunk data: it
    returns
      NGX_OK (0)      at the first data byte of a chunk; [ctx->size] is the
                      number of data bytes left in it, [b->pos] points at it;
      NGX_DONE (-4)   after the last CRLF (or, with [keep_trailers], after
                      the CRLF of the last chunk line); [b->pos] is past it;
      NGX_AGAIN (-2)  the buffer ended; state saved in [*ctx];
      NGX_ERROR (-1)  malformed.
    On NGX_OK and NGX_AGAIN [ctx->length] is the number of bytes the rest of
    the body needs at least.  The caller consumes data bytes and lowers
    [ctx->size] by their number.

    [run] mirrors the C state machine one byte at a time.
    [Verif_chunked.v] proves the C code computes exactly [chunked].

    Results:
    - [chunked_size_ok]: [0 <= ctx->size <= NGX_MAX_OFF_T_VALUE] after
      every call that started with it (the bug of CVE-2013-2028 was a
      negative size).
    - [chunked_length_ok]: on NGX_OK and NGX_AGAIN,
      [1 <= ctx->length <= NGX_MAX_OFF_T_VALUE]; on NGX_OK, [ctx->size > 0].
    - [chunked_inv]: the invariant [wf] on [(state, size)] is kept. *)

From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
Open Scope Z_scope.

Definition NGX_OK : Z := 0.
Definition NGX_ERROR : Z := -1.
Definition NGX_AGAIN : Z := -2.
Definition NGX_DONE : Z := -4.
Definition MAXOFF : Z := 9223372036854775807.

Inductive cst :=
  | CStart | CSize | CExt | CExtAlmost | CData | CAfter | CAfterAlmost
  | CLastExt | CLastExtAlmost | CTrailer | CTrailerAlmost | CTHeader | CTHeaderAlmost.

(** The C enum values of [state]. *)
Definition cst_code (q : cst) : Z :=
  match q with
  | CStart => 0 | CSize => 1 | CExt => 2 | CExtAlmost => 3 | CData => 4
  | CAfter => 5 | CAfterAlmost => 6 | CLastExt => 7 | CLastExtAlmost => 8
  | CTrailer => 9 | CTrailerAlmost => 10 | CTHeader => 11 | CTHeaderAlmost => 12
  end.

Definition is_digit (c : Z) : bool := (48 <=? c) && (c <=? 57).
(** [c = (u_char) (ch | 0x20); c >= 'a' && c <= 'f'] *)
Definition is_hexl (c : Z) : bool := (97 <=? Z.lor c 32) && (Z.lor c 32 <=? 102).
(** [';'], [' '], [HT] *)
Definition is_ext (c : Z) : bool := (c =? 59) || (c =? 32) || (c =? 9).

(** Result of one iteration: continue with [(state, ctx->size)], leave the
    loop at a data byte, [goto done], or [return NGX_ERROR]. *)
Inductive res := RCont (q : cst) (sz : Z) | RData | RDone | RInval.

(** One iteration of the [for] loop on byte [c].  [kt]: [keep_trailers != 0]. *)
Definition step (kt : bool) (q : cst) (sz c : Z) : res :=
  match q with
  | CStart =>
      if is_digit c then RCont CSize (c - 48)
      else if is_hexl c then RCont CSize (Z.lor c 32 - 87)
      else RInval
  | CSize =>
      if sz >? MAXOFF / 16 then RInval
      else if is_digit c then RCont CSize (sz * 16 + (c - 48))
      else if is_hexl c then RCont CSize (sz * 16 + (Z.lor c 32 - 87))
      else if sz =? 0 then
        (if c =? 13 then RCont CLastExtAlmost sz
         else if is_ext c then RCont CLastExt sz else RInval)
      else
        (if c =? 13 then RCont CExtAlmost sz
         else if is_ext c then RCont CExt sz else RInval)
  | CExt => if c =? 13 then RCont CExtAlmost sz else if c =? 10 then RInval else RCont CExt sz
  | CExtAlmost => if c =? 10 then RCont CData sz else RInval
  | CData => RData
  | CAfter => if c =? 13 then RCont CAfterAlmost sz else RInval
  | CAfterAlmost => if c =? 10 then RCont CStart sz else RInval
  | CLastExt =>
      if c =? 13 then RCont CLastExtAlmost sz else if c =? 10 then RInval else RCont CLastExt sz
  | CLastExtAlmost =>
      if c =? 10 then (if kt then RDone else RCont CTrailer sz) else RInval
  | CTrailer =>
      if c =? 13 then RCont CTrailerAlmost sz else if c =? 10 then RInval else RCont CTHeader sz
  | CTrailerAlmost => if c =? 10 then RDone else RInval
  | CTHeader =>
      if c =? 13 then RCont CTHeaderAlmost sz else if c =? 10 then RInval else RCont CTHeader sz
  | CTHeaderAlmost => if c =? 10 then RCont CTrailer sz else RInval
  end.

(** How the loop ends.  [OEnd rc k q sz]: at offset [k] (the end of the
    buffer, or a data byte) with [rc], state [q] and [ctx->size = sz];
    [ODone k sz]: the LF at [k] ended the body; [OInval sz]: malformed. *)
Inductive out := OEnd (rc k : Z) (q : cst) (sz : Z) | ODone (k sz : Z) | OInval (sz : Z).

Fixpoint run (kt : bool) (k : Z) (l : list Z) (q : cst) (sz : Z) : out :=
  match l with
  | [] => OEnd NGX_AGAIN k q sz
  | c :: l' =>
      match step kt q sz c with
      | RCont q' sz' => run kt (k + 1) l' q' sz'
      | RData => OEnd NGX_OK k q sz
      | RDone => ODone k sz
      | RInval => OInval sz
      end
  end.

(** [ctx->length] after the loop. *)
Definition clen (q : cst) (sz : Z) : Z :=
  match q with
  | CStart => 5
  | CSize => 2 + (if sz =? 0 then 2 else sz + 7)
  | CExt => 2 + sz + 7
  | CExtAlmost => 1 + sz + 7
  | CData => sz + 7
  | CAfter => 7
  | CAfterAlmost => 6
  | CLastExt => 4
  | CLastExtAlmost => 3
  | CTrailer => 2
  | CTrailerAlmost => 1
  | CTHeader => 4
  | CTHeaderAlmost => 3
  end.

(** What a call leaves behind.  [None]: the field keeps its value. *)
Record result := Result {
  r_rc : Z;
  r_state : option Z;      (* ctx->state *)
  r_size : Z;              (* ctx->size *)
  r_length : option Z;     (* ctx->length *)
  r_pos : option Z         (* b->pos, as an offset *)
}.

Definition finish (o : out) : result :=
  match o with
  | OEnd rc k q sz =>
      if sz >? MAXOFF - 9 then Result NGX_ERROR (Some (cst_code q)) sz None (Some k)
      else Result rc (Some (cst_code q)) sz (Some (clen q sz)) (Some k)
  | ODone k sz => Result NGX_DONE (Some 0) sz None (Some (k + 1))
  | OInval sz => Result NGX_ERROR None sz None None
  end.

(** [if (state == sw_chunk_data && ctx->size == 0) state = sw_after_data;] *)
Definition adjust (q : cst) (sz : Z) : cst :=
  match q with CData => if sz =? 0 then CAfter else CData | _ => q end.

(** The call on buffer [s] with [b->pos] at offset [pos], saved state [q0],
    [ctx->size = sz0]. *)
Definition chunked (kt : bool) (s : list Z) (pos : Z) (q0 : cst) (sz0 : Z) : result :=
  finish (run kt pos (skipn (Z.to_nat pos) s) (adjust q0 sz0) sz0).

(** ** Properties *)

Definition bytes_ok (l : list Z) : Prop := Forall (fun c => 0 <= c <= 255) l.

Lemma lor32_range c : 0 <= c <= 255 -> 0 <= Z.lor c 32 <= 255.
Proof.
  intro H. split; [apply Z.lor_nonneg; lia|].
  assert (E : forallb (fun c => Z.lor c 32 <=? 255) (map Z.of_nat (seq 0 256)) = true)
    by reflexivity.
  rewrite forallb_forall in E. apply Z.leb_le, E.
  replace c with (Z.of_nat (Z.to_nat c)) by lia. apply in_map, in_seq. lia.
Qed.

Lemma hexl_val c : 0 <= c <= 255 -> is_hexl c = true -> 10 <= Z.lor c 32 - 87 <= 15.
Proof. unfold is_hexl. intros _ H. apply andb_true_iff in H as [H1 H2]. lia. Qed.

(** The invariant on [(state, ctx->size)]: the size is a valid [off_t] and
    not negative, and a chunk whose data is next is not empty. *)
Definition wf (q : cst) (sz : Z) : Prop :=
  0 <= sz <= MAXOFF /\ (q = CExt \/ q = CExtAlmost \/ q = CData -> 0 < sz).

Lemma step_wf kt q sz c q' sz' :
  0 <= c <= 255 -> wf q sz -> step kt q sz c = RCont q' sz' -> wf q' sz'.
Proof.
  intros Hc [Hs Hq] H. unfold wf.
  destruct q; simpl in H;
  repeat match type of H with context [if ?b then _ else _] =>
    let E := fresh "E" in destruct b eqn:E end;
  try discriminate; injection H as <- <-;
  repeat match goal with
  | E : is_digit _ = true |- _ => unfold is_digit in E; apply andb_true_iff in E as [? ?]
  | E : is_hexl _ = true |- _ => pose proof (hexl_val _ Hc E); clear E
  | E : (_ >? _) = false |- _ => rewrite Z.gtb_ltb, Z.ltb_ge in E
  | E : (_ =? _) = true |- _ => apply Z.eqb_eq in E
  | E : (_ =? _) = false |- _ => apply Z.eqb_neq in E
  | E : (_ <=? _) = true |- _ => apply Z.leb_le in E
  end;
  unfold MAXOFF in *; change (9223372036854775807 / 16) with 576460752303423487 in *;
  (split; [lia | intros [E'|[E'|E']]; try discriminate; try lia; auto]).
Qed.

Lemma run_wf kt k l q sz :
  bytes_ok l -> wf q sz ->
  match run kt k l q sz with
  | OEnd rc _ q' sz' => wf q' sz' /\ (rc = NGX_OK -> q' = CData) /\ (rc = NGX_OK \/ rc = NGX_AGAIN)
  | ODone _ sz' | OInval sz' => 0 <= sz' <= MAXOFF
  end.
Proof.
  revert k q sz. induction l as [|c l IH]; intros k q sz Hl Hw; simpl.
  - split; [auto | split; [discriminate | auto]].
  - inversion Hl as [|? ? Hc Hl']; subst.
    destruct (step kt q sz c) eqn:E.
    + apply IH; auto. eapply step_wf; eauto.
    + assert (q = CData) by (destruct q; simpl in E;
        repeat match type of E with context [if ?b then _ else _] => destruct b end;
        congruence).
      split; [auto | split; auto].
    + apply Hw.
    + apply Hw.
Qed.

Lemma adjust_wf q sz : wf q sz -> wf (adjust q sz) sz.
Proof.
  intros [Hs Hq]. split; [auto|]. destruct q; simpl; auto.
Qed.

Lemma bytes_ok_skipn n l : bytes_ok l -> bytes_ok (skipn n l).
Proof.
  unfold bytes_ok. intro H. rewrite Forall_forall in *. intros x Hx.
  apply H. rewrite <- (firstn_skipn n l). apply in_or_app. right. exact Hx.
Qed.

Lemma cst_code_inj q q' : cst_code q = cst_code q' -> q = q'.
Proof. destruct q, q'; simpl; congruence. Qed.

(** The invariant is kept: after a call that saves the state ([NGX_OK],
    [NGX_AGAIN]), [(ctx->state, ctx->size)] satisfies [wf]. *)
Theorem chunked_inv kt s pos q0 sz0 q rc :
  bytes_ok s -> wf q0 sz0 ->
  r_state (chunked kt s pos q0 sz0) = Some (cst_code q) ->
  r_rc (chunked kt s pos q0 sz0) = rc -> rc = NGX_OK \/ rc = NGX_AGAIN ->
  wf q (r_size (chunked kt s pos q0 sz0)).
Proof.
  intros Hs Hw Hq Hr Hrc. unfold chunked in *.
  pose proof (run_wf kt pos _ _ _ (bytes_ok_skipn (Z.to_nat pos) s Hs) (adjust_wf _ _ Hw)) as R.
  destruct (run _ _ _ _ _) as [rc' k q' sz'|k sz'|sz']; cbn [finish r_rc r_state r_size r_length r_pos] in *.
  - destruct (sz' >? MAXOFF - 9); cbn [r_rc r_state r_size r_length r_pos] in *; subst rc.
    + destruct Hrc; discriminate.
    + assert (q' = q) as -> by (apply cst_code_inj; congruence). apply R.
  - subst rc. destruct Hrc; discriminate.
  - discriminate.
Qed.

Theorem chunked_size_ok kt s pos q0 sz0 :
  bytes_ok s -> wf q0 sz0 -> 0 <= r_size (chunked kt s pos q0 sz0) <= MAXOFF.
Proof.
  intros Hs Hw. unfold chunked.
  pose proof (run_wf kt pos _ _ _ (bytes_ok_skipn (Z.to_nat pos) s Hs) (adjust_wf _ _ Hw)) as R.
  destruct (run _ _ _ _ _) as [rc' k q' sz'|k sz'|sz']; cbn [finish r_rc r_state r_size r_length r_pos] in *; auto.
  destruct (sz' >? MAXOFF - 9); cbn [r_size]; apply R.
Qed.

Theorem chunked_length_ok kt s pos q0 sz0 :
  bytes_ok s -> wf q0 sz0 ->
  let r := chunked kt s pos q0 sz0 in
  (r_rc r = NGX_OK \/ r_rc r = NGX_AGAIN) ->
  (exists len, r_length r = Some len /\ 1 <= len <= MAXOFF) /\
  (r_rc r = NGX_OK -> r_state r = Some (cst_code CData) /\ 0 < r_size r).
Proof.
  intros Hs Hw r Hrc. subst r. unfold chunked in *.
  pose proof (run_wf kt pos _ _ _ (bytes_ok_skipn (Z.to_nat pos) s Hs) (adjust_wf _ _ Hw)) as R.
  destruct (run _ _ _ _ _) as [rc' k q' sz'|k sz'|sz']; cbn [finish r_rc r_state r_size r_length r_pos] in *.
  - destruct (Z.gtb_spec sz' (MAXOFF - 9)); cbn [r_rc r_state r_size r_length r_pos] in *.
    + destruct Hrc; discriminate.
    + destruct R as [[Hs' Hq'] [Hok _]]. split.
      * eexists. split; [reflexivity|]. unfold MAXOFF in *.
        destruct q'; cbn [clen]; try lia. destruct (Z.eqb_spec sz' 0); lia.
      * intro E. subst rc'. rewrite Hok by reflexivity. split; auto.
  - destruct Hrc; discriminate.
  - destruct Hrc; discriminate.
Qed.

(** ** Sanity checks *)

From Stdlib Require Import String Ascii.
Definition str (s : string) : list Z :=
  map (fun c => Z.of_N (N_of_ascii c)) (list_ascii_of_string s).
Definition CRLF : string := String (ascii_of_nat 13) (String (ascii_of_nat 10) EmptyString).
Local Open Scope string_scope.

Definition ex (s : string) : result := chunked false (str s) 0 CStart 0.

(** ["1a;x=y" CRLF]: stops at the first data byte, 26 bytes in the chunk. *)
Example ex_chunk : ex ("1a;x=y" ++ CRLF ++ "abc") = Result NGX_OK (Some 4) 26 (Some 33) (Some 8).
Proof. reflexivity. Qed.

Example ex_last : ex ("0" ++ CRLF ++ CRLF) = Result NGX_DONE (Some 0) 0 None (Some 5).
Proof. reflexivity. Qed.

Example ex_trailer : ex ("0" ++ CRLF ++ "X: y" ++ CRLF ++ CRLF) = Result NGX_DONE (Some 0) 0 None (Some 11).
Proof. reflexivity. Qed.

Example ex_partial : ex "ff" = Result NGX_AGAIN (Some 1) 255 (Some 264) (Some 2).
Proof. reflexivity. Qed.

(** Data left over from the previous call. *)
Example ex_after : chunked false (str (CRLF ++ "0" ++ CRLF ++ CRLF)) 0 CData 0
                   = Result NGX_DONE (Some 0) 0 None (Some 7).
Proof. reflexivity. Qed.

Example ex_bad_lf : r_rc (ex ("1" ++ String (ascii_of_nat 10) "")) = NGX_ERROR.
Proof. reflexivity. Qed.

(** The check [ctx->size > NGX_MAX_OFF_T_VALUE / 16] runs before every
    byte in [sw_chunk_size], the CR after the last digit included, so the
    largest chunk size accepted is [NGX_MAX_OFF_T_VALUE / 16 = 2^59 - 1]
    (15 hex digits), and the check [ctx->size > NGX_MAX_OFF_T_VALUE - 9]
    after the loop does not fire on sizes parsed here. *)
Example ex_max : r_rc (ex ("7ffffffffffffff" ++ CRLF)) = NGX_AGAIN.
Proof. vm_compute. reflexivity. Qed.
Example ex_max1 : r_rc (ex ("800000000000000" ++ CRLF)) = NGX_ERROR.
Proof. vm_compute. reflexivity. Qed.
Example ex_16 : r_rc (ex ("7ffffffffffffff6" ++ CRLF)) = NGX_ERROR.
Proof. vm_compute. reflexivity. Qed.
Example ex_leading0 : r_rc (ex ("0000000000000000000001" ++ CRLF)) = NGX_AGAIN.
Proof. vm_compute. reflexivity. Qed.
