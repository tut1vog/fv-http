(** * ngx_http_process_request_line: the caller as a pure state machine

    No C here.  The loop of ngx_http_process_request_line, over the bytes
    the client sent: [c_w] is the stream received so far, the buffer
    [r->header_in] holds its suffix from [c_d], the line starts at [c_p0]
    in the buffer with [request_start] [c_x] there, [b->pos] is [c_pos] and
    the parser's fields are [c_m].  Four steps ([LStep]):

    - [LRead]: ngx_http_read_request_header appended bytes;
    - [LAgain]: ngx_http_parse_request_line returned NGX_AGAIN;
    - [LClear]: on a full buffer with [r->state = 0],
      ngx_http_alloc_large_header_buffer emptied it;
    - [LMove]: on a full buffer inside a line, it moved
      [request_start .. pos) to a new buffer and every pointer by
      [- request_start] ([SpecProcessLineMove.shift]).

    [Verif_process_line_proj] shows that the relation [Run] the VST proof
    gives for the C function is simulated by these steps.  Here:

    - [cbuf]: the buffer is the stream from offset [c_d] on (every byte the
      buffer ever dropped is before [c_d]);
    - [inv_step]: each step keeps [Reach] on the buffer ([reach_extend],
      [reach_again], [reach_crlf], [reach_move]) and [Blank] on the stream:
      what lies between the start of the request and the line's start in
      the buffer is bytes the parser skips (CR, LF);
    - [line_caller]: however the bytes were split into reads and however
      the buffer was emptied or moved, the call that does not return
      NGX_AGAIN returns what one call on the whole stream from the start of
      the request returns: the same code, the same version, and [b->pos]
      at the same byte of the stream.

    fv-http vendors this file (bridge/nginx/) and composes [line_caller]
    with its decision procedure. *)

From Stdlib Require Import ZArith List Bool Lia.
From NginxFV Require Import SpecRequestLine SpecProcessLine SpecProcessLineMove.
Import ListNotations.
Open Scope Z_scope.

(** ** The caller *)

(** The stream received so far; where the buffer starts in it; where the
    line starts in the buffer and [request_start]; [b->pos]; the parser
    state. *)
Record cfg := Cfg { c_w : list Z; c_d : Z; c_p0 : Z; c_x : pv; c_pos : Z; c_m : st }.

Definition cbuf (c : cfg) : list Z := skipn (Z.to_nat (c_d c)) (c_w c).

Inductive LStep : cfg -> cfg -> Prop :=
  (* ngx_http_read_request_header: bytes appended *)
  | LRead c more : LStep c (Cfg (c_w c ++ more) (c_d c) (c_p0 c) (c_x c) (c_pos c) (c_m c))
  (* ngx_http_parse_request_line returns NGX_AGAIN *)
  | LAgain c : r_rc (parse (cbuf c) (c_pos c) (c_m c)) = NGX_AGAIN ->
      LStep c (Cfg (c_w c) (c_d c) (c_p0 c) (c_x c) (blen (cbuf c)) (r_st (parse (cbuf c) (c_pos c) (c_m c))))
  (* ngx_http_alloc_large_header_buffer on a full buffer, r->state = 0: emptied *)
  | LClear c : c_pos c = blen (cbuf c) -> s_q (c_m c) = QStart ->
      LStep c (Cfg (c_w c) (c_d c + c_pos c) 0 (s_rs (c_m c)) 0 (c_m c))
  (* the same, inside a line: [request_start .. pos) moved, pointers shifted *)
  | LMove c a : c_pos c = blen (cbuf c) -> s_q (c_m c) <> QStart -> s_rs (c_m c) = PAt a ->
      LStep c (Cfg (c_w c) (c_d c + a) 0 PNull (c_pos c - a) (shift a (c_m c))).

Inductive LStar : cfg -> cfg -> Prop :=
  | LS0 c : LStar c c
  | LS1 c c' c'' : LStep c c' -> LStar c' c'' -> LStar c c''.

Lemma lstar_trans c c' c'' : LStar c c' -> LStar c' c'' -> LStar c c''.
Proof. intros H. induction H as [c|c c1 c2 S _ IH]; intros H2; [exact H2|]. exact (LS1 _ _ _ S (IH H2)). Qed.

(** Bytes the parser skips before the line, on the stream: from the start
    of the request [o] to the line's start [c_d + c_p0], one call from a
    new request stays in a new request. *)
Definition Blank (o : Z) (c : cfg) : Prop :=
  0 <= o <= c_d c + c_p0 c /\
  exists y, run (c_w c) o (seg (c_w c) o (c_d c + c_p0 c)) fresh = OAgain (c_d c + c_p0 c) (fresh_rs y).

Definition Inv (o : Z) (c : cfg) : Prop :=
  0 <= c_d c <= blen (c_w c) /\ Reach (cbuf c) (c_p0 c) (c_x c) (c_pos c) (c_m c) /\ Blank o c.

(** ** Lists *)

Lemma blen_app (l m : list Z) : blen (l ++ m) = blen l + blen m.
Proof. unfold blen. rewrite length_app. lia. Qed.

Lemma blen_skipn d (w : list Z) : 0 <= d <= blen w -> blen (skipn (Z.to_nat d) w) = blen w - d.
Proof. intros H. unfold blen in *. rewrite length_skipn. lia. Qed.

Lemma skipn_skipn_z d a (w : list Z) : 0 <= d -> 0 <= a ->
  skipn (Z.to_nat a) (skipn (Z.to_nat d) w) = skipn (Z.to_nat (d + a)) w.
Proof. intros. rewrite skipn_skipn. f_equal. lia. Qed.

Lemma seg_skipn d (w : list Z) i j : 0 <= d -> 0 <= i ->
  seg (skipn (Z.to_nat d) w) i j = seg w (d + i) (d + j).
Proof. intros. unfold seg. rewrite skipn_skipn_z by lia. f_equal. f_equal. lia. Qed.

Lemma seg_firstn bs i j k : i <= j <= k -> seg bs i j = firstn (Z.to_nat (j - i)) (seg bs i k).
Proof. intros H. unfold seg. rewrite firstn_firstn. f_equal. lia. Qed.

Lemma firstn_plus {A} n m (l : list A) : firstn (n + m) l = firstn n l ++ firstn m (skipn n l).
Proof. revert l. induction n as [|n IH]; intros [|a l]; cbn; try reflexivity; [destruct m; reflexivity|f_equal; apply IH]. Qed.

Lemma seg_split bs i j k : 0 <= i <= j -> j <= k -> seg bs i k = seg bs i j ++ seg bs j k.
Proof.
  intros H1 H2. unfold seg.
  replace (Z.to_nat (k - i)) with (Z.to_nat (j - i) + Z.to_nat (k - j))%nat by lia.
  rewrite firstn_plus, skipn_skipn. do 3 f_equal. lia.
Qed.

(** ** The parser under a shift of the buffer *)

Lemma shift_fresh_rs a y : shift a (fresh_rs y) = fresh_rs (pshift a y).
Proof. reflexivity. Qed.

Lemma j_fresh a y : J a (fresh_rs y).
Proof. intros Q. discriminate Q. Qed.

(** A run on the buffer from a new request is a run on the stream. *)
Lemma run_stream w d k l y : 0 <= d -> 0 <= k ->
  run (skipn (Z.to_nat d) w) k l (fresh_rs (pshift d y)) = shift_out d (run w (d + k) l (fresh_rs y)).
Proof.
  intros Hd Hk. rewrite <- shift_fresh_rs. replace k with (d + k - d) at 1 by lia.
  apply run_shift; [lia|apply j_fresh].
Qed.

Lemma finish_shift_rc a o : r_rc (finish (shift_out a o)) = r_rc (finish o).
Proof. destruct o; reflexivity. Qed.

Lemma finish_shift_pos a o : r_pos (finish (shift_out a o)) = option_map (fun k => k - a) (r_pos (finish o)).
Proof. destruct o; cbn; try reflexivity; f_equal; lia. Qed.

Lemma finish_shift_ver a o : r_version (finish (shift_out a o)) = r_version (finish o).
Proof. destruct o; reflexivity. Qed.

(** ** The steps keep the invariant *)

(** A buffer-level run that stays in a new request extends [Blank]. *)
Lemma blank_extend o w d p0 b x y :
  0 <= d -> 0 <= p0 <= b -> d + b <= blen w -> 0 <= o <= d + p0 ->
  run w o (seg w o (d + p0)) fresh = OAgain (d + p0) (fresh_rs y) ->
  (exists y', run (skipn (Z.to_nat d) w) p0 (seg (skipn (Z.to_nat d) w) p0 b) (fresh_rs x) = OAgain b (fresh_rs y')) ->
  exists y'', run w o (seg w o (d + b)) fresh = OAgain (d + b) (fresh_rs y'').
Proof.
  intros Hd Hp Hb Ho E0 (y' & E1).
  rewrite (seg_split w o (d + p0) (d + b)) by lia. rewrite run_app, E0.
  rewrite seg_skipn in E1 by lia.
  destruct (seg w (d + p0) (d + b)) as [|c l] eqn:Es.
  - cbn in E1 |- *. injection E1 as Eb _. exists y. f_equal. lia.
  - rewrite (run_start_any _ _ _ x (pshift d y)) in E1 by discriminate.
    rewrite run_stream in E1 by lia.
    destruct (run w (d + p0) (c :: l) (fresh_rs y)) as [k' s'|k' s'|rc s'] eqn:E2; cbn in E1; try discriminate.
    assert (Q : s_q s' = QStart)
      by (apply (f_equal (fun o => match o with OAgain _ s => s_q s | _ => QMethod end)) in E1; exact E1).
    assert (Ek : k' - d = b)
      by (apply (f_equal (fun o => match o with OAgain k _ => k | _ => 0 end)) in E1; exact E1).
    destruct (run_start_stays _ _ _ _ _ _ E2 Q) as (y2 & -> & _).
    exists y2. f_equal. lia.
Qed.

Lemma reach_bound bs p0 x pos m : Reach bs p0 x pos m -> 0 <= p0 <= pos /\ pos <= blen bs.
Proof. intros (H1 & H2 & _). lia. Qed.

Theorem inv_step o c c' : Inv o c -> LStep c c' -> Inv o c'.
Proof.
  intros (Hd & R & Ho & y & B) St.
  pose proof (reach_bound _ _ _ _ _ R) as (Hp & Hpb).
  assert (Lb : blen (cbuf c) = blen (c_w c) - c_d c) by (apply blen_skipn; lia).
  destruct St as [c more|c A|c Pf Q|c a Pf Q Ha]; unfold Inv, Blank; cbn [c_w c_d c_p0 c_x c_pos c_m].
  - assert (Lw : blen (c_w c ++ more) = blen (c_w c) + blen more) by apply blen_app.
    assert (Lm : 0 <= blen more) by (unfold blen; lia).
    split; [lia|]. split.
    + apply (reach_extend (cbuf c)); [exact R| |].
      * unfold cbuf. cbn [c_w c_d]. rewrite blen_skipn by lia. lia.
      * unfold cbuf. cbn [c_w c_d]. rewrite skipn_app.
        replace (Z.to_nat (c_d c) - length (c_w c))%nat with 0%nat by (unfold blen in *; lia).
        rewrite firstn_app. replace (Z.to_nat (c_pos c) - length (skipn (Z.to_nat (c_d c)) (c_w c)))%nat with 0%nat
          by (rewrite length_skipn; unfold blen, cbuf in *; lia).
        rewrite firstn_O, app_nil_r. reflexivity.
    + split; [lia|]. exists y.
      assert (Fw : firstn (Z.to_nat (c_d c + c_p0 c)) (c_w c) = firstn (Z.to_nat (c_d c + c_p0 c)) (c_w c ++ more)).
      { rewrite firstn_app. replace (Z.to_nat (c_d c + c_p0 c) - length (c_w c))%nat with 0%nat by (unfold blen in *; lia).
        rewrite firstn_O, app_nil_r. reflexivity. }
      rewrite <- (seg_prefix (c_w c) (c_w c ++ more)) by (try exact Fw; lia).
      rewrite <- (run_prefix (c_w c) (c_w c ++ more) (c_d c + c_p0 c)); try lia; [exact B| | |apply mok_start].
      * rewrite length_seg by lia. lia.
      * exact Fw.
  - split; [exact Hd|]. split; [exact (reach_again _ _ _ _ _ R A)|]. split; [lia|]. exists y. exact B.
  - assert (Rc := reach_crlf _ _ _ _ _ (cbuf (Cfg (c_w c) (c_d c + c_pos c) 0 (s_rs (c_m c)) 0 (c_m c))) R Q).
    split; [lia|]. split; [exact Rc|]. split; [lia|].
    replace (c_d c + c_pos c + 0) with (c_d c + c_pos c) by lia.
    apply (blank_extend o (c_w c) (c_d c) (c_p0 c) (c_pos c) (c_x c) y); try lia; [exact B|].
    destruct R as (_ & _ & _ & E). destruct (run_start_stays _ _ _ _ _ _ E Q) as (y2 & Em & _).
    exists y2. rewrite <- Em. exact E.
  - destruct (reach_move _ _ _ _ _ a R Q Ha) as (Ha' & Rm).
    split; [lia|]. split.
    + unfold cbuf. cbn [c_w c_d]. rewrite <- skipn_skipn_z by lia. fold (cbuf c).
      rewrite <- (seg_all (cbuf c) a) by lia. rewrite <- Pf. exact Rm.
    + split; [lia|]. replace (c_d c + a + 0) with (c_d c + a) by lia.
      apply (blank_extend o (c_w c) (c_d c) (c_p0 c) a (c_x c) y); try lia; [exact B|].
      destruct R as (_ & _ & _ & E). destruct (run_leave _ _ _ _ _ _ E Q) as (j & y1 & l1 & l2 & EL & Hj & _ & E1 & _ & Hr).
      rewrite Ha in Hr. injection Hr as Ej. subst a.
      exists y1. fold (cbuf c). rewrite (seg_firstn (cbuf c) (c_p0 c) j (c_pos c)) by lia. rewrite EL.
      replace (Z.to_nat (j - c_p0 c)) with (length l1) by lia. rewrite firstn_app.
      rewrite firstn_all, Nat.sub_diag, firstn_O, app_nil_r. exact E1.
Qed.

Theorem inv_star o c c' : Inv o c -> LStar c c' -> Inv o c'.
Proof. intros I S. induction S as [c|c c1 c2 St _ IH]; [exact I|]. exact (IH (inv_step o c c1 I St)). Qed.

(** The start: a request at offset [o] of the stream, in a buffer that
    starts at the stream's start. *)
Lemma inv_init o w : 0 <= o <= blen w -> Inv o (Cfg w 0 o PNull o fresh).
Proof.
  intros H. split; [cbn; unfold blen in *; lia|]. split.
  - unfold cbuf. cbn. exact (reach_start w o PNull H (or_introl eq_refl)).
  - split; [cbn; lia|]. exists PNull. cbn [c_w c_d c_p0]. unfold seg. rewrite Z.add_0_l, Z.sub_diag. reflexivity.
Qed.

(** ** The call that ends the line *)

(** On the buffer: the call returns what one call on the buffer from the
    line's start returns ([SpecProcessLine.reach_parse]). *)
Theorem line_buffer o c : Inv o c -> parse (cbuf c) (c_pos c) (c_m c) = parse (cbuf c) (c_p0 c) (fresh_rs (c_x c)).
Proof. intros (_ & R & _). exact (reach_parse _ _ _ _ _ R). Qed.

(** On the stream: a call that does not return NGX_AGAIN returns the code
    and version of one call on the whole stream from the start of the
    request [o], and leaves [b->pos] at the same byte of the stream. *)
Theorem line_stream o c : Inv o c -> r_rc (parse (cbuf c) (c_pos c) (c_m c)) <> NGX_AGAIN ->
  let R := parse (cbuf c) (c_pos c) (c_m c) in let G := parse (c_w c) o fresh in
  r_rc R = r_rc G /\ r_version R = r_version G /\ r_pos G = option_map (fun k => k + c_d c) (r_pos R).
Proof.
  intros I Na. pose proof I as (Hd & R0 & Ho & y & B). pose proof (reach_bound _ _ _ _ _ R0) as (Hp & Hpb).
  assert (Lb : blen (cbuf c) = blen (c_w c) - c_d c) by (apply blen_skipn; lia).
  rewrite (line_buffer o c I) in *. cbv zeta. unfold parse in *.
  assert (Es : skipn (Z.to_nat (c_p0 c)) (cbuf c) = skipn (Z.to_nat (c_d c + c_p0 c)) (c_w c))
    by (unfold cbuf; apply skipn_skipn_z; lia).
  rewrite Es in *.
  assert (Eo : skipn (Z.to_nat o) (c_w c) = seg (c_w c) o (c_d c + c_p0 c) ++ skipn (Z.to_nat (c_d c + c_p0 c)) (c_w c))
    by (apply skipn_seg; lia).
  rewrite Eo, run_app, B.
  destruct (skipn (Z.to_nat (c_d c + c_p0 c)) (c_w c)) as [|b l] eqn:El.
  - exfalso. apply Na. reflexivity.
  - rewrite (run_start_any _ _ _ (c_x c) (pshift (c_d c) y)) by discriminate.
    unfold cbuf. rewrite run_stream by lia.
    split; [apply finish_shift_rc|]. split; [apply finish_shift_ver|].
    rewrite finish_shift_pos. destruct (r_pos (finish (run (c_w c) (c_d c + c_p0 c) (b :: l) (fresh_rs y)))); cbn; [f_equal; lia|reflexivity].
Qed.

Lemma finish_shift_st a o : r_st (finish (shift_out a o)) = shift a (r_st (finish o)).
Proof. destruct o as [k s|k s|rc s]; cbn; try reflexivity. destruct (s_re s); reflexivity. Qed.

(** The fields saved in [*r] ([request_start], [method_end], the URI and
    host pointers): those of the call on the whole stream, moved to the
    buffer's offsets. *)
Theorem line_state o c : Inv o c -> r_rc (parse (cbuf c) (c_pos c) (c_m c)) <> NGX_AGAIN ->
  r_st (parse (cbuf c) (c_pos c) (c_m c)) = shift (c_d c) (r_st (parse (c_w c) o fresh)).
Proof.
  intros I Na. pose proof I as (Hd & R0 & Ho & y & B). pose proof (reach_bound _ _ _ _ _ R0) as (Hp & Hpb).
  assert (Lb : blen (cbuf c) = blen (c_w c) - c_d c) by (apply blen_skipn; lia).
  rewrite (line_buffer o c I) in *. unfold parse in *.
  assert (Es : skipn (Z.to_nat (c_p0 c)) (cbuf c) = skipn (Z.to_nat (c_d c + c_p0 c)) (c_w c))
    by (unfold cbuf; apply skipn_skipn_z; lia).
  rewrite Es in *.
  assert (Eo : skipn (Z.to_nat o) (c_w c) = seg (c_w c) o (c_d c + c_p0 c) ++ skipn (Z.to_nat (c_d c + c_p0 c)) (c_w c))
    by (apply skipn_seg; lia).
  rewrite Eo, run_app, B.
  destruct (skipn (Z.to_nat (c_d c + c_p0 c)) (c_w c)) as [|b l] eqn:El.
  - exfalso. apply Na. reflexivity.
  - rewrite (run_start_any _ _ _ (c_x c) (pshift (c_d c) y)) by discriminate.
    unfold cbuf. rewrite run_stream by lia. apply finish_shift_st.
Qed.

(** The caller from the start of a request: whatever reads, NGX_AGAIN
    calls, emptied and moved buffers came before. *)
Theorem line_caller o w c : 0 <= o <= blen w -> LStar (Cfg w 0 o PNull o fresh) c ->
  r_rc (parse (cbuf c) (c_pos c) (c_m c)) <> NGX_AGAIN ->
  let R := parse (cbuf c) (c_pos c) (c_m c) in let G := parse (c_w c) o fresh in
  r_rc R = r_rc G /\ r_version R = r_version G /\ r_pos G = option_map (fun k => k + c_d c) (r_pos R).
Proof. intros H S. apply line_stream. exact (inv_star o _ c (inv_init o w H) S). Qed.

Theorem line_caller_state o w c : 0 <= o <= blen w -> LStar (Cfg w 0 o PNull o fresh) c ->
  r_rc (parse (cbuf c) (c_pos c) (c_m c)) <> NGX_AGAIN ->
  r_st (parse (cbuf c) (c_pos c) (c_m c)) = shift (c_d c) (r_st (parse (c_w c) o fresh)).
Proof. intros H S. apply line_state. exact (inv_star o _ c (inv_init o w H) S). Qed.

(** The stream is the bytes read, in order. *)
Lemma star_stream c c' : LStar c c' -> exists more, c_w c' = c_w c ++ more.
Proof.
  induction 1 as [c|c c1 c2 St _ (r & IH)]; [exists []; rewrite app_nil_r; reflexivity|].
  destruct St as [c0 m0|c0 A|c0 Pf Q|c0 a Pf Q Ha]; cbn [c_w] in IH.
  - exists (m0 ++ r). rewrite IH, app_assoc. reflexivity.
  - exists r. exact IH.
  - exists r. exact IH.
  - exists r. exact IH.
Qed.
