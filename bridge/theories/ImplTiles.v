(** * AD2-01/02: where each committed request comes from

    [ImplScope.FromWire] and [ImplRaw.FromWire] used to say only that a
    committed request is nginx's decision on {e some} byte string no
    longer than the client's; [from_wire_mono] then moved that claim to
    any long enough stream, with no tie to its contents.  Here the claim
    is the one meant: each request is nginx's decision on a stretch of
    the client's own bytes, and the stretches nginx consumes follow one
    another in order.

    - [ngx_req_suffix], [c_req_suffix]: what nginx's request parser
      leaves is a suffix of its input ([CompAgree.mr_suffix] for the
      reader), so a decision consumes a prefix of the buffer.
    - [Tiles w a qs p]: the requests [qs] were committed one after the
      other from position [a] of [w]: the i-th is [c_req] on
      [sl w a_i e_i] (the bytes in nginx's buffer when it decided,
      [b->pos .. b->last]), it consumed [sl w a_i a_(i+1)], i.e.
      [sl w a_i e_i = sl w a_i a_(i+1) ++ rest_i], and [p] is where the
      last one stopped.  The consumed stretches are consecutive: they
      tile [sl w a p] in order, without gap or overlap.
    - [tiles_snoc], [tiles_ext]: one more commit; more client bytes.
    - [WireSlice], [tiles_slice]: each committed request is the decision
      on a contiguous stretch of the client's bytes. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes.
From FvHttp Require NgxReqLine NgxHeaders NgxChunked NgxReq NgxPolicy.
From FvNgxBridge Require ReqLineStep ImplDecide.
Import ListNotations.

Module D := FvNgxBridge.ImplDecide.
Abbreviation zs := ReqLineStep.zs.
Abbreviation sl := ReqLineStep.sl.

#[local] Opaque D.lim.

(** ** The parser keeps what it does not consume *)

Lemma rrun_suffix f : forall st x rl r, NgxReqLine.rrun f st x = NgxReqLine.LDone rl r ->
  exists p, x = p ++ r /\ p <> [].
Proof.
  induction f as [|f IH]; intros st x rl r H; [discriminate|].
  destruct x as [|ch x']; [discriminate|].
  cbn [NgxReqLine.rrun] in H. destruct (NgxReqLine.rstep st ch) as [st'|m t maj mi|].
  - destruct (IH _ _ _ _ H) as [p [-> _]]. exists (ch :: p). split; [reflexivity|discriminate].
  - unfold NgxReqLine.rfin in H. destruct (_ && _); [discriminate|]. injection H as <- <-.
    exists [ch]. split; [reflexivity|discriminate].
  - discriminate.
Qed.

Lemma hrun_suffix f : forall st x fs r, NgxHeaders.hrun f st x = NgxHeaders.HDone fs r -> exists p, x = p ++ r.
Proof.
  induction f as [|f IH]; intros st x fs r H; [discriminate|].
  destruct x as [|ch x']; [discriminate|].
  cbn [NgxHeaders.hrun] in H. destruct (NgxHeaders.hstep st ch) as [st'|n inv v| |].
  - destruct (IH _ _ _ _ H) as [p ->]. exists (ch :: p). reflexivity.
  - unfold NgxHeaders.emit in H. destruct (NgxHeaders.hrun f NgxHeaders.HStart x') as [fs0 r0| |] eqn:E.
    + destruct (IH _ _ _ _ E) as [p ->].
      assert (r = r0) as -> by (destruct inv; injection H; auto).
      exists (ch :: p). reflexivity.
    + destruct inv; discriminate.
    + destruct inv; discriminate.
  - injection H as <- <-. exists [ch]. reflexivity.
  - discriminate.
Qed.

Lemma ngx_run_suffix lim f : forall st size x b r,
  NgxChunked.ngx_run lim f st size x = NgxChunked.NDone b r -> exists p, x = p ++ r.
Proof.
  induction f as [|f IH]; intros st size x b r H; [discriminate|].
  destruct st; cbn [NgxChunked.ngx_run] in H;
    try (destruct x as [|ch x']; [destruct (NgxChunked.size_cap lim <? size); discriminate|];
         destruct (NgxChunked.ngx_step lim _ size ch) as [st' s'| |];
         [destruct (IH _ _ _ _ _ H) as [p ->]; exists (ch :: p); reflexivity
         |injection H as <- <-; exists [ch]; reflexivity
         |discriminate]).
  destruct (length x <? size); [discriminate|].
  destruct (NgxChunked.ngx_run lim f NgxChunked.StAfterData 0 (skipn size x)) as [b0 r0| |] eqn:E; try discriminate.
  injection H as <- <-. destruct (IH _ _ _ _ _ E) as [p Ep].
  exists (firstn size x ++ p). rewrite <- app_assoc, <- Ep. symmetry. apply firstn_skipn.
Qed.

(** nginx's request parser consumes a non-empty prefix of its input
    (at least the request line). *)
Theorem ngx_req_suffix lim x m t v fs b r c :
  NgxReq.ngx_req lim x = NgxReq.NAccept m t v fs b r c -> exists p, x = p ++ r /\ p <> [].
Proof.
  unfold NgxReq.ngx_req. destruct (NgxReqLine.ngx_reqline x) as [[[m0 t0] v0] x1| |] eqn:E1; try discriminate.
  destruct (rrun_suffix _ _ _ _ _ E1) as [p1 [-> Hp1]].
  assert (Ne : forall z, p1 ++ z <> []) by (intros z; destruct p1; [congruence|discriminate]).
  destruct (match NgxReq.rl_host m0 t0 with Some h => negb (NgxReq.validate_host h) | None => false end);
    [discriminate|].
  destruct (fst v0 =? 0).
  { intros H. injection H as <- <- <- <- <- <- <-. exists p1. split; [reflexivity|exact Hp1]. }
  destruct (NgxHeaders.ngx_headers x1) as [fs0 x2| |] eqn:E2; try discriminate.
  destruct (hrun_suffix _ _ _ _ _ E2) as [p2 ->].
  destruct (NgxReq.handle_all NgxReq.nix0 fs0) as [s|]; [|discriminate].
  repeat match goal with
         | |- (if ?c then _ else _) = _ -> _ => destruct c; [discriminate|]
         end.
  destruct (NgxReq.n_te s) as [u|].
  - destruct (NgxChunked.ngx_chunked lim x2) as [b0 r0| |] eqn:E3; try discriminate.
    destruct (ngx_run_suffix _ _ _ _ _ _ _ E3) as [p3 ->].
    intros H. injection H as <- <- <- <- <- <- <-. exists (p1 ++ p2 ++ p3). split; [rewrite !app_assoc; reflexivity|apply Ne].
  - destruct (match NgxReq.n_cl s with Some u => Some (NgxReq.atoof u) | None => None end) as [[kn|]|].
    + destruct (length x2 <? N.to_nat kn); [discriminate|].
      intros H. injection H as <- <- <- <- <- <- <-.
      exists (p1 ++ p2 ++ firstn (N.to_nat kn) x2). split; [rewrite <- !app_assoc, firstn_skipn; reflexivity|apply Ne].
    + intros H. injection H as <- <- <- <- <- <- <-. exists (p1 ++ p2). split; [rewrite app_assoc; reflexivity|apply Ne].
    + intros H. injection H as <- <- <- <- <- <- <-. exists (p1 ++ p2). split; [rewrite app_assoc; reflexivity|apply Ne].
Qed.

(** The C decision too: an accepted buffer is what was consumed, then
    the rest. *)
Theorem c_req_suffix early x q r c :
  D.c_req early (zs x) = D.CAcc q r c -> exists p, x = p ++ D.bs r /\ r = zs (D.bs r).
Proof.
  rewrite D.c_req_enc. unfold NgxPolicy.ngx_full_mr_close.
  destruct (NgxReq.ngx_req D.lim x) as [m t v fs b r0 c0| |] eqn:E; try discriminate.
  cbn [D.cenc]. intros H. injection H as _ <- _.
  destruct (ngx_req_suffix _ _ _ _ _ _ _ _ _ E) as [p [-> _]]. exists p. rewrite D.bs_zs. auto.
Qed.

(** Every accepted request consumes at least one byte. *)
Theorem c_req_progress early x q r c : D.c_req early (zs x) = D.CAcc q r c -> length r < length x.
Proof.
  rewrite D.c_req_enc. unfold NgxPolicy.ngx_full_mr_close.
  destruct (NgxReq.ngx_req D.lim x) as [m t v fs b r0 c0| |] eqn:E; try discriminate.
  cbn [D.cenc]. intros H. injection H as _ <- _.
  destruct (ngx_req_suffix _ _ _ _ _ _ _ _ _ E) as [p [-> Hp]].
  unfold zs, ReqLineStep.zs. rewrite length_map, length_app. destruct p; [congruence|cbn; lia].
Qed.

(** ** Slices *)

Lemma sl_app_le (w z : bytes) a e : e <= length w -> sl (w ++ z) a e = sl w a e.
Proof.
  intros H. unfold sl. destruct (Nat.le_gt_cases a e) as [Hae|Hae].
  - rewrite !firstn_skipn_comm. replace (a + (e - a)) with e by lia.
    rewrite firstn_app. replace (e - length w) with 0 by lia. rewrite firstn_O, app_nil_r. reflexivity.
  - replace (e - a) with 0 by lia. rewrite !firstn_O. reflexivity.
Qed.

Lemma firstn_plus {X} n m (l : list X) : firstn (n + m) l = firstn n l ++ firstn m (skipn n l).
Proof.
  revert l. induction n as [|n IH]; intros l; [reflexivity|].
  destruct l as [|x l]; [rewrite !firstn_nil; reflexivity|]. cbn. f_equal. apply IH.
Qed.

Lemma sl_split (w : bytes) a b e : a <= b <= e -> sl w a e = sl w a b ++ sl w b e.
Proof.
  intros H. unfold sl. replace (e - a) with ((b - a) + (e - b)) by lia.
  rewrite firstn_plus, skipn_skipn. replace (b - a + a) with b by lia. reflexivity.
Qed.

Lemma length_sl (w : bytes) a e : e <= length w -> length (sl w a e) = e - a.
Proof. intros H. unfold sl. rewrite length_firstn, length_skipn. lia. Qed.

(** What nginx parses, [b->pos .. b->last], when its buffer holds the
    first [length n_in] client bytes. *)
Lemma cbuf_sl (w : bytes) (nin : list Z) pos :
  nin = zs (firstn (length nin) w) -> skipn pos nin = zs (sl w pos (length nin)).
Proof.
  intros Hin. rewrite Hin at 1. unfold ReqLineStep.zs, ReqLineStep.sl. rewrite skipn_map, skipn_firstn_comm. reflexivity.
Qed.

(** ** Tiles *)

Section Tiles.
  Variable early : bytes -> bytes -> bool.

  (** One commit: the decision on [sl w a e] accepted [q], leaving [r];
      it consumed [sl w a a'], and [sl w a e = sl w a a' ++ r]. *)
  Definition Tile (w : bytes) (a : nat) (q : D.creq) (a' : nat) : Prop :=
    exists e r cl, a <= a' /\ a' <= e /\ e <= length w /\
      D.c_req early (zs (sl w a e)) = D.CAcc q r cl /\
      a' = a + (e - a - length r) /\ sl w a e = sl w a a' ++ D.bs r.

  Fixpoint Tiles (w : bytes) (a : nat) (qs : list D.creq) (p : nat) : Prop :=
    match qs with
    | [] => p = a
    | q :: qs' => exists a', Tile w a q a' /\ Tiles w a' qs' p
    end.

  (** A commit at the current position, on the bytes from there to [e]. *)
  Lemma tile_of w a e q r cl : a <= e -> e <= length w ->
    D.c_req early (zs (sl w a e)) = D.CAcc q r cl -> Tile w a q (a + (e - a - length r)).
  Proof.
    intros Hae Hew E. destruct (c_req_suffix early _ _ _ _ E) as (p & Ep & Er).
    assert (Lr : length r = length (D.bs r)) by (unfold D.bs; rewrite length_map; reflexivity).
    assert (Lp : length (sl w a e) = length p + length r) by (rewrite Ep, length_app; lia).
    rewrite length_sl in Lp by exact Hew.
    exists e, r, cl. split; [lia|]. split; [lia|]. split; [exact Hew|]. split; [exact E|]. split; [reflexivity|].
    rewrite Ep. f_equal.
    assert (Es : sl w a e = sl w a (a + (e - a - length r)) ++ sl w (a + (e - a - length r)) e)
      by (apply sl_split; lia).
    rewrite Ep in Es. apply (f_equal (firstn (length p))) in Es.
    rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all in Es.
    rewrite Es, firstn_app, length_sl by lia. replace (length p - (a + (e - a - length r) - a)) with 0 by lia.
    rewrite firstn_O, app_nil_r, firstn_all2; [reflexivity|]. rewrite length_sl by lia. lia.
  Qed.

  Lemma tiles_snoc w a qs p q p' : Tiles w a qs p -> Tile w p q p' -> Tiles w a (qs ++ [q]) p'.
  Proof.
    revert a. induction qs as [|q0 qs IH]; intros a Ht T; cbn [Tiles app] in *.
    - subst p. exists p'. split; [exact T|reflexivity].
    - destruct Ht as (a1 & T1 & Ht). exists a1. split; [exact T1|exact (IH a1 Ht T)].
  Qed.

  Lemma tile_ext w z a q a' : Tile w a q a' -> Tile (w ++ z) a q a'.
  Proof.
    intros (e & r & cl & H1 & H2 & H3 & E & Ea & Es). exists e, r, cl.
    rewrite !sl_app_le by lia. rewrite length_app. auto 8 with arith.
  Qed.

  Lemma tiles_ext w z a qs p : Tiles w a qs p -> Tiles (w ++ z) a qs p.
  Proof.
    revert a. induction qs as [|q qs IH]; intros a Ht; cbn [Tiles] in *; [exact Ht|].
    destruct Ht as (a1 & T & Ht). exists a1. split; [apply tile_ext; exact T|exact (IH a1 Ht)].
  Qed.

  Lemma tiles_le w a qs p : Tiles w a qs p -> a <= p /\ (qs <> [] -> p <= length w).
  Proof.
    revert a. induction qs as [|q qs IH]; intros a Ht; cbn [Tiles] in Ht; [split; [lia|congruence]|].
    destruct Ht as (a1 & (e & r & cl & H1 & H2 & H3 & _) & Ht). destruct (IH a1 Ht) as [L1 L2].
    split; [lia|]. intros _. destruct qs; [cbn in Ht; lia|apply L2; discriminate].
  Qed.

  (** nginx's buffer holds the first [length nin] client bytes and
      [b->pos] is where the last commit stopped; a decision on
      [b->pos .. b->last] adds a tile. *)
  Lemma tiles_accept w (nin : list Z) pos qs q r cl :
    nin = zs (firstn (length nin) w) -> length nin <= length w -> pos <= length nin ->
    Tiles w 0 qs pos -> D.c_req early (skipn pos nin) = D.CAcc q r cl ->
    Tiles w 0 (qs ++ [q]) (pos + (length (skipn pos nin) - length r)) /\
    pos + (length (skipn pos nin) - length r) <= length nin.
  Proof.
    intros Hin Lw Lp Ht E. rewrite (cbuf_sl w nin pos Hin) in E.
    pose proof (tile_of w pos (length nin) q r cl Lp Lw E) as T.
    rewrite length_skipn. split; [|lia]. exact (tiles_snoc w 0 qs pos q _ Ht T).
  Qed.

  (** Each commit moves [b->pos] forward: no empty stretch. *)
  Lemma tile_lt w a q a' : Tile w a q a' -> a < a'.
  Proof.
    intros (e & r & cl & H1 & H2 & H3 & E & Ea & _).
    pose proof (c_req_progress early _ _ _ _ E) as P. rewrite length_sl in P by exact H3. lia.
  Qed.

  (** Hence no more requests are committed than bytes consumed. *)
  Theorem tiles_count w a qs p : Tiles w a qs p -> a + length qs <= p.
  Proof.
    revert a. induction qs as [|q qs IH]; intros a Ht; cbn [Tiles length] in *; [lia|].
    destruct Ht as (a1 & T & Ht). pose proof (tile_lt w a q a1 T). pose proof (IH a1 Ht). lia.
  Qed.

  (** Each committed request is nginx's decision on a contiguous
      stretch of the client's bytes. *)
  Definition WireSlice (w : bytes) (q : D.creq) : Prop :=
    exists a e r cl, a <= e /\ e <= length w /\ D.c_req early (zs (sl w a e)) = D.CAcc q r cl.

  Lemma tiles_slice w a qs p q : Tiles w a qs p -> In q qs -> WireSlice w q.
  Proof.
    revert a. induction qs as [|q0 qs IH]; intros a Ht Hq; [destruct Hq|].
    destruct Ht as (a1 & (e & r & cl & H1 & H2 & H3 & E & _) & Ht).
    destruct Hq as [<-|Hq]; [exists a, e, r, cl; split; [lia|]; split; [exact H3|exact E]|exact (IH a1 Ht Hq)].
  Qed.
End Tiles.
