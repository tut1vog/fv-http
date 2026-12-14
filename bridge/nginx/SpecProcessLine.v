(** * ngx_http_process_request_line: the parser state from call to call

    No C here.  ngx_http_process_request_line calls
    ngx_http_parse_request_line on the header buffer after every read, from
    the state the previous call left; when the buffer is full it calls
    ngx_http_alloc_large_header_buffer, which either empties it (state 0,
    only CR and LF read) or moves [request_start .. pos) to the start of a
    new buffer and relocates the parser's pointers.  [Reach bs p0 x pos m]
    says that the state [m] at offset [pos] of the buffer [bs] is what one
    call from a new request ([fresh], [request_start] = [x]) at offset [p0]
    leaves after the bytes [p0 .. pos).  It holds at the start
    ([reach_start]) and is kept by each step of the caller: a call that
    returns NGX_AGAIN ([reach_again]), more bytes read ([reach_extend]), the
    emptied buffer ([reach_crlf]) and the moved one ([reach_move]).  So the
    call that returns NGX_OK returns what one call on the whole line from a
    new request returns ([reach_parse], [parse_fresh_rs]), which is what the
    properties of SpecRequestLineProps are about. *)

From Stdlib Require Import ZArith List Bool Lia.
From NginxFV Require Import SpecRequestLine.
Import ListNotations.
Open Scope Z_scope.

Definition blen (bs : list Z) : Z := Z.of_nat (length bs).
(** The bytes [i .. j) of [bs]. *)
Definition seg (bs : list Z) (i j : Z) : list Z :=
  firstn (Z.to_nat (j - i)) (skipn (Z.to_nat i) bs).

(** A new request, with [request_start] = [x] (a CR or LF before the line
    sets it; the buffer emptied by ngx_http_alloc_large_header_buffer keeps
    it). *)
Definition fresh_rs (x : pv) : st := set_rs fresh x.

Definition notkeep (x : pv) : Prop := x = PNull \/ exists z, x = PAt z.

Definition Reach (bs : list Z) (p0 : Z) (x : pv) (pos : Z) (m : st) : Prop :=
  0 <= p0 <= pos /\ pos <= blen bs /\ notkeep x /\
  run bs p0 (seg bs p0 pos) (fresh_rs x) = OAgain pos m.

(** ** Lists *)

Lemma skipn_seg bs i j :
  0 <= i <= j -> j <= blen bs ->
  skipn (Z.to_nat i) bs = seg bs i j ++ skipn (Z.to_nat j) bs.
Proof.
  intros H1 H2. unfold seg, blen in *.
  rewrite <- (firstn_skipn (Z.to_nat (j - i)) (skipn (Z.to_nat i) bs)) at 1.
  f_equal. rewrite skipn_skipn. f_equal. lia.
Qed.

Lemma seg_all bs i : 0 <= i <= blen bs -> seg bs i (blen bs) = skipn (Z.to_nat i) bs.
Proof.
  intro H. unfold seg, blen in *. apply firstn_all2. rewrite length_skipn. lia.
Qed.

Lemma length_seg bs i j :
  0 <= i <= j -> j <= blen bs -> Z.of_nat (length (seg bs i j)) = j - i.
Proof.
  intros. unfold seg, blen in *. rewrite length_firstn, length_skipn. lia.
Qed.

Lemma seg_prefix bs bs' i j :
  0 <= i <= j -> j <= blen bs -> j <= blen bs' ->
  firstn (Z.to_nat j) bs = firstn (Z.to_nat j) bs' -> seg bs i j = seg bs' i j.
Proof.
  intros H1 H2 H3 E. unfold seg.
  assert (G : forall l : list Z, (Z.to_nat j <= length l)%nat ->
            firstn (Z.to_nat (j - i)) (skipn (Z.to_nat i) l) =
            firstn (Z.to_nat (j - i)) (skipn (Z.to_nat i) (firstn (Z.to_nat j) l))).
  { intros l Hl. rewrite skipn_firstn_comm. rewrite firstn_firstn. f_equal. lia. }
  unfold blen in *. rewrite (G bs), (G bs') by lia. rewrite E. reflexivity.
Qed.

Lemma firstn_app_le (n : nat) (l1 l2 : list Z) :
  (n <= length l1)%nat -> firstn n (l1 ++ l2) = firstn n l1.
Proof.
  intro H. rewrite firstn_app. replace (n - length l1)%nat with 0%nat by lia.
  simpl. apply app_nil_r.
Qed.

(** ** The steps read the buffer only before the current offset *)

Lemma mok_start k x : mok k (fresh_rs x).
Proof. unfold mok, fresh_rs, fresh. st_simpl. discriminate. Qed.

Lemma run_prefix bs bs' j k l s :
  0 <= k -> k + Z.of_nat (length l) <= j -> j <= blen bs -> j <= blen bs' ->
  firstn (Z.to_nat j) bs = firstn (Z.to_nat j) bs' -> mok k s ->
  run bs k l s = run bs' k l s.
Proof.
  intros Hk Hl Hj Hj' E M.
  rewrite <- (firstn_skipn (Z.to_nat j) bs), <- (firstn_skipn (Z.to_nat j) bs').
  rewrite !run_app_buf; try (unfold blen in *; rewrite ?length_firstn; lia); auto.
  rewrite E. reflexivity.
Qed.

(** ** Calls *)

(** The call from [m] at [pos] returns what one call from the new request
    at [p0] returns. *)
Lemma reach_parse bs p0 x pos m :
  Reach bs p0 x pos m -> parse bs pos m = parse bs p0 (fresh_rs x).
Proof.
  intros (H1 & H2 & _ & E). unfold parse.
  rewrite (skipn_seg bs p0 pos) by lia. rewrite run_app, E. reflexivity.
Qed.

Lemma reach_start bs p0 x : 0 <= p0 <= blen bs -> notkeep x -> Reach bs p0 x p0 (fresh_rs x).
Proof.
  intros H N. unfold Reach. repeat split; try lia; auto.
  unfold seg. rewrite Z.sub_diag. reflexivity.
Qed.

Lemma reach_again bs p0 x pos m :
  Reach bs p0 x pos m -> r_rc (parse bs pos m) = NGX_AGAIN ->
  Reach bs p0 x (blen bs) (r_st (parse bs pos m)).
Proof.
  intros R A. pose proof R as (H1 & H2 & N & _).
  rewrite (reach_parse _ _ _ _ _ R) in *. unfold parse in *.
  destruct (rc_again _ _ _ _ A) as (k' & s' & E). rewrite E. cbn [finish r_st].
  pose proof (run_pos bs p0 (skipn (Z.to_nat p0) bs) (fresh_rs x)) as P.
  rewrite E, length_skipn in P.
  unfold Reach. repeat split; try lia; auto.
  rewrite seg_all by lia. rewrite E. f_equal. unfold blen in *. lia.
Qed.

(** More bytes after the ones read. *)
Lemma reach_extend bs bs' p0 x pos m :
  Reach bs p0 x pos m -> pos <= blen bs' -> firstn (Z.to_nat pos) bs = firstn (Z.to_nat pos) bs' ->
  Reach bs' p0 x pos m.
Proof.
  intros (H1 & H2 & N & E) H3 F. unfold Reach. repeat split; try lia; auto.
  rewrite <- (seg_prefix bs bs' p0 pos) by (auto; lia).
  rewrite <- (run_prefix bs bs' pos) by (rewrite ?length_seg; auto; try lia; apply mok_start).
  exact E.
Qed.

(** ** In sw_start *)

Lemma fresh_rs_set x y : set_rs (fresh_rs x) y = fresh_rs y.
Proof. reflexivity. Qed.

Lemma q_fresh_rs x : s_q (fresh_rs x) = QStart.
Proof. reflexivity. Qed.

(** One step from [sw_start]: a CR or LF, an error, or [sw_method] with
    [request_start] at the byte. *)
Lemma step_start bs k x c :
  step bs k (fresh_rs x) c =
  if (c =? 13) || (c =? 10) then RCont (fresh_rs (PAt k))
  else if negb (is_mchar c) then RErr INVALID_METHOD (fresh_rs (PAt k))
  else RCont (set_q (fresh_rs (PAt k)) QMethod).
Proof. reflexivity. Qed.

Local Ltac unfold_step := unfold step, port_start, port, uri_end, host_start, host, host_end, after_host.

(** Out of [sw_start], [request_start] is not written. *)
Lemma step_rs bs k s c :
  s_q s <> QStart ->
  match step bs k s c with RCont s' | RDone s' | RErr _ s' => s_rs s' = s_rs s /\ s_q s' <> QStart end.
Proof.
  intro N. unfold_step.
  destruct (s_q s) eqn:Q; try contradiction;
    repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    repeat match goal with |- context [match ?o with Some _ => _ | None => _ end] => destruct o end;
    st_simpl; rewrite ?Q; split; try reflexivity; try discriminate;
    match goal with |- context [if ?b then _ else _] => destruct b; discriminate end.
Qed.

Lemma run_rs bs k l s k' s' :
  s_q s <> QStart -> run bs k l s = OAgain k' s' -> s_rs s' = s_rs s /\ s_q s' <> QStart.
Proof.
  revert k s. induction l as [|c l IH]; intros k s N; simpl.
  - intro E. injection E as <- <-. auto.
  - pose proof (step_rs bs k s c N) as S.
    destruct (step bs k s c) as [s1| |]; try discriminate.
    destruct S as [S1 S2]. intro E. destruct (IH _ _ S2 E). split; congruence.
Qed.

(** A run from a new request that is still in [sw_start] read only CR and
    LF: its state is a new request. *)
Lemma run_start_stays bs k l x k' s' :
  run bs k l (fresh_rs x) = OAgain k' s' -> s_q s' = QStart ->
  exists y, s' = fresh_rs y /\ (l = [] /\ y = x \/ exists z, y = PAt z /\ k <= z < k').
Proof.
  revert k x. induction l as [|c l IH]; intros k x E Q; simpl in E.
  - injection E as <- <-. exists x. auto.
  - rewrite step_start in E.
    pose proof (run_pos bs (k + 1) l) as P.
    destruct ((c =? 13) || (c =? 10)).
    + destruct (IH _ _ E Q) as (y & -> & H).
      specialize (P (fresh_rs (PAt k))). rewrite E in P.
      exists y. split; auto. right.
      destruct H as [[-> ->]|(z & -> & Hz)]; [exists k; simpl in P; split; auto; lia|].
      exists z. split; auto. lia.
    + destruct (negb (is_mchar c)); [discriminate|].
      exfalso. apply run_rs in E; [|discriminate]. destruct E as [_ E]. contradiction.
Qed.

(** The emptied buffer: the state is a new request. *)
Lemma reach_crlf bs p0 x pos m bs' :
  Reach bs p0 x pos m -> s_q m = QStart -> Reach bs' 0 (s_rs m) 0 m.
Proof.
  intros (H1 & H2 & N & E) Q.
  destruct (run_start_stays _ _ _ _ _ _ E Q) as (y & -> & H).
  unfold Reach. split; [lia|]. split; [unfold blen; lia|]. split.
  - destruct H as [[_ ->]|(z & -> & _)]; [exact N | right; exists z; reflexivity].
  - unfold seg. simpl. reflexivity.
Qed.

(** ** request_start after a call *)

Lemma step_start_rs bs k s c s' :
  s_q s = QStart -> step bs k s c = RCont s' -> s_rs s' = PAt k.
Proof.
  intros Q. unfold step. rewrite Q.
  destruct ((c =? 13) || (c =? 10)); [intro E; injection E as <-; reflexivity|].
  destruct (negb (is_mchar c)); [discriminate | intro E; injection E as <-; reflexivity].
Qed.

Lemma run_rs_inv bs k0 l : forall k s k' s',
  run bs k l s = OAgain k' s' -> k0 <= k -> (exists z, s_rs s = PAt z /\ k0 <= z < k) ->
  exists z, s_rs s' = PAt z /\ k0 <= z < k'.
Proof.
  induction l as [|c l IH]; intros k s k' s' E Hk H; simpl in E.
  - injection E as <- <-. exact H.
  - destruct (step bs k s c) as [s1| |] eqn:S; try discriminate.
    apply (IH (k + 1) s1 k' s' E); [lia|].
    destruct (s_q s) eqn:Q.
    1: { exists k. split; [eapply step_start_rs; eauto | lia]. }
    all: pose proof (step_rs bs k s c) as R; rewrite S in R;
         destruct R as [R _]; [rewrite Q; discriminate|];
         destruct H as (z & Hz & Hz'); exists z; split; [congruence | lia].
Qed.

(** A run from a new request over at least one byte sets [request_start]
    to one of these bytes. *)
Lemma run_rs_set bs k l x k' s' :
  l <> [] -> run bs k l (fresh_rs x) = OAgain k' s' -> exists z, s_rs s' = PAt z /\ k <= z < k'.
Proof.
  intros NE E. destruct l as [|c l]; [contradiction|]. simpl in E.
  destruct (step bs k (fresh_rs x) c) as [s1| |] eqn:S; try discriminate.
  apply (run_rs_inv bs k l (k + 1) s1 k' s' E); [lia|].
  exists k. split; [apply (step_start_rs bs k (fresh_rs x) c); [reflexivity | exact S] | lia].
Qed.
