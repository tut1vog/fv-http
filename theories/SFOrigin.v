(** * SD251-SD256 (file SFOrigin): origin by event, not by content

    SD-II-F (docs/sd-ii-f-v1.md).  SD-II-E's guarantees look at the
    content of what the back end reads ([SSOrigin.IsoSafe]); two requests
    with the same content are the same to them (SDII-F25).  Here the
    origin of a read is an event relation of the execution itself: the
    writes whose bytes the read consumed.  Each byte of the connection is
    produced by one write (write [i] produces the bytes
    [[prev cs i, cs_i)], [cs = cums 0 ws]); read [j] consumes the bytes
    [[prev es j, es_j)] ([es = pi_ends ws be fuel], what the reader
    function consumed).  [srcs j] is the list of writes that produced a
    byte read [j] consumed.  This uses neither anchors nor [Owns],
    [HopSI] or [Exclusive]: a read may start anywhere inside a write.

    SD252, [OriginEv]: every read has exactly one source write, the content
    it reports is that write's, and distinct reads have distinct sources.

    SD253, Proposition D ([IsoSafe] => [OriginEv]?): false in general.
    [hidden_not_origin]: SD-II-E's [hidden_safe] execution satisfies
    [IsoSafe] and its second read consumed bytes of both writes;
    [dupread_not_origin]: in [dupread_safe] the reads consume no byte, so
    they have no source.  Under [SSOrigin.ConsHonest] it holds
    ([cons_origin]).

    SD255: [close_not_origin]: SC's [be_close] (answer and close) consumes
    the second request's bytes while processing only the first, so its
    read has two sources.  The PAIR model records consumption only; it has
    no event for "discarded" as opposed to "processed", so [OriginEv] on
    it treats a normal close as a mixed origin.  A discard event is needed
    before [OriginEv] can be a security standard.

    No new axioms. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes ReqFwd SDCorrespondence HSDomain SCPair SCChar SCCount SSOrigin.
From FvHttp Require Refine.
Import ListNotations.

(** Bytes [[max p a, min c b)] are produced by the write [[p, c)] and consumed by the read [[a, b)]. *)
Definition ovl (p c a b : nat) : bool := Nat.max p a <? Nat.min c b.

Definition srcs ws be fuel (j : nat) : list nat :=
  filter (fun i => ovl (prev (cums 0 ws) i) (nth i (cums 0 ws) 0) (prev (pi_ends ws be fuel) j) (nth j (pi_ends ws be fuel) 0))
    (seq 0 (length (cums 0 ws))).

Definition OriginEv ws be fuel : Prop :=
  (forall j, j < length (pi_ends ws be fuel) ->
     exists i, srcs ws be fuel j = [i] /\ nth j (proc ws be fuel) o0 = nth i (sent ws) o0) /\
  (forall j k i, j < length (pi_ends ws be fuel) -> k < length (pi_ends ws be fuel) ->
     srcs ws be fuel j = [i] -> srcs ws be fuel k = [i] -> j = k).

(** ** Under [ConsHonest], content gives origin *)
Lemma filter_eq_seq j : forall n, filter (fun i => i =? j) (seq 0 n) = if j <? n then [j] else [].
Proof.
  induction n as [|n IH]; [reflexivity|]. rewrite seq_S, filter_app, IH. cbn [filter]. rewrite Nat.add_0_l.
  destruct (Nat.ltb_spec j n), (Nat.ltb_spec j (S n)), (Nat.eqb_spec n j); try lia; subst; reflexivity.
Qed.

Lemma nth_le_prev cs : Incr cs -> forall i j, i < j -> j < length cs -> nth i cs 0 <= prev cs j.
Proof.
  intros I i j L Lj. destruct (Nat.eq_dec (S i) j) as [<-|N]; [reflexivity|].
  pose proof (prev_lt cs I (S i) j ltac:(lia) Lj) as P. cbn [prev] in P. lia.
Qed.

Lemma srcs_aligned cs j : Incr cs -> j < length cs ->
  filter (fun i => ovl (prev cs i) (nth i cs 0) (prev cs j) (nth j cs 0)) (seq 0 (length cs)) = [j].
Proof.
  intros I L. rewrite (filter_ext_in _ (fun i => i =? j)).
  - rewrite filter_eq_seq. destruct (Nat.ltb_spec j (length cs)); [reflexivity|lia].
  - intros i Hi. apply in_seq in Hi. unfold ovl. pose proof (I i ltac:(lia)). pose proof (I j L).
    destruct (Nat.lt_trichotomy i j) as [Lt|[->|Gt]].
    + pose proof (nth_le_prev cs I i j Lt L). destruct (Nat.eqb_spec i j); [lia|]. apply Nat.ltb_ge. lia.
    + rewrite Nat.eqb_refl. apply Nat.ltb_lt. lia.
    + pose proof (nth_le_prev cs I j i Gt ltac:(lia)). destruct (Nat.eqb_spec i j); [lia|]. apply Nat.ltb_ge. lia.
Qed.

Lemma length_proc ws be fuel : length (pi_ends ws be fuel) = length (proc ws be fuel).
Proof. unfold pi_ends, proc, Refine.observed. apply rends_stream_length. Qed.

Theorem cons_origin W be ws fuel : ConsHonest W be -> Forall W ws -> IsoSafe ws be fuel -> OriginEv ws be fuel.
Proof.
  intros C F Iso. destruct (cons_prefix W be C fuel ws 0 F Iso) as (k & Lk & E).
  fold (pi_ends ws be fuel) in E. pose proof (cums_incr ws 0) as I.
  assert (Lc : length (cums 0 ws) = length ws) by (apply length_cums).
  assert (Le : length (pi_ends ws be fuel) = k) by (rewrite E, length_firstn; lia).
  assert (Sj : forall j, j < k -> srcs ws be fuel j = [j]).
  { intros j Lj. unfold srcs. rewrite E.
    replace (prev (firstn k (cums 0 ws)) j) with (prev (cums 0 ws) j)
      by (destruct j as [|j]; [reflexivity|cbn [prev]; rewrite nth_firstn; destruct (Nat.ltb_spec j k); [reflexivity|lia]]).
    rewrite nth_firstn. destruct (Nat.ltb_spec j k); [|lia]. apply srcs_aligned; [exact I|lia]. }
  split.
  - intros j Lj. rewrite Le in Lj. exists j. split; [exact (Sj j Lj)|].
    destruct Iso as (k' & _ & Ep). rewrite Ep, nth_firstn.
    assert (j < k') by (pose proof (length_proc ws be fuel) as LP; rewrite Ep, length_firstn in LP; lia).
    destruct (Nat.ltb_spec j k'); [reflexivity|lia].
  - intros j l i Lj Ll A B. rewrite Le in Lj, Ll. rewrite Sj in A, B by assumption. congruence.
Qed.

(** ** SD253: content does not give origin *)
Theorem hidden_not_origin : IsoSafe [w_get; w_get] be_hid 2 /\ ~ OriginEv [w_get; w_get] be_hid 2 /\ srcs [w_get; w_get] be_hid 2 1 = [0; 1].
Proof.
  assert (S : srcs [w_get; w_get] be_hid 2 1 = [0; 1]) by (vm_compute; reflexivity).
  split; [exact (proj1 (proj2 hidden_safe))|]. split; [|exact S].
  intros [H _]. destruct (H 1) as (i & E & _); [vm_compute; lia|]. rewrite S in E. discriminate E.
Qed.

Theorem dupread_not_origin : IsoSafe [w_get; w_get] be_dup 2 /\ ~ OriginEv [w_get; w_get] be_dup 2 /\ srcs [w_get; w_get] be_dup 2 0 = [].
Proof.
  assert (S : srcs [w_get; w_get] be_dup 2 0 = []) by (vm_compute; reflexivity).
  split; [exact (proj1 (proj2 dupread_safe))|]. split; [|exact S].
  intros [H _]. destruct (H 0) as (i & E & _); [vm_compute; lia|]. rewrite S in E. discriminate E.
Qed.

Corollary content_not_origin : ~ (forall ws be fuel, IsoSafe ws be fuel -> OriginEv ws be fuel).
Proof. intros H. destruct hidden_not_origin as (A & B & _). exact (B (H _ _ _ A)). Qed.

(** ** SD255: consumption is not processing *)
Theorem close_not_origin : IsoSafe [w_get; w_get] be_close 3 /\ ~ OriginEv [w_get; w_get] be_close 3 /\ srcs [w_get; w_get] be_close 3 0 = [0; 1].
Proof.
  assert (S : srcs [w_get; w_get] be_close 3 0 = [0; 1]) by (vm_compute; reflexivity).
  split; [exact (proj1 (proj2 overread_safe))|]. split; [|exact S].
  intros [H _]. destruct (H 0) as (i & E & _); [vm_compute; lia|]. rewrite S in E. discriminate E.
Qed.
