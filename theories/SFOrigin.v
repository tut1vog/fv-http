(** * SD251-SD255 (file SFOrigin): origin by event, not by content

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
    it treats a normal close as a mixed origin.  [OriginEvD] (end of the
    file) is a candidate that lets the last read consume more; it is not a
    discard event (SDII-F30).  Processing and discarding are on HS's events,
    in [SFDiscard].

    SD254: [origin_sd10]: [OriginEv => SD10pos] for every back end.
    SDII-F33: the content clause is not used; [ConsumptionOrigin] (one
    source per read, distinct sources) is SD 1.0 with no empty read
    ([consumption_iff]).  The consumption spans are rebuilt from the
    lengths a reader reports ([rends]); for an abstract reader whose rest
    is any byte string they are a length observation, and reading them as
    the bytes really consumed needs the rest to be a suffix of the input.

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

(** ** SD254: event origin gives SD 1.0

    [origin_sd10]: [OriginEv => SD10pos], with no premise on the back end.
    A read with a single source has bytes, so reads are not empty; a
    non-empty read consumes bytes the writes produced ([rends_bound]); a
    read with a single source lies inside that write ([within]); reads
    follow each other, so with distinct sources read [j] has source [j]
    and every read but the last ends where its write ends
    ([origin_aligned]), which is [SCChar.Aligned].  Each SD 1.0 violation
    is therefore an origin violation ([sd10_violation_origin]).  The
    converse fails for the content clause alone ([sd10_not_origin]). *)

Definition srcs_l (cs es : list nat) (j : nat) : list nat :=
  filter (fun i => ovl (prev cs i) (nth i cs 0) (prev es j) (nth j es 0)) (seq 0 (length cs)).

Lemma srcs_srcs_l ws be fuel j : srcs ws be fuel j = srcs_l (cums 0 ws) (pi_ends ws be fuel) j.
Proof. reflexivity. Qed.

Lemma cover cs x : forall n, n < length cs -> x < nth n cs 0 -> exists i, i <= n /\ prev cs i <= x /\ x < nth i cs 0.
Proof.
  induction n as [|n IH]; intros L X; [exists 0; cbn [prev]; split; [lia|split; [lia|exact X]]|].
  destruct (Nat.lt_ge_cases x (nth n cs 0)) as [Y|Y].
  - destruct (IH ltac:(lia) Y) as (i & Li & A & B). exists i. split; [lia|split; assumption].
  - exists (S n). cbn [prev]. split; [lia|split; assumption].
Qed.

Lemma srcs_l_one cs es j i : srcs_l cs es j = [i] ->
  i < length cs /\ ovl (prev cs i) (nth i cs 0) (prev es j) (nth j es 0) = true /\
  forall i', i' < length cs -> ovl (prev cs i') (nth i' cs 0) (prev es j) (nth j es 0) = true -> i' = i.
Proof.
  unfold srcs_l. intros E. assert (Ii : In i [i]) by (left; reflexivity). rewrite <- E in Ii.
  apply filter_In in Ii as [Ii O]. apply in_seq in Ii. split; [lia|split; [exact O|]].
  intros i' L O'. assert (I' : In i' (filter (fun i => ovl (prev cs i) (nth i cs 0) (prev es j) (nth j es 0)) (seq 0 (length cs))))
    by (apply filter_In; split; [apply in_seq; lia|exact O']).
  rewrite E in I'. destruct I' as [->|[]]; reflexivity.
Qed.

Lemma within cs es j i : srcs_l cs es j = [i] -> nth j es 0 <= prev cs (length cs) ->
  i < length cs /\ prev cs i <= prev es j /\ prev es j < nth j es 0 /\ nth j es 0 <= nth i cs 0.
Proof.
  intros E B. destruct (srcs_l_one cs es j i E) as (L & O & U). unfold ovl in O. apply Nat.ltb_lt in O.
  set (a := prev es j) in *. set (b := nth j es 0) in *.
  assert (T : prev cs (length cs) = nth (length cs - 1) cs 0) by (destruct (length cs) as [|n] eqn:N; [lia|cbn [prev]; f_equal; lia]).
  assert (Ab : a < b) by lia.
  destruct (cover cs a (length cs - 1) ltac:(lia) ltac:(lia)) as (i1 & L1 & A1 & B1).
  assert (I1 : i1 = i) by (apply U; [lia|unfold ovl; apply Nat.ltb_lt; lia]).
  destruct (cover cs (b - 1) (length cs - 1) ltac:(lia) ltac:(lia)) as (i2 & L2 & A2 & B2).
  assert (I2 : i2 = i) by (apply U; [lia|unfold ovl; apply Nat.ltb_lt; lia]).
  subst i1 i2. split; [exact L|split; [exact A1|split; [exact Ab|lia]]].
Qed.

Lemma origin_aligned cs es : Incr cs ->
  (forall j, j < length es -> nth j es 0 <= prev cs (length cs)) ->
  (forall j, j < length es -> exists i, srcs_l cs es j = [i]) ->
  (forall j k i, j < length es -> k < length es -> srcs_l cs es j = [i] -> srcs_l cs es k = [i] -> j = k) ->
  Aligned cs es.
Proof.
  intros I B Sg U.
  assert (P : forall j, j < length es -> srcs_l cs es j = [j]).
  { induction j as [|m IH]; intros Lj; destruct (Sg _ Lj) as (i & Ei);
      destruct (within cs es _ i Ei (B _ Lj)) as (Li & A & Ab & Bi).
    - cbn [prev] in A. assert (i = 0) by (apply (prev_inj cs I); [exact Li|lia|cbn [prev]; lia]). subst i. exact Ei.
    - specialize (IH ltac:(lia)). destruct (within cs es m m IH (B m ltac:(lia))) as (Lm & Am & Abm & Bm).
      cbn [prev] in A, Ab. assert (N : i <> m) by (intros ->; pose proof (U (S m) m m Lj ltac:(lia) Ei IH); lia).
      destruct (Nat.lt_trichotomy i (S m)) as [Lt|[->|Gt]]; [|exact Ei|].
      + pose proof (nth_le_prev cs I i m ltac:(lia) Lm). lia.
      + pose proof (prev_lt cs I (S m) i Gt Li) as Q. cbn [prev] in Q. lia. }
  split; [|split].
  - destruct (length es) as [|n] eqn:N; [lia|]. destruct (within cs es n n (P n ltac:(lia)) (B n ltac:(lia))) as (L & _). lia.
  - intros j Lj. destruct (within cs es j j (P j ltac:(lia)) (B j ltac:(lia))) as (_ & _ & _ & Bj).
    destruct (within cs es (S j) (S j) (P _ Lj) (B _ Lj)) as (_ & A & _). cbn [prev] in A. lia.
  - intros j Lj. destruct (within cs es j j (P j Lj) (B j Lj)) as (_ & _ & _ & Bj). exact Bj.
Qed.

(** What a reader consumes, as long as each read consumes a byte, stays in the bytes it was given. *)
Definition prevo (off : nat) (l : list nat) (k : nat) : nat := match k with 0 => off | S k => nth k l 0 end.

Lemma rends_bound be : forall fuel off x j, j < length (rends be fuel off x) ->
  (forall k, k <= j -> prevo off (rends be fuel off x) k < nth k (rends be fuel off x) 0) ->
  nth j (rends be fuel off x) 0 <= off + length x.
Proof.
  induction fuel as [|f IH]; intros off x j L P; cbn [rends] in *; [cbn in L; lia|].
  destruct (be x) as [[[[a b] c] r]|]; [|cbn in L; lia].
  pose proof (P 0 ltac:(lia)) as P0. cbn [prevo nth] in P0.
  destruct j as [|j]; cbn [nth]; [lia|]. cbn [length] in L.
  pose proof (IH (off + (length x - length r)) r j ltac:(lia)) as H.
  assert (H' : nth j (rends be f (off + (length x - length r)) r) 0 <= off + (length x - length r) + length r).
  { apply H. intros k Lk. pose proof (P (S k) ltac:(lia)) as Pk. cbn [prevo nth] in Pk.
    destruct k as [|k]; cbn [prevo]; exact Pk. }
  lia.
Qed.

Lemma prev_cons x t : prev (x :: t) (length (x :: t)) = match t with [] => x | _ => prev t (length t) end.
Proof. destruct t; reflexivity. Qed.

Lemma cums_last ws : forall off, ws <> [] -> prev (cums off ws) (length (cums off ws)) = off + length (qstream ws).
Proof.
  induction ws as [|w ws IH]; intros off N; [contradiction|].
  cbn [cums]. rewrite prev_cons. destruct ws as [|w' ws'].
  - cbn. rewrite app_nil_r. reflexivity.
  - specialize (IH (off + length (qw_bytes w)) ltac:(discriminate)). cbn [cums] in IH |- *. rewrite IH.
    unfold qstream. cbn [flat_map]. rewrite !length_app. lia.
Qed.

(** SDII-F33: the proof uses two of [OriginEv]'s clauses only: one source
    per read, and distinct sources.  [ConsumptionOrigin] is those two. *)
Definition ConsumptionOrigin ws be fuel : Prop :=
  (forall j, j < length (pi_ends ws be fuel) -> exists i, srcs ws be fuel j = [i]) /\
  (forall j k i, j < length (pi_ends ws be fuel) -> k < length (pi_ends ws be fuel) ->
     srcs ws be fuel j = [i] -> srcs ws be fuel k = [i] -> j = k).

Lemma origin_consumption ws be fuel : OriginEv ws be fuel -> ConsumptionOrigin ws be fuel.
Proof. intros [Sx U]. split; [|exact U]. intros j Lj. destruct (Sx j Lj) as (i & E & _). exists i. exact E. Qed.

Theorem consumption_sd10 ws be fuel : ConsumptionOrigin ws be fuel -> SD10pos ws be fuel.
Proof.
  intros [Sx U]. apply sd10_aligned. set (es := pi_ends ws be fuel). set (cs := cums 0 ws).
  assert (S' : forall j, j < length es -> exists i, srcs_l cs es j = [i]) by exact Sx.
  assert (Pos : forall j, j < length es -> prev es j < nth j es 0).
  { intros j Lj. destruct (S' j Lj) as (i & E). destruct (srcs_l_one cs es j i E) as (_ & O & _).
    unfold ovl in O. apply Nat.ltb_lt in O. lia. }
  apply origin_aligned; [apply cums_incr| |exact S'|exact U].
  intros j Lj. pose proof (rends_bound be fuel 0 (qstream ws) j Lj) as R. fold (pi_ends ws be fuel) in R. fold es in R.
  assert (Q : prev cs (length cs) = length (qstream ws)).
  { subst cs. destruct ws as [|w ws']; [|apply cums_last; discriminate]. exfalso.
    destruct (S' j Lj) as (i & Ei). unfold srcs_l in Ei. cbn in Ei. discriminate Ei. }
  rewrite Q. apply R. intros k Lk. destruct k; cbn [prevo]; [apply (Pos 0); lia|apply (Pos (S k)); lia].
Qed.

Corollary sd10_violation_consumption ws be fuel : ~ SD10 ws be fuel -> ~ ConsumptionOrigin ws be fuel.
Proof. intros N O. apply N, sd10_of_pos, consumption_sd10, O. Qed.

Theorem origin_sd10 ws be fuel : OriginEv ws be fuel -> SD10pos ws be fuel.
Proof. intros O. apply consumption_sd10, origin_consumption, O. Qed.

Corollary sd10_violation_origin ws be fuel : ~ SD10 ws be fuel -> ~ OriginEv ws be fuel.
Proof. intros N O. apply N, sd10_of_pos, origin_sd10, O. Qed.

(** What SD 1.0 is, on [pi]: [ConsumptionOrigin] is SD 1.0 with no empty read. *)
Definition NonEmpty ws be fuel : Prop :=
  forall j, j < length (pi_ends ws be fuel) -> prev (pi_ends ws be fuel) j < nth j (pi_ends ws be fuel) 0.

Lemma srcs_inside cs j b : Incr cs -> j < length cs -> prev cs j < b -> b <= nth j cs 0 ->
  filter (fun i => ovl (prev cs i) (nth i cs 0) (prev cs j) b) (seq 0 (length cs)) = [j].
Proof.
  intros I L A B. rewrite (filter_ext_in _ (fun i => i =? j)).
  - rewrite filter_eq_seq. destruct (Nat.ltb_spec j (length cs)); [reflexivity|lia].
  - intros i Hi. apply in_seq in Hi. unfold ovl. pose proof (I i ltac:(lia)).
    destruct (Nat.lt_trichotomy i j) as [Lt|[->|Gt]].
    + pose proof (nth_le_prev cs I i j Lt L). destruct (Nat.eqb_spec i j); [lia|]. apply Nat.ltb_ge. lia.
    + rewrite Nat.eqb_refl. apply Nat.ltb_lt. lia.
    + pose proof (nth_le_prev cs I j i Gt ltac:(lia)). destruct (Nat.eqb_spec i j); [lia|]. apply Nat.ltb_ge. lia.
Qed.

Theorem consumption_iff ws be fuel : ConsumptionOrigin ws be fuel <-> SD10pos ws be fuel /\ NonEmpty ws be fuel.
Proof.
  split.
  - intros C. split; [exact (consumption_sd10 ws be fuel C)|]. intros j Lj. destruct (proj1 C j Lj) as (i & E).
    rewrite srcs_srcs_l in E. destruct (srcs_l_one _ _ j i E) as (_ & O & _). unfold ovl in O. apply Nat.ltb_lt in O. lia.
  - intros [S N]. apply sd10_aligned in S as (La & Aa & Ba). pose proof (cums_incr ws 0) as I.
    assert (St : forall j, j < length (pi_ends ws be fuel) -> prev (pi_ends ws be fuel) j = prev (cums 0 ws) j).
    { intros [|m] Lm; [reflexivity|]. cbn [prev]. apply Aa. exact Lm. }
    assert (Sj : forall j, j < length (pi_ends ws be fuel) -> srcs ws be fuel j = [j]).
    { intros j Lj. unfold srcs. rewrite (St j Lj). pose proof (N j Lj) as Nj. rewrite (St j Lj) in Nj.
      apply srcs_inside; [exact I|lia|exact Nj|exact (Ba j Lj)]. }
    split.
    + intros j Lj. exists j. exact (Sj j Lj).
    + intros j k i Lj Lk A B. rewrite (Sj j Lj) in A. rewrite (Sj k Lk) in B. congruence.
Qed.

(** An empty last read: SD 1.0 holds, [ConsumptionOrigin] does not. *)
Definition be_stay : backend := fun x => if length x =? 26 then Some ([], [], [], x) else None.

Theorem sd10_empty_read : SD10pos [w_get] be_stay 1 /\ ~ ConsumptionOrigin [w_get] be_stay 1.
Proof.
  assert (E : pi_ends [w_get] be_stay 1 = [0]) by (vm_compute; reflexivity).
  split.
  - apply sd10_aligned. assert (Ec : cums 0 [w_get] = [26]) by (vm_compute; reflexivity). rewrite E, Ec.
    split; [cbn; lia|]. split; [intros j L; cbn in L; lia|intros j L; cbn in L; destruct j as [|j]; [cbn; lia|lia]].
  - intros [H _]. destruct (H 0) as (i & Ei); [rewrite E; cbn; lia|].
    assert (S0 : srcs [w_get] be_stay 1 0 = []) by (vm_compute; reflexivity). rewrite S0 in Ei. discriminate Ei.
Qed.

(** The converse fails: a reader that takes each write exactly (SD 1.0)
    and reports an empty method and target has no origin for what it
    processes. *)
Definition be_blank : backend := fun x => if length x =? 26 then Some ([], [], [], []) else None.

Theorem sd10_not_origin : SD10pos [w_get] be_blank 1 /\ ~ OriginEv [w_get] be_blank 1 /\ srcs [w_get] be_blank 1 0 = [0].
Proof.
  assert (S0 : srcs [w_get] be_blank 1 0 = [0]) by (vm_compute; reflexivity).
  split; [|split; [|exact S0]].
  - apply sd10_aligned. assert (E : pi_ends [w_get] be_blank 1 = [26]) by (vm_compute; reflexivity).
    assert (Ec : cums 0 [w_get] = [26]) by (vm_compute; reflexivity). rewrite E, Ec.
    split; [cbn; lia|]. split; [intros j L; cbn in L; lia|intros j L; cbn in L; destruct j as [|j]; [cbn; lia|lia]].
  - intros [H _]. destruct (H 0) as (i & E & C); [vm_compute; lia|]. rewrite S0 in E. injection E as <-.
    vm_compute in C. discriminate C.
Qed.

(** The content clause is not implied: [be_blank] has the consumption
    origin and reports content no write had. *)
Theorem consumption_not_origin : ConsumptionOrigin [w_get] be_blank 1 /\ ~ OriginEv [w_get] be_blank 1.
Proof.
  destruct sd10_not_origin as (S & N & _). split; [|exact N]. apply consumption_iff. split; [exact S|].
  intros j Lj. assert (E : pi_ends [w_get] be_blank 1 = [26]) by (vm_compute; reflexivity).
  rewrite E in Lj |- *. cbn in Lj. destruct j as [|j]; [cbn; lia|lia].
Qed.

(** ** A candidate that lets the last read consume more ([OriginEvD])

    SDII-F30: this is *not* a discard event.  The PAIR model has no close,
    no drop, no record of which bytes were processed, and no difference
    between a reader that stopped and fuel that ran out: the last read of
    [pi] is where the computation stops, not a close.  [OriginEvD] lets
    the last observed read consume bytes of later writes, nothing more.
    SDII-F31: it also states start agreement ([prev cs i = prev es j]) and
    distinct starts outright, which are close to SD 1.0's own anchors; so
    that [Hidden] and [DupRead] witnesses fail it ([hidden_not_d],
    [dupread_not_d], two executions, not a general theorem) comes partly
    from the definition.  The discard-aware standard is stated on HS's
    events instead, in [SFDiscard.ProcOrigin].

    [origin_d]: [OriginEv => OriginEvD].  [close_origin_d]: SC's [be_close]
    meets it and violates SD 1.0 ([SCPair.sdpair_not_sd10]). *)
Definition OriginEvD ws be fuel : Prop :=
  (forall j, j < length (pi_ends ws be fuel) ->
     exists i, i < length ws /\ prev (cums 0 ws) i = prev (pi_ends ws be fuel) j /\
       nth j (proc ws be fuel) o0 = nth i (sent ws) o0 /\
       forall i', In i' (srcs ws be fuel j) -> i' = i \/ (i < i' /\ S j = length (pi_ends ws be fuel))) /\
  (forall j k, j < length (pi_ends ws be fuel) -> k < length (pi_ends ws be fuel) ->
     prev (pi_ends ws be fuel) j = prev (pi_ends ws be fuel) k -> j = k).

Lemma origin_src ws be fuel : OriginEv ws be fuel -> forall j, j < length (pi_ends ws be fuel) -> srcs ws be fuel j = [j].
Proof.
  intros [Sx U]. set (es := pi_ends ws be fuel). set (cs := cums 0 ws).
  assert (Sg : forall j, j < length es -> exists i, srcs_l cs es j = [i]) by (intros j Lj; destruct (Sx j Lj) as (i & E & _); exists i; exact E).
  assert (Pos : forall j, j < length es -> prev es j < nth j es 0).
  { intros j Lj. destruct (Sg j Lj) as (i & E). destruct (srcs_l_one cs es j i E) as (_ & O & _).
    unfold ovl in O. apply Nat.ltb_lt in O. lia. }
  assert (B : forall j, j < length es -> nth j es 0 <= prev cs (length cs)).
  { intros j Lj. pose proof (rends_bound be fuel 0 (qstream ws) j Lj) as R. fold (pi_ends ws be fuel) in R. fold es in R.
    assert (Q : prev cs (length cs) = length (qstream ws)).
    { subst cs. destruct ws as [|w ws']; [|apply cums_last; discriminate]. exfalso.
      destruct (Sg j Lj) as (i & Ei). unfold srcs_l in Ei. cbn in Ei. discriminate Ei. }
    rewrite Q. apply R. intros k Lk. destruct k; cbn [prevo]; [apply (Pos 0); lia|apply (Pos (S k)); lia]. }
  pose proof (cums_incr ws 0) as I. fold cs in I.
  induction j as [|m IH]; intros Lj; destruct (Sg _ Lj) as (i & Ei);
    destruct (within cs es _ i Ei (B _ Lj)) as (Li & A & Ab & Bi).
  - cbn [prev] in A. assert (i = 0) by (apply (prev_inj cs I); [exact Li|lia|cbn [prev]; lia]). subst i. exact Ei.
  - specialize (IH ltac:(lia)). destruct (within cs es m m IH (B m ltac:(lia))) as (Lm & Am & Abm & Bm).
    cbn [prev] in A, Ab. assert (N : i <> m) by (intro Q; subst i; pose proof (U (S m) m m Lj (Nat.lt_trans _ _ _ (Nat.lt_succ_diag_r m) Lj) Ei IH); lia).
    destruct (Nat.lt_trichotomy i (S m)) as [Lt|[->|Gt]]; [|exact Ei|].
    + pose proof (nth_le_prev cs I i m ltac:(lia) Lm). lia.
    + pose proof (prev_lt cs I (S m) i Gt Li) as Q. cbn [prev] in Q. lia.
Qed.

Theorem origin_d ws be fuel : OriginEv ws be fuel -> OriginEvD ws be fuel.
Proof.
  intros O. pose proof (origin_src ws be fuel O) as P. pose proof (proj1 (sd10_aligned ws be fuel) (origin_sd10 ws be fuel O)) as (La & Aa & _).
  pose proof (cums_incr ws 0) as I. assert (Lc : length (cums 0 ws) = length ws) by apply length_cums.
  assert (Lj' : forall j, j < length (pi_ends ws be fuel) -> j < length ws) by (intros j Lj; lia).
  assert (St : forall j, j < length (pi_ends ws be fuel) -> prev (cums 0 ws) j = prev (pi_ends ws be fuel) j).
  { intros [|m] Lm; [reflexivity|]. cbn [prev]. symmetry. apply Aa. exact Lm. }
  split.
  - intros j Lj. exists j. split; [exact (Lj' j Lj)|]. split; [exact (St j Lj)|]. split.
    + destruct (proj1 O j Lj) as (i & E & C). rewrite (P j Lj) in E. injection E as <-. exact C.
    + intros i' Ii. rewrite (P j Lj) in Ii. destruct Ii as [<-|[]]. left. reflexivity.
  - intros j k Lj Lk E. rewrite <- (St j Lj), <- (St k Lk) in E. apply (prev_inj _ I); [rewrite Lc; exact (Lj' j Lj)|rewrite Lc; exact (Lj' k Lk)|exact E].
Qed.

Theorem close_origin_d : OriginEvD [w_get; w_get] be_close 3 /\ ~ SD10 [w_get; w_get] be_close 3.
Proof.
  assert (Ee : pi_ends [w_get; w_get] be_close 3 = [52]) by (vm_compute; reflexivity).
  assert (S0 : srcs [w_get; w_get] be_close 3 0 = [0; 1]) by (vm_compute; reflexivity).
  assert (C0 : nth 0 (proc [w_get; w_get] be_close 3) o0 = nth 0 (sent [w_get; w_get]) o0) by (vm_compute; reflexivity).
  split; [|exact (proj2 (proj2 overread_safe))]. split.
  - intros j Lj. rewrite Ee in Lj. cbn in Lj. assert (j = 0) by lia. subst j. exists 0.
    split; [cbn; lia|]. split; [rewrite Ee; reflexivity|]. split; [exact C0|].
    intros i' Ii. rewrite S0 in Ii. rewrite Ee. destruct Ii as [<-|[<-|[]]]; [left; reflexivity|right; cbn; lia].
  - intros j k Lj Lk _. rewrite Ee in Lj, Lk. cbn in Lj, Lk. lia.
Qed.

Theorem hidden_not_d : ~ OriginEvD [w_get; w_get] be_hid 2.
Proof.
  intros [H _]. destruct (H 1) as (i & Li & St & _); [vm_compute; lia|].
  assert (E : prev (pi_ends [w_get; w_get] be_hid 2) 1 = 25) by (vm_compute; reflexivity). rewrite E in St.
  cbn in Li. destruct i as [|[|i]]; [cbn in St; discriminate St|vm_compute in St; discriminate St|lia].
Qed.

Theorem dupread_not_d : ~ OriginEvD [w_get; w_get] be_dup 2.
Proof.
  intros [_ U]. assert (E : pi_ends [w_get; w_get] be_dup 2 = [0; 0]) by (vm_compute; reflexivity).
  pose proof (U 0 1) as Q. rewrite E in Q. specialize (Q ltac:(cbn; lia) ltac:(cbn; lia) eq_refl). discriminate Q.
Qed.
