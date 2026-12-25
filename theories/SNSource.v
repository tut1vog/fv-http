(** * SD341 to SD343 (file SNSource): where a message comes from, an end
    before the reading is over, and whom a response goes to

    SD-II-N, third round (docs/sd-ii-n-v3.md).  The question: when a
    component stops before it has read everything, when has a violation
    happened, and when is the run only not over?

    SD341, the sources of [R1p].  A record is well formed ([WFrec]) when
    each side reads or writes one octet after the other from the start
    ([Contig]), no message is empty ([NonEmptyReads]) and nothing is read
    that was not written ([Within]).  On such a record a failure of [R1p]
    is one of two boundary facts ([r1p_boundary]), and each of them fails
    [R1p] ([boundary_r1p]):
    - [SLHist.StartInside] (PH-01): a read starts strictly inside a write;
    - [Straddles]: a read runs over the start of a write (it holds every
      [SLHist.OneOverTwo], PH-40: [over_straddles]).
    The four kinds of [SMCore.r1p_violation] (an extra read, a start away
    from a boundary, a read into the next message, a read that stops early
    and is not the last) all come to these two.  What else [R1p] rejects
    is a record no sequential reader or writer makes: an empty read
    ([empty_spurious]), a read that skips octets ([skip_spurious]), a read
    of octets nobody wrote ([unwritten_spurious]), the same octets read
    twice ([twice_spurious]) or written twice ([dup_spurious]).

    SD342, the last read.  [NonEmptyReads] is a condition on the record
    (HF reads take at least one octet, [SMCore.h1_nonempty]); without it
    the characterization fails ([empty_spurious]).  A last read that stops
    early is decided by what the reader does next, which HF says when it
    reads ([HFServerRead.ServerThen]): it reads the next message from where
    it is ([Next]), or reads no more ([Stop]).  [cl_of]: [R1t] with its
    flag taken from that decision, not from a close seen in the record.
    - [next_partial]: with [Next], whatever it reads next starts inside
      the write: the violation is fixed when the read is made;
    - [cut_open]: the record alone does not decide: [R1p] holds, its two
      continuations are a legitimate end and a violation;
    - [cut_close]: the early response of [SMCore.early_close], cut before
      the close: the flag "closed" rejects it, the decision [Stop] accepts
      it;
    - [r1p_prefix]: [R1p] holds of every cut of a record it holds of, so it
      cannot see the violation of [cut_open].
    [drain_counted]: what a reader drains of a refused message
    ([HFServerRead.ST_drain], [ST_passed]) must count as read, or [R1p]
    rejects a legitimate run.

    [R1d] is [R1t] with that flag; PH-01, PH-09, PH-23 and PH-40 still
    fail it ([r1d_hist]).

    SD343, the responses.  [r7p_of_parts]: [R1p] on both sides, the server
    answering in the order it read ([H1Joint.ServerOrder], RFC 9112 §9.3)
    and the client taking the same responses as final
    ([H1Joint.ClientFinal]) give [R7p]; so a failure of [R7p] under [R1p]
    is one of these two ([r7p_parts]).  The three cases of
    [SMCore.r7p_violation3]:
    - a response for no read ([orphan_order]): the server broke the order,
      or the record left out a read; a refusal is a read of its own
      ([refuse_counted]);
    - a response the client gives to no request: a cut never makes one,
      [R7p] holds of every cut ([r7p_prefix]); undelivered and closed are
      not violations;
    - a response given to another request: [interim_misread], the client
      takes an interim response as final, and the final response of the
      first request goes to the second.  [interim_ok]: read as interim, it
      is fine. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes H1Joint SLHist SMCore.
From FvHttp Require HFServerRead HIHttp.
Import ListNotations.

Local Abbreviation d0 := (0, 0).
Ltac nd := repeat (constructor; [cbn; intuition discriminate|]); constructor.

(** ** SD341: a well-formed record *)
Definition Contig (l : list span) : Prop :=
  (0 < length l -> fst (nth 0 l d0) = 0) /\ forall j, S j < length l -> snd (nth j l d0) = fst (nth (S j) l d0).
Definition wend (w : list span) : nat := snd (nth (length w - 1) w d0).
Definition Within (w r : list span) : Prop := forall j, j < length r -> snd (nth j r d0) <= wend w.
Definition WFrec (w r : list span) : Prop := Contig w /\ NonEmptyReads w /\ Contig r /\ NonEmptyReads r /\ Within w r.

Definition Straddles (w r : list span) : Prop :=
  exists j k, j < length r /\ k < length w /\ fst (nth j r d0) < fst (nth k w d0) < snd (nth j r d0).

Lemma contig_le l : Contig l -> NonEmptyReads l -> forall i n, i + S n < length l -> snd (nth i l d0) <= fst (nth (i + S n) l d0).
Proof.
  intros [_ C] N i n. induction n as [|n IH]; intros L.
  - rewrite Nat.add_1_r. rewrite (C i ltac:(lia)). lia.
  - pose proof (IH ltac:(lia)) as H. pose proof (N (i + S n) ltac:(lia)) as Ne.
    rewrite (C (i + S n) ltac:(lia)) in Ne. replace (i + S (S n)) with (S (i + S n)) by lia. lia.
Qed.

Lemma contig_excl l : Contig l -> NonEmptyReads l -> Excl l.
Proof. intros C N i j L1 L2. replace j with (i + S (j - i - 1)) by lia. apply (contig_le l C N). lia. Qed.

Lemma excl_nodup l : Excl l -> NonEmptyReads l -> NoDup l.
Proof.
  intros X N. apply (NoDup_nth l d0). intros i j Li Lj E.
  destruct (Nat.lt_trichotomy i j) as [H|[H|H]]; [|exact H|].
  - pose proof (X i j H Lj). pose proof (N i Li). rewrite E in *. lia.
  - pose proof (X j i H Li). pose proof (N j Lj). rewrite E in *. lia.
Qed.

Lemma wend_ge w k : Contig w -> NonEmptyReads w -> k < length w -> snd (nth k w d0) <= wend w.
Proof.
  intros C N L. unfold wend. destruct (Nat.eq_dec k (length w - 1)) as [->|H]; [lia|].
  pose proof (contig_excl w C N k (length w - 1) ltac:(lia) ltac:(lia)). pose proof (N (length w - 1) ltac:(lia)). lia.
Qed.

Lemma least_bad (G : nat -> Prop) (dG : forall n, {G n} + {~ G n}) n :
  (forall j, j < n -> G j) \/ exists j, j < n /\ ~ G j /\ forall i, i < j -> G i.
Proof.
  induction n as [|n IH]; [left; lia|]. destruct IH as [A|(j & L & B & M)].
  - destruct (dG n) as [Y|Nn]; [left; intros j L; destruct (Nat.eq_dec j n); [subst; exact Y|apply A; lia]|].
    right. exists n. split; [lia|split; [exact Nn|exact A]].
  - right. exists j. split; [lia|split; [exact B|exact M]].
Qed.

(** On a well-formed record, a failure of [R1p] is a boundary fact. *)
Theorem r1p_boundary w r : WFrec w r -> ~ R1p w r -> StartInside w r \/ Straddles w r.
Proof.
  intros (Cw & Nw & Cr & Nr & Wi) R. pose proof (contig_excl w Cw Nw) as X. pose proof (excl_nodup w X Nw) as ND.
  set (G := fun j => j < length w /\ Aligned w r j).
  assert (dG : forall j, {G j} + {~ G j}).
  { intros j. unfold G. destruct (lt_dec j (length w)) as [L|L]; [|right; tauto].
    destruct (aligned_dec w r j); [left|right]; tauto. }
  destruct (least_bad G dG (length r)) as [A|(j & Lj & B & M)].
  - exfalso. apply R. split; [exact ND|split; [exact X|split]].
    + destruct (le_dec (length r) (length w)) as [L|L]; [exact L|]. destruct (A (length w) ltac:(lia)) as [L' _]. lia.
    + intros j L. exact (proj2 (A j L)).
  - assert (Fr : forall i, i < j -> nth i r d0 = nth i w d0).
    { intros i L. destruct (M i L) as [Li (F & _ & T)]. specialize (T ltac:(lia)).
      destruct (nth i r d0), (nth i w d0). cbn in *. congruence. }
    assert (Sj : j < length w /\ fst (nth j r d0) = fst (nth j w d0)).
    { destruct j as [|i].
      - destruct Cr as [C0 _]. rewrite (C0 ltac:(lia)). pose proof (Nr 0 Lj) as N0. pose proof (Wi 0 Lj) as W0.
        destruct (Nat.eq_dec (length w) 0) as [E|E].
        + unfold wend in W0. rewrite E in W0. destruct w; [cbn in W0; rewrite (C0 ltac:(lia)) in N0; lia|discriminate E].
        + destruct Cw as [Cw0 _]. rewrite (Cw0 ltac:(lia)). split; [lia|reflexivity].
      - destruct Cr as [_ Cr']. rewrite <- (Cr' i Lj), (Fr i ltac:(lia)). destruct (M i ltac:(lia)) as [Li _].
        destruct (Nat.eq_dec (S i) (length w)) as [E|E].
        + exfalso. pose proof (Nr (S i) Lj) as N1. pose proof (Wi (S i) Lj) as W1. rewrite <- (Cr' i Lj), (Fr i ltac:(lia)) in N1.
          unfold wend in W1. replace (length w - 1) with i in W1 by lia. lia.
        + destruct Cw as [_ Cw']. split; [lia|exact (Cw' i ltac:(lia))]. }
    destruct Sj as [Lw F]. unfold G, Aligned in B.
    destruct (le_dec (snd (nth j r d0)) (snd (nth j w d0))) as [Le|Gt].
    + left. destruct (lt_dec (S j) (length r)) as [Lr|Lr]; [|exfalso; apply B; split; [exact Lw|split; [exact F|split; [exact Le|lia]]]].
      assert (Lt : snd (nth j r d0) < snd (nth j w d0)).
      { destruct (Nat.eq_dec (snd (nth j r d0)) (snd (nth j w d0))) as [E|E]; [|lia].
        exfalso. apply B. split; [exact Lw|split; [exact F|split; [exact Le|intros _; exact E]]]. }
      destruct Cr as [_ Cr']. exists (S j), j. split; [exact Lr|split; [exact Lw|]].
      pose proof (Nr (S j) Lr) as N1. pose proof (Nr j Lj) as N0. rewrite <- (Cr' j Lr) in *. lia.
    + right. assert (Lw' : S j < length w).
      { destruct (lt_dec (S j) (length w)) as [L|L]; [exact L|]. exfalso. pose proof (Wi j Lj) as W.
        unfold wend in W. replace (length w - 1) with j in W by lia. lia. }
      destruct Cw as [_ Cw']. exists j, (S j). split; [exact Lj|split; [exact Lw'|]].
      rewrite <- (Cw' j Lw'). pose proof (Nw j Lw). lia.
Qed.

Theorem straddles_p w r : Excl w -> NonEmptyReads w -> Straddles w r -> ~ R1p w r.
Proof.
  intros X N (j & k & Lj & Lk & A & B) R. destruct (r1p_shape w r j R Lj) as (Lw & F & S & _). rewrite F in A.
  destruct (Nat.lt_trichotomy j k) as [H|[H|H]].
  - pose proof (X j k H Lk). lia.
  - subst. lia.
  - pose proof (X k j H Lw). pose proof (N k Lk). lia.
Qed.

Theorem boundary_r1p w r : Excl w -> NonEmptyReads w -> StartInside w r \/ Straddles w r -> ~ R1p w r.
Proof. intros X N [S|S]; [exact (start_inside_p w r S)|exact (straddles_p w r X N S)]. Qed.

Theorem over_straddles w r : Excl w -> NonEmptyReads w -> OneOverTwo w r -> Straddles w r.
Proof.
  intros X N (j & k0 & k1 & L & Lj & I0 & I1). exists j, k1. split; [exact Lj|split; [lia|]].
  unfold inside in I0, I1. pose proof (X k0 k1 ltac:(lia) ltac:(lia)). lia.
Qed.

(** What [R1p] rejects besides: records no sequential reader or writer makes. *)
Ltac no_fact := intros [(j & k & Lj & Lk & H)|(j & k & Lj & Lk & H)];
  cbn in Lj, Lk; repeat (destruct j as [|j]; [|try (cbn in Lj; lia)]); repeat (destruct k as [|k]; [|try (cbn in Lk; lia)]);
  cbn in H; lia.

Theorem empty_spurious : let w := [(0, 2)] in let r := [(0, 0); (0, 2)] in
  Contig r /\ ~ NonEmptyReads r /\ ~ R1p w r /\ ~ (StartInside w r \/ Straddles w r).
Proof.
  cbn. split; [split; [reflexivity|intros [|j] L; cbn in *; [reflexivity|lia]]|].
  split; [intros N; specialize (N 0 ltac:(cbn; lia)); cbn in N; lia|]. split; [intros (_ & _ & L & _); cbn in L; lia|no_fact].
Qed.

Theorem skip_spurious : let w := [(0, 4); (4, 6)] in let r := [(0, 2); (4, 6)] in
  ~ Contig r /\ ~ R1p w r /\ ~ (StartInside w r \/ Straddles w r).
Proof.
  cbn. split; [intros [_ C]; specialize (C 0 ltac:(cbn; lia)); cbn in C; lia|].
  split; [intros (_ & _ & _ & A); destruct (A 0 ltac:(cbn; lia)) as (_ & _ & T); specialize (T ltac:(cbn; lia)); cbn in T; lia|no_fact].
Qed.

Theorem unwritten_spurious : let w := [(0, 2)] in let r := [(0, 2); (2, 3)] in
  Contig r /\ NonEmptyReads r /\ ~ Within w r /\ ~ R1p w r /\ ~ (StartInside w r \/ Straddles w r).
Proof.
  cbn. split; [split; [reflexivity|intros [|j] L; cbn in *; [reflexivity|lia]]|].
  split; [intros [|[|j]] L; cbn in *; lia|]. split; [intros W; specialize (W 1 ltac:(cbn; lia)); vm_compute in W; lia|].
  split; [intros (_ & _ & L & _); cbn in L; lia|no_fact].
Qed.

Theorem twice_spurious : let w := [(0, 2)] in let r := [(0, 2); (0, 2)] in
  ~ Contig r /\ ~ R1p w r /\ ~ (StartInside w r \/ Straddles w r).
Proof.
  cbn. split; [intros [_ C]; specialize (C 0 ltac:(cbn; lia)); cbn in C; lia|].
  split; [intros (_ & _ & L & _); cbn in L; lia|no_fact].
Qed.

Theorem dup_spurious : let w := [(0, 2); (0, 2)] in let r := [(0, 2)] in
  ~ Contig w /\ ~ R1p w r /\ ~ (StartInside w r \/ Straddles w r).
Proof.
  cbn. split; [intros [_ C]; specialize (C 0 ltac:(cbn; lia)); cbn in C; lia|].
  split; [intros (D & _); inversion D as [|? ? I _]; apply I; left; reflexivity|no_fact].
Qed.

(** ** SD342: the last read, decided by the reader *)

(** HF decides, when it reads, whether it reads on ([HFServerRead.next]).
    [Next] and [Drain] read on (after a drain, from the end of the refused
    message); [Adrift] may read on with no octet known as a beginning, so it
    is taken as reading on; [Stop] reads no more; [Switched] reads no more
    HTTP/1.1. *)
Definition cl_of (n : HFServerRead.next) : bool :=
  match n with HFServerRead.Stop | HFServerRead.Switched _ => true | _ => false end.

Lemma nth_app_r (l l' : list span) n : nth (length l + n) (l ++ l') d0 = nth n l' d0.
Proof. apply app_nth2_plus. Qed.

(** With [Next], the next read starts inside the write the last one
    stopped short of: the violation is fixed when that read is made. *)
Theorem next_partial w r t s : R1p w (r ++ [t]) -> fst t < snd t -> snd t < snd (nth (length r) w d0) ->
  fst s = snd t -> fst s < snd s -> StartInside w (r ++ [t; s]) /\ ~ R1p w (r ++ [t; s]).
Proof.
  intros R Nt Lt Fs Ns. destruct (r1p_shape w (r ++ [t]) (length r) R ltac:(rewrite length_app; cbn; lia)) as (Lw & F & _ & _).
  rewrite <- (Nat.add_0_r (length r)) in F at 1. rewrite nth_app_r in F. cbn in F.
  assert (SI : StartInside w (r ++ [t; s])).
  { exists (S (length r)), (length r). rewrite length_app. cbn. split; [lia|split; [exact Lw|]].
    replace (S (length r)) with (length r + 1) by lia. rewrite nth_app_r. cbn. lia. }
  split; [exact SI|exact (start_inside_p _ _ SI)].
Qed.

(** The record alone does not decide: [R1p] holds; the reader that reads
    no more ends legitimately, the one that reads on violates it. *)
Theorem cut_open : let w := [(0, 4)] in let r := [(0, 2)] in
  R1p w r /\ R1t w r true /\ ~ R1t w r false /\ StartInside w (r ++ [(2, 4)]) /\ ~ R1p w (r ++ [(2, 4)]).
Proof.
  cbn. assert (R : R1p [(0, 4)] [(0, 2)]).
  { split; [repeat constructor; cbn; tauto|]. split; [intros i j L1 L2; cbn in *; lia|].
    split; [cbn; lia|]. intros [|j] L; cbn in L; [|lia]. unfold Aligned. cbn. lia. }
  assert (N : NonEmptyReads [(0, 2)]) by (intros [|j] L; cbn in *; lia).
  split; [exact R|]. split; [split; [exact R|split; [exact N|reflexivity]]|].
  split; [intros (_ & _ & T); specialize (T 0 eq_refl ltac:(cbn; lia)); discriminate T|].
  exact (next_partial [(0, 4)] [] (0, 2) (2, 4) R ltac:(cbn; lia) ltac:(cbn; lia) eq_refl ltac:(cbn; lia)).
Qed.

(** The early response of [SMCore.early_close] before the close is seen:
    the flag of a close seen rejects it; the reader's decision accepts it. *)
Theorem cut_close g d rn :
  ~ DCore02t (HIHttp.hpol HIHttp.hid g d rn) x_er false false e_er /\
  DCore02t (HIHttp.hpol HIHttp.hid g d rn) x_er (cl_of HFServerRead.Stop) false e_er.
Proof. destruct (early_close g d rn) as [A B]. split; [exact B|exact A]. Qed.

(** [R1p] holds of every cut: it cannot see what the reader does next. *)
Theorem r1p_prefix w r k : R1p w r -> R1p w (firstn k r).
Proof.
  intros (N & X & L & A). split; [exact N|split; [exact X|split; [rewrite length_firstn; lia|]]].
  intros j Lj. rewrite length_firstn in Lj. destruct (A j ltac:(lia)) as (F & S & T).
  unfold Aligned. rewrite nth_firstn. destruct (Nat.ltb_spec j k); [|lia].
  split; [exact F|split; [exact S|intros Ls; rewrite length_firstn in Ls; apply T; lia]].
Qed.

(** A refused message the reader drains: counted as read, [R1p] holds;
    counted as the part it took, [R1p] fails. *)
Theorem drain_counted : let w := [(0, 4); (4, 6)] in
  R1p w [(0, 4); (4, 6)] /\ ~ R1p w [(0, 2); (4, 6)].
Proof.
  cbn. split.
  - split; [nd|]. split; [intros [|[|i]] [|[|j]] L1 L2; cbn in *; lia|].
    split; [cbn; lia|]. intros [|[|j]] L; cbn in L; unfold Aligned; cbn; lia.
  - exact (proj1 (proj2 skip_spurious)).
Qed.

(** ** SD343: whom a response goes to *)

Theorem r7p_of_parts x : WF x -> R1p (x_cw x) (x_sr x) -> R1p (x_sw x) (x_cr x) -> ServerOrder x -> ClientFinal x -> R7p x.
Proof.
  intros (Lsw & Lfin & Lcf) Rq Rs So Cf r Lr. pose proof Rs as (_ & _ & Lc & _).
  destruct (serves_below _ _ _ _ So) as [_ Fp].
  assert (Lp : r < length (x_prod x)) by lia.
  set (j := nth r (x_prod x) 0).
  assert (Hj : j < length (x_sr x)) by (apply (proj1 (Forall_forall _ _) Fp), nth_In, Lp).
  pose proof Rq as (_ & _ & Lq & _).
  exists j. split.
  - unfold actualp, resp_srcp. rewrite (at_pos_r1p _ _ r Rs Lr), (nth_error_nth' _ 0 Lp). fold j.
    rewrite (proj2 (Nat.ltb_lt _ _) Hj). exact (at_pos_r1p _ _ j Rq Hj).
  - unfold client. apply (serves_cl _ _ _ _ So); [rewrite Lcf; exact Cf|lia|lia|lia].
Qed.

Theorem r7p_parts x : WF x -> R1p (x_cw x) (x_sr x) -> R1p (x_sw x) (x_cr x) -> ~ R7p x -> ~ (ServerOrder x /\ ClientFinal x).
Proof. intros W Rq Rs N [So Cf]. exact (N (r7p_of_parts x W Rq Rs So Cf)). Qed.

(** A response for no read: the server broke the order. *)
Theorem orphan_order x r : r < length (x_prod x) -> length (x_sr x) <= nth r (x_prod x) 0 -> ~ ServerOrder x.
Proof.
  intros L O So. destruct (serves_below _ _ _ _ So) as [_ Fp].
  pose proof (proj1 (Forall_forall _ _) Fp _ (nth_In _ 0 L)) as H. cbv beta in H. lia.
Qed.

(** A refusal is a read of its own: one request, answered 400.  Left out
    of the reads, the response is for no read. *)
Definition x_ref : jexec := JExec [(0, 4)] [(0, 4)] [0] [true] [(0, 1)] [(0, 1)] [true].
Definition x_ref_lost : jexec := JExec [(0, 4)] [] [0] [true] [(0, 1)] [(0, 1)] [true].

Lemma r1p_one a b : a < b -> R1p [(a, b)] [(a, b)].
Proof.
  intros L. split; [repeat constructor; cbn; tauto|]. split; [intros i j L1 L2; cbn in *; lia|].
  split; [cbn; lia|]. intros [|j] Lj; cbn in Lj; [|lia]. unfold Aligned. cbn. lia.
Qed.

Theorem refuse_counted : R7p x_ref /\ ~ R7p x_ref_lost.
Proof.
  split.
  - apply r7p_of_parts; [repeat split|apply r1p_one; lia|apply r1p_one; lia|repeat constructor; cbn; lia|intros [|r] L; cbn in *; [reflexivity|lia]].
  - intros R. destruct (R 0 ltac:(cbn; lia)) as (i & A & _). vm_compute in A. discriminate A.
Qed.

(** Undelivered or closed: a cut of the responses keeps [R7p]. *)
Definition cut_resp (x : jexec) (k : nat) : jexec :=
  JExec (x_cw x) (x_sr x) (x_prod x) (x_fin x) (x_sw x) (firstn k (x_cr x)) (firstn k (x_cfin x)).

Lemma cl_from_firstn fin k n m r : r < m -> nth r (cl_from (firstn m fin) k n) None = nth r (cl_from fin k n) None.
Proof.
  revert k m r. induction fin as [|f fs IH]; intros k m r L; [destruct m; reflexivity|].
  destruct m as [|m]; [lia|]. cbn [firstn cl_from]. destruct r as [|r]; [reflexivity|]. cbn [nth]. apply IH. lia.
Qed.

Theorem r7p_prefix x k : R7p x -> R7p (cut_resp x k).
Proof.
  intros R r L. cbn [cut_resp x_cr] in L. rewrite length_firstn in L. destruct (R r ltac:(lia)) as (i & A & C).
  exists i. split.
  - rewrite <- A. unfold actualp, resp_srcp, at_pos. cbn [cut_resp x_sw x_cr x_prod x_sr x_cw].
    rewrite nth_firstn. destruct (Nat.ltb_spec r k); [reflexivity|lia].
  - unfold client in *. cbn [cut_resp x_cfin x_cw]. rewrite cl_from_firstn by lia. exact C.
Qed.

(** Interim and final: 100, then 200, for one request. *)
Definition x_100 (cfin : list bool) : jexec :=
  JExec [(0, 1); (1, 2)] [(0, 1); (1, 2)] [0; 0; 1] [false; true; true] [(0, 1); (1, 2); (2, 3)] [(0, 1); (1, 2); (2, 3)] cfin.

Lemma r1p_123 : R1p [(0, 1); (1, 2); (2, 3)] [(0, 1); (1, 2); (2, 3)].
Proof.
  split; [nd|]. split; [intros [|[|[|i]]] [|[|[|j]]] L1 L2; cbn in *; lia|].
  split; [cbn; lia|]. intros [|[|[|j]]] L; cbn in L; unfold Aligned; cbn; lia.
Qed.
Lemma r1p_12 : R1p [(0, 1); (1, 2)] [(0, 1); (1, 2)].
Proof.
  split; [nd|]. split; [intros [|[|i]] [|[|j]] L1 L2; cbn in *; lia|].
  split; [cbn; lia|]. intros [|[|j]] L; cbn in L; unfold Aligned; cbn; lia.
Qed.
Lemma so_100 cfin : ServerOrder (x_100 cfin).
Proof. unfold ServerOrder. cbn. repeat constructor; lia. Qed.

Theorem interim_ok : R7p (x_100 [false; true; true]).
Proof.
  apply r7p_of_parts; [repeat split|exact r1p_12|exact r1p_123|apply so_100|].
  intros [|[|[|r]]] L; cbn in *; [reflexivity..|lia].
Qed.

(** Read as final, the 100 takes the place of the first request; the 200
    of the first request goes to the second. *)
Theorem interim_misread : let x := x_100 [true; true; true] in
  WF x /\ R1p (x_cw x) (x_sr x) /\ R1p (x_sw x) (x_cr x) /\ ServerOrder x /\ ~ ClientFinal x /\
  client x 1 = Some 1 /\ nth 1 (x_prod x) 0 = 0 /\ ~ R7p x.
Proof.
  intros x. split; [repeat split|]. split; [exact r1p_12|]. split; [exact r1p_123|]. split; [apply so_100|].
  split; [intros C; specialize (C 0 ltac:(cbn; lia)); discriminate C|]. split; [reflexivity|]. split; [reflexivity|].
  intros R. destruct (R 1 ltac:(cbn; lia)) as (i & A & C). vm_compute in A, C. injection A as <-. discriminate C.
Qed.

(** ** The candidate and the historical units *)

(** [R1d]: [R1t] with the flag from the reader's decision. *)
Definition R1d (w r : list span) (n : HFServerRead.next) : Prop := R1t w r (cl_of n).

(** PH-01, PH-09, PH-23 (requests), PH-40 (responses) still fail it. *)
Theorem r1d_hist w r n : StartInside w r \/ TwoInOne w r \/ OneOverTwo w r -> ~ R1d w r n.
Proof.
  intros H [R _]. destruct H as [H|[H|H]]; [exact (start_inside_p _ _ H R)|exact (two_in_one_p _ _ H R)|exact (one_over_two_p _ _ H R)].
Qed.
