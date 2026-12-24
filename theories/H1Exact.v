(** * SDII-F17 (file H1Exact): [H1Joint.R1Exact] and SD 1.0

    [H1Joint.R1Exact w r] asks that the reads be exactly the first writes,
    start and end.  SD 1.0 ([SCPair.SD10pos]: [SDTrans.HopSI] and
    [SDGeneric.Exclusive]) asks that each read start where a write starts,
    stay inside it, and that no two reads start at the same place.  The
    two are compared on one carrier: a span is a writer or reader message
    with anchor its start and footprint its bytes ([hop_of]).

    - [r1exact_sd10]: [R1Exact] gives SD 1.0 on spans that are not empty.
      [h1_sd10]: on every run of [H1Joint.H1Exec] both directions satisfy
      SD 1.0.
    - [sd10_early]: SD 1.0 does not give [R1Exact]: one read that ends
      before its write does.  [sd10_reorder]: nor do two reads, each a
      whole write, in the other order.
    - [exact_iff]: on writes and reads given by their ends ([ends_spans];
      the writes increase, consecutive reads do not decrease) [R1Exact] is
      SD 1.0 together with [Full]: the last read reaches the end of its
      write.  This reuses [SCChar.aligned_iff] (SD 1.0 is [Aligned]: every
      read but the last ends where its write ends).
      [pi_r1exact]: on every PAIR execution ([HSDomain.pi]) the same holds
      ([SCChar.sd10_aligned]).

    So [R1Exact] is SD 1.0 plus one requirement on the last read.  Whether
    a security definition must ask for it (a reader that stops in the
    middle of its last message: a close, a reject) is an SD-II-E question
    (SD247); both candidates are kept. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 HSDomain SCPair SCChar H1Joint.
Import ListNotations.

Definition sp0 : nat * nat := (0, 0).

Definition hop_of (w r : list (nat * nat)) : hop nat :=
  Hop (map (fun i => WM i (fst (nth i w sp0)) (iv (fst (nth i w sp0)) (snd (nth i w sp0)))) (seq 0 (length w)))
      (map (fun j => RM (fst (nth j r sp0)) (iv (fst (nth j r sp0)) (snd (nth j r sp0)))) (seq 0 (length r))).

(** SD 1.0 on spans: the positive form [SCPair.SD10pos] on [hop_of]. *)
Definition SD10s (w r : list (nat * nat)) : Prop := HopSI (hop_of w r) /\ Exclusive (hr (hop_of w r)).

Lemma nth_map_seq {X} (f : nat -> X) n j a : nth_error (map f (seq 0 n)) j = Some a -> j < n /\ a = f j.
Proof.
  intros E. assert (L : j < n).
  { assert (N : nth_error (map f (seq 0 n)) j <> None) by congruence. apply nth_error_Some in N.
    rewrite length_map, length_seq in N. exact N. }
  split; [exact L|]. rewrite nth_error_map, nth_error_seq in E. destruct (Nat.ltb_spec j n); [|lia].
  cbn in E. injection E as <-. reflexivity.
Qed.

Theorem r1exact_sd10 w r : Forall (fun s => fst s < snd s) w -> R1Exact w r -> SD10s w r.
Proof.
  intros Ne (Nd & X & k & Lk & ->). split.
  - intros m Hm. cbn [hop_of hr] in Hm. apply in_map_iff in Hm as (j & <- & Hj). apply in_seq in Hj.
    rewrite length_firstn in Hj. rewrite nth_firstn. destruct (Nat.ltb_spec j k); [|lia].
    exists (WM j (fst (nth j w sp0)) (iv (fst (nth j w sp0)) (snd (nth j w sp0)))). split.
    + cbn [hop_of hw]. apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. lia.
    + split; [reflexivity|]. intros u U. exact U.
  - intros j l a b Ea Eb E. cbn [hop_of hr] in Ea, Eb.
    apply nth_map_seq in Ea as (Lj & ->). apply nth_map_seq in Eb as (Ll & ->). cbn [r_anchor] in E.
    rewrite length_firstn in Lj, Ll. rewrite !nth_firstn in E.
    destruct (Nat.ltb_spec j k), (Nat.ltb_spec l k); try lia.
    assert (Nj := proj1 (Forall_nth _ _) Ne j sp0 ltac:(lia)).
    assert (Nl := proj1 (Forall_nth _ _) Ne l sp0 ltac:(lia)).
    destruct (Nat.lt_trichotomy j l) as [L|[L|L]]; [|exact L|].
    + pose proof (X j l L ltac:(lia)). cbn in Nj. unfold sp0 in *. lia.
    + pose proof (X l j L ltac:(lia)). cbn in Nl. unfold sp0 in *. lia.
Qed.

Lemma spans_of_nonempty off ls : Forall (fun l => 0 < l) ls -> Forall (fun s => fst s < snd s) (spans_of off ls).
Proof.
  revert off. induction ls as [|l ls IH]; intros off P; cbn; [constructor|]. inversion P; subst.
  constructor; [cbn; lia|apply IH; assumption].
Qed.

(** Both directions of every [H1Exec] run satisfy SD 1.0. *)
Theorem h1_sd10 u : H1Exec u -> SD10s (x_cw (h1x u)) (x_sr (h1x u)) /\ SD10s (x_sw (h1x u)) (x_cr (h1x u)).
Proof.
  intros X. destruct (h1_transport u X) as (_ & A & B & _). split.
  - apply r1exact_sd10; [|exact A]. cbn [h1x x_cw]. apply spans_of_nonempty, spans_pos, qw_bytes_pos.
  - apply r1exact_sd10; [|exact B]. cbn [h1x x_sw]. apply spans_of_nonempty, spans_pos, rw_bytes_pos.
Qed.

(** ** The converse fails *)
Lemma excl_one (a : rmsg nat) : Exclusive [a].
Proof.
  intros [|[|j]] [|[|l]] x y Ex Ey _; cbn in Ex, Ey; try discriminate; reflexivity.
Qed.

(** One read that stops one byte into a two-byte write. *)
Theorem sd10_early : SD10s [(0, 2)] [(0, 1)] /\ ~ R1Exact [(0, 2)] [(0, 1)].
Proof.
  split; [split|].
  - intros m Hm. cbn in Hm. destruct Hm as [<-|[]]. exists (WM 0 0 (iv 0 2)). split; [left; reflexivity|].
    split; [reflexivity|]. unfold iv. cbn. intros u Hu. lia.
  - apply excl_one.
  - intros (_ & _ & k & L & E). cbn in L. destruct k as [|[|k]]; [discriminate E|discriminate E|lia].
Qed.

(** Two reads, each a whole write, in the other order. *)
Theorem sd10_reorder : SD10s [(0, 1); (1, 2)] [(1, 2); (0, 1)] /\ ~ R1Exact [(0, 1); (1, 2)] [(1, 2); (0, 1)].
Proof.
  split; [split|].
  - intros m Hm. cbn in Hm. destruct Hm as [<-|[<-|[]]].
    + exists (WM 1 1 (iv 1 2)). split; [right; left; reflexivity|]. split; [reflexivity|]. intros u Hu. exact Hu.
    + exists (WM 0 0 (iv 0 1)). split; [left; reflexivity|]. split; [reflexivity|]. intros u Hu. exact Hu.
  - intros j l a b Ea Eb E. cbn [hop_of hr] in Ea, Eb.
    apply nth_map_seq in Ea as (Lj & ->). apply nth_map_seq in Eb as (Ll & ->). cbn in Lj, Ll, E.
    destruct j as [|[|j]], l as [|[|l]]; cbn in E; try lia.
  - intros (_ & _ & k & L & E). cbn in L. destruct k as [|[|[|k]]]; cbn in E; try discriminate E; cbn in L; lia.
Qed.

(** ** On consecutive spans: [R1Exact] is SD 1.0 plus a full last read *)
Definition ends_spans (cs : list nat) : list (nat * nat) := map (fun i => (prev cs i, nth i cs 0)) (seq 0 (length cs)).

Lemma length_ends cs : length (ends_spans cs) = length cs.
Proof. unfold ends_spans. rewrite length_map, length_seq. reflexivity. Qed.

Lemma nth_ends cs i : i < length cs -> nth i (ends_spans cs) sp0 = (prev cs i, nth i cs 0).
Proof.
  intros L. apply nth_error_nth. unfold ends_spans. rewrite nth_error_map, nth_error_seq.
  destruct (Nat.ltb_spec i (length cs)); [reflexivity|lia].
Qed.

Lemma hop_ends cs es : hop_of (ends_spans cs) (ends_spans es) = Hop (h1_w cs) (h1_r es es).
Proof.
  unfold hop_of, h1_w, h1_r, ms. rewrite !length_ends. f_equal; apply map_ext_in; intros i Hi; apply in_seq in Hi;
    rewrite nth_ends by lia; reflexivity.
Qed.

Lemma snd_ends cs : map snd (ends_spans cs) = cs.
Proof.
  apply (nth_ext _ _ 0 0); [rewrite length_map, length_ends; reflexivity|]. intros i L.
  rewrite length_map, length_ends in L. rewrite (nth_indep _ _ (snd sp0)) by (rewrite length_map, length_ends; lia).
  rewrite map_nth, nth_ends by exact L. reflexivity.
Qed.

Lemma ends_firstn cs k : ends_spans (firstn k cs) = firstn k (ends_spans cs).
Proof.
  apply (nth_ext _ _ sp0 sp0); [rewrite length_ends, !length_firstn, length_ends; reflexivity|]. intros i L.
  rewrite length_ends, length_firstn in L.
  rewrite (nth_firstn k (ends_spans cs) i sp0). destruct (Nat.ltb_spec i k); [|lia].
  rewrite (nth_ends cs i) by lia. rewrite (nth_ends (firstn k cs) i) by (rewrite length_firstn; lia).
  rewrite (nth_firstn k cs i 0). destruct (Nat.ltb_spec i k); [|lia]. f_equal.
  destruct i as [|i]; [reflexivity|]. cbn [prev]. rewrite nth_firstn. destruct (Nat.ltb_spec i k); [reflexivity|lia].
Qed.

Lemma ends_wf cs : Incr cs -> NoDup (ends_spans cs) /\ Excl (ends_spans cs).
Proof.
  intros I. split.
  - apply (NoDup_nth _ sp0). rewrite length_ends. intros i j Li Lj E. rewrite !nth_ends in E by assumption.
    injection E as E _. exact (prev_inj cs I i j Li Lj E).
  - intros i j L Lj. rewrite length_ends in Lj. rewrite !nth_ends by lia. cbn [fst snd].
    destruct (Nat.eq_dec (S i) j) as [<-|N]; [reflexivity|].
    pose proof (prev_lt cs I (S i) j ltac:(lia) Lj) as P. cbn [prev] in P. lia.
Qed.

(** The last read reaches the end of its write. *)
Definition Full (cs es : list nat) : Prop := forall j, S j = length es -> nth j es 0 = nth j cs 0.

Lemma prefix_aligned cs es : (exists k, k <= length cs /\ es = firstn k cs) <-> Aligned cs es /\ Full cs es.
Proof.
  split.
  - intros (k & Lk & ->). unfold Aligned, Full. rewrite length_firstn. split; [split; [lia|split]|].
    + intros j Lj. rewrite nth_firstn. destruct (Nat.ltb_spec j k); [reflexivity|lia].
    + intros j Lj. rewrite nth_firstn. destruct (Nat.ltb_spec j k); [reflexivity|lia].
    + intros j Lj. rewrite nth_firstn. destruct (Nat.ltb_spec j k); [reflexivity|lia].
  - intros ((L & E & _) & F). exists (length es). split; [exact L|].
    apply (nth_ext _ _ 0 0); [rewrite length_firstn; lia|]. intros j Lj. rewrite nth_firstn.
    destruct (Nat.ltb_spec j (length es)); [|lia].
    destruct (Nat.eq_dec (S j) (length es)) as [D|D]; [apply F, D|apply E; lia].
Qed.

Theorem exact_iff cs es : Incr cs -> NDecr es ->
  R1Exact (ends_spans cs) (ends_spans es) <-> SD10s (ends_spans cs) (ends_spans es) /\ Full cs es.
Proof.
  intros I N. unfold SD10s. rewrite hop_ends, (aligned_iff cs es I N), <- prefix_aligned. split.
  - intros (_ & _ & k & Lk & E). exists k. rewrite length_ends in Lk. split; [exact Lk|].
    rewrite <- (snd_ends es), E, <- ends_firstn, snd_ends. reflexivity.
  - intros (k & Lk & ->). destruct (ends_wf cs I) as [Nd X]. split; [exact Nd|]. split; [exact X|].
    exists k. rewrite length_ends. split; [exact Lk|apply ends_firstn].
Qed.

(** On every PAIR execution: SC's SD 1.0 plus a full last read is [R1Exact]. *)
Corollary pi_r1exact ws be fuel :
  R1Exact (ends_spans (cums 0 ws)) (ends_spans (pi_ends ws be fuel)) <->
  SD10pos ws be fuel /\ Full (cums 0 ws) (pi_ends ws be fuel).
Proof.
  rewrite (exact_iff _ _ (cums_incr ws 0) (pi_ends_ndecr ws be fuel)). unfold SD10s, SD10pos, pi.
  rewrite hop_ends. reflexivity.
Qed.
