(** * ES12 support (file ESBlocks): traces built from levelled counters

    A run is a list of states; each state has counters [lv k] for the
    levels [k < L] (for ES-II: front commits, hop-1 commits, enqueues,
    hop-2 writes, hop-2 commits).  Between two consecutive states every
    counter [k] that grows from [m] to [m'] contributes the blocks
    [(k, m) ... (k, m' - 1)], level by level ([sblk]); the blocks of the
    run are those of its steps in order ([blk]).  A trace is then a
    function of the blocks ([flat_map f (blk ...)]).

    The facts proved here are about blocks only, so each trace built on
    them inherits them:
    - [blk_in]: [(k, j)] is a block iff [k < L] and [j] is below the
      final counter [k];
    - [blk_nodup]: no block occurs twice;
    - [blk_before]: if counter [k] never exceeds counter [k'] ([k' < k]),
      the block [(k', j)] comes before [(k, j)] -- the event of an index
      at a lower level precedes its event at a higher level;
    - [blk_fifo]: at one level the blocks come in increasing order;
    - [tr_before], [tr_unique], [tr_inv], [tr_at]: positions in a trace
      [flat_map f B] from the order and uniqueness of the blocks. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.

(** ** Order in a list *)
Section Before.
  Variable T : Type.
  Definition Before (B : list T) (x y : T) : Prop := exists p m s, B = p ++ x :: m ++ y :: s.

  Lemma before_app_l B C x y : Before B x y -> Before (B ++ C) x y.
  Proof. intros (p & m & s & ->). exists p, m, (s ++ C). rewrite <- app_assoc. cbn. rewrite <- app_assoc. reflexivity. Qed.

  Lemma before_app_r B C x y : Before C x y -> Before (B ++ C) x y.
  Proof. intros (p & m & s & ->). exists (B ++ p), m, s. rewrite <- app_assoc. reflexivity. Qed.

  Lemma before_cross B C x y : In x B -> In y C -> Before (B ++ C) x y.
  Proof.
    intros Ix Iy. apply in_split in Ix as (p & s1 & ->). apply in_split in Iy as (m & s2 & ->).
    exists p, (s1 ++ m), s2. rewrite <- app_assoc. cbn. rewrite <- app_assoc. reflexivity.
  Qed.

  Lemma split_unique (B p p' s s' : list T) x : NoDup B -> B = p ++ x :: s -> B = p' ++ x :: s' -> p = p'.
  Proof.
    intros N E E'. rewrite E in N, E'. clear E B. revert p' N E'. induction p as [|a p IH]; intros p' N E.
    - destruct p' as [|b p']; [reflexivity|]. cbn in E. injection E as E1 E2. subst. exfalso.
      cbn in N. apply NoDup_cons_iff in N as [N _]. apply N. apply in_or_app. right. left. reflexivity.
    - destruct p' as [|b p'].
      + cbn in E. injection E as E1 E2. subst. exfalso. cbn in N. apply NoDup_cons_iff in N as [N _]. apply N.
        apply in_or_app. right. left. reflexivity.
      + cbn in E. injection E as -> E. cbn in N. apply NoDup_cons_iff in N as [_ N]. f_equal. exact (IH p' N E).
  Qed.
End Before.
Arguments Before {T}.

(** ** Traces over a list of blocks *)
Section Trace.
  Variables (T Ev : Type) (f : T -> list Ev).
  Local Abbreviation Tr B := (flat_map f B).

  Lemma tr_at B p x s r e : B = p ++ x :: s -> nth_error (f x) r = Some e -> nth_error (Tr B) (length (Tr p) + r) = Some e.
  Proof.
    intros -> E. rewrite flat_map_app. cbn. rewrite nth_error_app2 by lia. replace (length (Tr p) + r - length (Tr p)) with r by lia.
    rewrite nth_error_app1; [exact E|]. apply nth_error_Some. congruence.
  Qed.

  Lemma tr_inv B t e : nth_error (Tr B) t = Some e ->
    exists p x s r, B = p ++ x :: s /\ t = length (Tr p) + r /\ nth_error (f x) r = Some e.
  Proof.
    revert t. induction B as [|x B IH]; intros t Et; [destruct t; discriminate|].
    cbn in Et. destruct (Nat.lt_ge_cases t (length (f x))) as [L|L].
    - rewrite nth_error_app1 in Et by exact L. exists [], x, B, t. auto.
    - rewrite nth_error_app2 in Et by exact L. destruct (IH _ Et) as (p & y & s & r & -> & Er & Ey).
      exists (x :: p), y, s, r. split; [reflexivity|]. split; [cbn; rewrite length_app; lia|exact Ey].
  Qed.

  Lemma tr_in B x r e : In x B -> nth_error (f x) r = Some e -> exists t, nth_error (Tr B) t = Some e.
  Proof. intros I E. apply in_split in I as (p & s & Eb). eexists. exact (tr_at _ _ _ _ _ _ Eb E). Qed.

  (** If [e] has one producer [x0], an event of a block before [x0] is earlier. *)
  Lemma tr_before B t e x0 x' r' e' : NoDup B -> nth_error (Tr B) t = Some e ->
    (forall x r, nth_error (f x) r = Some e -> x = x0) -> Before B x' x0 -> nth_error (f x') r' = Some e' ->
    exists t', t' < t /\ nth_error (Tr B) t' = Some e'.
  Proof.
    intros N Et P (p1 & m & s1 & Eb) E'. destruct (tr_inv B t e Et) as (p & x & s & r & Eb2 & -> & Ex).
    pose proof (P _ _ Ex) as ->.
    assert (Ep : p = p1 ++ x' :: m) by (apply (split_unique _ B p (p1 ++ x' :: m) s s1 x0 N Eb2); rewrite Eb, <- app_assoc; reflexivity).
    exists (length (Tr p1) + r'). split.
    - subst p. rewrite flat_map_app. cbn. rewrite !length_app. assert (r' < length (f x')) by (apply nth_error_Some; congruence). lia.
    - exact (tr_at _ _ _ _ _ _ Eb E').
  Qed.

  (** If [e] and [e'] have the same producer and offset, they are at the same position. *)
  Lemma tr_unique B t t' e e' x0 r0 : NoDup B -> nth_error (Tr B) t = Some e -> nth_error (Tr B) t' = Some e' ->
    (forall x r, nth_error (f x) r = Some e -> x = x0 /\ r = r0) ->
    (forall x r, nth_error (f x) r = Some e' -> x = x0 /\ r = r0) -> t = t'.
  Proof.
    intros N Et Et' P P'. destruct (tr_inv B t e Et) as (p & x & s & r & Eb & -> & Ex).
    destruct (tr_inv B t' e' Et') as (p' & x' & s' & r' & Eb' & -> & Ex').
    destruct (P _ _ Ex) as (-> & ->). destruct (P' _ _ Ex') as (-> & ->).
    rewrite (split_unique _ B p p' s s' x0 N Eb Eb'). reflexivity.
  Qed.
End Trace.

(** ** Blocks from levelled counters *)
Section Blk.
  Variables (Z : Type) (L : nat) (lv : nat -> Z -> nat).

  Definition lvl (k : nat) (Y Y' : Z) : list (nat * nat) := map (fun j => (k, j)) (seq (lv k Y) (lv k Y' - lv k Y)).
  Definition sblk (Y Y' : Z) : list (nat * nat) := flat_map (fun k => lvl k Y Y') (seq 0 L).

  Fixpoint blk (l : list Z) : list (nat * nat) :=
    match l with
    | Y :: r => match r with Y' :: _ => sblk Y Y' ++ blk r | [] => [] end
    | [] => []
    end.

  Lemma blk_cc a b r : blk (a :: b :: r) = sblk a b ++ blk (b :: r).
  Proof. reflexivity. Qed.

  Lemma blk_snoc l Y Y' : blk (l ++ [Y; Y']) = blk (l ++ [Y]) ++ sblk Y Y'.
  Proof.
    induction l as [|a l IH]; [cbn; rewrite !app_nil_r; reflexivity|].
    destruct l as [|b l].
    - cbn. rewrite !app_nil_r. reflexivity.
    - change ((a :: b :: l) ++ [Y; Y']) with (a :: b :: (l ++ [Y; Y'])).
      change ((a :: b :: l) ++ [Y]) with (a :: b :: (l ++ [Y])).
      rewrite !blk_cc. change (b :: l ++ [Y; Y']) with ((b :: l) ++ [Y; Y']).
      change (b :: l ++ [Y]) with ((b :: l) ++ [Y]). rewrite IH, app_assoc. reflexivity.
  Qed.

  Definition Chn (z : Z) : Prop := forall k, S k < L -> lv (S k) z <= lv k z.

  (** Runs: a history and its last state, counters from zero, monotone,
      chained at every state. *)
  Inductive LRun : list Z -> Z -> Prop :=
  | LR0 z0 : (forall k, lv k z0 = 0) -> Chn z0 -> LRun [] z0
  | LRS h Y Y' : LRun h Y -> (forall k, lv k Y <= lv k Y') -> Chn Y' -> LRun (h ++ [Y]) Y'.

  Lemma chn_trans z k k' : Chn z -> k' <= k -> k < L -> lv k z <= lv k' z.
  Proof.
    intros C L1 L2. induction k as [|k IH]; [replace k' with 0 by lia; lia|].
    destruct (Nat.eq_dec k' (S k)) as [->|N]; [lia|]. specialize (C k L2). specialize (IH ltac:(lia) ltac:(lia)). lia.
  Qed.

  Lemma in_lvl k Y Y' k' j : In (k', j) (lvl k Y Y') <-> k' = k /\ lv k Y <= j < lv k Y'.
  Proof.
    unfold lvl. rewrite in_map_iff. split.
    - intros (j' & E & I). injection E as <- <-. apply in_seq in I. split; [reflexivity|lia].
    - intros (-> & Lj). exists j. split; [reflexivity|]. apply in_seq. lia.
  Qed.

  Lemma in_sblk Y Y' k j : In (k, j) (sblk Y Y') <-> k < L /\ lv k Y <= j < lv k Y'.
  Proof.
    unfold sblk. rewrite in_flat_map. split.
    - intros (k' & Ik & I). apply in_seq in Ik. apply in_lvl in I as (-> & Lj). split; [lia|exact Lj].
    - intros (Lk & Lj). exists k. split; [apply in_seq; lia|]. apply in_lvl. auto.
  Qed.

  Theorem blk_in h Y : LRun h Y -> forall k j, In (k, j) (blk (h ++ [Y])) <-> k < L /\ j < lv k Y.
  Proof.
    induction 1 as [z0 Z0 _|h Y Y' H IH M _]; intros k j.
    - cbn. split; [intros []|]. intros (_ & Lj). rewrite Z0 in Lj. lia.
    - rewrite <- app_assoc. cbn [app]. rewrite blk_snoc, in_app_iff, IH, in_sblk. specialize (M k). split.
      + intros [(Lk & Lj)|(Lk & Lj)]; split; lia.
      + intros (Lk & Lj). destruct (Nat.lt_ge_cases j (lv k Y)); [left|right]; split; lia.
  Qed.

  Lemma nodup_lvl k Y Y' : NoDup (lvl k Y Y').
  Proof.
    unfold lvl. generalize (seq_NoDup (lv k Y' - lv k Y) (lv k Y)). generalize (seq (lv k Y) (lv k Y' - lv k Y)).
    induction l as [|a l IH]; intros N; [constructor|]. apply NoDup_cons_iff in N as [Na N]. cbn. constructor; [|exact (IH N)].
    intros I. apply in_map_iff in I as (b & E & Ib). injection E as ->. exact (Na Ib).
  Qed.

  Lemma nodup_sblk_gen Y Y' n m : NoDup (flat_map (fun k => lvl k Y Y') (seq n m)).
  Proof.
    revert n. induction m as [|m IH]; intros n; [constructor|]. cbn [seq flat_map]. apply NoDup_app; [apply nodup_lvl|apply IH|].
    intros [k j] I1 I2. apply in_lvl in I1 as (-> & _). apply in_flat_map in I2 as (k' & Ik & I2). apply in_seq in Ik.
    apply in_lvl in I2 as (E & _). lia.
  Qed.

  Theorem blk_nodup h Y : LRun h Y -> NoDup (blk (h ++ [Y])).
  Proof.
    intros H. induction H as [z0 _ _|h Y Y' H IH M _]; [constructor|].
    rewrite <- app_assoc. cbn [app]. rewrite blk_snoc. apply NoDup_app; [exact IH|apply nodup_sblk_gen|].
    intros [k j] I1 I2. apply (blk_in h Y H) in I1 as (_ & L1). apply in_sblk in I2 as (_ & L2). lia.
  Qed.

  Lemma sblk_split Y Y' k : k < L ->
    sblk Y Y' = flat_map (fun k => lvl k Y Y') (seq 0 k) ++ lvl k Y Y' ++ flat_map (fun k => lvl k Y Y') (seq (S k) (L - S k)).
  Proof.
    intros Lk. unfold sblk.
    assert (E : seq 0 L = seq 0 k ++ k :: seq (S k) (L - S k))
      by (replace L with (k + S (L - S k)) at 1 by lia; rewrite seq_app; reflexivity).
    rewrite E, flat_map_app. reflexivity.
  Qed.

  Theorem blk_before h Y : LRun h Y -> forall k k' j, k' < k -> In (k, j) (blk (h ++ [Y])) ->
    Before (blk (h ++ [Y])) (k', j) (k, j).
  Proof.
    induction 1 as [z0 _ _|h Y Y' H IH M C]; intros k k' j Lk I; [destruct I|].
    rewrite <- app_assoc in I |- *. cbn [app] in I |- *. rewrite blk_snoc in I |- *. apply in_app_or in I as [I|I].
    - apply before_app_l. exact (IH k k' j Lk I).
    - pose proof I as I'. apply in_sblk in I' as (LL & Lj).
      assert (Lj' : j < lv k' Y') by (pose proof (chn_trans Y' k k' C ltac:(lia) LL); lia).
      destruct (Nat.lt_ge_cases j (lv k' Y)) as [Lo|Hi].
      + apply before_cross; [apply (blk_in h Y H); split; lia|exact I].
      + apply before_app_r. rewrite (sblk_split Y Y' k LL). apply before_cross.
        * apply in_flat_map. exists k'. split; [apply in_seq; lia|]. apply in_lvl. split; [reflexivity|lia].
        * apply in_or_app. left. apply in_lvl. split; [reflexivity|]. apply in_sblk in I; lia.
  Qed.

  Lemma before_map_seq (k a n j j' : nat) : a <= j -> j < j' -> j' < a + n ->
    Before (map (fun x => (k, x)) (seq a n)) (k, j) (k, j').
  Proof.
    intros L1 L2 L3. replace n with ((j' - a) + (n - (j' - a))) by lia. rewrite seq_app, map_app.
    apply before_cross; apply in_map_iff; [exists j|exists j']; (split; [reflexivity|apply in_seq; lia]).
  Qed.

  Theorem blk_fifo h Y : LRun h Y -> forall k j j', j < j' -> In (k, j') (blk (h ++ [Y])) ->
    Before (blk (h ++ [Y])) (k, j) (k, j').
  Proof.
    induction 1 as [z0 _ _|h Y Y' H IH M C]; intros k j j' Lj I; [destruct I|].
    rewrite <- app_assoc in I |- *. cbn [app] in I |- *. rewrite blk_snoc in I |- *. apply in_app_or in I as [I|I].
    - apply before_app_l. exact (IH k j j' Lj I).
    - pose proof I as I'. apply in_sblk in I' as (LL & Lj').
      destruct (Nat.lt_ge_cases j (lv k Y)) as [Lo|Hi].
      + apply before_cross; [apply (blk_in h Y H); split; lia|exact I].
      + apply before_app_r. rewrite (sblk_split Y Y' k LL). apply before_app_r, before_app_l.
        apply before_map_seq; lia.
  Qed.
End Blk.
