(** * IP74, IP80 (attribution part) (file IPPathN): n-hop attribution, paths and their projections

    Intent Preservation (IP), phase IV-C.  Abstract; depends only on IP
    files and Stdlib.  No axiom is used.

    A chain of [S n] segments: [Rs k : Attr] goes from the positions of
    stage [k] to the positions of stage [S k].  Stages are numbered as in
    SDTransMulti (stage [k] is hop [k]); the recursion peels off the
    last segment, as SDTransMulti.Path does.

    IP80 (binary), the n-fold composite.
    - [acompN Rs n]: [Rs 0] for [n = 0], [acomp (acompN Rs n') (Rs (S n'))]
      for [n = S n'].
    - [PosPath Rs n i ps k]: an explicit path through the intermediate
      positions [ps] (last intermediate first); [acompN_path]: the
      composite is exactly "some intermediate positions" (the binary
      composite forgets which).
    - [acompN_assoc2]: splitting the chain anywhere gives the same
      composite ([acompN] of a chain of [S (S n)] segments is [acomp] of
      the first [S n] and the last; [acompN_shift]: and also of the first
      and the remaining ones).
    - Closure, each with the exact per-segment hypotheses (stage sizes
      [sz k]): [acompN_srcin], [acompN_dstin], [acompN_wf] (only the
      outer bounds), [acompN_unique], [acompN_excl], [acompN_order] (no
      bound), [acompN_exists] (every intermediate source of a later
      segment is below the size of its stage), [acompN_existsin] (shared
      witness), [acompN_cover] (dually), [acompN_bij].

    IP74, paths that keep the intermediate identities.
    - [Path3 Rs3 n i ws j k]: ternary segments [Rs3 k : Attr3] (source
      position, writer id of the next stage, position of the next
      stage); [ws] lists the (writer id, position) pair of every
      intermediate stage, the last intermediate first; [j] is the last
      writer id, [k] the final position.
    - [E3 Rs3 n i j k := exists ws, Path3 Rs3 n i ws j k]: the end-to-end
      ternary attribution (source, last writer, final position), the
      shape of IPSDBridge.Origin3; [acomp3] is the ternary composite of
      two segments (it keeps only the last writer id) and
      [e3_acomp3]: [E3] of [S n'] segments is [acomp3] of [E3] of the
      first [n'] and the last.
    - Projections: [path3_pos]: forgetting writer ids in a [Path3] gives
      a [PosPath] of the projected segments; [proj3_e3]: the binary
      projection of [E3] is [acompN] of the projected segments.
    - Information loss at n hops (the analogue of IPOrigin3.proj_loses):
      three levels of uniqueness, from the strongest:
      [PathUnique3] (the final position determines the source and the
      whole path, writer ids included), [O3Unique (E3 ...)] (source and
      last writer), [OUnique (acompN ...)] (source).
      [pathunique_segs]: per-segment double uniqueness gives the
      strongest; [pathunique_e3]: the strongest gives the middle one.
      [path_loses]: a chain whose first segment reaches its one middle
      position through two writer ids (IPOrigin3.r3_two) has
      [E3 = r3_diag 1] (all ternary origin properties) and two different
      paths; [pathunique_not_e3]: no extensionally invariant property of
      the end-to-end ternary attribution is equivalent to
      [PathUnique3].  [posunique_segs], [pos_loses]: the binary version
      (per-segment uniqueness gives unique intermediate positions; the
      duplication-merge chain of IPAttrComp.acomp_not_reflect has a
      unique composite and two intermediate positions).
    - [acomp3_o3unique], [acomp3_o3excl], [acomp3_o3exists],
      [acomp3_wunique]: the ternary composite keeps double uniqueness,
      exclusivity, existence (with the middle bound) and, from the last
      segment alone, writer uniqueness. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import IPSeq IPSeqCount IPOrigin3 IPAttrComp.
Import ListNotations.

(** ** IP80: the n-fold binary composite *)
Fixpoint acompN (Rs : nat -> Attr) (n : nat) : Attr :=
  match n with
  | 0 => Rs 0
  | S n' => acomp (acompN Rs n') (Rs (S n'))
  end.

Fixpoint PosPath (Rs : nat -> Attr) (n i : nat) (ps : list nat) (k : nat) : Prop :=
  match n, ps with
  | 0, [] => Rs 0 i k
  | S n', p :: ps' => PosPath Rs n' i ps' p /\ Rs (S n') p k
  | _, _ => False
  end.

Theorem posPath_length Rs n i ps k : PosPath Rs n i ps k -> length ps = n.
Proof.
  revert ps k. induction n as [|n IH]; intros [|p ps] k H; cbn in H; try contradiction; [reflexivity|].
  cbn. f_equal. exact (IH ps p (proj1 H)).
Qed.

Theorem acompN_path Rs n i k : acompN Rs n i k <-> exists ps, PosPath Rs n i ps k.
Proof.
  revert k. induction n as [|n IH]; intros k; cbn.
  - split; [intros H; exists []; exact H|intros ([|p ps] & H); [exact H|contradiction]].
  - split.
    + intros (p & A & B). apply IH in A as (ps & A). exists (p :: ps). auto.
    + intros ([|p ps] & H); [contradiction|]. destruct H as (A & B). exists p. split; [apply IH; exists ps; exact A|exact B].
Qed.

Theorem acompN_ext (Rs Rs' : nat -> Attr) n :
  (forall k, k <= n -> forall i j, Rs k i j <-> Rs' k i j) -> forall i k, acompN Rs n i k <-> acompN Rs' n i k.
Proof.
  induction n as [|n IH]; intros E i k; cbn; [apply E; lia|].
  apply acomp_ext; [apply IH; intros q L; apply E; lia|apply E; lia].
Qed.

(** Splitting off the first segment instead of the last. *)
Theorem acompN_shift Rs n i k : acompN Rs (S n) i k <-> acomp (Rs 0) (acompN (fun q => Rs (S q)) n) i k.
Proof.
  revert i k. induction n as [|n IH]; intros i k; [reflexivity|].
  change (acompN Rs (S (S n)) i k) with (acomp (acompN Rs (S n)) (Rs (S (S n))) i k).
  change (acompN (fun q => Rs (S q)) (S n)) with (acomp (acompN (fun q => Rs (S q)) n) (Rs (S (S n)))).
  rewrite (acomp_ext _ (acomp (Rs 0) (acompN (fun q => Rs (S q)) n)) (Rs (S (S n))) (Rs (S (S n))) IH (fun _ _ => iff_refl _)).
  apply acomp_assoc.
Qed.

Theorem acompN_assoc2 Rs n i k : acompN Rs (S n) i k <-> acomp (acompN Rs n) (Rs (S n)) i k.
Proof. reflexivity. Qed.

(** *** Closure *)
Section Closure.
  Variable Rs : nat -> Attr.
  Variable sz : nat -> nat.

  Theorem acompN_srcin (G : nat -> Prop) n : SrcIn G (Rs 0) -> SrcIn G (acompN Rs n).
  Proof.
    intros S. induction n as [|n IH]; [exact S|]. exact (acomp_srcin G _ _ IH).
  Qed.

  Theorem acompN_dstin m n : DstIn m (Rs n) -> DstIn m (acompN Rs n).
  Proof. destruct n as [|n]; [auto|]. intros D. exact (acomp_dstin m _ _ D). Qed.

  Theorem acompN_wf n :
    SrcIn (fun i => i < sz 0) (Rs 0) -> DstIn (sz (S n)) (Rs n) -> AttrWF (sz 0) (sz (S n)) (acompN Rs n).
  Proof. intros S D. apply attrwf_split. exact (conj (acompN_srcin _ n S) (acompN_dstin _ n D)). Qed.

  Theorem acompN_unique n : (forall k, k <= n -> OUnique (Rs k)) -> OUnique (acompN Rs n).
  Proof.
    induction n as [|n IH]; intros U; [apply U; lia|].
    apply acomp_unique; [apply IH; intros k L; apply U; lia|apply U; lia].
  Qed.

  Theorem acompN_excl n : (forall k, k <= n -> OExcl (Rs k)) -> OExcl (acompN Rs n).
  Proof.
    induction n as [|n IH]; intros X; [apply X; lia|].
    apply acomp_excl; [apply IH; intros k L; apply X; lia|apply X; lia].
  Qed.

  Theorem acompN_order n : (forall k, k <= n -> OrderPres (Rs k)) -> OrderPres (acompN Rs n).
  Proof.
    induction n as [|n IH]; intros O; [apply O; lia|].
    apply acomp_order; [apply IH; intros k L; apply O; lia|apply O; lia].
  Qed.

  Theorem acompN_exists n :
    (forall k, k <= n -> OExists (sz (S k)) (Rs k)) ->
    (forall k, 1 <= k <= n -> SrcIn (fun j => j < sz k) (Rs k)) ->
    OExists (sz (S n)) (acompN Rs n).
  Proof.
    induction n as [|n IH]; intros E Sr; [apply E; lia|].
    apply (acomp_exists (sz (S n))); [apply IH; intros k L; [apply E|apply Sr]; lia|apply E; lia|apply Sr; lia].
  Qed.

  Theorem acompN_existsin (G : nat -> nat -> Prop) n :
    (forall k, k <= n -> OExistsIn (sz (S k)) (G k) (Rs k)) ->
    (forall k, 1 <= k <= n -> forall j, G k j -> j < sz k) ->
    OExistsIn (sz (S n)) (G 0) (acompN Rs n).
  Proof.
    induction n as [|n IH]; intros E B; [apply E; lia|].
    apply (acomp_existsin (sz (S n)) _ _ (G (S n))); [apply IH; intros k L; [apply E|apply B]; lia|apply E; lia|].
    apply B. lia.
  Qed.

  Theorem acompN_cover n :
    (forall k, k <= n -> OCover (sz k) (Rs k)) ->
    (forall k, k < n -> DstIn (sz (S k)) (Rs k)) ->
    OCover (sz 0) (acompN Rs n).
  Proof.
    induction n as [|n IH]; intros C D; [apply C; lia|].
    apply (acomp_cover _ (sz (S n))); [apply IH; intros k L; [apply C|apply D]; lia|apply C; lia|].
    apply acompN_dstin, D. lia.
  Qed.

  Theorem acompN_bij n : (forall k, k <= n -> Bij (sz k) (sz (S k)) (Rs k)) -> Bij (sz 0) (sz (S n)) (acompN Rs n).
  Proof.
    induction n as [|n IH]; intros B; [apply B; lia|].
    apply (acomp_bij _ (sz (S n))); [apply IH; intros k L; apply B; lia|apply B; lia].
  Qed.
End Closure.

(** ** IP74: ternary segments and paths *)
Fixpoint Path3 (Rs3 : nat -> Attr3) (n i : nat) (ws : list (nat * nat)) (j k : nat) : Prop :=
  match n, ws with
  | 0, [] => Rs3 0 i j k
  | S n', (j', p) :: ws' => Path3 Rs3 n' i ws' j' p /\ Rs3 (S n') p j k
  | _, _ => False
  end.

Definition E3 (Rs3 : nat -> Attr3) (n : nat) : Attr3 := fun i j k => exists ws, Path3 Rs3 n i ws j k.

Definition acomp3 (A B : Attr3) : Attr3 := fun i j k => exists p ja, A i ja p /\ B p j k.

Definition proj3s (Rs3 : nat -> Attr3) : nat -> Attr := fun q => proj3 (Rs3 q).

Theorem path3_length Rs3 n i ws j k : Path3 Rs3 n i ws j k -> length ws = n.
Proof.
  revert ws j k. induction n as [|n IH]; intros [|[j' p] ws] j k H; cbn in H; try contradiction; [reflexivity|].
  cbn. f_equal. exact (IH ws j' p (proj1 H)).
Qed.

Theorem e3_zero Rs3 i j k : E3 Rs3 0 i j k <-> Rs3 0 i j k.
Proof. split; [intros ([|[j' p] ws] & H); [exact H|contradiction]|intros H; exists []; exact H]. Qed.

Theorem e3_acomp3 Rs3 n i j k : E3 Rs3 (S n) i j k <-> acomp3 (E3 Rs3 n) (Rs3 (S n)) i j k.
Proof.
  split.
  - intros ([|[ja p] ws] & H); [contradiction|]. destruct H as (A & B). exists p, ja. split; [exists ws; exact A|exact B].
  - intros (p & ja & (ws & A) & B). exists ((ja, p) :: ws). exact (conj A B).
Qed.

Theorem proj3_acomp3 A B i k : proj3 (acomp3 A B) i k <-> acomp (proj3 A) (proj3 B) i k.
Proof.
  unfold proj3, acomp3, acomp. split.
  - intros (j & p & ja & HA & HB). exists p. split; [exists ja|exists j]; assumption.
  - intros (p & (ja & HA) & (j & HB)). exists j, p, ja. auto.
Qed.

Theorem path3_pos Rs3 n i ps k :
  (exists ws j, Path3 Rs3 n i ws j k /\ map snd ws = ps) <-> PosPath (proj3s Rs3) n i ps k.
Proof.
  revert ps k. induction n as [|n IH]; intros ps k.
  - split.
    + intros ([|w ws] & j & H & E); [|contradiction]. cbn in E. subst ps. exists j. exact H.
    + destruct ps as [|p ps]; [|intros []]. intros (j & H). exists [], j. auto.
  - split.
    + intros ([|[ja p] ws] & j & H & E); [contradiction|]. destruct H as (A & B). cbn in E. subst ps.
      split; [apply IH; exists ws, ja; auto|exists j; exact B].
    + destruct ps as [|p ps]; [intros []|]. intros (A & (j & B)). apply IH in A as (ws & ja & A & E).
      exists ((ja, p) :: ws), j. split; [exact (conj A B)|cbn; congruence].
Qed.

Theorem proj3_e3 Rs3 n i k : proj3 (E3 Rs3 n) i k <-> acompN (proj3s Rs3) n i k.
Proof.
  rewrite acompN_path. unfold proj3, E3. split.
  - intros (j & ws & H). exists (map snd ws). apply path3_pos. exists ws, j. auto.
  - intros (ps & H). apply path3_pos in H as (ws & j & H & _). exists j, ws. exact H.
Qed.

(** *** The ternary composite *)
Theorem acomp3_o3unique A B : O3Unique A -> O3Unique B -> O3Unique (acomp3 A B).
Proof.
  intros UA UB i j k i' j' (p & ja & HA & HB) (p' & ja' & HA' & HB').
  destruct (UB p j k p' j' HB HB') as [-> ->]. destruct (UA i ja p i' ja' HA HA') as [_ ->]. auto.
Qed.

Theorem acomp3_wunique A B : WUnique B -> WUnique (acomp3 A B).
Proof. intros W i j k i' j' (p & ja & _ & HB) (p' & ja' & _ & HB'). exact (W p j k p' j' HB HB'). Qed.

Theorem acomp3_o3excl A B : O3Excl A -> O3Excl B -> O3Excl (acomp3 A B).
Proof.
  intros XA XB. apply o3excl_proj. apply o3excl_proj in XA, XB.
  intros i k k' Hk Hk'. apply proj3_acomp3 in Hk, Hk'. exact (acomp_excl _ _ XA XB i k k' Hk Hk').
Qed.

Theorem acomp3_o3exists l m A B :
  O3Exists l A -> O3Exists m B -> SrcIn (fun p => p < l) (proj3 B) -> O3Exists m (acomp3 A B).
Proof.
  intros EA EB S k L. destruct (EB k L) as (p & j & HB). destruct (EA p (S p k (ex_intro _ j HB))) as (i & ja & HA).
  exists i, j, p, ja. auto.
Qed.

(** *** Information loss at n hops *)
Definition PathUnique3 (Rs3 : nat -> Attr3) (n : nat) : Prop :=
  forall i ws j k i' ws' j', Path3 Rs3 n i ws j k -> Path3 Rs3 n i' ws' j' k -> i' = i /\ ws' = ws /\ j' = j.

Definition PosUnique (Rs : nat -> Attr) (n : nat) : Prop :=
  forall i ps k i' ps', PosPath Rs n i ps k -> PosPath Rs n i' ps' k -> i' = i /\ ps' = ps.

Theorem pathunique_segs Rs3 n : (forall q, q <= n -> O3Unique (Rs3 q)) -> PathUnique3 Rs3 n.
Proof.
  induction n as [|n IH]; intros U i ws j k i' ws' j' H H'.
  - destruct ws as [|w ws]; [|contradiction]. destruct ws' as [|w' ws']; [|contradiction].
    destruct (U 0 (le_n 0) i j k i' j' H H') as [-> ->]. auto.
  - destruct ws as [|[ja p] ws]; [contradiction|]. destruct ws' as [|[ja' p'] ws']; [contradiction|].
    destruct H as (A & B). destruct H' as (A' & B').
    destruct (U (S n) (le_n _) p j k p' j' B B') as [-> ->].
    destruct (IH (fun q L => U q ltac:(lia)) i ws ja p i' ws' ja' A A') as (-> & -> & ->). auto.
Qed.

Theorem pathunique_e3 Rs3 n : PathUnique3 Rs3 n -> O3Unique (E3 Rs3 n).
Proof.
  intros U i j k i' j' (ws & H) (ws' & H'). destruct (U i ws j k i' ws' j' H H') as (-> & _ & ->). auto.
Qed.

Theorem posunique_segs Rs n : (forall q, q <= n -> OUnique (Rs q)) -> PosUnique Rs n.
Proof.
  induction n as [|n IH]; intros U i ps k i' ps' H H'.
  - destruct ps as [|p ps]; [|contradiction]. destruct ps' as [|p' ps']; [|contradiction].
    rewrite (U 0 (le_n 0) i i' k H H'). auto.
  - destruct ps as [|p ps]; [contradiction|]. destruct ps' as [|p' ps']; [contradiction|].
    destruct H as (A & B). destruct H' as (A' & B'). pose proof (U (S n) (le_n _) p p' k B B') as <-.
    destruct (IH (fun q L => U q ltac:(lia)) i ps p i' ps' A A') as (-> & ->). auto.
Qed.

(** The witness chains. *)
Definition rs3_loss (q : nat) : Attr3 := match q with 0 => r3_two | _ => r3_diag 1 end.
Definition rs3_diag (q : nat) : Attr3 := r3_diag 1.
Definition rs_fj (q : nat) : Attr := match q with 0 => r_fork | _ => r_join end.

Lemma e3_loss i j k : E3 rs3_loss 1 i j k <-> r3_diag 1 i j k.
Proof.
  rewrite e3_acomp3. unfold acomp3, rs3_loss, r3_two, r3_diag. split.
  - intros (p & ja & HA & HB). rewrite e3_zero in HA. cbv [rs3_loss rs3_diag r3_two r3_diag] in HA. lia.
  - intros (-> & -> & L). exists 0, 0. split; [rewrite e3_zero; cbv [rs3_loss rs3_diag r3_two r3_diag]|]; lia.
Qed.

Lemma e3_diag i j k : E3 rs3_diag 1 i j k <-> r3_diag 1 i j k.
Proof.
  rewrite e3_acomp3. unfold acomp3, rs3_diag, r3_diag. split.
  - intros (p & ja & HA & HB). rewrite e3_zero in HA. cbv [rs3_loss rs3_diag r3_two r3_diag] in HA. lia.
  - intros (-> & -> & L). exists 0, 0. split; [rewrite e3_zero; cbv [rs3_loss rs3_diag r3_two r3_diag]|]; lia.
Qed.

Theorem path_loses :
  Attr3WF 1 1 (E3 rs3_loss 1) /\ O3Exists 1 (E3 rs3_loss 1) /\ O3Unique (E3 rs3_loss 1) /\ O3Excl (E3 rs3_loss 1) /\
  Path3 rs3_loss 1 0 [(0, 0)] 0 0 /\ Path3 rs3_loss 1 0 [(1, 0)] 0 0 /\ ~ PathUnique3 rs3_loss 1 /\
  ~ O3Unique (rs3_loss 0).
Proof.
  destruct (r3_diag_props 1) as (W & E & U & X).
  split; [intros i j k H; apply e3_loss in H; exact (W i j k H)|].
  split; [intros k L; destruct (E k L) as (i & j & H); exists i, j; apply e3_loss, H|].
  split; [intros i j k i' j' A B; apply e3_loss in A, B; exact (U i j k i' j' A B)|].
  split; [intros i j j' k k' A B; apply e3_loss in A, B; exact (X i j j' k k' A B)|].
  assert (P0 : Path3 rs3_loss 1 0 [(0, 0)] 0 0) by (cbn; unfold r3_two, r3_diag; lia).
  assert (P1 : Path3 rs3_loss 1 0 [(1, 0)] 0 0) by (cbn; unfold r3_two, r3_diag; lia).
  split; [exact P0|]. split; [exact P1|]. split.
  - intros PU. destruct (PU 0 [(0, 0)] 0 0 0 [(1, 0)] 0 P0 P1) as (_ & E' & _). discriminate E'.
  - exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 proj_loses))))))).
Qed.

Theorem pathunique_not_e3 (P : Attr3 -> Prop) :
  (forall A B, (forall i j k, A i j k <-> B i j k) -> P A -> P B) ->
  ~ (forall Rs3, PathUnique3 Rs3 1 <-> P (E3 Rs3 1)).
Proof.
  intros Ext H. destruct path_loses as (_ & _ & _ & _ & _ & _ & N & _). apply N, H.
  apply (Ext (E3 rs3_diag 1)); [intros i j k; rewrite e3_diag, e3_loss; reflexivity|].
  apply H, pathunique_segs. intros q _. exact (proj1 (proj2 (proj2 (r3_diag_props 1)))).
Qed.

Theorem pos_loses :
  Bij 1 1 (acompN rs_fj 1) /\ PosPath rs_fj 1 0 [0] 0 /\ PosPath rs_fj 1 0 [1] 0 /\ ~ PosUnique rs_fj 1.
Proof.
  split; [exact (proj1 acomp_not_reflect)|].
  assert (P0 : PosPath rs_fj 1 0 [0] 0) by (cbn; unfold r_fork, r_join; lia).
  assert (P1 : PosPath rs_fj 1 0 [1] 0) by (cbn; unfold r_fork, r_join; lia).
  split; [exact P0|]. split; [exact P1|]. intros PU. destruct (PU 0 [0] 0 0 [1] P0 P1) as (_ & E). discriminate E.
Qed.
