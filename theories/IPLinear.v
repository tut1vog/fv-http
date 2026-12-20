(** * IP81-IP84, IP86 (file IPLinear): resource-sensitive authorised preservation

    Intent Preservation (IP), phase IV-D (resource-sensitive intent
    preservation).  Abstract; depends only on IP files and Stdlib.  No
    axiom is used.

    Question.  IP-IV-B gave [RequestIntegrity] as [OExcl] and [IdASound]
    of the attribution (IPSDBridge.ri_identity_min).  [IdASound] is
    IP-III-B authorised soundness over identity-carrying intents: every
    output intent has an authorising input intent.  Set semantics does
    not count how often an input intent is used as a witness, so one
    input may authorise two outputs; [OExcl] is the residue.  Does a
    resource-sensitive reading of soundness, where every input is used
    at most once, absorb it?

    IP82, definitions.
    - [InjOn m f]: [f] is injective on the positions below [m];
      [AMatch m R f]: [f] is a matching of the [m] outputs into [R]
      (each output [j] gets the source [f j], [R (f j) j], two outputs
      never share a source); no bound on the sources, no coverage.
    - [LMatch Q X Y R f]: an injective choice [f] of a source position
      for every output occurrence, inside [R], whose content authorises
      the output content ([Q]); [LinearSound Q X Y R]: one exists.
      Inputs may be left unmatched (a legal rejection is allowed).
      [lmatch_amatch]: [LMatch] is exactly an [AMatch] of the
      authorised attribution graph [AuthEdge Q X Y R], so linear
      soundness is a pure bipartite matching problem.
    - [LASound A S1 S2 x y]: IP-III-B's [ASound] with an injective
      witness choice [g] on the intents of [y] (the generic form, any
      intent space); [IdLSound Q X Y R] is [LASound] of [AttrAuth R Q]
      over the identity-carrying intents [SeqSem (sself C)] of IP69.
      [idlsound_linear]: [IdLSound] is exactly [LinearSound]; so
      linear soundness is literally an intent-preservation property
      with a matching instead of an existential.

    IP83.
    - [lasound_asound], [linear_srcauth], [linear_idsound],
      [idlsound_idasound]: linear soundness gives ordinary soundness;
    - [injon_le], [linear_le]: [length Y <= length X] (pigeonhole on
      the matching);
    - [linear_mono]: like [IdASound] it is upward closed in the
      attribution (and in [Q], [linear_qmono]).

    IP84, linear soundness against [OExcl /\ IdASound].
    - [excl_linear]: [OExcl] and [IdASound] give [LinearSound] with no
      other hypothesis (the matching is built by finite choice,
      [fin_choice], no decidability); only exclusivity on the outputs
      below [length Y] is used ([OExclIn], [exclin_linear]).
    - The trap: [linear_trap]: two outputs, each with both inputs as
      sources (the full 2x2 attribution): a legal injective matching
      exists, the attribution is neither exclusive nor unique.  The
      existence of a matching says nothing about the edges not chosen.
    - [linear_exclin]: with [OUnique] the matching is forced to be the
      source function and its injectivity is [OExclIn (length Y)];
      [linear_unique_iff_in]: with [OUnique],
      [LinearSound <-> OExclIn (length Y) R /\ SrcAuth];
      [linear_unique_iff]: with [OUnique] and [DstIn (length Y)] (every
      attributed output is a real occurrence),
      [LinearSound <-> OExcl R /\ IdASound]; [linear_needs_dstin]: an
      attribution to a position beyond [Y] breaks [OExcl] and not
      [LinearSound] (so [DstIn] is needed for [OExcl] on all of [R]).
    - [linear_lists_iff]: with [OUnique] and [DstIn], the owner's binary
      form ([AttrWF], [OExists], [OExcl], [PairsIn], the right side of
      IPSDBridge.ri_lists_min) is [LinearSound], for any two content
      types (no shared intent space needed).
    - Without [OUnique]: [linear_sub_iff]: [LinearSound] holds iff
      some sub-attribution [R' <= R] is a well-formed partial injection
      ([AttrWF], [OUnique], [OExcl]) with [IdASound]; equivalently
      ([linear_amatch]) the authorised graph has a matching that
      saturates the outputs.  By Hall's marriage theorem that is the
      case iff every set of [k] outputs has at least [k] authorised
      sources; Hall's theorem is not proved here.
    - [idsound_not_linear]: ordinary soundness without linear soundness
      (a duplicated output).

    IP86, completeness and exactness.
    - [LinearComplete Q X Y R]: every input occurrence is matched to a
      distinct output that it authorises (no rejection);
      [complete_flip]: it is [LinearSound] of the converse
      (definitional); [complete_le]: [length X <= length Y];
      [complete_excl_iff]: with [OExcl] and source bounds, it is
      [OUnique] plus a shared witness on the input side.
    - [LinearExact Q X Y R]: a matching of the outputs that is onto the
      inputs; [linear_exact_iff]: it is [LinearSound] with equal
      lengths (an injection between two equal finite sets is onto,
      [injon_onto]); [exact_complete]: it gives [LinearComplete];
      [sound_complete_exact]: sound and complete give exact (the two
      matchings may differ).
    - Origin properties: [exact_unique_iff]: with [OUnique] and
      [AttrWF], [LinearExact <-> Bij /\ PairsIn]; [exact_sub_iff]:
      without [OUnique], a [Bij] sub-attribution with [PairsIn];
      [exact_idpres]: with [OrderPres] as well, IP-IV-A's [IdPres];
      [exact_eq_order]: for [Q = eq], then [X = Y].
    - Witnesses: [linear_not_complete] (a legal rejection: sound, not
      complete, not covering), [complete_not_sound], [exact_swap]
      (exact, bijective, not order preserving, [X <> Y]). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import IPIntent IPPreserve IPRefine IPAuth IPCompose.
From FvHttp Require Import IPSeq IPSeqAuth IPSeqCount IPSeqOrder IPOrigin3 IPSeqIntent.
Import ListNotations.

(** ** Finite choice and pigeonhole *)
Lemma fin_choice (P : nat -> nat -> Prop) m :
  (forall j, j < m -> exists i, P i j) -> exists f : nat -> nat, forall j, j < m -> P (f j) j.
Proof.
  induction m as [|m IH]; intros H; [exists (fun _ => 0); intros j L; lia|].
  destruct IH as (f & Hf); [intros j L; apply H; lia|].
  destruct (H m (Nat.lt_succ_diag_r m)) as (i0 & P0).
  exists (fun j => if j =? m then i0 else f j). intros j L.
  destruct (Nat.eqb_spec j m) as [->|N]; [exact P0|apply Hf; lia].
Qed.

(** ** IP82 *)
Definition InjOn (m : nat) (f : nat -> nat) : Prop :=
  forall j j', j < m -> j' < m -> f j = f j' -> j = j'.

Definition AMatch (m : nat) (R : Attr) (f : nat -> nat) : Prop :=
  InjOn m f /\ forall j, j < m -> R (f j) j.

Definition LMatch {M1 M2} (Q : M1 -> M2 -> Prop) (X : list M1) (Y : list M2) (R : Attr) (f : nat -> nat) : Prop :=
  InjOn (length Y) f /\
  forall j y, nth_error Y j = Some y -> exists x, nth_error X (f j) = Some x /\ R (f j) j /\ Q x y.

Definition LinearSound {M1 M2} (Q : M1 -> M2 -> Prop) (X : list M1) (Y : list M2) (R : Attr) : Prop :=
  exists f, LMatch Q X Y R f.

(** The attributed pairs whose contents are authorised. *)
Definition AuthEdge {M1 M2} (Q : M1 -> M2 -> Prop) (X : list M1) (Y : list M2) (R : Attr) : Attr :=
  fun i j => R i j /\ exists x y, nth_error X i = Some x /\ nth_error Y j = Some y /\ Q x y.

Lemma nth_lt {M} (Y : list M) j y : nth_error Y j = Some y -> j < length Y.
Proof. intros E. apply nth_error_Some. congruence. Qed.

Lemma lt_nth {M} (Y : list M) j : j < length Y -> exists y, nth_error Y j = Some y.
Proof. intros L. destruct (nth_error Y j) as [y|] eqn:E; [eauto|apply nth_error_None in E; lia]. Qed.

Theorem lmatch_amatch {M1 M2} (Q : M1 -> M2 -> Prop) X Y R f :
  LMatch Q X Y R f <-> AMatch (length Y) (AuthEdge Q X Y R) f.
Proof.
  split.
  - intros (I & H). split; [exact I|]. intros j L. destruct (lt_nth Y j L) as (y & Ey).
    destruct (H j y Ey) as (x & Ex & Rj & Qxy). split; [exact Rj|]. exists x, y. auto.
  - intros (I & H). split; [exact I|]. intros j y Ey.
    destruct (H j (nth_lt Y j y Ey)) as (Rj & x & y' & Ex & Ey' & Qxy). rewrite Ey in Ey'. injection Ey' as <-.
    exists x. auto.
Qed.

Theorem linear_amatch {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  LinearSound Q X Y R <-> exists f, AMatch (length Y) (AuthEdge Q X Y R) f.
Proof. split; intros (f & H); exists f; apply lmatch_amatch, H. Qed.

(** Generic form: an injective witness choice on intents. *)
Definition LASound {I M1 M2} (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) (x : M1) (y : M2) : Prop :=
  exists g : I -> I, (forall k, S2 y k -> S1 x (g k) /\ A (g k) k) /\
    (forall k k', S2 y k -> S2 y k' -> g k = g k' -> k = k').

Definition IdLSound {C} (Q : Auth C) (X Y : list C) (R : Attr) : Prop :=
  LASound (AttrAuth R Q) (SeqSem (sself C)) (SeqSem (sself C)) X Y.

Lemma seqsem_self {C} (X : list C) p k : SeqSem (sself C) X (p, k) <-> nth_error X p = Some k.
Proof.
  unfold SeqSem, sself, fsem. cbn. split; [intros (x & E & ->); exact E|intros E; exists k; auto].
Qed.

Theorem idlsound_linear {C} (Q : Auth C) X Y R : IdLSound Q X Y R <-> LinearSound Q X Y R.
Proof.
  split.
  - intros (g & H & I).
    exists (fun p => match nth_error Y p with Some y => fst (g (p, y)) | None => 0 end).
    assert (G : forall p y, nth_error Y p = Some y ->
      exists x, g (p, y) = (fst (g (p, y)), x) /\ nth_error X (fst (g (p, y))) = Some x /\ R (fst (g (p, y))) p /\ Q x y).
    { intros p y Ey. destruct (H (p, y) (proj2 (seqsem_self Y p y) Ey)) as (S & A).
      destruct (g (p, y)) as [i x] eqn:Eg. apply seqsem_self in S. destruct A as (Ri & Qxy). cbn in *.
      exists x. auto. }
    split.
    + intros p p' L L' E. destruct (lt_nth Y p L) as (y & Ey). destruct (lt_nth Y p' L') as (y' & Ey').
      rewrite Ey, Ey' in E. destruct (G p y Ey) as (x & Eg & Ex & _). destruct (G p' y' Ey') as (x' & Eg' & Ex' & _).
      rewrite E in Ex. rewrite Ex in Ex'. injection Ex' as <-.
      assert (EE : g (p, y) = g (p', y')) by (rewrite Eg, Eg', E; reflexivity).
      pose proof (I (p, y) (p', y') (proj2 (seqsem_self Y p y) Ey) (proj2 (seqsem_self Y p' y') Ey') EE) as K.
      injection K as K _. exact K.
    + intros p y Ey. rewrite Ey. destruct (G p y Ey) as (x & _ & Ex & Rp & Qxy). exists x. auto.
  - intros (f & I & H). exists (fun pk => (f (fst pk), nth (f (fst pk)) X (snd pk))). split.
    + intros [p y] S. apply seqsem_self in S. cbn. destruct (H p y S) as (x & Ex & Rp & Qxy).
      rewrite (nth_error_nth X (f p) y Ex). split; [apply seqsem_self, Ex|split; assumption].
    + intros [p y] [p' y'] S S' E. apply seqsem_self in S, S'. cbn in E. injection E as E _.
      assert (Ep : p = p') by exact (I p p' (nth_lt Y p y S) (nth_lt Y p' y' S') E).
      subst p'. rewrite S in S'. injection S' as <-. reflexivity.
Qed.

(** ** IP83 *)
Theorem lasound_asound {I M1 M2} (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
  LASound A S1 S2 x y -> ASound A S1 S2 x y.
Proof. intros (g & H & _) k Sk. destruct (H k Sk) as (S & Ak). exists (g k). auto. Qed.

Theorem linear_srcauth {M1 M2} (Q : M1 -> M2 -> Prop) X Y R : LinearSound Q X Y R -> SrcAuth Q X Y R.
Proof. intros (f & _ & H) j y Ey. destruct (H j y Ey) as (x & Ex & Rj & Qxy). exists (f j), x. auto. Qed.

Theorem linear_idsound {C} (Q : Auth C) X Y R : LinearSound Q X Y R -> IdASound Q X Y R.
Proof. intros H. apply idsound_srcauth, linear_srcauth, H. Qed.

Theorem idlsound_idasound {C} (Q : Auth C) X Y R : IdLSound Q X Y R -> IdASound Q X Y R.
Proof. apply lasound_asound. Qed.

Theorem injon_le n m f : InjOn m f -> (forall j, j < m -> f j < n) -> m <= n.
Proof.
  intros I B. apply (inj_le n m (fun i j => j < m /\ f j = i)).
  - intros j L. exists (f j). auto.
  - intros i j j' (L & E) (L' & E'). apply I; [exact L|exact L'|congruence].
Qed.

Theorem linear_le {M1 M2} (Q : M1 -> M2 -> Prop) X Y R : LinearSound Q X Y R -> length Y <= length X.
Proof.
  intros (f & I & H). apply (injon_le _ _ f I). intros j L. destruct (lt_nth Y j L) as (y & Ey).
  destruct (H j y Ey) as (x & Ex & _). exact (nth_lt X _ x Ex).
Qed.

Theorem linear_mono {M1 M2} (Q : M1 -> M2 -> Prop) X Y (R R' : Attr) :
  (forall i j, R i j -> R' i j) -> LinearSound Q X Y R -> LinearSound Q X Y R'.
Proof.
  intros S (f & I & H). exists f. split; [exact I|]. intros j y Ey. destruct (H j y Ey) as (x & Ex & Rj & Qxy).
  exists x. split; [exact Ex|split; [apply S, Rj|exact Qxy]].
Qed.

Theorem linear_qmono {M1 M2} (Q Q' : M1 -> M2 -> Prop) X Y R :
  (forall x y, Q x y -> Q' x y) -> LinearSound Q X Y R -> LinearSound Q' X Y R.
Proof.
  intros S (f & I & H). exists f. split; [exact I|]. intros j y Ey. destruct (H j y Ey) as (x & Ex & Rj & Qxy).
  exists x. split; [exact Ex|split; [exact Rj|apply S, Qxy]].
Qed.

(** ** IP84 *)
Definition OExclIn (m : nat) (R : Attr) : Prop :=
  forall i j j', j < m -> j' < m -> R i j -> R i j' -> j = j'.

Lemma oexcl_in m R : OExcl R -> OExclIn m R.
Proof. intros X i j j' _ _ A B. exact (X i j j' A B). Qed.

Lemma exclin_dstin m R : DstIn m R -> OExclIn m R -> OExcl R.
Proof. intros D X i j j' A B. exact (X i j j' (D i j A) (D i j' B) A B). Qed.

Theorem exclin_linear {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  OExclIn (length Y) R -> SrcAuth Q X Y R -> LinearSound Q X Y R.
Proof.
  intros Xc H.
  destruct (fin_choice (fun i j => exists x y, nth_error Y j = Some y /\ nth_error X i = Some x /\ R i j /\ Q x y) (length Y))
    as (f & Hf).
  { intros j L. destruct (lt_nth Y j L) as (y & Ey). destruct (H j y Ey) as (i & x & Ri & Ex & Qxy). exists i, x, y. auto. }
  exists f. split.
  - intros j j' L L' E. destruct (Hf j L) as (x & y & _ & _ & Rj & _). destruct (Hf j' L') as (x' & y' & _ & _ & Rj' & _).
    rewrite E in Rj. exact (Xc (f j') j j' L L' Rj Rj').
  - intros j y Ey. destruct (Hf j (nth_lt Y j y Ey)) as (x & y' & Ey' & Ex & Rj & Qxy).
    rewrite Ey in Ey'. injection Ey' as <-. exists x. auto.
Qed.

Theorem excl_linear {C} (Q : Auth C) X Y R : OExcl R -> IdASound Q X Y R -> LinearSound Q X Y R.
Proof. intros Xc H. apply exclin_linear; [apply oexcl_in, Xc|apply idsound_srcauth, H]. Qed.

Theorem linear_exclin {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  OUnique R -> LinearSound Q X Y R -> OExclIn (length Y) R.
Proof.
  intros U (f & I & H) i j j' L L' A B. destruct (lt_nth Y j L) as (y & Ey). destruct (lt_nth Y j' L') as (y' & Ey').
  destruct (H j y Ey) as (_ & _ & Rj & _). destruct (H j' y' Ey') as (_ & _ & Rj' & _).
  apply I; [exact L|exact L'|]. rewrite (U _ _ _ Rj A), (U _ _ _ Rj' B). reflexivity.
Qed.

Theorem linear_unique_iff_in {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  OUnique R -> (LinearSound Q X Y R <-> OExclIn (length Y) R /\ SrcAuth Q X Y R).
Proof.
  intros U. split; [intros H; exact (conj (linear_exclin Q X Y R U H) (linear_srcauth Q X Y R H))|].
  intros (Xc & H). exact (exclin_linear Q X Y R Xc H).
Qed.

Theorem linear_unique_iff {C} (Q : Auth C) X Y R :
  OUnique R -> DstIn (length Y) R -> (LinearSound Q X Y R <-> OExcl R /\ IdASound Q X Y R).
Proof.
  intros U D. rewrite (linear_unique_iff_in Q X Y R U), idsound_srcauth. split.
  - intros (Xc & H). exact (conj (exclin_dstin _ R D Xc) H).
  - intros (Xc & H). exact (conj (oexcl_in _ R Xc) H).
Qed.

(** Source validity from a shared witness and uniqueness (any content types). *)
Lemma srcauth_wf {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  DstIn (length Y) R -> OUnique R -> SrcAuth Q X Y R -> AttrWF (length X) (length Y) R.
Proof.
  intros D U H i p Rip. split; [|exact (D i p Rip)]. destruct (lt_nth Y p (D i p Rip)) as (y & Ey).
  destruct (H p y Ey) as (i' & x & Ri' & Ex & _). rewrite (U i i' p Rip Ri'). exact (nth_lt X i' x Ex).
Qed.

Theorem linear_lists_iff {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  OUnique R -> DstIn (length Y) R ->
  (AttrWF (length X) (length Y) R /\ OExists (length Y) R /\ OExcl R /\ PairsIn Q X Y R <-> LinearSound Q X Y R).
Proof.
  intros U D. rewrite (linear_unique_iff_in Q X Y R U). split.
  - intros (W & E & Xc & P). split; [exact (oexcl_in _ R Xc)|exact (srcauth_of_pairs Q X Y R W E P)].
  - intros (Xc & H). pose proof (srcauth_wf Q X Y R D U H) as W.
    destruct (proj1 (srcauth_unique_iff Q X Y R W U) H) as (E & P).
    split; [exact W|]. split; [exact E|]. split; [exact (exclin_dstin _ R D Xc)|exact P].
Qed.

(** The trap: a matching exists, the attribution is not exclusive. *)
Definition r_full2 : Attr := fun i j => i < 2 /\ j < 2.

Theorem linear_trap :
  LinearSound eq [true; true] [true; true] r_full2 /\ IdASound eq [true; true] [true; true] r_full2 /\
  AttrWF 2 2 r_full2 /\ OExists 2 r_full2 /\ OCover 2 r_full2 /\ ~ OExcl r_full2 /\ ~ OUnique r_full2.
Proof.
  assert (L : LinearSound eq [true; true] [true; true] r_full2).
  { exists (fun j => j). split; [intros j j' _ _ E; exact E|].
    intros j y Ey. exists y. split; [exact Ey|]. split; [|reflexivity]. pose proof (nth_lt _ j y Ey). cbn in *. unfold r_full2; lia. }
  split; [exact L|]. split; [exact (linear_idsound _ _ _ _ L)|].
  unfold AttrWF, OExists, OCover, OExcl, OUnique, r_full2.
  split; [intros; lia|]. split; [intros j Lj; exists 0; lia|]. split; [intros i Li; exists 0; lia|].
  split; [intros H; specialize (H 0 0 1 ltac:(lia) ltac:(lia)); discriminate H|].
  intros H. specialize (H 0 1 0 ltac:(lia) ltac:(lia)). discriminate H.
Qed.

(** [OUnique] is needed in [linear_unique_iff]. *)
Corollary linear_needs_unique :
  LinearSound eq [true; true] [true; true] r_full2 /\ DstIn 2 r_full2 /\ ~ OUnique r_full2 /\ ~ OExcl r_full2.
Proof.
  destruct linear_trap as (L & _ & W & _ & _ & NX & NU). split; [exact L|].
  split; [intros i j H; exact (proj2 (W i j H))|]. auto.
Qed.

(** [DstIn] is needed in [linear_unique_iff]: an attribution to a position beyond [Y]. *)
Theorem linear_needs_dstin :
  LinearSound eq [true] [true] r_fork /\ OUnique r_fork /\ OExclIn 1 r_fork /\ ~ DstIn 1 r_fork /\ ~ OExcl r_fork.
Proof.
  destruct indep_excl as (_ & _ & U & NX & _).
  split; [|split; [exact U|split; [|split; [|exact NX]]]].
  - exists (fun _ => 0). split; [intros j j' L L' _; cbn in *; lia|].
    intros j y Ey. destruct j as [|j]; [|destruct j; discriminate]. cbn in Ey. injection Ey as <-.
    exists true. split; [reflexivity|]. split; [unfold r_fork; lia|reflexivity].
  - intros i j j' L L' _ _. lia.
  - intros D. specialize (D 0 1 ltac:(unfold r_fork; lia)). lia.
Qed.

(** Ordinary soundness without linear soundness: a duplicated output. *)
Theorem idsound_not_linear :
  IdASound eq [true] [true; true] r_fork /\ ~ LinearSound eq [true] [true; true] r_fork.
Proof.
  destruct idsound_not_excl as (H & _). split; [exact H|]. intros L. pose proof (linear_le _ _ _ _ L). cbn in *. lia.
Qed.

(** Without [OUnique]: a partial injection inside the attribution. *)
Theorem linear_sub_iff {C} (Q : Auth C) X Y R :
  LinearSound Q X Y R <->
  exists R' : Attr, (forall i j, R' i j -> R i j) /\ AttrWF (length X) (length Y) R' /\
    OUnique R' /\ OExcl R' /\ IdASound Q X Y R'.
Proof.
  split.
  - intros (f & I & H). exists (fun i j => j < length Y /\ f j = i).
    split; [intros i j (L & <-); destruct (lt_nth Y j L) as (y & Ey); destruct (H j y Ey) as (_ & _ & Rj & _); exact Rj|].
    split; [intros i j (L & <-); split; [|exact L]; destruct (lt_nth Y j L) as (y & Ey);
            destruct (H j y Ey) as (x & Ex & _); exact (nth_lt X _ x Ex)|].
    split; [intros i i' j (_ & <-) (_ & <-); reflexivity|].
    split; [intros i j j' (L & E) (L' & E'); apply I; [exact L|exact L'|congruence]|].
    apply idsound_srcauth. intros j y Ey. destruct (H j y Ey) as (x & Ex & _ & Qxy).
    exists (f j), x. split; [split; [exact (nth_lt Y j y Ey)|reflexivity]|]. auto.
  - intros (R' & S & _ & _ & Xc & H). apply (linear_mono Q X Y R' R S). exact (excl_linear Q X Y R' Xc H).
Qed.

(** Content-free matchings: with [OUnique], a matching is existence plus exclusivity on the outputs. *)
Theorem amatch_unique_iff m R :
  OUnique R -> ((exists f, AMatch m R f) <-> OExists m R /\ OExclIn m R).
Proof.
  intros U. split.
  - intros (f & I & H). split; [intros j L; exists (f j); exact (H j L)|].
    intros i j j' L L' A B. apply I; [exact L|exact L'|]. rewrite (U _ _ _ (H j L) A), (U _ _ _ (H j' L') B). reflexivity.
  - intros (E & Xc). destruct (fin_choice R m E) as (f & Hf). exists f. split; [|exact Hf].
    intros j j' L L' Ef. pose proof (Hf j L) as A. rewrite Ef in A. exact (Xc _ j j' L L' A (Hf j' L')).
Qed.

(** ** IP86 *)
Definition LinearComplete {M1 M2} (Q : M1 -> M2 -> Prop) (X : list M1) (Y : list M2) (R : Attr) : Prop :=
  exists g, InjOn (length X) g /\
    forall i x, nth_error X i = Some x -> exists y, nth_error Y (g i) = Some y /\ R i (g i) /\ Q x y.

Definition LinearExact {M1 M2} (Q : M1 -> M2 -> Prop) (X : list M1) (Y : list M2) (R : Attr) : Prop :=
  exists f, LMatch Q X Y R f /\ forall i, i < length X -> exists j, j < length Y /\ f j = i.

Theorem complete_flip {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  LinearComplete Q X Y R <-> LinearSound (fun y x => Q x y) Y X (rflip R).
Proof. reflexivity. Qed.

Theorem complete_le {M1 M2} (Q : M1 -> M2 -> Prop) X Y R : LinearComplete Q X Y R -> length X <= length Y.
Proof. intros H. exact (linear_le _ _ _ _ (proj1 (complete_flip Q X Y R) H)). Qed.

Theorem injon_onto n f : InjOn n f -> (forall j, j < n -> f j < n) -> forall i, i < n -> exists j, j < n /\ f j = i.
Proof.
  intros I B i L.
  assert (N : NoDup (map f (seq 0 n))).
  { apply NoDup_map_NoDup_ForallPairs; [|apply seq_NoDup].
    intros a b Ia Ib E. apply in_seq in Ia, Ib. apply I; [lia|lia|exact E]. }
  assert (Inc : incl (map f (seq 0 n)) (seq 0 n)).
  { intros k Ik. apply in_map_iff in Ik as (j & <- & Ij). apply in_seq in Ij. apply in_seq. pose proof (B j ltac:(lia)). lia. }
  assert (Ii : In i (map f (seq 0 n))).
  { apply (NoDup_length_incl (l' := seq 0 n) N); [rewrite length_map; lia|exact Inc|apply in_seq; lia]. }
  apply in_map_iff in Ii as (j & E & Ij). apply in_seq in Ij. exists j. split; [lia|exact E].
Qed.

Theorem linear_exact_iff {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  LinearExact Q X Y R <-> LinearSound Q X Y R /\ length Y = length X.
Proof.
  split.
  - intros (f & M & S). pose proof (linear_le Q X Y R (ex_intro _ f M)) as Le. split; [exists f; exact M|].
    assert (Ge : length X <= length Y).
    { apply (inj_le (length Y) (length X) (fun j i => f j = i /\ j < length Y)).
      - intros i L. destruct (S i L) as (j & Lj & E). exists j. auto.
      - intros j i i' (E & _) (E' & _). congruence. }
    lia.
  - intros ((f & I & H) & E). exists f. split; [exact (conj I H)|].
    rewrite E. apply injon_onto; [rewrite <- E; exact I|].
    intros j L. rewrite <- E in L. destruct (lt_nth Y j L) as (y & Ey). destruct (H j y Ey) as (x & Ex & _).
    exact (nth_lt X _ x Ex).
Qed.

Theorem exact_complete {M1 M2} (Q : M1 -> M2 -> Prop) X Y R : LinearExact Q X Y R -> LinearComplete Q X Y R.
Proof.
  intros (f & (I & H) & S). destruct (fin_choice (fun j i => j < length Y /\ f j = i) (length X) S) as (g & Hg).
  exists g. split.
  - intros i i' L L' E. destruct (Hg i L) as (_ & Ei). destruct (Hg i' L') as (_ & Ei'). rewrite <- Ei, <- Ei', E. reflexivity.
  - intros i x Ex. destruct (Hg i (nth_lt X i x Ex)) as (Lg & Eg). destruct (lt_nth Y (g i) Lg) as (y & Ey).
    destruct (H (g i) y Ey) as (x' & Ex' & Rg & Qxy). rewrite Eg in Ex', Rg. rewrite Ex in Ex'. injection Ex' as <-.
    exists y. auto.
Qed.

Theorem sound_complete_exact {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  LinearSound Q X Y R -> LinearComplete Q X Y R -> LinearExact Q X Y R.
Proof.
  intros S C. apply linear_exact_iff. split; [exact S|]. pose proof (linear_le _ _ _ _ S). pose proof (complete_le _ _ _ _ C). lia.
Qed.

Theorem exact_sound_complete {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  LinearExact Q X Y R <-> LinearSound Q X Y R /\ LinearComplete Q X Y R.
Proof.
  split; [intros H; exact (conj (proj1 (proj1 (linear_exact_iff Q X Y R) H)) (exact_complete Q X Y R H))|].
  intros (S & C). exact (sound_complete_exact Q X Y R S C).
Qed.

(** The dual of [linear_unique_iff_in]: with [OExcl] and source bounds. *)
Theorem complete_excl_iff {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  OExcl R -> SrcIn (fun i => i < length X) R ->
  (LinearComplete Q X Y R <-> OUnique R /\ SrcAuth (fun y x => Q x y) Y X (rflip R)).
Proof.
  intros Xc S. rewrite complete_flip, (linear_unique_iff_in _ Y X (rflip R) (proj2 (rflip_unique R) Xc)). split.
  - intros (U & H). split; [|exact H]. apply rflip_excl. apply (exclin_dstin (length X)); [intros j i H'; exact (S i j H')|exact U].
  - intros (U & H). split; [apply oexcl_in, rflip_excl, U|exact H].
Qed.

Theorem exact_unique_iff {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  OUnique R -> AttrWF (length X) (length Y) R ->
  (LinearExact Q X Y R <-> Bij (length X) (length Y) R /\ PairsIn Q X Y R).
Proof.
  intros U W. assert (D : DstIn (length Y) R) by (intros i j H; exact (proj2 (W i j H))).
  rewrite linear_exact_iff, <- (linear_lists_iff Q X Y R U D). split.
  - intros ((_ & E & Xc & P) & L). split; [|exact P]. split; [exact W|]. split; [exact E|]. split; [exact U|]. split; [exact Xc|].
    destruct (proj1 (linear_lists_iff Q X Y R U D) (conj W (conj E (conj Xc P)))) as (f & M).
    destruct (proj2 (linear_exact_iff Q X Y R) (conj (ex_intro _ f M) L)) as (f' & (I & H) & S).
    intros i Li. destruct (S i Li) as (j & Lj & <-). destruct (lt_nth Y j Lj) as (y & Ey).
    destruct (H j y Ey) as (_ & _ & Rj & _). exists j. exact Rj.
  - intros ((_ & E & _ & Xc & C) & P). split; [exact (conj W (conj E (conj Xc P)))|].
    pose proof (origin_count_eq _ _ R W E U Xc C). lia.
Qed.

Theorem exact_sub_iff {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  LinearExact Q X Y R <->
  exists R' : Attr, (forall i j, R' i j -> R i j) /\ Bij (length X) (length Y) R' /\ PairsIn Q X Y R'.
Proof.
  split.
  - intros (f & (I & H) & S). exists (fun i j => j < length Y /\ f j = i).
    assert (Rf : forall j, j < length Y -> exists x y, nth_error X (f j) = Some x /\ nth_error Y j = Some y /\ R (f j) j /\ Q x y).
    { intros j L. destruct (lt_nth Y j L) as (y & Ey). destruct (H j y Ey) as (x & Ex & Rj & Qxy). exists x, y. auto. }
    split; [intros i j (L & <-); destruct (Rf j L) as (x & y & _ & _ & Rj & _); exact Rj|]. split.
    + split; [intros i j (L & <-); split; [destruct (Rf j L) as (x & y & Ex & _); exact (nth_lt X _ x Ex)|exact L]|].
      split; [intros j L; exists (f j); auto|]. split; [intros i i' j (_ & <-) (_ & <-); reflexivity|].
      split; [intros i j j' (L & E) (L' & E'); apply I; [exact L|exact L'|congruence]|].
      intros i L. destruct (S i L) as (j & Lj & E). exists j. auto.
    + intros i j x y (L & <-) Ex Ey. destruct (Rf j L) as (x' & y' & Ex' & Ey' & _ & Qxy).
      rewrite Ex in Ex'. rewrite Ey in Ey'. injection Ex' as <-. injection Ey' as <-. exact Qxy.
  - intros (R' & S & B & P). destruct B as (W & E & U & Xc & C).
    assert (D : DstIn (length Y) R') by (intros i j H; exact (proj2 (W i j H))).
    assert (LS : LinearSound Q X Y R') by (apply (linear_lists_iff Q X Y R' U D); auto).
    destruct (proj2 (linear_exact_iff Q X Y R') (conj LS (origin_count_eq _ _ R' W E U Xc C))) as (f & (I & H) & Sf).
    exists f. split; [split; [exact I|]|exact Sf].
    intros j y Ey. destruct (H j y Ey) as (x & Ex & Rj & Qxy). exists x. split; [exact Ex|split; [apply S, Rj|exact Qxy]].
Qed.

Theorem exact_idpres {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  OUnique R -> AttrWF (length X) (length Y) R -> OrderPres R ->
  (LinearExact Q X Y R <-> IdPres (length X) (length Y) R /\ PairsIn Q X Y R).
Proof.
  intros U W O. rewrite (exact_unique_iff Q X Y R U W). unfold IdPres. tauto.
Qed.

Theorem exact_eq_order {M} (X Y : list M) R :
  OUnique R -> AttrWF (length X) (length Y) R -> OrderPres R -> LinearExact eq X Y R -> X = Y.
Proof.
  intros U W O H. apply (exact_idpres eq X Y R U W O) in H as (I & P). exact (idpres_content X Y R I P).
Qed.

(** ** Witnesses *)
Theorem linear_not_complete :
  LinearSound eq [true; false] [true] r_one /\ ~ LinearComplete eq [true; false] [true] r_one /\ ~ OCover 2 r_one.
Proof.
  split; [|split].
  - exists (fun _ => 0). split; [intros j j' L L' _; cbn in *; lia|].
    intros j y Ey. destruct j as [|j]; [|destruct j; discriminate]. cbn in Ey. injection Ey as <-.
    exists true. split; [reflexivity|]. split; [unfold r_one; lia|reflexivity].
  - intros C. pose proof (complete_le _ _ _ _ C). cbn in *. lia.
  - exact (proj1 (proj2 (proj2 (proj2 (proj2 indep_cover))))).
Qed.

Theorem complete_not_sound :
  LinearComplete eq [true] [true; true] r_fork /\ ~ LinearSound eq [true] [true; true] r_fork.
Proof.
  split; [|exact (proj2 idsound_not_linear)].
  exists (fun _ => 0). split; [intros i i' L L' _; cbn in *; lia|].
  intros i x Ex. destruct i as [|i]; [|destruct i; discriminate]. cbn in Ex. injection Ex as <-.
  exists true. split; [reflexivity|]. split; [unfold r_fork; lia|reflexivity].
Qed.

Theorem exact_swap :
  LinearExact eq [true; false] [false; true] r_swap /\ Bij 2 2 r_swap /\ ~ OrderPres r_swap /\
  [true; false] <> [false; true].
Proof.
  assert (B : Bij 2 2 r_swap) by exact bij_swap.
  split; [|split; [exact B|split; [|discriminate]]].
  - apply (exact_unique_iff eq [true; false] [false; true] r_swap (proj1 (proj2 (proj2 B))) (proj1 B)).
    split; [exact B|]. intros i j x y H Ex Ey. unfold r_swap in H.
    destruct H as [(-> & ->)|(-> & ->)]; cbn in Ex, Ey; congruence.
  - intros O. specialize (O 0 1 1 0 ltac:(unfold r_swap; lia) ltac:(unfold r_swap; lia) ltac:(lia)). lia.
Qed.

(** Non-vacuity: linear soundness holds on the identity and fails when one content changes. *)
Theorem linear_nonvacuous :
  LinearExact eq [true; false] [true; false] (rdiag 2) /\ IdLSound eq [true; false] [true; false] (rdiag 2) /\
  ~ LinearSound eq [true; false] [true; true] (rdiag 2).
Proof.
  destruct (rdiag_all 2) as (W & E & U & Xc & C & _).
  assert (P : PairsIn eq [true; false] [true; false] (rdiag 2)) by (intros i j x y (<- & _) Ex Ey; congruence).
  assert (LE : LinearExact eq [true; false] [true; false] (rdiag 2))
    by (apply (exact_unique_iff eq [true; false] [true; false] _ U W); split; [exact (conj W (conj E (conj U (conj Xc C))))|exact P]).
  split; [exact LE|]. split; [apply idlsound_linear; exact (proj1 (proj1 (linear_exact_iff _ _ _ _) LE))|].
  intros (f & _ & H). destruct (H 1 true eq_refl) as (x & Ex & (E1 & _) & Q). rewrite E1 in Ex. cbn in Ex.
  injection Ex as <-. discriminate Q.
Qed.
