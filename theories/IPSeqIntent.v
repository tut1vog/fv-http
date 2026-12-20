(** * IP69 (file IPSeqIntent): identity-carrying intents

    Intent Preservation (IP), phase IV-B.  Abstract; depends only on IP
    files and Stdlib.  No axiom is used.

    Question (open since IP01): once the intent space carries message
    identity, position and attribution, can structural and content
    preservation be stated as one intent-preservation property?

    Identity-carrying interpretation.  [SeqSem S : Sem (list M) (nat * I)]
    reads a whole sequence: [(i, k)] is an intent of [X] when position
    [i] holds a message meaning [k].  Unlike content-only readings
    (IPSeq.semat_blind), it loses nothing: [seqsem_inj] (the
    self-interpretation determines the sequence), [seqsem_count] (the
    positions it mentions determine the length).  On positions, the
    induced relation is the attribution itself ([InducedId],
    [inducedid_attr]); so the IP-IV-A non-expressibility
    (IPSeqBridge.count_not_relational, [bij_not_relational]) disappears:
    [bij_relational_id] gives a property of the identity-carrying
    induced relation equivalent to [Bij], and [inducedid_separates]
    shows the two executions that defeated the content relation are now
    told apart.

    Authorisation that fixes the identity attribution.  [AttrAuth R A]
    authorises the output intent [(p, k')] by the input intent [(i, k)]
    when [R i p] and [A k k'].  IP-III-B's [ASound] for it
    ([asound_seqsem]) is intent-level shared-witness authorisation: every
    intent of every output occurrence is authorised by an intent of an
    attributed source occurrence.  [IdASound Q X Y R] is the case where
    each message is its own intent; [idsound_srcauth]: it is IP-IV-A's
    [SrcAuth Q X Y R] (existence and content with one witness).

    What it captures and what it does not.
    - [seqcsi_idsound]: [SeqCSI Q X Y R] is exactly [OUnique R] plus
      [IdASound Q X Y R] (well-formed attribution);
    - [idsound_wf]: with [OUnique], [IdASound] gives source validity, so
      [seqri_identity]: [SeqRI] on lists (the abstract form of SD's
      [RequestIntegrity], IPSDBridge.ri_identity) is [OUnique],
      [OExcl] and [IdASound] of the projection, under [WUnique] and
      bounded final positions;
    - [binary_identity_iff]: with bounded final positions, the owner's
      binary form ([AttrWF], [OExists], [OUnique], [OExcl], [PairsIn])
      is [OUnique], [OExcl] and [IdASound];
    - the two structural conjuncts are not preservation properties:
      [idsound_mono]: [IdASound] is upward closed in the attribution,
      while [OUnique] and [OExcl] are downward closed;
      [idsound_not_excl] (a duplicated output) and [idsound_not_unique]
      (a merge) are authorised-sound and violate them.  They are
      properties of the authorisation's identity part (it must be a
      partial injection), not of the inclusion of intents.
    - [ordinary_not_identity]: ordinary authorised soundness of the
      induced content relation (IPSeqBridge.tasound_induced) is vacuous
      on an empty attribution, the identity-carrying one is not: the
      integrity reading needs identity in the intents. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import IPIntent IPPreserve IPRefine IPAuth IPCompose IPSeq IPSeqAuth IPSeqCount IPSeqBridge IPOrigin3 IPSeqCSI.
Import ListNotations.

(** ** Identity-carrying interpretation *)
Definition SeqSem {M I} (S : Sem M I) : Sem (list M) (nat * I) :=
  fun X ik => exists x, nth_error X (fst ik) = Some x /\ S x (snd ik).

Theorem seqsem_inj {M} (X X' : list M) :
  (forall ik, SeqSem (sself M) X ik <-> SeqSem (sself M) X' ik) -> X = X'.
Proof.
  intros H. apply nth_error_ext. intros n.
  destruct (nth_error X n) as [x|] eqn:E.
  - destruct (proj1 (H (n, x)) (ex_intro _ x (conj E eq_refl))) as (x' & E' & S). cbn in E', S.
    unfold sself, fsem in S. subst x. symmetry. exact E'.
  - destruct (nth_error X' n) as [x'|] eqn:E'; [|reflexivity].
    destruct (proj2 (H (n, x')) (ex_intro _ x' (conj E' eq_refl))) as (x & E2 & _). cbn in E2. congruence.
Qed.

Theorem seqsem_count {M I} (S : Sem M I) (X : list M) n :
  (forall x, In x X -> Interpretable S x) -> ((exists k, SeqSem S X (n, k)) <-> n < length X).
Proof.
  intros IX. split; [intros (k & x & E & _); apply nth_error_Some; cbn in E; congruence|].
  intros L. destruct (nth_error X n) as [x|] eqn:E; [|apply nth_error_None in E; lia].
  destruct (IX x (nth_error_In _ _ E)) as (k & Sk). exists k, x. auto.
Qed.

(** The induced relation on identity-carrying occurrences. *)
Definition InducedId {M1 M2} (X : list M1) (Y : list M2) (R : Attr) : Trans (nat * M1) (nat * M2) :=
  fun a c => R (fst a) (fst c) /\ nth_error X (fst a) = Some (snd a) /\ nth_error Y (fst c) = Some (snd c).

Theorem inducedid_attr {M1 M2} (X : list M1) (Y : list M2) R :
  AttrWF (length X) (length Y) R -> forall i p, R i p <-> exists x y, InducedId X Y R (i, x) (p, y).
Proof.
  intros W i p. split; [|intros (x & y & H & _); exact H].
  intros Rip. destruct (W i p Rip) as (Li & Lp).
  destruct (nth_error X i) as [x|] eqn:Ex; [|apply nth_error_None in Ex; lia].
  destruct (nth_error Y p) as [y|] eqn:Ey; [|apply nth_error_None in Ey; lia].
  exists x, y. split; [exact Rip|]. auto.
Qed.

(** The attribution read back from a relation on occurrences. *)
Definition attr_of {M1 M2} (T : Trans (nat * M1) (nat * M2)) : Attr := fun i p => exists x y, T (i, x) (p, y).

Theorem bij_relational_id {M1 M2} (X : list M1) (Y : list M2) R :
  AttrWF (length X) (length Y) R ->
  (Bij (length X) (length Y) R <-> Bij (length X) (length Y) (attr_of (InducedId X Y R))).
Proof.
  intros W. assert (E : forall i p, R i p <-> attr_of (InducedId X Y R) i p) by exact (inducedid_attr X Y R W).
  unfold Bij, AttrWF, OExists, OUnique, OExcl, OCover. split.
  - intros (W' & Ex & U & Xc & C). split; [intros i j H; apply W', E, H|].
    split; [intros j L; destruct (Ex j L) as (i & H); exists i; apply E, H|].
    split; [intros i i' j A B; apply (U i i' j); apply E; assumption|].
    split; [intros i j j' A B; apply (Xc i j j'); apply E; assumption|].
    intros i L. destruct (C i L) as (j & H). exists j. apply E, H.
  - intros (W' & Ex & U & Xc & C). split; [exact W|].
    split; [intros j L; destruct (Ex j L) as (i & H); exists i; apply E, H|].
    split; [intros i i' j A B; apply (U i i' j); apply E; assumption|].
    split; [intros i j j' A B; apply (Xc i j j'); apply E; assumption|].
    intros i L. destruct (C i L) as (j & H). exists j. apply E, H.
Qed.

(** The executions of IPSeqBridge.count_not_relational: same content relation, different identity-carrying relation. *)
Theorem inducedid_separates :
  (forall a c, Induced [true] [true] (rdiag 1) a c <-> Induced [true] [true; true] r_fork a c) /\
  ~ (forall a c, InducedId [true] [true] (rdiag 1) a c <-> InducedId [true] [true; true] r_fork a c).
Proof.
  split; [intros a c; rewrite induced_one, induced_fork; reflexivity|].
  intros H. destruct (proj2 (H (0, true) (1, true))) as (_ & _ & E).
  - split; [unfold r_fork; cbn; lia|]. split; reflexivity.
  - discriminate E.
Qed.

(** ** Authorisation fixing the identity attribution *)
Definition AttrAuth {I} (R : Attr) (A : Auth I) : Auth (nat * I) :=
  fun ik jl => R (fst ik) (fst jl) /\ A (snd ik) (snd jl).

Definition IntentSrcAuth {M1 M2 I} (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) (X : list M1) (Y : list M2) (R : Attr) : Prop :=
  forall p y k', nth_error Y p = Some y -> S2 y k' -> exists i x k, R i p /\ nth_error X i = Some x /\ S1 x k /\ A k k'.

Theorem asound_seqsem {M1 M2 I} (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) X Y R :
  ASound (AttrAuth R A) (SeqSem S1) (SeqSem S2) X Y <-> IntentSrcAuth A S1 S2 X Y R.
Proof.
  split.
  - intros H p y k' Ey Sk. destruct (H (p, k') (ex_intro _ y (conj Ey Sk))) as ([i k] & (x & Ex & S1k) & Ri & Ak).
    exists i, x, k. cbn in *. auto.
  - intros H [p k'] (y & Ey & Sk). destruct (H p y k' Ey Sk) as (i & x & k & Ri & Ex & S1k & Ak).
    exists (i, k). split; [exists x; auto|]. split; assumption.
Qed.

Definition IdASound {C} (Q : Auth C) (X Y : list C) (R : Attr) : Prop :=
  ASound (AttrAuth R Q) (SeqSem (sself C)) (SeqSem (sself C)) X Y.

Theorem idsound_srcauth {C} (Q : Auth C) X Y R : IdASound Q X Y R <-> SrcAuth Q X Y R.
Proof.
  unfold IdASound. rewrite asound_seqsem. unfold sself, fsem. split.
  - intros H j y Ey. destruct (H j y y Ey eq_refl) as (i & x & k & Ri & Ex & -> & Q'). exists i, x. auto.
  - intros H p y k' Ey ->. destruct (H p y Ey) as (i & x & Ri & Ex & Q'). exists i, x, x. auto.
Qed.

Theorem seqcsi_idsound {C} (Q : Auth C) X Y R :
  AttrWF (length X) (length Y) R -> (SeqCSI Q X Y R <-> OUnique R /\ IdASound Q X Y R).
Proof.
  intros W. rewrite (seqcsi_decompose Q X Y R W), idsound_srcauth. split.
  - intros (E & U & P). split; [exact U|exact (srcauth_of_pairs Q X Y R W E P)].
  - intros (U & H). destruct (proj1 (srcauth_unique_iff Q X Y R W U) H) as (E & P). auto.
Qed.

Theorem idsound_wf {C} (Q : Auth C) X Y R :
  DstIn (length Y) R -> OUnique R -> IdASound Q X Y R -> AttrWF (length X) (length Y) R.
Proof.
  intros D U H. apply attrwf_split. split; [|exact D]. intros i p Rip.
  destruct (nth_error Y p) as [y|] eqn:Ey; [|apply nth_error_None in Ey; pose proof (D i p Rip); lia].
  destruct (proj1 (idsound_srcauth Q X Y R) H p y Ey) as (i' & x & Ri' & Ex & _).
  rewrite (U i i' p Rip Ri'). apply nth_error_Some. congruence.
Qed.

Theorem seqri_identity {C} (Q : Auth C) (X Y : list C) R3 :
  DstIn (length Y) (proj3 R3) -> WUnique R3 ->
  (SeqRI (length X) (length Y) Q (nth_error X) (nth_error Y) R3 <->
   OUnique (proj3 R3) /\ OExcl (proj3 R3) /\ IdASound Q X Y (proj3 R3)).
Proof.
  intros D Wu. rewrite (seqri_binary _ _ Q _ _ R3 Wu). split.
  - intros (E & U & Xc & S & Ce & P). split; [exact U|]. split; [exact Xc|].
    assert (W : AttrWF (length X) (length Y) (proj3 R3)) by (apply attrwf_split; auto).
    apply idsound_srcauth. exact (srcauth_of_pairs Q X Y _ W E P).
  - intros (U & Xc & H). pose proof (idsound_wf Q X Y _ D U H) as W.
    destruct (proj1 (srcauth_unique_iff Q X Y _ W U) (proj1 (idsound_srcauth Q X Y _) H)) as (E & P).
    split; [exact E|]. split; [exact U|]. split; [exact Xc|]. split; [exact (proj1 (proj1 (attrwf_split _ _ _) W))|].
    split; [exact (proj2 (cexists_lists X Y _) W)|exact P].
Qed.

(** The owner's binary form and the identity-carrying form agree whenever final positions are bounded. *)
Theorem binary_identity_iff {C} (Q : Auth C) (X Y : list C) R :
  DstIn (length Y) R ->
  (AttrWF (length X) (length Y) R /\ OExists (length Y) R /\ OUnique R /\ OExcl R /\ PairsIn Q X Y R <->
   OUnique R /\ OExcl R /\ IdASound Q X Y R).
Proof.
  intros D. split.
  - intros (W & E & U & Xc & P). split; [exact U|]. split; [exact Xc|]. apply idsound_srcauth. exact (srcauth_of_pairs Q X Y R W E P).
  - intros (U & Xc & H). pose proof (idsound_wf Q X Y R D U H) as W.
    destruct (proj1 (srcauth_unique_iff Q X Y R W U) (proj1 (idsound_srcauth Q X Y R) H)) as (E & P). auto.
Qed.

(** ** What the inclusion of intents does not see *)
Theorem idsound_mono {C} (Q : Auth C) X Y (R R' : Attr) :
  (forall i p, R i p -> R' i p) -> IdASound Q X Y R -> IdASound Q X Y R'.
Proof.
  intros S H. apply idsound_srcauth. intros j y Ey. destruct (proj1 (idsound_srcauth Q X Y R) H j y Ey) as (i & x & Ri & Ex & Q').
  exists i, x. auto.
Qed.

Theorem ounique_antimono (R R' : Attr) : (forall i p, R i p -> R' i p) -> OUnique R' -> OUnique R.
Proof. intros S U i i' p A B. exact (U i i' p (S _ _ A) (S _ _ B)). Qed.

Theorem oexcl_antimono (R R' : Attr) : (forall i p, R i p -> R' i p) -> OExcl R' -> OExcl R.
Proof. intros S U i p p' A B. exact (U i p p' (S _ _ A) (S _ _ B)). Qed.

Theorem idsound_not_excl :
  IdASound eq [true] [true; true] r_fork /\ OUnique r_fork /\ ~ OExcl r_fork /\
  IdASound eq [true] [true] (rdiag 1) /\ OExcl (rdiag 1).
Proof.
  destruct indep_excl as (_ & _ & U & N & _). destruct (rdiag_all 1) as (_ & _ & _ & Xd & _).
  split; [|split; [exact U|split; [exact N|split; [|exact Xd]]]]; apply idsound_srcauth.
  - intros j y Ey. exists 0, true. split; [unfold r_fork; destruct j as [|[|j]]; [lia|lia|destruct j; discriminate]|].
    split; [reflexivity|]. destruct j as [|[|j]]; cbn in Ey; [congruence|congruence|destruct j; discriminate].
  - intros j y Ey. exists 0, true. destruct j as [|j]; [|destruct j; discriminate]. cbn in Ey.
    split; [unfold rdiag; lia|]. split; [reflexivity|congruence].
Qed.

Theorem idsound_not_unique :
  IdASound eq [true; true] [true] r_join /\ OExcl r_join /\ ~ OUnique r_join.
Proof.
  destruct indep_unique as (_ & _ & N & Xc & _). split; [|exact (conj Xc N)]. apply idsound_srcauth.
  intros j y Ey. destruct j as [|j]; [|destruct j; discriminate]. cbn in Ey. injection Ey as <-.
  exists 0, true. split; [unfold r_join; lia|]. auto.
Qed.

(** Ordinary authorised soundness of the induced content relation is vacuous on an empty attribution. *)
Theorem ordinary_not_identity :
  TASound eq sid sid (Induced [true] [true] (fun _ _ => False)) /\
  AuthContent eq sid sid [true] [true] (fun _ _ => False) /\
  ~ IdASound eq [true] [true] (fun _ _ => False).
Proof.
  split; [intros a c (i & j & [] & _)|]. split; [intros i j x y []|].
  intros H. destruct (proj1 (idsound_srcauth eq _ _ _) H 0 true eq_refl) as (i & x & [] & _).
Qed.
