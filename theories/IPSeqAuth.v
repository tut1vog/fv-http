(** * IP56-IP57 (file IPSeqAuth): authorised content along the actual attribution

    Intent Preservation (IP), phase IV-A.  Abstract; depends only on IP
    files and Stdlib.  No axiom is used.

    IP56, per-message authorised preservation on the actual attribution.
    [PairsIn Q X Y R]: every attributed pair of occurrences satisfies
    the message relation [Q]; [AuthContent A S1 S2 X Y R] is [PairsIn
    (ASound A S1 S2)] and [AuthExactContent] is [PairsIn (AExact A S1
    S2)] (IP-III-B's guarantees, but only on the pairs the execution
    actually attributes).
    Shared against separate witnesses (the sequence analogue of
    [IPAuth.apres_not_asoundp] and [IPAuthBridge.econf_not_split]):
    - [SrcAuth Q X Y R]: every output occurrence has a source that also
      authorises it (one witness);
    - separate witnesses: [OExists] (every output has some source) and
      [SomeAuth Q X Y] (every output is authorised by some input
      occurrence, not necessarily its source).
    Results: [srcauth_split] (shared gives separate); [sep_not_shared]
    (separate does not give shared even when the attribution is the
    identity, a bijection and order preserving: each output is equal to
    the other input); [sep_shared_single] (a one-message input: the two
    witnesses coincide, as for an unambiguous input in IP46);
    [srcauth_of_pairs] ([OExists] and [PairsIn] give [SrcAuth]);
    [srcauth_unique_iff] (with [OUnique], [SrcAuth] is exactly [OExists]
    and [PairsIn]); [srcauth_not_pairs] (without [OUnique] it is not: an
    authorising source and a non-authorising second source).

    IP57, content authorisation and message count are independent, on
    single executions (the sequence-level versions of
    [IPInstance5.taexact_duplicates] and [IPInstance5.taexact_merges],
    which only exhibit relations):
    - [seq_duplicates]: one input [false], two different outputs [false]
      and [true], both attributed to the input, each pair authorised-exact
      for [IPInstance5.from_false]; so [m = 2], [n = 1];
    - [seq_merges]: two inputs, one output attributed to both, each pair
      authorised-exact for [IPInstance5.to_true]; so [m = 1], [n = 2];
    - [count_not_auth]: one input, one output, identity attribution (all
      origin properties and order hold), the pair not authorised. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import IPIntent IPPreserve IPCompose IPAuth IPInstance5 IPSeq.
Import ListNotations.

(** ** IP56 *)
Definition PairsIn {M1 M2} (Q : M1 -> M2 -> Prop) (X : list M1) (Y : list M2) (R : Attr) : Prop :=
  forall i j x y, R i j -> nth_error X i = Some x -> nth_error Y j = Some y -> Q x y.

Definition AuthContent {M1 M2 I} (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) X Y R : Prop :=
  PairsIn (ASound A S1 S2) X Y R.

Definition AuthExactContent {M1 M2 I} (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) X Y R : Prop :=
  PairsIn (AExact A S1 S2) X Y R.

(** One witness: the source authorises. *)
Definition SrcAuth {M1 M2} (Q : M1 -> M2 -> Prop) (X : list M1) (Y : list M2) (R : Attr) : Prop :=
  forall j y, nth_error Y j = Some y -> exists i x, R i j /\ nth_error X i = Some x /\ Q x y.

(** Some input occurrence authorises (not necessarily the source). *)
Definition SomeAuth {M1 M2} (Q : M1 -> M2 -> Prop) (X : list M1) (Y : list M2) : Prop :=
  forall j y, nth_error Y j = Some y -> exists i x, nth_error X i = Some x /\ Q x y.

Theorem pin_mono {M1 M2} (Q Q' : M1 -> M2 -> Prop) X Y R :
  (forall x y, Q x y -> Q' x y) -> PairsIn Q X Y R -> PairsIn Q' X Y R.
Proof. intros S H i j x y Rij Ex Ey. apply S, (H i j x y Rij Ex Ey). Qed.

Theorem pin_sub {M1 M2} (Q : M1 -> M2 -> Prop) X Y (R R' : Attr) :
  (forall i j, R' i j -> R i j) -> PairsIn Q X Y R -> PairsIn Q X Y R'.
Proof. intros S H i j x y Rij. apply H, S, Rij. Qed.

Theorem authexact_content {M1 M2 I} (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) X Y R :
  AuthExactContent A S1 S2 X Y R -> AuthContent A S1 S2 X Y R.
Proof. apply pin_mono. intros x y H. exact (proj1 H). Qed.

(** Vacuity: meaningless outputs are authorised for every [A]. *)
Theorem authcontent_uninterp {M1 M2 I} (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) X Y R :
  (forall y, In y Y -> ~ Interpretable S2 y) -> AuthContent A S1 S2 X Y R.
Proof. intros N i j x y _ _ Ey. apply asound_uninterp, N, (nth_error_In _ _ Ey). Qed.

Theorem srcauth_split {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  SrcAuth Q X Y R -> OExists (length Y) R /\ SomeAuth Q X Y.
Proof.
  intros H. split.
  - intros j L. destruct (nth_error Y j) as [y|] eqn:E; [|apply nth_error_None in E; lia].
    destruct (H j y E) as (i & _ & Rij & _). exists i. exact Rij.
  - intros j y E. destruct (H j y E) as (i & x & _ & Ex & Q'). exists i, x. auto.
Qed.

Theorem srcauth_of_pairs {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  AttrWF (length X) (length Y) R -> OExists (length Y) R -> PairsIn Q X Y R -> SrcAuth Q X Y R.
Proof.
  intros W E P j y Ey. assert (Lj : j < length Y) by (apply nth_error_Some; congruence).
  destruct (E j Lj) as (i & Rij). destruct (nth_error X i) as [x|] eqn:Ex.
  - exists i, x. split; [exact Rij|]. split; [exact Ex|exact (P i j x y Rij Ex Ey)].
  - apply nth_error_None in Ex. destruct (W i j Rij). lia.
Qed.

Theorem srcauth_pairs {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  OUnique R -> SrcAuth Q X Y R -> PairsIn Q X Y R.
Proof.
  intros U H i j x y Rij Ex Ey. destruct (H j y Ey) as (i' & x' & Ri' & Ex' & Qxy).
  rewrite (U i i' j Rij Ri') in Ex. rewrite Ex in Ex'. injection Ex' as <-. exact Qxy.
Qed.

Theorem srcauth_unique_iff {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  AttrWF (length X) (length Y) R -> OUnique R ->
  (SrcAuth Q X Y R <-> OExists (length Y) R /\ PairsIn Q X Y R).
Proof.
  intros W U. split.
  - intros H. split; [exact (proj1 (srcauth_split Q X Y R H))|exact (srcauth_pairs Q X Y R U H)].
  - intros [E P]. exact (srcauth_of_pairs Q X Y R W E P).
Qed.

(** A one-message input: the source and the authorising input are the same occurrence. *)
Theorem sep_shared_single {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  length X = 1 -> AttrWF (length X) (length Y) R -> OExists (length Y) R -> SomeAuth Q X Y -> SrcAuth Q X Y R.
Proof.
  intros L1 W E S j y Ey. destruct (S j y Ey) as (i & x & Ex & Qxy).
  assert (Lj : j < length Y) by (apply nth_error_Some; congruence).
  destruct (E j Lj) as (i' & Ri'). destruct (W i' j Ri') as (Li' & _).
  assert (Li : i < length X) by (apply nth_error_Some; congruence).
  exists i, x. split; [replace i with i' by lia; exact Ri'|]. auto.
Qed.

(** The identity interpretation on [bool]: authorised soundness for [eq] is equality. *)
Lemma asound_sid x y : ASound eq sid sid x y <-> x = y.
Proof.
  unfold ASound, sid, fsem. split; [intros H; destruct (H y eq_refl) as (i & -> & E); exact E|].
  intros <- j Ej. exists x. split; [reflexivity|symmetry; exact Ej].
Qed.

(** Separate witnesses do not give a shared one, even for the identity attribution. *)
Theorem sep_not_shared :
  AttrWF 2 2 (rdiag 2) /\ OExists 2 (rdiag 2) /\ OUnique (rdiag 2) /\ OExcl (rdiag 2) /\ OCover 2 (rdiag 2) /\ OrderPres (rdiag 2) /\
  SomeAuth (ASound eq sid sid) [false; true] [true; false] /\
  ~ SrcAuth (ASound eq sid sid) [false; true] [true; false] (rdiag 2) /\
  ~ AuthContent eq sid sid [false; true] [true; false] (rdiag 2).
Proof.
  destruct (rdiag_all 2) as (W & E & U & X & C & O). repeat (split; [assumption|]). split; [|split].
  - intros j y Ey. destruct j as [|[|j]]; cbn in Ey; [injection Ey as <-; exists 1, true|injection Ey as <-; exists 0, false|destruct j; discriminate].
    all: split; [reflexivity|apply asound_sid; reflexivity].
  - intros H. destruct (H 0 true eq_refl) as (i & x & (-> & _) & Ex & A). cbn in Ex. injection Ex as <-.
    apply asound_sid in A. discriminate A.
  - intros H. specialize (H 0 0 false true ltac:(unfold rdiag; lia) eq_refl eq_refl). apply asound_sid in H. discriminate H.
Qed.

(** Without [OUnique], a shared witness does not cover every attributed pair. *)
Theorem srcauth_not_pairs :
  AttrWF 2 1 r_join /\ SrcAuth (ASound eq sid sid) [true; false] [true] r_join /\
  ~ PairsIn (ASound eq sid sid) [true; false] [true] r_join.
Proof.
  split; [exact (proj1 indep_unique)|]. split.
  - intros j y Ey. destruct j as [|j]; [|destruct j; discriminate]. cbn in Ey. injection Ey as <-.
    exists 0, true. split; [unfold r_join; lia|]. split; [reflexivity|apply asound_sid; reflexivity].
  - intros H. specialize (H 1 0 false true ltac:(unfold r_join; lia) eq_refl eq_refl). apply asound_sid in H. discriminate H.
Qed.

(** ** IP57 *)
Lemma aexact_from_false y : AExact from_false sid sid false y.
Proof.
  unfold AExact, ASound, AComplete, sid, fsem, from_false. split.
  - intros j _. exists false. auto.
  - intros i Ei. exists y. auto.
Qed.

Lemma aexact_to_true x : AExact to_true sid sid x true.
Proof.
  unfold AExact, ASound, AComplete, sid, fsem, to_true. split.
  - intros j Ej. exists x. auto.
  - intros i _. exists true. auto.
Qed.

(** One execution: one input message, two different output messages, each authorised-exact. *)
Theorem seq_duplicates :
  AuthExactContent from_false sid sid [false] [false; true] r_fork /\
  AttrWF 1 2 r_fork /\ OExists 2 r_fork /\ OUnique r_fork /\ OCover 1 r_fork /\ ~ OExcl r_fork /\
  length [false; true] = 2 /\ length [false] = 1 /\ false <> true.
Proof.
  destruct indep_excl as (W & E & U & N & C & _). split; [|repeat (split; [assumption|]); repeat split; discriminate].
  intros i j x y [-> _] Ex _. cbn in Ex. injection Ex as <-. apply aexact_from_false.
Qed.

(** One execution: two different input messages, one output message, each pair authorised-exact. *)
Theorem seq_merges :
  AuthExactContent to_true sid sid [false; true] [true] r_join /\
  AttrWF 2 1 r_join /\ OExists 1 r_join /\ ~ OUnique r_join /\ OExcl r_join /\ OCover 2 r_join /\
  length [true] = 1 /\ length [false; true] = 2 /\ false <> true.
Proof.
  destruct indep_unique as (W & E & N & X & C & _). split; [|repeat (split; [assumption|]); repeat split; discriminate].
  intros i j x y [_ ->] _ Ey. cbn in Ey. injection Ey as <-. apply aexact_to_true.
Qed.

(** Authorised content does not give count preservation; count preservation does not give authorised content. *)
Theorem auth_not_count :
  exists (X Y : list bool) R, AuthExactContent from_false sid sid X Y R /\ AttrWF (length X) (length Y) R /\
    OExists (length Y) R /\ OUnique R /\ OCover (length X) R /\ length Y <> length X.
Proof.
  destruct seq_duplicates as (A & W & E & U & C & _). exists [false], [false; true], r_fork. repeat (split; [assumption|]). discriminate.
Qed.

Theorem count_not_auth :
  AttrWF 1 1 (rdiag 1) /\ OExists 1 (rdiag 1) /\ OUnique (rdiag 1) /\ OExcl (rdiag 1) /\ OCover 1 (rdiag 1) /\ OrderPres (rdiag 1) /\
  length [false] = length [true] /\ ~ AuthContent eq sid sid [true] [false] (rdiag 1).
Proof.
  destruct (rdiag_all 1) as (W & E & U & X & C & O). repeat (split; [assumption|]). split; [reflexivity|].
  intros H. specialize (H 0 0 true false ltac:(unfold rdiag; lia) eq_refl eq_refl). apply asound_sid in H. discriminate H.
Qed.
