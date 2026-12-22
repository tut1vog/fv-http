(** * JD-C-V (file JCContract): what a comparison of candidates may conclude

    JDC-F13, the representability boundary of [JCComp.rdesc].
    [JCIndep.rdesc_not_universal] shows a legal reader record that no
    description produces.  [marks_not_universal]: the same holds for the
    starts and message ends alone, the part of the record T1 observes.
    Whether every reader's Q-CROSS or Q-END verdicts (for every writer)
    are those of some description is left open.

    JDC45, JDC48, comparing two candidates dimension by dimension when
    some outcomes are unknown.  [know]: for each dimension, [Some] outcome
    for the first candidate against the second, or [None] (no evidence).
    [verdict] is strict advantage, equality, incomparability, or
    insufficient evidence.
    - [verdict_stable]: a verdict other than [Insufficient] stays the same
      however the missing evidence turns out.
    - [insufficient_open]: an [Insufficient] verdict has two completions
      with different verdicts, so it says nothing either way.
    - [insufficient_not_defect]: under [Insufficient], for each candidate
      there is a completion where it is not strictly worse; missing
      evidence is never counted against a candidate.

    JDC-FINAL (JDC-F15, JDC-F16, JDC-F18), the revision of the contract.
    - [insufficient_one_sided], [one_sided_example]: a dimension already
      won is never lost by a completion, so [Insufficient] does not mean
      that both sides may still gain a strict advantage.
    - [equal_iff]: [Equal] holds exactly when every dimension is known and
      the same.
    - [revision_unprotected]: [verdict_stable] covers completions only;
      revising a known outcome or adding a dimension may change a verdict.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes JDDomain JDProfile JCLocal JCComp JCReady JCIndep.
Import ListNotations.

(** ** JDC-F13 *)
Theorem marks_not_universal : RealOk odd_real /\ ~ exists r, MarksFaithful r odd_real.
Proof.
  split; [exact (proj1 rdesc_not_universal)|]. intros (r & F).
  pose proof (F [ax1; bx1]) as H1. pose proof (F [bx1]) as H2.
  unfold odd_real in H1, H2. destruct (list_eq_dec _ [ax1; bx1] [ax1; bx1]) as [_|N]; [|congruence].
  destruct (list_eq_dec _ [bx1] [ax1; bx1]) as [E|_]; [discriminate|].
  unfold rmarks, run in H1, H2. cbn [length go] in H1, H2. destruct (r [ax1; bx1]) as [((m, c), k)|]; [|discriminate].
  destruct k; [discriminate|].
  destruct (r (skipn c [ax1; bx1])) as [((m', c'), k')|] eqn:E2; [|discriminate].
  cbn in H1. injection H1 as _ Hc _. subst c. cbn [skipn] in E2. rewrite E2 in H2. discriminate H2.
Qed.

(** ** JDC45, JDC48 *)
Inductive outcome := Better | Worse | Same.
Inductive verdict := StrictA | StrictB | Equal | Incomparable | Insufficient.

Definition know : Type := list (option outcome).

Definition has (o : outcome) (k : know) : bool :=
  existsb (fun x => match x with Some o' => match o, o' with Better, Better | Worse, Worse | Same, Same => true | _, _ => false end | None => false end) k.
Definition gap (k : know) : bool := existsb (fun x => match x with None => true | _ => false end) k.

Definition verdict_of (k : know) : verdict :=
  if has Better k && has Worse k then Incomparable
  else if gap k then Insufficient
  else if has Better k then StrictA
  else if has Worse k then StrictB
  else Equal.

(** [k'] completes [k]: same known outcomes, nothing missing. *)
Definition Completes (k' k : know) : Prop :=
  Forall2 (fun x' x => x' <> None /\ (x = None \/ x' = x)) k' k.

Lemma has_mono o k' k : Completes k' k -> has o k = true -> has o k' = true.
Proof.
  unfold has. induction 1 as [|x' x k' k (N & [->| ->]) _ IH]; [discriminate|cbn; intros H|cbn; intros H].
  - rewrite IH by exact H. apply orb_true_r.
  - apply orb_true_iff in H as [H|H]; [rewrite H; reflexivity|]. rewrite IH by exact H. apply orb_true_r.
Qed.

Lemma gap_none k' k : Completes k' k -> gap k' = false.
Proof. unfold gap. induction 1 as [|x' x k' k (N & _) _ IH]; [reflexivity|]. cbn. rewrite IH. destruct x'; [reflexivity|congruence]. Qed.

Lemma has_back o k' k : Completes k' k -> gap k = false -> has o k' = has o k.
Proof.
  unfold has. induction 1 as [|x' x k' k (N & [->| ->]) _ IH]; [reflexivity|cbn; discriminate|].
  cbn. intros G. apply orb_false_iff in G as [_ G]. rewrite IH by exact G. reflexivity.
Qed.

Theorem verdict_stable k k' : verdict_of k <> Insufficient -> Completes k' k -> verdict_of k' = verdict_of k.
Proof.
  intros V C. unfold verdict_of in *.
  destruct (has Better k && has Worse k) eqn:BW.
  - apply andb_true_iff in BW as [B W]. rewrite (has_mono _ _ _ C B), (has_mono _ _ _ C W). reflexivity.
  - destruct (gap k) eqn:G; [contradiction V; reflexivity|]. rewrite (gap_none _ _ C), !(has_back _ _ _ C G), BW. reflexivity.
Qed.

(** Fill every gap with [o]. *)
Definition fill (o : outcome) (k : know) : know := map (fun x => match x with None => Some o | _ => x end) k.

Lemma fill_completes o k : Completes (fill o k) k.
Proof. induction k as [|x k IH]; [constructor|]. constructor; [|exact IH]. destruct x; split; try discriminate; auto. Qed.

Lemma fill_has o k : gap k = true -> has o (fill o k) = true.
Proof.
  unfold gap, has, fill. induction k as [|x k IH]; [discriminate|]. cbn [existsb map]. destruct x as [o'|].
  - intros G. rewrite IH by exact G. apply orb_true_r.
  - intros _. destruct o; reflexivity.
Qed.

Lemma fill_keeps o o' k : has o' k = true -> has o' (fill o k) = true.
Proof. intros H. exact (has_mono _ _ _ (fill_completes o k) H). Qed.

Lemma fill_other o o' k : o <> o' -> has o' (fill o k) = has o' k.
Proof.
  intros D. unfold has, fill. induction k as [|x k IH]; [reflexivity|]. cbn [existsb map]. rewrite IH.
  destruct x as [o1|]; [reflexivity|]. f_equal. destruct o, o'; congruence.
Qed.

Theorem insufficient_open k : verdict_of k = Insufficient ->
  Completes (fill Better k) k /\ Completes (fill Worse k) k /\ verdict_of (fill Better k) <> verdict_of (fill Worse k).
Proof.
  intros V. split; [apply fill_completes|split; [apply fill_completes|]]. unfold verdict_of in V.
  destruct (has Better k && has Worse k) eqn:BW; [discriminate|]. destruct (gap k) eqn:G; [|destruct (has Better k), (has Worse k); discriminate].
  assert (B1 : has Better (fill Better k) = true) by (apply fill_has, G).
  assert (W2 : has Worse (fill Worse k) = true) by (apply fill_has, G).
  unfold verdict_of.
  rewrite B1, W2, (gap_none _ _ (fill_completes Better k)), (gap_none _ _ (fill_completes Worse k)).
  rewrite (fill_other Better Worse k), (fill_other Worse Better k) by discriminate.
  destruct (has Worse k) eqn:W1, (has Better k) eqn:B2; cbn in BW |- *; try discriminate BW; discriminate.
Qed.

Theorem insufficient_not_defect k : verdict_of k = Insufficient ->
  (exists k', Completes k' k /\ verdict_of k' <> StrictB) /\ (exists k', Completes k' k /\ verdict_of k' <> StrictA).
Proof.
  intros V. assert (G : gap k = true).
  { unfold verdict_of in V. destruct (_ && _); [discriminate|]. destruct (gap k); [reflexivity|]. destruct (has Better k), (has Worse k); discriminate. }
  split; [exists (fill Better k)|exists (fill Worse k)]; split; try apply fill_completes; unfold verdict_of.
  - rewrite (fill_has Better k G). destruct (has Worse (fill Better k)); [discriminate|]. rewrite (gap_none _ _ (fill_completes Better k)). discriminate.
  - rewrite (fill_has Worse k G), andb_true_r. destruct (has Better (fill Worse k)); [discriminate|]. rewrite (gap_none _ _ (fill_completes Worse k)). discriminate.
Qed.

(** ** JDC-FINAL (JDC-F15, JDC-F16, JDC-F18) *)

(** JDC-F15.  A dimension already won stays won: if [k] has a dimension
    where the first candidate is better, no completion makes the second
    strictly better (and symmetrically).  So [Insufficient] does not mean
    that either side may still win. *)
Theorem insufficient_one_sided k k' : Completes k' k ->
  (has Better k = true -> verdict_of k' <> StrictB) /\ (has Worse k = true -> verdict_of k' <> StrictA).
Proof.
  intros C. split; intros H; unfold verdict_of; rewrite (has_mono _ _ _ C H).
  - destruct (has Worse k'); cbn; [discriminate|]. destruct (gap k'); discriminate.
  - rewrite andb_true_r. destruct (has Better k'); [discriminate|]. destruct (gap k'); discriminate.
Qed.

(** The example of the review: better on one dimension, unknown on the
    other.  The completions give strict advantage to the first candidate
    or incomparability, never to the second. *)
Theorem one_sided_example : verdict_of [Some Better; None] = Insufficient /\
  forall k', Completes k' [Some Better; None] -> verdict_of k' = StrictA \/ verdict_of k' = Incomparable.
Proof.
  split; [reflexivity|]. intros k' C.
  destruct k' as [|x1 [|x2 [|x3 k']]]; inversion C as [|a b c d (N1 & E1) C2]; subst; inversion C2 as [|a' b' c' d' (N2 & _) C3]; subst; inversion C3; subst.
  destruct E1 as [E1|E1]; [discriminate|subst]. destruct x2 as [[| |]|]; [left|right|left|contradiction N2]; reflexivity.
Qed.

(** JDC-F16.  [Equal]: every dimension known and the same. *)
Lemma has_gap_same k : Forall (fun x => x = Some Same) k <-> gap k = false /\ has Better k = false /\ has Worse k = false.
Proof.
  unfold gap, has. induction k as [|x k IH]; cbn; [split; [auto|constructor]|]. split.
  - intros F. inversion F as [|y l E F']; subst. apply IH in F' as (A & B & D). cbn. auto.
  - intros (A & B & D). destruct x as [[| |]|]; try discriminate. constructor; [reflexivity|]. apply IH. auto.
Qed.

Theorem equal_iff k : verdict_of k = Equal <-> Forall (fun x => x = Some Same) k.
Proof.
  rewrite has_gap_same. unfold verdict_of.
  destruct (has Better k), (has Worse k), (gap k); cbn; split; intros H; try discriminate; try (destruct H as (? & ? & ?); discriminate); auto.
Qed.

(** JDC-F18.  [verdict_stable] covers completions only.  Revising a known
    outcome, or adding a dimension (which is not a completion: [Completes]
    keeps the dimensions), can change any verdict. *)
Theorem revision_unprotected :
  verdict_of [Some Better] = StrictA /\ verdict_of [Some Worse] = StrictB /\ ~ Completes [Some Worse] [Some Better] /\
  verdict_of [Some Better; Some Worse] = Incomparable /\ ~ Completes [Some Better; Some Worse] [Some Better].
Proof.
  repeat split; try reflexivity.
  - intros C. inversion C as [|a b c d (_ & [E|E]) _]; discriminate.
  - intros C. inversion C as [|a b c d _ C2]. inversion C2.
Qed.
