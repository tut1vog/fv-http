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
