(** * Invariance, determination, decidability (BB04).

    Three different things can be said of a property [S] of profiles and
    the evidence of the 24 probes:

    | notion        | statement                                         | status |
    |---------------|---------------------------------------------------|--------|
    | invariance    | [S] is constant on acceptance classes ([ClassInvariant]) | [ProfileEquiv.covers_invariant], [backend_invariant] |
    | determination | all candidates agree on [S] ([DeterminedPlus])    | [invariant_determined_plus] |
    | decidability  | a verdict Confirmed or Refuted can be produced     | needs [S t \/ ~ S t]; computed by [decide_verdict] from a boolean test of [S] |

    - [invariant_determined_plus], [invariant_not_undetermined],
      [invariant_not_conflict]: for an invariant [S] the probes never leave
      it Undetermined and never conflict.
    - [verdict_iff_decidable]: that the verdict is one of Confirmed or
      Refuted is exactly [S t \/ ~ S t].  In Rocq's logic invariance does
      not give this disjunction; for [Refine.gamma W] and
      [Refine.NoSmuggle F], which quantify over all writes and all
      inputs, it is not given by any theorem of this development.
      [verdict_of_backend] states it for them.
    - [decide_verdict]: an executable verdict from a boolean test [sb] of
      [S] and an arbitrary oracle (any black box seen on the 24 probes):
      Conflict if no profile explains the answers, otherwise [sb] applied
      to one candidate.  [decide_verdict_any]: the verdict is the
      [Judged] one for every oracle; [decide_verdict_correct]: for the
      oracle of a profile [t], it is Confirmed exactly when [S t]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main ReqFwd Refine Candidates ObsEquiv H1Infer
  InferenceValidation InferResult ProfileEquiv.
Import ListNotations.

Definition ClassInvariant (S : Profile -> Prop) : Prop :=
  forall p q, acc_equiv p q -> S p -> S q.

(** ** Determination *)

Theorem invariant_determined_plus S t :
  ClassInvariant S -> DeterminedPlus semA Hall (E_of t) S.
Proof.
  intros Hi. split; [exists t; apply h1_truth_kept|].
  intros p q Hp Hq. pose proof (cand_behaviour t p q Hp Hq) as Hpq.
  split; apply Hi; [exact Hpq|apply acc_equiv_sym, Hpq].
Qed.

Theorem invariant_not_undetermined S t :
  ClassInvariant S -> ~ Judged semA Hall (E_of t) S Undetermined.
Proof.
  intros Hi (p & q & Hp & Hq & Sp & Sq). apply Sq.
  apply (Hi p q); [exact (cand_behaviour t p q Hp Hq)|exact Sp].
Qed.

Theorem invariant_not_conflict S t : ~ Judged semA Hall (E_of t) S Conflict.
Proof. intros H. exact (H t (h1_truth_kept t)). Qed.

(** ** Decidability *)

Theorem verdict_iff_decidable S t :
  ClassInvariant S ->
  (Judged semA Hall (E_of t) S Confirmed \/ Judged semA Hall (E_of t) S Refuted) <-> (S t \/ ~ S t).
Proof.
  intros Hi. split.
  - intros [[_ H]|[_ H]]; [left|right]; apply H, h1_truth_kept.
  - pose proof (property_verdict_transfer S t Hi) as [H1 H2]. intros [Hs|Hs]; [left|right]; auto.
Qed.

(** For back-end properties read pointwise ([Refine.gamma W],
    [Refine.NoSmuggle F]): a Confirmed-or-Refuted verdict is exactly the
    excluded middle of the property at the true back end. *)
Theorem verdict_of_backend (SB : backend -> Prop) t :
  Pointwise SB ->
  (Judged semA Hall (E_of t) (fun q => SB (be_spec q)) Confirmed \/
   Judged semA Hall (E_of t) (fun q => SB (be_spec q)) Refuted) <->
  (SB (be_spec t) \/ ~ SB (be_spec t)).
Proof.
  intros Hp. apply verdict_iff_decidable. intros p q He. exact (proj1 (backend_invariant SB p q Hp He)).
Qed.

Corollary verdict_of_faithful W t :
  (Judged semA Hall (E_of t) (fun q => gamma W (be_spec q)) Confirmed \/
   Judged semA Hall (E_of t) (fun q => gamma W (be_spec q)) Refuted) <->
  (gamma W (be_spec t) \/ ~ gamma W (be_spec t)).
Proof. apply verdict_of_backend, pointwise_gamma. Qed.

Corollary verdict_of_no_smuggle F t :
  (Judged semA Hall (E_of t) (fun q => NoSmuggle F (be_spec q)) Confirmed \/
   Judged semA Hall (E_of t) (fun q => NoSmuggle F (be_spec q)) Refuted) <->
  (NoSmuggle F (be_spec t) \/ ~ NoSmuggle F (be_spec t)).
Proof. apply verdict_of_backend, pointwise_nosmuggle. Qed.

(** ** An executable verdict *)

Definition decide_verdict (sb : Profile -> bool) (o : bytes -> bool) : verdict4 :=
  match infer_r o with
  | IConflict => Conflict
  | IConsistent s => if sb (decode s) then Confirmed else Refuted
  end.

(** Two candidates of any oracle have the same acceptance. *)
Lemma box_cands_equiv o p q :
  Cand semA Hall (E_box o) p -> Cand semA Hall (E_box o) q -> acc_equiv p q.
Proof.
  intros Hp Hq. apply probes_separate. intros k Hk.
  rewrite !probe_formula by exact Hk.
  rewrite (proj1 (cand_box o p) Hp k Hk), (proj1 (cand_box o q) Hq k Hk). reflexivity.
Qed.

Theorem decide_verdict_any (S : Profile -> Prop) (sb : Profile -> bool) o :
  ClassInvariant S -> (forall p, sb p = true <-> S p) ->
  Judged semA Hall (E_box o) S (decide_verdict sb o).
Proof.
  intros Hi Hb. unfold decide_verdict. destruct (infer_r o) as [|s] eqn:E.
  - exact (proj1 (infer_conflict_iff o) E).
  - pose proof (infer_consistent_nonempty o s E) as Hd.
    destruct (sb (decode s)) eqn:Es; (split; [exists (decode s); exact Hd|]); intros q Hq.
    + apply (Hi (decode s) q (box_cands_equiv o _ _ Hd Hq)), Hb, Es.
    + intros Sq. apply (Hi q (decode s) (box_cands_equiv o _ _ Hq Hd)), Hb in Sq.
      rewrite Sq in Es. discriminate.
Qed.

Lemma box_of_profile t : E_box (facc t) = E_of t.
Proof. reflexivity. Qed.

Theorem decide_verdict_correct (S : Profile -> Prop) (sb : Profile -> bool) t :
  ClassInvariant S -> (forall p, sb p = true <-> S p) ->
  Judged semA Hall (E_of t) S (decide_verdict sb (facc t)) /\
  (decide_verdict sb (facc t) = Confirmed <-> S t) /\
  (decide_verdict sb (facc t) = Refuted <-> ~ S t).
Proof.
  intros Hi Hb. pose proof (decide_verdict_any S sb (facc t) Hi Hb) as J. rewrite box_of_profile in J.
  split; [exact J|]. pose proof (property_verdict_transfer S t Hi) as [C R].
  split; split.
  - intros E. rewrite E in J. exact (proj2 J t (h1_truth_kept t)).
  - intros Hs. eapply judged_unique; [exact J|exact (C Hs)].
  - intros E. rewrite E in J. exact (proj2 J t (h1_truth_kept t)).
  - intros Hs. eapply judged_unique; [exact J|exact (R Hs)].
Qed.
