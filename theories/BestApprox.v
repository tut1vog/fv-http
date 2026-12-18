(** * Candidates as best approximations (BF01–BF10).

    Approximation.v (BE) defines upper and lower profile approximations of
    an implementation [I] and shows that a greatest lower one need not
    exist.  Here the probe candidates of [I] are tied to them.

    - BF01: [fixed_target_not_necessary]: for a fixed target the premises
      of [impl_trace_of_confirmed] are not necessary ([I] := [extra] is
      trace-covered by [lenient] without an upper representation); their
      necessity is for the rule uniform in the target, made exact by BF06.
    - BF02: [GreatestLower], [LowerRepresented].
    - BF03: [candidate_upper_is_least]: a candidate that is an upper
      approximation is the least one; [upper_represented_has_least].
    - BF04: [candidate_lower_is_greatest]: a candidate that is a lower
      approximation is the greatest one; [lower_represented_has_greatest].
    - BF05: [candidates_equiv]: all candidates accept the same inputs;
      [exact_iff_two_sided]: [I] is accepted exactly like a candidate iff
      it is both upper and lower represented.
    - BF06: [SoundPlus I]: every Confirmed coverage verdict for [I] gives
      trace coverage.  [sound_plus_iff]: with a candidate, [SoundPlus I] iff
      the generic part and [UpperRepresented I]; [sound_plus_conflict]:
      without one [SoundPlus I] holds vacuously, so the premise is needed.
    - BF08: [minimal_least_of_meet_closed]; [classical_minimal_upper] and
      [classical_least_upper] under an excluded-middle hypothesis (a
      hypothesis of the theorem, not an axiom).
    - BF09: [MinimalUpper], [MaximalLower]; [classical_maximal_lower];
      [only0_maximal], [only6_maximal]: the two lower approximations of
      [no_greatest_lower] are both maximal and not equivalent.
    - BF10: [least_upper_computed]: under [UpperRepresented I] the least
      upper approximation is the decoded inference summary;
      [upper_rep_not_identifiable]: [UpperRepresented] is not determined
      by the probe answers. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main Mono SpRun CloseExec Candidates ObsEquiv H1Infer
  InferenceValidation InferResult Coverage ProfileEquiv CloseCoverage PropertyVerdict ClassCount
  ParserSpace PrefixSufficient CoverDecomp BehaviourOrder Approximation.
Import ListNotations.

Lemma cand_obs I p : Cand semA Hall (E_box (oracle_of I)) p -> forall k, k < 24 -> pform k p = acc (I (probe_at k)).
Proof. intros H k Hk. apply (proj1 (cand_box _ p) H k Hk). Qed.

(** ** BF01 *)

Theorem fixed_target_not_necessary :
  TraceCoverage extra lenient /\ SemanticCloseCoverage extra lenient /\ ~ UpperRepresented extra.
Proof.
  destruct upper_needed as (Hg & _ & Hn & _).
  split; [apply semantic_close_iff_trace, Hg|]. split; [exact Hg|exact Hn].
Qed.

(** ** BF02 *)

Definition GreatestLower (I : parser) (g : Profile) : Prop := Lower I g /\ forall p, Lower I p -> accept_le p g.

Definition LowerRepresented (I : parser) : Prop := exists p, Cand semA Hall (E_box (oracle_of I)) p /\ Lower I p.

(** ** BF03–BF04 *)

Theorem candidate_upper_is_least I p : Cand semA Hall (E_box (oracle_of I)) p -> Upper I p -> LeastUpper I p.
Proof.
  intros Hc Hu. split; [exact Hu|]. intros q Hq. apply accept_le_iff_obs. intros k Hk Hp.
  rewrite (cand_obs I p Hc k Hk) in Hp. rewrite <- (probe_formula k q Hk). apply Hq, Hp.
Qed.

Corollary upper_represented_has_least I : UpperRepresented I -> exists p, LeastUpper I p.
Proof. intros (p & Hc & Hu). exists p. apply candidate_upper_is_least; assumption. Qed.

Theorem candidate_lower_is_greatest I p : Cand semA Hall (E_box (oracle_of I)) p -> Lower I p -> GreatestLower I p.
Proof.
  intros Hc Hl. split; [exact Hl|]. intros q Hq. apply accept_le_iff_obs. intros k Hk Hp.
  rewrite (cand_obs I p Hc k Hk). apply Hq. rewrite (probe_formula k q Hk). exact Hp.
Qed.

Corollary lower_represented_has_greatest I : LowerRepresented I -> exists p, GreatestLower I p.
Proof. intros (p & Hc & Hl). exists p. apply candidate_lower_is_greatest; assumption. Qed.

Theorem greatest_lower_unique I g1 g2 : GreatestLower I g1 -> GreatestLower I g2 -> acc_equiv g1 g2.
Proof. intros [H1 L1] [H2 L2]. apply accept_le_antisym; [apply L2, H1|apply L1, H2]. Qed.

(** ** BF05 *)

Theorem candidates_equiv I p q : Cand semA Hall (E_box (oracle_of I)) p -> Cand semA Hall (E_box (oracle_of I)) q -> accept_le p q.
Proof.
  intros Hp Hq. apply accept_le_iff_obs. intros k Hk E.
  rewrite (cand_obs I q Hq k Hk), <- (cand_obs I p Hp k Hk). exact E.
Qed.

Theorem exact_iff_two_sided I :
  (exists p, Cand semA Hall (E_box (oracle_of I)) p /\ forall x, acc (I x) = facc p x) <-> UpperRepresented I /\ LowerRepresented I.
Proof.
  split.
  - intros (p & Hc & He). split; exists p; split; try exact Hc; intros x Hx; [rewrite <- He|rewrite He]; exact Hx.
  - intros [(pU & HcU & HU) (pL & HcL & HL)]. exists pU. split; [exact HcU|].
    apply (sandwich_exact I pL pU HL HU). apply (candidates_equiv I); assumption.
Qed.

(** ** BF06 *)

Definition SoundPlus (I : parser) : Prop :=
  forall q, Judged semA Hall (E_box (oracle_of I)) (TraceProp q) Confirmed -> TraceCoverage I q.

Theorem sound_plus_iff I :
  (exists p, Cand semA Hall (E_box (oracle_of I)) p) ->
  (SoundPlus I <-> SemanticCloseCoverage I lenient /\ UpperRepresented I).
Proof.
  intros (p & Hp). split.
  - intros H. assert (Ht : TraceCoverage I p).
    { apply H. split; [exists p; exact Hp|]. intros p' Hp'. unfold TraceProp.
      apply (profile_cover_iff p' p). apply (candidates_equiv I); assumption. }
    apply trace_decomp in Ht as [Hl Ha]. split; [apply semantic_close_iff_trace, Hl|].
    exists p. split; [exact Hp|exact Ha].
  - intros [Hg Hu] q. apply impl_trace_of_confirmed; assumption.
Qed.

Theorem sound_plus_conflict I : (forall p, ~ Cand semA Hall (E_box (oracle_of I)) p) -> SoundPlus I /\ ~ UpperRepresented I.
Proof.
  intros N. split.
  - intros q [(p & Hp) _]. destruct (N p Hp).
  - intros (p & Hp & _). exact (N p Hp).
Qed.

(** ** BF08–BF09: minimal and maximal approximations *)

Definition MinimalUpper (I : parser) (u : Profile) : Prop :=
  Upper I u /\ forall p, Upper I p -> accept_le p u -> accept_le u p.
Definition MaximalLower (I : parser) (g : Profile) : Prop :=
  Lower I g /\ forall p, Lower I p -> accept_le g p -> accept_le p g.

Theorem minimal_least_of_meet_closed I u :
  (forall p q, Upper I p -> Upper I q -> Upper I (meet p q)) -> MinimalUpper I u -> LeastUpper I u.
Proof.
  intros Hm [Hu Hmin]. split; [exact Hu|]. intros p Hp.
  assert (Hle : accept_le u (meet u p)) by (apply Hmin; [apply Hm; assumption|apply meet_lb_l]).
  apply (accept_le_trans _ _ _ Hle), meet_lb_r.
Qed.

(** The number of probe answers [true]: a measure that strictly drops
    along a strict acceptance inclusion. *)
Definition weight (p : Profile) : nat := length (filter (fun k => pform k p) (seq 0 24)).

Lemma filter_le_strict (f g : nat -> bool) l :
  (forall k, In k l -> f k = true -> g k = true) ->
  length (filter f l) <= length (filter g l) /\
  ((exists k, In k l /\ g k = true /\ f k = false) -> length (filter f l) < length (filter g l)).
Proof.
  induction l as [|a l IH]; intros H.
  - split; [reflexivity|]. intros (k & [] & _).
  - destruct IH as [IH1 IH2]; [intros k Hk; apply H; right; exact Hk|].
    cbn [filter]. destruct (f a) eqn:Fa; [rewrite (H a (or_introl eq_refl) Fa)|destruct (g a) eqn:Ga];
      cbn [length]; (split; [lia|]); intros (k & [<-|Hk] & Gk & Fk).
    + congruence.
    + specialize (IH2 (ex_intro _ k (conj Hk (conj Gk Fk)))). lia.
    + lia.
    + specialize (IH2 (ex_intro _ k (conj Hk (conj Gk Fk)))). lia.
    + congruence.
    + specialize (IH2 (ex_intro _ k (conj Hk (conj Gk Fk)))). lia.
Qed.

Lemma weight_lt p u : accept_le p u -> ~ accept_le u p -> weight p < weight u.
Proof.
  intros H N. rewrite accept_le_iff_obs in H. unfold weight.
  apply (filter_le_strict (fun k => pform k p) (fun k => pform k u) (seq 0 24)).
  - intros k Hk. apply H. apply in_seq in Hk. lia.
  - assert (Hex : ~ forall k, k < 24 -> pform k u = true -> pform k p = true)
      by (intros A; apply N; exact (proj2 (accept_le_iff_obs u p) A)).
    destruct (existsb (fun k => pform k u && negb (pform k p)) (seq 0 24)) eqn:E.
    + apply existsb_exists in E as (k & Hk & E). apply andb_true_iff in E as [E1 E2].
      exists k. split; [exact Hk|]. split; [exact E1|]. destruct (pform k p); [discriminate|reflexivity].
    + exfalso. apply Hex. intros k Hk E1.
      assert (Hn : existsb (fun k => pform k u && negb (pform k p)) (seq 0 24) = false) by exact E.
      rewrite <- not_true_iff_false, existsb_exists in Hn.
      destruct (pform k p) eqn:Ep; [reflexivity|]. exfalso. apply Hn. exists k.
      split; [apply in_seq; lia|]. rewrite E1, Ep. reflexivity.
Qed.

Section Classical.
  Hypothesis em : forall P : Prop, P \/ ~ P.

  Theorem classical_minimal_upper I : (exists p, Upper I p) -> exists u, MinimalUpper I u.
  Proof.
    intros (p & Hp). remember (weight p) as n eqn:En. revert p Hp En.
    induction n as [n IH] using lt_wf_ind. intros p Hp En.
    destruct (em (exists q, Upper I q /\ accept_le q p /\ ~ accept_le p q)) as [(q & Hq & Hle & Hn)|N].
    - assert (Lt : weight q < n) by (rewrite En; apply weight_lt; assumption).
      exact (IH (weight q) Lt q Hq eq_refl).
    - exists p. split; [exact Hp|]. intros q Hq Hle. destruct (em (accept_le p q)) as [A|A]; [exact A|].
      exfalso. apply N. exists q. auto.
  Qed.

  Theorem classical_maximal_lower I : (exists p, Lower I p) -> exists g, MaximalLower I g.
  Proof.
    intros (p & Hp). remember (24 - weight p) as n eqn:En. revert p Hp En.
    induction n as [n IH] using lt_wf_ind. intros p Hp En.
    destruct (em (exists q, Lower I q /\ accept_le p q /\ ~ accept_le q p)) as [(q & Hq & Hle & Hn)|N].
    - assert (Wq : weight q <= 24) by (unfold weight; rewrite <- (length_seq 24 0) at 2; apply filter_length_le).
      assert (Lt : 24 - weight q < n) by (rewrite En; pose proof (weight_lt p q Hle Hn); lia).
      exact (IH (24 - weight q) Lt q Hq eq_refl).
    - exists p. split; [exact Hp|]. intros q Hq Hle. destruct (em (accept_le q p)) as [A|A]; [exact A|].
      exfalso. apply N. exists q. auto.
  Qed.

  Theorem classical_least_upper I :
    (forall p q, Upper I p -> Upper I q -> Upper I (meet p q)) -> (exists p, Upper I p) ->
    exists u, LeastUpper I u.
  Proof.
    intros Hm He. destruct (classical_minimal_upper I He) as (u & Hu). exists u.
    apply minimal_least_of_meet_closed; assumption.
  Qed.
End Classical.

(** The two lower approximations of [no_greatest_lower] are maximal. *)
Definition I01 : parser := set_parser (fun y => facc only0 y || facc only6 y).

Lemma only_bits : forall k, k < 24 ->
  (pform k only0 = true -> k = 0) /\ (pform k only6 = true -> k = 6).
Proof.
  assert (E : forallb (fun k => (negb (pform k only0) || (k =? 0)) && (negb (pform k only6) || (k =? 6)))
                      (seq 0 24) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in E. intros k Hk. specialize (E k ltac:(apply in_seq; lia)).
  apply andb_true_iff in E as [E0 E6]. split; intros H.
  - rewrite H in E0. apply Nat.eqb_eq, E0.
  - rewrite H in E6. apply Nat.eqb_eq, E6.
Qed.

Lemma lower_I01_bits g k : Lower I01 g -> k < 24 -> pform k g = true -> k = 0 \/ k = 6.
Proof.
  intros Hl Hk E. rewrite <- (probe_formula k g Hk) in E. apply Hl in E. unfold I01 in E.
  rewrite set_parser_acc, !probe_formula in E by exact Hk. apply orb_true_iff in E as [E|E].
  - left. apply (only_bits k Hk), E.
  - right. apply (only_bits k Hk), E.
Qed.

Lemma not_both_I01 g : Lower I01 g -> pform 0 g = true -> pform 6 g = true -> False.
Proof.
  intros Hl H0 H6. destruct no_greatest_lower as (_ & _ & Hn). apply (Hn g Hl).
  split; apply accept_le_iff_obs; intros k Hk E.
  - rewrite ((proj1 (only_bits k Hk)) E). exact H0.
  - rewrite ((proj2 (only_bits k Hk)) E). exact H6.
Qed.

Theorem only0_maximal : MaximalLower I01 only0.
Proof.
  destruct no_greatest_lower as (H0 & _ & _). split; [exact H0|]. intros g Hg Hle.
  apply accept_le_iff_obs. intros k Hk E. destruct (lower_I01_bits g k Hg Hk E) as [-> | ->].
  - vm_compute. reflexivity.
  - exfalso. apply (not_both_I01 g Hg); [|exact E]. apply (proj1 (accept_le_iff_obs _ _) Hle 0); [lia|].
    vm_compute. reflexivity.
Qed.

Theorem only6_maximal : MaximalLower I01 only6.
Proof.
  destruct no_greatest_lower as (_ & H6 & _). split; [exact H6|]. intros g Hg Hle.
  apply accept_le_iff_obs. intros k Hk E. destruct (lower_I01_bits g k Hg Hk E) as [-> | ->].
  - exfalso. apply (not_both_I01 g Hg); [exact E|]. apply (proj1 (accept_le_iff_obs _ _) Hle 6); [lia|].
    vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Theorem maximal_lower_not_unique : MaximalLower I01 only0 /\ MaximalLower I01 only6 /\ ~ accept_le only0 only6.
Proof.
  split; [exact only0_maximal|]. split; [exact only6_maximal|].
  intros H. apply accept_le_iff_obs in H. specialize (H 0 ltac:(lia) eq_refl). discriminate H.
Qed.

(** ** BF10: computing and identifying *)

Theorem least_upper_computed I :
  UpperRepresented I -> exists s, infer_r (oracle_of I) = IConsistent s /\ LeastUpper I (InferResult.decode s).
Proof.
  intros (p & Hc & Hu). destruct (infer_r (oracle_of I)) as [|s] eqn:E.
  - exfalso. exact (proj1 (infer_conflict_iff _) E p Hc).
  - exists s. split; [reflexivity|]. pose proof (infer_consistent_nonempty _ _ E) as Hd.
    apply candidate_upper_is_least; [exact Hd|]. intros x Hx. apply (candidates_equiv I p (InferResult.decode s) Hc Hd), Hu, Hx.
Qed.

Theorem upper_rep_not_identifiable :
  (forall x, In x probes -> oracle_of extra x = oracle_of (spec strict) x) /\
  UpperRepresented (spec strict) /\ ~ UpperRepresented extra.
Proof.
  split; [|split].
  - intros x Hx. unfold oracle_of, extra.
    destruct (list_eq_dec Byte.byte_eq_dec x jreq) as [->|_]; [exfalso; exact (jreq_not_probe Hx)|reflexivity].
  - exists strict. split; [|intros x Hx; exact Hx].
    apply cand_box. intros k Hk. unfold oracle_of. rewrite <- (probe_formula k strict Hk). reflexivity.
  - destruct upper_needed as (_ & _ & Hn & _). exact Hn.
Qed.

(** ** BF07: on the probes, meet is intersection and join is union *)

Theorem meet_inter_probes p q k :
  k < 24 -> facc (meet p q) (probe_at k) = facc p (probe_at k) && facc q (probe_at k).
Proof.
  intros Hk. rewrite !(probe_formula k _ Hk). rewrite (canonical_pform _ k (meet_canonical p q) Hk).
  unfold meet, pmeet. rewrite fld_prof_of by exact Hk. rewrite !(fld_canon k _ Hk). reflexivity.
Qed.

Theorem join_union_probes p q k :
  k < 24 -> facc (join p q) (probe_at k) = facc p (probe_at k) || facc q (probe_at k).
Proof.
  intros Hk. rewrite !(probe_formula k _ Hk). rewrite (canonical_pform _ k (join_canonical p q) Hk).
  unfold join, pjoin. rewrite fld_prof_of by exact Hk. rewrite !(fld_canon k _ Hk). reflexivity.
Qed.
