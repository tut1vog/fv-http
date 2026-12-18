(** * The behavioural order on profiles and decidable coverage (BD01–BD09).

    - BD01: [accept_le p q] (every input [p] accepts, [q] accepts) and
      [obs_leq p q] (the 24 probe answers of [p] imply those of [q]).
    - BD02–BD03: [canon p] is the profile whose decision points are the
      probe answers [pform k p].  [canon_equiv] (same acceptance),
      [canon_idem], [canon_iff] (same class iff same [canon]),
      [canon_norm] (the same classes as [ProfileEquiv.norm]),
      [canonical_iff] (the fixed points: [lenient_request_line] implies
      [bare_cr_start], [comp_params] implies [other_codings]).
    - BD04: [accept_le_iff_obs]: global acceptance inclusion is exactly the
      bitwise order of the 24 probe answers.  On [canon] the probe order is
      [profile_le], so [Mono]'s monotonicity carries it to all inputs.
    - BD05: [accept_le_antisym], [canonical_antisym].
    - BD06: [encode] / [decode] between canonical profiles and
      [list bool * nat * nat] (20 free points, two 3-element chains):
      [order_iso] is an order isomorphism onto the valid triples, and
      [class_order] reads the order of any two profiles off it.  So the
      quotient by acceptance equivalence is 2^20 × 3 × 3 as an order.
    - BD07: [join], [meet], [top], [bot]: least upper and greatest lower
      bounds ([join_ub_l], [join_ub_r], [join_least], [meet_lb_l],
      [meet_lb_r], [meet_greatest]), [top_max], [bot_min], [lenient_top],
      [strict_bot], and both distributive laws ([join_meet_distr],
      [meet_join_distr]).
    - BD08: [profile_cover_iff]: for two profiles, acceptance inclusion,
      the probe order, acceptance coverage, close-aware semantic coverage,
      connection-trace coverage and [H1Infer.Covers] are the same relation.
    - BD09: [obs_leb] decides it ([obs_leb_spec], [accept_le_dec]);
      [cover_verdict] runs [PropertyVerdict.decide_verdict] with it, and
      [cover_verdict_any] proves the verdict for trace coverage by an
      inspector profile, for any black-box oracle. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main Mono SpRun CloseExec Candidates ObsEquiv H1Infer
  InferenceValidation InferResult Coverage ProfileEquiv CloseCoverage PropertyVerdict ClassCount
  ParserSpace CoverDecomp.
Import ListNotations.

(** ** BD01 *)

Definition accept_le (p q : Profile) : Prop := forall x, facc p x = true -> facc q x = true.
Definition obs_leq (p q : Profile) : Prop := forall k, k < 24 -> pform k p = true -> pform k q = true.

Lemma accept_le_refl p : accept_le p p.
Proof. intros x H. exact H. Qed.

Lemma accept_le_trans p q r : accept_le p q -> accept_le q r -> accept_le p r.
Proof. intros H1 H2 x H. apply H2, H1, H. Qed.

(** ** BD02–BD03: the canonical representative *)

Definition canon (p : Profile) : Profile := prof_of (fun i => pform i p).

Lemma fld_canon i p : i < 24 -> fld i (canon p) = pform i p.
Proof. apply fld_prof_of. Qed.

Lemma pform_canon i p : i < 24 -> pform i (canon p) = pform i p.
Proof.
  intros Hi. destruct (Nat.eq_dec i 12) as [->|N12]; [|destruct (Nat.eq_dec i 23) as [->|N23]].
  - unfold pform at 1. cbn [Nat.eqb]. rewrite !fld_canon by lia. unfold pform. cbn [Nat.eqb].
    destruct (fld 4 p), (fld 12 p); reflexivity.
  - unfold pform at 1. cbn [Nat.eqb]. rewrite !fld_canon by lia. unfold pform. cbn [Nat.eqb].
    destruct (fld 11 p), (fld 23 p); reflexivity.
  - unfold pform at 1. rewrite (proj2 (Nat.eqb_neq i 12) N12), (proj2 (Nat.eqb_neq i 23) N23).
    apply fld_canon, Hi.
Qed.

Theorem canon_equiv p : acc_equiv p (canon p).
Proof.
  apply probes_separate. intros k Hk. rewrite !probe_formula by exact Hk. symmetry. apply pform_canon, Hk.
Qed.

Theorem canon_idem p : canon (canon p) = canon p.
Proof. apply profile_ext. intros i Hi. rewrite !fld_canon by exact Hi. apply pform_canon, Hi. Qed.

Theorem canon_iff p q : canon p = canon q <-> acc_equiv p q.
Proof.
  split.
  - intros E. apply (acc_equiv_trans _ _ _ (canon_equiv p)). rewrite E. apply acc_equiv_sym, canon_equiv.
  - intros He. apply profile_ext. intros i Hi. rewrite !fld_canon by exact Hi.
    rewrite <- !probe_formula by exact Hi. apply He.
Qed.

Corollary canon_norm p q : canon p = canon q <-> norm p = norm q.
Proof. rewrite canon_iff. apply equiv_iff_norm. Qed.

Definition canonical (p : Profile) : Prop := canon p = p.

Lemma canon_canonical p : canonical (canon p).
Proof. apply canon_idem. Qed.

Lemma canonical_pform p i : canonical p -> i < 24 -> pform i p = fld i p.
Proof. intros C Hi. rewrite <- (fld_canon i p Hi), C. reflexivity. Qed.

Theorem canonical_iff p :
  canonical p <-> (fld 4 p = true -> fld 12 p = true) /\ (fld 23 p = true -> fld 11 p = true).
Proof.
  split.
  - intros C. pose proof (canonical_pform p 12 C ltac:(lia)) as H12.
    pose proof (canonical_pform p 23 C ltac:(lia)) as H23. unfold pform in H12, H23. cbn [Nat.eqb] in H12, H23.
    split; intros H; [rewrite H in H12; exact (eq_sym H12)|rewrite H in H23; destruct (fld 11 p); [reflexivity|discriminate]].
  - intros [C1 C2]. apply profile_ext. intros i Hi. rewrite fld_canon by exact Hi.
    destruct (Nat.eq_dec i 12) as [->|N12]; [|destruct (Nat.eq_dec i 23) as [->|N23]].
    + unfold pform. cbn [Nat.eqb]. destruct (fld 4 p) eqn:E; [rewrite (C1 eq_refl)|]; reflexivity.
    + unfold pform. cbn [Nat.eqb]. destruct (fld 23 p) eqn:E; [rewrite (C2 eq_refl)|destruct (fld 11 p)]; reflexivity.
    + unfold pform. rewrite (proj2 (Nat.eqb_neq i 12) N12), (proj2 (Nat.eqb_neq i 23) N23). reflexivity.
Qed.

(** ** BD04: the probe order is acceptance inclusion *)

Lemma le_of_fld p q : (forall i, i < 24 -> fld i p = true -> fld i q = true) -> profile_le p q.
Proof.
  intros H. apply profile_leb_le. unfold profile_leb. apply forallb_forall. intros i Hi.
  apply in_seq in Hi. destruct (fld i p) eqn:E; cbn; [|reflexivity]. apply (H i ltac:(lia) E).
Qed.

Theorem accept_le_iff_obs p q : accept_le p q <-> obs_leq p q.
Proof.
  split.
  - intros H k Hk. rewrite <- !probe_formula by exact Hk. apply H.
  - intros H. assert (Hc : profile_le (canon p) (canon q)).
    { apply le_of_fld. intros i Hi. rewrite !fld_canon by exact Hi. apply H, Hi. }
    intros x Hx. rewrite (canon_equiv q x). apply (facc_mono _ _ _ Hc). rewrite <- (canon_equiv p x). exact Hx.
Qed.

(** ** BD05 *)

Theorem accept_le_antisym p q : accept_le p q -> accept_le q p -> acc_equiv p q.
Proof.
  intros H1 H2 x. destruct (facc p x) eqn:E.
  - symmetry. apply H1, E.
  - destruct (facc q x) eqn:E'; [|reflexivity]. rewrite (H2 x E') in E. discriminate.
Qed.

Corollary canonical_antisym p q :
  canonical p -> canonical q -> accept_le p q -> accept_le q p -> p = q.
Proof.
  intros Cp Cq H1 H2. rewrite <- Cp, <- Cq. apply canon_iff, accept_le_antisym; assumption.
Qed.

(** ** BD06: the quotient is 2^20 × 3 × 3 *)

Definition rank_lb (p : Profile) : nat := if fld 4 p then 2 else if fld 12 p then 1 else 0.
Definition rank_oc (p : Profile) : nat := if fld 23 p then 2 else if fld 11 p then 1 else 0.

Definition encode (p : Profile) : list bool * nat * nat :=
  (map (fun j => fld (idx j) p) (seq 0 20), rank_lb p, rank_oc p).

Definition lb_of (a : nat) : bool * bool :=
  match a with 0 => (false, false) | 1 => (false, true) | _ => (true, true) end.
Definition oc_of (b : nat) : bool * bool :=
  match b with 0 => (false, false) | 1 => (true, false) | _ => (true, true) end.

Definition decode (t : list bool * nat * nat) : Profile :=
  let '(v, a, b) := t in mk (lb_of a) (oc_of b) v.

Definition valid (t : list bool * nat * nat) : Prop :=
  let '(v, a, b) := t in length v = 20 /\ a <= 2 /\ b <= 2.

Definition tle (t t' : list bool * nat * nat) : Prop :=
  let '(v, a, b) := t in let '(v', a', b') := t' in
  (forall j, j < 20 -> nth j v false = true -> nth j v' false = true) /\ a <= a' /\ b <= b'.

Lemma enc_nth p j : j < 20 -> nth j (map (fun j => fld (idx j) p) (seq 0 20)) false = fld (idx j) p.
Proof. intros H. do 20 (destruct j as [|j]; [reflexivity|]). lia. Qed.

Lemma idx_lt j : j < 20 -> idx j < 24.
Proof. intros H. do 20 (destruct j as [|j]; [cbv; lia|]). lia. Qed.

Definition jdx (i : nat) : nat := if i <? 4 then i else if i <? 11 then i - 1 else i - 3.

Lemma jdx_idx i : i < 24 -> i <> 4 -> i <> 11 -> i <> 12 -> i <> 23 -> jdx i < 20 /\ idx (jdx i) = i.
Proof.
  intros H N4 N11 N12 N23.
  do 24 (destruct i as [|i]; [first [exfalso; congruence | split; [cbv; lia|reflexivity]]|]). lia.
Qed.

Lemma mk_fld4 lb oc v : fld 4 (mk lb oc v) = fst lb. Proof. reflexivity. Qed.
Lemma mk_fld12 lb oc v : fld 12 (mk lb oc v) = snd lb. Proof. reflexivity. Qed.
Lemma mk_fld11 lb oc v : fld 11 (mk lb oc v) = fst oc. Proof. reflexivity. Qed.
Lemma mk_fld23 lb oc v : fld 23 (mk lb oc v) = snd oc. Proof. reflexivity. Qed.

Lemma decode_canonical t : valid t -> canonical (decode t).
Proof.
  destruct t as [[v a] b]. intros (_ & Ha & Hb). apply canonical_iff. cbn [decode].
  rewrite mk_fld4, mk_fld12, mk_fld11, mk_fld23.
  split; [destruct a as [|[|a]]|destruct b as [|[|b]]]; cbn; auto.
Qed.

Lemma encode_valid p : valid (encode p).
Proof.
  unfold encode, valid. split; [reflexivity|].
  unfold rank_lb, rank_oc. split; [destruct (fld 4 p), (fld 12 p)|destruct (fld 23 p), (fld 11 p)]; lia.
Qed.

Lemma encode_decode t : valid t -> encode (decode t) = t.
Proof.
  destruct t as [[v a] b]. intros (Hv & Ha & Hb).
  transitivity (map (fun j => fld (idx j) (mk (lb_of a) (oc_of b) v)) (seq 0 20),
                rank_lb (mk (lb_of a) (oc_of b) v), rank_oc (mk (lb_of a) (oc_of b) v)); [reflexivity|].
  assert (E1 : map (fun j => fld (idx j) (mk (lb_of a) (oc_of b) v)) (seq 0 20) = v).
  { apply (nth_ext _ _ false false); [rewrite length_map, length_seq; auto|].
    intros j Hj. rewrite length_map, length_seq in Hj. rewrite enc_nth by exact Hj. apply mk_nth, Hj. }
  assert (E2 : rank_lb (mk (lb_of a) (oc_of b) v) = a).
  { unfold rank_lb. rewrite mk_fld4, mk_fld12. destruct a as [|[|[|a]]]; cbn; [reflexivity..|lia]. }
  assert (E3 : rank_oc (mk (lb_of a) (oc_of b) v) = b).
  { unfold rank_oc. rewrite mk_fld23, mk_fld11. destruct b as [|[|[|b]]]; cbn; [reflexivity..|lia]. }
  rewrite E1, E2, E3. reflexivity.
Qed.

Lemma decode_encode p : canonical p -> decode (encode p) = p.
Proof.
  intros C. apply canonical_iff in C as [C1 C2]. apply profile_ext. intros i Hi. cbn [decode encode].
  destruct (Nat.eq_dec i 4) as [->|N4]; [|destruct (Nat.eq_dec i 12) as [->|N12]];
    [| |destruct (Nat.eq_dec i 11) as [->|N11]; [|destruct (Nat.eq_dec i 23) as [->|N23]]].
  - rewrite mk_fld4. unfold rank_lb. destruct (fld 4 p) eqn:E; [reflexivity|]. destruct (fld 12 p); reflexivity.
  - rewrite mk_fld12. unfold rank_lb. destruct (fld 4 p) eqn:E; [rewrite (C1 eq_refl); reflexivity|].
    destruct (fld 12 p); reflexivity.
  - rewrite mk_fld11. unfold rank_oc. destruct (fld 23 p) eqn:E; [rewrite (C2 eq_refl); reflexivity|].
    destruct (fld 11 p); reflexivity.
  - rewrite mk_fld23. unfold rank_oc. destruct (fld 23 p) eqn:E; [reflexivity|]. destruct (fld 11 p); reflexivity.
  - destruct (jdx_idx i Hi N4 N11 N12 N23) as [Hj Hij]. rewrite <- Hij.
    rewrite mk_nth by exact Hj. apply enc_nth, Hj.
Qed.

(** On canonical profiles the probe order is the pointwise order. *)
Lemma canonical_accept_le p q :
  canonical p -> canonical q -> (accept_le p q <-> forall i, i < 24 -> fld i p = true -> fld i q = true).
Proof.
  intros Cp Cq. rewrite accept_le_iff_obs. unfold obs_leq.
  split; intros H i Hi; [rewrite <- !(canonical_pform _ i) by assumption|rewrite !canonical_pform by assumption];
    apply H, Hi.
Qed.

Theorem tle_iff p q :
  canonical p -> canonical q -> (accept_le p q <-> tle (encode p) (encode q)).
Proof.
  intros Cp Cq. rewrite (canonical_accept_le p q Cp Cq).
  pose proof (proj1 (canonical_iff p) Cp) as [P1 P2]. pose proof (proj1 (canonical_iff q) Cq) as [Q1 Q2].
  cbn [encode tle]. split.
  - intros H. split; [|split].
    + intros j Hj. rewrite !enc_nth by exact Hj. apply H, idx_lt, Hj.
    + pose proof (H 4 ltac:(lia)) as H4. pose proof (H 12 ltac:(lia)) as H12. unfold rank_lb.
      destruct (fld 4 p), (fld 12 p), (fld 4 q), (fld 12 q); cbn; try lia;
        first [discriminate (H4 eq_refl)|discriminate (H12 eq_refl)|discriminate (P1 eq_refl)|discriminate (Q1 eq_refl)].
    + pose proof (H 11 ltac:(lia)) as H11. pose proof (H 23 ltac:(lia)) as H23. unfold rank_oc.
      destruct (fld 11 p), (fld 23 p), (fld 11 q), (fld 23 q); cbn; try lia;
        first [discriminate (H11 eq_refl)|discriminate (H23 eq_refl)|discriminate (P2 eq_refl)|discriminate (Q2 eq_refl)].
  - intros (Hv & Ha & Hb) i Hi. unfold rank_lb, rank_oc in Ha, Hb.
    destruct (Nat.eq_dec i 4) as [->|N4]; [|destruct (Nat.eq_dec i 12) as [->|N12]];
      [| |destruct (Nat.eq_dec i 11) as [->|N11]; [|destruct (Nat.eq_dec i 23) as [->|N23]]].
    + intros E. rewrite E in Ha. destruct (fld 4 q); [reflexivity|]. destruct (fld 12 q); lia.
    + intros E. destruct (fld 4 q) eqn:E4; [exact (Q1 eq_refl)|]. destruct (fld 12 q); [reflexivity|].
      destruct (fld 4 p); [lia|]. rewrite E in Ha. lia.
    + intros E. destruct (fld 23 q) eqn:E23; [exact (Q2 eq_refl)|]. destruct (fld 11 q); [reflexivity|].
      destruct (fld 23 p); [lia|]. rewrite E in Hb. lia.
    + intros E. rewrite E in Hb. destruct (fld 23 q); [reflexivity|]. destruct (fld 11 q); lia.
    + destruct (jdx_idx i Hi N4 N11 N12 N23) as [Hj Hij]. rewrite <- Hij. intros E.
      specialize (Hv _ Hj). rewrite !enc_nth in Hv by exact Hj. apply Hv, E.
Qed.

Theorem order_iso :
  (forall p, canonical p -> valid (encode p)) /\
  (forall t, valid t -> canonical (decode t)) /\
  (forall p, canonical p -> decode (encode p) = p) /\
  (forall t, valid t -> encode (decode t) = t) /\
  (forall p q, canonical p -> canonical q -> (accept_le p q <-> tle (encode p) (encode q))).
Proof.
  split; [intros p _; apply encode_valid|]. split; [exact decode_canonical|].
  split; [exact decode_encode|]. split; [exact encode_decode|exact tle_iff].
Qed.

Lemma accept_le_equiv p p' q q' :
  acc_equiv p p' -> acc_equiv q q' -> accept_le p q -> accept_le p' q'.
Proof. intros Hp Hq H x E. rewrite <- (Hq x). apply H. rewrite (Hp x). exact E. Qed.

Lemma accept_le_canon p q : accept_le p q <-> accept_le (canon p) (canon q).
Proof.
  split; intros H.
  - exact (accept_le_equiv p (canon p) q (canon q) (canon_equiv p) (canon_equiv q) H).
  - exact (accept_le_equiv (canon p) p (canon q) q (acc_equiv_sym _ _ (canon_equiv p))
             (acc_equiv_sym _ _ (canon_equiv q)) H).
Qed.

Corollary class_order p q : accept_le p q <-> tle (encode (canon p)) (encode (canon q)).
Proof.
  rewrite <- (tle_iff _ _ (canon_canonical p) (canon_canonical q)). apply accept_le_canon.
Qed.

(** ** BD07: the lattice *)

Definition pjoin (p q : Profile) : Profile := prof_of (fun i => fld i p || fld i q).
Definition pmeet (p q : Profile) : Profile := prof_of (fun i => fld i p && fld i q).
Definition join (p q : Profile) : Profile := pjoin (canon p) (canon q).
Definition meet (p q : Profile) : Profile := pmeet (canon p) (canon q).
Definition top : Profile := prof_of (fun _ => true).
Definition bot : Profile := prof_of (fun _ => false).

Lemma pjoin_canonical p q : canonical p -> canonical q -> canonical (pjoin p q).
Proof.
  intros Cp Cq. apply canonical_iff in Cp as [P1 P2], Cq as [Q1 Q2]. apply canonical_iff.
  unfold pjoin. rewrite !fld_prof_of by lia.
  split; intros H; apply orb_true_iff in H as [H|H]; apply orb_true_iff; auto.
Qed.

Lemma pmeet_canonical p q : canonical p -> canonical q -> canonical (pmeet p q).
Proof.
  intros Cp Cq. apply canonical_iff in Cp as [P1 P2], Cq as [Q1 Q2]. apply canonical_iff.
  unfold pmeet. rewrite !fld_prof_of by lia.
  split; intros H; apply andb_true_iff in H as [H1 H2]; apply andb_true_iff; auto.
Qed.

Lemma join_canonical p q : canonical (join p q).
Proof. apply pjoin_canonical; apply canon_canonical. Qed.

Lemma meet_canonical p q : canonical (meet p q).
Proof. apply pmeet_canonical; apply canon_canonical. Qed.

Lemma top_canonical : canonical top.
Proof. apply canonical_iff. unfold top. rewrite !fld_prof_of by lia. auto. Qed.

Lemma bot_canonical : canonical bot.
Proof. apply canonical_iff. unfold bot. rewrite !fld_prof_of by lia. auto. Qed.

(** Order through the canonical forms. *)

Lemma le_canon_fld p q :
  accept_le p q <-> forall i, i < 24 -> fld i (canon p) = true -> fld i (canon q) = true.
Proof. rewrite accept_le_canon. apply canonical_accept_le; apply canon_canonical. Qed.

Lemma le_into_canonical p c :
  canonical c -> (accept_le p c <-> forall i, i < 24 -> fld i (canon p) = true -> fld i c = true).
Proof. intros C. rewrite le_canon_fld, C. reflexivity. Qed.

Lemma le_from_canonical c q :
  canonical c -> (accept_le c q <-> forall i, i < 24 -> fld i c = true -> fld i (canon q) = true).
Proof. intros C. rewrite le_canon_fld, C. reflexivity. Qed.

Theorem join_ub_l p q : accept_le p (join p q).
Proof.
  apply le_into_canonical; [apply join_canonical|]. intros i Hi E. unfold join, pjoin.
  rewrite fld_prof_of by exact Hi. rewrite E. reflexivity.
Qed.

Theorem join_ub_r p q : accept_le q (join p q).
Proof.
  apply le_into_canonical; [apply join_canonical|]. intros i Hi E. unfold join, pjoin.
  rewrite fld_prof_of by exact Hi. rewrite E. apply orb_true_r.
Qed.

Theorem join_least p q r : accept_le p r -> accept_le q r -> accept_le (join p q) r.
Proof.
  intros H1 H2. rewrite le_canon_fld in H1, H2. apply le_from_canonical; [apply join_canonical|].
  intros i Hi E. unfold join, pjoin in E. rewrite fld_prof_of in E by exact Hi.
  apply orb_true_iff in E as [E|E]; [apply H1|apply H2]; assumption.
Qed.

Theorem meet_lb_l p q : accept_le (meet p q) p.
Proof.
  apply le_from_canonical; [apply meet_canonical|]. intros i Hi E. unfold meet, pmeet in E.
  rewrite fld_prof_of in E by exact Hi. apply andb_true_iff in E as [E _]. exact E.
Qed.

Theorem meet_lb_r p q : accept_le (meet p q) q.
Proof.
  apply le_from_canonical; [apply meet_canonical|]. intros i Hi E. unfold meet, pmeet in E.
  rewrite fld_prof_of in E by exact Hi. apply andb_true_iff in E as [_ E]. exact E.
Qed.

Theorem meet_greatest p q r : accept_le r p -> accept_le r q -> accept_le r (meet p q).
Proof.
  intros H1 H2. rewrite le_canon_fld in H1, H2. apply le_into_canonical; [apply meet_canonical|].
  intros i Hi E. unfold meet, pmeet. rewrite fld_prof_of by exact Hi.
  apply andb_true_iff. split; [apply H1|apply H2]; assumption.
Qed.

Theorem top_max p : accept_le p top.
Proof.
  apply le_into_canonical; [apply top_canonical|]. intros i Hi _. unfold top. rewrite fld_prof_of by exact Hi.
  reflexivity.
Qed.

Theorem bot_min p : accept_le bot p.
Proof.
  apply le_from_canonical; [apply bot_canonical|]. intros i Hi E. unfold bot in E.
  rewrite fld_prof_of in E by exact Hi. discriminate.
Qed.

Theorem lenient_top : acc_equiv lenient top.
Proof.
  apply accept_le_antisym; [apply top_max|]. intros x. apply facc_mono, profile_le_lenient.
Qed.

Theorem strict_bot : acc_equiv strict bot.
Proof.
  apply accept_le_antisym; [|apply bot_min]. intros x. apply facc_mono, profile_le_strict.
Qed.

Lemma canonical_canon_eq c : canonical c -> canon c = c.
Proof. exact (fun C => C). Qed.

Theorem join_meet_distr p q r : join p (meet q r) = meet (join p q) (join p r).
Proof.
  unfold join at 1. unfold meet at 2.
  rewrite (canonical_canon_eq _ (meet_canonical q r)), (canonical_canon_eq _ (join_canonical p q)),
          (canonical_canon_eq _ (join_canonical p r)).
  apply profile_ext. intros i Hi. unfold pjoin, pmeet, meet, join, pjoin, pmeet.
  rewrite !fld_prof_of by exact Hi.
  destruct (fld i (canon p)), (fld i (canon q)), (fld i (canon r)); reflexivity.
Qed.

Theorem meet_join_distr p q r : meet p (join q r) = join (meet p q) (meet p r).
Proof.
  unfold meet at 1. unfold join at 2.
  rewrite (canonical_canon_eq _ (join_canonical q r)), (canonical_canon_eq _ (meet_canonical p q)),
          (canonical_canon_eq _ (meet_canonical p r)).
  apply profile_ext. intros i Hi. unfold pjoin, pmeet, meet, join, pjoin, pmeet.
  rewrite !fld_prof_of by exact Hi.
  destruct (fld i (canon p)), (fld i (canon q)), (fld i (canon r)); reflexivity.
Qed.

(** ** BD08: coverage between profiles *)

Theorem profile_cover_iff p q :
  (accept_le p q <-> obs_leq p q) /\
  (accept_le p q <-> AcceptCoverage (spec p) q) /\
  (accept_le p q <-> SemanticCloseCoverage (spec p) q) /\
  (accept_le p q <-> TraceCoverage (spec p) q) /\
  (accept_le p q <-> Covers q p) /\
  (accept_le p q -> CloseAwareCoverage (spec p) q).
Proof.
  assert (Ha : accept_le p q <-> AcceptCoverage (spec p) q) by (split; intros H x; apply H).
  assert (Hs : accept_le p q <-> SemanticCloseCoverage (spec p) q).
  { rewrite Ha, cover_decomp. split; [|intros [_ H]; exact H].
    intros H. split; [apply pointwise_close_lenient, spec_pointwise|exact H]. }
  split; [apply accept_le_iff_obs|]. split; [exact Ha|]. split; [exact Hs|]. split.
  - rewrite Hs. apply semantic_close_iff_trace.
  - split; [split|].
    + intros H. apply Hs in H. intros x r rest c E. destruct (H x r rest c E) as (r' & c' & E' & Hr & _). eauto.
    + intros H x. unfold facc, acc. destruct (spec p x) as [r rest c| |] eqn:E; try discriminate.
      intros _. destruct (H x r rest c E) as (r' & c' & -> & _). reflexivity.
    + intros H. apply semantic_close_aware, Hs, H.
Qed.

(** ** BD09: decided, and as a verdict *)

Definition obs_leb (p q : Profile) : bool := forallb (fun k => implb (pform k p) (pform k q)) (seq 0 24).

Theorem obs_leb_spec p q : obs_leb p q = true <-> accept_le p q.
Proof.
  rewrite accept_le_iff_obs. unfold obs_leb, obs_leq. rewrite forallb_forall. split.
  - intros H k Hk E. pose proof (H k (proj2 (in_seq 24 0 k) ltac:(lia))) as I. rewrite E in I. exact I.
  - intros H k Hk. apply in_seq in Hk. destruct (pform k p) eqn:E; cbn; [apply (H k ltac:(lia) E)|reflexivity].
Qed.

Corollary accept_le_dec p q : {accept_le p q} + {~ accept_le p q}.
Proof.
  destruct (obs_leb p q) eqn:E; [left; apply obs_leb_spec, E|right; intros H; apply obs_leb_spec in H; congruence].
Qed.

Definition cover_verdict (q : Profile) (o : bytes -> bool) : verdict4 :=
  decide_verdict (fun p => obs_leb p q) o.

Lemma trace_cover_invariant q : ClassInvariant (fun p => TraceCoverage (spec p) q).
Proof.
  intros p p' He H. apply (profile_cover_iff p' q). apply (profile_cover_iff p q) in H.
  exact (accept_le_equiv p p' q q He (acc_equiv_refl q) H).
Qed.

Theorem cover_verdict_any q o :
  Judged semA Hall (E_box o) (fun p => TraceCoverage (spec p) q) (cover_verdict q o).
Proof.
  apply decide_verdict_any; [apply trace_cover_invariant|].
  intros p. rewrite obs_leb_spec. apply (profile_cover_iff p q).
Qed.

Theorem cover_verdict_correct q t :
  (cover_verdict q (facc t) = Confirmed <-> TraceCoverage (spec t) q) /\
  (cover_verdict q (facc t) = Refuted <-> ~ TraceCoverage (spec t) q).
Proof.
  destruct (decide_verdict_correct (fun p => TraceCoverage (spec p) q) (fun p => obs_leb p q) t
              (trace_cover_invariant q) (fun p => iff_trans (obs_leb_spec p q) (proj1 (proj2 (proj2 (proj2 (profile_cover_iff p q)))))))
    as (_ & H1 & H2).
  split; assumption.
Qed.
