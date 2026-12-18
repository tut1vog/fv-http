(** * Accepting-profile filters and the abstraction to profiles (BG01–BG06, BG08–BG10).

    - BG02: [greatest_lower_computed]; [lower_rep_not_identifiable]: the
      implementation [I01] of [no_greatest_lower] answers the probes like
      [join only0 only6], which is lower represented, but [I01] is not.
    - BG03: [run]: an adaptive observation strategy; [run_agree]: two
      oracles that agree on the queries made against one of them give the
      same run.  [upper_rep_finite_silent], [lower_rep_finite_silent]: for
      every finite set of inputs, and [upper_rep_adaptive_silent],
      [lower_rep_adaptive_silent]: for every adaptive strategy and number
      of queries, two implementations give the same observations while one
      is upper (lower) represented and the other is not.
    - BG04: [AccSet x]: the profiles accepting [x]; [accset_up]: upward
      closed.
    - BG05: [MeetInter] (meet is intersection everywhere) iff
      [PrincipalAll] (every non-empty [AccSet x] is a principal filter):
      [meet_inter_iff_principal], constructive.
    - BG06: [minacc x]: the meet of the accepting normal forms;
      [minacc_spec]: under [MeetInter] it generates [AccSet x];
      [minacc_unique], [minacc_canonical_unique].
    - BG08: [gamma p]: the acceptance set; [Representable L]: [L] has a
      profile upper bound, iff [L] is below [gamma lenient].
    - BG09: [upper_iff_minacc]: under [MeetInter], [p] is an upper bound of
      a language [L] iff it is above [minacc x] for every [x] in [L] (the
      join of the [minacc x]); [galois_classical]: with excluded middle as
      a hypothesis, every representable [L] has an [alpha L] with
      [L ⊆ gamma p <-> alpha L <= p]; [galois_decidable]: the same without
      it when upper bounds are decidable; [alpha_gamma]: [alpha (gamma p)]
      is [p]; [gamma_mono].
    - BG10: [minimal_below]: without [MeetInter], every upper bound is
      above a minimal one (excluded middle as a hypothesis), so the set of
      minimal upper bounds represents the upper bounds; under [MeetInter]
      all minimal upper bounds are equivalent ([minimal_upper_unique]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main Mono SpRun CloseExec Candidates ObsEquiv H1Infer
  InferenceValidation InferResult Coverage ProfileEquiv CloseCoverage PropertyVerdict ClassCount
  ParserSpace PrefixSufficient CoverDecomp BehaviourOrder Approximation BestApprox.
Import ListNotations.

(** ** BG02 *)

Theorem greatest_lower_computed I :
  LowerRepresented I ->
  exists s, infer_r (oracle_of I) = IConsistent s /\ GreatestLower I (InferResult.decode s).
Proof.
  intros (p & Hc & Hl). destruct (infer_r (oracle_of I)) as [|s] eqn:E.
  - exfalso. exact (proj1 (infer_conflict_iff _) E p Hc).
  - exists s. split; [reflexivity|]. pose proof (infer_consistent_nonempty _ _ E) as Hd.
    apply candidate_lower_is_greatest; [exact Hd|]. intros x Hx.
    apply Hl, (candidates_equiv I (InferResult.decode s) p Hd Hc), Hx.
Qed.

Lemma profile_cand t : Cand semA Hall (E_box (oracle_of (spec t))) t.
Proof. apply cand_box. intros k Hk. unfold oracle_of. rewrite <- (probe_formula k t Hk). reflexivity. Qed.

Lemma profile_upper_rep t : UpperRepresented (spec t).
Proof. exists t. split; [apply profile_cand|intros x Hx; exact Hx]. Qed.

Lemma profile_lower_rep t : LowerRepresented (spec t).
Proof. exists t. split; [apply profile_cand|intros x Hx; exact Hx]. Qed.

Theorem lower_rep_not_identifiable :
  (forall x, In x probes -> oracle_of I01 x = oracle_of (spec (join only0 only6)) x) /\
  LowerRepresented (spec (join only0 only6)) /\ ~ LowerRepresented I01.
Proof.
  split; [|split; [apply profile_lower_rep|]].
  - intros x Hx. apply in_probes in Hx as (k & Hk & ->). unfold oracle_of, I01.
    rewrite set_parser_acc. symmetry. apply (join_union_probes only0 only6 k Hk).
  - intros (p & Hc & Hl). destruct no_greatest_lower as (H0 & H6 & Hn).
    destruct (candidate_lower_is_greatest I01 p Hc Hl) as [_ G].
    apply (Hn p Hl). split; apply G; assumption.
Qed.

(** ** BG03: any finite observation, fixed or adaptive *)

Fixpoint list_len_sum (T : list bytes) : nat :=
  match T with [] => 0 | y :: T' => length y + list_len_sum T' end.

Lemma len_le_sum T y : In y T -> length y <= list_len_sum T.
Proof. induction T as [|a T IH]; intros H; [destruct H|]. destruct H as [<-|H]; cbn; [lia|]. specialize (IH H). lia. Qed.

(** An input longer than everything in [T]. *)
Definition fresh (base : bytes) (T : list bytes) : bytes := base ++ repeat x41 (S (list_len_sum T)).

Lemma fresh_not_in base T : ~ In (fresh base T) T.
Proof.
  intros H. apply len_le_sum in H. unfold fresh in H. rewrite length_app, repeat_length in H. lia.
Qed.

Lemma strict_rejects_fresh T : facc strict (fresh jreq T) = false.
Proof.
  assert (E : spec strict jreq = OReject 400) by (vm_compute; reflexivity).
  unfold facc, fresh. rewrite (proj2 (spec_stable strict) _ _ _ E). reflexivity.
Qed.

Lemma lenient_accepts_fresh T : facc lenient (fresh (probe_at 0) T) = true.
Proof.
  destruct (spec lenient (probe_at 0)) as [r rest c| |] eqn:E; [|vm_compute in E; discriminate..].
  unfold facc, fresh. rewrite (proj1 (spec_stable lenient) _ _ _ _ _ E). reflexivity.
Qed.

(** [strict], and accepting one more input [z]. *)
Definition plus_one (z : bytes) : parser := fun x =>
  if list_eq_dec Byte.byte_eq_dec x z then OAccept req_a [] false else spec strict x.

(** [lenient], and rejecting one more input [z]. *)
Definition minus_one (z : bytes) : parser := fun x =>
  if list_eq_dec Byte.byte_eq_dec x z then OReject 400 else spec lenient x.

Lemma plus_one_agree z T : ~ In z T -> forall x, In x T -> oracle_of (plus_one z) x = oracle_of (spec strict) x.
Proof.
  intros N x Hx. unfold oracle_of, plus_one. destruct (list_eq_dec Byte.byte_eq_dec x z) as [->|_]; [contradiction|reflexivity].
Qed.

Lemma minus_one_agree z T : ~ In z T -> forall x, In x T -> oracle_of (minus_one z) x = oracle_of (spec lenient) x.
Proof.
  intros N x Hx. unfold oracle_of, minus_one. destruct (list_eq_dec Byte.byte_eq_dec x z) as [->|_]; [contradiction|reflexivity].
Qed.

Lemma cand_transfer I J p :
  (forall x, In x probes -> oracle_of I x = oracle_of J x) ->
  Cand semA Hall (E_box (oracle_of I)) p -> Cand semA Hall (E_box (oracle_of J)) p.
Proof.
  intros A H. apply cand_box. intros k Hk. rewrite (proj1 (cand_box _ p) H k Hk).
  apply A, in_probes. eauto.
Qed.

Lemma plus_one_not_upper z :
  ~ In z probes -> facc strict z = false -> ~ UpperRepresented (plus_one z).
Proof.
  intros Np Fz (p & Hc & Hu).
  assert (Hs : Cand semA Hall (E_box (oracle_of (plus_one z))) strict)
    by (apply (cand_transfer (spec strict)); [intros x Hx; symmetry; exact (plus_one_agree z probes Np x Hx)|apply profile_cand]).
  assert (Az : acc (plus_one z z) = true)
    by (unfold plus_one; destruct (list_eq_dec Byte.byte_eq_dec z z) as [_|N]; [reflexivity|contradiction]).
  pose proof (candidates_equiv _ p strict Hc Hs z (Hu z Az)) as E. rewrite Fz in E. discriminate.
Qed.

Lemma minus_one_not_lower z :
  ~ In z probes -> facc lenient z = true -> ~ LowerRepresented (minus_one z).
Proof.
  intros Np Fz (p & Hc & Hl).
  assert (Hs : Cand semA Hall (E_box (oracle_of (minus_one z))) lenient)
    by (apply (cand_transfer (spec lenient)); [intros x Hx; symmetry; exact (minus_one_agree z probes Np x Hx)|apply profile_cand]).
  pose proof (Hl z (candidates_equiv _ lenient p Hs Hc z Fz)) as E.
  unfold minus_one in E. destruct (list_eq_dec Byte.byte_eq_dec z z) as [_|N]; [discriminate|contradiction].
Qed.

Theorem upper_rep_finite_silent (T : list bytes) :
  exists I1 I2, (forall x, In x T -> oracle_of I1 x = oracle_of I2 x) /\
                UpperRepresented I1 /\ ~ UpperRepresented I2.
Proof.
  set (z := fresh jreq (T ++ probes)). exists (spec strict), (plus_one z).
  assert (N : ~ In z (T ++ probes)) by apply fresh_not_in.
  split; [|split; [apply profile_upper_rep|]].
  - intros x Hx. symmetry. apply (plus_one_agree z T); [intros H; apply N, in_or_app; auto|exact Hx].
  - apply plus_one_not_upper; [intros H; apply N, in_or_app; auto|apply strict_rejects_fresh].
Qed.

Theorem lower_rep_finite_silent (T : list bytes) :
  exists I1 I2, (forall x, In x T -> oracle_of I1 x = oracle_of I2 x) /\
                LowerRepresented I1 /\ ~ LowerRepresented I2.
Proof.
  set (z := fresh (probe_at 0) (T ++ probes)). exists (spec lenient), (minus_one z).
  assert (N : ~ In z (T ++ probes)) by apply fresh_not_in.
  split; [|split; [apply profile_lower_rep|]].
  - intros x Hx. symmetry. apply (minus_one_agree z T); [intros H; apply N, in_or_app; auto|exact Hx].
  - apply minus_one_not_lower; [intros H; apply N, in_or_app; auto|apply lenient_accepts_fresh].
Qed.

(** An adaptive strategy picks the next query from the answers so far. *)
Definition strategy := list (bytes * bool) -> bytes.

Fixpoint run (s : strategy) (o : bytes -> bool) (n : nat) : list (bytes * bool) :=
  match n with
  | 0 => []
  | S n' => let h := run s o n' in h ++ [(s h, o (s h))]
  end.

Lemma run_agree s o1 o2 n :
  (forall x, In x (map fst (run s o1 n)) -> o1 x = o2 x) -> run s o2 n = run s o1 n.
Proof.
  induction n as [|n IH]; intros A; [reflexivity|]. cbn [run].
  assert (H : run s o2 n = run s o1 n).
  { apply IH. intros x Hx. apply A. cbn [run]. rewrite map_app. apply in_or_app. left. exact Hx. }
  rewrite H. f_equal. f_equal. f_equal. symmetry. apply A. cbn [run]. rewrite map_app. apply in_or_app.
  right. left. reflexivity.
Qed.

Theorem upper_rep_adaptive_silent (s : strategy) (n : nat) :
  exists I1 I2, run s (oracle_of I1) n = run s (oracle_of I2) n /\
                UpperRepresented I1 /\ ~ UpperRepresented I2.
Proof.
  set (T := map fst (run s (oracle_of (spec strict)) n)).
  set (z := fresh jreq (T ++ probes)). exists (spec strict), (plus_one z).
  assert (N : ~ In z (T ++ probes)) by apply fresh_not_in.
  split; [|split; [apply profile_upper_rep|]].
  - symmetry. apply run_agree. intros x Hx. symmetry.
    apply (plus_one_agree z T); [intros H; apply N, in_or_app; auto|exact Hx].
  - apply plus_one_not_upper; [intros H; apply N, in_or_app; auto|apply strict_rejects_fresh].
Qed.

Theorem lower_rep_adaptive_silent (s : strategy) (n : nat) :
  exists I1 I2, run s (oracle_of I1) n = run s (oracle_of I2) n /\
                LowerRepresented I1 /\ ~ LowerRepresented I2.
Proof.
  set (T := map fst (run s (oracle_of (spec lenient)) n)).
  set (z := fresh (probe_at 0) (T ++ probes)). exists (spec lenient), (minus_one z).
  assert (N : ~ In z (T ++ probes)) by apply fresh_not_in.
  split; [|split; [apply profile_lower_rep|]].
  - symmetry. apply run_agree. intros x Hx. symmetry.
    apply (minus_one_agree z T); [intros H; apply N, in_or_app; auto|exact Hx].
  - apply minus_one_not_lower; [intros H; apply N, in_or_app; auto|apply lenient_accepts_fresh].
Qed.

(** ** BG04–BG06: the accepting profiles of one input *)

Definition AccSet (x : bytes) (p : Profile) : Prop := facc p x = true.

Lemma accset_up x p q : accept_le p q -> AccSet x p -> AccSet x q.
Proof. intros H. apply H. Qed.

Definition MeetInter : Prop :=
  forall p q x, facc p x = true -> facc q x = true -> facc (meet p q) x = true.

Definition Principal (x : bytes) (m : Profile) : Prop := forall p, facc p x = true <-> accept_le m p.

Definition PrincipalAll : Prop := forall x, (exists p, facc p x = true) -> exists m, Principal x m.

Definition minacc (x : bytes) : Profile := fold_right meet top (filter (fun p => facc p x) nf_list).

Lemma top_accepts x : (exists p, facc p x = true) -> facc top x = true.
Proof. intros (p & Hp). apply (top_max p x Hp). Qed.

Lemma minacc_accepts x : MeetInter -> (exists p, facc p x = true) -> facc (minacc x) x = true.
Proof.
  intros Hm He. unfold minacc. induction nf_list as [|a l IH]; cbn [filter]; [apply top_accepts, He|].
  destruct (facc a x) eqn:E; [|exact IH]. cbn [fold_right]. apply Hm; assumption.
Qed.

Lemma minacc_le x p : facc p x = true -> accept_le (minacc x) p.
Proof.
  intros Hp. assert (Hn : In (norm p) (filter (fun p => facc p x) nf_list)).
  { apply filter_In. split; [apply nf_list_iff, norm_idem|]. rewrite <- (norm_equiv p x). exact Hp. }
  apply (accept_le_trans _ _ _ (meet_fold_le _ _ Hn)). intros y Hy. rewrite (norm_equiv p y). exact Hy.
Qed.

Theorem minacc_spec x : MeetInter -> (exists p, facc p x = true) -> Principal x (minacc x).
Proof.
  intros Hm He p. split; [apply minacc_le|]. intros H. apply H, minacc_accepts; assumption.
Qed.

Theorem meet_inter_iff_principal : MeetInter <-> PrincipalAll.
Proof.
  split.
  - intros Hm x He. exists (minacc x). apply minacc_spec; assumption.
  - intros Hp p q x H1 H2. destruct (Hp x (ex_intro _ p H1)) as (m & Hm).
    apply Hm. apply meet_greatest; apply Hm; assumption.
Qed.

Theorem minacc_unique x m1 m2 : Principal x m1 -> Principal x m2 -> acc_equiv m1 m2.
Proof.
  intros H1 H2. apply accept_le_antisym.
  - exact (proj1 (H1 m2) (proj2 (H2 m2) (accept_le_refl m2))).
  - exact (proj1 (H2 m1) (proj2 (H1 m1) (accept_le_refl m1))).
Qed.

Theorem minacc_canonical_unique x m1 m2 :
  canonical m1 -> canonical m2 -> Principal x m1 -> Principal x m2 -> m1 = m2.
Proof.
  intros C1 C2 H1 H2. apply (canonical_antisym m1 m2 C1 C2).
  - exact (proj1 (H1 m2) (proj2 (H2 m2) (accept_le_refl m2))).
  - exact (proj1 (H2 m1) (proj2 (H1 m1) (accept_le_refl m1))).
Qed.

Lemma principal_canon x m : Principal x m -> Principal x (canon m) /\ canonical (canon m).
Proof.
  intros H. split; [|apply canon_canonical]. intros p. split.
  - intros Hp y Hy. apply (proj1 (H p) Hp). rewrite (canon_equiv m y). exact Hy.
  - intros A. apply (proj2 (H p)). intros y Hy. apply A. rewrite <- (canon_equiv m y). exact Hy.
Qed.

(** ** BG08–BG10: concretization, abstraction *)

Definition gamma (p : Profile) : bytes -> bool := facc p.

Definition UpperL (L : bytes -> bool) (p : Profile) : Prop := forall x, L x = true -> gamma p x = true.

Definition Representable (L : bytes -> bool) : Prop := exists p, UpperL L p.

Lemma representable_iff L : Representable L <-> UpperL L lenient.
Proof.
  split; [|intros H; exists lenient; exact H].
  intros (p & H) x Hx. apply (facc_mono p lenient x (profile_le_lenient p)), H, Hx.
Qed.

Lemma gamma_mono p q : accept_le p q <-> forall x, gamma p x = true -> gamma q x = true.
Proof. reflexivity. Qed.

Lemma upperL_set L p : UpperL L p <-> Upper (set_parser L) p.
Proof. split; intros H x Hx; [rewrite set_parser_acc in Hx|]; apply H; [|rewrite set_parser_acc]; exact Hx. Qed.

Theorem upper_iff_minacc L p :
  MeetInter -> Representable L -> (UpperL L p <-> forall x, L x = true -> accept_le (minacc x) p).
Proof.
  intros Hm Hr. apply representable_iff in Hr. split.
  - intros H x Hx. apply minacc_le, H, Hx.
  - intros H x Hx. apply (H x Hx), minacc_accepts; [exact Hm|]. exists lenient. apply Hr, Hx.
Qed.

Lemma upperL_meet L : MeetInter -> forall p q, UpperL L p -> UpperL L q -> UpperL L (meet p q).
Proof. intros Hm p q Hp Hq x Hx. apply Hm; [apply Hp|apply Hq]; exact Hx. Qed.

Definition Galois (L : bytes -> bool) (a : Profile) : Prop := forall p, UpperL L p <-> accept_le a p.

Theorem galois_classical (em : forall P : Prop, P \/ ~ P) L :
  MeetInter -> Representable L -> exists a, Galois L a.
Proof.
  intros Hm Hr. destruct (classical_least_upper em (set_parser L)) as (a & Ha & Hl).
  - intros p q Hp Hq. exact (proj1 (upperL_set L (meet p q)) (upperL_meet L Hm p q (proj2 (upperL_set L p) Hp) (proj2 (upperL_set L q) Hq))).
  - destruct Hr as (p & Hp). exists p. exact (proj1 (upperL_set L p) Hp).
  - exists a. intros p. split; [intros H; exact (Hl p (proj1 (upperL_set L p) H))|].
    intros H. exact (proj2 (upperL_set L p) (upper_le _ a p Ha H)).
Qed.

Theorem galois_decidable L (dec : forall p, {UpperL L p} + {~ UpperL L p}) :
  MeetInter -> Representable L -> exists a, Galois L a.
Proof.
  intros Hm Hr. destruct (least_upper_exists (set_parser L)) as (a & Ha & Hl).
  - intros p. destruct (dec p) as [H|H]; [left; exact (proj1 (upperL_set L p) H)|right; intros N; exact (H (proj2 (upperL_set L p) N))].
  - intros p q Hp Hq. exact (proj1 (upperL_set L (meet p q)) (upperL_meet L Hm p q (proj2 (upperL_set L p) Hp) (proj2 (upperL_set L q) Hq))).
  - destruct Hr as (p & Hp). exists p. exact (proj1 (upperL_set L p) Hp).
  - exists a. intros p. split; [intros H; exact (Hl p (proj1 (upperL_set L p) H))|].
    intros H. exact (proj2 (upperL_set L p) (upper_le _ a p Ha H)).
Qed.

Theorem alpha_gamma p : Galois (gamma p) p.
Proof. intros q. reflexivity. Qed.

Theorem galois_unit L a : Galois L a -> UpperL L a.
Proof. intros G. apply G, accept_le_refl. Qed.

Theorem galois_unique L a1 a2 : Galois L a1 -> Galois L a2 -> acc_equiv a1 a2.
Proof. intros G1 G2. apply accept_le_antisym; [apply G1, galois_unit, G2|apply G2, galois_unit, G1]. Qed.

(** Without [MeetInter]: the minimal upper bounds. *)
Theorem minimal_below (em : forall P : Prop, P \/ ~ P) L p :
  UpperL L p -> exists u, MinimalUpper (set_parser L) u /\ accept_le u p.
Proof.
  intros Hp. remember (weight p) as n eqn:En. revert p Hp En.
  induction n as [n IH] using lt_wf_ind. intros p Hp En.
  destruct (em (exists q, UpperL L q /\ accept_le q p /\ ~ accept_le p q)) as [(q & Hq & Hle & Hn)|N].
  - assert (Lt : weight q < n) by (rewrite En; apply weight_lt; assumption).
    destruct (IH (weight q) Lt q Hq eq_refl) as (u & Hu & Hle2). exists u. split; [exact Hu|].
    apply (accept_le_trans _ _ _ Hle2 Hle).
  - exists p. split; [|apply accept_le_refl]. split; [exact (proj1 (upperL_set L p) Hp)|].
    intros q Hq Hle. destruct (em (accept_le p q)) as [A|A]; [exact A|].
    exfalso. apply N. exists q. split; [exact (proj2 (upperL_set L q) Hq)|]. auto.
Qed.

Theorem minimal_upper_unique L u1 u2 :
  MeetInter -> MinimalUpper (set_parser L) u1 -> MinimalUpper (set_parser L) u2 -> acc_equiv u1 u2.
Proof.
  intros Hm M1 M2.
  assert (Hc : forall p q, Upper (set_parser L) p -> Upper (set_parser L) q -> Upper (set_parser L) (meet p q))
    by (intros p q Hp Hq; exact (proj1 (upperL_set L (meet p q)) (upperL_meet L Hm p q (proj2 (upperL_set L p) Hp) (proj2 (upperL_set L q) Hq)))).
  destruct (minimal_least_of_meet_closed _ _ Hc M1) as [_ L1].
  destruct (minimal_least_of_meet_closed _ _ Hc M2) as [_ L2].
  apply accept_le_antisym; [apply L1, M2|apply L2, M1].
Qed.
