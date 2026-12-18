(** * Implementation representation and approximation (BE01–BE09).

    The profile results (BehaviourOrder.v) compare two profiles.  An
    implementation [I : parser] seen through a black box is not a
    profile.  This file states what carries a profile-level verdict to
    [I], what does not, and how far one-sided approximations by profiles
    go.

    - BE01–BE02: [impl_trace_of_confirmed]: the generic part
      [SemanticCloseCoverage I lenient], an upper representation
      ([UpperRepresented]: some candidate of [I]'s probe answers accepts
      everything [I] accepts) and a Confirmed verdict give
      [TraceCoverage I q]; [impl_trace_of_verdict] with the executable
      [cover_verdict].  Neither premise can be dropped:
      [upper_needed] (an extra accept off the probes) and
      [generic_needed] (a parser that closes less than its profile).
    - BE03: [universal_refuted_by_witness], [universal_never_confirmed]:
      for a universal property, one observed counterexample refutes it for
      every function that agrees on the observations, while no finite
      observation confirms it.  HTTP instances: [refuted_sound_any] (a
      Refuted coverage verdict holds for every implementation, no premise)
      and [conflict_sound_any] (a Conflict rules out every profile that
      agrees on the probes); [no_finite_confirmation].
    - BE04: [close_aware_accept], [close_aware_iff]: close-aware request
      sequence coverage between profiles is acceptance inclusion too.
    - BE05–BE06: [Upper], [Lower]; [upper_exists_iff] (an upper profile
      exists iff [lenient] is one), [lower_exists_iff] (dually [strict]).
    - BE07: [join_union_incl], [meet_inter_incl]; [join_not_union]: the
      join of two profiles accepts an input neither accepts.  Whether
      [meet] is intersection is left open; [upper_meet_closed_iff] shows it
      is exactly the question of BE08 for upper approximations.
    - BE08: [lower_join_closed_iff], [no_greatest_lower]: an
      implementation with two lower profiles and no greatest one;
      [least_upper_unique]; [least_upper_exists] when upper bounds are
      closed under meet and decidable.
    - BE09: [down_transfer], [up_transfer]: a property of acceptance sets
      closed downward holds for [I] when it holds for an upper profile,
      one closed upward when it holds for a lower profile;
      [upper_cover], [lower_serves], [sandwich_exact]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main Mono SpRun CloseExec Candidates ObsEquiv H1Infer
  InferenceValidation InferResult Coverage ProfileEquiv CloseCoverage PropertyVerdict ClassCount
  ParserSpace PrefixSufficient CoverDecomp BehaviourOrder.
From FvHttp Require Stream.
Import ListNotations.

Definition oracle_of (I : parser) : bytes -> bool := fun x => acc (I x).

(** ** BE01–BE02: carrying a Confirmed verdict to an implementation *)

Definition UpperRepresented (I : parser) : Prop :=
  exists p, Cand semA Hall (E_box (oracle_of I)) p /\ AcceptCoverage I p.

Definition TraceProp (q : Profile) : Profile -> Prop := fun p => TraceCoverage (spec p) q.

Theorem impl_trace_of_confirmed I q :
  SemanticCloseCoverage I lenient -> UpperRepresented I ->
  Judged semA Hall (E_box (oracle_of I)) (TraceProp q) Confirmed ->
  TraceCoverage I q.
Proof.
  intros Hg (p & Hc & Hu) [_ HJ]. pose proof (HJ p Hc) as Ht.
  apply (profile_cover_iff p q) in Ht.
  apply trace_decomp. split; [apply semantic_close_iff_trace, Hg|].
  intros x Hx. apply Ht, Hu, Hx.
Qed.

Corollary impl_trace_of_verdict I q :
  SemanticCloseCoverage I lenient -> UpperRepresented I ->
  cover_verdict q (oracle_of I) = Confirmed -> TraceCoverage I q.
Proof.
  intros Hg Hu E. apply (impl_trace_of_confirmed I q Hg Hu).
  pose proof (cover_verdict_any q (oracle_of I)) as J. rewrite E in J. exact J.
Qed.

Lemma confirmed_self t : Judged semA Hall (E_of t) (TraceProp t) Confirmed.
Proof.
  apply (property_verdict_transfer (TraceProp t) t (trace_cover_invariant t)).
  apply (profile_cover_iff t t). apply accept_le_refl.
Qed.

Lemma trace_accept I f : TraceCoverage I f -> AcceptCoverage I f.
Proof. intros H. apply close_accept, semantic_close_iff_trace, H. Qed.

(** The witnesses below use one input outside the probes: a bare-LF
    request-line followed by an obs-fold.  [strict] rejects it, the join of
    the two single-point profiles accepts it, and neither of them does. *)
Definition jreq : bytes :=
  rline ++ LFb ++ host ++ CRLF ++ [x41; COLON; SP; x41] ++ CRLF ++ [SP; x41] ++ CRLF ++ CRLF.

Lemma jreq_not_probe : ~ In jreq probes.
Proof.
  intros H.
  assert (E : existsb (fun y => if list_eq_dec Byte.byte_eq_dec y jreq then true else false) probes = true).
  { apply existsb_exists. exists jreq. split; [exact H|]. destruct (list_eq_dec Byte.byte_eq_dec jreq jreq); congruence. }
  vm_compute in E. discriminate.
Qed.

Lemma strict_jreq : facc strict jreq = false.
Proof. vm_compute. reflexivity. Qed.

Definition only0 : Profile := prof_of (fun i => i =? 0).
Definition only6 : Profile := prof_of (fun i => i =? 6).

Lemma only0_jreq : facc only0 jreq = false. Proof. vm_compute. reflexivity. Qed.
Lemma only6_jreq : facc only6 jreq = false. Proof. vm_compute. reflexivity. Qed.
Lemma join_jreq : facc (join only0 only6) jreq = true. Proof. vm_compute. reflexivity. Qed.

Lemma lenient_jreq : facc lenient jreq = true.
Proof.
  rewrite (lenient_top jreq). exact (top_max (join only0 only6) jreq join_jreq).
Qed.

(** [strict], and [lenient] on one more input. *)
Definition extra : parser := fun x =>
  if list_eq_dec Byte.byte_eq_dec x jreq then spec lenient x else spec strict x.

Lemma extra_box : E_box (oracle_of extra) = E_box (facc strict).
Proof.
  unfold E_box. apply map_ext_in. intros x Hx. f_equal. unfold oracle_of, extra.
  destruct (list_eq_dec Byte.byte_eq_dec x jreq) as [->|_]; [exfalso; exact (jreq_not_probe Hx)|reflexivity].
Qed.

Theorem upper_needed :
  SemanticCloseCoverage extra lenient /\
  Judged semA Hall (E_box (oracle_of extra)) (TraceProp strict) Confirmed /\
  ~ UpperRepresented extra /\ ~ TraceCoverage extra strict.
Proof.
  assert (Hn : ~ TraceCoverage extra strict).
  { intros H. apply trace_accept in H. specialize (H jreq).
    unfold extra in H. destruct (list_eq_dec Byte.byte_eq_dec jreq jreq) as [_|N]; [|exact (N eq_refl)].
    rewrite strict_jreq in H. discriminate (H lenient_jreq). }
  split; [|split; [|split]].
  - apply pointwise_close_lenient. intros x r rest c. unfold extra.
    destruct (list_eq_dec Byte.byte_eq_dec x jreq); intros E; eexists; exact E.
  - rewrite extra_box. apply confirmed_self.
  - intros Hu. apply Hn. apply (impl_trace_of_confirmed extra strict); [|exact Hu|].
    + apply pointwise_close_lenient. intros x r rest c. unfold extra.
      destruct (list_eq_dec Byte.byte_eq_dec x jreq); intros E; eexists; exact E.
    + rewrite extra_box. apply confirmed_self.
  - exact Hn.
Qed.

Lemma forget_acc q x : acc (forget q x) = facc q x.
Proof. unfold forget, facc, acc. destruct (spec q x); reflexivity. Qed.

Theorem generic_needed :
  UpperRepresented (forget strict) /\
  Judged semA Hall (E_box (oracle_of (forget strict))) (TraceProp strict) Confirmed /\
  ~ SemanticCloseCoverage (forget strict) lenient /\ ~ TraceCoverage (forget strict) strict.
Proof.
  assert (Eb : E_box (oracle_of (forget strict)) = E_of strict).
  { unfold E_box, oracle_of. apply map_ext. intros x. rewrite forget_acc. reflexivity. }
  pose proof forget_separates as (_ & _ & _ & _ & Hn).
  split; [|split; [|split]].
  - exists strict. rewrite Eb. split; [apply h1_truth_kept|]. intros x. rewrite forget_acc. auto.
  - rewrite Eb. apply confirmed_self.
  - intros Hg. apply Hn. apply semantic_close_iff_trace, cover_decomp. split; [exact Hg|].
    intros x. rewrite forget_acc. auto.
  - exact Hn.
Qed.

(** ** BE03: confirming and refuting a universal property *)

Section Asymmetry.
  Variables (X O : Type).
  Variable xdec : forall a b : X, {a = b} + {a <> b}.

  Theorem universal_refuted_by_witness (R : X -> O -> Prop) (f g : X -> O) xs x :
    In x xs -> (forall y, In y xs -> g y = f y) -> ~ R x (f x) -> ~ (forall y, R y (g y)).
  Proof. intros Hx Hg Hr H. apply Hr. rewrite <- (Hg x Hx). apply H. Qed.

  Theorem universal_never_confirmed (R : X -> O -> Prop) (f : X -> O) xs x o :
    ~ In x xs -> ~ R x o -> exists g, (forall y, In y xs -> g y = f y) /\ ~ (forall y, R y (g y)).
  Proof.
    intros Hx Hr. exists (fun y => if xdec y x then o else f y). split.
    - intros y Hy. destruct (xdec y x) as [->|_]; [contradiction|reflexivity].
    - intros H. specialize (H x). destruct (xdec x x) as [_|N]; [exact (Hr H)|exact (N eq_refl)].
  Qed.
End Asymmetry.

Lemma forallb_false {A} (f : A -> bool) l : forallb f l = false -> exists a, In a l /\ f a = false.
Proof.
  induction l as [|a l IH]; cbn; [discriminate|]. destruct (f a) eqn:E; cbn.
  - intros H. destruct (IH H) as (b & Hb & Fb). exists b. auto.
  - intros _. exists a. auto.
Qed.

(** A Refuted coverage verdict holds for every implementation: some probe
    the implementation accepted is rejected by [q]. *)
Theorem refuted_sound_any I q :
  cover_verdict q (oracle_of I) = Refuted ->
  (exists k, k < 24 /\ acc (I (probe_at k)) = true /\ facc q (probe_at k) = false) /\
  ~ AcceptCoverage I q /\ ~ TraceCoverage I q.
Proof.
  intros E. pose proof (cover_verdict_any q (oracle_of I)) as J. rewrite E in J.
  destruct J as [[p Hp] HJ]. pose proof (HJ p Hp) as Hn.
  assert (Hl : obs_leb p q = false).
  { destruct (obs_leb p q) eqn:Eo; [|reflexivity]. exfalso. apply Hn.
    apply (profile_cover_iff p q), obs_leb_spec, Eo. }
  destruct (forallb_false _ _ Hl) as (k & Hk & Ik). apply in_seq in Hk.
  destruct (pform k p) eqn:Ep, (pform k q) eqn:Eq; try discriminate Ik.
  assert (W : acc (I (probe_at k)) = true /\ facc q (probe_at k) = false).
  { split.
    - pose proof (proj1 (cand_box _ p) Hp k ltac:(lia)) as C. rewrite Ep in C. exact (eq_sym C).
    - rewrite probe_formula by lia. exact Eq. }
  destruct W as [W1 W2].
  assert (Na : ~ AcceptCoverage I q) by (intros H; rewrite (H _ W1) in W2; discriminate).
  split; [exists k; repeat split; [lia|exact W1|exact W2]|]. split; [exact Na|].
  intros H. exact (Na (trace_accept _ _ H)).
Qed.

(** A Conflict holds for every implementation: no profile agrees with it
    on the probes. *)
Theorem conflict_sound_any I q :
  cover_verdict q (oracle_of I) = Conflict ->
  ~ exists p, forall x, In x probes -> acc (I x) = facc p x.
Proof.
  intros E (p & Hp). pose proof (cover_verdict_any q (oracle_of I)) as J. rewrite E in J.
  apply (J p). split; [exact Logic.I|]. unfold Compatible, E_box. rewrite Forall_map, Forall_forall.
  intros x Hx. cbn [fst snd]. unfold semA, semf, oracle_of. symmetry. apply Hp, Hx.
Qed.

(** No finite observation confirms acceptance coverage: off the probes, an
    implementation may accept what [strict] rejects. *)
Theorem no_finite_confirmation (I : parser) :
  exists I', (forall x, In x probes -> I' x = I x) /\ ~ AcceptCoverage I' strict.
Proof.
  destruct (universal_never_confirmed bytes outcome (list_eq_dec Byte.byte_eq_dec)
              (fun x o => acc o = true -> facc strict x = true) I probes jreq (OAccept req_a [] false)
              jreq_not_probe) as (g & Hg & Hn).
  - rewrite strict_jreq. intros H. discriminate (H eq_refl).
  - exists g. split; [exact Hg|]. intros H. apply Hn. intros y. apply H.
Qed.

(** ** BE04 *)

Theorem close_aware_accept I f : CloseAwareCoverage I f -> AcceptCoverage I f.
Proof.
  intros H x Hx. destruct (H 1 x) as [Hl _]. unfold acc in Hx.
  destruct (I x) as [r rest c| |] eqn:E; try discriminate.
  assert (Em : mr_of I x = CompStream.MAcc r rest c) by (unfold mr_of; rewrite E; reflexivity).
  cbn [CompStream.mstream] in Hl. rewrite Em in Hl. unfold facc, acc.
  unfold Stream.spec_mr in Hl. destruct (spec f x); [reflexivity|cbn in Hl; lia..].
Qed.

Theorem close_aware_iff p q : accept_le p q <-> CloseAwareCoverage (spec p) q.
Proof.
  destruct (profile_cover_iff p q) as (_ & Ha & _ & _ & _ & Hc).
  split; [exact Hc|]. intros H. exact (proj2 Ha (close_aware_accept _ _ H)).
Qed.

(** ** BE05–BE06: approximations *)

Definition Upper (I : parser) (p : Profile) : Prop := AcceptCoverage I p.
Definition Lower (I : parser) (p : Profile) : Prop := forall x, facc p x = true -> acc (I x) = true.

Theorem upper_exists_iff I : (exists p, Upper I p) <-> Upper I lenient.
Proof.
  split; [|intros H; exists lenient; exact H].
  intros (p & H) x Hx. apply (facc_mono p lenient x (profile_le_lenient p)), H, Hx.
Qed.

Theorem lower_exists_iff I : (exists p, Lower I p) <-> Lower I strict.
Proof.
  split; [|intros H; exists strict; exact H].
  intros (p & H) x Hx. apply H, (facc_mono strict p x (profile_le_strict p)), Hx.
Qed.

Lemma upper_le I p q : Upper I p -> accept_le p q -> Upper I q.
Proof. intros H Hle x Hx. apply Hle, H, Hx. Qed.

Lemma lower_le I p q : Lower I q -> accept_le p q -> Lower I p.
Proof. intros H Hle x Hx. apply H, Hle, Hx. Qed.

(** ** BE07: lattice operations and set operations *)

Theorem join_union_incl p q x : facc p x || facc q x = true -> facc (join p q) x = true.
Proof. intros H. apply orb_true_iff in H as [H|H]; [exact (join_ub_l p q x H)|exact (join_ub_r p q x H)]. Qed.

Theorem meet_inter_incl p q x : facc (meet p q) x = true -> facc p x && facc q x = true.
Proof. intros H. apply andb_true_iff. split; [exact (meet_lb_l p q x H)|exact (meet_lb_r p q x H)]. Qed.

Theorem join_not_union : exists p q x, facc (join p q) x = true /\ facc p x = false /\ facc q x = false.
Proof. exists only0, only6, jreq. split; [exact join_jreq|split; [exact only0_jreq|exact only6_jreq]]. Qed.

(** The parser accepting exactly a given set. *)
Definition set_parser (a : bytes -> bool) : parser := fun x =>
  if a x then OAccept req_a [] false else OReject 400.

Lemma set_parser_acc a x : acc (set_parser a x) = a x.
Proof. unfold set_parser, acc. destruct (a x); reflexivity. Qed.

(** ** BE08: best approximations *)

Theorem upper_meet_closed_iff :
  (forall I p q, Upper I p -> Upper I q -> Upper I (meet p q)) <->
  (forall p q x, facc p x && facc q x = true -> facc (meet p q) x = true).
Proof.
  split.
  - intros H p q x Hx. set (a := fun y => facc p y && facc q y).
    assert (Hp : Upper (set_parser a) p)
      by (intros y Hy; rewrite set_parser_acc in Hy; apply andb_true_iff in Hy as [Hy _]; exact Hy).
    assert (Hq : Upper (set_parser a) q)
      by (intros y Hy; rewrite set_parser_acc in Hy; apply andb_true_iff in Hy as [_ Hy]; exact Hy).
    apply (H _ _ _ Hp Hq). rewrite set_parser_acc. exact Hx.
  - intros H I p q Hp Hq x Hx. apply H. rewrite (Hp x Hx), (Hq x Hx). reflexivity.
Qed.

Theorem lower_join_closed_iff :
  (forall I p q, Lower I p -> Lower I q -> Lower I (join p q)) <->
  (forall p q x, facc (join p q) x = true -> facc p x || facc q x = true).
Proof.
  split.
  - intros H p q x Hx. set (a := fun y => facc p y || facc q y).
    assert (Hp : Lower (set_parser a) p)
      by (intros y Hy; rewrite set_parser_acc; unfold a; rewrite Hy; reflexivity).
    assert (Hq : Lower (set_parser a) q)
      by (intros y Hy; rewrite set_parser_acc; unfold a; rewrite Hy; apply orb_true_r).
    pose proof (H _ _ _ Hp Hq x Hx) as E. rewrite set_parser_acc in E. exact E.
  - intros H I p q Hp Hq x Hx. apply H in Hx. apply orb_true_iff in Hx as [Hx|Hx]; [apply Hp|apply Hq]; exact Hx.
Qed.

(** Lower approximations need not have a greatest element. *)
Theorem no_greatest_lower :
  let I := set_parser (fun y => facc only0 y || facc only6 y) in
  Lower I only0 /\ Lower I only6 /\
  forall g, Lower I g -> ~ (accept_le only0 g /\ accept_le only6 g).
Proof.
  intros I. split; [|split].
  - intros y Hy. unfold I. rewrite set_parser_acc, Hy. reflexivity.
  - intros y Hy. unfold I. rewrite set_parser_acc, Hy. apply orb_true_r.
  - intros g Hg [H0 H6]. pose proof (join_least only0 only6 g H0 H6 jreq join_jreq) as Ej.
    pose proof (Hg jreq Ej) as E. unfold I in E. rewrite set_parser_acc, only0_jreq, only6_jreq in E.
    discriminate.
Qed.

Definition LeastUpper (I : parser) (u : Profile) : Prop := Upper I u /\ forall p, Upper I p -> accept_le u p.

Theorem least_upper_unique I u1 u2 : LeastUpper I u1 -> LeastUpper I u2 -> acc_equiv u1 u2.
Proof. intros [H1 L1] [H2 L2]. apply accept_le_antisym; [apply L1, H2|apply L2, H1]. Qed.

Lemma meet_fold_le l : forall p, In p l -> accept_le (fold_right meet top l) p.
Proof.
  induction l as [|a l IH]; intros p Hp; [destruct Hp|]. cbn [fold_right].
  destruct Hp as [->|Hp]; [apply meet_lb_l|]. apply (accept_le_trans _ _ _ (meet_lb_r _ _)), IH, Hp.
Qed.

Lemma upper_equiv I p q : acc_equiv p q -> Upper I p -> Upper I q.
Proof. intros He H x Hx. rewrite <- (He x). apply H, Hx. Qed.

Theorem least_upper_exists I (dec : forall p, {Upper I p} + {~ Upper I p}) :
  (forall p q, Upper I p -> Upper I q -> Upper I (meet p q)) ->
  (exists p, Upper I p) -> exists u, LeastUpper I u.
Proof.
  intros Hm He. set (L := filter (fun p => if dec p then true else false) nf_list).
  assert (HL : forall p, In p L -> Upper I p).
  { intros p Hp. apply filter_In in Hp as [_ Hp]. destruct (dec p); [assumption|discriminate]. }
  assert (Ht : Upper I top).
  { apply upper_exists_iff in He. apply (upper_equiv I lenient top lenient_top He). }
  exists (fold_right meet top L). split.
  - clear -HL Ht Hm. induction L as [|a l IH]; cbn [fold_right]; [exact Ht|].
    apply Hm; [apply HL; left; reflexivity|apply IH; intros p Hp; apply HL; right; exact Hp].
  - intros p Hp. assert (Hn : In (norm p) L).
    { apply filter_In. split; [apply nf_list_iff, norm_idem|].
      destruct (dec (norm p)) as [_|N]; [reflexivity|]. exfalso. apply N, (upper_equiv I p), Hp. apply norm_equiv. }
    apply (accept_le_trans _ _ _ (meet_fold_le L (norm p) Hn)). intros x Hx. rewrite (norm_equiv p x). exact Hx.
Qed.

(** For a profile the upper bounds are decided by the probes. *)
Lemma upper_dec_profile t : forall p, {Upper (spec t) p} + {~ Upper (spec t) p}.
Proof.
  intros p. destruct (accept_le_dec t p) as [H|H]; [left; intros x; apply H|right; intros N; apply H; intros x; apply N].
Qed.

(** ** BE09: what approximations carry *)

Definition DownClosed (S : (bytes -> bool) -> Prop) : Prop :=
  forall a b, (forall x, a x = true -> b x = true) -> S b -> S a.
Definition UpClosed (S : (bytes -> bool) -> Prop) : Prop :=
  forall a b, (forall x, a x = true -> b x = true) -> S a -> S b.

Theorem down_transfer I p S : Upper I p -> DownClosed S -> S (facc p) -> S (oracle_of I).
Proof. intros Hu Hd Hs. apply (Hd _ (facc p)); [intros x; apply Hu|exact Hs]. Qed.

Theorem up_transfer I p S : Lower I p -> UpClosed S -> S (facc p) -> S (oracle_of I).
Proof. intros Hl Hc Hs. apply (Hc (facc p)); [intros x; apply Hl|exact Hs]. Qed.

(** Coverage by an inspector [q] is closed downward: an upper profile
    below [q] (decided by [obs_leb]) gives acceptance coverage, and with the
    generic part trace coverage. *)
Theorem upper_cover I p q :
  Upper I p -> obs_leb p q = true ->
  AcceptCoverage I q /\ (SemanticCloseCoverage I lenient -> TraceCoverage I q).
Proof.
  intros Hu E. apply obs_leb_spec in E.
  assert (Ha : AcceptCoverage I q) by (intros x Hx; apply E, Hu, Hx).
  split; [exact Ha|]. intros Hg. apply trace_decomp. split; [apply semantic_close_iff_trace, Hg|exact Ha].
Qed.

(** Serving everything a sender [q] produces is closed upward: a lower
    profile above [q] gives it. *)
Theorem lower_serves I p q : Lower I p -> obs_leb q p = true -> forall x, facc q x = true -> acc (I x) = true.
Proof. intros Hl E x Hx. apply obs_leb_spec in E. apply Hl, E, Hx. Qed.

(** Two equivalent approximations fix the acceptance of [I]. *)
Theorem sandwich_exact I pL pU :
  Lower I pL -> Upper I pU -> accept_le pU pL -> forall x, acc (I x) = facc pU x.
Proof.
  intros Hl Hu Hle x. destruct (acc (I x)) eqn:E.
  - symmetry. apply Hu, E.
  - destruct (facc pU x) eqn:Ep; [|reflexivity]. rewrite (Hl x (Hle x Ep)) in E. discriminate.
Qed.
