(** * Profile v2: streaming realizability and structured refinement (BT01–BT10)

    BS works with acceptance languages: an extended profile [(P, S)] has
    the language [A(P) ∪ gamma(S)].  A language is only a set of byte
    strings; a parser also fixes where a message ends, what request it
    reads, whether the connection is closed, and when to wait.  BT asks
    which languages a well-formed streaming parser can have, and adds a
    structured layer on top of the languages.

    - BT01 [Realizable A]: some [WellFormedPlus] parser accepts exactly
      [A].
    - BT02 [realizable_necessary]: [A] is closed under appending bytes
      ([UpClosed]) and does not contain the empty input;
      [realizable_iff]: the two conditions are also sufficient
      ([realize] reads up to the shortest accepted prefix).
    - BT03 [ext_realizable_iff]; [optimal_not_realizable]: a realizable
      implementation over [rd3] none of whose extended upper bounds,
      the optimal one included, is realizable; [ext_realizable_suff]: a
      sufficient condition on the classes ([GammaUp]).
    - BT04 [SRel], [rel_of]: the structured acceptance relation (input,
      request, rest, close).
    - BT05 [forget], [forget_rel_of]: its projection is the acceptance
      language; [same_lang_same_boundary]: for [WellFormedPlus] parsers
      the language fixes the boundary, but not the request or the close
      decision ([PrefixSufficient.boundary_not_reading],
      [boundary_not_close]).
    - BT06 [score], [sres], [srel_decompose], [srel_disjoint],
      [forget_score], [forget_sres]: the BR split lifted to relations.
    - BT07 [SSem], [sem_of], [SWellFormedPlus], [sem_of_wfp]: the
      streaming obligations (accept, reject, wait, suffix) stated on a
      structured semantics; [swait_sem_of]; [srealizable_necessary].
    - BT08 [SRefines] (same request, same rest; the implementation may
      close where the specification does not, never the converse),
      [ext_srel], [srefine_extup]; [extup_not_srefine]: the converse
      fails.
    - BT09 [ext_srel_empty], [srefine_v1]: with no residual class the
      structured extension is the v1 structured semantics.
    - BT10 [zp], [stream_realize_matrix]: an independent parser (v1 plus
      inputs starting with a NUL byte, read one byte and closed) is
      [WellFormedPlus], its optimal extended profile over a two-class
      domain [rd_nul] is realizable and structurally refined.

    Open (not claimed here): whether optimal approximations still exist
    once the request, the rest and the close decision are part of the
    order.  Nothing here gives a [Contract], [SafeLife] or [SoundPlus];
    that is BU.  Profile v1 is unchanged. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Prefix H1Infer Coverage Mono BehaviourOrder Approximation
  Expressiveness CoreResidual ResidualDomain ParserSpace PrefixSufficient.
Import ListNotations.

(** ** BT01, BT02 *)

Definition Realizable (A : bytes -> bool) : Prop := exists I, WellFormedPlus I /\ forall x, acc (I x) = A x.

Definition UpClosed (A : bytes -> bool) : Prop := forall x y, A x = true -> A (x ++ y) = true.

Lemma acc_true o : acc o = true -> exists r rest c, o = OAccept r rest c.
Proof. destruct o; try discriminate. intros _. do 3 eexists. reflexivity. Qed.

Theorem realizable_necessary A : Realizable A -> UpClosed A /\ A [] = false.
Proof.
  intros (I & [[Su [Pr [SA _]]] _] & E). split.
  - intros x y H. rewrite <- E in *. apply acc_true in H as (r & rest & c & H). rewrite (SA _ _ _ _ _ H). reflexivity.
  - rewrite <- E. destruct (I []) eqn:H; try reflexivity. pose proof (Pr _ _ _ _ H). cbn in H0. lia.
Qed.

(** The realizer: read up to the shortest accepted prefix. *)
Fixpoint split_acc (A : bytes -> bool) (pre x : bytes) : option (bytes * bytes) :=
  if A pre then Some (pre, x) else
  match x with [] => None | b :: x' => split_acc A (pre ++ [b]) x' end.

Definition realize (A : bytes -> bool) : parser := fun x =>
  match split_acc A [] x with Some (_, rest) => OAccept req_a rest false | None => ONeedMore end.

Lemma split_acc_app A pre x p rest : split_acc A pre x = Some (p, rest) -> pre ++ x = p ++ rest /\ A p = true.
Proof.
  revert pre. induction x as [|b x IH]; intros pre; cbn; destruct (A pre) eqn:Ap.
  - intros E. injection E as <- <-. split; [reflexivity|exact Ap].
  - discriminate.
  - intros E. injection E as <- <-. split; [reflexivity|exact Ap].
  - intros E. destruct (IH _ E) as [H Hp]. split; [|exact Hp]. rewrite <- H, <- app_assoc. reflexivity.
Qed.

Lemma split_acc_ext A pre x y p rest : split_acc A pre x = Some (p, rest) -> split_acc A pre (x ++ y) = Some (p, rest ++ y).
Proof.
  revert pre. induction x as [|b x IH]; intros pre E.
  - cbn in E. destruct (A pre) eqn:Ap; [|discriminate]. injection E as <- <-.
    destruct y; cbn; rewrite Ap; reflexivity.
  - cbn in E |- *. destruct (A pre) eqn:Ap; [injection E as <- <-; reflexivity|]. exact (IH _ E).
Qed.

Lemma split_acc_some A pre x : A (pre ++ x) = true -> split_acc A pre x <> None.
Proof.
  revert pre. induction x as [|b x IH]; intros pre H; cbn; destruct (A pre) eqn:Ap; try discriminate.
  - rewrite app_nil_r, Ap in H. discriminate.
  - apply IH. rewrite <- app_assoc. exact H.
Qed.

Lemma split_acc_prefix A pre x p rest : split_acc A pre x = Some (p, rest) ->
  forall x1, x = x1 ++ rest -> split_acc A pre x1 = Some (p, []).
Proof.
  revert pre. induction x as [|b x IH]; intros pre E x1 Hx; cbn in E; destruct (A pre) eqn:Ap.
  - injection E as <- <-. destruct x1; [cbn; rewrite Ap; reflexivity|discriminate].
  - discriminate.
  - injection E as <- <-. destruct x1 as [|c x1]; [cbn; rewrite Ap; reflexivity|].
    apply (f_equal (@length byte)) in Hx. cbn in Hx. rewrite length_app in Hx. cbn in Hx. lia.
  - destruct x1 as [|c x1].
    + cbn in Hx. subst rest. destruct (split_acc_app _ _ _ _ _ E) as [H Hp].
      rewrite <- app_assoc in H. cbn in H. apply app_inv_tail in H. subst p. congruence.
    + injection Hx as <- Hx. cbn. rewrite Ap. exact (IH _ E _ Hx).
Qed.

Theorem realize_wfp A : A [] = false -> WellFormedPlus (realize A).
Proof.
  intros A0. unfold realize. split; [split; [|split]|].
  - intros x r rest c E. destruct (split_acc A [] x) as [[p rest']|] eqn:S; [|discriminate].
    injection E as _ <- _. exists p. exact (proj1 (split_acc_app _ _ _ _ _ S)).
  - intros x r rest c E. destruct (split_acc A [] x) as [[p rest']|] eqn:S; [|discriminate].
    injection E as _ <- _. destruct (split_acc_app _ _ _ _ _ S) as [H Hp]. cbn in H. subst x.
    destruct p; [congruence|]. cbn. rewrite length_app. lia.
  - split.
    + intros x y r rest c E. destruct (split_acc A [] x) as [[p rest']|] eqn:S; [|discriminate].
      injection E as <- <- <-. rewrite (split_acc_ext _ _ _ y _ _ S). reflexivity.
    + intros x y s E. destruct (split_acc A [] x) as [[p rest']|]; discriminate.
  - intros x r rest c u E Hx. destruct (split_acc A [] x) as [[p rest']|] eqn:S; [|discriminate].
    injection E as <- <- <-. rewrite (split_acc_prefix _ _ _ _ _ S u Hx).
    destruct (split_acc_app _ _ _ _ _ S) as [H _]. cbn in H. rewrite Hx in H. apply app_inv_tail in H. subst u.
    reflexivity.
Qed.

Theorem realize_acc A : UpClosed A -> forall x, acc (realize A x) = A x.
Proof.
  intros U x. unfold realize. destruct (split_acc A [] x) as [[p rest]|] eqn:S.
  - destruct (split_acc_app _ _ _ _ _ S) as [H Hp]. cbn in H. subst x. symmetry. exact (U _ _ Hp).
  - destruct (A x) eqn:Ax; [|reflexivity]. exfalso. exact (split_acc_some A [] x Ax S).
Qed.

Theorem realizable_iff A : Realizable A <-> UpClosed A /\ A [] = false.
Proof.
  split; [exact (realizable_necessary A)|]. intros [U A0]. exists (realize A).
  split; [exact (realize_wfp A A0)|exact (realize_acc A U)].
Qed.

(** ** BT03 *)

Lemma facc_up p x y : facc p x = true -> facc p (x ++ y) = true.
Proof.
  intros H. apply acc_true in H as (r & rest & c & H). unfold facc.
  rewrite (proj1 (spec_stable p) _ _ _ _ _ H). reflexivity.
Qed.

Theorem ext_realizable_iff D E : Realizable (eacc D E) <-> UpClosed (eacc D E) /\ eacc D E [] = false.
Proof. exact (realizable_iff (eacc D E)). Qed.

(** A sufficient condition: the chosen classes stay in the language when
    bytes are appended, and do not contain the empty input. *)
Definition GammaUp (D : RDom) (p : Profile) (S : nat -> bool) : Prop :=
  forall x y, gamma D S x = true -> gamma D S (x ++ y) = true \/ facc p (x ++ y) = true.

Theorem ext_realizable_suff D p S : GammaUp D p S -> gamma D S [] = false -> Realizable (eacc D (p, S)).
Proof.
  intros G G0. apply realizable_iff. split.
  - intros x y H. change (facc p x || gamma D S x = true) in H. change (facc p (x ++ y) || gamma D S (x ++ y) = true).
    apply orb_true_iff in H as [H|H].
    + rewrite (facc_up _ _ _ H). reflexivity.
    + destruct (G x y H) as [H'|H']; rewrite H'; [apply orb_true_r|reflexivity].
  - change (facc p [] || gamma D S [] = false). rewrite G0, orb_false_r.
    destruct (facc p []) eqn:F; [|reflexivity].
    apply (facc_mono p lenient [] (profile_le_lenient p)) in F. vm_compute in F. discriminate.
Qed.

(** The counterexample: [L] plus every input containing [Z].  It is
    realizable; its residual meets class 2 of [rd3], which contains the
    empty input, so no extended profile over [rd3] above it is. *)
Definition has_z (x : bytes) : bool := existsb (byte_eqb x5a) x.
Definition zlang (x : bytes) : bool := facc lenient x || has_z x.
Definition zpar : parser := realize zlang.

Lemma zlang_up : UpClosed zlang.
Proof.
  intros x y H. unfold zlang in *. apply orb_true_iff in H as [H|H].
  - rewrite (facc_up _ _ _ H). reflexivity.
  - unfold has_z in *. rewrite existsb_app, H. apply orb_true_r.
Qed.

Lemma zlang_nil : zlang [] = false. Proof. vm_compute. reflexivity. Qed.

Theorem optimal_not_realizable :
  WellFormedPlus zpar /\ Realizable (oracle_of zpar) /\
  forall E, ExtUp rd3 zpar E -> ~ Realizable (eacc rd3 E).
Proof.
  assert (Acc : forall x, acc (zpar x) = zlang x) by exact (realize_acc _ zlang_up).
  split; [exact (realize_wfp _ zlang_nil)|]. split.
  { exists zpar. split; [exact (realize_wfp _ zlang_nil)|]. intros x. reflexivity. }
  intros [p S] H R. apply realizable_necessary in R as [_ R0].
  apply ext_up_iff in H as [_ G].
  assert (Rz : residual zpar [x5a] = true) by (unfold residual; rewrite Acc; vm_compute; reflexivity).
  specialize (G _ Rz). unfold gamma in G. vm_compute in G.
  unfold eacc, gamma in R0. cbn in R0. vm_compute in R0. rewrite G in R0. destruct (facc p []); discriminate.
Qed.

(** ** BT04, BT05: structured acceptance *)

Definition SRel : Type := bytes -> request -> bytes -> bool -> Prop.

Definition rel_of (I : parser) : SRel := fun x r rest c => I x = OAccept r rest c.

Definition forget (R : SRel) (x : bytes) : Prop := exists r rest c, R x r rest c.

Theorem forget_rel_of I x : forget (rel_of I) x <-> acc (I x) = true.
Proof.
  unfold forget, rel_of. split.
  - intros (r & rest & c & H). rewrite H. reflexivity.
  - exact (acc_true (I x)).
Qed.

(** For [WellFormedPlus] parsers the language fixes the boundary
    ([PrefixSufficient.wellformed_plus_boundary]); it does not fix the
    request or the close decision ([boundary_not_reading],
    [boundary_not_close]). *)
Theorem same_lang_same_boundary I J x r1 s1 c1 r2 s2 c2 :
  WellFormedPlus I -> WellFormedPlus J -> (forall x, acc (I x) = acc (J x)) ->
  rel_of I x r1 s1 c1 -> rel_of J x r2 s2 c2 -> s1 = s2.
Proof. intros WI WJ E H1 H2. exact (wellformed_plus_boundary I J x r1 s1 c1 r2 s2 c2 WI WJ E H1 H2). Qed.

(** Without consumed-prefix sufficiency even the boundary is free. *)
Theorem same_lang_diff_boundary r0 :
  WellFormed (take1 r0) /\ WellFormed (take2 r0) /\ (forall x, acc (take1 r0 x) = acc (take2 r0 x)) /\
  rel_of (take1 r0) [x41; x41] r0 [x41] false /\ rel_of (take2 r0) [x41; x41] r0 [] false.
Proof.
  split; [exact (take1_wf r0)|]. split; [exact (take2_wf r0)|].
  split; [intros [|a [|b x]]; reflexivity|]. split; reflexivity.
Qed.

(** ** BT06: structured core and residual *)

Definition score (R : SRel) : SRel := fun x r rest c => R x r rest c /\ facc lenient x = true.
Definition sres (R : SRel) : SRel := fun x r rest c => R x r rest c /\ facc lenient x = false.

Theorem srel_decompose R x r rest c : R x r rest c <-> score R x r rest c \/ sres R x r rest c.
Proof.
  unfold score, sres. split; [intros H; destruct (facc lenient x); [left|right]; split; auto|].
  intros [[H _]|[H _]]; exact H.
Qed.

Theorem srel_disjoint R x r rest c r' rest' c' : score R x r rest c -> sres R x r' rest' c' -> False.
Proof. intros [_ A] [_ B]. congruence. Qed.

Theorem forget_score I x : forget (score (rel_of I)) x <-> core I x = true.
Proof.
  unfold forget, score, core. rewrite andb_true_iff, <- forget_rel_of. unfold forget. split.
  - intros (r & rest & c & H & L). split; [exists r, rest, c; exact H|exact L].
  - intros [(r & rest & c & H) L]. exists r, rest, c. split; assumption.
Qed.

Theorem forget_sres I x : forget (sres (rel_of I)) x <-> residual I x = true.
Proof.
  unfold forget, sres, residual. rewrite andb_true_iff, negb_true_iff, <- forget_rel_of. unfold forget. split.
  - intros (r & rest & c & H & L). split; [exists r, rest, c; exact H|exact L].
  - intros [(r & rest & c & H) L]. exists r, rest, c. split; assumption.
Qed.

(** ** BT07: streaming obligations on a structured semantics *)

Record SSem := mkSSem { sacc : SRel; srej : bytes -> nat -> Prop }.

Definition sem_of (I : parser) : SSem := mkSSem (rel_of I) (fun x s => I x = OReject s).

Definition swait (M : SSem) (x : bytes) : Prop :=
  (forall r rest c, ~ sacc M x r rest c) /\ forall s, ~ srej M x s.

Definition SSuffix (M : SSem) : Prop := forall x r rest c, sacc M x r rest c -> exists pre, x = pre ++ rest.
Definition SProgress (M : SSem) : Prop := forall x r rest c, sacc M x r rest c -> length rest < length x.
Definition SStable (M : SSem) : Prop :=
  (forall x y r rest c, sacc M x r rest c -> sacc M (x ++ y) r (rest ++ y) c) /\
  (forall x y s, srej M x s -> srej M (x ++ y) s).
Definition SCps (M : SSem) : Prop := forall x r rest c u, sacc M x r rest c -> x = u ++ rest -> sacc M u r [] c.
Definition SWellFormedPlus (M : SSem) : Prop := SSuffix M /\ SProgress M /\ SStable M /\ SCps M.

(** One answer per input: one accept result, or one reject status, not both. *)
Definition SFunctional (M : SSem) : Prop :=
  (forall x r rest c r' rest' c', sacc M x r rest c -> sacc M x r' rest' c' -> r = r' /\ rest = rest' /\ c = c') /\
  (forall x s s', srej M x s -> srej M x s' -> s = s') /\
  (forall x r rest c s, sacc M x r rest c -> srej M x s -> False).

Theorem sem_of_wfp I : WellFormedPlus I <-> SWellFormedPlus (sem_of I).
Proof. unfold WellFormedPlus, WellFormed, SWellFormedPlus. cbn. tauto. Qed.

Theorem swait_sem_of I x : swait (sem_of I) x <-> I x = ONeedMore.
Proof.
  unfold swait, sem_of, rel_of. cbn. split.
  - intros [A R]. destruct (I x) eqn:E; [exfalso; exact (A _ _ _ eq_refl)|exfalso; exact (R _ eq_refl)|reflexivity].
  - intros E. rewrite E. split; discriminate.
Qed.

Theorem sem_of_functional I : SFunctional (sem_of I).
Proof.
  unfold SFunctional, sem_of, rel_of. cbn. split; [|split].
  - intros x r rest c r' rest' c' H1 H2. rewrite H1 in H2. injection H2 as <- <- <-. auto.
  - intros x s s' H1 H2. rewrite H1 in H2. injection H2 as <-. reflexivity.
  - intros x r rest c s H1 H2. rewrite H1 in H2. discriminate.
Qed.

Definition SRealizable (M : SSem) : Prop :=
  exists I, WellFormedPlus I /\ (forall x r rest c, sacc M x r rest c <-> I x = OAccept r rest c) /\
    (forall x s, srej M x s <-> I x = OReject s).

Theorem srealizable_necessary M : SRealizable M -> SWellFormedPlus M /\ SFunctional M.
Proof.
  intros (I & W & A & R). apply sem_of_wfp in W. destruct (sem_of_functional I) as (F1 & F2 & F3).
  destruct W as (Su & Pr & [SA SR] & Cp). unfold sem_of, rel_of in *; cbn in *.
  split; [split; [|split; [|split; [split|]]]|split; [|split]].
  - intros x r rest c H. apply A in H. exact (Su _ _ _ _ H).
  - intros x r rest c H. apply A in H. exact (Pr _ _ _ _ H).
  - intros x y r rest c H. apply A. apply A in H. exact (SA _ _ _ _ _ H).
  - intros x y s H. apply R. apply R in H. exact (SR _ _ _ H).
  - intros x r rest c u H Hx. apply A. apply A in H. exact (Cp _ _ _ _ _ H Hx).
  - intros x r rest c r' rest' c' H1 H2. apply A in H1, H2. exact (F1 _ _ _ _ _ _ _ H1 H2).
  - intros x s s' H1 H2. apply R in H1, H2. exact (F2 _ _ _ H1 H2).
  - intros x r rest c s H1 H2. apply A in H1. apply R in H2. exact (F3 _ _ _ _ _ H1 H2).
Qed.

(** ** BT08: structured refinement *)

(** Same request and same rest; the implementation may close where the
    specification keeps the connection open, never the converse. *)
Definition SRefines (I : parser) (R : SRel) : Prop :=
  forall x r rest c, I x = OAccept r rest c -> exists c', R x r rest c' /\ (c' = true -> c = true).

(** The structured extension of [(p, G)]: v1 on [A(p)], a residual
    relation [Rr] on [G]. *)
Definition ext_srel (p : Profile) (G : bytes -> bool) (Rr : SRel) : SRel := fun x r rest c =>
  spec p x = OAccept r rest c \/ (G x = true /\ Rr x r rest c).

Theorem srefine_extup D I p S Rr : SRefines I (ext_srel p (gamma D S) Rr) -> ExtUp D I (p, S).
Proof.
  intros H x A. apply acc_true in A as (r & rest & c & E). destruct (H _ _ _ _ E) as (c' & [Sp|[G _]] & _).
  - left. cbn. unfold facc. rewrite Sp. reflexivity.
  - right. exact G.
Qed.

(** The converse fails: relabel the request of [spec lenient]. *)
Definition relabel (p : Profile) (r0 : request) : parser := fun x =>
  match spec p x with OAccept _ rest c => OAccept r0 rest c | o => o end.

Lemma relabel_wfp p r0 : WellFormedPlus (relabel p r0).
Proof.
  destruct (spec_wellformed_plus p) as [[Su [Pr [SA SR]]] Cp]. unfold relabel.
  split; [split; [|split; [|split]]|].
  - intros x r rest c E. destruct (spec p x) eqn:S; try discriminate. injection E as _ <- _. exact (Su _ _ _ _ S).
  - intros x r rest c E. destruct (spec p x) eqn:S; try discriminate. injection E as _ <- _. exact (Pr _ _ _ _ S).
  - intros x y r rest c E. destruct (spec p x) eqn:S; try discriminate. injection E as <- <- <-.
    rewrite (SA _ _ _ _ _ S). reflexivity.
  - intros x y s E. destruct (spec p x) eqn:S; try discriminate. injection E as <-. rewrite (SR _ _ _ S). reflexivity.
  - intros x r rest c u E Hx. destruct (spec p x) eqn:S; try discriminate. injection E as <- <- <-.
    rewrite (Cp _ _ _ _ _ S Hx). reflexivity.
Qed.

Lemma relabel_acc p r0 x : acc (relabel p r0 x) = facc p x.
Proof. unfold relabel, facc. destruct (spec p x); reflexivity. Qed.

Theorem extup_not_srefine D Rr :
  WellFormedPlus (relabel lenient req_b) /\ ExtUp D (relabel lenient req_b) (lenient, empty) /\
  ~ SRefines (relabel lenient req_b) (ext_srel lenient (gamma D empty) Rr).
Proof.
  split; [exact (relabel_wfp _ _)|]. split.
  { intros x A. left. rewrite relabel_acc in A. exact A. }
  intros H. destruct (relabel lenient req_b (probe_at 0)) as [r rest c| |] eqn:E;
    [|vm_compute in E; discriminate|vm_compute in E; discriminate].
  destruct (H _ _ _ _ E) as (c' & [Sp|[G _]] & _).
  - unfold relabel in E. rewrite Sp in E. injection E; intros; subst.
    vm_compute in Sp. discriminate.
  - unfold gamma, empty in G. rewrite andb_false_r in G. discriminate.
Qed.

(** ** BT09: conservative extension *)

Theorem ext_srel_empty D p Rr x r rest c : ext_srel p (gamma D empty) Rr x r rest c <-> spec p x = OAccept r rest c.
Proof.
  unfold ext_srel, gamma, empty. rewrite andb_false_r. split; [intros [H|[H _]]; [exact H|discriminate]|left; exact H].
Qed.

Theorem srefine_v1 D I p Rr : SRefines I (ext_srel p (gamma D empty) Rr) <-> SRefines I (rel_of (spec p)).
Proof.
  unfold SRefines, rel_of. split; intros H x r rest c E; destruct (H _ _ _ _ E) as (c' & Hs & Hc); exists c';
    (split; [|exact Hc]); [apply (ext_srel_empty D p Rr)|apply (ext_srel_empty D p Rr)]; exact Hs.
Qed.

Theorem srefine_v1_upper D I p Rr : SRefines I (ext_srel p (gamma D empty) Rr) -> Upper I p.
Proof.
  intros H. apply (proj1 (ext_up_v1 D I p)). exact (srefine_extup D I p empty Rr H).
Qed.

(** ** BT10: an independent instance *)

(** v1 plus the inputs that start with a NUL byte: those are read one byte
    long and the connection is closed.  [lenient] rejects the NUL byte at
    once, so the two parts never meet. *)
Definition zp : parser := fun x =>
  match x with b :: rest => if byte_eqb b x00 then OAccept req_b rest true else spec lenient x | [] => spec lenient [] end.

Lemma lenient_nul y : spec lenient (x00 :: y) = OReject 400.
Proof.
  assert (H : spec lenient [x00] = OReject 400) by (vm_compute; reflexivity).
  exact (proj2 (spec_stable lenient) [x00] y 400 H).
Qed.

Lemma facc_nul y : facc lenient (x00 :: y) = false.
Proof. unfold facc. rewrite lenient_nul. reflexivity. Qed.

Lemma spec_nil : spec lenient [] = ONeedMore. Proof. vm_compute. reflexivity. Qed.

Lemma zp_spec b x : byte_eqb b x00 = false -> zp (b :: x) = spec lenient (b :: x).
Proof. intros H. cbn. rewrite H. reflexivity. Qed.

Theorem zp_wfp : WellFormedPlus zp.
Proof.
  destruct (spec_wellformed_plus lenient) as [[Su [Pr [SA SR]]] Cp].
  split; [split; [|split]|].
  - intros [|b x] r rest c E; [vm_compute in E; discriminate|].
    cbn in E. destruct (byte_eqb b x00); [injection E as _ <- _; exists [b]; reflexivity|exact (Su _ _ _ _ E)].
  - intros [|b x] r rest c E; [vm_compute in E; discriminate|].
    cbn in E. destruct (byte_eqb b x00); [injection E as _ <- _; cbn; lia|exact (Pr _ _ _ _ E)].
  - split.
    + intros [|b x] y r rest c E; [vm_compute in E; discriminate|].
      cbn in E |- *. destruct (byte_eqb b x00); [injection E as <- <- <-; reflexivity|].
      exact (SA (b :: x) y _ _ _ E).
    + intros [|b x] y s E; [vm_compute in E; discriminate|].
      cbn in E |- *. destruct (byte_eqb b x00); [discriminate|]. exact (SR (b :: x) y _ E).
  - intros [|b x] r rest c u E Hx; [vm_compute in E; discriminate|].
    cbn in E. destruct (byte_eqb b x00) eqn:B.
    + injection E as <- <- <-. destruct u as [|a u]; [cbn in Hx; apply (f_equal (@length byte)) in Hx; cbn in Hx; lia|].
      injection Hx as <- Hx. destruct u; [|apply (f_equal (@length byte)) in Hx; cbn in Hx; rewrite length_app in Hx; lia].
      cbn. rewrite B. reflexivity.
    + pose proof (Cp _ _ _ _ _ E Hx) as C. destruct u as [|a u].
      * cbn in Hx. subst rest. pose proof (Pr _ _ _ _ E). lia.
      * injection Hx as <- _. rewrite (zp_spec _ _ B). exact C.
Qed.

Lemma zp_acc x : acc (zp x) = facc lenient x || match x with b :: _ => byte_eqb b x00 | [] => false end.
Proof.
  destruct x as [|b x]; [vm_compute; reflexivity|].
  change (acc (if byte_eqb b x00 then OAccept req_b x true else spec lenient (b :: x)) =
          facc lenient (b :: x) || byte_eqb b x00).
  destruct (byte_eqb b x00) eqn:B.
  - apply byte_eqb_eq in B. subst b. cbn [fst snd]. rewrite !facc_nul. reflexivity.
  - rewrite orb_false_r. reflexivity.
Qed.

(** Two classes, read off the first byte: NUL, and the rest. *)
Definition rc_nul (x : bytes) : nat := match x with b :: _ => if byte_eqb b x00 then 0 else 1 | [] => 1 end.
Lemma rc_nul_lt x : rc_nul x < 2.
Proof. unfold rc_nul. destruct x; [lia|]. destruct (byte_eqb _ _); lia. Qed.
Definition rd_nul : RDom := mkRD 2 rc_nul rc_nul_lt.

Lemma zp_residual x : residual zp x = rclass rd_nul 0 x.
Proof.
  unfold residual, rclass. rewrite zp_acc. destruct x as [|b x]; [vm_compute; reflexivity|].
  change (rc rd_nul (b :: x)) with (if byte_eqb b x00 then 0 else 1).
  destruct (byte_eqb b x00) eqn:B.
  - apply byte_eqb_eq in B. subst b. cbn [fst snd]. rewrite !facc_nul. reflexivity.
  - destruct (facc lenient (b :: x)); reflexivity.
Qed.

Lemma zp_alpha : IsAlpha rd_nul (residual zp) s0.
Proof.
  intros i. unfold s0. split.
  - intros E. apply Nat.eqb_eq in E. subst i. exists [x00]. rewrite zp_residual. split; vm_compute; reflexivity.
  - intros (x & Rx & C). rewrite zp_residual in Rx. destruct (Nat.eqb_spec i 0); [reflexivity|].
    pose proof (rclass_disjoint rd_nul 0 i x (fun e => n (eq_sym e))) as Dj. rewrite Rx, C in Dj. discriminate.
Qed.

Lemma zp_least : LeastUpper (core_parser zp) lenient.
Proof.
  split.
  - intros x A. rewrite core_parser_acc in A. unfold core in A. apply andb_true_iff in A as [_ A]. exact A.
  - intros p U x Fx. apply U. rewrite core_parser_acc. unfold core. rewrite zp_acc, Fx. reflexivity.
Qed.

Lemma zp_eacc x : eacc rd_nul (lenient, s0) x = acc (zp x).
Proof.
  rewrite zp_acc. unfold eacc, gamma, s0. cbn [fst snd].
  destruct x as [|b x]; [vm_compute; reflexivity|].
  change (rc rd_nul (b :: x)) with (if byte_eqb b x00 then 0 else 1).
  destruct (byte_eqb b x00) eqn:B.
  - apply byte_eqb_eq in B. subst b. cbn [fst snd]. rewrite !facc_nul. reflexivity.
  - destruct (facc lenient (b :: x)); reflexivity.
Qed.

Definition r_nul : SRel := fun x r rest c => x = x00 :: rest /\ r = req_b /\ c = true.

Theorem zp_srefines : SRefines zp (ext_srel lenient (gamma rd_nul s0) r_nul).
Proof.
  intros [|b x] r rest c E; [vm_compute in E; discriminate|]. exists c. split; [|intros H; exact H].
  change ((if byte_eqb b x00 then OAccept req_b x true else spec lenient (b :: x)) = OAccept r rest c) in E.
  destruct (byte_eqb b x00) eqn:B.
  - apply byte_eqb_eq in B. subst b. injection E as <- <- <-. right. split; [|split; [reflexivity|split; reflexivity]].
    unfold gamma. rewrite facc_nul. reflexivity.
  - left. exact E.
Qed.

Theorem stream_realize_matrix :
  (* BT03: the optimum over rd3 of a realizable parser is not realizable *)
  (WellFormedPlus zpar /\ forall E, ExtUp rd3 zpar E -> ~ Realizable (eacc rd3 E)) /\
  (* BT08: covering does not give structured refinement *)
  (WellFormedPlus (relabel lenient req_b) /\ ExtUp rd3 (relabel lenient req_b) (lenient, empty) /\
   ~ SRefines (relabel lenient req_b) (ext_srel lenient (gamma rd3 empty) r_nul)) /\
  (* BT10: the independent parser zp *)
  (WellFormedPlus zp /\
   (ExtUp rd_nul zp (lenient, s0) /\ forall E, ExtUp rd_nul zp E -> ext_le rd_nul (lenient, s0) E) /\
   Realizable (eacc rd_nul (lenient, s0)) /\ Informative rd_nul s0 /\
   SRefines zp (ext_srel lenient (gamma rd_nul s0) r_nul)).
Proof.
  destruct optimal_not_realizable as (W & _ & N). split; [split; assumption|].
  split; [exact (extup_not_srefine rd3 r_nul)|].
  split; [exact zp_wfp|]. split; [exact (optimal_extended rd_nul zp lenient s0 zp_least zp_alpha)|].
  split; [exists zp; split; [exact zp_wfp|intros x; symmetry; exact (zp_eacc x)]|].
  split; [exists 1, [x41]; split; [reflexivity|vm_compute; reflexivity]|].
  exact zp_srefines.
Qed.
