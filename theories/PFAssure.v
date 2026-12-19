(* PF51–PF59: one representation for assurance claims.

   PF-VI asks how a result, its scope, its evidence and its remaining
   assumptions are put into one object, so that what a final assurance
   statement depends on can be read off and checked.  Nothing here
   mentions HTTP or any implementation; AssureMatrix.v (PF60) maps
   docs/assurance.md onto these objects.

   - PF51 [Scope], [InScope], [Claim], [Holds], [Valid], [Coherent].
     A claim is a goal over objects in a three-part scope (inputs,
     configurations, semantic reading), with the ids of the assumptions
     it rests on.  Assumption ids are interpreted by [den : nat -> Prop]:
     the world decides which assumptions are true.
   - PF52 [Mode], [DState], [lookup], [Sound], [ext_used].  Evidence:
     an id is discharged Checked (a closed Rocq proof term), External
     (tests, review, a deployment confirmation: declared, not machine
     checked) or Derived (by another reported claim, carrying the
     External ids that claim used).
   - PF53 [Kind], [residual]; [reported_holds], [residual_holds],
     [residual_unsound].
   - PF54 [SubScope], [with_scope]; [narrow_holds], [widen_unsound],
     [NonVac], [vacuous_holds], [vacuous_false], [nonvac_witness].
   - PF55 [Depends], [derive_entry]; [derive_sound], [derive_residual],
     [derive_keeps_ext], [circular_unsound].
   - PF56 [chain]; [chain_valid], [chain_keeps_hyps],
     [chain_report_needs], [chain_residual], [drop_unsound];
     parallel [pconj].
   - PF57 [Vec], [vle], [level]; partial order, [vle_not_total], the
     three named incomparable pairs, [level_mono],
     [level_not_reflect], [no_faithful_level].
   - PF58 [closed_at]; [four_levels_holds], [level_separation],
     [axiom_closed_not_real].
   - PF59 [Ext]; [mono_residual], [mono_closed], [mono_report],
     [mono_external_kept], [add_hyp_loses], [widen_loses].
   - Report [Report], [report], [Final]; [report_full_sound],
     [report_full_sound_checked], [report_cond_exact],
     [report_open_iff], [certified_sound], [full_vacuous].

   Logical closure (no axiom used by a Rocq proof) is a property of a
   proof term, which no Rocq theorem can state about itself; here it is
   the [KLogic] kind of assumption, and the check that a theorem has none
   is done outside Rocq, by Print Assumptions in scripts/check-pf.sh. *)

From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.

(* ================================================================== *)
(* PF51. Assurance claims.                                              *)

(* Three scope components: which inputs, which configurations, and which
   semantic reading (observation) the goal is stated for. *)
Record Scope (X : Type) := mkScope {
  s_input : X -> Prop;
  s_config : X -> Prop;
  s_sem : X -> Prop
}.

Arguments mkScope {X} _ _ _.
Arguments s_input {X} _ _.
Arguments s_config {X} _ _.
Arguments s_sem {X} _ _.

Definition InScope {X} (s : Scope X) (x : X) : Prop :=
  s_input s x /\ s_config s x /\ s_sem s x.

Definition full_scope (X : Type) : Scope X :=
  mkScope (fun _ => True) (fun _ => True) (fun _ => True).

(* PF51: a claim.  [cid] names its conclusion, so that other claims can
   list it as an assumption (PF55, PF56). *)
Record Claim := mkClaim {
  cobj : Type;
  cscope : Scope cobj;
  goal : cobj -> Prop;
  hyps : list nat;
  cid : nat
}.

Definition Holds (c : Claim) : Prop :=
  forall x, InScope (cscope c) x -> goal c x.

(* Interpretation of assumption ids in a world. *)
Definition Den := nat -> Prop.

Definition HypsHold (den : Den) (hs : list nat) : Prop :=
  forall h, In h hs -> den h.

(* What a proof of the claim establishes: the assumptions imply the goal. *)
Definition Valid (den : Den) (c : Claim) : Prop :=
  HypsHold den (hyps c) -> Holds c.

(* The id of the conclusion means the conclusion. *)
Definition Coherent (den : Den) (c : Claim) : Prop :=
  den (cid c) <-> Holds c.

Theorem valid_closed den c : hyps c = [] -> Valid den c -> Holds c.
Proof. intros E H. apply H. rewrite E. intros h []. Qed.

(* ================================================================== *)
(* PF52. Evidence.                                                      *)

Inductive Mode :=
| Checked                     (* a closed Rocq proof term *)
| External                    (* tests, review, deployment confirmation *)
| Derived (ext : list nat).   (* another claim's conclusion; its External ids *)

Definition DState := list (nat * Mode).

(* The first entry for an id is its mode. *)
Fixpoint lookup (d : DState) (h : nat) : option Mode :=
  match d with
  | [] => None
  | (k, m) :: d' => if Nat.eqb k h then Some m else lookup d' h
  end.

Definition Disch (d : DState) (h : nat) : Prop := lookup d h <> None.

Definition disb (d : DState) (h : nat) : bool :=
  match lookup d h with Some _ => true | None => false end.

Lemma disb_spec d h : disb d h = true <-> Disch d h.
Proof. unfold disb, Disch. destruct (lookup d h); split; congruence. Qed.

(* A discharge state is sound in a world when every discharged id is
   true there, whatever its mode. *)
Definition Sound (den : Den) (d : DState) : Prop :=
  forall h, Disch d h -> den h.

(* The part a Rocq kernel checks, the part that is trusted, and the part
   that rests on other claims. *)
Definition CheckedOK (den : Den) (d : DState) : Prop :=
  forall h, lookup d h = Some Checked -> den h.
Definition ExternalOK (den : Den) (d : DState) : Prop :=
  forall h, lookup d h = Some External -> den h.
Definition DerivedOK (den : Den) (d : DState) : Prop :=
  forall h l, lookup d h = Some (Derived l) -> den h.

Theorem sound_split den d :
  Sound den d <-> CheckedOK den d /\ ExternalOK den d /\ DerivedOK den d.
Proof.
  unfold Sound, Disch, CheckedOK, ExternalOK, DerivedOK. split.
  - intros H. repeat split; intros; apply H; congruence.
  - intros (Hc & He & Hd) h Hh. destruct (lookup d h) as [[| |l]|] eqn:E.
    + apply Hc, E.
    + apply He, E.
    + apply (Hd h l), E.
    + congruence.
Qed.

(* External ids an entry stands on. *)
Definition ext_of (h : nat) (m : Mode) : list nat :=
  match m with Checked => [] | External => [h] | Derived l => l end.

(* External ids used by a list of assumptions. *)
Definition ext_used (d : DState) (hs : list nat) : list nat :=
  flat_map (fun h => match lookup d h with Some m => ext_of h m | None => [] end) hs.

Theorem ext_used_spec d hs e :
  In e (ext_used d hs) <->
  exists h, In h hs /\
    ((lookup d h = Some External /\ e = h) \/
     exists l, lookup d h = Some (Derived l) /\ In e l).
Proof.
  unfold ext_used. rewrite in_flat_map. split.
  - intros (h & Hh & He). exists h. split; [exact Hh|].
    destruct (lookup d h) as [[| |l]|]; simpl in He; try contradiction.
    + left. destruct He as [<-|[]]. auto.
    + right. exists l. auto.
  - intros (h & Hh & [[E ->]|(l & E & Hl)]); exists h; split; auto; rewrite E; simpl; auto.
Qed.

(* PF52: an External discharge of an assumption of the claim is never
   dropped from what the claim reports. *)
Theorem external_not_dropped d hs h :
  In h hs -> lookup d h = Some External -> In h (ext_used d hs).
Proof. intros Hh E. apply ext_used_spec. exists h. auto. Qed.

Lemma ext_used_in d hs h m :
  In h hs -> lookup d h = Some m -> incl (ext_of h m) (ext_used d hs).
Proof.
  intros Hh E e He. unfold ext_used. apply in_flat_map. exists h. rewrite E. auto.
Qed.

(* ================================================================== *)
(* PF53. Assumption kinds and residual obligations.                     *)

Inductive Kind :=
| KLogic     (* an axiom of the logic used by the proof *)
| KPremise   (* an explicit premise of the theorem *)
| KRefine    (* model and implementation agree *)
| KEnv.      (* the deployment environment is as assumed *)

Definition kind_eqb (a b : Kind) : bool :=
  match a, b with
  | KLogic, KLogic | KPremise, KPremise | KRefine, KRefine | KEnv, KEnv => true
  | _, _ => false
  end.

Lemma kind_eqb_spec a b : kind_eqb a b = true <-> a = b.
Proof. destruct a, b; simpl; split; congruence. Qed.

Definition Kinds := nat -> Kind.

(* Assumptions not discharged. *)
Definition residual (d : DState) (hs : list nat) : list nat :=
  filter (fun h => negb (disb d h)) hs.

Theorem residual_spec d hs h : In h (residual d hs) <-> In h hs /\ ~ Disch d h.
Proof.
  unfold residual. rewrite filter_In, <- disb_spec.
  destruct (disb d h); simpl; intuition congruence.
Qed.

Theorem residual_nil_iff d hs : residual d hs = [] <-> forall h, In h hs -> Disch d h.
Proof.
  split.
  - intros E h Hh. destruct (disb d h) eqn:B; [apply disb_spec, B|].
    assert (In h (residual d hs)) as Hr.
    { apply residual_spec. split; [exact Hh|]. rewrite <- disb_spec. congruence. }
    rewrite E in Hr. destruct Hr.
  - intros H. destruct (residual d hs) as [|h r] eqn:E; [reflexivity|].
    exfalso. assert (In h (residual d hs)) as Hr by (rewrite E; left; reflexivity).
    apply residual_spec in Hr. destruct Hr as [Hh Hn]. exact (Hn (H h Hh)).
Qed.

(* PF53: what is left to assume is exactly the residual. *)
Theorem residual_holds den c d :
  Valid den c -> Sound den d -> HypsHold den (residual d (hyps c)) -> Holds c.
Proof.
  intros Hv Hs Hr. apply Hv. intros h Hh.
  destruct (disb d h) eqn:B; [apply Hs, disb_spec, B|].
  apply Hr, residual_spec. split; [exact Hh|]. rewrite <- disb_spec. congruence.
Qed.

(* PF53: reporting with an empty residual is sound. *)
Theorem reported_holds den c d :
  Valid den c -> Sound den d -> residual d (hyps c) = [] -> Holds c.
Proof.
  intros Hv Hs E. apply (residual_holds den c d Hv Hs). rewrite E. intros h [].
Qed.

(* PF53: reporting with a residual left is unsound: a valid claim, a
   sound discharge state, a false residual assumption, a false goal. *)
Theorem residual_unsound :
  exists den c d,
    Valid den c /\ Sound den d /\ residual d (hyps c) = [2] /\ ~ den 2 /\ ~ Holds c.
Proof.
  set (den := fun h : nat => h <> 2).
  set (c := mkClaim unit (full_scope unit) (fun _ => False) [1; 2] 9).
  exists den, c, [(1, Checked)]. repeat split.
  - intros H. exfalso. exact (H 2 (or_intror (or_introl eq_refl)) eq_refl).
  - intros h Hd. unfold Disch in Hd. unfold den. intros ->. simpl in Hd. congruence.
  - unfold den. intros H. exact (H eq_refl).
  - intros H. exact (H tt (conj Logic.I (conj Logic.I Logic.I))).
Qed.

(* ================================================================== *)
(* PF54. Scope.                                                         *)

Definition SubScope {X} (s' s : Scope X) : Prop :=
  (forall x, s_input s' x -> s_input s x) /\
  (forall x, s_config s' x -> s_config s x) /\
  (forall x, s_sem s' x -> s_sem s x).

Definition with_scope (c : Claim) (s : Scope (cobj c)) : Claim :=
  mkClaim (cobj c) s (goal c) (hyps c) (cid c).

(* PF54: narrowing any component of the scope keeps the claim. *)
Theorem narrow_holds c (s : Scope (cobj c)) :
  SubScope s (cscope c) -> Holds c -> Holds (with_scope c s).
Proof.
  intros (Hi & Hc & Hs) H x (Xi & Xc & Xs). apply H. repeat split; auto.
Qed.

Theorem narrow_valid den c (s : Scope (cobj c)) :
  SubScope s (cscope c) -> Valid den c -> Valid den (with_scope c s).
Proof. intros Hs H Hh. apply narrow_holds; [exact Hs|]. apply H, Hh. Qed.

Corollary narrow_input c (P : cobj c -> Prop) :
  (forall x, P x -> s_input (cscope c) x) -> Holds c ->
  Holds (with_scope c (mkScope P (s_config (cscope c)) (s_sem (cscope c)))).
Proof. intros H. apply narrow_holds. repeat split; auto. Qed.

Corollary narrow_config c (P : cobj c -> Prop) :
  (forall x, P x -> s_config (cscope c) x) -> Holds c ->
  Holds (with_scope c (mkScope (s_input (cscope c)) P (s_sem (cscope c)))).
Proof. intros H. apply narrow_holds. repeat split; auto. Qed.

Corollary narrow_sem c (P : cobj c -> Prop) :
  (forall x, P x -> s_sem (cscope c) x) -> Holds c ->
  Holds (with_scope c (mkScope (s_input (cscope c)) (s_config (cscope c)) P)).
Proof. intros H. apply narrow_holds. repeat split; auto. Qed.

(* PF54: widening is not sound. *)
Theorem widen_unsound :
  exists c (s : Scope (cobj c)),
    SubScope (cscope c) s /\ Holds c /\ ~ Holds (with_scope c s).
Proof.
  exists (mkClaim nat (mkScope (fun x => x = 0) (fun _ => True) (fun _ => True))
                  (fun x => x = 0) [] 0).
  exists (full_scope nat). repeat split; auto.
  - intros x (Hx & _). exact Hx.
  - intros H. specialize (H 1 (conj Logic.I (conj Logic.I Logic.I))). discriminate.
Qed.

Definition NonVac (c : Claim) : Prop := exists x, InScope (cscope c) x.

(* PF54: with an empty scope every goal holds, False included. *)
Theorem vacuous_holds c : ~ NonVac c -> Holds c.
Proof. intros H x Hx. exfalso. apply H. exists x. exact Hx. Qed.

Theorem vacuous_false :
  exists c, (forall x, ~ goal c x) /\ ~ NonVac c /\ Holds c.
Proof.
  exists (mkClaim unit (mkScope (fun _ => False) (fun _ => True) (fun _ => True))
                  (fun _ => False) [] 0).
  repeat split.
  - intros x H. exact H.
  - intros (x & Hx & _). exact Hx.
  - intros x (Hx & _). exact Hx.
Qed.

(* PF54: with a witness in scope, the claim says something. *)
Theorem nonvac_witness c : NonVac c -> Holds c -> exists x, InScope (cscope c) x /\ goal c x.
Proof. intros (x & Hx) H. exists x. auto. Qed.

(* ================================================================== *)
(* PF55. Evidence dependency.                                           *)

Definition Depends (c c' : Claim) : Prop := In (cid c') (hyps c).

(* Discharge the conclusion of c', reported under d', carrying the
   External ids c' used. *)
Definition derive_entry (d' : DState) (c' : Claim) : nat * Mode :=
  (cid c', Derived (ext_used d' (hyps c'))).

Theorem derive_sound den d d' c' :
  Valid den c' -> Coherent den c' -> Sound den d' -> residual d' (hyps c') = [] ->
  Sound den d -> Sound den (derive_entry d' c' :: d).
Proof.
  intros Hv Hc Hs' E Hs h Hh. unfold Disch in Hh. simpl in Hh. revert Hh.
  destruct (Nat.eqb_spec (cid c') h) as [<-|_]; intros Hh.
  - apply Hc. apply (reported_holds den c' d'); assumption.
  - apply Hs. exact Hh.
Qed.

Lemma disb_cons k m d h : disb ((k, m) :: d) h = Nat.eqb h k || disb d h.
Proof. unfold disb. simpl. rewrite Nat.eqb_sym. destruct (Nat.eqb h k); reflexivity. Qed.

Theorem derive_residual k m d hs :
  residual ((k, m) :: d) hs = filter (fun h => negb (Nat.eqb h k)) (residual d hs).
Proof.
  unfold residual. induction hs as [|h hs IH]; [reflexivity|]. simpl.
  rewrite IH, disb_cons. destruct (Nat.eqb h k) eqn:E1, (disb d h) eqn:E2; simpl;
    rewrite ?E1; reflexivity.
Qed.

(* PF55: c's residual loses exactly the id of c'. *)
Corollary derive_discharges d d' c c' :
  ~ In (cid c') (residual (derive_entry d' c' :: d) (hyps c)).
Proof.
  unfold derive_entry. rewrite derive_residual, filter_In, Nat.eqb_refl. intros [_ H]. discriminate.
Qed.

(* PF55: the External ids c' used reappear in c's report. *)
Theorem derive_keeps_ext d d' c c' :
  Depends c c' -> incl (ext_used d' (hyps c')) (ext_used (derive_entry d' c' :: d) (hyps c)).
Proof.
  intros Hd. apply (ext_used_in _ _ (cid c') (Derived (ext_used d' (hyps c')))); [exact Hd|].
  simpl. rewrite Nat.eqb_refl. reflexivity.
Qed.

(* PF55: circular support.  [p] ⇒ q and [q] ⇒ p, both valid and
   coherent, each discharged by the other, residuals empty, and neither
   holds: the discharge state is not sound, and nothing inside the cycle
   shows it. *)
Theorem circular_unsound :
  exists den c1 c2 d,
    Valid den c1 /\ Valid den c2 /\ Coherent den c1 /\ Coherent den c2 /\
    Depends c1 c2 /\ Depends c2 c1 /\
    residual d (hyps c1) = [] /\ residual d (hyps c2) = [] /\
    ~ den 0 /\ ~ den 1 /\ ~ Holds c1 /\ ~ Holds c2 /\ ~ Sound den d.
Proof.
  set (den := fun _ : nat => False).
  set (c1 := mkClaim unit (full_scope unit) (fun _ => False) [0] 1).
  set (c2 := mkClaim unit (full_scope unit) (fun _ => False) [1] 0).
  assert (NH : forall c : Claim, cobj c = unit -> True) by auto.
  assert (H1 : ~ Holds c1) by (intros H; exact (H tt (conj Logic.I (conj Logic.I Logic.I)))).
  assert (H2 : ~ Holds c2) by (intros H; exact (H tt (conj Logic.I (conj Logic.I Logic.I)))).
  exists den, c1, c2, [(1, Derived []); (0, Derived [])].
  repeat split; try (intros H; contradiction); try reflexivity.
  - intros H. exfalso. exact (H 0 (or_introl eq_refl)).
  - intros H. exfalso. exact (H 1 (or_introl eq_refl)).
  - simpl. left. reflexivity.
  - simpl. left. reflexivity.
  - intros H. apply (H 0). unfold Disch. simpl. discriminate.
Qed.

(* ================================================================== *)
(* PF56. Composition.                                                   *)

(* Cut: c1 : A ⇒ P with P = cid c1, c2 : B ∧ P ⇒ Q.  The composite is
   (A ++ (B minus P)) ⇒ Q. *)
Definition chain (c1 c2 : Claim) : Claim :=
  mkClaim (cobj c2) (cscope c2) (goal c2)
          (hyps c1 ++ remove Nat.eq_dec (cid c1) (hyps c2)) (cid c2).

Theorem chain_valid den c1 c2 :
  Valid den c1 -> Coherent den c1 -> Valid den c2 -> Valid den (chain c1 c2).
Proof.
  intros H1 Hc H2 Hh. apply H2. intros h Hin.
  destruct (Nat.eq_dec h (cid c1)) as [->|Hn].
  - apply Hc, H1. intros h' Hh'. apply Hh. simpl. apply in_or_app. left. exact Hh'.
  - apply Hh. simpl. apply in_or_app. right. apply in_in_remove; assumption.
Qed.

Theorem chain_hyps_iff c1 c2 h :
  In h (hyps (chain c1 c2)) <-> In h (hyps c1) \/ (In h (hyps c2) /\ h <> cid c1).
Proof.
  simpl. rewrite in_app_iff. split.
  - intros [H|H]; [left; exact H|right; apply in_remove in H; exact H].
  - intros [H|[H Hn]]; [left; exact H|right; apply in_in_remove; assumption].
Qed.

(* PF56: nothing is silently dropped. *)
Theorem chain_keeps_hyps c1 c2 :
  (forall h, In h (hyps c1) -> In h (hyps (chain c1 c2))) /\
  (forall h, In h (hyps c2) -> h <> cid c1 -> In h (hyps (chain c1 c2))).
Proof.
  split; intros h; rewrite chain_hyps_iff; auto.
Qed.

(* PF56: the composite is reported only once both A and B are discharged. *)
Theorem chain_report_needs d c1 c2 :
  residual d (hyps (chain c1 c2)) = [] ->
  (forall h, In h (hyps c1) -> Disch d h) /\
  (forall h, In h (hyps c2) -> h <> cid c1 -> Disch d h).
Proof.
  rewrite residual_nil_iff. intros H. destruct (chain_keeps_hyps c1 c2) as [K1 K2].
  split; intros; apply H; auto.
Qed.

Lemma filter_remove (f : nat -> bool) x l :
  filter f (remove Nat.eq_dec x l) = remove Nat.eq_dec x (filter f l).
Proof.
  induction l as [|y l IH]; [reflexivity|]. simpl.
  destruct (Nat.eq_dec x y) as [->|Hn].
  - destruct (f y); simpl; [destruct (Nat.eq_dec y y); [|congruence]|]; exact IH.
  - simpl. destruct (f y); simpl; [destruct (Nat.eq_dec x y); [congruence|]|]; rewrite IH; reflexivity.
Qed.

Theorem chain_residual d c1 c2 :
  residual d (hyps (chain c1 c2)) =
  residual d (hyps c1) ++ remove Nat.eq_dec (cid c1) (residual d (hyps c2)).
Proof. unfold residual. simpl. rewrite filter_app, filter_remove. reflexivity. Qed.

(* Dropping A: keep c2 but forget its P. *)
Definition drop (c1 c2 : Claim) : Claim :=
  mkClaim (cobj c2) (cscope c2) (goal c2) (remove Nat.eq_dec (cid c1) (hyps c2)) (cid c2).

(* PF56: A ⇒ P and B ∧ P ⇒ Q valid and coherent, B true, A false, Q
   false: B ⇒ Q is not valid, so dropping A is unsound. *)
Theorem drop_unsound :
  exists den c1 c2,
    Valid den c1 /\ Coherent den c1 /\ Valid den c2 /\ Coherent den c2 /\
    hyps c1 = [0] /\ hyps c2 = [1; 2] /\ cid c1 = 2 /\ cid c2 = 3 /\
    den 1 /\ ~ den 0 /\ ~ den 3 /\ ~ Holds c2 /\
    Valid den (chain c1 c2) /\ ~ Valid den (drop c1 c2).
Proof.
  set (den := fun h : nat => h = 1).
  set (c1 := mkClaim unit (full_scope unit) (fun _ => False) [0] 2).
  set (c2 := mkClaim unit (full_scope unit) (fun _ => False) [1; 2] 3).
  assert (N1 : ~ Holds c1) by (intros H; exact (H tt (conj Logic.I (conj Logic.I Logic.I)))).
  assert (N2 : ~ Holds c2) by (intros H; exact (H tt (conj Logic.I (conj Logic.I Logic.I)))).
  assert (V1 : Valid den c1) by (intros H; specialize (H 0 (or_introl eq_refl)); discriminate).
  assert (C1 : Coherent den c1) by (split; [discriminate|intros H; contradiction]).
  assert (V2 : Valid den c2) by (intros H; specialize (H 2 (or_intror (or_introl eq_refl))); discriminate).
  exists den, c1, c2. repeat split; auto; try discriminate; try (intros H; contradiction).
  - apply chain_valid; assumption.
  - intros H. apply N2. apply H. intros h Hh. simpl in Hh.
    destruct Hh as [<-|[]]. reflexivity.
Qed.

(* Parallel composition: both goals, on a pair of objects. *)
Definition pconj (c1 c2 : Claim) (k : nat) : Claim :=
  mkClaim (cobj c1 * cobj c2)
    (mkScope (fun p => s_input (cscope c1) (fst p) /\ s_input (cscope c2) (snd p))
             (fun p => s_config (cscope c1) (fst p) /\ s_config (cscope c2) (snd p))
             (fun p => s_sem (cscope c1) (fst p) /\ s_sem (cscope c2) (snd p)))
    (fun p => goal c1 (fst p) /\ goal c2 (snd p)) (hyps c1 ++ hyps c2) k.

Theorem pconj_holds c1 c2 k : Holds c1 -> Holds c2 -> Holds (pconj c1 c2 k).
Proof.
  intros H1 H2 [x y] ((A1 & A2) & (B1 & B2) & (C1 & C2)). simpl in *.
  split; [apply H1|apply H2]; repeat split; assumption.
Qed.

Theorem pconj_valid den c1 c2 k : Valid den c1 -> Valid den c2 -> Valid den (pconj c1 c2 k).
Proof.
  intros H1 H2 Hh. apply pconj_holds; [apply H1|apply H2]; intros h Hin; apply Hh;
    simpl; apply in_or_app; auto.
Qed.

Theorem pconj_hyps c1 c2 k h : In h (hyps (pconj c1 c2 k)) <-> In h (hyps c1) \/ In h (hyps c2).
Proof. simpl. apply in_app_iff. Qed.

Theorem pconj_residual d c1 c2 k :
  residual d (hyps (pconj c1 c2 k)) = residual d (hyps c1) ++ residual d (hyps c2).
Proof. unfold residual. simpl. apply filter_app. Qed.

(* The conjunction gives back a component only if the other one is
   non-vacuous. *)
Theorem pconj_holds_l c1 c2 k : NonVac c2 -> Holds (pconj c1 c2 k) -> Holds c1.
Proof.
  intros (y & Y1 & Y2 & Y3) H x (X1 & X2 & X3).
  exact (proj1 (H (x, y) (conj (conj X1 Y1) (conj (conj X2 Y2) (conj X3 Y3))))).
Qed.

(* ================================================================== *)
(* PF57. Evidence vectors and their order.                              *)

(* One score per evidence dimension. *)
Definition Vec := list nat.

Definition vle (a b : Vec) : Prop := Forall2 le a b.

Fixpoint vleb (a b : Vec) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => Nat.leb x y && vleb a' b'
  | _, _ => false
  end.

Lemma vleb_spec a b : vleb a b = true <-> vle a b.
Proof.
  unfold vle. revert b. induction a as [|x a IH]; intros [|y b]; simpl.
  - split; auto.
  - split; [discriminate|intros H; inversion H].
  - split; [discriminate|intros H; inversion H].
  - rewrite andb_true_iff, Nat.leb_le, IH. split.
    + intros [H1 H2]. constructor; assumption.
    + intros H. inversion H. auto.
Qed.

Theorem vle_refl a : vle a a.
Proof. induction a; constructor; auto. Qed.

Theorem vle_trans a b c : vle a b -> vle b c -> vle a c.
Proof.
  unfold vle. revert b c. induction a as [|x a IH]; intros b c Hab Hbc;
    inversion Hab; subst; inversion Hbc; subst; constructor; [lia|eapply IH; eauto].
Qed.

Theorem vle_antisym a b : vle a b -> vle b a -> a = b.
Proof.
  unfold vle. revert b. induction a as [|x a IH]; intros b Hab Hba;
    inversion Hab; subst; inversion Hba; subst; [reflexivity|].
  f_equal; [lia|auto].
Qed.

Definition Incomparable (a b : Vec) : Prop := ~ vle a b /\ ~ vle b a.

Lemma incomparable_b a b : vleb a b = false -> vleb b a = false -> Incomparable a b.
Proof.
  intros H1 H2. split; intros H; apply vleb_spec in H; congruence.
Qed.

Theorem vle_not_total : ~ (forall a b, vle a b \/ vle b a).
Proof.
  intros H. destruct (incomparable_b [1; 0] [0; 1] eq_refl eq_refl) as [A B].
  destruct (H [1; 0] [0; 1]); auto.
Qed.

(* Three dimensions: rigor (how strong the reasoning is), breadth (how
   much of the input range it covers), independence (how directly it
   touches the real artefact, independently of the model).  0–4. *)

(* (a) a machine proof over a finite input range, and observation of the
   real program over a wider range. *)
Definition ev_finite_proof : Vec := [4; 1; 1].
Definition ev_wide_observation : Vec := [1; 3; 2].
Theorem finite_proof_vs_observation : Incomparable ev_finite_proof ev_wide_observation.
Proof. apply incomparable_b; reflexivity. Qed.

(* (b) a universal proof about a function model, and finite tests of the
   real program. *)
Definition ev_universal_model : Vec := [4; 4; 1].
Definition ev_real_tests : Vec := [2; 1; 3].
Theorem model_proof_vs_tests : Incomparable ev_universal_model ev_real_tests.
Proof. apply incomparable_b; reflexivity. Qed.

(* (c) a proof that the model refines the source, and an independent
   confirmation of the deployed configuration. *)
Definition ev_source_refinement : Vec := [4; 3; 0].
Definition ev_deploy_confirmation : Vec := [1; 1; 3].
Theorem refinement_vs_deployment : Incomparable ev_source_refinement ev_deploy_confirmation.
Proof. apply incomparable_b; reflexivity. Qed.

(* The engineering level: the lowest score. *)
Definition level (a : Vec) : nat :=
  match a with [] => 0 | x :: r => fold_left Nat.min r x end.

Lemma fold_min_mono r r' x y :
  Forall2 le r r' -> x <= y -> fold_left Nat.min r x <= fold_left Nat.min r' y.
Proof.
  intros H. revert x y. induction H as [|u v r r' Huv _ IH]; intros x y Hxy; simpl; [exact Hxy|].
  apply IH. lia.
Qed.

Theorem level_mono a b : vle a b -> level a <= level b.
Proof.
  intros H. destruct H as [|x y r r' Hxy Hr]; simpl; [lia|]. apply fold_min_mono; assumption.
Qed.

Lemma fold_min_init r x : fold_left Nat.min r x <= x.
Proof.
  revert x. induction r as [|u r IH]; intros x; simpl; [lia|]. specialize (IH (Nat.min x u)). lia.
Qed.

Lemma fold_min_in r x y : In y r -> fold_left Nat.min r x <= y.
Proof.
  revert x. induction r as [|u r IH]; intros x Hy; simpl; [destruct Hy|].
  destruct Hy as [<-|Hy]; [|apply IH, Hy].
  pose proof (fold_min_init r (Nat.min x u)). lia.
Qed.

(* "Take the lowest": the level is below every score. *)
Theorem level_lower a x : In x a -> level a <= x.
Proof.
  destruct a as [|u r]; simpl; [intros []|].
  intros [<-|H]; [apply fold_min_init|apply fold_min_in, H].
Qed.

Theorem level_not_reflect : exists a b, level a <= level b /\ ~ vle a b.
Proof.
  exists [0; 5], [1; 1]. split; [simpl; lia|].
  intros H. apply vleb_spec in H. discriminate.
Qed.

(* PF57: no number is faithful to the evidence order, on vectors of any
   fixed length of at least two. *)
Theorem no_faithful_level n :
  2 <= n ->
  ~ exists f : Vec -> nat,
      forall a b, length a = n -> length b = n -> (vle a b <-> f a <= f b).
Proof.
  intros Hn (f & Hf). destruct n as [|[|m]]; [lia|lia|].
  set (a := 1 :: 0 :: repeat 0 m). set (b := 0 :: 1 :: repeat 0 m).
  assert (La : length a = S (S m)) by (simpl; rewrite repeat_length; reflexivity).
  assert (Lb : length b = S (S m)) by (simpl; rewrite repeat_length; reflexivity).
  destruct (Nat.le_ge_cases (f a) (f b)) as [H|H].
  - apply (Hf a b La Lb) in H. inversion H. lia.
  - apply (Hf b a Lb La) in H. inversion H. subst. inversion H5. lia.
Qed.

(* ================================================================== *)
(* PF58. Trusted base: four closure levels.                             *)

(* Every assumption of kind k is discharged. *)
Definition closed_at (kind : Kinds) (d : DState) (hs : list nat) (k : Kind) : Prop :=
  forall h, In h hs -> kind h = k -> Disch d h.

Definition closedb (kind : Kinds) (d : DState) (hs : list nat) (k : Kind) : bool :=
  forallb (fun h => negb (kind_eqb (kind h) k) || disb d h) hs.

Lemma closedb_spec kind d hs k : closedb kind d hs k = true <-> closed_at kind d hs k.
Proof.
  unfold closedb, closed_at. rewrite forallb_forall. split.
  - intros H h Hh Hk. specialize (H h Hh). rewrite orb_true_iff, disb_spec in H.
    destruct H as [H|H]; [|exact H].
    rewrite Hk in H. destruct k; discriminate.
  - intros H h Hh. rewrite orb_true_iff, disb_spec.
    destruct (kind_eqb (kind h) k) eqn:E; [right; apply H; [exact Hh|apply kind_eqb_spec, E]|left; reflexivity].
Qed.

(* (1) logical closure, (2) explicit premises, (3) refinement, (4) environment. *)
Definition LogicClosed kind d hs := closed_at kind d hs KLogic.
Definition PremiseClosed kind d hs := closed_at kind d hs KPremise.
Definition RefineClosed kind d hs := closed_at kind d hs KRefine.
Definition EnvClosed kind d hs := closed_at kind d hs KEnv.

Theorem closed_all_residual kind d hs :
  (forall k, closed_at kind d hs k) <-> residual d hs = [].
Proof.
  rewrite residual_nil_iff. split.
  - intros H h Hh. exact (H (kind h) h Hh eq_refl).
  - intros H k h Hh _. apply H, Hh.
Qed.

Theorem four_levels_holds kind den c d :
  Valid den c -> Sound den d ->
  LogicClosed kind d (hyps c) -> PremiseClosed kind d (hyps c) ->
  RefineClosed kind d (hyps c) -> EnvClosed kind d (hyps c) -> Holds c.
Proof.
  intros Hv Hs H1 H2 H3 H4. apply (reported_holds den c d Hv Hs).
  apply (closed_all_residual kind). intros []; assumption.
Qed.

(* The separating instance for level k: four assumptions, one of each
   kind; all but the one of kind k are discharged; that one is false. *)
Definition sep_kind : Kinds := fun h => nth h [KLogic; KPremise; KRefine; KEnv] KEnv.
Definition sep_ix (k : Kind) : nat :=
  match k with KLogic => 0 | KPremise => 1 | KRefine => 2 | KEnv => 3 end.
Definition sep_claim : Claim := mkClaim unit (full_scope unit) (fun _ => False) [0; 1; 2; 3] 4.
Definition sep_state (k : Kind) : DState :=
  map (fun h => (h, Checked)) (filter (fun h => negb (Nat.eqb h (sep_ix k))) [0; 1; 2; 3]).

(* PF58: no closure level implies another. *)
Theorem level_separation k :
  exists kind den c d,
    Valid den c /\ Sound den d /\ ~ closed_at kind d (hyps c) k /\
    (forall k', k' <> k -> closed_at kind d (hyps c) k') /\ ~ Holds c.
Proof.
  exists sep_kind, (fun h => h <> sep_ix k), sep_claim, (sep_state k).
  assert (NH : ~ Holds sep_claim) by (intros H; exact (H tt (conj Logic.I (conj Logic.I Logic.I)))).
  repeat split; auto.
  - intros H. exfalso. apply (H (sep_ix k)); [|reflexivity]. destruct k; simpl; auto 5.
  - intros h Hd. unfold Disch in Hd. intros ->. destruct k; simpl in Hd; congruence.
  - rewrite <- closedb_spec. destruct k; vm_compute; discriminate.
  - intros k' Hk. rewrite <- closedb_spec. destruct k, k'; try congruence; reflexivity.
Qed.

(* PF58: a proof with no logical assumption left says nothing about the
   real system while a refinement assumption is open. *)
Theorem axiom_closed_not_real :
  exists kind den c d,
    Valid den c /\ Sound den d /\ LogicClosed kind d (hyps c) /\ ~ Holds c.
Proof.
  destruct (level_separation KRefine) as (kind & den & c & d & Hv & Hs & _ & Ho & Hn).
  exists kind, den, c, d. repeat split; auto. apply Ho. discriminate.
Qed.

(* ================================================================== *)
(* PF59. Monotonicity.                                                  *)

Definition Ext (d d' : DState) : Prop := forall h, Disch d h -> Disch d' h.

Theorem mono_residual d d' hs : Ext d d' -> incl (residual d' hs) (residual d hs).
Proof.
  intros He h. rewrite !residual_spec. intros [Hh Hn]. split; [exact Hh|].
  intros Hd. apply Hn, He, Hd.
Qed.

Theorem mono_closed kind d d' hs k : Ext d d' -> closed_at kind d hs k -> closed_at kind d' hs k.
Proof. intros He H h Hh Hk. apply He, H; assumption. Qed.

Theorem mono_report d d' hs : Ext d d' -> residual d hs = [] -> residual d' hs = [].
Proof.
  rewrite !residual_nil_iff. intros He H h Hh. apply He, H, Hh.
Qed.

Lemma lookup_app d e h :
  lookup (d ++ e) h = match lookup d h with Some m => Some m | None => lookup e h end.
Proof.
  induction d as [|[k m] d IH]; [reflexivity|]. simpl. destruct (Nat.eqb k h); auto.
Qed.

Theorem ext_app d e : Ext d (d ++ e).
Proof.
  intros h Hd. unfold Disch in *. rewrite lookup_app. destruct (lookup d h); congruence.
Qed.

(* PF59: adding evidence at the end keeps every External id listed. *)
Theorem mono_external_kept d e hs : incl (ext_used d hs) (ext_used (d ++ e) hs).
Proof.
  intros x. rewrite !ext_used_spec. intros (h & Hh & H). exists h. split; [exact Hh|].
  rewrite lookup_app. destruct H as [[E ->]|(l & E & Hl)]; rewrite E; eauto.
Qed.

(* PF59: adding an assumption can lose the report. *)
Theorem add_hyp_loses : exists d hs h, residual d hs = [] /\ residual d (hs ++ [h]) = [h].
Proof. exists [(0, Checked)], [0], 1. split; reflexivity. Qed.

(* PF59: widening the scope can lose the claim (PF54). *)
Theorem widen_loses :
  exists c (s : Scope (cobj c)), SubScope (cscope c) s /\ Holds c /\ ~ Holds (with_scope c s).
Proof. exact widen_unsound. Qed.

(* ================================================================== *)
(* The report.                                                          *)

Inductive Final :=
| Full                        (* everything discharged by Rocq proofs *)
| ConditionalOn (l : list nat) (* discharged, resting on these External ids *)
| Open (l : list nat).         (* these assumptions are not discharged *)

Record Report := mkReport {
  r_claim : Claim;
  r_sem : cobj r_claim -> Prop;            (* semantic scope *)
  r_impl : cobj r_claim -> Prop;           (* implementation scope: inputs and configurations *)
  r_logic : list nat;                      (* logical assumptions *)
  r_refine : list nat;                     (* model–implementation refinement *)
  r_external : list nat;                   (* External discharges used *)
  r_nonvac : Prop;                         (* non-vacuity *)
  r_transfer : bool;                       (* the result is transferred from a model *)
  r_remaining : list nat;                  (* remaining obligations *)
  r_final : Final                          (* final assurance *)
}.

Definition final_of (res ext : list nat) : Final :=
  match res with
  | [] => match ext with [] => Full | _ => ConditionalOn ext end
  | _ => Open res
  end.

Definition is_kind (kind : Kinds) (k : Kind) (h : nat) : bool := kind_eqb (kind h) k.

Definition report (kind : Kinds) (c : Claim) (d : DState) : Report :=
  {| r_claim := c;
     r_sem := s_sem (cscope c);
     r_impl := fun x => s_input (cscope c) x /\ s_config (cscope c) x;
     r_logic := filter (is_kind kind KLogic) (hyps c);
     r_refine := filter (is_kind kind KRefine) (hyps c);
     r_external := ext_used d (hyps c);
     r_nonvac := NonVac c;
     r_transfer := existsb (is_kind kind KRefine) (hyps c);
     r_remaining := residual d (hyps c);
     r_final := final_of (residual d (hyps c)) (ext_used d (hyps c)) |}.

Lemma report_full kind c d :
  r_final (report kind c d) = Full -> residual d (hyps c) = [] /\ ext_used d (hyps c) = [].
Proof.
  simpl. unfold final_of. destruct (residual d (hyps c)), (ext_used d (hyps c)); try discriminate. auto.
Qed.

Theorem report_full_sound kind den c d :
  r_final (report kind c d) = Full -> Valid den c -> Sound den d -> Holds c.
Proof. intros H Hv Hs. apply (reported_holds den c d Hv Hs), (report_full kind c d H). Qed.

(* Full needs no trust in External evidence: the Rocq-checked entries
   and the derived ones suffice.  [DerivedOK] is a premise here: a
   [Derived l] entry records no derivation, so nothing checks it
   (PFCert.computed_full_unsound).  For a Full computed from a valid
   derivation history, PFCert.cert_full_sound needs only the Checked base
   entries, and PFCert.valid_history_derived_ok proves DerivedOK. *)
Theorem report_full_sound_checked kind den c d :
  r_final (report kind c d) = Full -> Valid den c -> CheckedOK den d -> DerivedOK den d -> Holds c.
Proof.
  intros H Hv Hc Hd. destruct (report_full kind c d H) as [Hr He].
  apply Hv. intros h Hh. apply residual_nil_iff with (h := h) in Hr; [|exact Hh].
  unfold Disch in Hr. destruct (lookup d h) as [[| |l]|] eqn:E.
  - apply Hc, E.
  - exfalso. pose proof (external_not_dropped d (hyps c) h Hh E) as X. rewrite He in X. destruct X.
  - apply (Hd h l), E.
  - congruence.
Qed.

Theorem report_cond_exact kind c d l :
  r_final (report kind c d) = ConditionalOn l ->
  l = r_external (report kind c d) /\ l <> [] /\ r_remaining (report kind c d) = [].
Proof.
  simpl. unfold final_of. destruct (residual d (hyps c)), (ext_used d (hyps c)); try discriminate.
  intros E. injection E as <-. repeat split; congruence.
Qed.

(* PF52 in the report: ConditionalOn lists exactly the External ids used. *)
Corollary report_cond_lists kind c d l e :
  r_final (report kind c d) = ConditionalOn l ->
  (In e l <-> exists h, In h (hyps c) /\
     ((lookup d h = Some External /\ e = h) \/ exists l', lookup d h = Some (Derived l') /\ In e l')).
Proof.
  intros H. destruct (report_cond_exact kind c d l H) as [-> _]. apply ext_used_spec.
Qed.

Theorem report_open_iff kind c d :
  (exists l, r_final (report kind c d) = Open l) <-> residual d (hyps c) <> [].
Proof.
  simpl. unfold final_of. destruct (residual d (hyps c)) as [|h r].
  - split; [intros (l & E)|intros H; congruence]. destruct (ext_used d (hyps c)); discriminate.
  - split; [discriminate|eauto].
Qed.

Theorem report_open_lists kind c d l :
  r_final (report kind c d) = Open l -> l = r_remaining (report kind c d).
Proof.
  simpl. unfold final_of. destruct (residual d (hyps c)), (ext_used d (hyps c)); try discriminate;
    intros E; injection E; auto.
Qed.

(* Final assurance: Full and non-vacuous. *)
Definition Certified (r : Report) : Prop := r_final r = Full /\ r_nonvac r.

Theorem certified_sound kind den c d :
  Certified (report kind c d) -> Valid den c -> Sound den d ->
  Holds c /\ exists x, InScope (cscope c) x /\ goal c x.
Proof.
  intros [Hf Hn] Hv Hs. pose proof (report_full_sound kind den c d Hf Hv Hs) as H.
  split; [exact H|]. apply nonvac_witness; assumption.
Qed.

(* Full without non-vacuity is empty: a Full report of a false goal. *)
Theorem full_vacuous :
  exists kind c d, r_final (report kind c d) = Full /\ Holds c /\ ~ NonVac c /\ (forall x, ~ goal c x).
Proof.
  set (c := mkClaim unit (mkScope (fun _ => False) (fun _ => True) (fun _ => True))
                    (fun _ => False) [0] 0).
  exists (fun _ => KPremise), c, [(0, Checked)]. repeat split.
  - intros x (Hx & _). exact Hx.
  - intros (x & Hx & _). exact Hx.
  - intros x H. exact H.
Qed.
