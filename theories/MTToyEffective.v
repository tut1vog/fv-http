(** * MT-F03 (file MTToyEffective): an effective instance of the central question

    The toy chain of MTToy with first-order codes.

    - Raw inputs: [n :: pick₁ :: buf₁ :: … :: pickₙ :: bufₙ :: messages],
      every boolean written as a number ([n2b]: zero is [false]); valid
      when [1 <= n] and at least [2n] numbers follow.  This
      representation is fixed with [toyU]: it mentions no Profile, no SD
      and no verdict ([toy_raw]).
    - Profile codes: [n :: pick₁ :: … :: pickₙ :: messages], valid when
      [1 <= n] and at least [n] numbers follow.
    - Translation [toy_tr]: drop the buffer sizes.
    - Decider [toy_eD]: build the reading table and check adjacent pairs.

    [toy_effective_cq : EffectiveCQ toyU toy_raw] is a closed term; the
    raw decider it yields ([toy_raw_decider]) is evaluated by
    [vm_compute] on two inputs ([toy_run_safe], [toy_run_unsafe]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import MTUniverse MTSemantics MTObservation MTContext MTCriterion
  MTExpressiveness MTAdequacy MTDecision MTCentral MTSemanticStrength MTEffective MTToy.
Import ListNotations.

Fixpoint dec_impls (n : nat) (l : list nat) : list timpl :=
  match n, l with
  | S k, a :: b :: l' => TI (n2b a) b :: dec_impls k l'
  | _, _ => []
  end.
Fixpoint picks_of (n : nat) (l : list nat) : list nat :=
  match n, l with
  | S k, a :: _ :: l' => a :: picks_of k l'
  | _, _ => []
  end.
Fixpoint enc_impls (cs : list timpl) : list nat :=
  match cs with [] => [] | i :: cs' => b2n (pick i) :: buf i :: enc_impls cs' end.

Lemma dec_impls_length n l : 2 * n <= length l -> length (dec_impls n l) = n.
Proof.
  revert l. induction n as [|n IH]; intros l H; [reflexivity|].
  destruct l as [|a [|b l]]; cbn in H |- *; try lia. f_equal. apply IH. lia.
Qed.
Lemma picks_of_length n l : 2 * n <= length l -> length (picks_of n l) = n.
Proof.
  revert l. induction n as [|n IH]; intros l H; [reflexivity|].
  destruct l as [|a [|b l]]; cbn in H |- *; try lia. f_equal. apply IH. lia.
Qed.
Lemma picks_dec n l : map n2b (picks_of n l) = map pick (dec_impls n l).
Proof.
  revert l. induction n as [|n IH]; intros l; [reflexivity|].
  destruct l as [|a [|b l]]; try reflexivity. cbn. f_equal. apply IH.
Qed.
Lemma enc_impls_length cs : length (enc_impls cs) = 2 * length cs.
Proof. induction cs as [|i cs IH]; cbn; [reflexivity|]. rewrite IH. lia. Qed.
Lemma dec_enc cs x : dec_impls (length cs) (enc_impls cs ++ x) = map (fun i => TI (pick i) (buf i)) cs.
Proof. induction cs as [|i cs IH]; [reflexivity|]. cbn. rewrite n2b_b2n, IH. reflexivity. Qed.
Lemma ti_eta cs : map (fun i => TI (pick i) (buf i)) cs = cs.
Proof. induction cs as [|[p b] cs IH]; [reflexivity|]. cbn. f_equal. exact IH. Qed.
Lemma map_n2b_b2n l : map n2b (map b2n l) = l.
Proof. induction l as [|b l IH]; [reflexivity|]. cbn. rewrite n2b_b2n, IH. reflexivity. Qed.

(** ** Raw representation *)
Definition rv (r : list nat) : bool :=
  match r with [] => false | n :: l => (1 <=? n) && (2 * n <=? length l) end.
Definition rc (r : list nat) : nat := hd 0 r.
Definition ri (r : list nat) : list timpl := dec_impls (hd 0 r) (tl r).
Definition re (r : list nat) : list bool := map n2b (skipn (2 * hd 0 r) (tl r)).

Lemma rv_spec r : rv r = true -> exists n l, r = n :: l /\ 1 <= n /\ 2 * n <= length l.
Proof.
  destruct r as [|n l]; [discriminate|]. unfold rv. rewrite andb_true_iff, !Nat.leb_le. intros (A & B).
  exists n, l. split; [reflexivity|split; [exact A|exact B]].
Qed.

Definition toy_raw : RawRep toyU.
Proof.
  refine (Build_RawRep toyU rv rc ri re _ _).
  - intros r V. destruct (rv_spec r V) as (n & l & -> & A & B).
    refine (conj Logic.I (conj A (conj _ (conj _ Logic.I)))).
    + apply dec_impls_length, B.
    + apply Forall_forall. intros; exact Logic.I.
  - intros C cs e (_ & A & L & _ & _). cbn in A, L. subst C.
    exists (length cs :: enc_impls cs ++ map b2n e). unfold rc, ri, re, rv. cbn [hd tl].
    rewrite skipn_app. rewrite (@skipn_all2 nat (2 * length cs) (enc_impls cs)). 2:{ rewrite enc_impls_length. apply le_n. }
    rewrite enc_impls_length, Nat.sub_diag, skipn_O.
    rewrite dec_enc, ti_eta, app_nil_l, map_n2b_b2n. split; [|repeat split].
    apply andb_true_iff. rewrite !Nat.leb_le, length_app, enc_impls_length. split; [exact A|apply Nat.le_add_r].
Defined.

(** ** Profile codes, translation, decider *)
Definition pv (c : list nat) : bool :=
  match c with [] => false | n :: l => (1 <=? n) && (n <=? length l) end.
Definition pc (c : list nat) : nat := hd 0 c.
Definition pp (c : list nat) : list bool := map n2b (firstn (hd 0 c) (tl c)).
Definition pe (c : list nat) : list bool := map n2b (skipn (hd 0 c) (tl c)).

Lemma pv_spec c : pv c = true -> exists n l, c = n :: l /\ 1 <= n /\ n <= length l.
Proof.
  destruct c as [|n l]; [discriminate|]. unfold pv. rewrite andb_true_iff, !Nat.leb_le. intros (A & B).
  exists n, l. split; [reflexivity|split; [exact A|exact B]].
Qed.
Lemma pv_intro n l : 1 <= n -> n <= length l -> pv (n :: l) = true.
Proof. intros A B. unfold pv. rewrite andb_true_iff, !Nat.leb_le. split; [exact A|exact B]. Qed.

Definition toy_tr (r : list nat) : list nat :=
  match r with [] => [] | n :: l => n :: picks_of n l ++ skipn (2 * n) l end.

Definition toy_eD (c : list nat) : bool := toy_vb (ptable (pp c) (pe c)).

Lemma tr_parts n l : 2 * n <= length l ->
  pp (toy_tr (n :: l)) = map pick (dec_impls n l) /\ pe (toy_tr (n :: l)) = re (n :: l).
Proof.
  intros H. unfold pp, pe, re, toy_tr. cbn [hd tl].
  rewrite firstn_app, skipn_app, picks_of_length, Nat.sub_diag, firstn_O, app_nil_r, skipn_O by exact H.
  rewrite firstn_all2, skipn_all2 by (rewrite picks_of_length by exact H; lia).
  split; [apply picks_dec|reflexivity].
Qed.

Lemma toy_eD_spec c : toy_eD c = true <-> SDSafeP toy_sd (PS := toyP) (pc c) (pp c) (pe c).
Proof.
  unfold toy_eD. rewrite toy_vb_spec. split.
  - intros H t T. cbn in T. subst t. exact H.
  - intros H. apply H. reflexivity.
Qed.

Definition toy_effective_cq : EffectiveCQ toyU toy_raw.
Proof.
  refine (Build_EffectiveCQ toyU toy_raw toyP toy_sd pv pc pp pe _ _ (fun i p => p = pick i) _ toy_secrel
    toy_adequate toy_tr _ _ _ _ toy_eD (fun c _ => toy_eD_spec c)).
  - intros c V. destruct (pv_spec c V) as (n & l & -> & A & B).
    refine (conj Logic.I (conj A (conj _ (conj _ Logic.I)))).
    + unfold pp. cbn [hd tl]. rewrite length_map, firstn_length_le by exact B. reflexivity.
    + apply Forall_forall. intros; exact Logic.I.
  - intros C ps e (_ & A & L & _ & _). change (list bool) in ps. cbn in A, L. subst C.
    exists (length ps :: map b2n ps ++ map b2n e). unfold pc, pp, pe. cbn [hd tl].
    rewrite firstn_app, skipn_app, length_map, Nat.sub_diag, firstn_O, skipn_O, app_nil_r.
    rewrite (@firstn_all2 nat (length ps) (map b2n ps)) by (rewrite length_map; apply le_n).
    rewrite (@skipn_all2 nat (length ps) (map b2n ps)) by (rewrite length_map; apply le_n).
    rewrite app_nil_l, !map_n2b_b2n. split; [|repeat split].
    apply pv_intro; [exact A|rewrite length_app, length_map; lia].
  - intros i _. exists (pick i). reflexivity.
  - intros r V. destruct (rv_spec r V) as (n & l & -> & A & B). unfold toy_tr.
    apply pv_intro; [exact A|rewrite length_app, picks_of_length by exact B; lia].
  - intros r V. destruct (rv_spec r V) as (n & l & -> & A & B). reflexivity.
  - intros r V. destruct (rv_spec r V) as (n & l & -> & A & B). exact (proj2 (tr_parts n l B)).
  - intros r V. destruct (rv_spec r V) as (n & l & -> & A & B). rewrite (proj1 (tr_parts n l B)).
    unfold ri. cbn [hd tl]. apply lift_fun.
Defined.

Definition toy_raw_decider := proj1_sig (effective_raw_decider toyU toy_raw toy_effective_cq).

(** Two hops reading the ambiguous message differently: unsafe.  The same
    two hops on an unambiguous message: safe.  Buffers differ in both. *)
Example toy_run_unsafe : toy_raw_decider [2; 1; 7; 0; 9; 1] = false.
Proof. vm_compute. reflexivity. Qed.
Example toy_run_safe : toy_raw_decider [2; 1; 7; 0; 9; 0] = true.
Proof. vm_compute. reflexivity. Qed.

Theorem toy_effective_semantic : SemanticCQ toyU.
Proof. exact (effective_semantic toyU toy_raw toy_effective_cq). Qed.
