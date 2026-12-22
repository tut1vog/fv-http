(** * MT-F54–MT-F58 follow-up and MT162–MT168 (file MTEval): evaluating a fixed candidate

    A goal reads some fields of a candidate and not others; an explanation
    verdict can come from the evidence, from the semantics or from the
    evaluation; and the class of candidates examined changes what the joint
    goal asks.  This file proves these separations in the general
    framework of [MTJoint] and [MTAdmit]; it does not evaluate Profile v3
    or SD v1.0.

    - MT162: field setters [set_alpha], [set_sem] ... [set_dec] and [dep_*]: a goal is
      unchanged when a field it does not read is replaced (the matrix of
      docs/mt-v17.md).
    - MT163: [strong_failure_is_evidence], [settled_not_strong_fault]: with
      an adequate derived reading, a failure of strong explanation is a
      failure of the evidence; with settled evidence it is a fault of the
      candidate.
    - MT164: [strong_shared]: two candidates whose readings correspond and
      whose verdicts agree on them explain the same cases;
      [derived_strong_independent] is an instance.
    - MT165: [strong_not_settled]: strong explanation without settled
      evidence (a non-derived reading); [settled_strong_unknown]: settled
      and strong, yet no strong evaluation.
    - MT-F60: [settled_not_strong], [strongE_not_strong],
      [strongE_not_settled]: unconditional counterexamples for the other
      directions.
    - MT-F62: [set_alpha]; [joint_not_preserving]: the joint goal does not
      make the verdict complete for the implementation.
    - MT166: [jointin_mono], [admission_changes_joint]: restricting the
      candidate class can remove the joint goal.
    - MT167: [JointExists], [JointModel], [joint_exists_iff],
      [diag_exists_not_model]: the joint goal with a given decider, with
      some decider and with a model decider.

    - MT-F63: [joint_model_without_impl_code]: the joint goal with a model
      decider can hold although the implementations have no code.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import MTJoint MTComput MTRelDec MTAdmit.
Import ListNotations.

(** ** MT162 *)
Definition set_alpha {X : Context} (c : Candidate X) (alpha' : Ex X -> Abs c) : Candidate X :=
  Build_Candidate X (Abs c) alpha' (Sys c) (sem c) (rep c) (sd c) (read c) (dom c) (dec c).
Definition set_sem {X : Context} (c : Candidate X) (sem' : Sys c -> Abs c -> Prop) : Candidate X :=
  Build_Candidate X (Abs c) (alpha c) (Sys c) sem' (rep c) (sd c) (read c) (dom c) (dec c).
Definition set_rep {X : Context} (c : Candidate X) (rep' : IC X -> Sys c) : Candidate X :=
  Build_Candidate X (Abs c) (alpha c) (Sys c) (sem c) rep' (sd c) (read c) (dom c) (dec c).
Definition set_sd {X : Context} (c : Candidate X) (sd' : Abs c -> Prop) : Candidate X :=
  Build_Candidate X (Abs c) (alpha c) (Sys c) (sem c) (rep c) sd' (read c) (dom c) (dec c).
Definition set_read {X : Context} (c : Candidate X) (read' : Facts X -> Abs c -> Prop) : Candidate X :=
  Build_Candidate X (Abs c) (alpha c) (Sys c) (sem c) (rep c) (sd c) read' (dom c) (dec c).
Definition set_dom {X : Context} (c : Candidate X) (dom' : Sys c -> Prop) : Candidate X :=
  Build_Candidate X (Abs c) (alpha c) (Sys c) (sem c) (rep c) (sd c) (read c) dom' (dec c).
Definition set_dec {X : Context} (c : Candidate X) (dec' : Sys c -> bool) : Candidate X :=
  Build_Candidate X (Abs c) (alpha c) (Sys c) (sem c) (rep c) (sd c) (read c) (dom c) dec'.

Theorem dep_linked_sd {X : Context} (c : Candidate X) s : Linked (set_sd c s) <-> Linked c. Proof. reflexivity. Qed.
Theorem dep_linked_read {X : Context} (c : Candidate X) s : Linked (set_read c s) <-> Linked c. Proof. reflexivity. Qed.
Theorem dep_linked_dom {X : Context} (c : Candidate X) s : Linked (set_dom c s) <-> Linked c. Proof. reflexivity. Qed.
Theorem dep_linked_dec {X : Context} (c : Candidate X) s : Linked (set_dec c s) <-> Linked c. Proof. reflexivity. Qed.
Theorem dep_expressive_sem {X : Context} (c : Candidate X) s : Expressive (set_sem c s) <-> Expressive c. Proof. reflexivity. Qed.
Theorem dep_expressive_rep {X : Context} (c : Candidate X) s : Expressive (set_rep c s) <-> Expressive c. Proof. reflexivity. Qed.
Theorem dep_expressive_sd {X : Context} (c : Candidate X) s : Expressive (set_sd c s) <-> Expressive c. Proof. reflexivity. Qed.
Theorem dep_expressive_read {X : Context} (c : Candidate X) s : Expressive (set_read c s) <-> Expressive c. Proof. reflexivity. Qed.
Theorem dep_expressive_dom {X : Context} (c : Candidate X) s : Expressive (set_dom c s) <-> Expressive c. Proof. reflexivity. Qed.
Theorem dep_expressive_dec {X : Context} (c : Candidate X) s : Expressive (set_dec c s) <-> Expressive c. Proof. reflexivity. Qed.
Theorem dep_adequate_sem {X : Context} (c : Candidate X) s : Adequate (set_sem c s) <-> Adequate c. Proof. reflexivity. Qed.
Theorem dep_adequate_rep {X : Context} (c : Candidate X) s : Adequate (set_rep c s) <-> Adequate c. Proof. reflexivity. Qed.
Theorem dep_adequate_read {X : Context} (c : Candidate X) s : Adequate (set_read c s) <-> Adequate c. Proof. reflexivity. Qed.
Theorem dep_adequate_dom {X : Context} (c : Candidate X) s : Adequate (set_dom c s) <-> Adequate c. Proof. reflexivity. Qed.
Theorem dep_adequate_dec {X : Context} (c : Candidate X) s : Adequate (set_dec c s) <-> Adequate c. Proof. reflexivity. Qed.
Theorem dep_decides_dom_read {X : Context} (c : Candidate X) s : Decides_dom (set_read c s) <-> Decides_dom c. Proof. reflexivity. Qed.
Theorem dep_decides_dom_alpha {X : Context} (c : Candidate X) s : Decides_dom (set_alpha c s) <-> Decides_dom c. Proof. reflexivity. Qed.
Theorem dep_explanatory_alpha {X : Context} (c : Candidate X) s : Explanatory (set_alpha c s) <-> Explanatory c. Proof. reflexivity. Qed.
Theorem dep_explanatory_sem {X : Context} (c : Candidate X) s : Explanatory (set_sem c s) <-> Explanatory c. Proof. reflexivity. Qed.
Theorem dep_explanatory_rep {X : Context} (c : Candidate X) s : Explanatory (set_rep c s) <-> Explanatory c. Proof. reflexivity. Qed.
Theorem dep_explanatory_dom {X : Context} (c : Candidate X) s : Explanatory (set_dom c s) <-> Explanatory c. Proof. reflexivity. Qed.
Theorem dep_explanatory_dec {X : Context} (c : Candidate X) s : Explanatory (set_dec c s) <-> Explanatory c. Proof. reflexivity. Qed.

(** ** MT163 *)
Section Evidence.
  Context {X : Context} (Holds : Facts X -> Ex X -> Prop).

  Theorem strong_failure_is_evidence (c : Candidate X) h :
    ReadDerived Holds c -> Adequate c -> ~ Strong c h -> ~ Settled Holds h.
  Proof. intros D A N S. apply N. apply (strong_derived Holds c h D A), S. Qed.

  Theorem settled_not_strong_fault (c : Candidate X) h :
    Settled Holds h -> ~ Strong c h -> ReadDerived Holds c -> ~ Adequate c.
  Proof. intros S N D A. apply N. apply (strong_derived Holds c h D A), S. Qed.

  (** ** MT164 *)
  Definition ReadCorr (c c' : Candidate X) (h : Case X) : Prop :=
    (forall a, read c (facts X h) a -> exists a', read c' (facts X h) a' /\ (sd c a <-> sd c' a')) /\
    (forall a', read c' (facts X h) a' -> exists a, read c (facts X h) a /\ (sd c a <-> sd c' a')).

  Theorem strong_shared (c c' : Candidate X) h : ReadCorr c c' h -> (Strong c h <-> Strong c' h).
  Proof.
    intros (F & B). split.
    - intros (K & (a & R) & V). split; [exact K|]. split.
      + destruct (F a R) as (a' & R' & _). exists a'. exact R'.
      + intros a' R'. destruct (B a' R') as (a0 & R0 & E). specialize (V a0 R0). unfold Verdict in *.
        destruct (answer X h); [apply E, V|intros S; apply V, E, S].
    - intros (K & (a' & R') & V). split; [exact K|]. split.
      + destruct (B a' R') as (a & R & _). exists a. exact R.
      + intros a R. destruct (F a R) as (a0 & R0 & E). specialize (V a0 R0). unfold Verdict in *.
        destruct (answer X h); [apply E, V|intros S; apply V, E, S].
  Qed.
End Evidence.

(** Evidence need not be settled for a candidate to explain: a reading that
    looks the answer up (the oracle) is strong although the facts allow an
    execution against the answer. *)
Theorem strong_not_settled :
  exists c : Candidate X2, Adequate c /\ @Strong X2 c tt /\ ~ @Settled X2 (fun _ _ => True) tt.
Proof.
  destruct (oracle_passes X2 (fun _ => true) (fun b => b) (fun _ => true) eq_refl
              Bool.diff_false_true) as (c & A & _ & H).
  exists c. split; [exact A|]. split; [exact (H tt I eq_refl)|].
  intros (_ & _ & F). pose proof (F false I I) as E0; cbn in E0; discriminate E0.
Qed.

(** Settled and strong need not give a strong evaluation. *)
Definition fineR : Candidate X2 :=
  Build_Candidate X2 bool (fun x => x) unit (fun _ a => a = true) (fun _ => tt) (fun a => a = true)
    (fun _ a => a = true) (fun _ => True) (fun _ => true).

Theorem settled_strong_unknown :
  @Settled X2 (fun _ x => x = true) tt /\ @Strong X2 fineR tt /\
  forall ev, (forall a, ev a = RUnknown) -> ~ @StrongE X2 fineR ev tt.
Proof.
  split.
  - split; [exact I|]. split; [exists true; split; [exact I|reflexivity]|]. intros x _ H. exact H.
  - split.
    + split; [exact I|]. split; [exists true; reflexivity|]. intros a E. exact E.
    + intros ev U. apply (unknown_not_strongE fineR ev tt true); [reflexivity|apply U].
Qed.

(** ** MT-F60: the remaining directions, without conditions *)

(** Settled evidence and an adequate candidate, but no strong explanation:
    the candidate reads nothing from the facts. *)
Theorem settled_not_strong :
  exists c : Candidate X2, Adequate c /\ @Settled X2 (fun _ x => x = true) tt /\ ~ @Strong X2 c tt.
Proof.
  exists fine. split; [exact (proj1 (proj2 (proj2 fine_facts)))|].
  split; [exact (proj1 settled_strong_unknown)|]. intros (_ & (a & R) & _). exact R.
Qed.

(** An unsound evaluation can report a strong explanation that the
    semantics refutes. *)
Theorem strongE_not_strong :
  exists (c : Candidate X2) ev, ~ EvalSound c ev /\ @StrongE X2 c ev tt /\ ~ @Strong X2 c tt.
Proof.
  exists (set_read fine (fun _ a => a = false)), (fun _ => RTrue). split.
  - intros S. pose proof (proj1 (S false) eq_refl) as E. cbn in E. discriminate E.
  - split.
    + split; [exact I|]. split; [exists false; reflexivity|]. intros a _. reflexivity.
    + intros (_ & _ & F). pose proof (F false eq_refl) as E. cbn in E. discriminate E.
Qed.

(** A sound evaluation, an adequate candidate and a strong evaluation do not
    settle the evidence when the reading is not derived from it. *)
Theorem strongE_not_settled :
  exists (c : Candidate X2) ev, Adequate c /\ EvalSound c ev /\ @StrongE X2 c ev tt /\
    ~ @Settled X2 (fun _ _ => True) tt.
Proof.
  exists fineR, (fun a : bool => if a then RTrue else RFalse). split; [intros x _; reflexivity|]. split.
  - intros [|]; split; intros E; try discriminate E; cbn; [reflexivity|discriminate].
  - split.
    + split; [exact I|]. split; [exists true; reflexivity|]. intros a E. cbn in E. rewrite E. reflexivity.
    + intros (_ & _ & F). pose proof (F false I I) as E; cbn in E; discriminate E.
Qed.

(** ** MT-F62: the joint goal does not give the converse verdict *)

(** Every goal holds, yet the abstract semantics allows an unsafe value
    that no implementation execution has: the verdict is [false] on a safe
    implementation. *)
Definition wide : Candidate X2 :=
  Build_Candidate X2 bool (fun x => x) unit (fun _ _ => True) (fun _ => tt) (fun a => a = true)
    (fun _ a => a = true) (fun _ => True) (fun _ => false).

Theorem joint_not_preserving : Joint wide /\ ~ Preserving wide tt /\ ~ Exact wide tt.
Proof.
  assert (N : ~ Preserving wide tt).
  { intros P. assert (S : ImplSafe wide tt) by (intros x E; exact E).
    pose proof (P S false I) as E. cbn in E. discriminate E. }
  split; [|split; [exact N|intros E; exact (N (exact_preserving wide tt E))]].
  split; [intros i x _; exact I|]. split; [intros j; exists (fun a => a = true); intros x _; reflexivity|].
  split; [intros x _; reflexivity|]. split.
  - split; [|intros i _; exact I]. intros s _. split; [discriminate|].
    intros H. pose proof (H false I) as E. cbn in E. discriminate E.
  - exists [tt]. split; [constructor; [intros []|constructor]|]. split; [intros h H; exact H|].
    split; [|apply le_n]. intros h _. split; [exact I|]. split; [exists true; reflexivity|].
    intros a E. exact E.
Qed.

(** ** MT166 *)
Theorem jointin_mono (X : Context) (A B : Candidate X -> Prop) :
  (forall c, A c -> B c) -> JointIn X A -> JointIn X B.
Proof. intros H (c & Ac & J). exists c. split; [apply H, Ac|exact J]. Qed.

Theorem admission_changes_joint :
  JointIn X2 (fun _ => True) /\ ~ JointIn X2 (AdmMath (fun (_ : Facts X2) (_ : Ex X2) => True)).
Proof.
  split.
  - apply (trivial_joint X2 (fun _ => true) (fun b => b)).
    + intros i. split; [intros _ x E; exact E|reflexivity].
    + reflexivity.
    + discriminate.
    + constructor; [intros []|constructor].
    + apply le_n.
    + intros; exact I.
    + intros g h _ _ _; reflexivity.
  - intros (c & (_ & D) & (_ & _ & A & _ & (l & _ & In_l & S & T))).
    destruct l as [|h l]; [cbn in T; lia|].
    destruct (In_l h (or_introl eq_refl)) as [<-|[]].
    pose proof (S _ (or_introl eq_refl)) as Sh.
    apply (strong_derived (fun (_ : Facts X2) (_ : Ex X2) => True) c _ D A) in Sh.
    destruct Sh as (_ & _ & F). pose proof (F false I I) as E0; cbn in E0; discriminate E0.
Qed.

(** ** MT167: three versions of the joint goal *)
Definition JointBase {X : Context} (c : Candidate X) : Prop :=
  Linked c /\ Expressive c /\ Adequate c /\ Covers c /\ Explanatory c.
Definition JointExists {X : Context} (c : Candidate X) : Prop := JointBase c /\ HasDecider c.
Definition JointModel {X : Context} (c : Candidate X) (M : Model) (code : nat -> Sys c) : Prop :=
  JointBase c /\ DomCovers c code /\ ModelDecider c M code.

Theorem joint_exists_iff {X : Context} (c : Candidate X) :
  JointExists c <-> exists D, Joint (redecide c D).
Proof.
  split.
  - intros ((L & E & A & Co & Ex0) & D & H). exists D. apply (joint_redecide c D).
    exact (conj L (conj E (conj A (conj (conj H Co) Ex0)))).
  - intros (D & J). apply (joint_redecide c D) in J. destruct J as (L & E & A & (H & Co) & Ex0).
    split; [exact (conj L (conj E (conj A (conj Co Ex0))))|exists D; exact H].
Qed.

Theorem joint_exists_of_joint {X : Context} (c : Candidate X) : Joint c -> JointExists c.
Proof.
  intros (L & E & A & (H & Co) & Ex0). split; [exact (conj L (conj E (conj A (conj Co Ex0))))|exists (dec c); exact H].
Qed.

Theorem diag_exists_not_model :
  JointExists (diag_cand diag_dec) /\ ~ ModelDecider (diag_cand diag_dec) modnM (fun n => n).
Proof.
  split; [exact (joint_exists_of_joint _ diag_joint)|apply correct_not_computable].
Qed.

(** ** MT-F63: no code for every implementation, yet a joint model decision *)

(** The implementations are all Boolean functions on [list nat], so no
    function on codes reaches them all; the standard reads one value of the
    function. *)
Definition XF : Context.
Proof.
  refine {| Ex := bool; Wd := fun _ => True; Idx := unit; Qf := fun _ x => x = true; std := tt;
            IC := list nat -> bool; impl := fun f x => x = f []; Req := fun _ => True; Case := unit; Facts := unit;
            history := [tt]; facts := fun _ => tt; Known := fun _ => True; answer := fun _ => true;
            tau_num := 1; tau_den := 1 |}.
  auto.
Defined.

Definition headc : Candidate XF :=
  Build_Candidate XF bool (fun x => x) bool (fun s a => a = s) (fun f => f []) (fun a => a = true)
    (fun _ a => a = true) (fun _ => True) (fun s => s).

Theorem joint_model_without_impl_code :
  WellPosed XF /\
  (~ exists d : list nat -> IC XF, forall i, exists r, d r = i) /\
  JointModel headc modM (fun n => n mod 2 =? 0) /\ (forall i, Preserving headc i).
Proof.
  split.
  { split; [exists (fun _ => true), true; split; [exact I|reflexivity]|]. split; [discriminate|].
    split; [constructor; [intros []|constructor]|]. cbn. lia. }
  split.
  { intros (d & H). destruct (H (fun r => negb (d r r))) as (r & E).
    pose proof (f_equal (fun f => f r) E) as E'. cbn in E'. destruct (d r r); discriminate E'. }
  split.
  - split; [|split].
    + split; [intros i x E; exact E|]. split; [intros j; exists (fun a => a = true); intros x _; reflexivity|].
      split; [intros x _; reflexivity|]. split; [intros i _; exact I|].
      exists [tt]. split; [constructor; [intros []|constructor]|]. split; [intros h H; exact H|].
      split; [|apply le_n]. intros h _. split; [exact I|]. split; [exists true; reflexivity|]. intros a E. exact E.
    + intros [|] _; [exists 0|exists 1]; reflexivity.
    + exists 1. intros n _. exists (n mod 2 =? 0). split; [exists 0; reflexivity|].
      split; [intros E a Ea; cbn in Ea; rewrite Ea; exact E|intros S; exact (S _ eq_refl)].
  - intros i S a Ea. cbn in Ea. rewrite Ea. exact (S _ eq_refl).
Qed.
