(** Downstream comparison on TRNeed's original seven events and a
    repaired seven-event run. No import from the open HSD branches. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec Response HFUri HFContext HFGenerate
 HFSeq HFOctets HFMedia HFStatus HFAgent HFRequestFields HFClientConn HFServerConn HFMultiEx
 HFXRun HFXPairEx TRDesync TRNeed HYIdle HYTimeout HY408Run.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

Lemma old_run : exec stray_.
Proof. destruct stray_run as [z R]. rewrite (xrun_state _ _ _ _ R) in R. exact R. Qed.

Theorem old_matrix server client :
  (admitted server client stray_ <-> server = false /\ client = false) /\
  (admitted server client (firstn 6 stray_) <-> server = false).
Proof.
  pose proof old_run as U. destruct (proj1 unread_fine) as [z R].
  rewrite (xrun_state _ _ _ _ R) in R. change (exec (firstn 6 stray_)) in R.
  unfold admitted.
  change ((exec stray_ /\ (negb server && (negb (client && true && true) && true)) = true
    <-> server = false /\ client = false) /\
    (exec (firstn 6 stray_) /\ (negb server && true) = true <-> server = false)).
  destruct server,client; intuition discriminate.
Qed.

Theorem old_fields :
  ~ OriginDate Must now 408 (rsp_fields late_r) /\
  OriginDate Should NoClock 408 (rsp_fields late_r) /\
  ~ CtypeSent Should std_ci (Some format) True (rsp_fields late_r) /\
  CtypeSent Should std_ci None True (rsp_fields late_r) /\
  ~ UserAgentOk Should false (fun _ => False) (fun _ => True) qa /\
  UserAgentOk Should true (fun _ => False) (fun _ => True) qa /\
  rsp_body late_r <> [] /\ ~ Explains exp_reads Should true qa (to_resp late_r).
Proof.
  split; [intros H; exact (od_must _ _ _ _ H ltac:(discriminate) ltac:(lia) eq_refl)|].
  split; [constructor; [reflexivity|contradiction|intros v []|intros _ a b v E; discriminate]|].
  split; [intros C; discriminate (C eq_refl I)|]. split; [now intros _ _|].
  split; [intros [_ N]; exact (N eq_refl eq_refl eq_refl)|].
  split; [split; [left;reflexivity|discriminate]|]. split; [discriminate|].
  intros E. specialize (E eq_refl ltac:(change (400 <= 408 < 600);lia) ltac:(discriminate)).
  discriminate.
Qed.

(** Index the field check by the actual client start and server generation.
    This adapter is for the single-slot schedule, no intervening arrival. *)
Definition audited server client t :=
  admitted server client t /\
  match nth_error t 0,nth_error t 2,nth_error t 3 with
  | Some (XcStart 0 q _ 0),Some (XsTake 0 (HFSeq.Idled _) 0 0 _ _),
      Some (XsAnswer 0 [g] true) =>
    tick 2 >= 30 /\ at_cut t 2 = [] /\ at_cut t 3 = [] /\
    fields_ok Should now (Some format) false q (ri_rsp g)
  | _,_,_ => False end.
Theorem changed server client :
  ~ audited server client stray_ /\
  (audited server client (used []) <-> server = false /\ client = false).
Proof.
  split.
  - intros [_ [_ [_ [_ [D _]]]]]. apply (proj1 old_fields).
    exact (origin_date_obeys Should Must _ _ _ I D).
  - split; [intros [A _]; now apply (proj1 (matrix _ _))|].
    intros H. split; [now apply (proj1 (matrix _ _))|].
    split; [apply Nat.le_refl|]. split; [reflexivity|]. split; [reflexivity|exact revised_fields].
Qed.

Theorem revised_desync : Desync (deeds1 (used [])).
Proof.
  right. right. left. refine (DA_none _ false 0 (length text) Over 0 0 _ _ _ _);
    [|split; [lia|apply Nat.ltb_lt; vm_compute; reflexivity]| |].
  - apply (H_reply (used []) packet true false); [vm_compute; now left|
      exists (B "GET"), CClose; exact timeout_text].
  - apply (H_unasked (used []) packet true false); vm_compute; tauto.
  - apply (H_used (used []) 0 0 (length text) true false 0);
      [vm_compute; now left|split; [lia|apply Nat.ltb_lt; vm_compute; reflexivity]].
Qed.
Theorem arrival_alone : ~ Desync (deeds1 (received [])).
Proof.
  exact (proj2 (fine_none_ _ _ _ _ (proj1 (proj2 revised)) ltac:(vm_compute;reflexivity))).
Qed.
