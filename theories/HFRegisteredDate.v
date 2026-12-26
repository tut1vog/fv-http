(** RFC 9110 §§9.2.1, 13.1.1 and 13.1.4. Keep the registered-method
    check on the civil-clock path even outside the year-only domain. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Grammar Spec Conditional Cache CacheMore
  HFContext HFConditional HFConditionalDate HFProcessing HFProcessingDate
  HFMethod HFCacheAdmission.

Definition processing reg now lv x q o :=
  ProcessingAt now lv x q o /\
  forall r, o = OAlready r ->
    c_safe (classify reg (req_method q)) = false /\
    (is_standard_method (req_method q) = true \/ exists p, reg (req_method q) = Some p).

Theorem compatible_case reg now lv x q o :
  compatible now x q ->
  (processing reg now lv x q o <-> registered_processing reg lv x q o).
Proof.
  intros C. unfold processing,registered_processing.
  now rewrite (compatible_processing now lv x q o C).
Qed.

Theorem safe reg now lv x q r :
  c_safe (classify reg (req_method q)) = true ->
  ~ processing reg now lv x q (OAlready r).
Proof. intros S [_ H]. destruct (H r eq_refl). congruence. Qed.

Theorem unknown reg now lv x q r :
  is_standard_method (req_method q) = false -> reg (req_method q) = None ->
  ~ processing reg now lv x q (OAlready r).
Proof.
  intros M U [_ H]. destruct (H r eq_refl) as [_ [E|[p E]]]; congruence.
Qed.

Theorem standard reg now lv x q o :
  is_standard_method (req_method q) = true ->
  (processing reg now lv x q o <-> ProcessingAt now lv x q o).
Proof.
  intros S. split; [intros [P _]; exact P|]. intros P. split; [exact P|].
  intros r ->. split; [|auto]. unfold classify. rewrite S.
  change (negb (state_changing (req_method q)) = false).
  inversion P; subst. match goal with E : state_changing _ = true |- _ => now rewrite E end.
  match goal with R : RangeResult _ _ _ _ (OAlready _) |- _ => inversion R end.
Qed.
