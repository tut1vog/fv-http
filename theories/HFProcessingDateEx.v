(** A concrete call across the RFC 850 threshold. *)
From Stdlib Require Import List Arith.
From FvHttp Require Import Conditional HFContext HFConditionalDateEx HFProcessing HFProcessingDate.
Import ListNotations.

Definition base_reply := mkResp 200 [] [].

Example civil_response :
  let x := origin base_reply (stamp 2000) in
  let q := query s_if_modified_since in
  (exists r, exec x q [] base_reply = ONotModified r) /\
  execAt clock x q [] base_reply = OPerform base_reply /\
  ProcessingAt clock Should x q (OPerform base_reply) /\
  forall r, ~ ProcessingAt clock Should x q (ONotModified r).
Proof.
  assert (P : stamp 1975 < stamp 2000) by (apply stamp_increase, Nat.ltb_lt; reflexivity).
  assert (F : stamp 2000 <= stamp 2075) by
    (apply Nat.lt_le_incl, stamp_increase, Nat.ltb_lt; reflexivity).
  destruct (modified_change base_reply (stamp 2000) P F) as [O A].
  destruct (changed_response _ _ _ [] base_reply A O eq_refl) as [E R].
  split; [eexists; exact E|exact R].
Qed.
