(** Accepted early data only. The HTTP/3 and QPACK layers can identify
    distinct faults in the same SETTINGS frame. Preserve both diagnoses.
    Wire selection below is an implementation policy on simultaneous
    errors, not an additional precedence rule. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import HFH3ControlWire HFH3ControlSettings HFH3SessionPolicy
  HFH3Shutdown HFQpackTable HFQpackBridge.
From FvHttp Require HFQpackAudit.
Import ListNotations.

Definition capacity pairs (fresh : parameters) :=
  match values pairs 1 with [] => None | _ => fresh 1 end.
Section Accepted.
Context {A : Type} (valid : parameters -> A -> Prop)
  (ext : nat -> Prop) (old fresh : parameters) (pairs : settings_list).
Definition installed := process_settings ext default_value pairs (Applied fresh).
Definition general := resumption_check valid ext default_value old fresh pairs.
Definition compression :=
  HFQpackAudit.server_setting (setting old 1) (capacity pairs fresh).
Definition compliant := installed /\ general /\ compression.
Definition diagnostic code :=
  (code = wire_code Settings /\ ~general) \/
  (code = error_code DecoderStreamError /\ ~compression).
Definition shutdown code notice events live :=
  installed /\ diagnostic code /\ closing code notice events live.

Theorem current_values :
  installed -> includes_nondefault ext default_value fresh pairs.
Proof.
  intros I i K N E. inversion I as [| |v _ V]; subst.
  specialize (V i). destruct V as [H _]. specialize (H K). rewrite E in H. contradiction.
Qed.
Theorem changed_capacity n :
  old 1 = Some (S n) -> capacity pairs fresh <> old 1 ->
  diagnostic 514 /\ ~ compliant.
Proof.
  intros O N. assert (F : ~compression).
  { unfold compression,HFQpackAudit.server_setting,setting. rewrite O in *.
    intros C. apply N,C. discriminate. }
  split; [right; split; [reflexivity|assumption]|unfold compliant;tauto].
Qed.
Theorem both_codes n :
  old 1 = Some (S n) -> values pairs 1 = [] ->
  diagnostic 265 /\ diagnostic 514.
Proof.
  intros O M. split.
  - left. split; [reflexivity|]. intros [_ R]. apply (R 1).
    + left. now left.
    + rewrite O. discriminate.
    + exact M.
  - assert (N : capacity pairs fresh <> old 1) by (unfold capacity;rewrite M,O;discriminate). exact (proj1 (changed_capacity n O N)).
Qed.
Theorem no_error : installed -> (compliant <-> general /\ compression).
Proof. unfold compliant. tauto. Qed.
Theorem exact_capacity n :
  compliant -> old 1 = Some (S n) ->
  values pairs 1 <> [] /\ fresh 1 = Some (S n).
Proof.
  intros [_ [_ C]] O. unfold compression,HFQpackAudit.server_setting,setting in C.
  rewrite O in C. specialize (C ltac:(discriminate)). unfold capacity in C.
  destruct (values pairs 1); [discriminate|split; congruence].
Qed.
Theorem stop code notice events live :
  shutdown code notice events live ->
  (code = 265 \/ code = 514) /\ live = [] /\ exists p, In (p,ConnectionClose code) events.
Proof.
  intros [_ [D C]]. split; [destruct D as [[-> _]|[-> _]]; auto|exact (closed_all _ _ _ _ C)].
Qed.
End Accepted.
