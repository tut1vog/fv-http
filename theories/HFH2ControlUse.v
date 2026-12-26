(** RFC 9113 §10. Protocol-level implementation duties at the
    translation, cache, field-limit and compression interfaces. *)
From Stdlib Require Import List Arith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Fields HFH2Frames HFH2Control HFH2ControlSettings.
Import ListNotations.

(** Each forwarding decision records source provenance. Replacement
    fields are separately constructed, not a claim of unchanged relay. *)
Inductive rewrite := Remove | Preserve | Replace (out : list field).
Definition transformed (must_remove : field -> Prop) f act :=
  must_remove f -> act <> Preserve.
Definition emit (f : field) act :=
  match act with Remove => [] | Preserve => [f] | Replace xs => xs end.

Definition translate c k remove (choices : list (field * rewrite)) dst :=
  valid c k (map fst choices) /\
  Forall (fun entry => transformed remove (fst entry) (snd entry)) choices /\
  dst = flat_map (fun entry => emit (fst entry) (snd entry)) choices.

Theorem validation_before c k remove choices dst f act :
  translate c k remove choices dst -> In (f,act) choices -> minimal f = true.
Proof.
  intros [V _] I. pose proof (octets _ _ _ V) as A.
  rewrite Forall_forall in A. apply (cannot_waive (excuse c)).
  apply A. apply in_map_iff. exists (f,act). auto.
Qed.

Theorem never_preserved c k remove choices dst f :
  translate c k remove choices dst -> remove f -> ~ In (f,Preserve) choices.
Proof.
  intros [_ [A _]] M I. rewrite Forall_forall in A. exact (A _ I M eq_refl).
Qed.

(** In a shared deployment, the host and the tenant are distinct
    principals. Both checks concern the actual resource being pushed. *)
Definition tenant_policy {resource tenant : Type}
    (authorized sent : tenant -> resource -> Prop) :=
  forall t u, sent t u -> authorized t u.

Definition pushed_use (authoritative cached used : Prop) :=
  cached \/ used -> authoritative.

Theorem unauthorized_no_use cached used :
  pushed_use False cached used -> ~ cached /\ ~ used.
Proof. unfold pushed_use. tauto. Qed.

Inductive load_action := Continue | CalmStream | CalmConnection.
Definition reserved_budget (accepts justified : Prop) (bound : option nat) :=
  accepts -> bound <> None \/ justified.
Definition tracking (monitored bounded justified : Prop) :=
  (monitored /\ bounded) \/ justified.
Definition load_policy (excess_reserved suspicious : Prop) action :=
  match action with
  | Continue => True
  | CalmStream => excess_reserved
  | CalmConnection => suspicious
  end.

Theorem connection_choice excess :
  load_policy excess True CalmConnection /\ load_policy excess True Continue.
Proof. split; exact I. Qed.

Inductive oversized := Process | Reject431 | DiscardResponse.
Definition field_limit who local fs (decompressed closed : Prop) choice :=
  (decompressed \/ closed) /\
  match choice with
  | Process => True
  | Reject431 => who = Server /\ ~ enforce local fs
  | DiscardResponse => who = Client /\ ~ enforce local fs
  end.

Theorem cannot_skip who local fs choice :
  ~ field_limit who local fs False False choice.
Proof. unfold field_limit. tauto. Qed.

Theorem local_431 local fs :
  ~ enforce local fs -> field_limit Server local fs True False Reject431.
Proof. intros H. split; [left; exact I|auto]. Qed.

(** [separate] means distinct compression dictionaries by data source.
    [reliable] certifies provenance for every compressed content input. *)
Definition compression (secure compressed reliable mixed separate stream : Prop) :=
  ~ stream /\ (compressed -> reliable /\ (secure -> mixed -> separate)).

Theorem mixed_needs_separation reliable separate :
  compression True True reliable True separate False -> separate.
Proof. unfold compression. tauto. Qed.

Theorem no_generic_stream a b c d e :
  ~ compression a b c d e True.
Proof. unfold compression. tauto. Qed.

Theorem no_unknown_source a d e :
  ~ compression a True False d e False.
Proof. unfold compression. tauto. Qed.

Inductive kind := DataFrame | HeaderFrame | PromiseFrame.
Definition padding_policy k (original forwarded : nat) (justified : Prop) :=
  match k with
  | DataFrame => forwarded = original \/ justified
  | _ => True
  end.

Theorem may_drop_field_padding n :
  padding_policy HeaderFrame n 0 False /\ padding_policy PromiseFrame n 0 False.
Proof. split; exact I. Qed.

Theorem retain_data_by_default n m : padding_policy DataFrame n m False -> m = n.
Proof. intros [E|H]; [exact E|contradiction]. Qed.
