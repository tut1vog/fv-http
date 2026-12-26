(** RFC 9110 §16. Registration obligations concern extension authors
    and registries. They are not grounds for rejecting an unregistered
    but syntactically valid field at a recipient. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec HFUri HFContext HFAuth.
Import ListNotations String.StringSyntax.

Record specification := SpecRef { reference : bytes; present : reference <> [] }.
Record method_entry := Method {
  method_name : bytes; safe : bool; idempotent : bool; method_spec : specification
}.
Definition method_ok r :=
  matches token (method_name r) /\ (safe r = true -> idempotent r = true).

Record status_entry := Status {
  code : nat; description : bytes; status_spec : specification
}.
Definition status_ok r := 100 <= code r < 600 /\ description r <> [].

Inductive standing := Permanent | Provisional | Deprecated | Obsoleted.
Record field_entry := Field {
  field_name : bytes; state : standing; documents : list specification;
  comments : option bytes
}.
Definition registration_name :=
  RSeq ALPHA (RStar (RAlts [ALPHA; DIGIT; RChar x2d])).
Definition design_name :=
  RSeq ALPHA (RStar (RAlts [ALPHA; DIGIT; RChar x2d; RChar x2e])).
Definition design lv n := matches token n /\ (lv = Should -> matches design_name n).
Definition field_ok lv r :=
  matches token (field_name r) /\
  (state r <> Provisional -> documents r <> []) /\
  (lv = Should -> matches registration_name (field_name r)).
Example different_advice :
  matchb design_name (B "App.Key") = true /\
  matchb registration_name (B "App.Key") = false /\
  matchb token (B "App.Key") = true.
Proof. vm_compute. split; [reflexivity|split; reflexivity]. Qed.

Record auth_entry := Auth {
  scheme : bytes; auth_spec : specification; notes : option bytes
}.
Definition auth_ok r := matches token (scheme r).
(** Hold credentials database, configuration and time fixed. Vary only
    remembered HTTP requests. A scheme can use a realm to partition
    access, never as a parameter with unrelated semantics. *)
Definition independent {Decision : Type}
    (authenticates : list request -> request -> Decision) :=
  forall prior q, authenticates prior q = authenticates [] q.
Theorem same_input {Decision : Type} (a : list request -> request -> Decision) :
  independent a -> forall h k q, a h q = a k q.
Proof. intros I h k q. rewrite (I h q),(I k q). reflexivity. Qed.
Inductive purpose := ProtectionSpace | SchemeSpecific.
Definition reserved (meaning : bytes -> purpose) :=
  forall n, lower n = s_realm -> meaning n = ProtectionSpace.
Theorem mixed_case meaning : reserved meaning -> meaning (B "ReAlM") = ProtectionSpace.
Proof. intros H. apply H. reflexivity. Qed.

Record named_entry := Named {
  name : bytes; summary : bytes; document : specification
}.
Definition range_unit r := matches token (name r) /\ summary r <> [].
Definition transformation := bytes -> bytes -> Prop.
Definition coding (transfer : bytes -> transformation -> Prop)
    (representation_coding : transformation -> Prop) r (t : transformation) :=
  matches token (name r) /\ summary r <> [] /\ representation_coding t /\
  forall k u, transfer k u -> lower (name r) = lower k ->
    forall i o, t i o <-> u i o.
Theorem overlap transfer purpose_ok r t k u i o :
  coding transfer purpose_ok r t -> transfer k u -> lower (name r) = lower k ->
  t i o -> u i o.
Proof. intros [_ [_ [_ H]]] E N. apply (H k u E N). Qed.

(** Admission procedure, distinct from the contents of a submission. *)
Inductive registry := Methods | Codes | Fields | Authentication | Units | Codings | Protocols.
Inductive procedure := IETFReview | ExpertReview | FirstCome.
Definition review reg :=
  match reg with Fields => ExpertReview | Protocols => FirstCome | _ => IETFReview end.

Record upgrade := Protocol {
  spelling : bytes; party : bytes; contact : bytes;
  specs : list specification; versions : option (list bytes)
}.
Definition upgrade_ok lv p :=
  matches token (spelling p) /\ party p <> [] /\ contact p <> [] /\
  match versions p with None => lv <> Should | Some vs => Forall (matches token) vs end.
Definition key p := lower (spelling p).
Definition current registry p :=
  exists newer older, registry = newer ++ p::older /\ forall q, In q newer -> key q <> key p.
Definition fresh registry p := forall q, In q registry -> key q <> key p.
Inductive change := Register | Amend (who : bytes) | ReassignByIESG.
Definition reassigned p owner :=
  Protocol (spelling p) owner (contact p) (specs p) (versions p).
Inductive record_change lv (log : list upgrade) : change -> list upgrade -> Prop :=
| register p : upgrade_ok lv p -> fresh log p -> record_change lv log Register (p::log)
| amend p q : current log p -> key p = key q -> upgrade_ok lv q ->
    record_change lv log (Amend (party p)) (q::log)
| reassign p owner : current log p -> owner <> [] ->
    record_change lv log ReassignByIESG (reassigned p owner::log).

Theorem retained lv log action result :
  record_change lv log action result -> exists p, result = p::log.
Proof. intros H. inversion H; subst; eauto. Qed.
Theorem never_reused lv log action result p q :
  record_change lv log action result -> In p log -> key p = key q -> ~fresh result q.
Proof.
  intros H I E F. destruct (retained _ _ _ _ H) as [r ->]. exact (F p (or_intror I) E).
Qed.
Theorem authorized lv log actor result :
  record_change lv log (Amend actor) result -> exists p, current log p /\ party p = actor.
Proof. intros H. inversion H; subst; eauto. Qed.
