(** RFC 9110 §§2–4. Quantification across messages, rather than only
    checking one invocation of an encoder or decoder. Roles are local to
    the message. Element identifiers include extension-defined elements. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes HFContext HFUri HFResource HFOrigin.
Import ListNotations.

Section Send.
Context {Element Role : Type}.
Record rule := Rule {
  grammar : bytes -> Prop;
  role_allowed : Role -> bytes -> Prop
}.
Definition generates (rules : Element -> rule) (roles : Role -> Prop) e w :=
  grammar (rules e) w /\ exists r, roles r /\ role_allowed (rules e) r w.

Theorem wrong_role rules roles e w :
  (forall r, roles r -> ~ role_allowed (rules e) r w) ->
  ~ generates rules roles e w.
Proof. intros H [_ [r [A B]]]. exact (H r A B). Qed.

(** Support refers to lengths, not willingness to accept any message
    of that length. A field parsed only for forwarding may stay opaque. *)
Definition self_support (writes : Element -> bytes -> Prop)
    (can_process : Element -> nat -> Prop) :=
  forall e w, writes e w -> forall n, n <= length w -> can_process e n.
Definition bounded (limit : Element -> nat) e n := n <= limit e.
Theorem bound_exact writes limit :
  self_support writes (bounded limit) <->
  forall e w, writes e w -> length w <= limit e.
Proof.
  split; [intros H e w W; apply (H e w W); lia|].
  unfold self_support, bounded. intros H e w W n L. specialize (H e w W). lia.
Qed.
End Send.

Section Receive.
Context {Peer Answer : Type}.
(** A known peer deviation may be accommodated only for the affected
    implementation. Explicit error handling remains in force. *)
Inductive action := Normal (a : Answer) | Workaround (a : Answer)
                   | Recover (a : Answer) | Reject.
Record interpretation := Interpretation {
  valid : bytes -> Prop;
  ordinary : bytes -> Answer -> Prop;
  determined_fault : Peer -> bytes -> Prop;
  peer_adjustment : Peer -> bytes -> Answer -> Prop;
  usable : bytes -> Answer -> Prop;
  error_rule : bytes -> option (action -> Prop)
}.
Definition invalid_action spec w a :=
  match error_rule spec w with
  | Some required => required a
  | None => match a with Reject => True | Recover v => usable spec w v | _ => False end
  end.
Definition respond spec (p : Peer) w a :=
  (valid spec w /\
    match a with
    | Normal v => ordinary spec w v
    | Workaround v => determined_fault spec p w /\ peer_adjustment spec p w v
    | _ => False end) \/
  (~valid spec w /\ invalid_action spec w a).
Definition defensive lv spec p (safe : bytes -> action -> Prop) :=
  lv = Should -> forall w, exists a, respond spec p w a /\ safe w a.
Theorem specific_error spec p w a required :
  ~valid spec w -> error_rule spec w = Some required ->
  respond spec p w a -> required a.
Proof. intros I E [[V _]|[_ H]]; [contradiction|]. unfold invalid_action in H. now rewrite E in H. Qed.
Theorem optional_recovery spec p w v :
  ~valid spec w -> error_rule spec w = None -> usable spec w v ->
  respond spec p w Reject /\ respond spec p w (Recover v).
Proof.
  intros I E U. split; right; split; [exact I| |exact I|]; unfold invalid_action; rewrite E; auto.
Qed.
Theorem scoped spec p w a :
  valid spec w -> respond spec p w (Workaround a) -> determined_fault spec p w.
Proof. intros V [[_ [F _]]|[N _]]; tauto. Qed.
End Receive.

Definition connection_inference (secure dedicated assumes_same : bool) :=
  assumes_same = true -> secure = true /\ dedicated = true.
Definition cache_use (tunnelling active : bool) :=
  tunnelling = true -> active = false.
Theorem separate_requests secured :
  ~ connection_inference secured false true.
Proof. intros H. discriminate (proj2 (H eq_refl)). Qed.
Theorem cache_optional : cache_use false true /\ cache_use false false /\ ~cache_use true true.
Proof. unfold cache_use. intuition congruence. Qed.

Definition identifies {Resource : Type} lv (names : uref -> Resource -> Prop) :=
  lv = Should -> forall u v a b, names u a -> names v b -> Equivalent u v -> a = b.
Theorem normalized_resource {Resource} (names : uref -> Resource -> Prop) u i a b :
  identifies Should names -> names u a -> names (canonical i) b ->
  HttpUri false u -> ident_of u = Some i -> a = b.
Proof.
  intros H A B U E. apply (H eq_refl _ _ _ _ A B).
  exists i. split; [exact E|eapply canonical_ident; eauto].
Qed.
