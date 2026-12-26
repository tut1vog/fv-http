(** RFC 9114 §7.2.4. A peer's advertised settings describe that
    direction only. A missing maximum field-section size means unlimited.
    The separate SETTINGS frame state distinguishes a received empty
    SETTINGS from no SETTINGS at all. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFH3ControlWire HFH3Fields.
Import ListNotations.

Definition prohibited_setting id := In id [2;3;4;5].
Definition grease id := exists n, id = reserved_type n.
Definition base_setting id := In id [1;6;7].
Definition implemented (extension : nat -> Prop) id :=
  base_setting id \/ (~ grease id /\ ~ prohibited_setting id /\ id <> 0 /\ extension id).

(** Advisory inclusion is independent of the two hard prohibitions. *)
Definition send_settings (pairs : settings_list) (why : Prop) :=
  NoDup (map fst pairs) /\
  (forall i v, In (i,v) pairs -> ~ prohibited_setting i) /\
  ((exists i v, In (i,v) pairs /\ grease i) \/ why).

Theorem never_repeat pairs why :
  send_settings pairs why -> NoDup (map fst pairs).
Proof. intros [N _]. exact N. Qed.
Theorem forbidden_not_sent pairs why i v :
  send_settings pairs why -> prohibited_setting i -> ~ In (i,v) pairs.
Proof. intros [_ [F _]] P I. exact (F _ _ I P). Qed.

(** Lookup is deliberately relational on malformed, duplicate inputs.
    The RFC permits rejecting duplicate IDs and does not choose a winner
    when the recipient continues. Unknown keys do not affect the view. *)
Definition parameters := nat -> option nat.
Definition default_value (i : nat) :=
  match i with 1 | 7 => Some 0 | _ => None end.
Definition values (pairs : settings_list) i :=
  map snd (filter (fun p => fst p =? i) pairs).
Definition interpreted ext defaults pairs (view : parameters) :=
  forall i,
    (implemented ext i ->
       match values pairs i with
       | [] => view i = defaults i
       | v :: vs => In (view i) (map (@Some nat) (v :: vs))
       end) /\
    (~ implemented ext i -> view i = defaults i).

Inductive settings_result := Applied (view : parameters) | SettingsError.
Inductive process_settings ext defaults pairs : settings_result -> Prop :=
| forbidden_parameter i v :
    In (i,v) pairs -> prohibited_setting i ->
    process_settings ext defaults pairs SettingsError
| duplicate_parameter :
    ~ NoDup (map fst pairs) ->
    process_settings ext defaults pairs SettingsError
| install view :
    (forall i v, In (i,v) pairs -> ~ prohibited_setting i) ->
    interpreted ext defaults pairs view ->
    process_settings ext defaults pairs (Applied view).

Theorem no_reserved_extension ext i :
  grease i -> ~ implemented ext i.
Proof.
  intros G [H|[N _]]; [|contradiction].
  destruct G as [n ->]. unfold base_setting, reserved_type in H. cbn [In] in H.
  intuition lia.
Qed.

Theorem unknown_ignored ext defaults pairs view i :
  process_settings ext defaults pairs (Applied view) ->
  ~ implemented ext i -> view i = defaults i.
Proof. intros P N. inversion P as [| |? _ S]; subst. exact (proj2 (S i) N). Qed.

Theorem grease_ignored ext defaults pairs view n :
  process_settings ext defaults pairs (Applied view) ->
  view (reserved_type n) = defaults (reserved_type n).
Proof.
  intros P. eapply unknown_ignored; [exact P|apply no_reserved_extension; exists n; reflexivity].
Qed.

Theorem no_prohibited ext defaults pairs view i v :
  process_settings ext defaults pairs (Applied view) ->
  prohibited_setting i -> ~ In (i,v) pairs.
Proof. intros P B I. inversion P as [| |? K _]; subst. exact (K _ _ I B). Qed.

Theorem definite_value ext defaults pairs view i v :
  process_settings ext defaults pairs (Applied view) ->
  implemented ext i -> values pairs i = [v] -> view i = Some v.
Proof.
  intros P I E. inversion P as [| |? _ S]; subst.
  specialize (S i). destruct S as [K _]. specialize (K I). rewrite E in K.
  cbn in K. intuition congruence.
Qed.

Definition field_advice (peer : parameters) fs := peer_advice (peer 6) fs.

(** An early-data client starts with its stored values, or defaults.
    Once SETTINGS has arrived, omitted keys get defaults, not old values. *)
Inductive start_mode := OneRTT | ZeroRTT (stored : option parameters).
Definition initial mode (defaults : parameters) :=
  match mode with ZeroRTT (Some old) => old | _ => defaults end.
Definition current mode defaults (arrived : option parameters) :=
  match arrived with Some p => p | None => initial mode defaults end.

Definition send_permitted {A : Type} (valid : parameters -> A -> Prop)
    mode defaults arrived item :=
  valid (current mode defaults arrived) item.

Theorem switched {A : Type} (valid : parameters -> A -> Prop)
    mode defaults p item :
  send_permitted valid mode defaults (Some p) item <-> valid p item.
Proof. reflexivity. Qed.

Theorem remembered {A : Type} (valid : parameters -> A -> Prop)
    old defaults item :
  send_permitted valid (ZeroRTT (Some old)) defaults None item <-> valid old item.
Proof. reflexivity. Qed.

Theorem fallback {A : Type} (valid : parameters -> A -> Prop)
    defaults item :
  send_permitted valid (ZeroRTT None) defaults None item <-> valid defaults item.
Proof. reflexivity. Qed.

Definition timely_settings (transport_ready waits_for_peer sent_immediately : Prop) :=
  ~ waits_for_peer /\ (transport_ready -> sent_immediately).
Definition initial_progress (use_initial indefinite_wait process_datagrams
    why_initial why_wait why_process : Prop) :=
  (use_initial \/ why_initial) /\ (~ indefinite_wait \/ why_wait) /\
  (process_datagrams \/ why_process).
Definition save_settings (saved exception : Prop) := saved \/ exception.

(** Compatibility quantifies over the entire set of possible client
    actions, not only the payload actually observed by a server. *)
Definition compatible {A : Type} (valid : parameters -> A -> Prop) old fresh :=
  forall item, valid old item -> valid fresh item.

Definition resume_allowed {A : Type} (valid : parameters -> A -> Prop)
    old fresh (can_determine accepted : Prop) :=
  accepted -> can_determine /\ compatible valid old fresh.

Definition includes_nondefault ext (defaults p : parameters) pairs :=
  forall i, implemented ext i -> p i <> defaults i -> values pairs i <> [].

Definition resumption_check {A : Type} (valid : parameters -> A -> Prop)
    ext defaults old fresh pairs :=
  compatible valid old fresh /\ includes_nondefault ext defaults old pairs.

Definition resumption_error {A : Type} (valid : parameters -> A -> Prop)
    ext defaults old fresh pairs (accepted : Prop) :=
  accepted /\ ~ resumption_check valid ext defaults old fresh pairs.

Theorem no_uncertain_early {A : Type} (valid : parameters -> A -> Prop)
    old fresh accepted :
  resume_allowed valid old fresh False accepted -> ~ accepted.
Proof. unfold resume_allowed. tauto. Qed.

Theorem reduced_limit {A : Type} (valid : parameters -> A -> Prop)
    ext defaults old fresh pairs item :
  valid old item -> ~ valid fresh item ->
  resumption_error valid ext defaults old fresh pairs True.
Proof.
  intros O N. split; [exact I|]. intros [C _]. exact (N (C item O)).
Qed.

Theorem missing_nondefault {A : Type} (valid : parameters -> A -> Prop)
    ext defaults old fresh pairs i :
  implemented ext i -> old i <> defaults i -> values pairs i = [] ->
  resumption_error valid ext defaults old fresh pairs True.
Proof.
  intros K D E. split; [exact I|]. intros [_ P]. exact (P i K D E).
Qed.

(** The registry also reserves zero. No HTTP/2 setting with that ID
    is defined by RFC 9113 §6.5.2. Keep the broader registry reading
    explicit pending disposition of EID 8999. *)
Inductive reservation_scope := DefinedInH2 | RegistryRow.
Definition zero_present pairs := exists v, In (0,v) (pairs : settings_list).
Definition send_under scope pairs why :=
  send_settings pairs why /\ (scope = RegistryRow -> ~zero_present pairs).
Definition receive_under scope ext base pairs out :=
  match scope with
  | DefinedInH2 => process_settings ext base pairs out
  | RegistryRow =>
      (zero_present pairs /\ out = SettingsError) \/
      (~zero_present pairs /\ process_settings ext base pairs out)
  end.
Theorem zero_no_meaning ext : ~implemented ext 0.
Proof. unfold implemented,base_setting. cbn. intuition discriminate. Qed.
Theorem zero_ignored ext base v :
  receive_under DefinedInH2 ext base [(0,v)] (Applied base).
Proof.
  apply install.
  - intros i n [E|[]]. injection E as <- <-. unfold prohibited_setting. cbn. intuition discriminate.
  - intros [|i]; split; intros H; try reflexivity. now destruct (zero_no_meaning _ H).
Qed.
Theorem zero_not_fatal ext base v :
  ~receive_under DefinedInH2 ext base [(0,v)] SettingsError.
Proof.
  intros H. inversion H as [i n I P|D|]; subst.
  - destruct I as [E|[]]. injection E as <- <-. unfold prohibited_setting in P.
    cbn in P. intuition discriminate.
  - apply D. constructor; [cbn;auto|constructor].
Qed.
Theorem registry_zero ext base pairs out :
  zero_present pairs ->
  (receive_under RegistryRow ext base pairs out <-> out = SettingsError).
Proof. cbn [receive_under]. tauto. Qed.
Theorem other_ids ext base pairs out :
  ~zero_present pairs ->
  (receive_under RegistryRow ext base pairs out <-> receive_under DefinedInH2 ext base pairs out).
Proof. cbn [receive_under]. tauto. Qed.
