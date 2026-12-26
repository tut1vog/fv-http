(** RFC 9113 §§5.1-5.1.2. Local view of stream identifiers, lifecycle and
    concurrent streams. All frames are considered after the connection's
    field-block adjacency check, with END_STREAM applied after HEADERS. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From FvHttp Require Import Bytes HFH2Push HFH2Control HFH2ControlSettings.
Import ListNotations.

Definition owner i := if Nat.odd i then Client else Server.
Definition in_range (i : nat) := (0 < Z.of_nat i <= 2147483647)%Z.
Definition proper who i := in_range i /\ owner i = who.
Definition next_id who (seen : list nat) i :=
  proper who i /\ forall j, In j seen -> owner j = who -> j < i.

Theorem odd_client i : proper Client i -> Nat.Odd i.
Proof.
  intros [_ H]. apply Nat.odd_spec. unfold owner in H.
  destruct (Nat.odd i); [reflexivity|discriminate].
Qed.
Theorem even_server i : proper Server i -> Nat.Even i.
Proof.
  intros [_ H]. apply Nat.even_spec. unfold owner in H.
  rewrite <- Nat.negb_odd. destruct (Nat.odd i); [discriminate|reflexivity].
Qed.
Theorem zero_forbidden who : ~ proper who 0.
Proof. intros [[H _] _]. lia. Qed.
Theorem not_reused who seen i : next_id who seen i -> ~ In i seen.
Proof. intros [[_ E] N] I. specialize (N _ I E). lia. Qed.
Theorem larger who seen i j :
  next_id who (i :: seen) j -> proper who i -> i < j.
Proof. intros [_ H] [_ O]. apply H; auto. left. reflexivity. Qed.

Inductive direction := Local | Remote.
Definition initiator who dir := match dir with Local => who | Remote => other who end.

Inductive operation :=
| Headers (fin : bool)
| Data (fin : bool)
| Reserve
| Priority
| Update
| Reset.

Definition close_end s d :=
  match s,d with
  | Open,Local => HalfLocal
  | Open,Remote => HalfRemote
  | HalfRemote,Local | HalfLocal,Remote => Closed
  | _,_ => s end.
Definition ending s d (fin : bool) := if fin then close_end s d else s.

(** Reserve acts on the promised stream, not the parent. The parent
    checks, in particular PUSH_PROMISE role, appear in HFH2Push.
    [None] is forbidden locally. Peer violations are classified below. *)
Definition advance who s d op : option state :=
  match op with
  | Priority => Some s
  | Reset => match s with Idle | Closed => None | _ => Some Closed end
  | Update =>
      match s,d with
      | Open,_ | HalfLocal,_ | HalfRemote,_
      | ReservedLocal, Remote | ReservedRemote, Local => Some s
      | _,_ => None end
  | Reserve =>
      match s,initiator who d,d with
      | Idle,Server,Local => Some ReservedLocal
      | Idle,Server,Remote => Some ReservedRemote
      | _,_,_ => None end
  | Headers fin =>
      match s,d with
      | Idle,_ => match initiator who d with
                  | Client => Some (ending Open d fin)
                  | Server => None end
      | ReservedLocal,Local => Some (ending HalfRemote Local fin)
      | ReservedRemote,Remote => Some (ending HalfLocal Remote fin)
      | Open,_ | HalfLocal,Remote | HalfRemote,Local => Some (ending s d fin)
      | _,_ => None end
  | Data fin =>
      match s,d with
      | Open,_ | HalfLocal,Remote | HalfRemote,Local => Some (ending s d fin)
      | _,_ => None end
  end.

Theorem priority_anywhere who s d : advance who s d Priority = Some s.
Proof. reflexivity. Qed.
Theorem reset_idle who d : advance who Idle d Reset = None.
Proof. reflexivity. Qed.
Theorem reserved_local_send who op t :
  advance who ReservedLocal Local op = Some t ->
  (exists e, op = Headers e) \/ op = Reset \/ op = Priority.
Proof. destruct op; try discriminate; eauto. Qed.
Theorem reserved_local_receive who op t :
  advance who ReservedLocal Remote op = Some t ->
  op = Update \/ op = Reset \/ op = Priority.
Proof. destruct op; try discriminate; auto. Qed.
Theorem reserved_remote_send who op t :
  advance who ReservedRemote Local op = Some t ->
  op = Update \/ op = Reset \/ op = Priority.
Proof. destruct op; try discriminate; auto. Qed.
Theorem reserved_remote_receive who op t :
  advance who ReservedRemote Remote op = Some t ->
  (exists e, op = Headers e) \/ op = Reset \/ op = Priority.
Proof. destruct op; try discriminate; eauto. Qed.
Theorem half_local_restricted who op t :
  advance who HalfLocal Local op = Some t ->
  op = Update \/ op = Reset \/ op = Priority.
Proof. destruct op; try discriminate; auto. Qed.
Theorem half_remote_restricted who op t :
  advance who HalfRemote Remote op = Some t ->
  op = Update \/ op = Reset \/ op = Priority.
Proof. destruct op; try discriminate; auto. Qed.
Theorem closed_send who op t :
  advance who Closed Local op = Some t -> op = Priority /\ t = Closed.
Proof. destruct op; try discriminate. intros H. injection H as <-. auto. Qed.

Example immediate_half :
  advance Client Idle Local (Headers true) = Some HalfLocal /\
  advance Server Idle Remote (Headers true) = Some HalfRemote.
Proof. split; reflexivity. Qed.
Example response_after_request :
  advance Server HalfRemote Local (Headers true) = Some Closed /\
  advance Client HalfLocal Remote (Headers true) = Some Closed.
Proof. split; reflexivity. Qed.
Example push_closes :
  advance Server ReservedLocal Local (Headers true) = Some Closed /\
  advance Client ReservedRemote Remote (Headers true) = Some Closed.
Proof. split; reflexivity. Qed.

Definition active_state s :=
  match s with Open | HalfLocal | HalfRemote => true | _ => false end.

Record book := Book {
  seen : list nat;
  view : nat -> state
}.
Definition blank := Book [] (fun _ => Idle).

(** Only idle streams with the same initiator are implicitly closed.
    A PRIORITY frame on an idle stream does not allocate its ID. *)
Definition allocate (s t : state) :=
  match s,t with Idle,Idle => false | Idle,_ => true | _,_ => false end.

Definition write b i t :=
  let a := allocate (view b i) t in
  Book (if a then i :: seen b else seen b)
    (fun j =>
      if j =? i then t
      else if a && (j <? i) && Bool.eqb (Nat.odd j) (Nat.odd i) then
        match view b j with Idle => Closed | s => s end
      else view b j).

Theorem write_here b i t : view (write b i t) i = t.
Proof. cbn [view write]. rewrite Nat.eqb_refl. reflexivity. Qed.

Theorem skipped b i t j :
  allocate (view b i) t = true -> j < i -> owner j = owner i ->
  view b j = Idle -> view (write b i t) j = Closed.
Proof.
  intros A L O I. cbn [view write]. rewrite A, I.
  assert (F : (j =? i) = false) by (apply Nat.eqb_neq; lia).
  apply Nat.ltb_lt in L. rewrite F,L. unfold owner in O.
  destruct (Nat.odd j), (Nat.odd i); try discriminate; reflexivity.
Qed.

Theorem active_preserved b i t j :
  i <> j -> active_state (view b j) = true -> view (write b i t) j = view b j.
Proof.
  intros N A. cbn [view write]. rewrite (proj2 (Nat.eqb_neq _ _) (not_eq_sym N)).
  destruct (_ && _); [destruct (view b j); try discriminate|]; reflexivity.
Qed.

Definition count_for who b :=
  length (filter (fun j => Bool.eqb (Nat.odd j) (match who with Client => true | Server => false end)
                            && active_state (view b j)) (seen b)).

Definition enters s t := active_state s = false /\ active_state t = true.
Definition space v b i t := enters (view b i) t -> may_start v (count_for (owner i) b).

Definition identifier who d b i t :=
  in_range i /\
  (allocate (view b i) t = true -> next_id (initiator who d) (seen b) i).

(** Endpoint projection alone does not observe the intermediate state
    after HEADERS but before END_STREAM. Use transition for admission. *)
Inductive endpoint_step who v (b : book) d i op : book -> Prop :=
| Take t :
    advance who (view b i) d op = Some t ->
    identifier who d b i t ->
    space v b i t ->
    endpoint_step who v b d i op (write b i t).

Definition activation who v b d i op :=
  match op with
  | Headers _ => forall t, advance who (view b i) d (Headers false) = Some t ->
                  space v b i t
  | _ => True
  end.

Definition transition who v b d i op n :=
  endpoint_step who v b d i op n /\ activation who v b d i op.

Theorem reserve_exempt v b i : space v b i ReservedLocal /\ space v b i ReservedRemote.
Proof. unfold space, enters. cbn [active_state]. intuition discriminate. Qed.

Theorem no_over_limit who v b d i op next :
  transition who v b d i op next ->
  enters (view b i) (view next i) ->
  may_start v (count_for (owner i) b).
Proof. intros [T _]. inversion T; subst. rewrite write_here. auto. Qed.

Theorem unique_seen who v b d i op next :
  transition who v b d i op next -> NoDup (seen b) -> NoDup (seen next).
Proof.
  intros [T _] N. inversion T as [t A [_ ID] S]; subst. cbn [write seen].
  destruct (allocate (view b i) t) eqn:E; [|exact N].
  constructor; [apply (not_reused _ _ _ (ID eq_refl))|exact N].
Qed.

Inductive history who : book -> book -> Prop :=
| Start b : history who b b
| Go b c n v d i op :
    history who b c -> transition who v c d i op n -> history who b n.

Theorem history_unique who b : history who blank b -> NoDup (seen b).
Proof. intros H. remember blank as a. induction H; subst; [constructor|].
  eapply unique_seen; eauto. Qed.

Theorem closed_terminal who v b d i op next j :
  view b j = Closed -> transition who v b d i op next -> view next j = Closed.
Proof.
  intros C [H _]. inversion H as [t A _ _]; subst.
  destruct (Nat.eq_dec j i) as [->|N].
  - rewrite C in A. rewrite write_here. destruct op; cbn [advance] in A; congruence.
  - cbn [view write]. rewrite (proj2 (Nat.eqb_neq _ _) N), C.
    destruct (_ && _); reflexivity.
Qed.

Theorem stays_closed who b next j :
  history who b next -> view b j = Closed -> view next j = Closed.
Proof. intros P I. induction P as [a|a c n v d i op H IH T]; [assumption|]. exact (closed_terminal _ _ _ _ _ _ _ _ (IH I) T). Qed.
