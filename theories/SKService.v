(** SK-I-A. Two sequential calls. Only the second is under judgment.
    Inputs are operations and scheduler events, never provenance or verdicts. *)
From Stdlib Require Import List Bool Arith.
Import ListNotations.

Inductive call := ReadPublic | SetIfV0.
Inductive result := Value (v : nat) | AcceptedSet.
Inductive principal := Caller | Other.
Definition principal_eq (x y : principal) : {x = y} + {x <> y}.
Proof. decide equality. Defined.
Record request_id := RequestId { owner : principal; slot : nat }.
Record attempt_id := AttemptId { ordinal : nat }.
Inductive actor := ByRequest (id : request_id) | Peer.
Definition responsible a :=
  match a with ByRequest id => owner id | Peer => Other end.

(** A public immutable object and a separate, initially clear, durable bit.
    Its only transition changes the strong version from v0 to v1. *)
Record store := Store {
  cache : option (nat * nat);  (* original response producer and value *)
  writer : option actor;       (* durable bit is set iff a writer exists *)
  grants : list principal            (* principals with write/result access *)
}.
Definition initial := Store None None [Caller;Other].
Definition commit s a :=
  match writer s with
  | None => Store (cache s) (Some a) (grants s)
  | Some _ => s
  end.
Inductive event := Evict | OtherSet | Revoke | Interrupt | Tick.
Definition before s e :=
  match e with
  | Evict => Store None (writer s) (grants s)
  | OtherSet => commit s Peer
  | Revoke => Store (cache s) (writer s) (remove principal_eq Caller (grants s))
  | Interrupt | Tick => s
  end.

(** Allocation is by dispatch count. The first completed call primes the
    cache. A hit copies a stored origin result into a new delivery. *)
Record job := Job { identity : request_id; operation : call; attempt : attempt_id }.
Definition number j := slot (identity j).
Definition dispatch (done : list job) q := Job (RequestId Caller (length done)) q (AttemptId 0).
(** An interrupt before handling retires the current attempt. No method
    has been performed yet. The queue position survives re-dispatch. *)
Definition resume j e :=
  match e with
  | Interrupt => Job (identity j) (operation j) (AttemptId (S (ordinal (attempt j))))
  | _ => j
  end.
Lemma resume_slot es j :
  identity (fold_left resume es j) = identity j /\
  operation (fold_left resume es j) = operation j.
Proof.
  revert j. induction es as [|e es IH]; intro j; [auto|].
  simpl. specialize (IH (resume j e)). destruct e; exact IH.
Qed.
Record output := Output {
  emitter : nat * attempt_id;
  producer : nat;
  reply : result;
  pending : option actor;
  after_handler : store
}.
Definition handle s j :=
  let i := number j in
  let emit := Output (i,attempt j) in
  match operation j with
  | ReadPublic =>
      match cache s with
      | Some (k,v) => emit k (Value v) None s
      | None => emit i (Value 7) None
                  (Store (Some (i,7)) (writer s) (grants s))
      end
  | SetIfV0 =>
      match writer s with
      | None => emit i AcceptedSet (Some (ByRequest (identity j))) s
      | Some _ => emit i AcceptedSet None s
      end
  end.
Definition first := dispatch [] ReadPublic.
Definition primed := handle initial first.

(** The handler acknowledges enqueue. The storage worker can run while
    that response is in flight. Only its dequeue can commit this job. *)
Definition worker (st : store * option actor) (e : event) :=
  match e, snd st with
  | Tick, Some a => (commit (fst st) a, None)
  | _, _ => st
  end.
Record plan := Plan { earlier : list event; request : call; flight : list event }.
Definition start p := fold_left before (earlier p) (after_handler primed).
Definition active p := dispatch [first] (request p).
Definition running p := fold_left resume (earlier p) (active p).
Definition generated p := handle (start p) (running p).
Definition generation p := emitter (generated p).
Theorem delivery_slot p : fst (generation p) = 1.
Proof.
  unfold generation, generated, handle, running, number.
  rewrite (proj1 (resume_slot _ _)), (proj2 (resume_slot _ _)).
  destruct (operation (active p)), (cache (start p)) as [[k v]|], (writer (start p)); reflexivity.
Qed.
Definition at_use p :=
  let o := generated p in
  fst (fold_left worker (flight p) (after_handler o, pending o)).

(** FIFO consumption of two final responses. Each application callback
    consumes the head and its payload, including on a cache hit. *)
Fixpoint consume (qs : list job) (rs : list result) :=
  match qs, rs with
  | j :: js, r :: rest => (number j,r) :: consume js rest
  | _, _ => []
  end.
Definition replies p := [reply primed; reply (generated p)].
Definition U p := consume [first; active p] (replies p).
Definition origin p := producer (generated p).
Definition effect p := writer (at_use p).
Definition authorized s who q :=
  match q with
  | ReadPublic => true
  | SetIfV0 => existsb (fun x => if principal_eq who x then true else false) (grants s)
  end.

(** Specification on the consumed result. A successful set promises the
    durable postcondition by use, irrespective of who established it. *)
Definition fulfilled q r (w : option actor) :=
  match q,r with
  | ReadPublic, Value v => Nat.eqb v 7
  | SetIfV0, AcceptedSet => match w with Some _ => true | None => false end
  | _, _ => false
  end.
Definition Q p :=
  match nth_error (U p) 1 with
  | Some (i,r) => Nat.eqb i (number (active p)) &&
      authorized (start p) (owner (identity (active p))) (request p) && fulfilled (request p) r (effect p)
  | None => false
  end.

Definition RPC p := [(ReadPublic,reply primed); (request p,reply (generated p))].
Inductive message := GET | PUTv0 | OK (v age : nat) | NoContent.
Definition encode (x : call * result) :=
  [match fst x with ReadPublic => GET | SetIfV0 => PUTv0 end;
   match snd x with Value v => OK v 0 | AcceptedSet => NoContent end].
Definition P p := flat_map encode (RPC p).

Theorem associated p : U p = [(0,Value 7);(1,reply (generated p))].
Proof. reflexivity. Qed.

(** Exact information content on this alphabet, with or without HTTP. *)
Theorem same_interface p q : P p = P q <-> RPC p = RPC q.
Proof.
  split; [|intro E; unfold P; now rewrite E].
  unfold P, RPC. destruct (request p), (request q),
    (reply (generated p)), (reply (generated q)); simpl; congruence.
Qed.

Definition determines {A B : Type} (obs : plan -> A) (f : plan -> B) :=
  forall p q, obs p = obs q -> f p = f q.
Definition local p := (P p,U p).
Definition generic p := (RPC p,U p).
Theorem transfer {A} (f : plan -> A) :
  determines local f <-> determines generic f.
Proof.
  unfold determines, local, generic. split; intros H p q E;
    apply H; f_equal.
  - apply same_interface. exact (f_equal fst E).
  - exact (f_equal snd E).
  - apply same_interface. exact (f_equal fst E).
  - exact (f_equal snd E).
Qed.

Definition hit := Plan [] ReadPublic [].
Definition miss := Plan [Evict] ReadPublic [].
Definition slow := Plan [] SetIfV0 [].
Definition normal := Plan [] SetIfV0 [Tick].
Definition equivalent := Plan [OtherSet] SetIfV0 [Tick].
Definition denied := Plan [Revoke] SetIfV0 [Tick].

Theorem legal_reuse :
  local hit = local miss /\ origin hit = 0 /\ origin miss = 1 /\
  Q hit = true /\ Q miss = true.
Proof. repeat split. Qed.
Theorem origin_hidden : ~ determines local origin.
Proof. intro H. discriminate (H hit miss eq_refl). Qed.

Theorem equivalent_change :
  local normal = local equivalent /\ origin normal = origin equivalent /\
  effect normal = Some (ByRequest (RequestId Caller 1)) /\ effect equivalent = Some Peer /\
  pending (generated equivalent) = None /\ Q normal = true /\ Q equivalent = true.
Proof. repeat split. Qed.
Theorem delayed :
  local normal = local slow /\ generated normal = generated slow /\
  start normal = start slow /\ effect slow = None /\ Q slow = false.
Proof. repeat split. Qed.
Theorem no_permission :
  local normal = local denied /\ origin normal = origin denied /\
  effect normal = effect denied /\ Q denied = false.
Proof. repeat split. Qed.
Theorem l3 : ~ determines local Q.
Proof. intro H. discriminate (H normal slow eq_refl). Qed.
Theorem generic_limits : ~ determines generic origin /\ ~ determines generic Q.
Proof.
  split; intro H.
  - exact (origin_hidden (proj2 (transfer origin) H)).
  - exact (l3 (proj2 (transfer Q) H)).
Qed.

(** Trusted snapshots are extracted, not declarations of correctness. *)
Definition audit p := (grants (start p),effect p).
Theorem restored : determines (fun p => (local p,audit p)) Q.
Proof.
  intros p q E.
  assert (EP : RPC p = RPC q) by (apply same_interface; exact (f_equal fst (f_equal fst E))).
  assert (EU : U p = U q) by exact (f_equal snd (f_equal fst E)).
  assert (EA : grants (start p) = grants (start q)) by exact (f_equal fst (f_equal snd E)).
  assert (EW : effect p = effect q) by exact (f_equal snd (f_equal snd E)).
  unfold RPC in EP. injection EP as Eq Er.
  unfold Q, authorized, active. rewrite EU, Eq, EA, EW. reflexivity.
Qed.
Theorem completion_alone : ~ determines (fun p => (local p,effect p)) Q.
Proof. intro H. discriminate (H normal denied eq_refl). Qed.
Theorem audit_hides_origin : ~ determines (fun p => (local p,audit p)) origin.
Proof. intro H. discriminate (H hit miss eq_refl). Qed.


Definition restarted := Plan [Interrupt] SetIfV0 [Tick].
Theorem restart_control :
  local restarted = local normal /\ audit restarted = audit normal /\
  generation normal = (1,AttemptId 0) /\ generation restarted = (1,AttemptId 1) /\
  Q restarted = true.
Proof. repeat split. Qed.
Theorem l2 : ~ determines local generation.
Proof. intro H. discriminate (H normal restarted eq_refl). Qed.
Theorem rpc_generation : ~ determines generic generation.
Proof. intro H. exact (l2 (proj2 (transfer generation) H)). Qed.

Theorem use_observable : determines P U.
Proof.
  intros p q E. apply same_interface in E. unfold RPC in E.
  injection E as Eq Er. rewrite !associated, Er. reflexivity.
Qed.

(** Restricted positive result. A trusted completion snapshot suffices
    when result permission is invariant. *)
Theorem allowed_completion p q :
  authorized (start p) (owner (identity (active p))) (request p) = true ->
  authorized (start q) (owner (identity (active q))) (request q) = true ->
  P p = P q -> effect p = effect q -> Q p = Q q.
Proof.
  intros A B E W. apply same_interface in E. unfold RPC in E.
  injection E as Eq Er. unfold Q. rewrite !associated.
  cbn [nth_error active dispatch number slot identity owner length] in *. rewrite A, B, Eq, Er, W. reflexivity.
Qed.

(** Causal characterization for arbitrary schedules, including repeated
    interrupts and ticks. A tick without a queued write does nothing. *)
Lemma idle_worker es s :
  fold_left worker es (s,None) = (s,None).
Proof.
  induction es as [|e es IH]; [reflexivity|]. destruct e; exact IH.
Qed.

Lemma queued_completion es s a : writer s = None ->
  (writer (fst (fold_left worker es (s,Some a))) = Some a <-> In Tick es).
Proof.
  intros W. induction es as [|e es IH].
  - simpl. rewrite W. split; [discriminate|contradiction].
  - destruct e; cbn [fold_left worker snd In]; try (rewrite IH; intuition discriminate).
    rewrite idle_worker. cbn [fst]. unfold commit. rewrite W. simpl. intuition.
Qed.

Theorem set_completion p : request p = SetIfV0 -> writer (start p) = None ->
  (effect p = Some (ByRequest (RequestId Caller 1)) <-> In Tick (flight p)).
Proof.
  intros R W. unfold effect, at_use, generated, handle, running, number.
  rewrite (proj1 (resume_slot _ _)), (proj2 (resume_slot _ _)).
  cbn [active dispatch operation number slot identity owner length]. rewrite R, W.
  apply queued_completion. exact W.
Qed.

Theorem set_contract p : request p = SetIfV0 ->
  Q p = true <-> authorized (start p) (owner (identity (active p))) SetIfV0 = true /\ effect p <> None.
Proof.
  intro R. unfold Q. rewrite associated.
  assert (E : reply (generated p) = AcceptedSet).
  { unfold generated, handle, running. rewrite (proj2 (resume_slot _ _)).
    cbn [active dispatch operation]. rewrite R. destruct (writer (start p)); reflexivity. }
  rewrite E, R. cbn [nth_error active dispatch number slot identity owner length Nat.eqb andb fulfilled].
  destruct (authorized (start p) Caller SetIfV0), (effect p); simpl; intuition discriminate.
Qed.

Theorem generation_insufficient :
  ~ determines (fun p => (local p,generation p,origin p)) Q.
Proof. intro H. discriminate (H normal slow eq_refl). Qed.

(** Eviction can discard the first value, never replace it. *)
Lemma cache_history es s :
  (cache s = None \/ cache s = Some (0,7)) ->
  cache (fold_left before es s) = None \/
  cache (fold_left before es s) = Some (0,7).
Proof.
  revert s. induction es as [|e es IH]; intros s H; [exact H|].
  simpl. apply IH. destruct e; simpl; auto.
  unfold commit. destruct (writer s); exact H.
Qed.

Theorem read_contract p : request p = ReadPublic ->
  Q p = true /\ (origin p = 0 <-> cache (start p) = Some (0,7)).
Proof.
  intro R.
  assert (C : cache (start p) = None \/ cache (start p) = Some (0,7))
    by (apply cache_history; right; reflexivity).
  unfold Q, origin. rewrite associated.
  unfold generated, handle, running, number.
  rewrite (proj1 (resume_slot _ _)), (proj2 (resume_slot _ _)).
  cbn [active dispatch operation number slot identity owner length]. rewrite R.
  destruct C as [C|C]; rewrite C; simpl; intuition discriminate.
Qed.

(** SK-F01. Re-dispatch preserves both principal and request identity. *)
Theorem running_identity p :
  identity (running p) = identity (active p) /\
  identity (active p) = RequestId Caller 1.
Proof. split; [apply resume_slot|reflexivity]. Qed.

Theorem completion_identity p :
  request p = SetIfV0 -> writer (start p) = None -> In Tick (flight p) ->
  effect p = Some (ByRequest (identity (running p))) /\
  option_map responsible (effect p) = Some (owner (identity (active p))).
Proof.
  intros R W T. rewrite (proj2 (set_completion p R W) T).
  rewrite (proj1 (running_identity p)). split; reflexivity.
Qed.

Theorem normal_identity :
  effect normal = Some (ByRequest (identity (active normal))) /\
  option_map responsible (effect normal) = Some Caller /\
  option_map responsible (effect equivalent) = Some Other /\ Q equivalent = true.
Proof. repeat split. Qed.

(** SK-F02. Independent contributions relative to local observations. *)
Definition access p := grants (start p).
Definition permitted p := authorized (start p) (owner (identity (active p))) (request p).
Definition completed p := match effect p with Some _ => true | None => false end.

Theorem completed_spec p : completed p = true <-> effect p <> None.
Proof. unfold completed. destruct (effect p); intuition discriminate. Qed.

Theorem grants_insufficient : ~ determines (fun p => (local p,access p)) Q.
Proof. intro H. discriminate (H normal slow eq_refl). Qed.
Theorem permission_insufficient : ~ determines (fun p => (local p,permitted p)) Q.
Proof. intro H. discriminate (H normal slow eq_refl). Qed.
Theorem completed_insufficient : ~ determines (fun p => (local p,completed p)) Q.
Proof. intro H. discriminate (H normal denied eq_refl). Qed.

Theorem bits_restore : determines (fun p => (local p,permitted p,completed p)) Q.
Proof.
  intros p q E.
  assert (Ueq : U p = U q) by exact (f_equal snd (f_equal fst (f_equal fst E))).
  assert (A : permitted p = permitted q) by exact (f_equal snd (f_equal fst E)).
  assert (C : completed p = completed q) by exact (f_equal snd E).
  assert (R : RPC p = RPC q) by
    (apply same_interface; exact (f_equal fst (f_equal fst (f_equal fst E)))).
  unfold RPC in R. injection R as R V.
  unfold Q. fold (permitted p) (permitted q). rewrite Ueq, A, R.
  unfold completed in C. rewrite associated.
  destruct (request q), (effect p), (effect q); try discriminate; reflexivity.
Qed.

Theorem grants_completed_restore :
  determines (fun p => (local p,access p,completed p)) Q.
Proof.
  intros p q E. apply bits_restore.
  assert (L : local p = local q) by exact (f_equal fst (f_equal fst E)).
  assert (A : access p = access q) by exact (f_equal snd (f_equal fst E)).
  assert (C : completed p = completed q) by exact (f_equal snd E).
  assert (R : RPC p = RPC q) by (apply same_interface; exact (f_equal fst L)).
  unfold RPC in R. injection R as R V.
  unfold permitted, authorized, active, access in *. now rewrite L, C, R, A.
Qed.
