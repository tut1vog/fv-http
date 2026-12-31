(** SK-I-B. Two complete GETs, one origin, no cache or conditional fields.
    A worker holds the parsed request, not an asserted response owner. *)
From Stdlib Require Import List Arith.
From FvHttp Require Import Bytes Spec Response HFSeq HFClientConn HFXRun
  HFXPairEx HFDuplexEx HSSeen.
Import ListNotations.

Record task := Task { ticket : nat; parsed : request }.
Definition dispatch_task (prior : list task) q := Task (length prior) q.
Definition pair a b :=
  let x := dispatch_task [] a in (x, dispatch_task [x] b).

(** A quantum lost before entering a handler rotates the runnable pair.
    Once service resumes, both run to completion, head first. *)
Fixpoint rotate (lost : nat) (jobs : task * task) :=
  match lost with
  | 0 => jobs
  | S n => rotate n (snd jobs, fst jobs)
  end.
Lemma rotation n x y :
  rotate n (x,y) = (x,y) \/ rotate n (x,y) = (y,x).
Proof.
  revert x y. induction n as [|n IH]; intros x y; [now left|].
  simpl. destruct (IH y x); auto.
Qed.

(** A resource is addressed by its target in this single-host GET profile.
    A directory supplies the actual bytes and parsed value for that key.
    Selection, including the internal key, occurs before the writer drains. *)
Record representation := Representation { value : response; wire : bytes }.
Definition directory := bytes -> representation.
Definition example_site : directory := fun _ => Representation ok3_r ok3.
Record answer := Answer { work : task; resource : bytes * representation }.
Definition selected r := fst (resource r).
Definition decoded r := value (snd (resource r)).
Definition encoded r := wire (snd (resource r)).
Definition fetch (site : directory) j :=
  let key := req_target (parsed j) in Answer j (key, site key).
Definition lookup := fetch example_site.
Definition handle_pair (jobs : task * task) :=
  (lookup (fst jobs),lookup (snd jobs)).
Definition ready a b n := handle_pair (rotate n (pair a b)).

(** Compare two writer implementations. One drains the completion queue.
    The other waits for both handlers and sorts by dispatch ticket. *)
Definition ordered (r : answer * answer) :=
  if Nat.leb (ticket (work (fst r))) (ticket (work (snd r)))
  then r else (snd r,fst r).
Definition owners (r : answer * answer) :=
  (ticket (work (fst r)),ticket (work (snd r))).

(** Delivery rights in this restricted profile are scoped to the GET
    target. Both FIFO callbacks must receive a result for their target.
    No ticket, task identity, SD judgment, or byte equality in QT. *)
Definition fits (q : request) r := req_target q = selected r.
Definition QT a b (r : answer * answer) := fits a (fst r) /\ fits b (snd r).

Theorem sorted_exact a b n :
  ordered (ready a b n) = handle_pair (pair a b).
Proof.
  unfold ready, pair. destruct (rotation n (dispatch_task [] a) (dispatch_task [dispatch_task [] a] b))
    as [E|E]; rewrite E; reflexivity.
Qed.
Theorem ordered_delivery a b n :
  QT a b (ordered (ready a b n)) /\ owners (ordered (ready a b n)) = (0,1).
Proof. rewrite sorted_exact. repeat split. Qed.

Theorem target_characterization a b n :
  QT a b (ready a b n) <->
  owners (ready a b n) = (0,1) \/ req_target a = req_target b.
Proof.
  unfold ready, pair. destruct (rotation n (dispatch_task [] a) (dispatch_task [dispatch_task [] a] b))
    as [E|E]; rewrite E; unfold QT, fits, owners, selected, lookup, fetch; simpl; intuition congruence.
Qed.
Theorem repeated_get q :
  QT q q (ready q q 1) /\ owners (ready q q 1) <> (0,1).
Proof. split; [split; reflexivity|discriminate]. Qed.

(** Complete history, generated from the two admissions and actual drain
    order. Wire group indices are FIFO positions. They are not worker IDs. *)
Definition start_pair : list xev :=
  [XcStart 0 qa ga 0; XcWrite ga; XcStart 1 qb gb (length ga); XcWrite gb;
   XsArrive (ga ++ gb); XsTake 0 (Took qa) 0 (length ga) Reading false;
   XsTake 1 (Took qb) (length ga) (length ga + length gb) Reading false].
Definition drain (r : answer * answer) :=
  let x := fst r in let y := snd r in
  let u := encoded x in let v := encoded y in
  let i := decoded x in let j := decoded y in
  start_pair ++
  [XsAnswer 0 [mkRinst 0 0 i u 0] false; XsWrite u;
   XsAnswer 1 [mkRinst 1 0 j v (length u)] false; XsWrite v;
   XcArrive u; XcRead 0 i 0 (length u) true MSend;
   XcArrive v; XcRead 1 j (length u) (length u + length v) true MSend].

(** Recover the runnable pair from successful server takes only. *)
Definition taken e :=
  match e with XsTake _ (Took q) _ _ _ _ => [q] | _ => [] end.
Definition scheduled n :=
  match flat_map taken start_pair with
  | [a;b] => Some (ready a b n)
  | _ => None
  end.
Definition output n := ready qa qb n.
Theorem admissions n : scheduled n = Some (output n).
Proof. reflexivity. Qed.

Definition history n := drain (output n).
(** Use every consumed octet. Pop one outstanding caller per final read. *)
Fixpoint callbacks (k : nat) (t : list xev) : list (nat * nat) :=
  match t with
  | [] => []
  | XcRead _ _ a z true _ :: rest =>
      map (fun p => (p,k)) (seq a (z-a)) ++ callbacks (S k) rest
  | _ :: rest => callbacks k rest
  end.
Definition uses n := callbacks 0 (history n).
Definition integrity n := QT qa qb (output n).

Theorem distinct_targets : req_target qa <> req_target qb.
Proof. discriminate. Qed.
Theorem exact_on_pair n : integrity n <-> owners (output n) = (0,1).
Proof.
  unfold integrity, output. rewrite target_characterization.
  pose proof distinct_targets. tauto.
Qed.
Theorem same_observations n :
  history n = history 0 /\ uses n = uses 0 /\
  drain (ordered (output n)) = history 0.
Proof. unfold output at 1. rewrite sorted_exact. repeat split. Qed.
Theorem transaction_witness :
  history 0 = history 1 /\ uses 0 = uses 1 /\
  owners (output 0) <> owners (output 1) /\ integrity 0 /\ ~ integrity 1.
Proof.
  rewrite !exact_on_pair. repeat split; discriminate.
Qed.

(** A changed resource can expose the same scheduling difference on the
    wire. Conversely the value-only test cannot separate these runs. *)
Definition on_site site n :=
  let jobs := rotate n (pair qa qb) in
  (fetch site (fst jobs), fetch site (snd jobs)).

Theorem first_write site :
  encoded (fst (on_site site 0)) = encoded (fst (on_site site 1)) <->
  wire (site (req_target qa)) = wire (site (req_target qb)).
Proof. reflexivity. Qed.

Theorem distinct_values_visible site :
  wire (site (req_target qa)) <> wire (site (req_target qb)) ->
  drain (on_site site 0) <> drain (on_site site 1).
Proof.
  intros D H. apply D. apply (proj1 (first_write site)).
  unfold drain in H. cbv zeta in H.
  apply app_inv_head in H. injection H. intros. congruence.
Qed.

Definition value_only n :=
  decoded (fst (output n)) = value (example_site (req_target qa)) /\
  decoded (snd (output n)) = value (example_site (req_target qb)).
Theorem value_agreement n : value_only n.
Proof. split; reflexivity. Qed.

Theorem ordered_control n :
  history n = drain (ordered (output n)) /\
  QT qa qb (ordered (output n)) /\ owners (ordered (output n)) = (0,1).
Proof. split; [unfold output; rewrite sorted_exact; reflexivity|apply ordered_delivery]. Qed.

(** Exact request identity is sufficient here. What can be recovered
    without assuming the ordering invariant depends on the observable. *)
Definition visible n := (history n, uses n).
Theorem owners_hidden :
  ~ (forall i j, visible i = visible j -> owners (output i) = owners (output j)).
Proof. intro H. discriminate (H 0 1 eq_refl). Qed.

Theorem integrity_hidden :
  ~ (forall i j, visible i = visible j -> (integrity i <-> integrity j)).
Proof.
  intro H. destruct transaction_witness as [_ [_ [_ [Q N]]]].
  exact (N (proj1 (H 0 1 eq_refl) Q)).
Qed.

Theorem ordered_recovery n :
  ordered (output n) = output 0 /\
  callbacks 0 (drain (ordered (output n))) = uses n.
Proof. unfold output. rewrite sorted_exact. split; reflexivity. Qed.

(** A possible reading of the server order obligation: order the actual
    completed tasks, not just the numbered messages. This is an extra
    restriction on the refinement, not a consequence of XRun. *)
Definition send_order n :=
  ticket (work (fst (output n))) < ticket (work (snd (output n))).
Theorem ordered_domain n :
  send_order n -> owners (output n) = (0,1) /\ integrity n.
Proof.
  rewrite exact_on_pair. unfold send_order, owners, output, ready, pair.
  destruct (rotation n (dispatch_task [] qa) (dispatch_task [dispatch_task [] qa] qb)) as [E|E];
    rewrite E; [intros; split; reflexivity|].
  intro H. change (1 < 0) in H. inversion H.
Qed.
Theorem order_boundary : send_order 0 /\ ~ send_order 1.
Proof. split; [exact (Nat.lt_0_succ 0)|exact (Nat.nlt_0_r 1)]. Qed.

(** SK-F04/05. Keep the view fixed while changing just the domain. *)
Definition same_view i j := visible i = visible j.
Definition all_schedules (_ : nat) := True.

Theorem ordered_inhabited : exists n, send_order n.
Proof. exists 0. exact (proj1 order_boundary). Qed.

Theorem ordered_settles : HSSeen.Settles send_order same_view integrity.
Proof.
  intros i j I J _. split; intros _; apply ordered_domain; assumption.
Qed.

(** The forward implication uses the constant directory. *)
Theorem value_strict :
  (forall n, integrity n -> value_only n) /\
  ~ (forall n, value_only n -> integrity n).
Proof.
  split; [intros; apply value_agreement|].
  intro H. exact (proj2 (proj2 (proj2 (proj2 transaction_witness)))
    (H 1 (value_agreement 1))).
Qed.

Theorem value_vs_target :
  HSSeen.Settles all_schedules same_view value_only /\
  ~ HSSeen.Settles all_schedules same_view integrity.
Proof.
  split.
  - intros i j _ _ _. split; intros; apply value_agreement.
  - intros H. apply integrity_hidden. intros i j. exact (H i j I I).
Qed.
