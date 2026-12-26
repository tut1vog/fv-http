(** RFC 9204 §2 and §4.4. A single table direction. The encoder's
    potentially blocked streams and the decoder's actually blocked
    streams depend on different counts and different queues. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec HFQpackTable HFQpackSection.
Import ListNotations.

Definition blocked_ids count (pending : list section) :=
  nodup Nat.eq_dec (map stream (filter (fun s => count <? ric s) pending)).
Definition blocked_count count pending := length (blocked_ids count pending).
Definition within_limit limit count pending := blocked_count count pending <= limit.

Theorem blocked_iff n pending id :
  In id (blocked_ids n pending) <->
  exists s, In s pending /\ stream s = id /\ n < ric s.
Proof.
  unfold blocked_ids. rewrite nodup_In, in_map_iff. split.
  - intros [s [E F]]. apply filter_In in F as [I0 L]. apply Nat.ltb_lt in L. eauto.
  - intros [s [I0 [E L]]]. exists s. split; [exact E|].
    apply filter_In. split; [exact I0|apply Nat.ltb_lt; exact L].
Qed.
Theorem stream_ready n pending id :
  ~ In id (blocked_ids n pending) <->
  forall s, In s pending -> stream s = id -> ric s <= n.
Proof.
  rewrite blocked_iff. split.
  - intros N s M E. apply Nat.nlt_ge. intros L. apply N. eauto.
  - intros P [s [M [E L]]]. specialize (P _ M E). lia.
Qed.
Theorem blocked_monotone n m pending pending' :
  n <= m -> incl pending' pending ->
  blocked_count m pending' <= blocked_count n pending.
Proof.
  intros L I0. unfold blocked_count. apply NoDup_incl_length.
  - apply NoDup_nodup.
  - intros id H. apply blocked_iff in H as [s [M [E X]]].
    apply blocked_iff. exists s. split; [apply I0; exact M|]. split; [exact E|lia].
Qed.

Record encoder := Encoder {
  dynamic : table; known : nat; outstanding : list section; budget : nat
}.
Definition fresh cap bound := Encoder (start cap) 0 [] bound.
Definition evictable e i :=
  i < known e /\ forall s, In s (outstanding e) -> ~ In i (refs s).
Definition legal_evictions e t' :=
  forall i, dropped (dynamic e) <= i -> i < dropped t' -> evictable e i.
Definition update e cmd e' :=
  0 < maximum (dynamic e) /\
  exists t', apply_instruction (dynamic e) cmd = Some t' /\
    legal_evictions e t' /\
    e' = Encoder t' (known e) (outstanding e) (budget e).

Theorem zero_no_instructions e :
  maximum (dynamic e) = 0 -> forall cmd e', ~ update e cmd e'.
Proof. intros Z cmd e' [L _]. lia. Qed.
Theorem unacknowledged_stays e cmd e' i :
  update e cmd e' -> dropped (dynamic e) <= i -> known e <= i ->
  dropped (dynamic e') <= i.
Proof.
  intros [_ [t' [_ [E ->]]]] D K. cbn [dynamic]. apply Nat.nlt_ge.
  intros L. destruct (E _ D L). lia.
Qed.
Theorem referenced_stays e cmd e' s i :
  update e cmd e' -> dropped (dynamic e) <= i ->
  In s (outstanding e) -> In i (refs s) -> dropped (dynamic e') <= i.
Proof.
  intros [_ [t' [_ [E ->]]]] D S I0. cbn [dynamic]. apply Nat.nlt_ge.
  intros L. exact (proj2 (E i D L) s S I0).
Qed.

Definition enough_credit stream_credit conn_credit instruction_size (why : Prop) :=
  (instruction_size <= stream_credit /\ instruction_size <= conn_credit) \/ why.

Definition remember pending s :=
  if ric s =? 0 then pending else pending ++ [s].
Definition emit e s fs e' :=
  ric s = needed s /\
  expand (dynamic e) (base s) (lines s) = Some fs /\
  within_limit (budget e) (known e) (remember (outstanding e) s) /\
  e' = Encoder (dynamic e) (known e) (remember (outstanding e) s) (budget e).

Theorem emit_order e s fs e' :
  emit e s fs e' ->
  Forall2 (fun l f => materialize (dynamic e) (base s) l = Some f) (lines s) fs.
Proof. intros [_ [X _]]. apply preserves_order. exact X. Qed.

Theorem emit_available e s fs e' :
  emit e s fs e' -> ric s <= inserted (dynamic e).
Proof.
  intros [R [X _]]. rewrite R. unfold needed. rewrite minimum_spec.
  intros i H. exact (proj2 (live_reference _ _ _ _ _ X H)).
Qed.

(** One per-stream FIFO, represented as a single log. Section
    acknowledgment retires only the earliest outstanding section for
    its stream. Stream cancellation retires every such section. *)
Fixpoint take_first id pending :=
  match pending with
  | [] => None
  | s :: rest =>
      if stream s =? id then Some (s,rest)
      else option_map (fun p => (fst p, s :: snd p)) (take_first id rest)
  end.
Definition remove_stream id pending := filter (fun s => negb (stream s =? id)) pending.

Theorem first_spec id pending s rest :
  take_first id pending = Some (s,rest) ->
  exists a b, pending = a ++ s :: b /\ rest = a ++ b /\
    stream s = id /\ Forall (fun x => stream x <> id) a.
Proof.
  revert rest. induction pending as [|x xs IH]; intros rest H; [discriminate|].
  cbn [take_first] in H. destruct (stream x =? id) eqn:E.
  - apply Nat.eqb_eq in E. injection H as <- <-. exists [],xs. auto.
  - apply Nat.eqb_neq in E. destruct (take_first id xs) as [[t r]|] eqn:F; [|discriminate].
    cbn [option_map fst snd] in H. injection H as -> <-.
    destruct (IH r eq_refl) as (a & b & -> & -> & S & P).
    exists (x :: a),b. repeat split; auto.
Qed.

Theorem take_first_none id pending :
  take_first id pending = None <-> forall s, In s pending -> stream s <> id.
Proof.
  induction pending as [|s rest IH]; cbn [take_first In].
  - intuition.
  - destruct (stream s =? id) eqn:E.
    + apply Nat.eqb_eq in E. split; [discriminate|]. intros H. exfalso. apply (H s); auto.
    + apply Nat.eqb_neq in E.
      assert (Q : forall X Y (f : X -> Y) o, option_map f o = None <-> o = None).
      { intros X Y f [v|]; intuition discriminate. }
      rewrite Q, IH. split.
      * intros A x [<-|H]; auto.
      * intros A x H. apply A. auto.
Qed.

Theorem remove_spec id pending s :
  In s (remove_stream id pending) <-> In s pending /\ stream s <> id.
Proof. unfold remove_stream. rewrite filter_In, negb_true_iff, Nat.eqb_neq. reflexivity. Qed.

Inductive feedback := Ack (id : nat) | Cancel (id : nat) | Increment (n : nat).
Definition respond e f :=
  let t := dynamic e in let k := known e in
  let os := outstanding e in let b := budget e in
  match f with
  | Ack id =>
      match take_first id os with
      | Some (s,rest) => Some (Encoder t (Nat.max k (ric s)) rest b)
      | None => None
      end
  | Cancel id => Some (Encoder t k (remove_stream id os) b)
  | Increment n =>
      if (0 <? n) && (k + n <=? inserted t)
      then Some (Encoder t (k + n) os b)
      else None
  end.
Definition feedback_error e f :=
  match respond e f with None => Some DecoderStreamError | Some _ => None end.

Theorem spurious_ack e id :
  (forall s, In s (outstanding e) -> stream s <> id) ->
  feedback_error e (Ack id) = Some DecoderStreamError.
Proof.
  intros P. apply take_first_none in P. unfold feedback_error, respond. rewrite P. reflexivity.
Qed.
Theorem invalid_increment e n :
  n = 0 \/ inserted (dynamic e) < known e + n ->
  feedback_error e (Increment n) = Some DecoderStreamError.
Proof.
  intros [->|L]; [reflexivity|]. apply Nat.leb_gt in L.
  unfold feedback_error, respond. rewrite L, andb_false_r. reflexivity.
Qed.
Theorem cancellation e id e' :
  respond e (Cancel id) = Some e' ->
  known e' = known e /\ forall s, In s (outstanding e') <->
    In s (outstanding e) /\ stream s <> id.
Proof. intros E. injection E as <-. split; [reflexivity|]. apply remove_spec. Qed.
Theorem feedback_progress e f e' :
  respond e f = Some e' ->
  known e <= known e' /\ incl (outstanding e') (outstanding e) /\
  dynamic e' = dynamic e /\ budget e' = budget e.
Proof.
  destruct f; cbn [respond].
  - destruct (take_first id (outstanding e)) as [[s rest]|] eqn:A; [|discriminate].
    intros E. injection E as <-. cbn [known outstanding dynamic budget].
    split; [lia|]. split; [|auto].
    destruct (first_spec _ _ _ _ A) as (a & b & Q & -> & _).
    rewrite Q. intros x I0. apply in_app_or in I0. apply in_or_app.
    cbn [In]. tauto.
  - intros E. injection E as <-. cbn [known outstanding dynamic budget].
    split; [lia|]. split; [|auto]. intros x H. exact (proj1 (proj1 (remove_spec _ _ _) H)).
  - destruct (_ && _); [|discriminate]. intros E. injection E as <-.
    cbn [known outstanding dynamic budget]. split; [lia|]. split; [apply incl_refl|auto].
Qed.

Definition bounded e := within_limit (budget e) (known e) (outstanding e).
Inductive encoder_step e e' : Prop :=
| change cmd : update e cmd e' -> encoder_step e e'
| fields s fs : emit e s fs e' -> encoder_step e e'
| signal f : respond e f = Some e' -> encoder_step e e'.
Inductive history cap bound : encoder -> Prop :=
| init : history cap bound (fresh cap bound)
| next e e' : history cap bound e -> encoder_step e e' -> history cap bound e'.

Theorem budget_step e e' : bounded e -> encoder_step e e' -> bounded e'.
Proof.
  intros B [cmd [_ [t [_ [_ ->]]]]|s fs [_ [_ [H ->]]]|f F].
  - exact B.
  - exact H.
  - destruct (feedback_progress _ _ _ F) as (K & I0 & _ & L).
    unfold bounded, within_limit in *. rewrite L.
    eapply Nat.le_trans; [eapply blocked_monotone; [exact K|exact I0]|exact B].
Qed.
Theorem potential_bound cap bound e : history cap bound e -> bounded e.
Proof.
  induction 1 as [|e e' R IH S].
  - change (0 <= bound). lia.
  - exact (budget_step _ _ IH S).
Qed.
