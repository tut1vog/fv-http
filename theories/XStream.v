(** * SD-II-T-I: response attribution on multiplexed connections

    A first concrete check for the cross-version question: can a common
    communication history accept the normal out-of-order completion of
    HTTP/2 and HTTP/3 streams, and still reject a response attributed to
    the wrong request?  This is an analysis instance, not HCC v1 (which
    stays frozen) and not a candidate yet.

    One hop, two sides.  Every message carries a correlation key [k]:
    the stream identifier on HTTP/2 and HTTP/3, the position in the
    connection's order on HTTP/1.1 ([h1]).

    - [wq], [rq]: the requests the client wrote and the server read, each
      with its key and the side's own view.
    - [wr]: the responses the server wrote, with the key of the request it
      answers (on HTTP/2 and HTTP/3, the stream it wrote them on).
    - [rr]: the client's own attribution: the response it took as the
      answer to the request of key [k].  It is the client's record, not
      HF's [HFH3Audit.paired] or [HFH2AuditSession.associated], which
      assume the key on both sides; here the keys are checked.
    - [cx]: the keys of streams cancelled without a response.

    Consistent: every read request is a written one under the same key
    with an agreeing view, and every attributed response is one the
    server wrote for that key, with an agreeing view.  No order between
    keys is compared.  Complete: every written request is read, every
    request has an attributed response or is cancelled, every view is
    full. *)
From Stdlib Require Import List Arith Lia Permutation.
Import ListNotations.

Section Gen.
  Context {V : Type} (ok : V -> V -> Prop) (full : V -> Prop).

  Record xobs := XObs { wq : list (nat * V); rq : list (nat * V); wr : list (nat * V); rr : list (nat * V); cx : list nat }.

  Definition keys (l : list (nat * V)) : list nat := map fst l.

  Definition XWF (o : xobs) : Prop :=
    NoDup (keys (wq o)) /\ NoDup (keys (rq o)) /\ NoDup (keys (wr o)) /\ NoDup (keys (rr o)) /\
    (forall k, In k (keys (wr o)) -> In k (keys (rq o))) /\ (forall k, In k (cx o) -> ~ In k (keys (wr o))).

  Definition XCons (o : xobs) : Prop :=
    (forall k v, In (k, v) (rq o) -> exists v', In (k, v') (wq o) /\ ok v' v) /\
    (forall k r, In (k, r) (rr o) -> exists r', In (k, r') (wr o) /\ ok r' r).

  Definition XComplete (o : xobs) : Prop :=
    (forall k, In k (keys (wq o)) -> In k (keys (rq o))) /\
    (forall k, In k (keys (wq o)) -> In k (keys (rr o)) \/ In k (cx o)) /\
    (forall x, In x (wq o ++ rq o ++ wr o ++ rr o) -> full (snd x)).

  Definition XSafe o := XWF o /\ XComplete o /\ XCons o.
  Definition XViol o := XWF o /\ ~ XCons o.
  Definition XGap o := XWF o /\ ~ XComplete o /\ XCons o.

  Theorem xverdicts_disjoint o : ~ (XSafe o /\ XViol o) /\ ~ (XSafe o /\ XGap o) /\ ~ (XViol o /\ XGap o).
  Proof. unfold XSafe, XViol, XGap. tauto. Qed.

  (** The order of completion is never compared: any permutation of the
      written responses and of the attributions keeps the verdict. *)
  Theorem cons_perm o wr' rr' : Permutation (wr o) wr' -> Permutation (rr o) rr' ->
    XCons o -> XCons (XObs (wq o) (rq o) wr' rr' (cx o)).
  Proof.
    intros Pw Pr (Q & R). split; [exact Q|]. cbn. intros k r I.
    destruct (R k r (Permutation_in _ (Permutation_sym Pr) I)) as (r' & I' & O).
    exists r'. split; [exact (Permutation_in _ Pw I')|exact O].
  Qed.

  Lemma key_unique (l : list (nat * V)) k a b : NoDup (keys l) -> In (k, a) l -> In (k, b) l -> a = b.
  Proof.
    induction l as [|[k1 v1] l IH]; [intros _ []|]. intros D A B. cbn in D. apply NoDup_cons_iff in D. destruct D as (Na & Db).
    destruct A as [A|A], B as [B|B].
    - inversion A; inversion B; subst. reflexivity.
    - inversion A; subst. exfalso. apply Na. exact (in_map fst _ _ B).
    - inversion B; subst. exfalso. apply Na. exact (in_map fst _ _ A).
    - exact (IH Db A B).
  Qed.

  (** Misattribution: the client takes as the answer to [k] a response
      that disagrees with every response written for [k]; with one
      response per key, one that disagrees with it. *)
  Definition Misattributed (o : xobs) : Prop :=
    exists k r r', In (k, r) (rr o) /\ In (k, r') (wr o) /\ ~ ok r' r.

  Theorem misattributed_viol o : XWF o -> Misattributed o -> XViol o.
  Proof.
    intros W (k & r & r' & I & I' & N). split; [exact W|]. intros (_ & R).
    destruct (R k r I) as (r0 & I0 & O). destruct W as (_ & _ & Dw & _).
    assert (E : r0 = r') by exact (key_unique _ k r0 r' Dw I0 I').
    subst r0. exact (N O).
  Qed.
End Gen.

(** ** Instances: views are optional numbers; [None] is not recorded. *)
Definition vok (a b : option nat) : Prop := forall x y, a = Some x -> b = Some y -> x = y.
Definition vfull (a : option nat) : Prop := a <> None.

Ltac nodup := repeat constructor; cbn; intuition discriminate.
Ltac xwf := split; [nodup|split; [nodup|split; [nodup|split; [nodup|split]]]];
  [intros k K; cbn in *; intuition|intros k K; cbn in *; intuition (subst; discriminate)].
Ltac inl := cbn; intuition (subst; eauto; try discriminate).

(** Two requests [q1], [q3] on streams 1 and 3 (HTTP/2 client streams);
    responses [r1], [r3]. *)
Definition q1 := Some 11. Definition q3 := Some 13. Definition r1 := Some 21. Definition r3 := Some 23.
Definition reqs := [(1, q1); (3, q3)].

Lemma vok_refl a : vok a a.
Proof. intros x y E F. congruence. Qed.

Lemma cons_of (o : xobs) : (forall k v, In (k, v) (rq o) -> In (k, v) (wq o)) -> (forall k r, In (k, r) (rr o) -> In (k, r) (wr o)) -> XCons vok o.
Proof. intros Q R. split; [intros k v I; exists v; split; [exact (Q k v I)|apply vok_refl]|intros k r I; exists r; split; [exact (R k r I)|apply vok_refl]]. Qed.

Lemma complete2 (wr rr : list (nat * option nat)) : (forall x, In x (reqs ++ reqs ++ wr ++ rr) -> vfull (snd x)) -> keys rr = [1; 3] \/ keys rr = [3; 1] ->
  XComplete vfull (XObs reqs reqs wr rr []).
Proof.
  intros F K. split; [intros k I; exact I|split; [|exact F]]. intros k I. left. change (In k (keys rr)).
  destruct K as [K|K]; rewrite K; cbn in I |- *; intuition.
Qed.

(** HTTP/2, responses in request order: safe. *)
Definition h2_inorder : xobs := XObs reqs reqs [(1, r1); (3, r3)] [(1, r1); (3, r3)] [].

Theorem h2_inorder_safe : XSafe vok vfull h2_inorder.
Proof.
  split; [xwf|split; [apply complete2; [intros x I; cbn in I; intuition (subst; discriminate)|left; reflexivity]|]].
  apply cons_of; cbn; intuition.
Qed.

(** HTTP/2, stream 3 completes first: safe as well. *)
Definition h2_reverse : xobs := XObs reqs reqs [(3, r3); (1, r1)] [(3, r3); (1, r1)] [].

Theorem h2_reverse_safe : XSafe vok vfull h2_reverse.
Proof.
  split; [xwf|split; [apply complete2; [intros x I; cbn in I; intuition (subst; discriminate)|right; reflexivity]|]].
  apply cons_of; cbn; intuition.
Qed.

(** HTTP/3, two bidirectional request streams 0 and 4, independent. *)
Definition h3_two : xobs := XObs [(0, q1); (4, q3)] [(0, q1); (4, q3)] [(4, r3); (0, r1)] [(4, r3); (0, r1)] [].

Theorem h3_two_safe : XSafe vok vfull h3_two.
Proof.
  split; [xwf|split; [|apply cons_of; cbn; intuition]].
  split; [intros k I; exact I|split; [intros k I; left; cbn in *; intuition|intros x I; cbn in I; intuition (subst; discriminate)]].
Qed.

(** The same responses, each attributed to the other stream: a
    violation, on HTTP/2 and on HTTP/3. *)
Definition h2_swapped : xobs := XObs reqs reqs [(3, r3); (1, r1)] [(1, r3); (3, r1)] [].

Theorem h2_swapped_viol : XViol vok h2_swapped.
Proof.
  apply misattributed_viol; [xwf|]. exists 1, r3, r1. split; [left; reflexivity|split; [right; left; reflexivity|]].
  intros E. specialize (E 21 23 eq_refl eq_refl). discriminate E.
Qed.

Definition h3_swapped : xobs := XObs [(0, q1); (4, q3)] [(0, q1); (4, q3)] [(4, r3); (0, r1)] [(0, r3); (4, r1)] [].

Theorem h3_swapped_viol : XViol vok h3_swapped.
Proof.
  apply misattributed_viol; [xwf|]. exists 0, r3, r1. split; [left; reflexivity|split; [right; left; reflexivity|]].
  intros E. specialize (E 21 23 eq_refl eq_refl). discriminate E.
Qed.

(** The two verdicts differ only in the attribution, never in the order:
    [h2_reverse] and [h2_swapped] write the same responses in the same
    order. *)
Theorem same_writes : wr h2_reverse = wr h2_swapped /\ rq h2_reverse = rq h2_swapped.
Proof. split; reflexivity. Qed.

(** HTTP/1.1: the key is the position.  A pipeline answered in order is
    safe; the same two responses written in the other order are, read by
    order, each attributed to the other request: the HTTP/1.1 order is
    the attribution itself. *)
Definition h1 (resps : list (option nat)) : xobs :=
  let ks := seq 0 (length resps) in
  XObs [(0, q1); (1, q3)] [(0, q1); (1, q3)] (combine ks resps) (combine ks resps) [].

Definition h1_server_reverse : xobs := XObs [(0, q1); (1, q3)] [(0, q1); (1, q3)] [(0, r1); (1, r3)] [(0, r3); (1, r1)] [].

Theorem h1_pipeline_safe : XSafe vok vfull (h1 [r1; r3]).
Proof.
  split; [xwf|split; [|apply cons_of; cbn; intuition]].
  split; [intros k I; exact I|split; [intros k I; left; cbn in *; intuition|intros x I; cbn in I; intuition (subst; discriminate)]].
Qed.

Theorem h1_reverse_viol : XViol vok h1_server_reverse.
Proof.
  apply misattributed_viol; [xwf|]. exists 0, r3, r1. split; [left; reflexivity|split; [left; reflexivity|]].
  intros E. specialize (E 21 23 eq_refl eq_refl). discriminate E.
Qed.

(** A stream cancelled without a response (RST_STREAM, H3 stream reset):
    safe, with the cancellation in the observation. *)
Definition h2_cancel : xobs := XObs reqs reqs [(1, r1)] [(1, r1)] [3].

Theorem h2_cancel_safe : XSafe vok vfull h2_cancel.
Proof.
  split; [xwf|split; [|apply cons_of; cbn; intuition]].
  split; [intros k I; exact I|split; [intros k I; cbn in *; intuition|intros x I; cbn in I; intuition (subst; discriminate)]].
Qed.

(** Without the cancellation, the missing response is a gap, not a
    violation. *)
Definition h2_missing : xobs := XObs reqs reqs [(1, r1)] [(1, r1)] [].

Theorem h2_missing_gap : XGap vok vfull h2_missing.
Proof.
  split; [xwf|split; [|apply cons_of; cbn; intuition]].
  intros (_ & C & _). destruct (C 3 ltac:(cbn; intuition)) as [I|[]]. cbn in I. intuition discriminate.
Qed.

(** The client did not record which response it took for stream 3
    (attribution evidence missing): a gap. *)
Definition h2_unrecorded : xobs := XObs reqs reqs [(3, r3); (1, r1)] [(3, None); (1, r1)] [].

Theorem h2_unrecorded_gap : XGap vok vfull h2_unrecorded.
Proof.
  split; [xwf|split; [|split; [intros k v I; exists v; split; [exact I|apply vok_refl]|]]].
  - intros (_ & _ & F). apply (F (3, None)); [cbn; intuition|reflexivity].
  - intros k r I. cbn in I. destruct I as [E|[E|[]]]; injection E as <- <-.
    + exists r3. split; [left; reflexivity|intros x y _ E; discriminate E].
    + exists r1. split; [right; left; reflexivity|apply vok_refl].
Qed.

(** A legal early response: the server answers stream 3 (for instance
    413) before reading the whole request, and cancels the rest.  The
    observation has no partially read request: the server's view of the
    request is not recorded, so the verdict is a gap, with the
    observation gap named, not safe. *)
Definition h2_early : xobs := XObs reqs [(1, q1); (3, None)] [(1, r1); (3, r3)] [(1, r1); (3, r3)] [].

Theorem h2_early_gap : XGap vok vfull h2_early /\ ~ XViol vok h2_early.
Proof.
  assert (G : XGap vok vfull h2_early).
  { split; [xwf|split].
    - intros (_ & _ & F). apply (F (3, None)); [cbn; intuition|reflexivity].
    - split.
      + intros k v I. cbn in I. destruct I as [E|[E|[]]]; injection E as <- <-.
        * exists q1. split; [left; reflexivity|apply vok_refl].
        * exists q3. split; [right; left; reflexivity|intros x y _ E; discriminate E].
      + intros k r I. exists r. split; [exact I|apply vok_refl]. }
  split; [exact G|intros V; exact (proj2 (proj2 (xverdicts_disjoint vok vfull h2_early)) (conj V G))].
Qed.
