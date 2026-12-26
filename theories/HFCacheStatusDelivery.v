(** RFC 9111 §4.4. Observe the status at the cache, independently of
    response body completion or downstream delivery. This projection
    contains only invalidations, not insertion or later validation. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes HFMethod HFOrigin HFCacheRangeInvalidation.
From FvHttp Require HFCachePolicyUse.
Import ListNotations.

(** K identifies the upstream exchange, including connection and stream
    or HTTP/1 response slot. The route is the immutable dispatch record.
    Downstream cancellation does not erase that record. *)
Section Projection.
Context {K : Type} (reg : registry) (route : K -> bytes * ident).
Inductive observation :=
| StatusAtCache (k : K) (code : nat) (others : list ident)
| DownstreamGone (k : K)
| BodyInterrupted (k : K).
Definition step obs before after :=
  match obs with
  | StatusAtCache k code others =>
    event reg (fst (route k)) code (snd (route k)) others before after
  | _ => after = before
  end.
Inductive run : list observation -> list slot -> list slot -> Prop :=
| same xs : run [] xs xs
| next o os xs ys zs : step o xs ys -> run os ys zs -> run (o :: os) xs zs.

Definition status_event obs :=
  match obs with StatusAtCache _ _ _ => true | _ => false end.
Theorem project os xs zs : run os xs zs <-> run (filter status_event os) xs zs.
Proof.
  revert xs. induction os as [|o os IH]; intro xs; [reflexivity|].
  destruct o; cbn [filter status_event]; split; intro R.
  - inversion R; subst. econstructor; [eassumption|now apply IH].
  - inversion R; subst. econstructor; [eassumption|now apply IH].
  - inversion R; subst. unfold step in *. subst. now apply IH.
  - econstructor; [reflexivity|now apply IH].
  - inversion R; subst. unfold step in *. subst. now apply IH.
  - econstructor; [reflexivity|now apply IH].
Qed.

Definition guarded t xs := forall s, In s xs -> identity s = t -> invalid s = true.
Lemma preserves o xs ys t :
  step o xs ys -> guarded t xs -> guarded t ys.
Proof.
  destruct o as [k code others|k|k]; unfold step; intros E G; try (subst ys; exact G).
  intros s I T. destruct (surviving _ _ _ _ E I) as [[P _]|[x [_ [_ ->]]]].
  - exact (G s P T).
  - reflexivity.
Qed.
Lemma remains os xs ys t : run os xs ys -> guarded t xs -> guarded t ys.
Proof. intros R. induction R; auto. intro G. apply IHR. eapply preserves; eauto. Qed.
Theorem received_status k code others os xs ys :
  run os xs ys -> In (StatusAtCache k code others) os ->
  fires reg (fst (route k)) code = true ->
  guarded (snd (route k)) ys.
Proof.
  intros R. induction R as [xs|o os xs mid ys E R IH]; [contradiction|].
  intros [->|I] F; [|auto]. apply (remains _ _ _ _ R).
  intros s H T. exact (every_variant _ _ _ _ _ _ _ _ E F H T).
Qed.
Theorem cancelled_write k code others prefix suffix xs ys s ext r u m q valid obs out :
  run (prefix ++ StatusAtCache k code others :: suffix) xs ys ->
  c_safe (classify reg (fst (route k))) = false -> 200 <= code < 400 ->
  In s ys -> identity s = snd (route k) ->
  HFCachePolicyUse.permission_to_use ext r u m q valid obs s out -> valid s out.
Proof.
  intros R U N I T P. eapply HFCachePolicyUse.prior_invalidation; [exact P|].
  eapply received_status; [exact R|apply in_or_app; right; left; reflexivity|
    apply non_error; auto|exact I|exact T].
Qed.
End Projection.
