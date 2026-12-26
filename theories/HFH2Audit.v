(** RFC 9113 §§5.1, 5.1.2. END_STREAM is a separate event even
    when the state machine stores only the final state. *)
From Stdlib Require Import List ZArith Bool Lia.
From FvHttp Require Import HFH2Push HFH2Control HFH2ControlSettings
  HFH2State HFH2StateErrors.
Import ListNotations.

Definition checked := transition.

Theorem opening_limit who v b d i fin n t :
  checked who v b d i (Headers fin) n ->
  advance who (view b i) d (Headers false) = Some t ->
  enters (view b i) t -> may_start v (count_for (owner i) b).
Proof. intros [_ H] A E. exact (H t A E). Qed.

(** Error classification on the opening phase, before consuming FIN. *)
Definition opening_error who v b i (fin : bool) f :=
  unexpected who v b i (Headers false) f.

Theorem immediate_push_limit v b i fin :
  view b i = ReservedRemote -> in_range i -> owner i = Server ->
  ~ may_start v (count_for Server b) ->
  (forall n, ~ checked Client v b Remote i (Headers fin) n) /\
  opening_error Client v b i fin (Stream,ProtocolError) /\
  opening_error Client v b i fin (Stream,Refused).
Proof.
  intros R I O N.
  assert (A : advance Client (view b i) Remote (Headers false) = Some HalfLocal)
    by (rewrite R; reflexivity).
  assert (L : ~ space v b i HalfLocal).
  { unfold space. rewrite R,O. intros S. apply N. apply S. split; reflexivity. }
  split; [intros n [_ H]; exact (L (H _ A))|].
  apply (over_limit_choice _ _ _ _ _ HalfLocal); try assumption.
  split; [exact I|]. rewrite R. discriminate.
Qed.

Theorem request_identifier v b i fin n :
  checked Client v b Local i (Headers fin) n -> view b i = Idle ->
  proper Client i /\ ~ In i (seen b) /\ (forall j, In j (seen b) -> owner j = Client -> j < i).
Proof.
  intros [T _] E. inversion T as [t A [_ I] _]; subst. rewrite E in A,I.
  assert (N : next_id Client (seen b) i).
  { apply I. destruct fin; inversion A; reflexivity. }
  exact (conj (proj1 N) (conj (not_reused _ _ _ N) (proj2 N))).
Qed.

Theorem reset_terminal who v b d i n :
  checked who v b d i Reset n -> view n i = Closed.
Proof.
  intros [T _]. inversion T as [t A _ _]; subst. rewrite write_here.
  destruct (view b i); inversion A; reflexivity.
Qed.

(** Report the error on the actual event, including END_STREAM. *)
Theorem instant_overflow v b i :
  view b i = ReservedRemote -> in_range i -> owner i = Server ->
  ~ may_start v (count_for Server b) ->
  unexpected Client v b i (Headers true) (Stream,ProtocolError) /\
  unexpected Client v b i (Headers true) (Stream,Refused).
Proof.
  intros R I O N.
  assert (X : ~ activation Client v b Remote i (Headers true)).
  { unfold activation, space. rewrite R,O. intros H. apply N.
    apply (H HalfLocal eq_refl). split; reflexivity. }
  split; eapply OpeningLimit with (t:=Closed);
    [rewrite R; reflexivity|split; [exact I|rewrite R; discriminate]|exact X|auto
    |rewrite R; reflexivity|split; [exact I|rewrite R; discriminate]|exact X|auto].
Qed.
