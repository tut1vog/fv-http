(** * INV61 (generic part, file INVJoint): two-phase obligations

    INV-VII.  On top of [INVCore] and [INVOblig] only; nothing mentions
    HTTP.  An obligation that is first queued in one component (a request
    submitted to the front end) and later handed to a second one, where
    it follows [INVOblig]'s lifecycle (a dispatched request), has six
    states [jst]: not produced ([JNone]), queued and not yet handed over
    ([JQueued]), and the four states of [INVOblig.lst] once handed over.
    [jclass]: the state from "produced" and the second component's state,
    if handed over; [jadv]: the order -- [JQueued] may only be left for a
    handed-over state, never re-entered, and handed-over states move in
    [INVOblig.ladv] order ([jadv_lift]).
    [jadv_terminal], [jadv_no_queue], [jadv_term_done]: completed and
    terminated are terminal, nothing returns to queued or waiting, and
    terminated never becomes completed.
    [jclass_adv]: the state advances when "produced" is monotone, a
    handed-over obligation stays handed over, and its second-phase state
    advances in [ladv] order.  [jadv_star], [jterminal_star]: along runs.
    [jpartition]: a produced obligation is in exactly one of queued,
    waiting, partial, completed, terminated. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import INVCore INVOblig.
Import ListNotations.

Inductive jst := JNone | JQueued | JWait | JPart | JDone | JTerm.

Definition jlift (s : lst) : jst :=
  match s with LUnborn => JQueued | LWait => JWait | LPart => JPart | LDone => JDone | LTerm => JTerm end.

Definition jclass (born : bool) (o : option lst) : jst :=
  if born then match o with None => JQueued | Some s => jlift s end else JNone.

Definition jadv (s s' : jst) : Prop :=
  s = s' \/
  match s, s' with
  | JNone, _ => True
  | JQueued, (JWait | JPart | JDone | JTerm) => True
  | JWait, (JPart | JDone | JTerm) => True
  | JPart, (JDone | JTerm) => True
  | _, _ => False
  end.

Lemma jadv_refl s : jadv s s.
Proof. left. reflexivity. Qed.

Lemma jadv_trans s s' s'' : jadv s s' -> jadv s' s'' -> jadv s s''.
Proof.
  intros [<-|A] [<-|A']; [left; reflexivity|right; exact A'|right; exact A|right].
  destruct s, s', s''; cbn in *; tauto.
Qed.

Theorem jadv_lift s s' : ladv s s' -> jadv (jlift s) (jlift s').
Proof. intros [<-|A]; [left; reflexivity|]. destruct s, s'; cbn in *; first [left; reflexivity|right; exact I|tauto]. Qed.

Definition jterminal (s : jst) : Prop := s = JDone \/ s = JTerm.

Theorem jadv_terminal s s' : jterminal s -> jadv s s' -> s' = s.
Proof. intros [->| ->] [E|A]; try (symmetry; exact E); destruct s'; cbn in A; tauto. Qed.

Theorem jadv_no_queue s s' : jadv s s' -> s' = JQueued -> s = JQueued \/ s = JNone.
Proof. intros [E|A] ->; [left; exact E|]. destruct s; cbn in A; tauto. Qed.

Theorem jadv_no_wait s s' : jadv s s' -> s' = JWait -> s = JWait \/ s = JQueued \/ s = JNone.
Proof. intros [E|A] ->; [left; exact E|]. destruct s; cbn in A; tauto. Qed.

Theorem jadv_term_done : ~ jadv JTerm JDone /\ ~ jadv JDone JTerm.
Proof. split; intros [E|A]; first [discriminate E|exact A]. Qed.

(** Monotone observations give an advance. *)
Theorem jclass_adv born born' o o' :
  (born = true -> born' = true) ->
  (forall s, o = Some s -> exists s', o' = Some s' /\ ladv s s') ->
  jadv (jclass born o) (jclass born' o').
Proof.
  intros Hb Ho. unfold jclass. destruct born; [rewrite (Hb eq_refl)|right; exact I].
  destruct o as [s|].
  - destruct (Ho s eq_refl) as (s' & -> & A). exact (jadv_lift _ _ A).
  - destruct o' as [s'|]; [|left; reflexivity]. destruct s'; cbn; first [left; reflexivity|right; exact I].
Qed.

(** ** Partition *)
Theorem jpartition born o : born = true ->
  (forall s, o = Some s -> s <> LUnborn) ->
  (jclass born o = JQueued <-> o = None) /\
  (jclass born o = JWait <-> o = Some LWait) /\ (jclass born o = JPart <-> o = Some LPart) /\
  (jclass born o = JDone <-> o = Some LDone) /\ (jclass born o = JTerm <-> o = Some LTerm) /\
  jclass born o <> JNone.
Proof.
  intros -> Hu. unfold jclass. destruct o as [s|].
  - specialize (Hu s eq_refl). destruct s; cbn; [exfalso; exact (Hu eq_refl)| | | |];
      repeat split; intros E; try discriminate E; try reflexivity; injection E as E; discriminate E.
  - repeat split; intros E; try discriminate E; reflexivity.
Qed.

Section Runs.
  Variables (S E : Type) (Init : S -> Prop) (Step : S -> E -> S -> Prop) (st : S -> jst).

  Theorem jadv_star : (forall s e s', Reach S E Init Step s -> Step s e s' -> jadv (st s) (st s')) ->
    forall s s', Reach S E Init Step s -> Star S E Step s s' -> jadv (st s) (st s').
  Proof.
    intros H s s' R St. induction St as [s|s e s1 s2 St1 _ IH]; [apply jadv_refl|].
    exact (jadv_trans _ _ _ (H s e s1 R St1) (IH (RNext S E Init Step s e s1 R St1))).
  Qed.

  Corollary jterminal_star : (forall s e s', Reach S E Init Step s -> Step s e s' -> jadv (st s) (st s')) ->
    forall s s', Reach S E Init Step s -> Star S E Step s s' -> jterminal (st s) -> st s' = st s.
  Proof. intros H s s' R St T0. exact (jadv_terminal _ _ T0 (jadv_star H s s' R St)). Qed.
End Runs.
