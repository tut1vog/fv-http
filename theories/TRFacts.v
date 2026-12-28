(** * SD-TR: the core against the facts of losing step (TR76, TR84)

    [OutOfStep] says what it is to lose step without the reference: of
    what was written, read and sent.

    - [step_enough]: a history that [TRWhen.Sync2] accepts has no such
      fact.  No condition.
    - [step_needed]: one that it refuses has one, where the record of the
      gateway hangs together ([EOK] of all but the sending) and an answer
      that is out has an octet of the response it is made of ([Shown]).
      [step_exactly]: both.
    - [sync_exactly]: the definition in force.
    - [right_bound]: attribution is that the octets are right, once the
      request boundaries are.
    - [TRWhenEx.record_only]: [Shown] cannot be left out.  A gateway records the
      response of another exchange and sends content of its own: refused,
      and no octet is wrong. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFXRun HFXInst XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRApart TRWhen.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The octets that are sent, exactly *)
(** [TRGround.right_exactly] asks that each request be written in one
    piece.  With the request boundaries right that is not needed. *)
Theorem right_bound s : Run true s -> Shown s -> EOK (unplaced (st_log s)) -> BoundaryOK s -> (Judge s <-> Right s).
Proof.
  intros R Sh U B. split; [exact (right_sound s R)|]. intros Ri. apply (bound_judge s R); [|exact B]. pose proof (put_run _ R) as Pr. pose proof (told_run _ _ R) as T.
  assert (Up : forall p q, st_log s = p ++ q -> EOK (unplaced p)) by (intros p q E; rewrite E, unplaced_app in U; exact (eok_before _ _ U)).
  apply only_place. split; [exact U|]. intros p i q E. pose proof (Up _ _ E) as Kp. pose proof (pt_after _ Pr _ _ _ E) as S. unfold right_place. destruct (by_nat i _) as [[c n|]|] eqn:E1; [|reflexivity|discriminate S].
  assert (Sub : forall x, In x p -> In x (st_log s)) by (intros x Ix; rewrite E; apply in_or_app; now left).
  pose proof (proj1 (in_used _ _ _ _) (look_nat _ _ _ E1)) as I1. destruct (looked_up _ _ _ _ Kp (proj2 (in_unplaced _ _) (conj I1 eq_refl))) as (u & j & a & b & k & F1 & F2 & F3 & F4). rewrite gather_unplaced in F1, F2, F3, F4. unfold owner. rewrite F1, F2, F3, F4. cbn. apply Nat.eqb_eq.
  assert (P : In (Place i) (st_log s)) by (rewrite E; apply in_elt). destruct (Sh _ _ _ P (Sub _ I1)) as (A & I).
  destruct (pt_from _ Pr _ _ I) as (c' & n' & x1 & x2 & y & J1 & J2 & L & Y). pose proof (settle_one _ U i (Of c n) (Of c' n')) as Q. rewrite gather_unplaced in Q. specialize (Q (proj2 (in_used _ _ _ _) (Sub _ I1)) (proj2 (in_used _ _ _ _) J1)). injection Q as <- <-.
  destruct u as [u1 u2]. apply look_span, in_read, Sub in F1. rewrite (t_heard _ _ _ T _ _ _ _ F1) in J2. injection J2 as <- <-. apply look_msg, in_said, Sub in F2. apply look_span, in_began, Sub in F3. apply look_span, in_sent, Sub in F4.
  destruct (t_said _ _ _ T _ _ _ _ F2) as (_ & a' & m & B1 & B2 & B3 & _ & B4). rewrite (began_same _ _ _ _ _ _ R F3 B1) in *. rewrite (B4 _ L) in Y. injection Y as <-. pose proof (right_led _ Ri _ _ I) as Hd. rewrite (slice_hd _ _ _ B2) in Hd.
  rewrite (t_up _ _ _ T _ _ _ _ a F4) in Hd by (split; [lia|exact (sent_full _ _ _ _ _ U (proj2 (in_unplaced _ _) (conj F4 eq_refl)))]). now injection Hd.
Qed.

(** ** The facts of losing step (TR76, TR84) *)
(** Each is said of what was read, written and sent, and none of the
    reference: a request read otherwise than it was written, octets sent
    to an exchange that answer another, an octet sent twice, a kind told
    wrongly, a switch of protocol that one end alone has made, a
    response taken for the answer to another request, and an end where
    no response ends. *)
Inductive OutOfStep (h : hist) (s : state) : Prop :=
| Os_request : Misread (deeds h) -> OutOfStep h s
| Os_octets : ~ Right s -> OutOfStep h s
| Os_again : Repeats (deeds h) -> OutOfStep h s
| Os_kind v : Committed h v -> ~ SameKind v -> OutOfStep h s
| Os_switch c : BadSwitch (wire c h) -> OutOfStep h s
| Os_cross c k : Crossing (st_log s) h c k -> OutOfStep h s
| Os_end c : BadEnd (wire c h) -> OutOfStep h s.
Lemma kind_dec v : SameKind v \/ ~ SameKind v.
Proof. unfold SameKind. assert (K : {vrole (cv_in v) = vrole (cv_out v)} + {vrole (cv_in v) <> vrole (cv_out v)}) by decide equality. tauto. Qed.
(** Enough: a history that is accepted has none of them.  No condition. *)
Theorem step_enough h s : Actual h s -> Sync2 h -> ~ OutOfStep h s.
Proof.
  intros A [B J O K W H E] F. pose proof (actual_account _ _ A) as Q. destruct B as (s0 & Q0 & B). destruct J as (s1 & Q1 & J). destruct H as (s2 & Q2 & H). rewrite Q in Q0, Q1, Q2. injection Q0 as <-. injection Q1 as <-. injection Q2 as <-.
  destruct F as [F|F|F|v C F|c F|c k F|c F].
  - exact (proj1 (bound_exactly _ _ (play_free _ _ _ _ Q)) B F).
  - exact (F (right_sound _ (account_run _ _ A) J)).
  - exact (O F).
  - exact (F (K _ C)).
  - exact (W _ F).
  - exact (H _ _ F).
  - exact (E _ F).
Qed.
(** Needed: one that is refused has one of them, where the gateway's
    record of what it did hangs together and what it began to send of a
    response is octets of it. *)
Theorem step_needed h s : Actual h s -> Shown s -> EOK (unplaced (st_log s)) -> ~ OutOfStep h s -> Sync2 h.
Proof.
  intros A Sh U N. pose proof (actual_account _ _ A) as Q.
  assert (B : BoundaryOK s) by (apply (bound_exactly _ _ (play_free _ _ _ _ Q)); intros M; apply N; now constructor 1).
  constructor.
  - now exists s.
  - exists s. split; [exact Q|]. apply (right_bound _ (account_run _ _ A) Sh U B). destruct (rightb s) eqn:Rb; [now apply rightb_ok|]. destruct N. constructor 2. intros R. apply rightb_ok in R. congruence.
  - intros R. apply N. now constructor 3.
  - intros v C. destruct (kind_dec v) as [K|K]; [exact K|]. destruct N. now apply (Os_kind _ _ v).
  - intros c W. apply N. now apply (Os_switch _ _ c).
  - exists s. split; [exact Q|]. intros c k C. apply N. now apply (Os_cross _ _ c k).
  - intros c E. apply N. now apply (Os_end _ _ c).
Qed.
Theorem step_exactly h s : Actual h s -> Shown s -> EOK (unplaced (st_log s)) -> (Sync2 h <-> ~ OutOfStep h s).
Proof. intros A Sh U. split; [exact (step_enough _ _ A)|exact (step_needed _ _ A Sh U)]. Qed.
(** The definition in force: it adds the choices that were never told. *)
Theorem sync_exactly h s : Actual h s -> Shown s -> EOK (unplaced (st_log s)) -> OnceGiven h -> HopLinked h -> (Sync h <-> ~ OutOfStep h s /\ PhaseKept h).
Proof.
  intros A Sh U O H. rewrite <- (step_exactly _ _ A Sh U). assert (R : Real h) by now exists s. pose proof (sync_two _ R). tauto.
Qed.
