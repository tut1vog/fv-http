(** * Hop safety and refinement, for any carrier and any request type

    Phase two of the composition theory.  On one hop a sender writes a
    sequence of writes [ws] (each [wbytes w] on the carrier, observed as
    [view w]) and a receiver ([mreader]) reads the concatenation.

    - [faithful_mr P mr]: on the bytes of one write of class [P] followed
      by anything, the receiver either does not accept, or takes a
      request related to the write and stops at its end (or consumes the
      rest and closes).  This is [ReqFwd.faithful], [ReqFwdDev.faithful_on]
      and [Expect.faithful_close_on] at once, for any carrier.
    - [hop_safe]: a faithful receiver's request sequence is a prefix, up to
      the relation, of what was written -- the generic pair theorem; the
      HTTP/1.1 proofs [ReqFwd.be_stream_prefix],
      [ReqFwdDev.be_stream_prefix_on], [Expect.be_stream_prefix_close] are
      three copies of it ([CompInst]).
    - Refinement, back-end side: a receiver that accepts only where the
      model accepts, and then exactly as the model, takes a prefix of what
      the model takes ([mstream_refine]), so every hop property of the
      model holds for it ([hop_refine_back]).  Front-end side: a sender
      whose writes lie in the modelled class keeps the property
      ([hop_refine_front]).  The wrong directions are not sound:
      [over_accept_unsound] (a receiver that accepts more than the model)
      and [under_approx_sender_unsound] (a sender modelled with fewer writes). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream.
Import ListNotations.

(** ** Transitivity of the prefix order *)
Lemma Forall2_firstn {X Y} (R : X -> Y -> Prop) n l1 l2 :
  Forall2 R l1 l2 -> Forall2 R (firstn n l1) (firstn n l2).
Proof.
  revert l1 l2. induction n as [|n IH]; intros l1 l2 F; [constructor|].
  destruct F; cbn; constructor; auto.
Qed.

Lemma Forall2_comp {X Y Z} (R : X -> Y -> Prop) (S : Y -> Z -> Prop) l1 l2 l3 :
  Forall2 R l1 l2 -> Forall2 S l2 l3 -> Forall2 (fun a c => exists b, R a b /\ S b c) l1 l3.
Proof.
  intros F. revert l3. induction F as [|a b l1 l2 Hr F IH]; intros l3 G; inversion G; subst; constructor; eauto.
Qed.

Theorem prefix_by_trans {X Y Z} (R : X -> Y -> Prop) (S : Y -> Z -> Prop) l1 l2 l3 :
  prefix_by R l1 l2 -> prefix_by S l2 l3 -> prefix_by (fun a c => exists b, R a b /\ S b c) l1 l3.
Proof.
  intros H1 H2. pose proof (prefix_by_length _ _ _ H1) as L1. pose proof (prefix_by_length _ _ _ H2) as L2.
  apply prefix_by_k in H1, H2. apply prefix_by_intro; [lia|].
  pose proof (Forall2_firstn S (length l1) _ _ H2) as F.
  rewrite firstn_firstn, Nat.min_l in F by exact L1.
  exact (Forall2_comp _ _ _ _ _ H1 F).
Qed.

(** ** Faithful receivers and the generic pair theorem *)
Section Hop.
  Variables (A W Q : Type).
  Variable wbytes : W -> list A.
  Variable view : W -> Q.

  Definition carrier (ws : list W) : list A := flat_map wbytes ws.

  Definition faithful_mr {Q'} (R : Q' -> Q -> Prop) (P : W -> Prop) (mr : mreader Q' A) : Prop :=
    (forall q r c, mr [] <> MAcc q r c) /\
    forall w y q r c, P w -> mr (wbytes w ++ y) = MAcc q r c -> R q (view w) /\ (r = y \/ r = []).

  Lemma mstream_nil {Q'} (mr : mreader Q' A) fuel :
    (forall q r c, mr [] <> MAcc q r c) -> mstream mr fuel [] = [].
  Proof.
    intros N. destruct fuel; cbn; [reflexivity|].
    destruct (mr []) as [q r c| |] eqn:E; [exfalso; exact (N q r c eq_refl)|reflexivity|reflexivity].
  Qed.

  Theorem hop_safe {Q'} (R : Q' -> Q -> Prop) P (mr : mreader Q' A) :
    faithful_mr R P mr -> forall fuel ws, Forall P ws ->
    prefix_by R (mstream mr fuel (carrier ws)) (map view ws).
  Proof.
    intros [Hn Hf]. induction fuel as [|f IH]; intros ws Hws; [apply prefix_by_nil|].
    destruct ws as [|w ws].
    - unfold carrier. cbn [flat_map map]. rewrite (mstream_nil mr (S f) Hn). apply prefix_by_nil.
    - inversion Hws as [|? ? Hw Hws']; subst. cbn [carrier flat_map mstream map].
      fold (carrier ws).
      destruct (mr (wbytes w ++ carrier ws)) as [q r c| |] eqn:E; try apply prefix_by_nil.
      destruct (Hf _ _ _ _ _ Hw E) as [Hq [-> | ->]]; apply prefix_by_cons; auto.
      + destruct c; [apply prefix_by_nil|apply IH, Hws'].
      + destruct c; [apply prefix_by_nil|]. rewrite (mstream_nil mr f Hn). apply prefix_by_nil.
  Qed.

  (** *** Refinement, front-end side *)
  Theorem hop_refine_front {Q'} (R : Q' -> Q -> Prop) (P P' : W -> Prop) mr :
    (forall w, P' w -> P w) -> faithful_mr R P mr -> faithful_mr R P' mr.
  Proof. intros H [Hn Hf]. split; [exact Hn|]. intros w y q r c Hw. apply Hf, H, Hw. Qed.

End Hop.

Arguments carrier {A W}.
Arguments faithful_mr {A W Q} wbytes view {Q'} R P mr.

(** ** Refinement, back-end side *)
Definition accept_subset {Q A} (mr' mr : mreader Q A) : Prop :=
  forall x q r c, mr' x = MAcc q r c -> mr x = MAcc q r c.

Theorem mstream_refine {Q A} (mr' mr : mreader Q A) :
  accept_subset mr' mr -> forall fuel x, prefix_by eq (mstream mr' fuel x) (mstream mr fuel x).
Proof.
  intros H. induction fuel as [|f IH]; intros x; [apply prefix_by_nil|]. cbn [mstream].
  destruct (mr' x) as [q r c| |] eqn:E; try apply prefix_by_nil.
  rewrite (H _ _ _ _ E). apply prefix_by_cons; [reflexivity|].
  destruct c; [apply prefix_by_nil|apply IH].
Qed.

Theorem hop_refine_back {Q Q2 A} (R : Q -> Q2 -> Prop) (mr' mr : mreader Q A) fuel x (s : list Q2) :
  accept_subset mr' mr -> prefix_by R (mstream mr fuel x) s -> prefix_by R (mstream mr' fuel x) s.
Proof.
  intros H P. pose proof (prefix_by_trans _ _ _ _ _ (mstream_refine mr' mr H fuel x) P) as T.
  eapply prefix_by_impl; [|exact T]. intros a c (b & -> & Hb). exact Hb.
Qed.

(** A refuse-everything receiver is safe behind any sender; a receiver
    that accepts where it does not is not a refinement of it, and here
    it takes a request no write produced. *)
Definition mr_refuse : mreader nat nat := fun _ => MRej.
Definition mr_eat : mreader nat nat := fun x => match x with [] => MRej | _ => MAcc 7 [] false end.

Theorem over_accept_unsound :
  faithful_mr (fun w => [w]) (fun w => w) eq (fun _ => True) mr_refuse /\
  ~ accept_subset mr_eat mr_refuse /\
  ~ prefix_by eq (mstream mr_eat 1 (carrier (fun w => [w]) [0])) (map (fun w => w) [0]).
Proof.
  split; [split; [intros q r c E; discriminate E|intros w y q r c _ E; discriminate E]|].
  split.
  - intros H. specialize (H [0] 7 [] false eq_refl). discriminate H.
  - intros (k & Hk & F). cbn in F. destruct k as [|k]; inversion F; subst. discriminate.
Qed.

(** The modelled front end must over-approximate the real one: a
    receiver faithful for the empty class reads the one write of [nat]
    below as a different request. *)
Theorem under_approx_sender_unsound :
  faithful_mr (fun w => [w]) (fun w => w) eq (fun _ => False) mr_eat /\
  ~ prefix_by eq (mstream mr_eat 1 (carrier (fun w => [w]) [0])) (map (fun w => w) [0]).
Proof.
  split; [split; [intros q r c E; discriminate E|intros w y q r c []]|].
  intros (k & Hk & F). cbn in F. destruct k as [|k]; inversion F; subst. discriminate.
Qed.
