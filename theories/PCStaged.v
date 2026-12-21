(** * PC115: one interface for staged parsing evidence

    A parser that an implementation runs in stages (a call on what the
    buffer holds, consuming a prefix and keeping a stage, or stopping)
    is related to a whole-input parser [f] by the same few facts, whatever
    the implementation.  This file states them once, for any byte type
    and any result type:

    - [call p B]: one stage call on buffer [B] in stage [p]: [Go c d p']
      consumes [c] (a prefix of [B]), hands on [d] and moves to [p'];
      [Stop k] ends the call sequence (wait, error, end of message);
    - [res p a x]: what is left of the whole parse in stage [p], with [a]
      handed on so far, on the rest of the input [x];
    - [ok p a]: the side condition of a stage (for HAProxy: the header
      stage has handed nothing on).

    Three local obligations ([StagedContract]):
    - [sc_init]: in the initial stage, [res] is [f];
    - [sc_go]: a consuming call keeps [ok] and moves the residual
      ([res p a (B ++ y) = res p' (acc a d) (z ++ y)], every [y]);
    - [sc_stop]: a stopping call's outcome is the residual on [B].

    [SInvG]: the consumed history [H] and the buffer [B] are the logical
    input: [f (H ++ B ++ y) = res p a (B ++ y)] for every continuation.
    [sinvg_init], [sinvg_recv], [sinvg_go]: it holds at the start, when
    bytes arrive, after a consuming call.  [sinvg_stop]: when a call
    stops, its outcome is [f] on [H ++ B]; so every staged decision is in
    the graph of [f] on the logical input.  This is incremental parsing
    correctness (PC-F19); prefix stability of [f] is neither assumed nor
    implied.

    The HAProxy instance is [PCHapStagedInst.hap_staged] (with [f] =
    [HapReq.hap_req]).  The function-contract half of the interface is
    [PCEvid.evidence_contract] (a callee contained in the graph of the
    model function), already instantiated for nginx and HAProxy.

    No axiom. *)
From Stdlib Require Import List.
Import ListNotations.

Section Staged.
  Variables (T P A K R : Type).
  Variable f : list T -> R.

  Inductive gout := Go (c : list T) (d : A) (p' : P) | Stop (k : K).

  Variable call : P -> list T -> gout.
  Variable res : P -> A -> list T -> R.
  Variable fin : K -> A -> R.
  Variable acc : A -> A -> A.
  Variable ok : P -> A -> Prop.
  Variables (p0 : P) (a0 : A).

  Record StagedContract : Prop := {
    sc_init : ok p0 a0 /\ forall x, res p0 a0 x = f x;
    sc_go : forall p a B c d p', ok p a -> call p B = Go c d p' ->
      exists z, B = c ++ z /\ ok p' (acc a d) /\ forall y, res p a (B ++ y) = res p' (acc a d) (z ++ y);
    sc_stop : forall p a B k, ok p a -> call p B = Stop k -> res p a B = fin k a }.

  Definition SInvG (H B : list T) (p : P) (a : A) : Prop :=
    ok p a /\ forall y, f (H ++ B ++ y) = res p a (B ++ y).

  Hypothesis C : StagedContract.

  Theorem sinvg_init B : SInvG [] B p0 a0.
  Proof. destruct (sc_init C) as [O R0]. split; [exact O|]. intros y. symmetry. apply R0. Qed.

  Theorem sinvg_recv H B p a e : SInvG H B p a -> SInvG H (B ++ e) p a.
  Proof. intros [O I]. split; [exact O|]. intros y. rewrite <- !app_assoc. apply I. Qed.

  Theorem sinvg_go H B p a c d p' : SInvG H B p a -> call p B = Go c d p' ->
    exists z, B = c ++ z /\ SInvG (H ++ c) z p' (acc a d).
  Proof.
    intros [O I] E. destruct (sc_go C p a B c d p' O E) as (z & Eb & O' & R').
    exists z. split; [exact Eb|]. split; [exact O'|]. intros y.
    rewrite <- app_assoc, (app_assoc c z y), <- Eb, I. apply R'.
  Qed.

  Theorem sinvg_stop H B p a k : SInvG H B p a -> call p B = Stop k -> f (H ++ B) = fin k a.
  Proof.
    intros [O I] E. pose proof (I []) as I0. rewrite !app_nil_r in I0. rewrite I0.
    exact (sc_stop C p a B k O E).
  Qed.

  (** Every outcome of a run of calls from the initial stage, each on
      what the buffer holds after the bytes received so far. *)
  Inductive GRun : list T -> list T -> P -> A -> Prop :=
  | GR0 B : GRun [] B p0 a0
  | GRRecv H B p a e : GRun H B p a -> GRun H (B ++ e) p a
  | GRGo H B p a c d p' z : GRun H B p a -> call p B = Go c d p' -> B = c ++ z -> GRun (H ++ c) z p' (acc a d).

  Theorem grun_inv H B p a : GRun H B p a -> SInvG H B p a.
  Proof.
    induction 1 as [B|H B p a e _ IH|H B p a c d p' z _ IH E Eb].
    - apply sinvg_init.
    - apply sinvg_recv. exact IH.
    - destruct (sinvg_go H B p a c d p' IH E) as (z' & Eb' & I').
      rewrite Eb in Eb'. apply app_inv_head in Eb'. subst z'. exact I'.
  Qed.

  Theorem staged_graph H B p a k : GRun H B p a -> call p B = Stop k -> f (H ++ B) = fin k a.
  Proof. intros G E. exact (sinvg_stop H B p a k (grun_inv H B p a G) E). Qed.
End Staged.

Arguments Go {T P A K}. Arguments Stop {T P A K}.
