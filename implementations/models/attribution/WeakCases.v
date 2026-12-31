(** * DELTA-IV (B3): runs for the weak source

    - [end_apart]: the lines have no desync, both ends have the end of the
      head at the same unit, the proxy sends nothing behind a request that it
      wrote with a body, and the attribution fails.  The source has not yet
      read the unit behind the end that it did not find.  So the open question
      of [ConnSafe] has the answer no: the end of the head beside the cuts of
      SD 2.1 is not enough for the weak source;
    - [less_enough]: the two ends do not agree on the head, more than one
      final response was made for one request, and [WeakReads.reads_safe] applies. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts EarlySafe EarlyExact EarlyPool NodeSource EarlyCases.
From DMAttr Require Import LineCuts ConnRun ConnSide ConnSafe ConnCases LineDuty WeakReads.
Import ListNotations.
Set Default Goal Selector "!".

Definition end_t : list ev := [inl (Put (whole 0)); inr (Take (Piece 0 Headed)); inr (Emit (Item (Some 0) Fin)); inl (Come Fin); inl (Got 0 Fin);
  inl (Put (whole 1)); inr (Emit (Item (Some 0) Fin)); inl (Come Fin); inl (Got 1 Fin); inr Shut; inl Leave].
Theorem end_apart : weak (node true false) /\ bare (pool true) /\ crun (pool true) (node true false) end_t /\ (forall l, line_ok (px end_t) (sc end_t) l) /\ req_head (px end_t) (sc end_t) /\
  misgiven (px end_t) (sc end_t) /\ ~ end_now (px end_t) (sc end_t) /\ ~ bare_read (px end_t) (sc end_t).
Proof.
  split; [apply node_weak; auto|]. split; [exact pool_bare|]. split; [apply (play2_all true sh1); [exact (upto_node _ _ _ _ sh1_node)|vm_compute; reflexivity]|]. split; [intros []; by_place|]. split; [|split; [|split]].
  - intros [|m] p q A B; [injection A as <-; injection B as <-; cbn; split; discriminate|destruct m; discriminate B].
  - exists 1, 1, 0. split; [reflexivity|]. split; [|discriminate]. split; [reflexivity|]. split; [reflexivity|]. split; [exact I|cbn; lia].
  - intros H. specialize (H 0 eq_refl ltac:(cbn; lia) ltac:(cbn; lia)). discriminate H.
  - intros H. exact (H 0 (whole 1) (or_intror (or_introl eq_refl)) eq_refl (or_introl eq_refl)).
Qed.
Theorem heads_not_enough : ~ (forall P S t, orderly P -> bare P -> weak S -> crun P S t -> (forall l, line_ok (px t) (sc t) l) -> req_head (px t) (sc t) -> ~ Conn_desync (px t) (sc t)).
Proof.
  intros H. destruct end_apart as (W & B & R & K & Hd & M & _). apply (H _ _ _ (pool_orderly true) B W R K Hd). apply (desync_is _ _ (crun_sound _ _ (pool_orderly true) _ R)). tauto.
Qed.
Definition less_t : list ev := [inl (Put (Piece 0 Early)); inr (Take (Piece 0 Headed)); inr (Emit (Item (Some 0) Fin)); inl (Come Fin); inl (Got 0 Fin); inr (Emit (Item (Some 0) Fin)); inr Shut; inl Leave].
Theorem less_enough : crun (pool true) (node true false) less_t /\ (forall l, line_ok (px less_t) (sc less_t) l) /\ bare_read (px less_t) (sc less_t) /\
  ~ Same_words (px less_t) (sc less_t) /\ ~ req_head (px less_t) (sc less_t) /\ ~ unique (sc less_t) /\ ~ Conn_desync (px less_t) (sc less_t).
Proof.
  assert (R : crun (pool true) (node true false) less_t) by (apply (play2_all true sh1); [exact (upto_node _ _ _ _ sh1_node)|vm_compute; reflexivity]). assert (K : forall l, line_ok (px less_t) (sc less_t) l) by (intros []; by_place).
  assert (B : bare_read (px less_t) (sc less_t)) by (intros n p [<-|[]] E; discriminate E). split; [exact R|]. split; [exact K|]. split; [exact B|]. split; [|split; [|split]].
  - intros [H _]. specialize (H 0 _ _ eq_refl eq_refl). discriminate H.
  - intros H. discriminate (proj1 (H 0 _ _ eq_refl eq_refl) eq_refl).
  - destruct spare_run as (_ & _ & _ & U & _). exact U.
  - exact (reads_safe _ _ (pool_orderly true) (node_weak true false (or_intror eq_refl)) _ R K B).
Qed.
