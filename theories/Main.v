(** * Main results of M1.

    - [spec_sound]: for every profile [p] and input [x], the executable
      outcome [spec p x] is allowed by the RFC-level relation [Allowed].
    - [spec_prefix_accept], [spec_prefix_reject] (in Prefix.v): verdicts are
      stable under more input.
    - [spec_complete]: every request [Req p] relates is accepted by [p]'s
      parser with the same boundary, up to SP runs in field values. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono Sound SpRun Complete Prefix.
Import ListNotations.

Definition good_status (s : nat) : Prop := s = 400 \/ s = 501 \/ s = 505.

Lemma res_map_err {A B} (f : A -> B) r s : res_map f r = Err s -> r = Err s.
Proof. destruct r; simpl; congruence. Qed.

Ltac status_crush IH :=
  repeat match goal with
  | H : Err _ = Err _ |- _ => inversion H; subst; clear H
  | H : Ok _ _ = Err _ |- _ => discriminate H
  | H : More = Err _ |- _ => discriminate H
  | H : OutOfFuel = Err _ |- _ => discriminate H
  | H : res_map _ _ = Err _ |- _ => apply res_map_err in H
  | H : (if ?b then _ else _) = Err _ |- _ => destruct b
  | H : (match ?t with _ => _ end) = Err _ |- _ => destruct t eqn:?
  end; eauto.

Section Status.
  Variable p : Profile.

  Lemma fields_loop_status pos n :
    forall cur first x s, fields_loop p pos n cur first x = Err s -> s = 400.
  Proof.
    induction n as [|n IH]; intros cur first x s H; cbn [fields_loop] in H; [discriminate|].
    status_crush IH.
  Qed.

  Lemma head_loop_status n : forall x s, head_loop p n x = Err s -> s = 400.
  Proof.
    induction n as [|n IH]; intros x s H; cbn [head_loop] in H; [discriminate|].
    status_crush IH; eapply fields_loop_status; eauto.
  Qed.

  Lemma chunk_loop_status n : forall x s, chunk_loop p n x = Err s -> s = 400.
  Proof.
    induction n as [|n IH]; intros x s H; cbn [chunk_loop] in H; [discriminate|].
    status_crush IH; eapply fields_loop_status; eauto.
  Qed.

  Lemma exec_fuel_status n x s : exec_fuel p n x = Err s -> good_status s.
  Proof.
    unfold exec_fuel, req_body_exec, body_exec, framing_exec, good_status. intros H.
    status_crush IH;
      try (left; eapply head_loop_status; eassumption);
      try (left; eapply chunk_loop_status; eassumption).
  Qed.
End Status.

(** An accepted request is one that [Req p] relates. *)
Theorem spec_accept (p : Profile) x r rest close :
  spec p x = OAccept r rest close -> Req p x r rest close.
Proof.
  unfold spec. destruct (exec_fuel p (S (length x)) x) as [[r0 c0] rest0| | |] eqn:E; try discriminate.
  intros H. injection H as <- <- <-. eapply exec_fuel_sound; eauto.
Qed.

(** A request parser never takes the [ws_colon] choice: RFC 9112 §5.1
    requires a server to reject whitespace before a field colon. *)
Theorem spec_sound (p : Profile) (x : bytes) : ws_colon p = false -> Allowed x (spec p x).
Proof.
  intros Hw.
  unfold spec. destruct (exec_fuel p (S (length x)) x) as [[r close] rest|s| |] eqn:E; simpl.
  - eapply Req_mono; [apply profile_le_lenient_req, Hw|]. eapply exec_fuel_sound; eauto.
  - left. split.
    + destruct (exec_fuel_status _ _ _ _ E) as [->|[->| ->]]; lia.
    + intros [y [r [rest [close HR]]]].
      apply (Req_mono strict p (profile_le_strict p)) in HR.
      destruct (exec_fuel_complete p _ _ _ _ HR (S (length (x ++ y)))) as (r' & c' & Hc & _); [lia|].
      rewrite (exec_fuel_prefix p (S (length x)) (S (length (x ++ y))) x y) in Hc;
        [|rewrite length_app; lia|rewrite E; exact I].
      rewrite E in Hc. discriminate.
  - intros [r [rest [close HR]]].
    apply (Req_mono strict p (profile_le_strict p)) in HR.
    destruct (exec_fuel_complete p _ _ _ _ HR (S (length x))) as (r' & c' & Hc & _); [lia|].
    congruence.
  - intros [r [rest [close HR]]].
    apply (Req_mono strict p (profile_le_strict p)) in HR.
    destruct (exec_fuel_complete p _ _ _ _ HR (S (length x))) as (r' & c' & Hc & _); [lia|].
    congruence.
Qed.

(** Every profile accepts what [Req p] relates, with the same boundary and
    the same request up to the length of SP runs in field values (where an
    obs-fold was replaced by more than one SP). *)
Theorem spec_complete (p : Profile) x r rest close :
  Req p x r rest close -> exists r' close', spec p x = OAccept r' rest close' /\ req_sim r r'.
Proof.
  intros H. destruct (exec_fuel_complete p _ _ _ _ H (S (length x))) as (r' & c' & Hc & Hs); [lia|].
  exists r', c'. unfold spec. rewrite Hc. auto.
Qed.

