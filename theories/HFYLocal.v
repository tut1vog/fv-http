(** A server journal on one connection. Request numbers are local to it.
    The adapter supplies observations, never a peer's unsent suffix.
    The environment is fixed before replay. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec HFH3Transport HFH3Control HFH3Lifecycle.
Import ListNotations.

Inductive reason := Overload | IdleTimeout | Shutdown.
Inductive origin := ForRequest (id : nat) | Connection (why : reason) | UnknownOrigin.
Inductive action := Reject | ApplyTo (id : nat).
Record choice := Choose {
  source : origin; status : nat; fields : list field;
  pieces : list bytes; operation : action
}.
Record environment := Env { clock : nat; busy : bool; draw : nat }.
Inductive observation :=
| Arrived (id size : nat)
| Read (id : nat) (raw : bytes)
| DecodedHead (id : nat) (fs : list field)
| Handed (id : nat)
| Decided (output : nat) (d : choice).
Definition policy := environment -> list observation -> nat -> choice.

(** Derive creation from notifications on client bidirectional streams. *)
Fixpoint high (h : list observation) :=
  match h with
  | [] => 0
  | Arrived i (S _) :: r =>
      if i mod 4 =? 0 then extend (high r) (i / 4) else high r
  | _ :: r => high r
  end.
Definition created h := allocated AtClient Bidi (high h).
Theorem implicit_open h i j : j <= i -> in_range (number AtClient Bidi i) ->
  created (Arrived (number AtClient Bidi i) 1 :: h) (number AtClient Bidi j).
Proof.
  intros L R. unfold created. cbn [high]. rewrite classified.
  unfold number at 1. cbn [residue]. rewrite Nat.add_0_r, Nat.div_mul by lia.
  now apply opens_lower.
Qed.

Definition resource_ok h d :=
  match operation d with
  | Reject => True
  | ApplyTo i => exists fs, In (DecodedHead i fs) h
  end.
Inductive interpretation := OpenStream | RequireInput.
Definition eligible mode h i :=
  created h i /\ match mode with
  | OpenStream => True
  | RequireInput => exists n, In (Arrived i (S n)) h
  end.

(** Check a recorded act against exactly its left context. *)
Definition follows (p : policy) env (h : list observation) :=
  forall a i d b, h = a ++ Decided i d :: b -> d = p env a i.
Definition at_step h k i d := nth_error h k = Some (Decided i d).

Theorem at_prefix p env h k i d :
  follows p env h -> at_step h k i d -> d = p env (firstn k h) i.
Proof.
  intros F N. unfold at_step in N. destruct (nth_error_split _ _ N) as (a & b & -> & <-).
  rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r. eapply F. reflexivity.
Qed.

Theorem suffix_independent p env h h' k k' i d d' :
  follows p env h -> follows p env h' ->
  at_step h k i d -> at_step h' k' i d' ->
  firstn k h = firstn k' h' -> d = d'.
Proof.
  intros F G A B E. rewrite (at_prefix _ _ _ _ _ _ F A),
    (at_prefix _ _ _ _ _ _ G B), E. reflexivity.
Qed.

Theorem step_stays h k i d tail :
  at_step h k i d -> at_step (h ++ tail) k i d /\ firstn k (h ++ tail) = firstn k h.
Proof.
  unfold at_step. intros H. assert (k < length h) by (apply nth_error_Some; congruence).
  rewrite nth_error_app1 by lia. rewrite firstn_app. replace (k - length h) with 0 by lia.
  now rewrite app_nil_r.
Qed.

Definition independent_at p env h k i d :=
  forall h' k' d', follows p env h' -> at_step h' k' i d' ->
    firstn k h = firstn k' h' -> d = d'.
Theorem lifecycle p env h k i d :
  follows p env h -> at_step h k i d ->
  forall closed : Prop, closed ->
  early (independent_at p env h k i d) False False True closed NoError False.
Proof.
  intros F A closed C. split; [|contradiction]. intros _. split; [|exact C].
  intros h' k' d' G B E. exact (suffix_independent _ _ _ _ _ _ _ _ _ F G A B E).
Qed.
