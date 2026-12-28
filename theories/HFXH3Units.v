(** * HF-X-VI, HFX53 (file HFXH3Units): where one unit of a QUIC stream
      ends, for each end by itself
    What a stream carries is fixed by its kind: a unidirectional stream
    begins with its type, a control or request stream carries frames, the
    encoder stream encoder instructions, the decoder stream decoder
    instructions ([read_unit]).  Each end reads with HF's readers and with
    limits of its own.
    - [Units]: these octets, with these units, are units of this kind from
      the start of the lane on; the kind follows from the type the units
      themselves say;
    - [free_unit], [unit_stable]: a limit decides only whether a unit is
      taken, never which unit it is or where it ends, and a unit that is
      there stays the same whatever comes after it;
    - [same_units]: so if the one that writes and the one that reads each
      have units, the units read are the first of those written, cut at the
      same places, of the same kind, and the same. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFXH3Free
  HFHpackWire HFQpackTable HFQpackState HFQpackWire HFQpackInput.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** What a lane carries *)
Inductive lk := Untyped | Typed (k : incoming).
(** Request streams are bidirectional; a unidirectional stream says its
    type first.  Extensions are not taken: their types are none of ours. *)
Definition kind0 (sid : nat) : lk := match direction_of sid with Bidi => Typed Requested | Uni => Untyped end.
Definition next_kind (k : lk) (u : unit3) : lk :=
  match k, u with Untyped, UType ty => Typed (classify (fun _ => false) ty) | _, _ => k end.

Definition read_unit (p : limits) (k : lk) (x : bytes) : option (unit3 * bytes) :=
  match k with
  | Untyped => option_map (fun z => (UType (fst z), snd z)) (take_integer x)
  | Typed HFH3Control.Encoder => option_map (fun z => (UIns (fst z), snd z)) (read_instruction p x)
  | Typed HFH3Control.Decoder => option_map (fun z => (UFeed (fst z), snd z)) (read_feedback p x)
  | Typed Control | Typed Requested =>
      match envelope x with Some (r, rest) => option_map (fun f => (UFrame f, rest)) (decode r) | None => None end
  | Typed _ => None
  end.

Inductive Units (p : limits) : lk -> list (bytes * unit3) -> Prop :=
| Un_none k : Units p k []
| Un_one k txt u l : read_unit p k txt = Some (u, []) -> Units p (next_kind k u) l -> Units p k ((txt, u) :: l).

(** ** Limits decide whether, not what *)
Lemma within_free n size : within unlimited n size = true.
Proof. reflexivity. Qed.
Lemma integer_free p w x r : integer p w x = Some r -> integer unlimited w x = Some r.
Proof.
  intros H. destruct r as [n y]. destruct (limits_only _ _ _ _ _ H) as [R _].
  unfold integer. rewrite R. reflexivity.
Qed.
Lemma number_free p k x r : number p k x = Some r -> number unlimited k x = Some r.
Proof.
  unfold number. destruct (integer p k x) as [z|] eqn:E; [|discriminate].
  rewrite (integer_free _ _ _ _ E). exact (fun H => H).
Qed.
Lemma literal_free p k x r : literal p k x = Some r -> literal unlimited k x = Some r.
Proof.
  unfold literal. destruct x as [|b xs]; [discriminate|].
  destruct (integer p k (b :: xs)) as [z|] eqn:E; [|discriminate].
  rewrite (integer_free _ _ _ _ E). exact (fun H => H).
Qed.
Lemma instruction_free p x r : read_instruction p x = Some r -> read_instruction unlimited x = Some r.
Proof.
  unfold read_instruction. destruct x as [|b xs]; [discriminate|].
  destruct (flag b 7); [|destruct (flag b 6)].
  - destruct (number p 6 (b :: xs)) as [[i rest]|] eqn:E; [|discriminate].
    rewrite (number_free _ _ _ _ E). destruct (literal p 7 rest) as [z|] eqn:F; [|discriminate].
    rewrite (literal_free _ _ _ _ F). exact (fun H => H).
  - destruct (literal p 5 (b :: xs)) as [[n rest]|] eqn:E; [|discriminate].
    rewrite (literal_free _ _ _ _ E). destruct (literal p 7 rest) as [z|] eqn:F; [|discriminate].
    rewrite (literal_free _ _ _ _ F). exact (fun H => H).
  - destruct (number p 5 (b :: xs)) as [z|] eqn:E; [|discriminate].
    rewrite (number_free _ _ _ _ E). exact (fun H => H).
Qed.
Lemma feedback_free p x r : read_feedback p x = Some r -> read_feedback unlimited x = Some r.
Proof.
  unfold read_feedback. destruct x as [|b xs]; [discriminate|].
  destruct (number p _ (b :: xs)) as [z|] eqn:E; [|discriminate].
  rewrite (number_free _ _ _ _ E). exact (fun H => H).
Qed.

Theorem free_unit p k x r : read_unit p k x = Some r -> read_unit unlimited k x = Some r.
Proof.
  destruct k as [|[]]; cbn; auto.
  - destruct (read_instruction p x) as [z|] eqn:E; [|discriminate]. rewrite (instruction_free _ _ _ E). auto.
  - destruct (read_feedback p x) as [z|] eqn:E; [|discriminate]. rewrite (feedback_free _ _ _ E). auto.
Qed.

(** ** A unit stays the same whatever comes after it *)
Lemma take_stable x i r y : take_integer x = Some (i, r) -> take_integer (x ++ y) = Some (i, r ++ y).
Proof.
  destruct x as [|b xs]; [discriminate|]. cbn [take_integer app].
  destruct (width b - 1 <=? length xs) eqn:W; [|discriminate]. intros H. injection H as <- <-.
  apply Nat.leb_le in W. rewrite length_app.
  replace (width b - 1 <=? length xs + length y) with true by (symmetry; apply Nat.leb_le; lia).
  rewrite firstn_app, skipn_app. replace (width b - 1 - length xs) with 0 by lia. rewrite firstn_O, skipn_O, app_nil_r. reflexivity.
Qed.
Lemma envelope_stable x f r y : envelope x = Some (f, r) -> envelope (x ++ y) = Some (f, r ++ y).
Proof.
  unfold envelope. destruct (take_integer x) as [[ty mid]|] eqn:A; [|discriminate].
  rewrite (take_stable _ _ _ y A). destruct (take_integer mid) as [[size body]|] eqn:B; [|discriminate].
  rewrite (take_stable _ _ _ y B). destruct (size <=? length body) eqn:C; [|discriminate].
  intros H. injection H as <- <-. apply Nat.leb_le in C. rewrite length_app.
  replace (size <=? length body + length y) with true by (symmetry; apply Nat.leb_le; lia).
  rewrite firstn_app, skipn_app. replace (size - length body) with 0 by lia. rewrite firstn_O, skipn_O, app_nil_r. reflexivity.
Qed.

Theorem unit_stable k x u r y : read_unit unlimited k x = Some (u, r) -> read_unit unlimited k (x ++ y) = Some (u, r ++ y).
Proof.
  destruct k as [|[]]; cbn; try discriminate.
  - destruct (take_integer x) as [[i z]|] eqn:E; [|discriminate]. rewrite (take_stable _ _ _ y E). cbn. congruence.
  - destruct (envelope x) as [[f z]|] eqn:E; [|discriminate]. rewrite (envelope_stable _ _ _ y E). destruct (decode f); cbn; congruence.
  - destruct (read_instruction unlimited x) as [[c z]|] eqn:E; [|discriminate].
    rewrite (instruction_stable _ _ _ _ E y). cbn. congruence.
  - destruct (read_feedback unlimited x) as [[f z]|] eqn:E; [|discriminate].
    rewrite (feedback_stable _ _ _ _ E y). cbn. congruence.
  - destruct (envelope x) as [[f z]|] eqn:E; [|discriminate]. rewrite (envelope_stable _ _ _ y E). destruct (decode f); cbn; congruence.
Qed.

Lemma unit_nonempty p k u r : read_unit p k [] <> Some (u, r).
Proof.
  destruct k as [|[]]; cbn; discriminate.
Qed.

(** ** Same cuts *)
Lemma one_cut p1 p2 k x u x' u' z z' : read_unit p1 k x = Some (u, []) -> read_unit p2 k x' = Some (u', []) -> x ++ z = x' ++ z' -> x = x' /\ u = u' /\ z = z'.
Proof.
  intros A B E. apply free_unit, (unit_stable _ _ _ _ z) in A. apply free_unit, (unit_stable _ _ _ _ z') in B.
  cbn [app] in A, B. rewrite E, B in A. injection A as -> ->. split; [|auto].
  apply app_inv_tail with z. exact E.
Qed.

Theorem same_units p1 p2 : forall l2 l1 k z, Units p1 k l1 -> Units p2 k l2 -> octets l1 = octets l2 ++ z -> l2 = firstn (length l2) l1.
Proof.
  induction l2 as [|[x' u'] l2 IH]; intros l1 k z A B E; [reflexivity|].
  inversion B as [|k0 x0 u0 l0 R2 B2]; subst.
  destruct l1 as [|[x u] l1].
  - cbn in E. destruct x'; [exact (False_ind _ (unit_nonempty _ _ _ _ R2))|discriminate].
  - inversion A as [|k1 x1 u1 l1' R1 A1]; subst. cbn [octets flat_map fst] in E. fold (octets l1) (octets l2) in E.
    rewrite <- app_assoc in E. destruct (one_cut _ _ _ _ _ _ _ _ _ R1 R2 E) as [-> [-> Ez]].
    cbn [length firstn]. f_equal. exact (IH _ _ _ A1 B2 Ez).
Qed.
