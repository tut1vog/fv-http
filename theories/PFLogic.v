(* PF04 support: the non-constructive principles, as definitions.

   None of these is assumed anywhere in the PF files.  A theorem that
   needs one takes it as an explicit hypothesis ([XM : LEM] and so on),
   so its statement shows the classical dependency and Print Assumptions
   stays "Closed under the global context". *)

(* Excluded middle. *)
Definition LEM : Prop := forall P : Prop, P \/ ~ P.

(* Double-negation elimination. *)
Definition DNE : Prop := forall P : Prop, ~ ~ P -> P.

(* Weak excluded middle. *)
Definition WLEM : Prop := forall P : Prop, ~ P \/ ~ ~ P.

(* Markov's principle, for decidable predicates on nat. *)
Definition MP : Prop :=
  forall f : nat -> bool, ~ (forall n, f n = false) -> exists n, f n = true.

(* Limited principle of omniscience. *)
Definition LPO : Prop :=
  forall f : nat -> bool, (forall n, f n = false) \/ exists n, f n = true.

(* Weak LPO: decide whether a sequence is all false. *)
Definition WLPO : Prop :=
  forall f : nat -> bool, (forall n, f n = false) \/ ~ (forall n, f n = false).

(* A proposition is stable when ¬¬P → P, decidable when P ∨ ¬P. *)
Definition Stable (P : Prop) : Prop := ~ ~ P -> P.
Definition Dec (P : Prop) : Prop := P \/ ~ P.

Lemma dec_stable : forall P, Dec P -> Stable P.
Proof. intros P [H|H] Hnn; [exact H | contradiction (Hnn H)]. Qed.

Lemma lem_dne : LEM -> DNE.
Proof. intros XM P; apply dec_stable, XM. Qed.

Lemma dne_lem : DNE -> LEM.
Proof.
  intros D P; apply D; intro H.
  apply H; right; intro p; apply H; left; exact p.
Qed.

Lemma lem_lpo : LEM -> LPO.
Proof.
  intros XM f.
  destruct (XM (exists n, f n = true)) as [H|H]; [right; exact H | left].
  intro n; destruct (f n) eqn:E; [exfalso; apply H; exists n; exact E | reflexivity].
Qed.

Lemma lpo_mp : LPO -> MP.
Proof. intros L f Hn; destruct (L f) as [H|H]; [contradiction | exact H]. Qed.
