(** * TD04, TD05 (file TDAudit): which parts of the candidates' shape the targets force

    Audit of the assumptions behind Profile + SD and T1 (docs/td-v1.md).
    No candidate is defined here.  Every statement quantifies over the
    objects of D1 ([JDDomain]) or of the synthetic component model
    ([JCComp]) and names no observation, so it says what the targets and
    the split into a writer and a reader force by themselves.

    One execution, both sides separate.
    - [writer_ctx]: two writers of the same length that no reader tells
      apart by [QCross] are equal.
    - [reader_ctx]: two readers are told apart by no writer through [QEnd]
      exactly when their starts and message ends are equal.
      [reader_ctx_cross]: then none tells them apart by [QCross] either.
      So the observation of T1 is, up to the number of bytes written, the
      quotient by "no partner tells them apart".  It comes from the targets,
      the split, and the range of partners.

    Components, all valid readers.
    - [comp_ctx]: two writers, one of at least two messages, that no valid
      reader tells apart by [QCross] are the same chunks.  The quotient is
      then the identity on such writers: nothing is abstracted.
      The proof uses readers built for the pair, so it does not
      transfer to a restricted class of readers.

    Contracts.  A contract is a fact about the writer and a fact about the
    reader; it is sound for [Q] against a class [R] of readers if no two
    components that meet them violate [Q] ([Sound]).  [R] is any class that
    can cut the input after any number of bytes ([Cuts]): all valid readers
    ([cuts_valid]), or the synthetic language ([cuts_dsl]).
    - [no_exact_contract]: no single contract accepts exactly the safe
      pairs.  [JCComp.answer_not_rect] is the same for the violating
      pairs.
    - [no_finite_contracts]: no finite list of sound contracts accepts
      every safe pair.  A contract theory for these targets needs an
      infinite or parametrised family, or gives up some safe pairs.

    No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes MTSufficiency JDDomain JDProfile JCLocal JCComp.
Import ListNotations.

(** ** One execution *)
Theorem writer_ctx w1 w2 : WChain 0 w1 -> WChain 0 w2 -> wend w1 = wend w2 ->
  (forall r, Legal (Ex w1 r) -> Legal (Ex w2 r) -> (QCross (Ex w1 r) <-> QCross (Ex w2 r))) -> w1 = w2.
Proof.
  intros W1 W2 E H. destruct (list_eq_dec two_dec w1 w2) as [X|N]; [exact X|exfalso].
  destruct (writers_apart w1 0 w2 W1 W2 E N) as (r & C & U & D).
  assert (K : QCross (Ex w1 r) <-> QCross (Ex w2 r)).
  { apply H; (split; [assumption|split; [exact C|]]); cbn [wr rd]; [exact U|]. rewrite <- E. exact U. }
  rewrite !inside_cross in D. tauto.
Qed.

Lemma marks_obs w r1 r2 : marks r1 = marks r2 -> t1_obs (Ex w r1) = t1_obs (Ex w r2).
Proof. intros E. unfold t1_obs. cbn [wr rd]. rewrite E. reflexivity. Qed.

Theorem reader_ctx r1 r2 : RChain 0 r1 -> RChain 0 r2 ->
  ((forall w, Legal (Ex w r1) -> Legal (Ex w r2) -> (QEnd (Ex w r1) <-> QEnd (Ex w r2))) <-> marks r1 = marks r2).
Proof.
  intros C1 C2. split.
  - intros H. destruct (list_eq_dec two_dec (marks r1) (marks r2)) as [X|N]; [exact X|exfalso].
    destruct (below_some r1) as (n1 & P1 & B1), (below_some r2) as (n2 & P2 & B2).
    destruct (readers_apart r1 r2 0 0 0 (n1 + n2) (le_n _) (le_n _) ltac:(lia) C1 C2) as (w & W & E & _ & D);
      [intros x y z I; specialize (B1 x y z I); lia|intros x y z I; specialize (B2 x y z I); lia|exact N|].
    assert (K : QEnd (Ex w r1) <-> QEnd (Ex w r2)).
    { apply H; (split; [exact W|split; [assumption|]]); intros x y z I; unfold wend; cbn [wr]; rewrite E;
        [specialize (B1 x y z I)|specialize (B2 x y z I)]; lia. }
    unfold Off in D. unfold QEnd in K. cbn [wr rd] in K. tauto.
  - intros E w _ _. rewrite <- (proj2 (t1_exact (Ex w r1))), <- (proj2 (t1_exact (Ex w r2))), (marks_obs w r1 r2 E). reflexivity.
Qed.

Theorem reader_ctx_cross r1 r2 w : marks r1 = marks r2 -> (QCross (Ex w r1) <-> QCross (Ex w r2)).
Proof. intros E. rewrite <- (proj1 (t1_exact (Ex w r1))), <- (proj1 (t1_exact (Ex w r2))), (marks_obs w r1 r2 E). reflexivity. Qed.

(** ** Components *)
Definition chunks_dec : forall x y : list bytes, {x = y} + {x <> y} := list_eq_dec (list_eq_dec Byte.byte_eq_dec).

Theorem comp_ctx w w' : WOk w -> WOk w' -> 2 <= length w ->
  (forall r, Valid r -> (QCross (sys w r) <-> QCross (sys w' r))) -> w = w'.
Proof.
  intros O O' L H.
  apply (comp_writer_bound (fun x => if chunks_dec x w' then w else x) (fun r : rdesc => r)); auto.
  - intros x y r r' _ _ V _ Ex Er. subst r'.
    destruct (chunks_dec x w') as [->|_], (chunks_dec y w') as [->|_]; try subst; try reflexivity; [symmetry|]; exact (H r V).
  - destruct (chunks_dec w w'), (chunks_dec w' w'); congruence.
Qed.

(** ** Contracts *)
Definition contract : Type := (list bytes -> Prop) * (rdesc -> Prop).
Definition Meets (c : contract) (w : list bytes) (r : rdesc) : Prop := fst c w /\ snd c r.
(** Sound against the readers of the class [R]. *)
Definition Sound (R : rdesc -> Prop) (Q : exec -> Prop) (c : contract) : Prop :=
  forall w r, WOk w -> R r -> Meets c w r -> ~ Q (sys w r).
(** The class can cut the input after any number of bytes. *)
Definition Cuts (R : rdesc -> Prop) : Prop := forall i, R (interp (Cut (S i))).

(** The writer sends [n + 2] bytes, the first message of [i + 1]; the
    reader takes [i + 1] bytes and closes. *)
Definition wi (n i : nat) : list bytes := [repeat ax (S i); repeat ax (S n - i)].
Definition ri (i : nat) : rdesc := interp (Cut (S i)).

Lemma wi_ok n i : i <= n -> WOk (wi n i).
Proof. intros L. unfold wi. replace (S n - i) with (S (n - i)) by lia. repeat constructor; discriminate. Qed.

Lemma wi_sys n i j : i <= n -> j <= n -> sys (wi n i) (ri j) = Ex [(0, S i); (S i, S (S n))] [(0, S j, S (S n))].
Proof.
  intros Li Lj. unfold sys. f_equal.
  - unfold wi. cbn [wmsgs]. rewrite !repeat_length. repeat (f_equal; try lia).
  - assert (E : length (concat (wi n i)) = S (S n)).
    { unfold wi. cbn [concat]. rewrite !length_app, !repeat_length. cbn [length]. lia. }
    rewrite (run_one (ri j) _ (S j) (S (S n))); [reflexivity| |lia].
    unfold ri, interp. rewrite E. replace (S j <=? S (S n)) with true by (symmetry; apply Nat.leb_le; lia). reflexivity.
Qed.

Lemma wi_safe n i : i <= n -> ~ QCross (sys (wi n i) (ri i)) /\ ~ QEnd (sys (wi n i) (ri i)).
Proof.
  intros L. rewrite (wi_sys n i i L L). split.
  - intros (s & m & c & [E|[]] & H). injection E as <- <- <-. apply (H 0 (S i)); [left; reflexivity|lia].
  - intros (s & m & c & b & [E|[]] & [F|[F|[]]] & N); injection E as <- <- <-; injection F; lia.
Qed.

Lemma wi_bad n i j : i < j -> j <= n -> QCross (sys (wi n i) (ri j)) /\ QEnd (sys (wi n i) (ri j)).
Proof.
  intros L Lj. rewrite (wi_sys n i j ltac:(lia) Lj). split.
  - exists 0, (S j), (S (S n)). split; [left; reflexivity|]. intros a b [E|[E|[]]]; injection E as <- <-; lia.
  - exists 0, (S j), (S (S n)), (S i). split; [left; reflexivity|]. split; [left; reflexivity|lia].
Qed.

(** Two safe pairs of the family never meet one sound contract. *)
Lemma wi_apart R Q n c i j : Cuts R -> Q = QCross \/ Q = QEnd -> Sound R Q c -> i < j -> j <= n ->
  Meets c (wi n i) (ri i) -> Meets c (wi n j) (ri j) -> False.
Proof.
  intros HR HQ S L Lj (A & _) (_ & B). apply (S (wi n i) (ri j)); [apply wi_ok; lia|apply HR|split; assumption|].
  destruct (wi_bad n i j L Lj). destruct HQ as [->| ->]; assumption.
Qed.

Theorem no_finite_contracts (R : rdesc -> Prop) Q (cs : list contract) : Cuts R -> Q = QCross \/ Q = QEnd ->
  (forall c, In c cs -> Sound R Q c) ->
  ~ (forall w r, WOk w -> R r -> ~ Q (sys w r) -> exists c, In c cs /\ Meets c w r).
Proof.
  intros HR HQ S H. set (n := length cs).
  assert (K : forall m, m <= n -> exists ks, length ks = m /\ NoDup ks /\ incl ks (List.seq 0 n) /\
    forall k, In k ks -> exists i c, i < m /\ nth_error cs k = Some c /\ Meets c (wi n i) (ri i)).
  { induction m as [|m IH]; intros L.
    - exists []. split; [reflexivity|]. split; [constructor|]. split; [intros x []|intros k []].
    - destruct (IH ltac:(lia)) as (ks & El & Nd & In1 & F).
      destruct (H (wi n m) (ri m) (wi_ok n m ltac:(lia)) (HR m)) as (c & Ic & M);
        [destruct (wi_safe n m ltac:(lia)); destruct HQ as [->| ->]; assumption|].
      apply In_nth_error in Ic as (k & Ek).
      assert (Nk : ~ In k ks).
      { intros I. destruct (F k I) as (i & c' & Li & Ek' & M'). assert (c' = c) as -> by congruence.
        exact (wi_apart R Q n c i m HR HQ (S c (nth_error_In _ _ Ek)) Li ltac:(lia) M' M). }
      exists (k :: ks). split; [cbn; lia|]. split; [constructor; assumption|]. split.
      + intros x [<-|I]; [|exact (In1 x I)]. apply in_seq. split; [lia|]. cbn. apply nth_error_Some. congruence.
      + intros x [<-|I]; [exists m, c; auto|]. destruct (F x I) as (i & c' & Li & U). exists i, c'. split; [lia|exact U]. }
  destruct (K n (le_n _)) as (ks & El & Nd & In1 & F).
  destruct (H (wi n n) (ri n) (wi_ok n n (le_n _)) (HR n)) as (c & Ic & M);
    [destruct (wi_safe n n (le_n _)); destruct HQ as [->| ->]; assumption|].
  apply In_nth_error in Ic as (k & Ek).
  assert (Ik : In k ks).
  { apply (NoDup_length_incl (l' := List.seq 0 n) Nd); [rewrite length_seq; lia|exact In1|]. apply in_seq. split; [lia|]. cbn. apply nth_error_Some. congruence. }
  destruct (F k Ik) as (i & c' & Li & Ek' & M'). assert (c' = c) as -> by congruence.
  exact (wi_apart R Q n c i n HR HQ (S c (nth_error_In _ _ Ek)) Li (le_n _) M' M).
Qed.

Corollary no_exact_contract (R : rdesc -> Prop) Q : Cuts R -> Q = QCross \/ Q = QEnd ->
  ~ exists c : contract, forall w r, WOk w -> R r -> (Meets c w r <-> ~ Q (sys w r)).
Proof.
  intros HR HQ (c & H). apply (no_finite_contracts R Q [c] HR HQ).
  - intros c' [<-|[]] w r O V M. exact (proj1 (H w r O V) M).
  - intros w r O V N. exists c. split; [left; reflexivity|]. exact (proj2 (H w r O V) N).
Qed.

(** The two classes in use: all valid readers, and the synthetic language. *)
Lemma cuts_valid : Cuts Valid.
Proof. intros i. apply dsl_valid. Qed.
Lemma cuts_dsl D : Cuts (InDSL D).
Proof. intros i. exists (Cut (S i)). split; [exact I|reflexivity]. Qed.
