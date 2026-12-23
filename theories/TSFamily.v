(** * TDS11–TDS14 (file TSFamily): a heterogeneous family of local theories

    TD-Σ-II-A, docs/td-sigma-ii-a-v1.md.  Protocol independent: nothing
    here mentions HTTP.  [TSProto] instantiates it on D1.

    - TDS11 [theory]: the least interface of a local theory over common
      objects [X] and questions [Q] with a meaning [Truth]: a domain
      [dom], an observation [alpha] into its own space [O], and what it
      says, [says q o b] ("on observation [o] the answer to [q] is [b]").
      What a theory says is a relation, not a function: a theory may say
      nothing ([Answers] fails), and its verdict is not required to be a
      boolean function (the SD verdict is stated as a proposition on its
      carrier; whether it can be decided from the carrier alone is a
      separate question).  [Sound]: whatever
      it says on its domain is true.  The carrier P_i of the registry is
      used only through the observation it gives, [alpha].
    - TDS12 [Sig], [emb]: the tagged disjoint union of the observation
      spaces and its natural embeddings.  [emb_label], [emb_apart]: the
      tag tells theories apart; [emb_inj]: an embedding is injective when
      tags have decidable equality.  [says_sig] is the verdict of the
      union; [says_emb] (proposition Σ-A): on an embedded observation it
      is the verdict of the theory, nothing more and nothing less;
      [sound_emb]: so local soundness carries over.
    - TDS14 [app]: which theories apply to an object, a decidable
      relation, not a function: none or several may apply.  [Says l x q
      b]: some theory of [l] that applies to [x] says [b].  [outcome]
      keeps apart four cases (LE-13): no theory applies ([NotApplicable]),
      some apply and none answers ([NoAnswer]), a single answer
      ([Answer]), and [Conflict].  [sound_answer], [sound_no_conflict]:
      with sound applicable theories an answer is true and there is no
      conflict.  [says_perm]: the outcome depends on the set of theories,
      not on their order.  [conflict_blame]: a conflict means that either
      a theory is unsound or applicability sends a theory outside its
      domain ([AppDom] fails); it does not by itself blame a theory.  [Blind], [blind_same]: applicability computed
      from declared facts alone gives the same theories to two objects
      with the same facts, whatever their answers.
    - TDS13, proposition Σ-B.  [Conservative l l']: every answer of [l] is
      an answer of [l'].  [sound_conservative]: adding theories is
      conservative when all theories of [l'] are sound.  Local
      preservation is not global preservation:
      [cons_changes]: a sound extension still changes the outcome (from
      no answer to an answer), so the outcome is not invariant;
      [unsound_breaks]: one unsound theory turns an answer into a
      conflict; [first_breaks]: under "the first applicable theory
      answers" (a selection), a sound extension that answers nothing
      removes an answer, though every local verdict is unchanged.  The
      examples show that the general guarantee fails without each
      condition, not that every extension with an unsound theory, or every
      other aggregation, fails.

    No axiom. *)

From Stdlib Require Import List Bool Arith Lia Eqdep_dec.
Import ListNotations.

(** ** TDS11: local theories *)
Section Family.
  Variables (X Q : Type) (Truth : Q -> X -> Prop).

  Record theory := Th {
    dom : X -> Prop;
    O : Type;
    alpha : X -> O;
    says : Q -> O -> bool -> Prop }.

  Definition Says1 (T : theory) (q : Q) (x : X) (b : bool) : Prop := says T q (alpha T x) b.
  Definition Answers (T : theory) (q : Q) (x : X) : Prop := exists b, Says1 T q x b.
  Definition Sound (T : theory) (q : Q) : Prop :=
    forall x, dom T x -> (Says1 T q x true -> Truth q x) /\ (Says1 T q x false -> ~ Truth q x).
  Definition Complete (T : theory) (q : Q) : Prop := forall x, dom T x -> Answers T q x.

  Lemma sound_says T q x b : Sound T q -> dom T x -> Says1 T q x b -> (Truth q x <-> b = true).
  Proof.
    intros S D H. destruct (S x D) as (Y & N). destruct b; [split; [reflexivity|intros _; exact (Y H)]|].
    split; [intros t; exfalso; exact (N H t)|discriminate].
  Qed.

  (** ** TDS12: the tagged disjoint union *)
  Variables (I : Type) (fam : I -> theory).

  Definition Sig : Type := { i : I & O (fam i) }.
  Definition emb (i : I) (p : O (fam i)) : Sig := existT _ i p.
  Definition says_sig (q : Q) (s : Sig) (b : bool) : Prop := says (fam (projT1 s)) q (projT2 s) b.

  Theorem emb_label i p : projT1 (emb i p) = i.
  Proof. reflexivity. Qed.

  Theorem emb_apart i j p p' : i <> j -> emb i p <> emb j p'.
  Proof. intros N E. apply N. exact (f_equal (@projT1 _ _) E). Qed.

  Theorem emb_inj (eqI : forall i j : I, {i = j} + {i <> j}) i p p' : emb i p = emb i p' -> p = p'.
  Proof. intros E. exact (inj_pair2_eq_dec I eqI _ i p p' E). Qed.

  Theorem says_emb i q p b : says_sig q (emb i p) b <-> says (fam i) q p b.
  Proof. reflexivity. Qed.

  Theorem sound_emb i q x b : Sound (fam i) q -> dom (fam i) x ->
    says_sig q (emb i (alpha (fam i) x)) b -> (Truth q x <-> b = true).
  Proof. intros S D H. exact (sound_says _ _ _ _ S D H). Qed.

  (** ** TDS14: applicability and the outcome of a family *)
  Variable app : I -> X -> bool.

  Definition AppDom : Prop := forall i x, app i x = true -> dom (fam i) x.
  Definition Says (l : list I) (x : X) (q : Q) (b : bool) : Prop :=
    exists i, In i l /\ app i x = true /\ Says1 (fam i) q x b.
  Definition NotApplicable l x : Prop := forall i, In i l -> app i x = false.
  Definition NoAnswer l x q : Prop := ~ NotApplicable l x /\ ~ Says l x q true /\ ~ Says l x q false.
  Definition Answer l x q b : Prop := Says l x q b /\ ~ Says l x q (negb b).
  Definition Conflict l x q : Prop := Says l x q true /\ Says l x q false.
  Definition AllSound (l : list I) q : Prop := forall i, In i l -> Sound (fam i) q.

  Theorem sound_answer l x q b : AppDom -> AllSound l q -> Says l x q b -> (Truth q x <-> b = true).
  Proof. intros A S (i & Il & Ap & H). exact (sound_says _ _ _ _ (S i Il) (A i x Ap) H). Qed.

  Theorem sound_no_conflict l x q : AppDom -> AllSound l q -> ~ Conflict l x q.
  Proof.
    intros A S (Y & N). pose proof (proj2 (sound_answer _ _ _ _ A S Y) eq_refl) as T.
    apply (proj1 (sound_answer _ _ _ _ A S N)) in T. discriminate.
  Qed.

  Corollary conflict_blame l x q : Conflict l x q -> ~ (AppDom /\ AllSound l q).
  Proof. intros C (A & S). exact (sound_no_conflict l x q A S C). Qed.

  Corollary sound_answer_says l x q b : AppDom -> AllSound l q -> Says l x q b -> Answer l x q b.
  Proof.
    intros A S H. split; [exact H|]. intros H'. apply (sound_no_conflict l x q A S).
    destruct b; [exact (conj H H')|exact (conj H' H)].
  Qed.

  Theorem says_perm l l' x q b : (forall i, In i l <-> In i l') -> Says l x q b <-> Says l' x q b.
  Proof. intros P. split; intros (i & Il & H); exists i; split; [apply P|exact H|apply P|exact H]; exact Il. Qed.

  Definition Blind {F} (facts : X -> F) : Prop := exists g : I -> F -> bool, forall i x, app i x = g i (facts x).

  Theorem blind_same {F} (facts : X -> F) x y : Blind facts -> facts x = facts y -> forall i, app i x = app i y.
  Proof. intros (g & G) E i. rewrite !G, E. reflexivity. Qed.

  (** ** TDS13: conservative extension *)
  Definition Conservative (l l' : list I) : Prop := forall x q b, Answer l x q b -> Answer l' x q b.

  Theorem sound_conservative l l' q : AppDom -> incl l l' -> AllSound l' q ->
    forall x b, Answer l x q b -> Answer l' x q b.
  Proof.
    intros A L S x b ((i & Il & H) & _). apply (sound_answer_says _ _ _ _ A S). exists i. split; [exact (L i Il)|exact H].
  Qed.

  (** Under a selection, the first applicable theory alone answers. *)
  Fixpoint First (l : list I) (x : X) (q : Q) (b : bool) : Prop :=
    match l with [] => False | i :: l => if app i x then Says1 (fam i) q x b else First l x q b end.
End Family.

Arguments Th {X Q}.

(** ** TDS13: the three synthetic examples *)
Module Synthetic.
  (* One object, one question, true. *)
  Definition truth (_ : unit) (_ : unit) : Prop := True.
  Definition says_yes : unit -> unit -> bool -> Prop := fun _ _ b => b = true.
  Definition says_no : unit -> unit -> bool -> Prop := fun _ _ b => b = false.
  Definition says_none : unit -> unit -> bool -> Prop := fun _ _ _ => False.
  Definition T (s : unit -> unit -> bool -> Prop) : theory unit unit := Th (fun _ => True) unit (fun x => x) s.
  Definition fam (n : nat) : theory unit unit := match n with 0 => T says_none | 1 => T says_yes | _ => T says_no end.
  Definition app (_ : nat) (_ : unit) : bool := true.

  Lemma sound_yes : Sound unit unit truth (T says_yes) tt.
  Proof. intros x _. split; [intros _; exact I|intros H; discriminate H]. Qed.
  Lemma sound_none : Sound unit unit truth (T says_none) tt.
  Proof. intros x _. split; intros H; destruct H. Qed.
  Lemma app_dom : AppDom unit unit nat fam app.
  Proof. intros [|[|n]] x _; exact I. Qed.

  Theorem cons_changes :
    AllSound unit unit truth nat fam [0; 1] tt /\
    NoAnswer unit unit nat fam app [0] tt tt /\ Answer unit unit nat fam app [0; 1] tt tt true.
  Proof.
    split; [intros i [<-|[<-|[]]]; [exact sound_none|exact sound_yes]|]. split.
    - split; [intros N; discriminate (N 0 (or_introl eq_refl))|].
      split; intros (i & [<-|[]] & _ & H); destruct H.
    - apply (sound_answer_says unit unit truth nat fam app _ _ _ _ app_dom).
      + intros i [<-|[<-|[]]]; [exact sound_none|exact sound_yes].
      + exists 1. split; [right; left; reflexivity|split; reflexivity].
  Qed.

  Theorem unsound_breaks :
    Answer unit unit nat fam app [1] tt tt true /\ Conflict unit unit nat fam app [1; 2] tt tt /\
    ~ Sound unit unit truth (fam 2) tt.
  Proof.
    split; [|split].
    - split; [exists 1; split; [left; reflexivity|split; reflexivity]|]. intros (i & [<-|[]] & _ & H). discriminate H.
    - split; [exists 1|exists 2]; (split; [cbn; tauto|split; reflexivity]).
    - intros S. exact (proj2 (S tt I) eq_refl I).
  Qed.

  Theorem first_breaks :
    AllSound unit unit truth nat fam [0; 1] tt /\
    First unit unit nat fam app [1] tt tt true /\
    (forall b, ~ First unit unit nat fam app [0; 1] tt tt b).
  Proof.
    split; [intros i [<-|[<-|[]]]; [exact sound_none|exact sound_yes]|]. split; [reflexivity|]. intros b H. destruct H.
  Qed.
End Synthetic.
