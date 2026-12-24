(** * SD217-SD218 (file SDR3): R3, the semantic integrity of a forwarded message

    First version of the requirement R3 of SD-II (docs/sd-ii-b-v1.md).  It is
    a candidate, not a frozen definition.

    Aspects.  A view of a message is observed through aspects [A] (method,
    target, one field name, content ...); [nf x v] is the normal form of
    aspect [x] in view [v].  [nf] is one function for the whole system: it
    is where the normalizations that HTTP allows are written down.

    Steps.  What a component may do to a message is a declared [step]: a
    function [edit] and the aspects [granted] it may change ([Framed]).
    [allowed t a b]: the next component's view [b] has, in every aspect,
    the normal form of [edit t a].  A step is fixed before any execution
    and [allowed_determined] says it leaves no choice beyond [nf]: no
    relation can be picked per case to make the property true.

    Decisions.  A check records the component, the message, the view it
    was made on, the guard that passed and the aspects [D] the guard reads
    ([Reads]).

    [R3] has three clauses, over all components and all messages:
    - [R3sem]: every message a component takes comes from a message of the
      previous component and is an [allowed] result of it;
    - [R3int]: a check is made on the component's own view of that
      message, in the aspects the guard reads;
    - [R3dec]: the guard still holds on every later view of the message.

    [r3_transport]: [R3dec] follows from the other two when no later step
    is granted an aspect the guard reads ([Untouched]).  [r3_transport_stable]
    is the same with the weaker [StableG].  [sem_int_not_dec]: a declared,
    allowed edit can still invalidate an earlier decision, so [R3dec] is a
    clause of its own.

    R6 is separate: [Gated] (every message forwarded was itself checked)
    with [R3] gives the guard downstream ([gated_safe]); [r3_not_gated]:
    checking the first request only satisfies [R3].

    Relation to [SDAudit.RequestIntegrity] (SD218): [sem_of_csi]: on one
    hop, [CommitSemIntegrity] with the policy [allowed t] is [R3sem];
    [ri_not_r3]: [RequestIntegrity] with that policy does not give [R3dec],
    since it does not mention decisions.  [allowed_preserve]: with the
    request aspects, an allowed result satisfies [SDSemPolicy.Preserve] on
    the field names that are not granted; [preserve_id]: [Preserve] on all
    names is [allowed] of the identity step. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec SDGeneric SDTrans SDSemPolicy SDAudit.
From FvHttp Require SDTransMulti.
Import ListNotations.

Section R3.
  Variables (V A N : Type) (nf : A -> V -> N).

  (** ** Steps *)
  Record step := Step { edit : V -> V; granted : A -> Prop }.

  Definition Framed (t : step) : Prop := forall x a, ~ granted t x -> nf x (edit t a) = nf x a.
  Definition allowed (t : step) (a b : V) : Prop := forall x, nf x b = nf x (edit t a).

  Theorem allowed_determined t a b c : allowed t a b -> allowed t a c -> forall x, nf x b = nf x c.
  Proof. intros B C x. rewrite (B x), (C x). reflexivity. Qed.

  Theorem allowed_keeps t a b x : Framed t -> ~ granted t x -> allowed t a b -> nf x b = nf x a.
  Proof. intros F G H. rewrite (H x). exact (F x a G). Qed.

  (** ** Guards *)
  Definition Reads (G : V -> Prop) (D : A -> Prop) : Prop :=
    forall a b, (forall x, D x -> nf x a = nf x b) -> G a -> G b.
  Definition StableG (t : step) (G : V -> Prop) : Prop := forall a b, G a -> allowed t a b -> G b.

  Theorem untouched_stable t G D : Framed t -> Reads G D -> (forall x, D x -> ~ granted t x) -> StableG t G.
  Proof.
    intros F R U a b Ga H. apply (R a b); [|exact Ga]. intros x Dx. symmetry. exact (allowed_keeps t a b x F (U x Dx) H).
  Qed.

  (** ** Executions: components [0 .. n], the messages each takes *)
  Record exec := Exec {
    last : nat;
    msgs : nat -> nat;
    src : nat -> nat -> nat -> Prop;            (* [src k j i]: message [j] of [S k] comes from message [i] of [k] *)
    view : nat -> nat -> V;
    st : nat -> step;                           (* the declared step of component [k] *)
    chk : nat -> nat -> V -> (V -> Prop) -> (A -> Prop) -> Prop }.

  Variable e : exec.

  Inductive anc (k i : nat) : nat -> nat -> Prop :=
  | anc_refl : anc k i k i
  | anc_step m j j' : anc k i m j -> m < last e -> j' < msgs e (S m) -> src e m j' j -> anc k i (S m) j'.

  Definition R3sem : Prop :=
    forall k j, k < last e -> j < msgs e (S k) ->
      (exists i, i < msgs e k /\ src e k j i) /\ (forall i, src e k j i -> allowed (st e k) (view e k i) (view e (S k) j)).
  Definition R3int : Prop :=
    forall k i v G D, chk e k i v G D -> G v /\ Reads G D /\ forall x, D x -> nf x v = nf x (view e k i).
  Definition R3dec : Prop :=
    forall k i v G D, chk e k i v G D -> forall m j, anc k i m j -> G (view e m j).
  Definition R3 : Prop := R3sem /\ R3int /\ R3dec.

  Definition Untouched : Prop :=
    forall k i v G D, chk e k i v G D -> forall m, k <= m -> m < last e -> forall x, D x -> ~ granted (st e m) x.

  Lemma anc_le k i m j : anc k i m j -> k <= m.
  Proof. induction 1; lia. Qed.

  Theorem r3_transport_stable :
    R3sem -> R3int -> (forall k i v G D, chk e k i v G D -> forall m, k <= m -> m < last e -> StableG (st e m) G) -> R3dec.
  Proof.
    intros S I St k i v G D C m j H. destruct (I _ _ _ _ _ C) as (Gv & R & E).
    induction H as [|m j j' H IH Lm Lj Sr]; [exact (R _ _ E Gv)|].
    exact (St _ _ _ _ _ C m (anc_le _ _ _ _ H) Lm _ _ IH (proj2 (S m j' Lm Lj) j Sr)).
  Qed.

  Theorem r3_transport : (forall m, Framed (st e m)) -> R3sem -> R3int -> Untouched -> R3.
  Proof.
    intros F S I U. split; [exact S|]. split; [exact I|]. apply r3_transport_stable; [exact S|exact I|].
    intros k i v G D C m Lk Lm. destruct (I _ _ _ _ _ C) as (_ & R & _).
    exact (untouched_stable _ G D (F m) R (U _ _ _ _ _ C m Lk Lm)).
  Qed.

  (** ** R6: every forwarded message was itself checked *)
  Definition Gated (k : nat) (G : V -> Prop) : Prop :=
    forall i m j, k < m -> anc k i m j -> exists v D, chk e k i v G D.

  Theorem gated_safe k G : R3dec -> Gated k G -> forall i m j, k < m -> anc k i m j -> G (view e m j).
  Proof. intros H Gt i m j L An. destruct (Gt i m j L An) as (v & D & C). exact (H _ _ _ _ _ C m j An). Qed.
End R3.

Arguments Step {V A}. Arguments edit {V A}. Arguments granted {V A}.
Arguments allowed {V A N}. Arguments Framed {V A N}. Arguments Exec {V A}.
Arguments R3 {V A N}. Arguments R3sem {V A N}. Arguments R3int {V A N}. Arguments R3dec {V A}. Arguments Gated {V A}.
Arguments view {V A}. Arguments anc {V A}. Arguments Reads {V A N}.

(** ** Witnesses.  One aspect, the target; targets are numbers, 9 is the restricted one. *)
Definition nf1 (_ : unit) (v : nat) : nat := v.
Definition idstep : step nat unit := Step (fun v => v) (fun _ => False).
Definition to9 : step nat unit := Step (fun _ => 9) (fun _ => True).
Definition open_t (v : nat) : Prop := v <> 9.
Definition all1 (_ : unit) : Prop := True.
Definition same (k j i : nat) : Prop := j = i.
(** One message, two components; the first checks its view [c] of it. *)
Definition two (t : step nat unit) (c a b : nat) : exec nat unit :=
  Exec 1 (fun _ => 1) same (fun k _ => match k with 0 => a | _ => b end) (fun _ => t)
    (fun k i v G D => k = 0 /\ i = 0 /\ v = c /\ G = open_t /\ D = all1).

Lemma open_reads : Reads nf1 open_t all1.
Proof. intros a b E H. unfold nf1 in E. rewrite <- (E tt I). exact H. Qed.

Lemma two_sem t c a b : allowed nf1 t a b -> R3sem nf1 (two t c a b).
Proof.
  intros H k j Lk Lj. cbn in *. assert (k = 0) as -> by lia. assert (j = 0) as -> by lia.
  split; [exists 0; split; [lia|reflexivity]|]. intros i E. exact H.
Qed.

(** The two parties read different targets (PH-13 to PH-15): no declared step explains it. *)
Theorem views_differ : ~ R3sem nf1 (two idstep 1 1 9) /\ ~ R3dec (two idstep 1 1 9).
Proof.
  split.
  - intros H. destruct (H 0 0) as (_ & E); [cbn; lia|cbn; lia|]. specialize (E 0 eq_refl tt). discriminate E.
  - intros H. apply (H 0 0 1 open_t all1 ltac:(cbn; auto) 1 0); [|reflexivity].
    apply (anc_step _ _ _ 0 0 0 0 0); [constructor|cbn; lia|cbn; lia|reflexivity].
Qed.

(** One component decides on one reading and uses another (PH-27). *)
Theorem int_needed : R3sem nf1 (two idstep 1 9 9) /\ ~ R3int nf1 (two idstep 1 9 9).
Proof.
  split; [apply two_sem; intros x; reflexivity|].
  intros H. destruct (H 0 0 1 open_t all1 ltac:(cbn; auto)) as (_ & _ & E). specialize (E tt I). discriminate E.
Qed.

(** A declared rewrite after the check: allowed, and the decision is lost. *)
Theorem sem_int_not_dec :
  Framed nf1 to9 /\ R3sem nf1 (two to9 1 1 9) /\ R3int nf1 (two to9 1 1 9) /\ ~ R3dec (two to9 1 1 9).
Proof.
  split; [intros x a H; destruct (H I)|]. split; [apply two_sem; intros x; reflexivity|]. split.
  - intros k i v G D (-> & -> & -> & -> & ->). split; [discriminate|]. split; [exact open_reads|]. intros x _. reflexivity.
  - intros H. apply (H 0 0 1 open_t all1 ltac:(cbn; auto) 1 0); [|reflexivity].
    apply (anc_step _ _ _ 0 0 0 0 0); [constructor|cbn; lia|cbn; lia|reflexivity].
Qed.

(** The unchanged message: all of R3 holds, so it is not vacuously false. *)
Theorem r3_holds : R3 nf1 (two idstep 1 1 1).
Proof.
  apply r3_transport; [intros m x a _; reflexivity|apply two_sem; intros x; reflexivity| |intros k i v G D _ m _ _ x _ F; exact F].
  intros k i v G D (-> & -> & -> & -> & ->). split; [discriminate|]. split; [exact open_reads|]. intros x _. reflexivity.
Qed.

(** Only the first of two requests is checked (PH-11): R3 holds, the gate does not,
    and the second request reaches the next component with the restricted target. *)
Definition first_only : exec nat unit :=
  Exec 1 (fun _ => 2) same (fun _ i => match i with 0 => 1 | _ => 9 end) (fun _ => idstep)
    (fun k i v G D => k = 0 /\ i = 0 /\ v = 1 /\ G = open_t /\ D = all1).

Theorem r3_not_gated : R3 nf1 first_only /\ ~ Gated first_only 0 open_t /\ ~ open_t (view first_only 1 1).
Proof.
  split; [|split].
  - apply r3_transport; [intros m x a _; reflexivity| | |intros k i v G D _ m _ _ x _ F; exact F].
    + intros k j Lk Lj. split; [exists j; split; [exact Lj|reflexivity]|]. intros i E. cbn in E. unfold same in E. subst i. intros x. reflexivity.
    + intros k i v G D (-> & -> & -> & -> & ->). split; [discriminate|]. split; [exact open_reads|]. intros x _. reflexivity.
  - intros H. destruct (H 1 1 1) as (v & D & C); [lia| |destruct C as (_ & C & _); discriminate C].
    apply (anc_step _ _ _ 0 1 0 1 1); [constructor|cbn; lia|cbn; lia|reflexivity].
  - intros H. apply H. reflexivity.
Qed.

(** ** SD218: the existing RequestIntegrity *)
Section RI.
  Variables (V A N : Type) (nf : A -> V -> N) (t : step V A).
  Variables (UA : Type) (H0 : hop UA) (Hn : hop nat) (s : nat -> option nat) (c0 cf : nat -> V).

  Definition hop_exec chk : exec V A :=
    Exec 1 (fun k => match k with 0 => length (hr H0) | _ => length (hr Hn) end)
      (fun _ p i => exists j, SDTransMulti.Own Hn p j /\ s j = Some i)
      (fun k => match k with 0 => c0 | _ => cf end) (fun _ => t) chk.

  Theorem sem_of_csi chk :
    CommitSemIntegrity _ _ _ H0 Hn s (fun i => Some (c0 i)) (fun p => Some (cf p)) (allowed nf t) -> R3sem nf (hop_exec chk).
  Proof.
    intros C k p Lk Lp. cbn in Lk, Lp. assert (k = 0) as -> by lia.
    destruct (C p Lp) as (j & i & a & c & O & S & L & Ea & Ec & P & U). injection Ea as <-. injection Ec as <-.
    split; [exists i; split; [exact L|exists j; auto]|].
    intros i' (j' & O' & S'). destruct (U j' i' O' S') as (_ & ->). exact P.
  Qed.
End RI.

Theorem ri_not_r3 :
  RequestIntegrity H0a (Hop (hw H0a) (hr H0a)) (fun j => Some j) (fun _ => Some 1) (fun _ => Some 9) (allowed nf1 to9) /\
  ~ R3dec (hop_exec nat unit to9 nat H0a (Hop (hw H0a) (hr H0a)) (fun j => Some j) (fun _ => 1) (fun _ => 9)
      (fun k i v G D => k = 0 /\ i = 0 /\ v = 1 /\ G = open_t /\ D = all1)).
Proof.
  assert (OW : forall p j, SDTransMulti.Own (Hop (hw H0a) (hr H0a)) p j <-> p = 0 /\ j = 0).
  { intros p j. split.
    - intros (m & w & E & Iw & <- & _). destruct Iw as [<-|[]]. destruct p as [|[|p]]; cbn in E; try discriminate E. auto.
    - intros (-> & ->). exists (RM 0 (fu 0)), (WM 0 0 (fu 0)). repeat split; cbn; auto. }
  split.
  - split; [|split; [|split]].
    + intros m [<-|[]]. exists (WM 0 0 (fu 0)). split; [cbn; auto|split; [reflexivity|auto]].
    + intros j k a b Ej Ek _. destruct j as [|[|j]], k as [|[|k]]; cbn in Ej, Ek; try discriminate; reflexivity.
    + intros k k' m m' i Ek Ek' _ _. destruct k as [|[|k]], k' as [|[|k']]; cbn in Ek, Ek'; try discriminate; reflexivity.
    + intros p Lp. cbn in Lp. assert (p = 0) as -> by lia. exists 0, 0, 1, 9.
      split; [apply OW; auto|]. split; [reflexivity|]. split; [cbn; lia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [intros x; reflexivity|]. intros j' i' O E. apply OW in O as (_ & ->). injection E as <-. auto.
  - intros H. apply (H 0 0 1 open_t all1 ltac:(cbn; auto) 1 0); [|reflexivity].
    apply (anc_step _ _ _ 0 0 0 0 0); [constructor|cbn; lia|cbn; lia|]. exists 0. split; [apply OW; auto|reflexivity].
Qed.

(** ** The request aspects, and [Preserve] *)
Inductive aspect := AMethod | ATarget | AField (nm : bytes) | AContent.

Definition rnf (x : aspect) (r : request) : list bytes :=
  match x with
  | AMethod => [req_method r]
  | ATarget => [req_target r]
  | AField nm => fnorm (field_values nm (req_fields r))
  | AContent => [req_body r]
  end.

Definition rid : step request aspect := Step (fun r => r) (fun _ => False).

Theorem allowed_preserve (t : step request aspect) (keep : bytes -> bool) a c :
  Framed rnf t -> ~ granted t AMethod -> ~ granted t ATarget -> ~ granted t AContent ->
  (forall nm, keep nm = true -> ~ granted t (AField nm)) -> allowed rnf t a c -> Preserve keep a c.
Proof.
  intros F M T B K H. repeat split.
  - pose proof (allowed_keeps _ _ _ rnf t a c AMethod F M H) as E. injection E as E. exact E.
  - pose proof (allowed_keeps _ _ _ rnf t a c ATarget F T H) as E. injection E as E. exact E.
  - pose proof (allowed_keeps _ _ _ rnf t a c AContent F B H) as E. injection E as E. exact E.
  - intros nm Kn. exact (allowed_keeps _ _ _ rnf t a c (AField nm) F (K nm Kn) H).
Qed.

Theorem preserve_id a c : Preserve (fun _ => true) a c <-> allowed rnf rid a c.
Proof.
  split.
  - intros (M & T & B & F) x. destruct x as [| |nm|]; cbn; [rewrite M|rewrite T|apply F|rewrite B]; reflexivity.
  - apply allowed_preserve; [intros x r _; reflexivity|intros []|intros []|intros []|intros nm _ []].
Qed.
