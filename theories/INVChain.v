(** * INV31-INV38 (file INVChain): multi-stage event correspondence

    INV-IV.  On top of [INVCore] and [INVEvent]; only [Stdlib] is used
    otherwise.  [INVEvent] relates two kinds of events; a request and
    the response handed to its client are related through several
    stages (dispatch, commit, generation, read).  This file composes
    correspondences.

    INV32 [Comp bs r1 r2 a c]: some intermediate event [b] of [bs]
    relates [a] to [b] and [b] to [c].  [OrderPres]: an earlier source
    has an earlier event (positions in the two histories).
    INV33 the separate notions: source existence [HasSrc], uniqueness
    [Owned], injectivity [AtMostOnce], completeness [Complete], causal
    precedence [Causal]; [owned_not_complete], [complete_not_owned],
    [amo_not_owned]: none implies another.
    INV34 [owned_comp]: unique sources compose; [amo_comp]: at-most-once
    composes; [order_comp]: order preservation composes; [partial_comp].
    INV35 [CReach], [owned_chain]: unique sources through chains of any
    finite length; [amo_chain2]: at-most-once through two layers.
    INV36 one-to-many: [amo_comp_fails] - when one source has two
    intermediate events, at-most-once is lost; [owned_comp_many] - unique
    ownership still composes; [amo_terminal] - restricting to terminal
    intermediate events recovers it.
    INV37 [TermUnique], [term_snoc], [term_snoc_fail]: a terminal event per
    source, stable when a new terminal event has a fresh source.
    INV38 [owned_map], [owned_map_not_reflect], [partial_trace_transfer]:
    sources across an observation map, and transfer of a correspondence
    on observation traces along [INVEvent.ObsFwdSim]. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import INVCore INVEvent.
Import ListNotations.

(** ** INV32-INV33 *)
Section Rel.
  Variables (X Y : Type) (rel : X -> Y -> Prop).

  Definition HasSrc (xs : list X) (y : Y) : Prop := exists x, In x xs /\ rel x y.
  (** Every source has a matching event. *)
  Definition Complete (xs : list X) (ys : list Y) : Prop := forall x, In x xs -> exists y, In y ys /\ rel x y.
  (** The source comes no later than its event, positions in one history. *)
  Definition Causal (px : X -> nat) (py : Y -> nat) (ys : list Y) : Prop := forall x y, In y ys -> rel x y -> px x < py y.

  Lemma owned_src xs y : Owned X Y rel xs y -> HasSrc xs y.
  Proof. intros (x & I & R & _). exists x. auto. Qed.
End Rel.

Theorem owned_not_complete : Owned nat nat eq [0; 1] 0 /\ ~ Complete nat nat eq [0; 1] [0].
Proof.
  split; [exists 0; split; [left; reflexivity|split; [reflexivity|intros x' _ E; exact E]]|].
  intros C. destruct (C 1 (or_intror (or_introl eq_refl))) as (y & [<-|[]] & E). discriminate E.
Qed.

Theorem complete_not_owned : Complete nat nat (fun _ _ => True) [0; 1] [0] /\ ~ Owned nat nat (fun _ _ => True) [0; 1] 0.
Proof.
  split; [intros x _; exists 0; split; [left; reflexivity|exact Logic.I]|].
  intros (x & _ & _ & U). pose proof (U 0 (or_introl eq_refl) Logic.I). pose proof (U 1 (or_intror (or_introl eq_refl)) Logic.I). lia.
Qed.

Theorem amo_not_owned : AtMostOnce nat nat eq [5] /\ ~ Owned nat nat eq [0] 5.
Proof.
  split; [intros i j x y y' Ei Ej _ _; destruct i as [|[]]; destruct j as [|[]]; try discriminate; reflexivity|].
  intros (x & [<-|[]] & E & _). discriminate E.
Qed.

(** ** INV34: composing two correspondences *)
Section Comp.
  Variables (A B C : Type) (r1 : A -> B -> Prop) (r2 : B -> C -> Prop).

  Definition Comp (bs : list B) (a : A) (c : C) : Prop := exists b, In b bs /\ r1 a b /\ r2 b c.

  Theorem owned_comp xs bs c : Owned B C r2 bs c -> (forall b, In b bs -> r2 b c -> Owned A B r1 xs b) -> Owned A C (Comp bs) xs c.
  Proof.
    intros (b & Ib & Rb & Ub) Hb. destruct (Hb b Ib Rb) as (a & Ia & Ra & Ua).
    exists a. split; [exact Ia|split; [exists b; auto|]].
    intros a' Ia' (b' & Ib' & R1 & R2). pose proof (Ub b' Ib' R2). subst b'. exact (Ua a' Ia' R1).
  Qed.

  (** At-most-once composes when a source reaches at most one intermediate event. *)
  Theorem amo_comp bs cs : AtMostOnce A B r1 bs -> AtMostOnce B C r2 cs -> AtMostOnce A C (Comp bs) cs.
  Proof.
    intros A1 A2 i j a c c' Ei Ej (b & Ib & R1 & R2) (b' & Ib' & R1' & R2').
    apply In_nth_error in Ib as (k & Ek). apply In_nth_error in Ib' as (k' & Ek').
    pose proof (A1 k k' a b b' Ek Ek' R1 R1'). subst k'. rewrite Ek in Ek'. injection Ek' as <-.
    exact (A2 i j b c c' Ei Ej R2 R2').
  Qed.

  Theorem partial_comp xs bs cs : (forall c, In c cs -> Owned B C r2 bs c) -> (forall b, In b bs -> Owned A B r1 xs b) ->
    AtMostOnce A B r1 bs -> AtMostOnce B C r2 cs -> PartialMatch A C (Comp bs) xs cs.
  Proof.
    intros O2 O1 A1 A2. split; [|exact (amo_comp bs cs A1 A2)].
    apply Forall_forall. intros c Ic. apply (owned_comp xs bs c (O2 c Ic)). intros b Ib _. exact (O1 b Ib).
  Qed.

  (** Order: an earlier source has an earlier event. *)
  Definition OrderPres {X Y} (r : X -> Y -> Prop) (xs : list X) (ys : list Y) : Prop :=
    forall i i' j j' x x' y y', nth_error xs i = Some x -> nth_error xs i' = Some x' -> nth_error ys j = Some y -> nth_error ys j' = Some y' ->
      r x y -> r x' y' -> i < i' -> j < j'.

  Theorem order_comp xs bs cs : OrderPres r1 xs bs -> OrderPres r2 bs cs -> OrderPres (Comp bs) xs cs.
  Proof.
    intros O1 O2 i i' j j' a a' c c' Ei Ei' Ej Ej' (b & Ib & R1 & R2) (b' & Ib' & R1' & R2') Lt.
    apply In_nth_error in Ib as (k & Ek). apply In_nth_error in Ib' as (k' & Ek').
    exact (O2 k k' j j' b b' c c' Ek Ek' Ej Ej' R2 R2' (O1 i i' k k' a a' b b' Ei Ei' Ek Ek' R1 R1' Lt)).
  Qed.

  (** INV36: one source, two intermediate events. *)
  Theorem owned_comp_many xs bs c b : In b bs -> r2 b c -> (forall b', In b' bs -> r2 b' c -> b' = b) ->
    Owned A B r1 xs b -> Owned A C (Comp bs) xs c.
  Proof.
    intros Ib Rb Ub Ob. apply owned_comp; [exists b; auto|]. intros b' Ib' Rb'. rewrite (Ub b' Ib' Rb'). exact Ob.
  Qed.

  (** Restricting the intermediate events to the terminal ones. *)
  Theorem amo_terminal (term : B -> bool) bs cs :
    AtMostOnce A B (fun a b => r1 a b /\ term b = true) bs -> AtMostOnce B C r2 cs ->
    AtMostOnce A C (Comp (filter term bs)) cs.
  Proof.
    intros A1 A2 i j a c c' Ei Ej (b & Ib & R1 & R2) (b' & Ib' & R1' & R2').
    apply filter_In in Ib as (Ib & T). apply filter_In in Ib' as (Ib' & T').
    apply In_nth_error in Ib as (k & Ek). apply In_nth_error in Ib' as (k' & Ek').
    pose proof (A1 k k' a b b' Ek Ek' (conj R1 T) (conj R1' T')). subst k'. rewrite Ek in Ek'. injection Ek' as <-.
    exact (A2 i j b c c' Ei Ej R2 R2').
  Qed.
End Comp.

(** One request, an interim and a final intermediate event, each with its
    own delivery: the request is delivered twice. *)
Theorem amo_comp_fails :
  ~ AtMostOnce nat nat (Comp nat nat nat (fun a b => b = 2 * a \/ b = 2 * a + 1) (fun b c => c = b) [0; 1]) [0; 1].
Proof.
  intros H. assert (E : 0 = 1); [|discriminate E].
  apply (H 0 1 0 0 1 eq_refl eq_refl); [exists 0|exists 1]; cbn; repeat split; auto; lia.
Qed.

(** ** INV35: chains of any length on one event type *)
Section Chain.
  Variable E : Type.

  (** [CReach L a c]: [a] reaches [c] through the layers [L]; each layer
      is the list of its events and the relation into it. *)
  Fixpoint CReach (L : list (list E * (E -> E -> Prop))) (a c : E) : Prop :=
    match L with
    | [] => a = c
    | (bs, r) :: t => exists b, In b bs /\ r a b /\ CReach t b c
    end.

  (** Each layer's events are owned by the previous layer (the first by [xs]). *)
  Fixpoint ChainOwned (xs : list E) (L : list (list E * (E -> E -> Prop))) : Prop :=
    match L with
    | [] => True
    | (bs, r) :: t => (forall b, In b bs -> Owned E E r xs b) /\ ChainOwned bs t
    end.

  Definition Last (xs : list E) (L : list (list E * (E -> E -> Prop))) : list E := fold_left (fun _ p => fst p) L xs.

  Theorem owned_chain L xs c : ChainOwned xs L -> In c (Last xs L) -> Owned E E (CReach L) xs c.
  Proof.
    revert xs. induction L as [|[bs r] t IH]; intros xs Ho Ic.
    - exists c. split; [exact Ic|split; [reflexivity|intros x' _ E0; exact E0]].
    - destruct Ho as (Hb & Ht). cbn in Ic. destruct (IH bs Ht Ic) as (b & Ib & Rb & Ub).
      destruct (Hb b Ib) as (a & Ia & Ra & Ua). exists a. split; [exact Ia|split; [exists b; auto|]].
      intros a' Ia' (b' & Ib' & R1 & R2). pose proof (Ub b' Ib' R2). subst b'. exact (Ua a' Ia' R1).
  Qed.

End Chain.

Theorem amo_chain2 (E : Type) (xs bs cs : list E) (r1 r2 : E -> E -> Prop) :
  AtMostOnce E E r1 bs -> AtMostOnce E E r2 cs ->
  AtMostOnce E E (CReach E [(bs, r1); (cs, r2)]) cs.
Proof.
  intros A1 A2 i j a c c' Ei Ej (b & Ib & R1 & (c1 & Ic1 & R2 & ->)) (b' & Ib' & R1' & (c2 & Ic2 & R2' & ->)).
  exact (amo_comp E E E r1 r2 bs cs A1 A2 i j a c c' Ei Ej (ex_intro _ b (conj Ib (conj R1 R2))) (ex_intro _ b' (conj Ib' (conj R1' R2')))).
Qed.

(** ** INV37: one terminal event per source *)
Section Term.
  Variables (X Y : Type) (rel : X -> Y -> Prop) (term : Y -> bool).

  Definition TermUnique (ys : list Y) : Prop := AtMostOnce X Y (fun x y => rel x y /\ term y = true) ys.

  Theorem term_snoc ys y : TermUnique ys -> (term y = true -> forall x y0, In y0 ys -> rel x y0 -> term y0 = true -> rel x y -> False) ->
    TermUnique (ys ++ [y]).
  Proof.
    intros U N i j x y1 y2 E1 E2 (R1 & T1) (R2 & T2).
    destruct (Nat.lt_ge_cases i (length ys)) as [Li|Li], (Nat.lt_ge_cases j (length ys)) as [Lj|Lj].
    - rewrite nth_error_app1 in E1, E2 by assumption. exact (U i j x y1 y2 E1 E2 (conj R1 T1) (conj R2 T2)).
    - rewrite nth_error_app1 in E1 by assumption. rewrite nth_error_app2 in E2 by assumption.
      destruct (j - length ys) as [|n]; [|destruct n; discriminate E2]. injection E2 as <-.
      exfalso. exact (N T2 x y1 (nth_error_In _ _ E1) R1 T1 R2).
    - rewrite nth_error_app1 in E2 by assumption. rewrite nth_error_app2 in E1 by assumption.
      destruct (i - length ys) as [|n]; [|destruct n; discriminate E1]. injection E1 as <-.
      exfalso. exact (N T1 x y2 (nth_error_In _ _ E2) R2 T2 R1).
    - rewrite nth_error_app2 in E1, E2 by assumption.
      assert (i - length ys < 1) by (change 1 with (length [y]); apply nth_error_Some; rewrite E1; discriminate).
      assert (j - length ys < 1) by (change 1 with (length [y]); apply nth_error_Some; rewrite E2; discriminate). lia.
  Qed.

  (** Non-terminal events never break it. *)
  Theorem term_snoc_nonterm ys y : TermUnique ys -> term y = false -> TermUnique (ys ++ [y]).
  Proof. intros U F. apply term_snoc; [exact U|intros T; rewrite F in T; discriminate T]. Qed.
End Term.

Theorem term_snoc_fail : TermUnique nat bool (fun _ _ => True) (fun b => b) [true] /\
  ~ TermUnique nat bool (fun _ _ => True) (fun b => b) ([true] ++ [true]).
Proof.
  split; [intros i j x y y' Ei Ej _ _; destruct i as [|[]]; destruct j as [|[]]; try discriminate; reflexivity|].
  intros U. assert (E : 0 = 1) by exact (U 0 1 0 true true eq_refl eq_refl (conj Logic.I eq_refl) (conj Logic.I eq_refl)). discriminate E.
Qed.

(** ** INV38: sources across an observation map *)
Section Map.
  Variables (X X' Y : Type) (f : X -> X') (rel : X -> Y -> Prop).
  Definition MapRel (x' : X') (y : Y) : Prop := exists x, f x = x' /\ rel x y.

  Theorem owned_map xs y : (forall x1 x2, f x1 = f x2 -> x1 = x2) -> Owned X Y rel xs y -> Owned X' Y MapRel (map f xs) y.
  Proof.
    intros Inj (x & I & R & U). exists (f x). split; [apply in_map; exact I|split; [exists x; auto|]].
    intros x' I' (x0 & <- & R0). apply in_map_iff in I' as (x1 & E1 & I1). apply Inj in E1. subst x1. rewrite (U x0 I1 R0). reflexivity.
  Qed.
End Map.

(** The observation can make two sources look like one. *)
Theorem owned_map_not_reflect :
  Owned bool nat (MapRel nat bool nat (fun _ => true) (fun _ _ => True)) (map (fun _ => true) [0; 1]) 0 /\
  ~ Owned nat nat (fun _ _ => True) [0; 1] 0.
Proof.
  split.
  - exists true. split; [left; reflexivity|split; [exists 0; auto|]]. intros x' I _. cbn in I. destruct I as [<-|[<-|[]]]; reflexivity.
  - intros (x & _ & _ & U). pose proof (U 0 (or_introl eq_refl) Logic.I). pose proof (U 1 (or_intror (or_introl eq_refl)) Logic.I). lia.
Qed.

(** A correspondence on observation traces, proved on the abstract
    system, holds on the concrete one ([INVEvent.trace_transfer]). *)
Theorem partial_trace_transfer (SA EA SC EC O : Type) (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop)
  (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop) (oA : EA -> option O) (oC : EC -> option O) (Rl : SC -> SA -> Prop)
  (src : O -> option O) (rel : O -> O -> Prop) :
  ObsFwdSim SA EA SC EC O InitA StepA InitC StepC oA oC Rl ->
  (forall h a, HReach SA EA InitA StepA h a ->
     PartialMatch O O rel (proj O oA (evs h)) (proj O (fun o => src o) (proj O oA (evs h)))) ->
  forall h c, HReach SC EC InitC StepC h c ->
    PartialMatch O O rel (proj O oC (evs h)) (proj O (fun o => src o) (proj O oC (evs h))).
Proof.
  intros Hs Pa. exact (trace_transfer SA EA SC EC O InitA StepA InitC StepC oA oC Rl
    (fun t => PartialMatch O O rel t (proj O (fun o => src o) t)) Hs Pa).
Qed.
