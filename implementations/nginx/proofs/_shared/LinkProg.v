(** * CL2-02: the units' Clight programs link (CompCert [link])

    Two units' programs are joined by CompCert's linker
    ([Ctypes.Linker_program]): it fails when a global name is defined in both
    with different definitions (two variables with different initial data,
    two function bodies, a variable against a function), when one is
    external in one program with another signature than its definition in
    the other, or when a struct or union of the same name has different
    members.  So [link p1 p2 = Some _] checks mechanically that the two units
    agree on every global identifier and every composite they share: the
    clash fixed in UL06 (two string literals both named [___stringlit_1])
    makes [link] return [None].

    [link_program_parts] reduces the link of Clight programs to two
    computations that [vm_compute] does quickly (the definitions, and the
    composite definitions), and gives the parts of the result, so that a
    chain of links can be computed part by part ([link_all_ok]).  This is not program-level verification ([semax_prog]):
    it is a precondition of it. *)

Require Import Coq.Lists.List compcert.common.Linking compcert.common.AST.
Import ListNotations.
Require Import compcert.cfrontend.Ctypes compcert.cfrontend.Clight.

Lemma link_program_parts {F} (p1 p2 : Ctypes.program F) q t :
  link (program_of_program p1) (program_of_program p2) = Some q ->
  link p1.(prog_types) p2.(prog_types) = Some t ->
  exists p, link p1 p2 = Some p /\ program_of_program p = q /\ p.(prog_types) = t.
Proof.
  intros Hq Ht.
  change (link p1 p2) with (link_program p1 p2). unfold link_program.
  rewrite Hq.
  destruct (lift_option (link (prog_types p1) (prog_types p2))) as [[typs EQ]|EQ];
    [| congruence].
  destruct (link_build_composite_env _ _ _ _ _ _ _ EQ) as (env & A & B).
  eexists; split; [reflexivity|]. split.
  - destruct q; reflexivity.
  - simpl. congruence.
Qed.

Lemma link_program_ok {F} (p1 p2 : Ctypes.program F) :
  (exists q, link (program_of_program p1) (program_of_program p2) = Some q) ->
  (exists t, link p1.(prog_types) p2.(prog_types) = Some t) ->
  exists p, link p1 p2 = Some p.
Proof.
  intros [q Hq] [t Ht]. destruct (link_program_parts p1 p2 q t Hq Ht) as (p & ? & _). eauto.
Qed.

(** A list of programs, linked left to right onto a first one. *)
Fixpoint link_all {F} (p : Ctypes.program F) (l : list (Ctypes.program F)) : option (Ctypes.program F) :=
  match l with
  | nil => Some p
  | x :: r => match link p x with Some p' => link_all p' r | None => None end
  end.

Fixpoint link_all_parts {F} (q : AST.program (Ctypes.fundef F) type) (t : list composite_definition)
  (l : list (Ctypes.program F)) : option (AST.program (Ctypes.fundef F) type * list composite_definition) :=
  match l with
  | nil => Some (q, t)
  | x :: r =>
      match link q (program_of_program x), link t x.(prog_types) with
      | Some q', Some t' => link_all_parts q' t' r
      | _, _ => None
      end
  end.

Lemma link_all_ok {F} (l : list (Ctypes.program F)) : forall p qt,
  link_all_parts (program_of_program p) p.(prog_types) l = Some qt ->
  exists p', link_all p l = Some p'.
Proof.
  induction l as [|x r IH]; intros p qt H; cbn [link_all_parts link_all] in *; [eauto|].
  destruct (link (program_of_program p) (program_of_program x)) as [q|] eqn:Hq; [|discriminate H].
  destruct (link (prog_types p) (prog_types x)) as [t|] eqn:Ht; [|discriminate H].
  destruct (link_program_parts p x q t Hq Ht) as (p' & E & Ep & Etp). rewrite E.
  apply (IH p' qt). rewrite Ep, Etp. exact H.
Qed.

Ltac link_ok := apply link_program_ok; eexists; vm_compute; reflexivity.
Ltac link_all_ok := eapply link_all_ok; vm_compute; reflexivity.
