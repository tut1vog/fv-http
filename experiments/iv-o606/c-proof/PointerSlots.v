From Stdlib Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memory.
Import ListNotations.
Local Open Scope Z_scope.
Record Slot := Sl { block_of : block; address : Z; permits : val -> Prop }.
Definition represented (slots : list Slot) m := forall s, In s slots ->
 exists v, Mem.load Mint64 m (block_of s) (address s) = Some v /\ permits s v.
Definition separated (slots : list Slot) := forall s t, In s slots -> In t slots ->
 s = t \/ block_of s <> block_of t \/ address s + 8 <= address t \/ address t + 8 <= address s.
Theorem write_slot slots m s v m' : separated slots -> represented slots m -> In s slots ->
 permits s (Val.load_result Mint64 v) ->
 Mem.store Mint64 m (block_of s) (address s) v = Some m' -> represented slots m'.
Proof.
 intros D R S P W t T. destruct (D t s T S) as [->|N].
 - exists (Val.load_result Mint64 v). split; [eapply Mem.load_store_same; exact W|exact P].
 - destruct (R t T) as [x [L A]]. exists x. split; [|exact A].
   erewrite Mem.load_store_other; [exact L|exact W|exact N].
Qed.
Definition pointer_value v := v = Vnullptr \/ exists b o, v = Vptr b o.
Lemma pointer_roundtrip v : pointer_value v -> Val.load_result Mint64 v = v.
Proof.
 intros [->|[b [o ->]]]; cbn [Vnullptr Archi.ptr64 Val.load_result]; reflexivity.
Qed.
Theorem write_pointer slots m s v m' : separated slots -> represented slots m -> In s slots ->
 pointer_value v -> permits s v -> Mem.store Mint64 m (block_of s) (address s) v = Some m' ->
 represented slots m'.
Proof.
 intros D R S V P W. eapply write_slot; eauto. rewrite pointer_roundtrip; auto.
Qed.
Print Assumptions write_pointer.
