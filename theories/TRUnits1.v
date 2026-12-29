(** * SD-2.0-X: what is taken on HTTP/1.1 was in a message (SD2-F54)

    All that the server writes on such a connection is responses
    ([TRShape.h_tile]), and what the client has is written
    ([TRShape.h_file]).  So no unit is without a source here
    ([sourced1]), at any time: it holds of every execution that has this
    shape, and so of each that comes before.  A server begins to take a
    request only within one that was begun ([asked1]).  It is the events
    of these files that make it so; a peer that writes octets of no
    message is not among them. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec HFConn HFSeq HFOctets HFUri HFXRun QARead TRBook TRSafe TRCommon TRHop TRDesync TRBreach TRMade TRShape.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.
Theorem sourced1 t p n : Shape t -> deeds1 t (Used (false, p) n) -> exists a z, deeds1 t (Put false a z Open_) /\ a <= p < z.
Proof.
  intros S U. inversion U as [| | | | | | | | | |i a z f s p0 J L|]; subst. destruct (h_file _ S _ _ _ _ _ J) as [_ Lw]. destruct (sh_at (fun _ _ => False) _ S p ltac:(lia)) as (g & l & s' & I & Lp). exists (ri_at g), (Nat.min (stop g) (wrote_ t)). split; [exact (H_reply_out _ _ _ _ I)|lia].
Qed.
Theorem asked1 t a z v : Shape t -> deeds1 t (Got true a z v) -> exists i, Of_req t a i.
Proof. intros S G. inversion G as [| |t1 t2 a0 n f E I| | | | | | | | |]; subst. exact (proj1 (h_got _ S _ _ _ _ _ eq_refl I)). Qed.
