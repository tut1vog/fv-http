(** * Overlap of two intervals of octets

    Shared by the proofs that say which write a read took its octets from
    ([SFDiscard], implementations/lifecycle).  No axiom. *)
From Stdlib Require Import Arith.

(** Octets [[max p a, min c b)] are written by [[p, c)] and read by [[a, b)]. *)
Definition ovl (p c a b : nat) : bool := Nat.max p a <? Nat.min c b.
