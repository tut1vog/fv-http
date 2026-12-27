(** * A header call that waits has not looked past an empty line (IV696)

    [HeadStops C]: between the calls of a run that rewrote nothing
    ([HapInc.Quiet]) the parser's position [h1m->next] is not past the first
    empty line, if the octets begin with neither CR nor LF.  The position is
    how far the parser has looked: a waiting call saves the length of the
    buffer ([HapInc.ic_wait]), and nothing leaves the buffer before the
    section is read.

    It says nothing about whether the section will be accepted.  A resumed
    call can wait where one call would refuse ([MachIncWit.delayed]).

    [h1/theories/MachStop.v] proves it for the label machine of
    [h1_headers_to_hdr_list] ([h1/bridge/HeadInc.mach_inc_stops]);
    [lifecycle/HapPartial.v] uses it. *)
From Stdlib Require Import List.
From HapFV Require Import HapOct HapInc.
Import ListNotations.

Definition lf_cr_lf : octs := [Byte.x0a; Byte.x0d; Byte.x0a].
Definition HeadStops (K : Type) (C : istages K) (Kq : K -> Prop) : Prop := forall h s c r X Y, Quiet K C Kq h s ->
  h = c :: r -> c <> Byte.x0d -> c <> Byte.x0a -> h = X ++ lf_cr_lf ++ Y -> sv_next K s < length X + 3.
