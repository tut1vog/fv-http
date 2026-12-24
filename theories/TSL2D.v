(** * TD-L2-II-D: L2-2 does not depend on the two profile choices

    The registration of L2-2 chose the message profile [H2Msg.p_loose]
    and the reader profile [lenient] (TD-L2-II-C, retrospective IR-3).
    For the candidate freeze those choices must be fixed by a rule, not
    by the researcher.  This file shows they do not matter on the fixed
    message: with either message profile ([p_loose], [p_strict]) and
    either reader profile ([strict], [lenient]), the uncapped converter
    forwards bytes on which the reader takes two requests, and the
    capped one bytes on which it takes one.  So the frozen defaults
    ([p_strict], [strict]) give the same observation.  No axioms. *)

From Stdlib Require Import List.
From FvHttp Require Import Bytes Spec.
From FvHttp Require CompStream CompInst H2Msg H2Trans H2Stream TSL2B.
Import ListNotations.

Definition x_h2 (mp : H2Msg.mprofile) (cap : bool) : bytes :=
  match H2Stream.front_progressive mp cap H2Trans.t_base H2Stream.fl_cl0 [H2Trans.evil_request] [] with
  | Some (x, _) => x
  | None => []
  end.

Definition reads (q : Profile) (x : bytes) : nat :=
  length (CompStream.mstream (CompInst.spec_view_mr q) (S (length x)) x).

Theorem l22_profiles :
  forall mp q, In mp [H2Msg.p_loose; H2Msg.p_strict] -> In q [strict; lenient] ->
    TSL2B.Excess (CompInst.spec_view_mr q) (S (length (x_h2 mp false))) (x_h2 mp false) 1 /\
    TSL2B.Exact (CompInst.spec_view_mr q) (S (length (x_h2 mp true))) (x_h2 mp true) 1.
Proof.
  intros mp q Hm Hq. unfold TSL2B.Excess, TSL2B.Exact.
  destruct Hm as [<-|[<-|[]]]; destruct Hq as [<-|[<-|[]]]; split; vm_compute; auto.
Qed.
