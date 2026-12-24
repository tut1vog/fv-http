(** * TD-L2-II-D: L2-2 does not depend on the profile choices

    The registration of L2-2 chose the message profile [H2Msg.p_loose]
    and the reader profile [lenient] (TD-L2-II-C, retrospective IR-3).
    For the candidate freeze those choices must be fixed by a rule, not
    by the researcher.  This file shows the observation does not depend
    on them on the fixed message: with either message profile
    ([p_loose], [p_strict]) and either reader profile ([strict],
    [lenient]), the two observations of L2-2 hold, [TSL2B.Excess] with
    reference count 1 on the bytes of the uncapped converter and
    [TSL2B.Exact] with count 1 on the bytes of the capped one
    ([l22_profiles]).  [Excess] only says the reader takes more than one
    request; the count itself is not part of these statements (TDL2-F19).

    [l22_tprofiles] does the same over every conversion profile
    [H2Trans.tprofile] (216 of them) whose connection field does not add
    [Connection: close]: the observations hold for all of them, so the
    default [H2Trans.t_base] is not a choice once the connection field is
    fixed (TDL2-F18, PC-3).  The connection field itself takes the
    modelling default of IR-6 ([CfNone], with reference to the persistent
    connections of HTTP/1.1; a sender may still close), registered as a
    RULE default, not as a consequence of the RFC (PC-1).  [l22_close]
    shows, on one fixed configuration only, that with [Connection: close]
    the reader stops after one request and [Excess] fails: on that
    configuration the field is a hinge.  It is not a general theorem
    over all configurations.

    [ngx_fwd_part_unused]: with buffering on (the nginx default), the
    nginx writer does not use its [part] parameter.  No axioms. *)

From Stdlib Require Import List.
From FvHttp Require Import Bytes Spec Downgrade.
From FvHttp Require CompStream CompInst H2Msg H2Trans H2Stream TSL2B Pair.
Import ListNotations.

Definition x_h2t (mp : H2Msg.mprofile) (t : H2Trans.tprofile) (cap : bool) : bytes :=
  match H2Stream.front_progressive mp cap t H2Stream.fl_cl0 [H2Trans.evil_request] [] with
  | Some (x, _) => x
  | None => []
  end.

Definition x_h2 (mp : H2Msg.mprofile) (cap : bool) : bytes := x_h2t mp H2Trans.t_base cap.

Definition reads (q : Profile) (x : bytes) : nat :=
  length (CompStream.mstream (CompInst.spec_view_mr q) (S (length x)) x).

Definition Obs (mp : H2Msg.mprofile) (t : H2Trans.tprofile) (q : Profile) : Prop :=
  TSL2B.Excess (CompInst.spec_view_mr q) (S (length (x_h2t mp t false))) (x_h2t mp t false) 1 /\
  TSL2B.Exact (CompInst.spec_view_mr q) (S (length (x_h2t mp t true))) (x_h2t mp t true) 1.

Theorem l22_profiles :
  forall mp q, In mp [H2Msg.p_loose; H2Msg.p_strict] -> In q [strict; lenient] ->
    TSL2B.Excess (CompInst.spec_view_mr q) (S (length (x_h2 mp false))) (x_h2 mp false) 1 /\
    TSL2B.Exact (CompInst.spec_view_mr q) (S (length (x_h2 mp true))) (x_h2 mp true) 1.
Proof.
  intros mp q Hm Hq. unfold TSL2B.Excess, TSL2B.Exact.
  destruct Hm as [<-|[<-|[]]]; destruct Hq as [<-|[<-|[]]]; split; vm_compute; auto.
Qed.

Theorem l22_tprofiles :
  forall mp q t, In mp [H2Msg.p_loose; H2Msg.p_strict] -> In q [strict; lenient] ->
    H2Trans.tp_conn t <> CfClose -> Obs mp t q.
Proof.
  intros mp q [a b c d e f] Hm Hq Hc. simpl in Hc. unfold Obs, TSL2B.Excess, TSL2B.Exact.
  destruct Hm as [<-|[<-|[]]]; destruct Hq as [<-|[<-|[]]];
    destruct a, b, c, d, e, f; try (exfalso; apply Hc; reflexivity);
    split; vm_compute; auto.
Qed.

(** On one fixed configuration ([p_strict], [strict], [t_base] with the
    connection field set to [CfClose]) the observation fails. *)
Theorem l22_close :
  ~ TSL2B.Excess (CompInst.spec_view_mr strict)
      (S (length (x_h2t H2Msg.p_strict (H2Trans.mkTProfile TfOrigin RVerbatim TrDiscard BfClFromData CfClose TeDrop) false)))
      (x_h2t H2Msg.p_strict (H2Trans.mkTProfile TfOrigin RVerbatim TrDiscard BfClFromData CfClose TeDrop) false) 1.
Proof. unfold TSL2B.Excess. vm_compute. intro H. inversion H. inversion H1. Qed.

Theorem ngx_fwd_part_unused :
  forall hostv p p' m t fs chunked body,
    Pair.ngx_fwd hostv true p m t fs chunked body = Pair.ngx_fwd hostv true p' m t fs chunked body.
Proof.
  intros. unfold Pair.ngx_fwd. rewrite Bool.andb_false_r. reflexivity.
Qed.
