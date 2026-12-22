(** * IV59: the connection model with the header processing result read off its calls

    [IVNgxHostConn]'s evidence and profile at [PrhR := PrhP PCall], for a
    call relation [PCall] that answers the function model of its own
    record ([PrhCallC]).  All five local relations are now built from
    relations of single calls; none is left as a premise about the
    reference decision.  Kept apart from [IVNgxPrh] because of the load of
    the connection model.  The steps [IStep] and the profile are
    unchanged.  No axiom. *)

From Stdlib Require Import List ZArith.
From FvHttp Require Import Bytes Spec ReqFwd INVCore PCCore PCComp PCEvid.
From FvHttp Require CompTrace.
From FvNgxBridge Require PCNgxDecide PCNgxConn IVNgxClose.
Import ListNotations.
From NginxFV Require SpecHostCheck SpecPrhCall.
From FvNgxBridge Require IVNgxHand IVNgxTarget IVNgxHostConn.

Section Conn.
  Variable KR : IVNgxClose.K.ka_in -> Z -> Prop.
  Hypothesis HK : IVNgxClose.KeepaliveOf KR.
  Variable early : bytes -> bytes -> bool.
  Variable V : list Z -> bool -> Prop.
  Hypothesis CV : SpecHostCheck.HostCheck V.
  Variable on : IVNgxHand.S.guard -> bool.
  Variable Call : IVNgxHand.S.CallR.
  Variable Disp : IVNgxHand.S.DispR.
  Hypothesis HC : IVNgxHand.HandlerContracts on Call Disp.
  Variable PCall : PCNgxConn.P.prh_in -> PCNgxConn.P.prh_out -> Prop.
  Hypothesis CP : SpecPrhCall.PrhCallC PCall.
  Local Abbreviation PrhR := (SpecPrhCall.PrhP PCall).
  Variable TgtR : list Z -> list Z -> Prop.
  Hypothesis HT : IVNgxTarget.TargetOf TgtR.
  Variable full : list Z -> bool.
  Variable hostv : bytes.

  Local Abbreviation StepT := (PCNgxConn.IStep early (SpecHostCheck.HostP V) (IVNgxHand.HandP Call Disp) PrhR TgtR (IVNgxClose.CloseK KR) full hostv).

  Theorem conn_evidence_p :
    Evidence PCNgxConn.ist PCNgxConn.iev (PCNgxConn.I.kst * PCNgxConn.I.nst) (option nev)
      PCNgxConn.IInit StepT PCNgxConn.lab PCNgxConn.NC.CNInit (PCNgxConn.NC.CNStep early hostv)
      PCNgxConn.pi (PCNgxConn.Inv (IVNgxHand.HandP Call Disp) PrhR) (PCNgxConn.Env hostv).
  Proof.
    exact (IVNgxHostConn.conn_evidence_s KR HK early V CV on Call Disp HC PrhR TgtR HT full hostv (SpecPrhCall.prh_contract PCall CP)).
  Qed.

  Theorem conn_profile_p part : hostv <> [] -> (forall b : bytes, concat (part b) = b) ->
    ConformsOn PCNgxConn.ist PCNgxConn.iev (CompTrace.st Init.Byte.byte qwrite request) nev nev
      PCNgxConn.IInit StepT (obind PCNgxConn.iev (option nev) nev PCNgxConn.lab (fun l => l))
      SInit (NStep PCNgxConn.D.lim early hostv) (@Some nev) (fun _ i => PCNgxConn.Env hostv i).
  Proof.
    exact (IVNgxHostConn.conn_profile_s KR HK early V CV on Call Disp HC PrhR TgtR HT full hostv (SpecPrhCall.prh_contract PCall CP) part).
  Qed.
End Conn.
