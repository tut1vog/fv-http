(** * IV49: the connection model with the Host check read off the parser's pointers

    [IVNgxCloseConn]'s evidence and profile at [HostR := HostP V],
    [HandR := HandP Call Disp] and any target relation behind
    [IVNgxTarget.TargetOf]: of nginx's five local contracts, only the
    header processing result ([PrhR]) is left as a premise about the
    reference decision; the others are contracts of single calls
    ([HostCheck V], [HandlerContracts], [KeepaliveOf]).  Kept apart from
    [IVNgxHost] because of the load of the connection model.  The steps
    [IStep] and the profile are unchanged.  No axiom. *)

From Stdlib Require Import List ZArith.
From FvHttp Require Import Bytes Spec ReqFwd INVCore PCCore PCComp PCEvid.
From FvHttp Require CompTrace.
From FvNgxBridge Require PCNgxDecide PCNgxConn IVNgxClose.
Import ListNotations.
From NginxFV Require SpecHostCheck.
From FvNgxBridge Require IVNgxCloseConn IVNgxHand IVNgxTarget IVNgxHost.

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
  Variable PrhR : PCNgxConn.P.prh_in -> PCNgxConn.P.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Hypothesis HT : IVNgxTarget.TargetOf TgtR.
  Variable full : list Z -> bool.
  Variable hostv : bytes.
  Hypothesis Lprh : forall i o, PrhR i o -> o = PCNgxConn.P.spec_process_request_header i.

  Local Abbreviation StepT := (PCNgxConn.IStep early (SpecHostCheck.HostP V) (IVNgxHand.HandP Call Disp) PrhR TgtR (IVNgxClose.CloseK KR) full hostv).

  Theorem conn_evidence_s :
    Evidence PCNgxConn.ist PCNgxConn.iev (PCNgxConn.I.kst * PCNgxConn.I.nst) (option nev)
      PCNgxConn.IInit StepT PCNgxConn.lab PCNgxConn.NC.CNInit (PCNgxConn.NC.CNStep early hostv)
      PCNgxConn.pi (PCNgxConn.Inv (IVNgxHand.HandP Call Disp) PrhR) (PCNgxConn.Env hostv).
  Proof.
    exact (IVNgxCloseConn.ngx_conn_evidence_k KR HK early (SpecHostCheck.HostP V) (IVNgxHand.HandP Call Disp) PrhR TgtR full hostv
             (IVNgxHost.host_contract V CV) (IVNgxHand.hand_contract on Call Disp HC) Lprh HT).
  Qed.

  Theorem conn_profile_s part : hostv <> [] -> (forall b : bytes, concat (part b) = b) ->
    ConformsOn PCNgxConn.ist PCNgxConn.iev (CompTrace.st Init.Byte.byte qwrite request) nev nev
      PCNgxConn.IInit StepT (obind PCNgxConn.iev (option nev) nev PCNgxConn.lab (fun l => l))
      SInit (NStep PCNgxConn.D.lim early hostv) (@Some nev) (fun _ i => PCNgxConn.Env hostv i).
  Proof.
    exact (IVNgxCloseConn.ngx_conn_profile_k KR HK early (SpecHostCheck.HostP V) (IVNgxHand.HandP Call Disp) PrhR TgtR full hostv
             (IVNgxHost.host_contract V CV) (IVNgxHand.hand_contract on Call Disp HC) Lprh HT part).
  Qed.
End Conn.
