(** * IV39: the connection model with the target read off the parser's pointers

    [IVNgxCloseConn]'s evidence and profile at [HandR := HandP Call Disp]
    and [TgtR := TargetP]: of nginx's five local contracts, the Host check
    and the header processing result are left as premises, next to the
    contracts of the single handler calls.  Kept apart from [IVNgxTarget]
    because of the load of the connection model.  The steps [IStep] and
    the profile are unchanged.  No axiom. *)

From Stdlib Require Import List ZArith.
From FvHttp Require Import Bytes Spec ReqFwd INVCore PCCore PCComp PCEvid.
From FvHttp Require CompTrace.
From FvNgxBridge Require PCNgxDecide PCNgxConn IVNgxClose.
Import ListNotations.
From NginxFV Require SpecTarget.
From FvNgxBridge Require IVNgxCloseConn IVNgxHand IVNgxTarget.

Section Conn.
  Variable KR : IVNgxClose.K.ka_in -> Z -> Prop.
  Hypothesis HK : IVNgxClose.KeepaliveOf KR.
  Variable early : bytes -> bytes -> bool.
  Variable HostR : list Z -> PCNgxConn.RL.st -> bool -> Prop.
  Variable on : IVNgxHand.S.guard -> bool.
  Variable Call : IVNgxHand.S.CallR.
  Variable Disp : IVNgxHand.S.DispR.
  Hypothesis HC : IVNgxHand.HandlerContracts on Call Disp.
  Variable PrhR : PCNgxConn.P.prh_in -> PCNgxConn.P.prh_out -> Prop.
  Variable full : list Z -> bool.
  Variable hostv : bytes.
  Hypothesis Lhost : forall s st b, HostR s st b -> b = PCNgxConn.D.c_host_ok s st.
  Hypothesis Lprh : forall i o, PrhR i o -> o = PCNgxConn.P.spec_process_request_header i.

  Local Abbreviation StepT := (PCNgxConn.IStep early HostR (IVNgxHand.HandP Call Disp) PrhR SpecTarget.TargetP (IVNgxClose.CloseK KR) full hostv).

  Theorem conn_evidence_t :
    Evidence PCNgxConn.ist PCNgxConn.iev (PCNgxConn.I.kst * PCNgxConn.I.nst) (option nev)
      PCNgxConn.IInit StepT PCNgxConn.lab PCNgxConn.NC.CNInit (PCNgxConn.NC.CNStep early hostv)
      PCNgxConn.pi (PCNgxConn.Inv (IVNgxHand.HandP Call Disp) PrhR) (PCNgxConn.Env hostv).
  Proof.
    exact (IVNgxCloseConn.ngx_conn_evidence_k KR HK early HostR (IVNgxHand.HandP Call Disp) PrhR SpecTarget.TargetP full hostv
             Lhost (IVNgxHand.hand_contract on Call Disp HC) Lprh IVNgxTarget.target_contract).
  Qed.

  Theorem conn_profile_t part : hostv <> [] -> (forall b : bytes, concat (part b) = b) ->
    ConformsOn PCNgxConn.ist PCNgxConn.iev (CompTrace.st Init.Byte.byte qwrite request) nev nev
      PCNgxConn.IInit StepT (obind PCNgxConn.iev (option nev) nev PCNgxConn.lab (fun l => l))
      SInit (NStep PCNgxConn.D.lim early hostv) (@Some nev) (fun _ i => PCNgxConn.Env hostv i).
  Proof.
    exact (IVNgxCloseConn.ngx_conn_profile_k KR HK early HostR (IVNgxHand.HandP Call Disp) PrhR SpecTarget.TargetP full hostv
             Lhost (IVNgxHand.hand_contract on Call Disp HC) Lprh IVNgxTarget.target_contract part).
  Qed.
End Conn.
