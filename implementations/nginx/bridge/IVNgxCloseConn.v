(** * IV18: the connection-level evidence with the keep-alive contract proved

    [PCNgxConn.ngx_conn_evidence] assumes the five contracts of
    [PCNgxDecide.LocalContracts].  Here [CloseR] is
    [IVNgxClose.CloseK KR], the answers of a program relation [KR] on the
    represented fields, and the fifth contract is
    [IVNgxClose.closek_contract]: what is assumed about the close decision
    is only [KeepaliveOf KR], which [KaRun.ka_run_model] proves of the
    Clight executions of [ngx_http_handler] (e2e/KeepLink.v puts
    [KR := KaRun] in, in the Rocq that holds both sides).

    The steps of [IStep] now commit a request only with a close flag the
    program relation gives, or'ed with [early]; that [IStep] is what the C
    code does (rows N5–N7, N13) is not proved here.  No axiom. *)
From Stdlib Require Import List ZArith.
From FvHttp Require Import Bytes Spec ReqFwd INVCore PCCore PCComp PCEvid.
From FvHttp Require CompTrace.
From FvNgxBridge Require PCNgxDecide PCNgxConn IVNgxClose.
Import ListNotations.

Section KConn.
  Variable KR : IVNgxClose.K.ka_in -> Z -> Prop.
  Hypothesis HK : IVNgxClose.KeepaliveOf KR.
  Variable early : bytes -> bytes -> bool.
  Variable HostR : list Z -> PCNgxConn.RL.st -> bool -> Prop.
  Variable HandR : list field -> option PCNgxConn.R.nix -> Prop.
  Variable PrhR : PCNgxConn.P.prh_in -> PCNgxConn.P.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Variable full : list Z -> bool.
  Variable hostv : bytes.
  Hypothesis Lhost : forall s st b, HostR s st b -> b = PCNgxConn.D.c_host_ok s st.
  Hypothesis Lhand : forall fs o, HandR fs o -> o = PCNgxConn.D.t_handle fs.
  Hypothesis Lprh : forall i o, PrhR i o -> o = PCNgxConn.P.spec_process_request_header i.
  Hypothesis Ltgt : forall s t, TgtR s t -> t = PCNgxConn.D.t_target s.

  Definition LCk : PCNgxDecide.LocalContracts HostR HandR PrhR TgtR (IVNgxClose.CloseK KR) :=
    IVNgxClose.local_contracts_k KR HK HostR HandR PrhR TgtR Lhost Lhand Lprh Ltgt.

  Theorem ngx_conn_evidence_k :
    Evidence PCNgxConn.ist PCNgxConn.iev (PCNgxConn.I.kst * PCNgxConn.I.nst) (option nev)
      PCNgxConn.IInit (PCNgxConn.IStep early HostR HandR PrhR TgtR (IVNgxClose.CloseK KR) full hostv)
      PCNgxConn.lab PCNgxConn.NC.CNInit (PCNgxConn.NC.CNStep early hostv)
      PCNgxConn.pi (PCNgxConn.Inv HandR PrhR) (PCNgxConn.Env hostv).
  Proof. exact (PCNgxConn.ngx_conn_evidence early HostR HandR PrhR TgtR (IVNgxClose.CloseK KR) full hostv LCk). Qed.

  Theorem ngx_conn_profile_k part : hostv <> [] -> (forall b : bytes, concat (part b) = b) ->
    ConformsOn PCNgxConn.ist PCNgxConn.iev (CompTrace.st Init.Byte.byte qwrite request) nev nev
      PCNgxConn.IInit (PCNgxConn.IStep early HostR HandR PrhR TgtR (IVNgxClose.CloseK KR) full hostv)
      (obind PCNgxConn.iev (option nev) nev PCNgxConn.lab (fun l => l))
      SInit (NStep PCNgxConn.D.lim early hostv) (@Some nev) (fun _ i => PCNgxConn.Env hostv i).
  Proof. exact (PCNgxConn.ngx_conn_profile early HostR HandR PrhR TgtR (IVNgxClose.CloseK KR) full hostv LCk part). Qed.
End KConn.
