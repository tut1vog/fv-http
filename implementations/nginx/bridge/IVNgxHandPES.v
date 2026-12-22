(** * IV29: the two-implementation PES result with the header handlers' and the keep-alive contracts

    [IVNgxClosePES.nh_pes_k] with its premise [Lhand] replaced by
    [IVNgxHand.HandlerContracts]: of nginx's five local contracts, two are
    now relations of single steps of the program (the handler calls and
    the table lookup; the keep-alive decision).  The steps [IStep] of the
    connection model are unchanged, as are the profile and the PES
    interface.  As for [nh_pes_k], the instances of [HK] and [HC] that
    speak of the C code are theorems of the one-kernel build
    (e2e/KeepLink.v, e2e/HandLink.v); putting them in here is not checked
    by one kernel (docs/pc-cross-build.tsv).  No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  INVCore INVEvent PCCore PCChain PCComp PCEvid PCHap HapFull PCHapImpl P3Core P3Ord.
From FvHttp Require RelayClose ChainRun P3Embed PESObs PESSys PESCorr PESChain PESChainInst IVHapPES.
From FvNgxBridge Require ImplDecide PCNgxDecide PCNgxConn PCEvidNginx PCNgxConnRun PCNgxHapStage PCNgxHapStageRun IVNgxClose IVNgxCloseConn IVNgxHap.
Import ListNotations.
From FvNgxBridge Require IVNgxHand IVNgxClosePES.

Section NHH.
  Variable KR : IVNgxClose.K.ka_in -> Z -> Prop.
  Hypothesis HK : IVNgxClose.KeepaliveOf KR.
  Variable early : bytes -> bytes -> bool.
  Variable HostR : list Z -> PCNgxConn.RL.st -> bool -> Prop.
  Variable on : IVNgxHand.S.guard -> bool.
  Variable Call : IVNgxHand.S.CallR.
  Variable Disp : IVNgxHand.S.DispR.
  Hypothesis HC : IVNgxHand.HandlerContracts on Call Disp.
  Variable PrhR : PCNgxConn.P.prh_in -> PCNgxConn.P.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Variable full : list Z -> bool.
  Variable hostv : bytes.
  Variable part : bytes -> list bytes.
  Variable hfull : bytes -> bool.
  Hypothesis Lhost : forall s st b, HostR s st b -> b = PCNgxConn.D.c_host_ok s st.
  Hypothesis Lprh : forall i o, PrhR i o -> o = PCNgxConn.P.spec_process_request_header i.
  Hypothesis Ltgt : forall s t, TgtR s t -> t = PCNgxConn.D.t_target s.
  Hypothesis Hh : hostv <> [].
  Hypothesis Hpart : forall b, concat (part b) = b.

  Local Abbreviation StepN := (PCNgxConn.IStep early HostR (IVNgxHand.HandP Call Disp) PrhR TgtR (IVNgxClose.CloseK KR) full hostv).
  Local Abbreviation InitJ := (ParInit PCNgxConn.ist PCHapImpl.ist PCNgxConn.IInit IInitH).
  Local Abbreviation StepJ := (PCEvidNginx.ParImpl hostv part PCNgxConn.ist PCNgxConn.iev StepN PCNgxConn.lab
                                 PCHapImpl.ist PCHapImpl.iev (IStepH hfull) ilab).
  Local Abbreviation obsJ := (PCEvidNginx.nh_impl_obs PCNgxConn.iev PCNgxConn.lab PCHapImpl.iev ilab).
  Local Abbreviation peso := (fun hh : list (tr (PCNgxConn.ist * PCHapImpl.ist) (pev PCNgxConn.iev PCHapImpl.iev)) =>
                                PESChain.pesh (INVEvent.proj obs obsJ (evs hh))).
  Local Abbreviation WcM := (PESChain.Wc hostv true part).

  Theorem nh_pes_h hh c : HReach _ _ InitJ StepJ hh c -> PCNgxConn.Env hostv (fst c) -> IGave (snd c) ->
    OObs (PESSys.JSys WcM PESChainInst.B_s) (peso hh) /\ PESSys.GuarE WcM (peso hh) /\ PESSys.CausalE (peso hh).
  Proof.
    exact (IVNgxClosePES.nh_pes_k KR HK early HostR (IVNgxHand.HandP Call Disp) PrhR TgtR full hostv part hfull
             Lhost (IVNgxHand.hand_contract on Call Disp HC) Lprh Ltgt Hh Hpart hh c).
  Qed.
End NHH.
