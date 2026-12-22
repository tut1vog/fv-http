(** * IV49: the two-implementation PES result with the Host check behind its interface

    [nh_pes_s]: [IVNgxTargetPES.nh_pes_t] with the Host relation behind
    the interface [IVNgxHost.HostOf], as the target's is behind
    [IVNgxTarget.TargetOf]: of nginx's five local contracts, only the
    header processing result is left as a premise about the reference
    decision.  [nh_pes_sp]: at [HostR := HostP V] for a callee with the
    contract [HostCheck], checked by one kernel.  For the relation read off
    the C contracts ([HostLink.HostLine]) the one-kernel build of e2e/
    supplies the interface, as it does [HK], [HC] and [HT]
    (docs/pc-cross-build.tsv).  [IStep], the profile and the PES interface
    are unchanged.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  INVCore INVEvent PCCore PCChain PCComp PCEvid PCHap HapFull PCHapImpl P3Core P3Ord.
From FvHttp Require RelayClose ChainRun P3Embed PESObs PESSys PESCorr PESChain PESChainInst IVHapPES.
From FvNgxBridge Require ImplDecide PCNgxDecide PCNgxConn PCEvidNginx PCNgxConnRun PCNgxHapStage PCNgxHapStageRun IVNgxClose IVNgxCloseConn IVNgxHap.
Import ListNotations.
From NginxFV Require SpecTarget SpecHostCheck.
From FvNgxBridge Require IVNgxHand IVNgxHandPES IVNgxTarget IVNgxTargetPES IVNgxHost.

Section NHS.
  Variable KR : IVNgxClose.K.ka_in -> Z -> Prop.
  Hypothesis HK : IVNgxClose.KeepaliveOf KR.
  Variable early : bytes -> bytes -> bool.
  Variable HostR : list Z -> PCNgxConn.RL.st -> bool -> Prop.
  Hypothesis HH : IVNgxHost.HostOf HostR.
  Variable on : IVNgxHand.S.guard -> bool.
  Variable Call : IVNgxHand.S.CallR.
  Variable Disp : IVNgxHand.S.DispR.
  Hypothesis HC : IVNgxHand.HandlerContracts on Call Disp.
  Variable PrhR : PCNgxConn.P.prh_in -> PCNgxConn.P.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Hypothesis HT : IVNgxTarget.TargetOf TgtR.
  Variable full : list Z -> bool.
  Variable hostv : bytes.
  Variable part : bytes -> list bytes.
  Variable hfull : bytes -> bool.
  Hypothesis Lprh : forall i o, PrhR i o -> o = PCNgxConn.P.spec_process_request_header i.
  Hypothesis Hv : hostv <> [].
  Hypothesis Hpart : forall b, concat (part b) = b.

  Local Abbreviation StepN := (PCNgxConn.IStep early HostR (IVNgxHand.HandP Call Disp) PrhR TgtR (IVNgxClose.CloseK KR) full hostv).
  Local Abbreviation InitJ := (ParInit PCNgxConn.ist PCHapImpl.ist PCNgxConn.IInit IInitH).
  Local Abbreviation StepJ := (PCEvidNginx.ParImpl hostv part PCNgxConn.ist PCNgxConn.iev StepN PCNgxConn.lab
                                 PCHapImpl.ist PCHapImpl.iev (IStepH hfull) ilab).
  Local Abbreviation obsJ := (PCEvidNginx.nh_impl_obs PCNgxConn.iev PCNgxConn.lab PCHapImpl.iev ilab).
  Local Abbreviation peso := (fun hh : list (tr (PCNgxConn.ist * PCHapImpl.ist) (pev PCNgxConn.iev PCHapImpl.iev)) =>
                                PESChain.pesh (INVEvent.proj obs obsJ (evs hh))).
  Local Abbreviation WcM := (PESChain.Wc hostv true part).

  Theorem nh_pes_s hh c : HReach _ _ InitJ StepJ hh c -> PCNgxConn.Env hostv (fst c) -> IGave (snd c) ->
    OObs (PESSys.JSys WcM PESChainInst.B_s) (peso hh) /\ PESSys.GuarE WcM (peso hh) /\ PESSys.CausalE (peso hh).
  Proof.
    exact (IVNgxTargetPES.nh_pes_t KR HK early HostR on Call Disp HC PrhR TgtR HT full hostv part hfull
             HH Lprh Hv Hpart hh c).
  Qed.
End NHS.

Definition nh_pes_sp KR HK early V CV on Call Disp HC PrhR :=
  nh_pes_s KR HK early (SpecHostCheck.HostP V) (IVNgxHost.host_contract V CV) on Call Disp HC PrhR SpecTarget.TargetP IVNgxTarget.target_of.
