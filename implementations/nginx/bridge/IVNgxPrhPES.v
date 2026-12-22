(** * IV59: the two-implementation PES result with nginx's five local relations behind interfaces

    [nh_pes_p]: [IVNgxHostPES.nh_pes_s] with the header processing result
    behind the interface [IVNgxPrh.PrhOf], as the Host relation is behind
    [IVNgxHost.HostOf]: no premise about a local decision of nginx is
    left that is not such an interface.  [nh_pes_pp]: at [HostR := HostP V],
    [TgtR := TargetP] and [PrhR := PrhP PCall], for callees with the
    contracts [HostCheck] and [PrhCallC], checked by one kernel.  For the
    relations read off the C contracts (e2e/PrhLink.v) the one-kernel
    build supplies the interfaces (docs/pc-cross-build.tsv).  [IStep], the
    profile and the PES interface are unchanged.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  INVCore INVEvent PCCore PCChain PCComp PCEvid PCHap HapFull PCHapImpl P3Core P3Ord.
From FvHttp Require RelayClose ChainRun P3Embed PESObs PESSys PESCorr PESChain PESChainInst IVHapPES.
From FvNgxBridge Require ImplDecide PCNgxDecide PCNgxConn PCEvidNginx PCNgxConnRun PCNgxHapStage PCNgxHapStageRun IVNgxClose IVNgxCloseConn IVNgxHap.
Import ListNotations.
From NginxFV Require SpecTarget SpecHostCheck SpecPrhCall.
From FvNgxBridge Require IVNgxHand IVNgxHandPES IVNgxTarget IVNgxTargetPES IVNgxHost IVNgxHostPES IVNgxPrh.

Section NHP.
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
  Hypothesis HP : IVNgxPrh.PrhOf PrhR.
  Variable TgtR : list Z -> list Z -> Prop.
  Hypothesis HT : IVNgxTarget.TargetOf TgtR.
  Variable full : list Z -> bool.
  Variable hostv : bytes.
  Variable part : bytes -> list bytes.
  Variable hfull : bytes -> bool.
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

  Theorem nh_pes_p hh c : HReach _ _ InitJ StepJ hh c -> PCNgxConn.Env hostv (fst c) -> IGave (snd c) ->
    OObs (PESSys.JSys WcM PESChainInst.B_s) (peso hh) /\ PESSys.GuarE WcM (peso hh) /\ PESSys.CausalE (peso hh).
  Proof.
    exact (IVNgxHostPES.nh_pes_s KR HK early HostR HH on Call Disp HC PrhR TgtR HT full hostv part hfull
             HP Hv Hpart hh c).
  Qed.
End NHP.

Definition nh_pes_pp KR HK early V CV on Call Disp HC PCall CP :=
  nh_pes_p KR HK early (SpecHostCheck.HostP V) (IVNgxHost.host_contract V CV) on Call Disp HC
    (SpecPrhCall.PrhP PCall) (IVNgxPrh.prh_contract_m PCall CP) SpecTarget.TargetP IVNgxTarget.target_of.
