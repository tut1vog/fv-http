(** * IV39: the two-implementation PES result with the target read off the parser's pointers

    [nh_pes_t]: [IVNgxHandPES.nh_pes_h] with the target relation behind the
    interface [IVNgxTarget.TargetOf].  [nh_pes_tp]: at
    [TgtR := SpecTarget.TargetP], where [IVNgxTarget.target_of] supplies
    the interface in this build, so one kernel checks it.  For the
    relation on the values in memory ([TargetLink.CTarget]) the one-kernel
    build of e2e/ supplies it, as it does [HK] and [HC]
    (docs/pc-cross-build.tsv).  [IStep], the profile and the PES
    interface are unchanged.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  INVCore INVEvent PCCore PCChain PCComp PCEvid PCHap HapFull PCHapImpl P3Core P3Ord.
From FvHttp Require RelayClose ChainRun P3Embed PESObs PESSys PESCorr PESChain PESChainInst IVHapPES.
From FvNgxBridge Require ImplDecide PCNgxDecide PCNgxConn PCEvidNginx PCNgxConnRun PCNgxHapStage PCNgxHapStageRun IVNgxClose IVNgxCloseConn IVNgxHap.
Import ListNotations.
From NginxFV Require SpecTarget.
From FvNgxBridge Require IVNgxHand IVNgxHandPES IVNgxTarget.

Section NHT.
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
  Hypothesis HT : IVNgxTarget.TargetOf TgtR.
  Variable full : list Z -> bool.
  Variable hostv : bytes.
  Variable part : bytes -> list bytes.
  Variable hfull : bytes -> bool.
  Hypothesis Lhost : forall s st b, HostR s st b -> b = PCNgxConn.D.c_host_ok s st.
  Hypothesis Lprh : forall i o, PrhR i o -> o = PCNgxConn.P.spec_process_request_header i.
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

  Theorem nh_pes_t hh c : HReach _ _ InitJ StepJ hh c -> PCNgxConn.Env hostv (fst c) -> IGave (snd c) ->
    OObs (PESSys.JSys WcM PESChainInst.B_s) (peso hh) /\ PESSys.GuarE WcM (peso hh) /\ PESSys.CausalE (peso hh).
  Proof.
    exact (IVNgxHandPES.nh_pes_h KR HK early HostR on Call Disp HC PrhR TgtR full hostv part hfull
             Lhost Lprh HT Hh Hpart hh c).
  Qed.
End NHT.

Definition nh_pes_tp KR HK early HostR on Call Disp HC PrhR :=
  nh_pes_t KR HK early HostR on Call Disp HC PrhR SpecTarget.TargetP IVNgxTarget.target_of.
