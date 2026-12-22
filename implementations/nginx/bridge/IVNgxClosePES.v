(** * IV18: the PES theorem of the nginx/HAProxy models with the keep-alive contract proved

    [IVNgxHap.nh_pes] with [CloseR := IVNgxClose.CloseK KR]: of nginx's
    local contracts, the four of N8h–N8j and the target remain premises;
    the fifth is [IVNgxClose.closek_contract].  A separate file, because
    [IVNgxHap] loads both connection models and the one-kernel build
    (e2e/) does not take it.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  INVCore INVEvent PCCore PCChain PCComp PCEvid PCHap HapFull PCHapImpl P3Core P3Ord.
From FvHttp Require RelayClose ChainRun P3Embed PESObs PESSys PESCorr PESChain PESChainInst IVHapPES.
From FvNgxBridge Require ImplDecide PCNgxDecide PCNgxConn PCEvidNginx PCNgxConnRun PCNgxHapStage PCNgxHapStageRun IVNgxClose IVNgxCloseConn IVNgxHap.
Import ListNotations.

Section NHK.
  Variable KR : IVNgxClose.K.ka_in -> Z -> Prop.
  Hypothesis HK : IVNgxClose.KeepaliveOf KR.
  Variable early : bytes -> bytes -> bool.
  Variable HostR : list Z -> PCNgxConn.RL.st -> bool -> Prop.
  Variable HandR : list field -> option PCNgxConn.R.nix -> Prop.
  Variable PrhR : PCNgxConn.P.prh_in -> PCNgxConn.P.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Variable full : list Z -> bool.
  Variable hostv : bytes.
  Variable part : bytes -> list bytes.
  Variable hfull : bytes -> bool.
  Hypothesis Lhost : forall s st b, HostR s st b -> b = PCNgxConn.D.c_host_ok s st.
  Hypothesis Lhand : forall fs o, HandR fs o -> o = PCNgxConn.D.t_handle fs.
  Hypothesis Lprh : forall i o, PrhR i o -> o = PCNgxConn.P.spec_process_request_header i.
  Hypothesis Ltgt : forall s t, TgtR s t -> t = PCNgxConn.D.t_target s.
  Hypothesis Hh : hostv <> [].
  Hypothesis Hpart : forall b, concat (part b) = b.

  Local Abbreviation StepN := (PCNgxConn.IStep early HostR HandR PrhR TgtR (IVNgxClose.CloseK KR) full hostv).
  Local Abbreviation InitJ := (ParInit PCNgxConn.ist PCHapImpl.ist PCNgxConn.IInit IInitH).
  Local Abbreviation StepJ := (PCEvidNginx.ParImpl hostv part PCNgxConn.ist PCNgxConn.iev StepN PCNgxConn.lab
                                 PCHapImpl.ist PCHapImpl.iev (IStepH hfull) ilab).
  Local Abbreviation obsJ := (PCEvidNginx.nh_impl_obs PCNgxConn.iev PCNgxConn.lab PCHapImpl.iev ilab).
  Local Abbreviation peso := (fun hh : list (tr (PCNgxConn.ist * PCHapImpl.ist) (pev PCNgxConn.iev PCHapImpl.iev)) =>
                                PESChain.pesh (INVEvent.proj obs obsJ (evs hh))).
  Local Abbreviation WcM := (PESChain.Wc hostv true part).

  Theorem nh_pes_k hh c : HReach _ _ InitJ StepJ hh c -> PCNgxConn.Env hostv (fst c) -> IGave (snd c) ->
    OObs (PESSys.JSys WcM PESChainInst.B_s) (peso hh) /\ PESSys.GuarE WcM (peso hh) /\ PESSys.CausalE (peso hh).
  Proof.
    exact (IVNgxHap.nh_pes early HostR HandR PrhR TgtR (IVNgxClose.CloseK KR) full hostv part hfull
             (IVNgxCloseConn.LCk KR HK HostR HandR PrhR TgtR Lhost Lhand Lprh Ltgt) Hh Hpart hh c).
  Qed.
End NHK.
