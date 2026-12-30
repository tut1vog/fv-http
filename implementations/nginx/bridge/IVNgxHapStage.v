(** * nginx beside HAProxy, with nginx's five local relations behind interfaces

    [PCNgxHapStage.nh_stage_profile_dis] with its premise [LocalContracts]
    replaced by the five interfaces that nginx's local contracts are read
    from: [IVNgxClose.KeepaliveOf], [IVNgxHand.HandlerContracts],
    [IVNgxTarget.TargetOf], [IVNgxHost.HostOf] and [IVNgxPrh.PrhOf].  For
    the relations read off the C contracts (e2e/) the one-kernel build
    supplies the interfaces (docs/pc-cross-build.tsv); no kernel checks
    that last application.  [IStep], [IStepH] and the profile are
    unchanged.  No axiom. *)

From Stdlib Require Import List ZArith.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  INVCore INVEvent PCCore PCChain PCComp PCEvid PCHap HapFull PCHapImpl.
From FvNgxBridge Require PCNgxDecide PCNgxConn PCEvidNginx PCNgxHapStage IVNgxClose IVNgxHand IVNgxTarget IVNgxHost IVNgxPrh.
Import ListNotations.

Section NH.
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

  Theorem nh_stage_i :
    ConformsOn (PCNgxConn.ist * PCHapImpl.ist) (pev PCNgxConn.iev PCHapImpl.iev) jst obs obs
      (ParInit PCNgxConn.ist PCHapImpl.ist PCNgxConn.IInit IInitH)
      (PCEvidNginx.ParImpl hostv part PCNgxConn.ist PCNgxConn.iev StepN PCNgxConn.lab PCHapImpl.ist PCHapImpl.iev (IStepH hfull) ilab)
      (PCEvidNginx.nh_impl_obs PCNgxConn.iev PCNgxConn.lab PCHapImpl.iev ilab) JInit
      (JStepL PCEvidNginx.I.D.lim early hostv true part hap_full_mr) (@Some obs)
      (fun _ x => PCNgxConn.Env hostv (fst x) /\ IGave (snd x)).
  Proof.
    exact (PCNgxHapStage.nh_stage_profile_dis early HostR (IVNgxHand.HandP Call Disp) PrhR TgtR (IVNgxClose.CloseK KR) full hostv part hfull
             (IVNgxHand.local_contracts_h on Call Disp KR HostR PrhR TgtR HC HK HH HP HT) Hv Hpart).
  Qed.
End NH.
