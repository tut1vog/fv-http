(** * IV69, IV70, IV78: nginx's functions and the current candidate

    [SemLink] is one request through nginx's functions by itself.  This
    file is the candidate's side: with the connection model and its
    reference parser loaded, the same runs, in nginx's default
    configuration, end as the reference decision does.

    - [joint_refines_c] (IV69): every run ends as the reference does;
      [joint_local_c], [joint_idec_c]: the five local relations at one
      request, and the connection model's decision;
    - [joint_exists_c], [joint_accepts_c] (IV70): there is a run, and an
      accepting one where the reference accepts;
    - [wire_idec_c]: an accepted request of [SemLink.WRun_c], from bytes,
      is the reference's decision.

    Nothing in the implementation layer depends on this file. *)

Require Import VST.floyd.proofauto.
From Stdlib Require Import List String.
From NginxFV Require SpecHeadersIn SpecHash SpecRequestLine SpecHostCheck SpecPrhCall SpecChunked SpecBodyCaller.
From NginxFV.Hnd Require KaDefs KaWit.
From FvNgxBridge Require ImplDecide PCNgxDecide IVNgxClose IVNgxHand IVNgxReqState IVNgxSemObs IVNgxState.
From FvNgxE2E Require SemKeep SemTarget SemHost SemPrh SemLink.
Import ListNotations.

Module Q := FvNgxBridge.IVNgxReqState.
Module IS := FvNgxBridge.IVNgxState.
Module HA := FvNgxBridge.IVNgxHand.
Module RL := NginxFV.SpecRequestLine.
Module S := NginxFV.SpecHeadersIn.
Module HO := FvNgxE2E.SemHost.
Module PH := FvNgxE2E.SemPrh.
Module TG := FvNgxE2E.SemTarget.
Module SL := FvNgxE2E.SemLink.
Module OB := FvNgxBridge.IVNgxSemObs.
Module D := FvNgxBridge.ImplDecide.
Module IC := FvNgxBridge.IVNgxClose.
Module HK := NginxFV.SpecHostCheck.
Module PC := NginxFV.SpecPrhCall.
Module Ka := NginxFV.Hnd.KaDefs.
Module KW := NginxFV.Hnd.KaWit.

Definition target_of_c := IS.target_of_calls TG.CTarget TG.c_target.

(** ** IV69: the joint refinement *)

Section Joint.
  Variable on : S.guard -> bool.
  Variable T : NginxFV.SpecHash.table S.target.
  Hypothesis HT : S.RunTable on T.
  Variable ge : genv.
  Variable Srv : Q.srvR.

  (** The default configuration. *)
  Local Notation JRun_d := (SL.JRun_c T ge Q.conf_default Srv).

  Theorem joint_refines_c s fs out : JRun_d s (map HA.zline fs) out -> IS.Ends s fs out.
  Proof.
    exact (IS.joint_refines on Srv HO.CheckC PH.CallR_c (HA.gDisp T) PH.PrhCall TG.CTarget (Ka.KaRun ge)
             (SL.handlers_c on T HT) PH.prh_call HO.check_contract target_of_c (FvNgxE2E.SemKeep.keepalive_of ge) s fs out).
  Qed.

  Definition joint_local_c := IS.joint_local on Srv HO.CheckC PH.CallR_c (HA.gDisp T) PH.PrhCall TG.CTarget (Ka.KaRun ge) (SL.handlers_c on T HT) PH.prh_call.
  Definition joint_idec_c := IS.joint_idec on Srv HO.CheckC PH.CallR_c (HA.gDisp T) PH.PrhCall TG.CTarget (Ka.KaRun ge)
    (SL.handlers_c on T HT) PH.prh_call HO.check_contract target_of_c (FvNgxE2E.SemKeep.keepalive_of ge).

  (** An accepted request of the implementation's semantics, from bytes, is
      the connection model's decision, and the reference parser's. *)
  Theorem wire_idec_c early w r out rest :
    NginxFV.SpecChunked.bytes_ok w -> NginxFV.SpecBodyCaller.blen w <= NginxFV.SpecChunked.MAXOFF - 9 ->
    SL.WRun_c T ge Q.conf_default Srv w (OB.RsAcc r out rest) ->
    let l := OB.ob_line r in
    let y := D.CAcc (D.CReq (OB.lo_method l) (OB.lo_target l) (OB.lo_version l) (OB.ob_fields r) out) rest
               (OB.ob_closes r || early (D.bs (OB.lo_method l)) (D.bs (OB.lo_target l))) in
    FvNgxBridge.PCNgxDecide.IDec early (HK.HostP HO.CheckC) (HA.HandP PH.CallR_c (HA.gDisp T)) (PC.PrhP PH.PrhCall) TG.CTarget
      (IC.CloseK (Ka.KaRun ge)) w y /\ y = D.c_req early w.
  Proof. exact (IS.wire_idec on Srv _ _ _ _ _ _ early w r out rest (SL.calls_c on T HT ge)). Qed.
End Joint.

(** ** IV70: joint existence *)

Section Exists.
  Variable on : S.guard -> bool.
  Variable T : NginxFV.SpecHash.table S.target.
  Hypothesis HT : S.RunTable on T.

  (** Every line that the parser accepts, with header lines that the
      header caller can store ([IVNgxState.caller_lines]), has a run of
      the program's relations through one state. *)
  Theorem joint_exists_c s fs : SL.StreamOk s -> Forall (fun f => PH.Trim (HA.zline f)) fs ->
    RL.r_rc (RL.parse s 0 RL.fresh) = RL.NGX_OK -> exists out, SL.JRun_c T KW.wge Q.conf_default Q.any_srv s (map HA.zline fs) out.
  Proof.
    exact (IS.joint_exists on Q.any_srv HO.CheckC PH.CallR_c (HA.gDisp T) PH.PrhCall TG.CTarget (Ka.KaRun KW.wge) (SL.calls_c on T HT KW.wge)
             SL.StreamOk PH.Trim SL.check_all SL.calls_all (fun k => ex_intro _ _ eq_refl) SL.prh_all SL.target_all SL.keep_all
             (fun q => ex_intro _ 0 I) (fun q => ex_intro _ 0 (conj SL.small0 I)) s fs).
  Qed.

  (** Where the reference accepts: there is an accepting run, and every
      run accepts. *)
  Definition joint_accepts_c :=
    IS.joint_accepts on Q.any_srv HO.CheckC PH.CallR_c (HA.gDisp T) PH.PrhCall TG.CTarget (Ka.KaRun KW.wge) (SL.handlers_c on T HT)
      PH.prh_call HO.check_contract target_of_c (FvNgxE2E.SemKeep.keepalive_of KW.wge) (SL.calls_c on T HT KW.wge)
      SL.StreamOk PH.Trim SL.check_all SL.calls_all (fun k => ex_intro _ _ eq_refl) SL.prh_all SL.target_all SL.keep_all
      (fun q => ex_intro _ 0 I) (fun q => ex_intro _ 0 (conj SL.small0 I)).
End Exists.
