(** * EA09: a non-empty instance of the end-to-end theorem

    The model is an implementation of itself ([ImplEA.self_fsim]).  Its
    run [rr_sat] reaches [w21]; [ea_sat] applies [impl_secure] to it under
    the deployment of [rr_sat] (host check [hv], parts [pt], the RFC
    response reader) and gets [IntSafe] on the state the run reached.  On
    connection 0 the back end read two requests and nginx read two
    exchanges, so neither conclusion is vacuous. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Exec Spec SpRun CompSpec CompStream CompTrace InstH1 SpFull Response RSer Server.
From FvHttp Require Import SDControls SDSpec.
From FvHttp Require ChainRun ClosePolicy ExpectResp.
From FvNgxBridge Require ImplConn ImplScope ImplPool ImplRR ImplRRWit ImplSD ImplEA.
Import ListNotations.
Import FvNgxBridge.ImplPool FvNgxBridge.ImplRR FvNgxBridge.ImplRRWit FvNgxBridge.ImplSD FvNgxBridge.ImplEA.

Module I := FvNgxBridge.ImplConn.
Module PW := FvNgxBridge.ImplPool.Witness.

Lemma deploy_sat : Deploy hv pt rstrict rfc.
Proof. split; [exact PW.host15|exact (fun b => app_nil_r b)|exact (refines_on _ _ _ rfc_refines)]. Qed.

Theorem ea_sat :
  exists s, s = w21 /\ RRReach never hv pt mr rfc s /\ IntSafe never hv pt strict s /\
    (exists es, ReqSafe never hv pt strict (r_p s) 0 es /\ length es = 2) /\
    r_bad (r_u s 0) = false /\ length (filter (ev_on 0) (r_ev s)) = 2.
Proof.
  destruct (impl_secure never hv pt strict rstrict rfc rrs (RRReach never hv pt mr rfc) eq w21
              deploy_sat (fun x Rx => ex_intro _ x (conj Rx eq_refl)) reach21
              (fun s E => match E with eq_refl => conj bound21 scope21 end)) as (s & <- & Rs & Sf).
  exists w21. split; [reflexivity|]. split; [exact Rs|]. split; [exact Sf|].
  split; [|split; vm_compute; reflexivity].
  destruct (Sf 0 ltac:(vm_compute; lia)) as (es & Rq & _).
  exists es. split; [exact Rq|].
  destruct Rq as (Hr & _).
  destruct (pool_sd_k3 never hv pt strict PW.host15 (fun b => app_nil_r b) (r_p w21) 0
              (rr_pool never hv pt mr rfc w21 reach21) bound21 scope21 ltac:(vm_compute; lia)) as (es' & Hr' & Un & L & _).
  rewrite (Un es Hr), L. vm_compute. reflexivity.
Qed.
