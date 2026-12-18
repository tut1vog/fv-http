(** * INT09: the runs of [ImplRRWit] through the SD projection

    [int_sat]: the run [rr_sat] meets every premise of [ImplSD.int_secure];
    on its one upstream connection the back end read two requests and
    nginx read two exchanges, and the response configuration is
    ([63; 101], [63; 101], [63; 101]): each exchange is one whole answer.

    [naive_resp_k3]: the run [naive_leak] (a reader that breaks
    [ExchangeRefines]).  The back end wrote one answer of 63 bytes (a 100
    and a 200); nginx read [0, 25) and then [25, 63) as two exchanges.
    The response configuration ([63], [25; 63], [25; 63]) violates K3:
    the second exchange starts inside the answer.  The back end wrote
    only answers ([r_bad] is false), and the request direction of the
    same run has no K3 violation ([naive_req_clean]): the projection sees
    the fault exactly where the reader broke the contract. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Exec Spec SpRun CompSpec CompStream CompTrace InstH1 SpFull Response RSer Server.
From FvHttp Require Import SDExecution SDCorrespondence SDCarrier SDH1 SDSyntax SDControls.
From FvHttp Require ChainRun ClosePolicy ExpectResp.
From FvNgxBridge Require ImplConn ImplScope ImplPool ImplRR ImplRRWit ImplSD.
Import ListNotations.
Import FvNgxBridge.ImplPool FvNgxBridge.ImplRR FvNgxBridge.ImplRRWit FvNgxBridge.ImplSD.

Module I := FvNgxBridge.ImplConn.
Module S := FvNgxBridge.ImplScope.
Module PW := FvNgxBridge.ImplPool.Witness.

Lemma bound18 : Bound (r_p n18).
Proof. intros i Hi. vm_compute in Hi. assert (i = 0 \/ i = 1) as [->| ->] by lia; vm_compute; reflexivity. Qed.

Lemma scope18 : Scope (r_p n18).
Proof.
  intros i q Hi Hq. vm_compute in Hi. assert (i = 0 \/ i = 1) as [->| ->] by lia;
    vm_compute in Hq; destruct Hq as [<-|[]]; vm_compute; reflexivity.
Qed.

(** INT09: the premises of [int_secure] hold on [rr_sat]'s final state and
    its conclusions are not empty. *)
Theorem int_sat :
  RRReach never hv pt mr rfc w21 /\ S.HostCfg hv /\ Bound (r_p w21) /\ Scope (r_p w21) /\
  ExchangeRefines rfc rstrict /\ 0 < p_nu (r_p w21) /\ r_bad (r_u w21 0) = false /\
  (exists es, RecU hv pt strict (r_p w21) 0 es /\ length es = 2 /\
     ~ MsgViolation (req_cs hv pt (r_p w21) 0) es es) /\
  rends (r_ans (r_u w21 0)) = [63; 101] /\ resp_ce w21 0 = [63; 101] /\
  ~ MsgViolation (rends (r_ans (r_u w21 0))) (resp_ce w21 0) (resp_ce w21 0).
Proof.
  pose proof reach21 as R. pose proof bound21 as Bd. pose proof scope21 as Sc.
  assert (Hu : 0 < p_nu (r_p w21)) by (vm_compute; lia).
  assert (Hb : r_bad (r_u w21 0) = false) by (vm_compute; reflexivity).
  split; [exact R|]. split; [exact PW.host15|]. split; [exact Bd|]. split; [exact Sc|].
  split; [exact rfc_refines|]. split; [exact Hu|]. split; [exact Hb|].
  split.
  - destruct (pool_sd_k3 never hv pt strict PW.host15 (fun b => app_nil_r b) (r_p w21) 0
                (rr_pool never hv pt mr rfc w21 R) Bd Sc Hu) as (es & Hr & _ & L & _ & K).
    exists es. split; [exact Hr|]. split; [rewrite L; vm_compute; reflexivity|exact K].
  - split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    exact (proj2 (proj2 (rr_sd_k3_resp never hv pt strict rstrict rfc PW.host15 (fun b => app_nil_r b) (refines_on _ _ _ rfc_refines)
                           w21 0 R Bd Sc Hu Hb))).
Qed.

(** INT09: the projection is not vacuous.  With the reader that breaks the
    contract, the response configuration violates K3 at message 1, on a
    connection whose back end wrote only answers. *)
Theorem naive_resp_k3 :
  RRReach never hv pt mr naive n18 /\ r_bad (r_u n18 0) = false /\
  rends (r_ans (r_u n18 0)) = [63] /\ resp_ce n18 0 = [25; 63] /\
  MsgViolation (rends (r_ans (r_u n18 0))) (resp_ce n18 0) (resp_ce n18 0).
Proof.
  assert (Ec : rends (r_ans (r_u n18 0)) = [63]) by (vm_compute; reflexivity).
  assert (Ee : resp_ce n18 0 = [25; 63]) by (vm_compute; reflexivity).
  split; [exact reach18|]. split; [vm_compute; reflexivity|]. split; [exact Ec|]. split; [exact Ee|].
  rewrite Ec, Ee. exists 1. split; [cbn; lia|]. intros Cl.
  assert (M : msrc [63] [25; 63] [25; 63] 1 0 KData).
  { unfold msrc, ms, overlap. cbn [prev nth length]. split; [lia|]. split; [lia|reflexivity]. }
  discriminate (Cl 0 KData M).
Qed.

(** The same run's request direction: no K3 violation. *)
Theorem naive_req_clean :
  exists es, RecU hv pt strict (r_p n18) 0 es /\ length es = 1 /\
    ~ MsgViolation (req_cs hv pt (r_p n18) 0) es es.
Proof.
  assert (Hu : 0 < p_nu (r_p n18)) by (vm_compute; lia).
  destruct (pool_sd_k3 never hv pt strict PW.host15 (fun b => app_nil_r b) (r_p n18) 0
              (rr_pool never hv pt mr naive n18 reach18) bound18 scope18 Hu) as (es & Hr & _ & L & _ & K).
  exists es. split; [exact Hr|]. split; [rewrite L; vm_compute; reflexivity|exact K].
Qed.
