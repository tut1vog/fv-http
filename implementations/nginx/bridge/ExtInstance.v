(** * Profile v2: an implementation that differs from its reference (BV10)

    [StructOrder.zq] is [zp] closing after every request.  It is not its
    own reference: on a core request it closes where the extended
    reference keeps the connection open ([zq_differs]), which the one-way
    close of [SRefinesSim] allows.  Its residual is non-empty.  BU's
    [ext_life_secure] applies through [zq_ext_contract].

    - [zq_life_secure]: every reachable state of [zq] satisfies
      [SafeLifeM] for the extended reference [ext_model lenient (gamma
      rd_nul s0) nul_par];
    - [zq_core_closed]: a reachable state where [zq] has read a core
      request and closed, and the property holds there. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main SpRun H1Infer Coverage ImplContract
  ResidualDomain StreamRealize ExtContract StructOrder.
From FvNgxBridge Require ImplEA2 ImplEA3 ImplContractEA ImplLifecycle ExtLifecycle.
Import ListNotations.

Module E2 := FvNgxBridge.ImplEA2.
Module CE := FvNgxBridge.ImplContractEA.
Module L := FvNgxBridge.ImplLifecycle.
Module X := FvNgxBridge.ExtLifecycle.

Theorem zq_life_secure :
  E2.ImplSecure L.lst CE.cobs (E2.IR L.lst L.linit (L.lstep zq)) L.ol
    (X.SafeLifeM (ext_model lenient (gamma rd_nul s0) nul_par)) (fun _ => True).
Proof. exact (X.ext_life_secure rd_nul s0 nul_par zq lenient nul_par_wfp nul_compatible zq_ext_contract). Qed.

Theorem zq_core_closed : exists r,
  E2.IR L.lst L.linit (L.lstep zq) (L.LS (probe_at 0) [] [r] L.Closed) /\
  X.SafeLifeM (ext_model lenient (gamma rd_nul s0) nul_par) (L.ol (L.LS (probe_at 0) [] [r] L.Closed)) /\
  (exists r' , ext_model lenient (gamma rd_nul s0) nul_par (probe_at 0) = OAccept r' [] false).
Proof.
  destruct (zq (probe_at 0)) as [r rest c| |] eqn:Z; [|vm_compute in Z; discriminate|vm_compute in Z; discriminate].
  assert (Hrc : rest = [] /\ c = true) by (vm_compute in Z; injection Z as _ <- <-; split; reflexivity).
  destruct Hrc as [-> ->]. exists r.
  assert (R : E2.IR L.lst L.linit (L.lstep zq) (L.LS (probe_at 0) [] [r] L.Closed)).
  { eapply E2.IR1; [eapply E2.IR1; [apply E2.IR0|apply (L.L_in zq [] [] [] (probe_at 0))]|].
    apply (L.L_read zq (probe_at 0) (probe_at 0) [] r [] true). exact Z. }
  split; [exact R|split; [exact (zq_life_secure _ R Logic.I)|]].
  rewrite zp_ext_model. destruct (zp (probe_at 0)) as [r' rest' c'| |] eqn:Zp;
    [|vm_compute in Zp; discriminate|vm_compute in Zp; discriminate].
  exists r'. assert (H : rest' = [] /\ c' = false) by (vm_compute in Zp; injection Zp as _ <- <-; split; reflexivity).
  destruct H as [-> ->]. reflexivity.
Qed.
