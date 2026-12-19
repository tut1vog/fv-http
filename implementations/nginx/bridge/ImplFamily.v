(** * BM10: the total theorem for the independent parser family

    For every member [fam θ] of the family of theories/IndepFamily.v:
    it is well formed, it reads every service request, its least upper
    approximation is [ptheta θ], executable inference on its 24 probe
    answers returns a profile accept-equivalent to [ptheta θ], and on its
    own connection states it never reads a request after one the
    reference [ptheta θ] reads as closing.  The two members have
    different least uppers, and the probe answers identify the member.

    - [FamTotal], [fam_total]: the per-member conjunction.
    - [fam_family]: [fam_total] for all [θ], the two least uppers differ,
      and the probes identify [θ].
    - [fam_close]: on every reachable state of every member, a closed
      reference means a closed implementation. *)

From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Spec Exec Coverage ImplContract.
From FvHttp Require H1Infer IndepService IndepFamily PrefixSufficient Approximation InferResult ProfileEquiv.
From FvNgxBridge Require ImplEA2 ImplEA3 ImplContractEA ImplLifecycle.
Module E3 := FvNgxBridge.ImplEA3.
Import ListNotations.

Module E2 := FvNgxBridge.ImplEA2.
Module CE := FvNgxBridge.ImplContractEA.
Module L := FvNgxBridge.ImplLifecycle.
Module F := FvHttp.IndepFamily.

Definition FamTotal (I : parser) (P : Profile) : Prop :=
  PrefixSufficient.WellFormedPlus I /\
  (forall q rest, IndepService.Required q = true ->
     I (IndepService.ser q ++ rest) =
       OAccept (IndepService.svc_request q) rest (negb (persistent 1 (IndepService.sv_fields q)))) /\
  Approximation.LeastUpper I P /\
  (exists s, InferResult.infer_r (Approximation.oracle_of I) = InferResult.IConsistent s /\
     ProfileEquiv.acc_equiv (InferResult.decode s) P) /\
  E2.ImplSecure L.lst CE.cobs (E2.IR L.lst L.linit (L.lstep I)) L.ol (L.SafeLife P) (fun _ => True).

Theorem fam_total theta : FamTotal (F.fam theta) (F.ptheta theta).
Proof.
  split; [exact (F.fam_wfplus theta)|].
  split; [exact (F.fam_service theta)|].
  split; [exact (F.fam_least_upper theta)|].
  split; [destruct (F.fam_inferred theta) as (s & E & _ & Q); exists s; split; assumption|].
  exact (L.contract_life_secure _ _ (F.fam_contract_self theta)).
Qed.

Theorem fam_family :
  (forall theta, FamTotal (F.fam theta) (F.ptheta theta)) /\
  ~ ProfileEquiv.acc_equiv (F.ptheta false) (F.ptheta true) /\
  (forall t1 t2, (forall k, k < 24 ->
     Approximation.oracle_of (F.fam t1) (H1Infer.probe_at k) = Approximation.oracle_of (F.fam t2) (H1Infer.probe_at k)) ->
     t1 = t2).
Proof.
  split; [exact fam_total|]. split; [exact (proj1 F.fam_nontrivial)|exact F.fam_identify].
Qed.

Theorem fam_close theta x : E2.IR L.lst L.linit (L.lstep (F.fam theta)) x ->
  exists s, E3.MR L.lst L.linit (L.lstep (spec (F.ptheta theta))) s /\ L.lrel x s /\
    (L.l_status s = L.Closed -> L.l_status x = L.Closed).
Proof.
  intros Rx. destruct (L.life_status _ _ x (F.fam_contract_self theta) Rx) as (s & Rs & Lr & C & _).
  exists s. auto.
Qed.
