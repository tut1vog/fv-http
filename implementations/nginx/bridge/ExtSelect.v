(** * Profile v2: lifecycle guarantees for selected references (BW09, BW10)

    [StructSelect.verdict] returns optimal references of a fixed finite
    class from certificates.  Every reference it certifies, the unique
    optimum or each of several minimal ones, is a structured upper bound
    of the implementation, so BU's [sim_life_secure] applies to it.

    - [verdict_unique_life], [verdict_many_life]: the guarantee for each
      certified reference of a class of [WellFormedPlus] parsers;
    - [inst_a_life], [inst_b_life]: the instances of StructSelect.v;
    - [ib_two_requests]: a reachable run of [ib] that reads a core request
      (a probe, connection kept open) and then a residual request
      ([x00 x41], connection closed), where [SafeLifeM] holds for both
      minimal references.  The instance is synthetic: it is a model run,
      not a run of real software. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main SpRun H1Infer Coverage ImplContract ParserSpace PrefixSufficient
  ResidualDomain StreamRealize ExtContract StructOrder StructSelect.
From FvNgxBridge Require ImplEA2 ImplContractEA ImplLifecycle ExtLifecycle.
Import ListNotations.

Module E2 := FvNgxBridge.ImplEA2.
Module CE := FvNgxBridge.ImplContractEA.
Module L := FvNgxBridge.ImplLifecycle.
Module X := FvNgxBridge.ExtLifecycle.

Definition LifeOK (I M : parser) : Prop :=
  E2.ImplSecure L.lst CE.cobs (E2.IR L.lst L.linit (L.lstep I)) L.ol (X.SafeLifeM M) (fun _ => True).

Theorem verdict_unique_life {A} (g : A -> parser) Hs I ci cc m :
  CertOK g Hs I ci cc -> (forall a, In a Hs -> WellFormedPlus (g a)) ->
  verdict Hs ci cc = VUnique m -> LifeOK I (g m).
Proof.
  intros OK W V. destruct (verdict_unique A g Hs I ci cc OK m V) as [((a & Ha & Ea) & L & _) _].
  apply X.sim_life_secure; [rewrite Ea; exact (W a Ha)|exact L].
Qed.

Theorem verdict_many_life {A} (g : A -> parser) Hs I ci cc F :
  CertOK g Hs I ci cc -> (forall a, In a Hs -> WellFormedPlus (g a)) ->
  verdict Hs ci cc = VMany F -> forall a, In a F -> LifeOK I (g a).
Proof.
  intros OK W V a Fa. destruct (verdict_many A g Hs I ci cc OK F V) as (Mi & _).
  destruct (proj2 (Mi (g a)) (ex_intro _ a (conj Fa eq_refl))) as ((b & Hb & Eb) & L & _).
  apply X.sim_life_secure; [rewrite Eb; exact (W b Hb)|exact L].
Qed.

Theorem inst_a_life : LifeOK ia (heads [x41; x42] req_a).
Proof.
  apply (verdict_unique_life (getp psa) [0; 1; 2] ia cia cca 1 cert_a); [|exact (proj1 inst_a_unique)].
  intros a Ha. destruct Ha as [<-|[<-|[<-|[]]]]; cbn; [apply take_one_wfp|apply heads_wfp|apply take_one_wfp].
Qed.

Theorem inst_b_life : LifeOK ib (en fa) /\ LifeOK ib (en fb).
Proof.
  assert (W : forall a, In a [0; 1] -> WellFormedPlus (getp psb a))
    by (intros a Ha; destruct Ha as [<-|[<-|[]]]; apply en_wfp).
  pose proof (verdict_many_life (getp psb) [0; 1] ib cib ccb [0; 1] cert_b W (proj1 inst_b_many)) as H.
  split; [exact (H 0 (or_introl eq_refl))|exact (H 1 (or_intror (or_introl eq_refl)))].
Qed.

(** Two requests on one connection: a core request, then a residual one. *)
Theorem ib_two_requests : exists r,
  ib (probe_at 0) = OAccept r [] false /\ ib [x00; x41] = OAccept req_b [] true /\
  E2.IR L.lst L.linit (L.lstep ib) (L.LS (probe_at 0 ++ [x00; x41]) [] [r; req_b] L.Closed) /\
  X.SafeLifeM (en fa) (L.ol (L.LS (probe_at 0 ++ [x00; x41]) [] [r; req_b] L.Closed)) /\
  X.SafeLifeM (en fb) (L.ol (L.LS (probe_at 0 ++ [x00; x41]) [] [r; req_b] L.Closed)).
Proof.
  destruct (ib (probe_at 0)) as [r rest c| |] eqn:Z; [|vm_compute in Z; discriminate|vm_compute in Z; discriminate].
  assert (Hrc : rest = [] /\ c = false) by (vm_compute in Z; injection Z as _ <- <-; split; reflexivity).
  destruct Hrc as [-> ->]. exists r.
  assert (N : ib [x00; x41] = OAccept req_b [] true) by (unfold ib; rewrite en_nul; reflexivity).
  assert (R : E2.IR L.lst L.linit (L.lstep ib) (L.LS (probe_at 0 ++ [x00; x41]) [] [r; req_b] L.Closed)).
  { eapply E2.IR1; [eapply E2.IR1; [eapply E2.IR1; [eapply E2.IR1; [apply E2.IR0|]|]|]|].
    - apply (L.L_in ib [] [] [] (probe_at 0)).
    - apply (L.L_read ib (probe_at 0) (probe_at 0) [] r [] false). exact Z.
    - apply (L.L_in ib (probe_at 0) [] [r] [x00; x41]).
    - apply (L.L_read ib (probe_at 0 ++ [x00; x41]) [x00; x41] [r] req_b [] true). exact N. }
  split; [reflexivity|split; [exact N|split; [exact R|]]].
  split; [exact (proj1 inst_b_life _ R Logic.I)|exact (proj2 inst_b_life _ R Logic.I)].
Qed.
