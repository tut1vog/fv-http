(** * ES199: reset, GOAWAY and disconnect instances

    Concrete runs of [ESMuxTerm] with requests and responses as [nat],
    the concurrency limit 3, one connection slot.

    [tw_resets]: three streams on one connection.  The client resets
    stream 1 and a frame of stream 1 still arrives afterwards (arrival,
    connection-level update, no delivery); the server refuses stream 3;
    stream 5 is untouched and completes.  Evidence: stream 1 is
    [SRst] but only [EPossible]; stream 3 is [EUnproc] (refused);
    stream 5 is [EDone].  After a remote reset no frame of that stream is
    accepted ([tw_no_late_remote]).

    [tw_goaway2]: two GOAWAY frames with bounds 3 then 1.  The first
    resets stream 5, the second stream 3; stream 1 is at or below both
    bounds and completes after both.  Starting a new stream while
    draining and raising the bound are both rejected
    ([tw_goaway_rejects]).

    [tw_drop]: the connection ends without GOAWAY while a request is in
    flight: the stream is reset with reason [RConn] and the evidence is
    [EPossible] -- the request may have been processed.

    [tw_contradiction]: a GOAWAY whose bound is below a stream that has
    already completed.  The state is reachable in the model, and no
    protocol-compliance contract holds for it: the observation itself
    shows a non-compliant peer.

    [tw_unproc_needs_contract]: the refused stream of [tw_resets] is
    [EUnproc], and still "the server processed it" is a predicate the
    model cannot exclude without the contract. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxWitness ESMuxTerm INVMuxTerm.
Import ListNotations.

Definition t0 : tst nat := mkT s0 [mkC None 0] [] [].

Lemma t0_init : @TInit nat t0.
Proof.
  split; [exact s0_init|]. split; [reflexivity|]. split; [intros ci [<-|[]]; reflexivity|]. split; reflexivity.
Qed.

Definition tdels (ls : list (tlbl nat nat)) : list (nat * nat * nat * bool) := dels (flat_map tcore ls).

Lemma tw_inv es s ls : trun (R := nat) 3 t0 es = Some (s, ls) -> TInv 3 s.
Proof. intros H. exact (tinv_run 3 t0 es s ls (tinv_init 3 t0 t0_init) H). Qed.

Definition pre3 : list (tev nat nat) :=
  [TCore (MSubmit 7 70); TCore (MSubmit 8 80); TCore (MSubmit 9 90); TCore (MOpen 0);
   TCore (MStart 0 0); TCore (MStart 1 0); TCore (MStart 2 0);
   TCore (MEnd 0 1); TCore (MEnd 0 3); TCore (MEnd 0 5)].

Definition ev_resets : list (tev nat nat) :=
  pre3 ++ [TRstLocal 0 1; TLate 0 1; TRstRemote 0 3 true; TCore (MResp 0 5 290 true)].

Theorem tw_resets : exists s ls, trun 3 t0 ev_resets = Some (s, ls) /\ TInv 3 s /\
  sstat (core s) (0, 1, 1) = Some SRst /\ sstat (core s) (0, 1, 3) = Some SRst /\
  sstat (core s) (0, 1, 5) = Some SDone /\
  why_of s (0, 1, 1) = Some RLocal /\ why_of s (0, 1, 3) = Some (RRemote true) /\
  evid s 0 = EPossible /\ evid s 1 = EUnproc /\ evid s 2 = EDone /\
  map tlate ls = repeat false 11 ++ [true; false; false] /\
  tdels ls = [(9, 2, 290, true)] /\ cstate s 0 = CNormal.
Proof.
  eexists _, _. split; [vm_compute; reflexivity|].
  split; [eapply (tw_inv ev_resets); vm_compute; reflexivity|]. vm_compute. repeat split.
Qed.

Theorem tw_no_late_remote : exists s ls, trun 3 t0 (pre3 ++ [TRstRemote 0 3 false]) = Some (s, ls) /\
  tstep 3 s (TLate 0 3 : tev nat nat) = None /\ evid s 1 = EPossible.
Proof. eexists _, _. split; [vm_compute; reflexivity|]. vm_compute. split; reflexivity. Qed.

Definition ev_goaway2 : list (tev nat nat) :=
  pre3 ++ [TGoaway 0 3; TGoaway 0 1; TCore (MResp 0 1 270 true)].

Theorem tw_goaway2 : exists s ls, trun 3 t0 ev_goaway2 = Some (s, ls) /\ TInv 3 s /\
  gaways s = [(0, 1, 3); (0, 1, 1)] /\
  sstat (core s) (0, 1, 1) = Some SDone /\ sstat (core s) (0, 1, 3) = Some SRst /\
  sstat (core s) (0, 1, 5) = Some SRst /\
  why_of s (0, 1, 3) = Some RGoaway /\ why_of s (0, 1, 5) = Some RGoaway /\
  evid s 0 = EDone /\ evid s 1 = EUnproc /\ evid s 2 = EUnproc /\
  tdels ls = [(7, 0, 270, true)] /\ cstate s 0 = CDraining 1.
Proof.
  eexists _, _. split; [vm_compute; reflexivity|].
  split; [eapply (tw_inv ev_goaway2); vm_compute; reflexivity|]. vm_compute. repeat split.
Qed.

Theorem tw_goaway_rejects : exists s ls,
  trun 3 t0 (pre3 ++ [TCore (MSubmit 6 60); TGoaway 0 3]) = Some (s, ls) /\
  tstep 3 s (TGoaway 0 5 : tev nat nat) = None /\
  tstep 3 s (TCore (MStart 3 0) : tev nat nat) = None /\
  (exists s' l', tstep 3 s (TGoaway 0 3 : tev nat nat) = Some (s', l')) /\
  mstat (core s) 3 = JQueued.
Proof.
  eexists _, _. split; [vm_compute; reflexivity|]. vm_compute. split; [reflexivity|].
  split; [reflexivity|]. split; [eexists _, _; reflexivity|reflexivity].
Qed.

Definition ev_drop : list (tev nat nat) :=
  [TCore (MSubmit 7 70); TCore (MOpen 0); TCore (MStart 0 0); TCore (MEnd 0 1); TDrop 0].

Theorem tw_drop : exists s ls, trun 3 t0 ev_drop = Some (s, ls) /\ TInv 3 s /\
  sstat (core s) (0, 1, 1) = Some SRst /\ why_of s (0, 1, 1) = Some RConn /\
  evid s 0 = EPossible /\ mstat (core s) 0 = JTerm /\ cstate s 0 = CClosed /\ gaways s = [].
Proof.
  eexists _, _. split; [vm_compute; reflexivity|].
  split; [eapply (tw_inv ev_drop); vm_compute; reflexivity|]. vm_compute. repeat split.
Qed.

(** The [EPossible] stream of [tw_drop] is open both ways under the
    contract. *)
Theorem tw_drop_open : exists s ls, trun 3 t0 ev_drop = Some (s, ls) /\
  exists t, sfind (mstr (core s)) 0 = Some t /\
    Honest (DoneP s) s /\ ~ Processed (DoneP s) s 0 /\
    Honest (fun x => DoneP s x \/ x = skey t) s /\ Processed (fun x => DoneP s x \/ x = skey t) s 0.
Proof.
  eexists _, _. split; [vm_compute; reflexivity|].
  apply (evid_possible_open 3); [eapply (tw_inv ev_drop); vm_compute; reflexivity| |vm_compute; reflexivity].
  intros u Hu Su. vm_compute in Hu. destruct Hu as [<-|[]]. vm_compute in Su. discriminate.
Qed.

Definition ev_contra : list (tev nat nat) :=
  [TCore (MSubmit 7 70); TCore (MSubmit 8 80); TCore (MOpen 0); TCore (MStart 0 0); TCore (MStart 1 0);
   TCore (MEnd 0 3); TCore (MResp 0 3 280 true); TGoaway 0 1].

Theorem tw_contradiction : exists s ls, trun 3 t0 ev_contra = Some (s, ls) /\ TInv 3 s /\
  evid s 1 = EDone /\ gaways s = [(0, 1, 1)] /\ forall P, ~ Honest P s.
Proof.
  eexists _, _. split; [vm_compute; reflexivity|].
  split; [eapply (tw_inv ev_contra); vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  apply (excluded_done_no_contract _ (mkStrm (0, 1, 3) 1 SDone)); vm_compute; auto.
Qed.

Theorem tw_unproc_needs_contract : exists s ls, trun 3 t0 ev_resets = Some (s, ls) /\
  evid s 1 = EUnproc /\ exists P, Processed P s 1.
Proof.
  eexists _, _. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  eexists. apply (unproc_needs_contract 3); [eapply (tw_inv ev_resets); vm_compute; reflexivity|vm_compute; reflexivity].
Qed.
