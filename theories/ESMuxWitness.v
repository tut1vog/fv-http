(** * ES189: interleaved multiplexed runs, and why independence needs premises

    Concrete runs of [ESMux] with requests and responses as [nat].

    [mx_reverse]: two clients submit on one connection; both streams are
    open at once, and the response to the later submission completes
    first: the completion order is the reverse of the submission order.
    Both deliveries reach the submitting client.

    [mx_generation]: after a connection is closed with a stream still
    open, that stream is reset; the reopened connection reuses stream
    identifier 1 for another submission, and the two streams have
    different keys and different owners.

    [start_start_order], [final_enables_start], [close_disables]: the
    premises of [ESMux.local_commute] are needed -- two starts on one
    connection do not commute (the stream identifiers swap owners), a
    final response can enable a start that the concurrency limit blocked,
    and a close disables a stream-level event. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import INVCore INVJoint ESMux INVMux.
Import ListNotations.

Definition s0 : mst nat := mkM [] [mkSlot 0 false 0] [].

Lemma s0_init : @MInit nat s0.
Proof. split; [reflexivity|split; [reflexivity|]]. intros sl [<-|[]]. reflexivity. Qed.

Definition dels (ls : list (lbl nat nat)) : list (nat * nat * nat * bool) :=
  flat_map (fun l => match ldel l with Some d => [d] | None => [] end) ls.

(** Client 7 submits request 70 (submission 0), client 8 submits 80
    (submission 1); both streams on slot 0, generation 1, identifiers 1
    and 3; an interim response on stream 1, then the final response on
    stream 3 before the final response on stream 1. *)
Definition ev_reverse : list (mev nat nat) :=
  [MSubmit 7 70; MSubmit 8 80; MOpen 0; MStart 0 0; MStart 1 0; MEnd 0 1; MEnd 0 3;
   MResp 0 1 100 false; MResp 0 3 281 true; MResp 0 1 270 true].

Theorem mx_reverse : exists s ls, run 2 s0 ev_reverse = Some (s, ls) /\
  @MReach nat nat 2 s /\ MInv 2 s /\
  dels ls = [(7, 0, 100, false); (8, 1, 281, true); (7, 0, 270, true)] /\
  mstat s 0 = JDone /\ mstat s 1 = JDone /\
  sstat s (0, 1, 1) = Some SDone /\ sstat s (0, 1, 3) = Some SDone /\
  proj (0, 1, 1) ls = [ECreate; EAct AEnd; EAct (AResp false); EAct (AResp true)] /\
  proj (0, 1, 3) ls = [ECreate; EAct AEnd; EAct (AResp true)].
Proof.
  eexists _, _. split; [vm_compute; reflexivity|].
  assert (R0 : @MReach nat nat 2 s0) by (apply RInit; exact s0_init).
  match goal with |- @MReach _ _ _ ?s /\ _ => assert (Rs : @MReach nat nat 2 s) end.
  { eapply (run_reach 2 s0 ev_reverse); [exact R0|vm_compute; reflexivity]. }
  split; [exact Rs|]. split; [exact (minv 2 _ Rs)|]. vm_compute. repeat split.
Qed.

(** Close with stream 1 open, reopen, and start submission 1 on
    identifier 1 again. *)
Definition ev_gen : list (mev nat nat) :=
  [MSubmit 7 70; MSubmit 8 80; MOpen 0; MStart 0 0; MClose 0; MOpen 0; MStart 1 0; MEnd 0 1;
   MResp 0 1 280 true].

Theorem mx_generation : exists s ls, run 2 s0 ev_gen = Some (s, ls) /\ MInv 2 s /\
  sstat s (0, 1, 1) = Some SRst /\ sstat s (0, 2, 1) = Some SDone /\
  mstat s 0 = JTerm /\ mstat s 1 = JDone /\
  dels ls = [(8, 1, 280, true)] /\
  proj (0, 1, 1) ls = [ECreate; EAct ARst].
Proof.
  eexists _, _. split; [vm_compute; reflexivity|].
  split; [|vm_compute; repeat split].
  eapply (minv_run 2 s0 ev_gen); [exact (minv_init 2 s0 s0_init)|vm_compute; reflexivity].
Qed.

(** Independence needs its premises. *)
Definition pre2 : list (mev nat nat) := [MSubmit 7 70; MSubmit 8 80; MOpen 0].

Theorem start_start_order : exists s sa sb la lb,
  run 2 s0 pre2 = Some (s, la) /\
  run 2 s (MStart 0 0 :: MStart 1 0 :: [] : list (mev nat nat)) = Some (sa, lb) /\
  (exists lc, run 2 s (MStart 1 0 :: MStart 0 0 :: [] : list (mev nat nat)) = Some (sb, lc)) /\
  sa <> sb /\ sfind (mstr sa) 0 <> sfind (mstr sb) 0.
Proof.
  do 5 eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [eexists; vm_compute; reflexivity|]. split; vm_compute; discriminate.
Qed.

Theorem final_enables_start : exists s s1 ls,
  run 1 s0 (pre2 ++ [MStart 0 0; MEnd 0 1]) = Some (s, ls) /\
  @mstep nat nat 1 s (MStart 1 0) = None /\
  (exists l, mstep 1 s (MResp 0 1 200 true) = Some (s1, l)) /\
  (exists s2 l, @mstep nat nat 1 s1 (MStart 1 0) = Some (s2, l)).
Proof.
  do 3 eexists. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [eexists; vm_compute; reflexivity|].
  do 2 eexists. vm_compute. reflexivity.
Qed.

Theorem close_disables : exists s s1 l,
  run 2 s0 (pre2 ++ [MStart 0 0; MEnd 0 1]) = Some (s, l) /\
  (exists l1, @mstep nat nat 2 s (MClose 0) = Some (s1, l1)) /\
  (exists s2 l2, mstep 2 s (MResp 0 1 200 true) = Some (s2, l2)) /\
  mstep 2 s1 (MResp 0 1 200 true) = None.
Proof.
  do 3 eexists. split; [vm_compute; reflexivity|].
  split; [eexists; vm_compute; reflexivity|]. split; [do 2 eexists; vm_compute; reflexivity|].
  vm_compute. reflexivity.
Qed.

(** A stream identifier, even with its slot, does not identify a stream:
    in a reachable state two streams share slot and identifier and have
    different owners.  The generation is needed. *)
Theorem sid_not_identity : exists s, @MReach nat nat 2 s /\
  exists t1 t2, In t1 (mstr s) /\ In t2 (mstr s) /\
    kslot (skey t1) = kslot (skey t2) /\ ksid (skey t1) = ksid (skey t2) /\
    kgen (skey t1) <> kgen (skey t2) /\ ssub t1 <> ssub t2.
Proof.
  assert (R0 : @MReach nat nat 2 s0) by (apply RInit; exact s0_init).
  destruct (run 2 s0 ev_gen) as [(s, ls)|] eqn:E; [|vm_compute in E; discriminate].
  exists s. split; [exact (run_reach 2 s0 ev_gen s ls R0 E)|].
  vm_compute in E. injection E as <- _.
  eexists _, _. split; [left; reflexivity|]. split; [right; left; reflexivity|].
  vm_compute. repeat split; discriminate.
Qed.
