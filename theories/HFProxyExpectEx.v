(** An actual POST forwarded while both bodies remain unsent. *)
From Stdlib Require Import List Arith.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Sound Response RRole HFContext HFUri
  HFPersist HFOctets HFServerRead HFClientRead HFSeq HFServerConn HFClientConn HFConn
  HFMultiEx HFExpect HFExpectConn HFExpectConnEx HFProxyRunEx HFRoles HFInterleave
  HFInterleaveEx HFRelayFlow HFRelayFlowEx HFPositions HFPositionsEx HFProxyExpect.
Import ListNotations.

Lemma proxy_due : due pair_cfg front qe1.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - repeat split; vm_compute; reflexivity.
  - exists []. apply (head_loop_sound _ 100). vm_compute. reflexivity.
Qed.

Definition no_local : basis := fun _ _ _ _ => False.

Theorem handled_pair :
  handled pair_cfg zeros identity_flow no_local False front start front back qe1.
Proof.
  split; [exact to_front|]. split; [exact proxy_due|]. split.
  - eapply up_step; [|exact (write_head _ qe2 hde2)|intros _; reflexivity|].
    + eapply up_step; [apply here|exact (queue (up pair_cfg) qe2 hde2 eq_refl eq_refl plane2)|intros _; reflexivity|].
      apply one_request; [reflexivity|reflexivity|apply with_request; reflexivity|].
      intros d H. destruct (available_nil RequestFlow d H).
    + exact (at_state _ _ _ _ _ both_heads).
  - right. exists 0,qe2,0,hde2,[].
    split; [reflexivity|]. split; [reflexivity|]. split.
    + exists [],(hde2 ++ req_body qe2). split; [reflexivity|].
      split; [constructor|reflexivity].
    + split; [apply Nat.lt_0_succ|]. split; [reflexivity|].
      split; [discriminate|]. apply (head_loop_sound _ 100). vm_compute. reflexivity.
Qed.

Example queued_only_fails :
  ~ handled pair_cfg zeros identity_flow no_local False front start front
      (Pt (queued qe2 hde2) sfresh []) qe1.
Proof.
  intros H. pose proof (transmitted _ _ _ _ _ _ _ _ _ _ H (fun F => proj1 F)) as L.
  exact (Nat.lt_irrefl 0 L).
Qed.
