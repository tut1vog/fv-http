From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Response Server HFContext
  HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq
  HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFIngress HFIngressRun
  HFIngressDecisionRun HFIngressReuse.
Import ListNotations.

Definition yes (_ : nat) (_ : request) (_ : handling) (_ : response) := True.
Example second : permit cl2 origin2 two_k two_s 1 yes gq (Accepted []) ok3_r.
Proof.
  destruct two_done as (Y&F&O). unfold permit.
  split; [exact Y|]. split; [exact F|].
  do 6 (split; [vm_compute; auto|]).
  split; [exists [ok3_r]; now split|].
  split; [intros E; discriminate|].
  split; [apply persists_iff; split; [reflexivity|right; now left]|].
  split; [intros [N _]; apply N; reflexivity|].
  split; [split; [reflexivity|split; [reflexivity|right; intros [N _]; apply N; reflexivity]]|exact I].
Qed.

Example wrong_reply r : r <> ok3_r ->
  ~ permit cl2 origin2 two_k two_s 1 yes gq (Accepted []) r.
Proof.
  intros N (_&_&_&_&_&_&_&_&(ws&E&L)&_). injection E as <-. now apply N.
Qed.
Example veto :
  ~ bound cl2 origin2 two_k two_s 1 (fun i _ _ _ => i = 0) gq (Accepted []).
Proof. intros (r&_&_&_&_&_&_&_&_&_&_&_&_&_&H). discriminate. Qed.

Example outstanding c d k s i policy q how :
  c_owner k <= i -> ~ bound c d k s i policy q how.
Proof. intros L (r&_&_&D&_). lia. Qed.

Example both_choices :
  exists a x rest, s_all two_s = a ++ x /\ Texts [gq] a /\
    forall m, m = Open \/ m = Ended ->
    move (fun _ b data => data = b) (bound cl2 origin2 two_k two_s 1 yes)
      false (fun _ => False) (fun _ _ => False) no_limits Should (fun _ _ => False)
      (State (s_all two_s) [(gq, Accepted [])] x Open) (Process gq (Accepted []))
      (State (s_all two_s) [(gq, Accepted []); (gq, Accepted [])] rest m).
Proof.
  exact (proj2 (cursor cl2 origin2 two_k two_s 1 yes (fun _ b data => data = b)
    (fun _ => False) (fun _ _ => False) (fun _ _ => False)
    [(gq,Accepted [])] gq (Accepted []) ok3_r eq_refl second
    (conj eq_refl (fun _ => eq_refl)))).
Qed.

Example either_close c d k s i policy q how r :
  says_close (req_fields q) = true \/ says_close (rsp_fields r) = true ->
  ~ permit c d k s i policy q how r.
Proof.
  intros H P. destruct (no_close _ _ _ _ _ _ _ _ _ P). destruct H; congruence.
Qed.
