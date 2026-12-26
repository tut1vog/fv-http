(** Nonempty indexed paths and a nonzero pipeline offset. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Response HFUri HFOctets HFDuplex HFDuplexEx HFSeq HFServerConn
  HFClientConn HFConn HFMulti HFMultiEx HFExpectConn HFExpectConnEx HFProxyRunEx
  HFRoles HFInterleave HFInterleaveEx HFRelayFlow HFRelayFlowEx HFPositions.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Definition zeros := fun _ : nat => 0.
Definition example := chain pair_cfg zeros identity_flow.

Lemma one_request a b :
  c_sent (reader b) = [qe2] -> vgroups (writer a) = [] ->
  aligned pair_cfg a b -> copied RequestFlow (s_all (writer a)) (c_out (reader b)) ->
  indexed pair_cfg zeros identity_flow a b.
Proof.
  intros Q V A C. constructor; [exact (buffered_live _ _ _ A)| |].
  - rewrite Q. intros [|[|j]] q x y N X Y; try discriminate.
    assert (Z : forall k n, request_at k 0 n -> n = 0).
    { intros k n (u & t & E & P & <-). inversion P. reflexivity. }
    rewrite (Z _ _ X),(Z _ _ Y). exact C.
  - rewrite V. intros [|i]; discriminate.
Qed.

Lemma empty_state a : vgroups (writer a) = [] -> indexed pair_cfg zeros identity_flow a start.
Proof.
  intros E. constructor.
  - constructor; [intros [|i]; discriminate|rewrite E; intros [|i]; discriminate].
  - intros [|i]; discriminate.
  - rewrite E. intros [|i]; discriminate.
Qed.

Lemma to_front : example front start.
Proof.
  eapply step_down; [|exact parsed_head|apply empty_state; reflexivity].
  eapply step_down; [|exact received|apply empty_state; reflexivity].
  eapply step_down; [|exact (write_head _ qe1 hde1)|apply empty_state; reflexivity].
  eapply step_down; [|exact (queue (down pair_cfg) qe1 hde1 eq_refl eq_refl plane1)|apply empty_state; reflexivity].
  apply empty_chain. repeat split; discriminate.
Qed.

Theorem both_heads : example front back.
Proof.
  eapply step_up; [|exact (write_head _ qe2 hde2)|intros _; reflexivity|].
  - eapply step_up; [exact to_front|exact (queue (up pair_cfg) qe2 hde2 eq_refl eq_refl plane2)|intros _; reflexivity|].
    apply one_request; [reflexivity|reflexivity|apply with_request; reflexivity|].
    intros d H. destruct (available_nil RequestFlow d H).
  - apply one_request; [reflexivity|reflexivity|apply with_request; reflexivity|].
    exact (streamed _ _ _ _ _ request_span head_only (or_introl eq_refl)).
Qed.

Theorem no_first_octet pos : ~ chain pair_cfg pos identity_flow front body_one.
Proof.
  intros R. destruct (every_request _ _ _ _ _ 0 qe2 R eq_refl) as (x & y & X & Y & C).
  assert (Z : forall k n, request_at k 0 n -> n = 0).
  { intros k n (u & t & E & P & <-). inversion P. reflexivity. }
  rewrite (Z _ _ X),(Z _ _ Y) in C.
  apply (proj2 request_waits). eapply up_step; [exact head_only| |apply with_request; reflexivity|].
  - apply client_move. apply J_client.
    + exact (K_write _ uk (B "x") (B "y") (or_introl eq_refl) eq_refl).
    + exists []; reflexivity.
    + apply fin_same.
  - intros f [<-|[]] _. exact C.
Qed.

Example second_request : request_at two_k 1 (length gu).
Proof.
  exists gu,gu. split; [cbn [two_k c_out c_left]; rewrite app_nil_r; reflexivity|].
  split; [|reflexivity]. rewrite <- (app_nil_r gu). eapply X_cons; [|constructor].
  split; [vm_compute; discriminate|]. intros z. exact (H1Ser.ser_roundtrip gq z ltac:(vm_compute; reflexivity)).
Qed.

Example second_response : response_at two_s 1 0 (length ok3).
Proof.
  assert (U : RspOctets rstrict (req_method gq) ok3 ok3_r CKeep).
  { pose proof (resp_exec_sound rstrict false 200 (req_method gq) ok3 ok3_r [] CKeep ltac:(vm_compute; reflexivity)) as O.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) O) as (u0 & E0 & W1). rewrite app_nil_r in E0. subst u0. exact W1. }
  assert (W1 : Wrote (req_method gq) (Server.offers_upgrade gq) [ok3_r] ok3 false CKeep)
    by (apply W_final; [exact U|reflexivity|discriminate]).
  assert (A : Replied (Took gq) [ok3_r] ok3 CKeep) by (exists false; exact W1).
  pose proof (RP_next _ _ _ _ _ _ _ RP_none A) as R.
  replace (length ok3) with (length ok3 + 0) by lia.
  eapply (logged two_s 1 0 CKeep (ok3 ++ ok3) ok3 ok3 [] (Took gq) [ok3_r] 0).
  - exact (RP_next _ _ _ _ _ _ _ R A).
  - reflexivity.
  - rewrite app_nil_r. reflexivity.
  - exact R.
  - reflexivity.
  - reflexivity.
  - exists (req_method gq),(Server.offers_upgrade gq),false,CKeep.
    split; [exact W1|]. split; [reflexivity|constructor].
Qed.
