(** Scope of the service result. No statement about other transaction models. *)
From FvHttp Require Import SKService.

Lemma write_origin p : request p = SetIfV0 -> origin p = 1.
Proof.
  intro R. unfold origin, generated, handle, running, number.
  rewrite (proj1 (resume_slot _ _)), (proj2 (resume_slot _ _)).
  cbn [active dispatch operation]. rewrite R. destruct (writer (start p)); reflexivity.
Qed.

Theorem same_messages_different_contract p q :
  P p = P q -> Q p <> Q q -> origin p = origin q.
Proof.
  intros E D. apply same_interface in E. unfold RPC in E. injection E as R V.
  destruct (request q) eqn:T.
  - exfalso. apply D. rewrite (proj1 (read_contract _ R)), (proj1 (read_contract _ T)).
    reflexivity.
  - rewrite (write_origin _ R), (write_origin _ T). reflexivity.
Qed.
