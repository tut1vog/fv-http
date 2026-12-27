(** A response renderer can add a transport timestamp but must preserve
    HTTP framing, status, persistence and the switch boundary. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Export RefServer.
Import ListNotations.

Record renderer := {
  message : response -> response;
  wire : response -> bytes -> bytes;
  wire_ok : forall m w r k, RspOctets rstrict m w r k ->
    RspOctets rstrict m (wire r w) (message r) k;
  same_close : forall r, says_close (rsp_fields (message r)) = says_close (rsp_fields r);
  same_status : forall r, rsp_status (message r) = rsp_status r;
  same_information : forall r w, rsp_status r < 200 -> message r = r /\ wire r w = w;
  same_lengths : forall r, field_values s_content_length (rsp_fields (message r)) = field_values s_content_length (rsp_fields r) /\
    field_values s_transfer_encoding (rsp_fields (message r)) = field_values s_transfer_encoding (rsp_fields r)
}.
Definition original := Build_renderer (fun r => r) (fun _ w => w) (fun _ _ _ _ H => H)
  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ => conj eq_refl eq_refl)
  (fun _ => conj eq_refl eq_refl).

Lemma rendered_wrote f m up r w k : Wrote m up [r] w false k ->
  Wrote m up [message f r] (wire f r w) false k.
Proof.
  intros W. inversion W; subst.
  - apply W_final; [apply wire_ok; assumption|now rewrite same_status|now rewrite same_status].
  - match goal with T : Wrote _ _ [] _ _ _ |- _ => exfalso; exact (wrote_some _ _ _ _ _ _ T eq_refl) end.
Qed.
Lemma rendered_switch f q r : SwitchOk q [r] -> SwitchOk q [message f r].
Proof.
  intros S. split.
  - intros t [<-|[]]. destruct (same_lengths f r) as [A B]. rewrite A,B.
    apply (proj1 S); now left.
  - cbn [last]. rewrite same_status. intros H.
    rewrite (proj1 (same_information f r [] ltac:(lia))). exact (proj2 S H).
Qed.
Lemma rendered_good f q cl r w k : good q cl r w k ->
  good q cl (message f r) (wire f r w) k.
Proof.
  intros [W C]. split; [now apply rendered_wrote|].
  rewrite same_close. destruct C as [L|[K S]]; [auto|right; split; [exact K|now apply rendered_switch]].
Qed.
