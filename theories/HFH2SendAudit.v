(** RFC 9110 §15 and RFC 9113 §§6.9.1–2, 8.1. Distinguish receipt,
    local interpretation and authorization to write on the next hop. *)
From Stdlib Require Import List Arith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RSer HFUri HFGiven
  HFH2Fields HFH2Frames HFH2Message HFH2Examples HFH2ControlSettings
  HFH2StateFlow HFH2Credit HFTranslateQueue.
From FvHttp Require HFStatus HFResponsePolicyStatus.
Import ListNotations String.StringSyntax.

Definition invalid_fields : list field := [(B ":status", B "600")].
Lemma parsed_600 :
  HFH2Message.response base (B "GET") 600 invalid_fields [Head true invalid_fields].
Proof.
  split.
  - valid_section invalid_fields (@nil field).
    exists (B "600"). split; [reflexivity|]. split; [apply matchb_spec; reflexivity|].
    split; [reflexivity|discriminate].
  - split; [lia|]. split; [reflexivity|].
    exists [], true, []. split; [reflexivity|]. split; [constructor|].
    split; [reflexivity|]. split; [unfold trailer_free; intuition lia|].
    intros n [N _]. exfalso. apply N. reflexivity.
Qed.

(** The recommended 5xx interpretation is a local decision. A gateway
    can report Failed and select its own compliant error response. *)
Theorem invalid_received c m n fs es s known :
  HFH2Message.response c m n fs es -> (n < 100 \/ 599 < n) ->
  HFResponsePolicyStatus.handle known n False 500 /\
  ~ HFH2Fields.send c (Response n) fs /\ ~ verified s (Complete n (body es)).
Proof.
  intros _ O. split.
  - unfold HFResponsePolicyStatus.handle, HFStatus.sclass_of.
    destruct (Nat.ltb_spec n 100); [now left|].
    destruct (Nat.ltb_spec n 200), (Nat.ltb_spec n 300),
      (Nat.ltb_spec n 400), (Nat.ltb_spec n 500), (Nat.ltb_spec n 600);
      try lia. now left.
  - split; [intros [_ [_ N]]; lia|].
    intros H. apply verified_final in H. lia.
Qed.

Example interim_then_invalid s known :
  let es := [Head false hints; Head true invalid_fields] in
  HFH2Message.response base (B "GET") 600 invalid_fields es /\
  HFResponsePolicyStatus.handle known 600 False 500 /\
  ~ HFH2Fields.send base (Response 600) invalid_fields /\
  ~ verified s (Complete 600 (body es)).
Proof.
  cbv zeta. assert (H : HFH2Message.response base (B "GET") 600 invalid_fields
    ([Head false hints] ++ [Head true invalid_fields])).
  { apply prepend_info; [exact parsed_600|]. constructor; [|constructor].
    exists 103,hints. split; [reflexivity|]. split; [exact valid_hints|lia]. }
  split; [exact H|]. eapply invalid_received; [exact H|lia].
Qed.

(** The old framing premise really does hold for a copied 600. *)
Definition copied := mkResponse (1,1) 600 [] [(s_content_length,B "0")] [] [].
Example roundtrip_insufficient :
  (forall eof tail, Resp rstrict eof (B "GET") (rser copied ++ tail) copied tail CKeep) /\
  forall s, ~ framed s copied.
Proof.
  split.
  - intros eof tail. apply (resp_exec_sound _ _ 64). reflexivity.
  - intros s [H _]. cbn in H. lia.
Qed.

(** The permissive reading of §6.9.1 treats a zero-length final DATA
    frame as exceptional even under debt. This optional conservative
    sender also observes §6.9.2 literally. After a reduction left a
    negative balance, it waits for positive credit, including at zero.
    The interval covers WINDOW_UPDATEs only, with no intervening DATA
    or SETTINGS changes. *)
Local Open Scope Z_scope.
Definition after_reduction i w v sum pl fin next :=
  grants i w v sum /\
  (credit w (S i) < 0 -> 0 < credit v (S i)) /\
  HFH2StateFlow.sent v (S i) pl fin next.

Theorem wait_positive i w v sum pl fin next :
  credit w (S i) < 0 -> credit w (S i) + sum <= 0 ->
  ~ after_reduction i w v sum pl fin next.
Proof.
  intros D L [G [W _]]. specialize (W D).
  rewrite (balance _ _ _ _ G) in W. lia.
Qed.

Example debt_exception i w :
  credit w (S i) < 0 ->
  HFH2StateFlow.sent w (S i) [] true (debit w (S i) 0) /\
  ~ after_reduction i w w 0 [] true (debit w (S i) 0).
Proof. intros D. split; [apply may_finish_empty|apply wait_positive; lia]. Qed.

Example no_debt_empty i w :
  credit w (S i) = 0 ->
  after_reduction i w w 0 [] true (debit w (S i) 0).
Proof. intros E. split; [constructor|]. split; [lia|apply may_finish_empty]. Qed.
