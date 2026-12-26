From Stdlib Require Import List Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Exec Sound Complete HFUri HFContext HFServerRead
  HFH1Detail HFIngress HFIngressRun HFIngressDecisionRun HFIngressDecisionEx
  HFRequestPolicyFields HFIngressReview HFIngressChecked HFIngressLines HFIngressExpect
  HFIngressExpectEx HFIngressTransaction.
Import ListNotations String.StringSyntax.

Definition post := Exchange [lines] lines (finish :: received)
  HFIngressDecisionEx.message (Accepted (B "a")) [] false.
Definition identity (_ : list field) (b d : bytes) := b = d.
Definition reject (_ : request) := False.
Definition serve (_ : nat) := False.

Lemma exchange_ok :
  complete identity reject serve no_limits Should None false undecided [] post.
Proof.
  unfold complete. cbn [post before_head recognized_at ticks
    HFIngressTransaction.message remainder treatment must_close].
  split.
  - apply preceding.
    + intros d [H _]. destruct (head_loop_complete _ _ _ _ _ H 3 ltac:(cbn; lia)) as [fs [E _]]. vm_compute in E. discriminate.
    + eapply recognize. exact post_valid.
  - split; [exact successful|]. split; [right; left; reflexivity|].
    split; [intros [E|[E|[E|[E|[]]]]]; discriminate|].
    split; [exists ok,ReadRest,None; left; reflexivity|]. split.
    + right. split; [vm_compute; intuition discriminate|]. split.
      * apply HFIngressChecked.read. apply (core_sound _ 120). vm_compute. reflexivity.
      * intros (c & H). vm_compute in H. intuition discriminate.
    + split; [reflexivity|discriminate].
Qed.

Example close_after_post stays :
  session identity stays reject serve no_limits Should None false undecided
    fresh [post] (State (lines ++ B "a") [(HFIngressDecisionEx.message,Accepted (B "a"))] [] Ended).
Proof.
  change (session identity stays reject serve no_limits Should None false undecided fresh [post] (advance fresh post Ended)).
  econstructor; [apply commit; [reflexivity|exact exchange_ok|left; reflexivity]|constructor].
Qed.

Example no_permission a rest t :
  ~ session identity (fun _ _ => False) reject serve no_limits Should None false
      undecided fresh (post::a::rest) t.
Proof. intros S. exact (proj1 (reuse_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ S)). Qed.
