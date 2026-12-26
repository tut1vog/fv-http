(** Regression checks for the distinctions drawn in HFIngressReview. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Sound Complete Response SpRun Mono
  HFUri HFContext HFOctets HFServerRead HFSeq HFPersist HFGiven HFH1Detail
  HFProxy HFRequestFields HFIngress HFIngressRun HFIngressDecision HFIngressTotal
  HFIngressDecisionRun HFIngressDecisionEx HFIngressReview.
Import ListNotations String.StringSyntax.

(** The recipient chose to recognize single LF line endings.
    The request line and header terminator have been recognized. *)
Definition missing := B "GET / HTTP/1.1" ++ [LF;LF].
Lemma missing_head : Head lenient_req missing (B "GET",B "/",(1,1)) [] [].
Proof. apply (head_loop_sound _ 8). vm_compute. reflexivity. Qed.
Lemma no_strict rl fs d : ~ Head strict missing rl fs d.
Proof.
  intro H. destruct (head_loop_complete _ _ _ _ _ H 32 ltac:(vm_compute; lia))
    as [gs [E _]]. vm_compute in E. discriminate.
Qed.
Example raw_silent : decision no_limits Should EFin missing (SRefuse None).
Proof.
  apply Incomplete; [discriminate| |apply blank_begun; reflexivity|auto|].
  - intros (q&r&c&H). inversion H. eapply no_strict; eauto.
  - intros [(m&t&n&fs&d&H&_)|[_ N]].
    + exfalso. eapply no_strict; eauto.
    + exfalso. apply N. eexists. eexists. eexists. apply missing_head.
Qed.
Example missing_bad : recognized_bad lenient_req missing.
Proof.
  exists (B "GET"),(B "/"),1,[],[]. split; [apply missing_head|left; reflexivity].
Qed.
Example must_answer declines v :
  checked lenient_req declines no_limits Should EFin missing v ->
  v = SRefuse (Some 400).
Proof. apply priority. exact missing_bad. Qed.

Definition waiting_head := B "GET / HTTP/1.1" ++ [CR;LF].
Example not_yet_missing :
  may_wait waiting_head /\ decision no_limits Should EFin waiting_head (SRefuse None).
Proof.
  assert (W : may_wait waiting_head) by (apply need_more; vm_compute; reflexivity).
  split; [exact W|]. apply Incomplete; [discriminate|exact (proj1 W)|apply blank_begun; reflexivity|auto|].
  intros Bad. exfalso. apply (HFIngressDecisionLegacy.mandatory_impossible _ Bad).
  exists ((B "Host:a") ++ [CR;LF;CR;LF]),
    (mkRequest (B "GET") (B "/") (1,1) [(B "Host",B "a")] [] []),[],false.
  apply (core_sound _ 64). vm_compute. reflexivity.
Qed.
Example owing : due lines message.
Proof.
  exists []. split; [exact post_valid|]. split; [repeat split; reflexivity|].
  intros (d&N&G). change (request_kind (req_fields message)) with KCount in G. cbn [Gives] in G.
  destruct G as [[z E] _]. destruct d; [contradiction|discriminate].
Qed.
Example wait_gap :
  decision no_limits Should EOpen lines SWait /\ ~ silent_wait no_limits Should lines.
Proof. split; [exact waits_for_data|eapply cannot_delay; exact owing]. Qed.
Example act_now by_head :
  immediate Should None false by_head lines message Continue.
Proof. split; [apply interim|intros F; contradict F; reflexivity]. Qed.

Example version_gap :
  ~ decision no_limits Should EOpen (lines ++ B "a") (SRefuse (Some 505)) /\
  checked lenient_req (fun v => v = 1) no_limits Should EOpen
    (lines ++ B "a") (SRefuse (Some 505)).
Proof.
  assert (R : FramedRequest strict (lines ++ B "a") message [] false).
  { apply (core_sound _ 120). vm_compute. reflexivity. }
  split; [eapply no_505_on_strict; exact R|exact (proj1 (strict_choice _ _ _ _ _ _ R))].
Qed.
