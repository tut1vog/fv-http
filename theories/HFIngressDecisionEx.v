(** Header timing, end-of-input and refusal witnesses. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Sound Response SpRun Mono
  HFUri HFContext HFOctets HFWaits HFServerRead HFSeq HFPersist HFH1Detail
  HFRequestFields HFIngress HFIngressRun HFIngressDecision HFIngressDecisionLegacy
  HFIngressDecisionRun.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.

Definition lines :=
  B "POST / HTTP/1.1" ++ [CR;LF] ++ B "host:a" ++ [CR;LF] ++
  B "content-length:1" ++ [CR;LF] ++ B "expect:100-continue" ++ [CR;LF;CR;LF].
Definition fields := [(s_host,B "a"); (s_content_length,B "1"); (B "expect",B "100-continue")].
Definition message := mkRequest (B "POST") (B "/") (1,1) fields (B "a") [].

Lemma post_head : Head lenient_req lines (B "POST",B "/",(1,1)) fields [].
Proof. apply (head_loop_sound _ 16). vm_compute. reflexivity. Qed.
Lemma post_valid : header lines message [].
Proof.
  unfold header. split; [exact post_head|]. repeat split; try reflexivity.
  exists false. apply (FR_length _ _ _ 1); try reflexivity; try discriminate.
  - constructor; [apply matchb_spec; reflexivity|constructor].
  - constructor; [reflexivity|constructor].
Qed.
Example interim lv by_head :
  early_action lv None false false by_head lines message Continue.
Proof.
  exists []. split; [apply post_valid|]. split; [discriminate|].
  apply HA_continue; [apply Nat.le_refl|discriminate].
Qed.
Example no_silent_wait lv by_head :
  ~ early_action lv None false false by_head lines message ReadOn.
Proof.
  intro A. apply (owes_action _ _ _ _ _ _ _ A); [repeat split; reflexivity|reflexivity].
Qed.
Lemma no_blank : after_blank lines.
Proof. intros rest E. discriminate. Qed.
Lemma ordinary_post : ordinary lines.
Proof. eapply known_method; [apply post_head|discriminate]. Qed.
Example waits_for_data : decision no_limits Should EOpen lines SWait.
Proof.
  apply (says_iff _ _ _ _ _ ordinary_post no_blank).
  exact (server_says_ok no_limits lenient_req EOpen lines eq_refl eq_refl).
Qed.
Example closed_before_body : decision no_limits Should EFin lines (SRefuse None).
Proof.
  destruct (cannot_wait _ _ _ _ waits_for_data) as [_ [I _]].
  apply Incomplete; [discriminate|exact I|apply blank_begun; reflexivity|auto|].
  intros O. exfalso. apply (read_safe no_limits Should EOpen (lines ++ B "a") message [] false); [apply Read; apply (core_sound _ 120); vm_compute; reflexivity|now apply only_400_more].
Qed.
Example after_data : decision no_limits Should EOpen (lines ++ B "a") (SRead message [] false).
Proof. apply Read. apply (core_sound _ 120). vm_compute. reflexivity. Qed.

Definition omitted := B "GET / HTTP/1.1" ++ [CR;LF;CR;LF].
Lemma omitted_head : Head strict omitted (B "GET",B "/",(1,1)) [] [].
Proof. apply (head_loop_sound _ 4). vm_compute. reflexivity. Qed.
Example mandatory : Only400 omitted.
Proof.
  left. exists (B "GET"),(B "/"),1,[],[]. split; [apply omitted_head|].
  split; [reflexivity|left; reflexivity].
Qed.
Example omitted_refused :
  decision no_limits Should EOpen omitted (SRefuse (Some 400)).
Proof.
  apply says_iff.
  - eapply known_method.
    + apply (Head_mono strict lenient_req (profile_le_strict _)). exact omitted_head.
    + discriminate.
  - intros rest E. discriminate.
  - exact (server_says_ok no_limits lenient_req EOpen omitted eq_refl eq_refl).
Qed.
Example only_400 e a : decision no_limits Should e omitted (SRefuse a) -> a = Some 400.
Proof.
  intro D. destruct (response_priority _ _ _ _ _ mandatory D) as [E|(st&_&_&u&z&_&F&_)].
  - exact E.
  - contradiction.
Qed.
