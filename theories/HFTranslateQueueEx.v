(** Two GETs, one HTTP/1.1 pipeline. The reply on the QUIC request
    stream finishes before the earlier HTTP/2 request. *)
From Stdlib Require Import List ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer SenderRules
  HFUri HFResource HFTargetUri HFH2Fields HFH2Examples
  HFH3Fields HFH3Message HFH3Examples HFTranslateTarget HFTranslateEx HFTranslateQueue.
Import ListNotations String.StringSyntax.

Definition first := Slot (Key H2 0 1) (B "GET").
Definition second := Slot (Key H3 1 0) (B "GET").
Definition done1 := Complete 200 (B "ab").
Definition done2 := Complete 200 (B "xy").
Definition source k v :=
  (k = channel first /\ v = done1) \/ (k = channel second /\ v = done2).
Definition never_local (_ : slot) (_ : response) := False.
Definition queue := run source never_local.
Definition early := [(channel second,done2)].
Definition both := (channel first,done1)::early.
Definition former := mkResponse (1,1) 200 (B "OK")
  [(s_content_length,B "2");(B "Via", B "2 p")] (B "ab") [].
Definition latter := mkResponse (1,1) 200 (B "OK")
  [(s_content_length,B "2");(B "Via", B "3 p")] (B "xy") [].

Theorem same_route :
  routed tls direct first HFH2Examples.get /\ routed tls direct second HFH2Examples.get.
Proof.
  split; split; try reflexivity.
  - exact (proj1 (proj2 direct_route)).
  - exists target. split; [reflexivity|]. split; [|intros _; discriminate]. destruct projection as [A B C D E [a [F G]]].
    constructor; try assumption. exists a. split; [assumption|].
    left. split; [exact G|left; reflexivity].
Qed.

Lemma valid_second : verified second done2.
Proof.
  change (verified second (Complete 200 (concat [B "x";B "y"]))).
  apply (from_three second unextended no_hop 200 answer _ None); [reflexivity|lia| |exact I|now intros _|].
  - split; [exact answer_layout|]. exists (B "200").
    split; [reflexivity|]. split; [apply matchb_spec; reflexivity|].
    split; [reflexivity|]. lia.
  - split; [intros [E _]; discriminate|]. right.
    split; [unfold no_content; intuition (discriminate || lia)|].
    right. exact answer_declared.
Qed.

Lemma ready : queue [first;second] [] [].
Proof.
  apply (bind _ _ [first] [] [] second).
  - apply (bind _ _ [] [] [] first); [constructor| |auto]. split; [unfold HFH2State.in_range; cbn; lia|reflexivity].
  - split; [reflexivity|cbn; lia].
  - intros [E|[]]. discriminate.
Qed.

Example second_arrives : queue [first;second] early [].
Proof.
  apply arrive; [exact ready|now right; left|auto|right; auto|right; exact valid_second].
Qed.
Example wait_first : ~ queue [second] early [(first,former)].
Proof.
  intros H. destruct (sent _ _ _ _ _ H first former (or_introl eq_refl)) as [_ [v [[E|[]] _]]].
  discriminate.
Qed.
Lemma available : queue [first;second] both [].
Proof.
  apply arrive; [exact second_arrives|now left|intros [E|[]]; discriminate|left; auto|right].
  exact (from_two first base 200 _ _ eq_refl ltac:(lia) valid_two).
Qed.

Definition output := [(first,former);(second,latter)].
Theorem in_order : queue [] both output.
Proof.
  apply (release _ _ second [] both [(first,former)] done2).
  - apply (release _ _ first [second] both [] done1).
    + exact available.
    + now left.
    + split; reflexivity.
    + split; [cbn; lia|]. intros eof tail. exact (rser_roundtrip (B "GET") former eof tail ltac:(vm_compute; reflexivity)).
  - now right; left.
  - split; reflexivity.
  - split; [cbn; lia|]. intros eof tail.
    exact (rser_roundtrip (B "GET") latter eof tail ltac:(vm_compute; reflexivity)).
Qed.

Example pipeline eof tail :
  reads eof (rser former ++ rser latter ++ tail) output tail.
Proof.
  pose proof (ordered_read _ _ _ _ _ eof tail in_order) as H.
  change (reads eof ((rser former ++ rser latter ++ []) ++ tail) output tail) in H.
  now rewrite app_nil_r,<-app_assoc in H.
Qed.
