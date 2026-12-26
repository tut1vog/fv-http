(** Concrete prefix checks using the original ingress and proxy fixtures. *)
From Stdlib Require Import List Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Sound Response SpRun
  HFUri HFContext HFOctets HFServerRead HFGiven HFH1Detail HFProxy HFRequestFields
  HFRequestPolicyFields HFExpectEx HFProxyRunEx HFIngressRun HFIngressDecisionRun
  HFIngressDecisionEx HFIngressReview HFIngressReviewEx HFIngressExpect.
Import ListNotations String.StringSyntax.

Definition undecided (_ : request) (_ : resp) := False.
Definition origin := history Should None false undecided lines message.
Definition done := settled Should None false undecided lines message.
Definition received := [Processed; Receive (B "a"); Local100].
Definition ok := mkResp 200 [] [].
Definition finish := SendFinal ok ReadRest None.

Lemma complete_post : full (lines ++ B "a") message.
Proof. exists [],false. apply (core_sound _ 120). vm_compute. reflexivity. Qed.

Lemma sent : origin [Local100].
Proof.
  apply more; [eapply start; exact post_valid|].
  split; [auto|]. split; [intros (r&i&n&[])|].
  split; [intros [[]|(u&v&[])]|split; [apply interim|constructor]].
Qed.

Example wait_after : origin [AwaitContent; Local100] /\ ~ origin [AwaitContent].
Proof.
  split.
  - apply more; [exact sent|]. split; [intros [E|[]]; discriminate|].
    right. intros _. left. now left.
  - intro H. pose proof (content_boundary _ _ _ _ _ _ [] [] _ H (or_introl eq_refl)) as P.
    destruct (origin_boundary _ _ _ owing P) as [(r&i&n&[])|[[]|(u&v&[])]].
Qed.

Example no_repeat : ~ origin [Local100; Local100].
Proof.
  intro H. destruct (no_resend _ _ _ _ _ _ [] [Local100] H) as [N _].
  apply N. left. now left.
Qed.

Lemma processed : origin received.
Proof.
  apply more.
  - apply more; [exact sent|]. split; [intros [E|[]]; discriminate|].
    right. intros _. left. now left.
  - split; [intros [E|[E|[]]]; discriminate|].
    split; [right; intros _; left; right; now left|].
    split; [intros [E|[E|[]]]; discriminate|exact complete_post].
Qed.

Example needs_final : ~ done received /\ done (Interrupted :: received).
Proof.
  split.
  - intro H. destruct (final_required _ _ _ _ _ _ _ H
      (or_introl (or_intror (or_intror (or_introl eq_refl)))) (or_introl eq_refl)
      ltac:(intros [E|[E|[E|[]]]]; discriminate)) as (r&i&n&[E|[E|[E|[]]]]); discriminate.
  - apply can_interrupt; [exact processed|intros [E|[E|[E|[]]]]; discriminate].
Qed.

Example successful : done (finish :: received).
Proof.
  assert (A : answered (finish :: received)) by (exists ok,ReadRest,None; now left).
  split; [|right; split; [now left|auto]].
  apply more; [exact processed|].
  split; [intros [E|[E|[E|[]]]]; discriminate|].
  split; [intros (r&i&n&[E|[E|[E|[]]]]); discriminate|].
  split; [unfold ok; cbn; lia|]. split; [discriminate|].
  split; [left; right; intros _; left; right; right; now left|].
  intros _ N. contradiction (N complete_post).
Qed.

Example body_with_head : paid None (lines ++ B "a") message [].
Proof.
  apply (content_arrived _ _ (B "a")).
  - split; [apply (head_loop_sound _ 16); vm_compute; reflexivity|exact (proj2 post_valid)].
  - exists (B "a"). split; [discriminate|].
    change (request_kind (req_fields message)) with KCount.
    split; [exists []; reflexivity|]. exists 1. split; [|reflexivity].
    split; [discriminate|]. split.
    + constructor; [apply matchb_spec; reflexivity|constructor].
    + constructor; [reflexivity|constructor].
Qed.

Definition via old := history Should (Some px0) old undecided hde1 qe1.
Definition upstream := SendHead qe2 hde2.
Definition relay := Relay100 r100 c100v.

Lemma proxy_valid : header hde1 qe1 [].
Proof.
  split; [apply (head_loop_sound _ 16); vm_compute; reflexivity|].
  repeat split; try reflexivity. exists false.
  apply (FR_length _ _ _ 2); try reflexivity; try discriminate.
  - constructor; [apply matchb_spec; reflexivity|constructor].
  - constructor; [reflexivity|constructor].
Qed.

Lemma head_sent old h : via old h -> ~ In Interrupted h ->
  ~ answered h -> ~ sent_head h -> via old (upstream :: h).
Proof.
  intros H N A S. apply more; [exact H|].
  split; [exact N|]. split; [exact A|]. split; [exact S|].
  split; [exists px0; split; [reflexivity|exact fwd_ee]|].
  apply (head_loop_sound _ 16). vm_compute. reflexivity.
Qed.

Example upstream_continue : via false [relay; upstream] /\ ~ via false [relay].
Proof.
  split.
  - apply more.
    + apply head_sent; [eapply start; exact proxy_valid|auto|intros (r&i&n&[])|intros (p&w&[])].
    + split; [intros [E|[]]; discriminate|].
      split; [intros (r&i&n&[E|[]]); discriminate|].
      split; [exists qe2,hde2; now left|]. split; [reflexivity|].
      split; [reflexivity|exists px0; split; [reflexivity|exact fwd100]].
  - intro H. destruct (relay_source _ _ _ _ _ _ [] [] r100 c100v H) as [(p&w&[]) _].
Qed.

Example proxy_local : via true [upstream; Local100] /\ ~ via true [AwaitContent; Local100].
Proof.
  split.
  - apply head_sent; [|intros [E|[]]; discriminate|intros (r&i&n&[E|[]]); discriminate|
      intros (p&w&[E|[]]); discriminate].
    apply more; [eapply start; exact proxy_valid|].
    split; [auto|]. split; [intros (r&i&n&[])|].
    split; [intros [[]|(u&v&[])]|].
    split; [|constructor]. exists []. split; [exact proxy_valid|]. split; [discriminate|].
    apply HA_continue; [reflexivity|auto].
  - intro H. pose proof (content_boundary _ _ _ _ _ _ [] [Local100] _ H (or_introl eq_refl)) as P.
    destruct (proxy_boundary _ _ _ _ owed_e P) as [(r&i&n&[E|[]])|(p&w&[E|[]])]; discriminate.
Qed.

Definition reject := mkResp 417 [] [].
Definition refusal := SendFinal reject Close (Some Close).

Example immediate_final who :
  settled Should who false (fun _ r => r = reject) lines message [refusal] /\
  ~ history Should who false undecided lines message [refusal].
Proof.
  split.
  - assert (A : answered [refusal]) by (exists reject,Close,(Some Close); now left).
    split; [|right; split; [now left|auto]].
    apply more; [eapply start; exact post_valid|].
    split; [auto|]. split; [intros (r&i&n&[])|].
    split; [unfold reject; cbn; lia|]. split; [discriminate|].
    split; [right; split; [reflexivity|split; [unfold reject; cbn; lia|discriminate]]|auto].
    now intros _ _.
  - intro H. destruct (final_once _ _ _ _ _ _ [] [] reject Close (Some Close) H) as [_ [B _]].
    enough (N : ~ paid who lines message []) by exact (proj1 (B N)).
    intros [(r&i&n&[])|P]. destruct who.
    + destruct owing as (d&_&O&_). destruct (P O) as (up&w&[]).
    + destruct (P owing) as [[]|(u&v&[])].
Qed.
