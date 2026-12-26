(** HF-R7. One buffered switching exchange, including every intermediate
    state on both connections. No switch, reply or request is assumed
    to have been observed before the corresponding write. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Response HFContext HFProxy HFOctets HFDuplex
  HFSeq HFServerRead HFServerConn HFClientConn HFConn HFExpectConn HFRoles
  HFInterleave HFRelayFlow HFPositions HFSwitch HFTunnelLink HFSwitchPath.
Import ListNotations.

Definition first_only := fun _ : nat => 0.

Definition whole (d u : plan) : contract := fun f x y =>
  y = [] \/
  match way f with
  | RequestFlow => x = outgoing d /\ y = outgoing u
  | ResponseFlow m => m = req_method (request_of u) /\ x = incoming u /\ y = incoming d
  end.

Lemma zero_req k n : request_at k 0 n -> n = 0.
Proof. intros (x & y & E & T & <-). inversion T. reflexivity. Qed.

Lemma no_reply_text v : HFServerConn.Replies [] [] v CKeep -> v = [].
Proof.
  intros H. inversion H; [reflexivity|].
  match goal with E : _ ++ [_] = [] |- _ => apply app_eq_nil in E; intuition discriminate end.
Qed.

Lemma zero_rsp s n : s_pre s = [] -> response_at s 0 0 n -> n = 0.
Proof.
  intros E A. inversion A as [k u v w t a g m R S V B I J G|k u L H]; subst.
  - change (HFServerConn.Replies [] [] v CKeep) in B.
    rewrite (no_reply_text _ B). destruct G as (m0 & b & d0 & k0 & _ & _ & Z).
    inversion Z. reflexivity.
  - rewrite E in H. inversion H.
Qed.

Section Pair.
Variables (p : link) (d u : plan).
Hypothesis roles_ok : roles p.
Hypothesis route0 : route p 0 = 0.
Hypothesis source0 : origin p 0 0 = Relayed 0 0.
Hypothesis req_rule : forall rr, forward p AtServer AtClient MReq (request_of d, request_of u) rr.
Hypothesis rsp_rule : forward p AtClient AtServer MResp (request_of d, request_of u)
  (response_of u, response_of d).
Hypothesis down_ok : ready (down p) d.
Hypothesis up_ok : ready (up p) u.

Let ix := indexed p first_only (whole d u).
Let run := chain p first_only (whole d u).

Lemma before_up x : vgroups (writer x) = [] -> ix x start.
Proof.
  intros E. constructor.
  - constructor; [intros [|j]; discriminate|rewrite E; intros [|i]; discriminate].
  - intros [|j]; discriminate.
  - rewrite E. intros [|i]; discriminate.
Qed.

Lemma to_origin x y :
  s_log (writer x) = [Took (request_of d)] ->
  c_sent (reader y) = [request_of u] ->
  forall j q, nth_error (c_sent (reader y)) j = Some q -> linked p x j q.
Proof.
  intros L Q. rewrite Q. intros [|[|j]] q E; try discriminate.
  injection E as <-. exists (request_of d). split; [left; rewrite L, route0; reflexivity|exact req_rule].
Qed.

Lemma on_request x y :
  s_all (writer x) = outgoing d -> c_sent (reader y) = [request_of u] ->
  (c_out (reader y) = [] \/ c_out (reader y) = outgoing u) ->
  forall j q n m, nth_error (c_sent (reader y)) j = Some q ->
    request_at (reader x) (route p j) n -> request_at (reader y) j m ->
    checked (whole d u) x y (req_span n m).
Proof.
  intros A Q W. rewrite Q. intros [|[|j]] q n m E X Y; try discriminate.
  rewrite route0 in X. rewrite (zero_req _ _ X),(zero_req _ _ Y).
  change (c_out (reader y) = [] \/ s_all (writer x) = outgoing d /\ c_out (reader y) = outgoing u).
  tauto.
Qed.

Lemma upstream_prefix y :
  c_sent (reader y) = [request_of u] ->
  (c_out (reader y) = [] \/ c_out (reader y) = outgoing u) -> ix (a4 d) y.
Proof.
  intros Q W. constructor.
  - constructor; [apply to_origin; [reflexivity|exact Q]|intros [|i]; discriminate].
  - exact (on_request (a4 d) y eq_refl Q W).
  - intros [|i]; discriminate.
Qed.

Lemma after_up x :
  s_log (writer x) = [Took (request_of d)] -> s_all (writer x) = outgoing d ->
  s_pre (writer x) = [] -> vgroups (writer x) = [[response_of d]] ->
  (s_out (writer x) = [] \/ s_out (writer x) = incoming d) ->
  ix x (a8 u).
Proof.
  intros L A P V W. constructor.
  - apply buffered_live. constructor.
    + apply to_origin; [exact L|reflexivity].
    + rewrite V. intros [|[|i]] g h r G; try discriminate.
      injection G as <-. destruct h as [|[|h]]; intros H; try discriminate.
      injection H as <-. unfold reply. rewrite source0. split; [exact route0|].
      exists (request_of d),(request_of u),(response_of u).
      split; [left; rewrite L; reflexivity|]. split; [reflexivity|]. split; [reflexivity|exact rsp_rule].
  - apply on_request; [exact A|reflexivity|right; reflexivity].
  - rewrite V. intros [|[|i]] g h r j n q y G; try discriminate.
    injection G as <-. destruct h as [|[|h]]; intros H; try discriminate.
    rewrite source0. intros J. injection J as <- <-.

    intros N Y. change (Some (request_of u) = Some q) in N. injection N as <-. rewrite (zero_rsp _ _ P Y).
    split; [discriminate|]. destruct W as [W|W].
    + left. exact W.
    + right. exact (conj eq_refl (conj eq_refl W)).
Qed.

Lemma at_proxy : run (a4 d) start.
Proof.
  eapply step_down; [|exact (m4 _ _ down_ok)|apply before_up; reflexivity].
  eapply step_down; [|exact (m3 (down p) d)|apply before_up; reflexivity].
  eapply step_down; [|exact (m2 (down p) d)|apply before_up; reflexivity].
  eapply step_down; [|exact (m1 _ _ down_ok)|apply before_up; reflexivity].
  exact (empty_chain _ _ _ roles_ok).
Qed.

Lemma from_origin : run (a4 d) (a8 u).
Proof.
  eapply step_up; [|exact (m8 _ _ up_ok)| |apply upstream_prefix; [reflexivity|right; reflexivity]].
  2: { intros _. change (0 = length (incoming u) - length (incoming u)). lia. }
  eapply step_up; [|exact (m7 (up p) u)|intros H; contradiction H; reflexivity|apply upstream_prefix; [reflexivity|right; reflexivity]].
  eapply step_up; [|exact (m6 (up p) u)|intros H; contradiction H; reflexivity|apply upstream_prefix; [reflexivity|right; reflexivity]].
  eapply step_up; [|exact (m5 _ _ up_ok)|intros H; contradiction H; reflexivity|apply upstream_prefix; [reflexivity|right; reflexivity]].
  eapply step_up; [|exact (m4 _ _ up_ok)|intros H; contradiction H; reflexivity|apply upstream_prefix; [reflexivity|right; reflexivity]].
  eapply step_up; [|exact (m3 (up p) u)|intros H; contradiction H; reflexivity|apply upstream_prefix; [reflexivity|right; reflexivity]].
  eapply step_up; [|exact (m2 (up p) u)|intros H; contradiction H; reflexivity|apply upstream_prefix; [reflexivity|right; reflexivity]].
  eapply step_up; [exact at_proxy|exact (m1 _ _ up_ok)|intros H; contradiction H; reflexivity|apply upstream_prefix; [reflexivity|left; reflexivity]].
Qed.

Theorem switched_pair : run (a8 d) (a8 u).
Proof.
  eapply step_down; [|exact (m8 _ _ down_ok)|apply after_up; try reflexivity; right; reflexivity].
  eapply step_down; [|exact (m7 (down p) d)|apply after_up; try reflexivity; right; reflexivity].
  eapply step_down; [|exact (m6 (down p) d)|apply after_up; try reflexivity; right; reflexivity].
  eapply step_down; [exact from_origin|exact (m5 _ _ down_ok)|apply after_up; try reflexivity; left; reflexivity].
Qed.

Theorem complete_pair (compatible : point -> point -> Prop) :
  compatible (a8 d) (a8 u) ->
  joined p first_only (whole d u) compatible (a8 d) (a8 u).
Proof.
  intros C. split; [exact switched_pair|]. split.
  - exists 0,0,0,0,[response_of d],(response_of d),(response_of u).
    repeat split; auto.
  - split; [exact C|]. repeat split.
Qed.
End Pair.
