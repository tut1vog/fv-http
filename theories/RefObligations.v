From Stdlib Require Import List Bool Arith Lia Strings.String.
From FvHttp Require Import HFStatus HFNegotiated HFRepr HFAccept RefSwitch RefLife.
Import ListNotations.
Local Abbreviation B := list_byte_of_string.

Lemma unsupported_reason q : policy q = Some Unsupported -> content_ok (req_fields q) = false.
Proof.
  unfold policy. destruct (destination q); try discriminate.
  all: repeat match goal with |- context [if ?b then _ else _] => destruct b eqn:?; try discriminate end.
  all: try (destruct (evaluate q); discriminate).
  intros _. now apply negb_true_iff.
Qed.

Theorem coding_refusal q cl : policy q = Some Unsupported ->
  Refuses415 Should accepts_encoding (fun _ => true) False q UnsupportedCoding
    (to_resp (problem_reply (req_method q) cl Unsupported)).
Proof.
  intros P. constructor; [reflexivity|exact (refused_encoding q (unsupported_reason q P))|
    intros X; contradiction|destruct cl; discriminate|].
  intros l c o E W.
  assert (L : l = [(s_identity,1000)]) by (destruct cl; vm_compute in E; injection E as <-; reflexivity).
  subst l. unfold CodingWeight,is_identity in W.
  change (o <> Some 0 <-> bytes_eqb (ckey c) s_identity = true).
  assert (Q : names_it ckey c s_identity = bytes_eqb (ckey c) s_identity).
  { unfold names_it. change (bytes_eqb s_identity star) with false.
    change (ckey s_identity) with s_identity. cbn [orb].
    apply eq_true_iff_eq. rewrite !bytes_eqb_eq. split; auto. }
  unfold mentioned in W. cbn [existsb fst] in W. rewrite Q,orb_false_r in W.
  rewrite andb_negb_r in W. destruct W as (w & -> & W).
  apply rated_iff in W. unfold ratings in W. cbn [existsb map filter fst snd] in W.
  unfold topb in W. cbn [forallb fst] in W. change (over_star s_identity s_identity) with false in W.
  rewrite Q in W. destruct (bytes_eqb (ckey c) s_identity); cbn in W;
    destruct W as [<-|[]]; split; intros X; try reflexivity; try discriminate; contradiction.
Qed.

Definition upload_limits q := mkFacts KOrigin true [B "GET";s_HEAD;B "POST"]
  (fun why => why = STooLarge /\ req_target q = B "/early" /\ req_method q = B "POST") false false.

Theorem early_explanation x : early_reply x = Some (early413,true) ->
  exists q, preview x = Some q /\ HeadOf x q /\ ErrorOk Should (upload_limits q) q (to_resp early413).
Proof.
  unfold early_reply. destruct (preview x) as [q|] eqn:E; [|discriminate].
  destruct (connect_payload q); [discriminate|].
  destruct (_ && _) eqn:K; [|destruct (expects_continue q); discriminate].
  intros _. apply andb_true_iff in K as [A M]. apply bytes_eqb_eq in A,M.
  exists q. split; [reflexivity|]. split; [exact (proj1 (preview_sound _ _ E))|].
  split; [change (400 <= 413 < 600); lia|]. split; [exact (conj eq_refl (conj A M))|].
  split; [|discriminate]. unfold ErrorFields. split.
  - intros n H. change (In (413,n) required_table) in H.
    cbn [required_table In] in H. intuition discriminate.
  - repeat split; discriminate.
Qed.

Theorem payload_stops q z cl : connect_payload q = true ->
  exists r w, dispatch q z (connection_close q cl) = Send (Some q) r w Stop /\
    says_close (rsp_fields r) = true /\ 400 <= rsp_status r.
Proof.
  intros C. unfold connection_close, dispatch,reply,policy. rewrite C.
  destruct (destination q); repeat match goal with |- context [if ?b then Some _ else _] =>
    destruct b end.
  all: try destruct (Nat.eqb _ 421); try destruct (HFMethod.is_standard_method _).
  all: eexists; eexists; split; [reflexivity|]; split; [reflexivity|].
  all: cbn [problem_reply rsp_status code]; lia.
Qed.

Definition honours q :=
  (req_method q = s_CONNECT -> initial_record q = []) /\
  (req_method q = s_HEAD -> initial_record q = []) /\
  (req_method q = B "GET" -> initial_record q = B "REF") /\
  (req_method q = B "POST" -> initial_record q = echo_body q).
Definition ref_proto := HFSwitch.mkProto (fun _ => False) (fun _ => False)
  (fun _ => False) honours (fun _ _ => False).

Theorem service_open f e x p w z : drive_with f e x p = Push w (Handoff z) ->
  exists q r v, server e x = Send (Some q) r v (Switched z) /\
    opening e x = initial_record q /\ HFSwitch.p_honor ref_proto q.
Proof.
  unfold drive_with,opening. destruct (server e x) as [| |[q|] r v n]; try discriminate.
  - intros D. exact (False_rect _ (wait_no_handoff _ _ _ _ _ D)).
  - destruct (owes_100 q p); [discriminate|]. destruct n,p; try discriminate. intros [= <- <-]. exists q,r,v.
    split; [reflexivity|]. split; [reflexivity|]. change (honours q).
    unfold honours,initial_record,echo_body. repeat split; intros M; rewrite M; reflexivity.
Qed.
