(** Witnesses for the projections. These examples connect independently
    checked messages, not a deployment's choice of route or credentials. *)
From Stdlib Require Import List Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer
  SenderRules HFUri HFResource HFOrigin HFTargetUri HFGiven HFWebTarget
  HFH2Fields HFH2Frames HFH2Message HFH2Examples
  HFH3Fields HFH3Message HFH3Frames HFH3Examples HFLengthPolicy
  HFTranslateFields HFTranslateContent HFTranslateTarget.
Import ListNotations String.StringSyntax.

Definition target := parse_ref (B "https://a/").
Definition tls := mkIn None true None.
Definition direct := towards_origin (B "GET") target (B "a") [(B "Via",B "2 p")] [].

Lemma projection : projected H2 (B "GET") target HFH2Examples.get.
Proof.
  constructor.
  - apply http_uri_ok_iff. vm_compute. reflexivity.
  - discriminate.
  - reflexivity.
  - exists s_https. split; reflexivity.
  - reflexivity.
  - exists (B "a"). split; reflexivity.
Qed.

Theorem direct_route :
  to_one H2 (B "GET") target HFH2Examples.get ToOrigin direct /\
  from_one tls direct H2 HFH2Examples.get /\
  (forall tail, Req strict (ser direct ++ tail) direct tail false).
Proof.
  split; [apply made_origin; [exact projection|reflexivity|reflexivity]|].
  split; [exists target; split; [reflexivity|split; [exact projection|discriminate]]|].
  intros tail. exact (ser_roundtrip direct tail ltac:(vm_compute; reflexivity)).
Qed.

Example query_preserved :
  path_for (B "GET") (parse_ref (B "https://a?x")) = B "/?x" /\
  path_for s_OPTIONS (parse_ref (B "https://a")) = B "*" /\
  path_for s_OPTIONS (parse_ref (B "https://a/")) = B "/".
Proof. repeat split. Qed.

Example nominated_dropped :
  converted (fun _ => false)
    [(B "X-A",B "one");(B "Connection",B "local");(B "LOCAL",B "1");
     (B "X-A",B "two");(B "Content-Length",B "0")] =
    [(B "x-a",B "one");(B "x-a",B "two")].
Proof. reflexivity. Qed.

Definition parts := [B "a"; B "b"].
Definition two := [Head false ok; Chunk true (B "ab")].
Definition three := Headers answer :: map Data parts.

Lemma valid_two : HFH2Message.response base (B "GET") 200 ok two.
Proof.
  split; [exact valid_ok|]. split; [lia|]. split; [reflexivity|].
  exists [],false,[Chunk true (B "ab")]. split; [reflexivity|].
  split; [constructor|]. split; [constructor|].
  split; [unfold trailer_free; lia|]. change (check_length ok [Chunk true (B "ab")]).
  intros n [_ [_ F]]. inversion F; subst. reflexivity.
Qed.

Theorem to_three :
  accepted unextended no_hop no_extra (Reply (B "GET")) three /\
  concat parts = body two.
Proof.
  split; [|reflexivity]. exists [],answer,parts. left. split.
  - apply (response_series _ []); [constructor|reflexivity].
  - split; [constructor|].
    eapply (h2_reply_as_h3 base (B "GET") 200 answer two).
    + exact valid_two.
    + lia.
    + intros _. right. exists 2. apply same_declaration. exact answer_declared.
    + split; [exact answer_layout|]. exists (B "200").
      split; [reflexivity|]. split; [apply matchb_spec; reflexivity|].
      split; [reflexivity|]. lia.
    + exact I.
    + now intros _.
    + reflexivity.
Qed.

Theorem back_to_two :
  HFH2Message.response base (B "GET") 200 ok (Head false ok :: chunks parts) /\
  body (Head false ok :: chunks parts) = body two.
Proof.
  split; [|reflexivity]. apply h3_reply_as_h2; [lia|exact valid_ok|].
  destruct answer_valid as (st & [_ C] & _ & _ & _ & [T|L]).
  - destruct T as [[E _] _]. discriminate.
  - destruct C as (v & V & _ & D & _). change ([B "200"] = [v]) in V.
    injection V as <-. subst st. exact L.
Qed.

Definition one := mkResponse (1,1) 200 (B "OK")
  [(s_content_length,B "2");(B "Via", B "3 p")] (concat parts) [].

Theorem h1_answer eof tail :
  Resp rstrict eof (B "GET") (rser one ++ tail) one tail CKeep /\
  rsp_body one = body two /\
  HFLengthPolicy.response_length (B "GET") 200 (rsp_fields one) (rsp_body one) 0 True True False.
Proof.
  split; [exact (rser_roundtrip (B "GET") one eof tail ltac:(vm_compute; reflexivity))|].
  split; [reflexivity|]. split; [unfold exclusive; intros; reflexivity|].
  split; [unfold forbidden_length,tunnel_reply; intuition (lia || discriminate)|].
  split; [unfold metadata; intuition (lia || discriminate)|].
  intros _ _. split.
  - right. exists (B "2"). split; [reflexivity|]. split; [apply matchb_spec|]; reflexivity.
  - intros. left. discriminate.
Qed.

Example recovery :
  forward_value [B "2, 02"] [B "2"] (fun n => n <> 2) /\
  length_action [B "2, 02"] Reject.
Proof.
  assert (N : forall k, ~ single [B "2, 02"] k).
  { intros k [v [E [M _]]]. injection E as <-. apply matchb_spec in M. discriminate. }
  split; [|constructor; [discriminate|exact N]].
  apply (repair _ 2).
  - split; [discriminate|]. change (Forall (fun v => decimal v 2) [B "2";B "02"]).
    repeat (apply Forall_cons; [split; [apply matchb_spec|]; reflexivity|]). constructor.
  - exact N.
  - split; [apply matchb_spec|]; reflexivity.
  - auto.
Qed.
