(** RFC 9113 §8.8 illustrative exchanges. These witnesses are original
    values. They do not require specific chunk boundaries or HPACK choices. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFGiven
  HFH2Fields HFH2Frames HFH2Message HFH2Examples.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Definition post : list field :=
  [(B ":method",B "POST");(B ":scheme",B "https");
   (B ":authority",B "a");(B ":path",B "/")].
Definition empty_reply : list field := [(B ":status",B "204")].
Lemma valid_post : valid base (Request (B "POST")) post.
Proof.
  valid_section post (@nil field). split; [reflexivity|]. left.
  split; [discriminate|]. split; [apply matchb_spec; reflexivity|].
  exists (B "https"),(B "/"). split; [reflexivity|]. split; [reflexivity|].
  split; [apply matchb_spec; reflexivity|].
  left. split; [right; reflexivity|]. split; [left; apply matchb_spec; reflexivity|].
  constructor; [apply matchb_spec; reflexivity|constructor].
Qed.
Lemma valid_empty : valid base (Response 204) empty_reply.
Proof.
  valid_section empty_reply (@nil field).
  exists (B "204"). split; [reflexivity|]. split; [apply matchb_spec; reflexivity|].
  split; [reflexivity|discriminate].
Qed.
Example simple_exchange :
  exchange base [] 1 (B "GET") 204 get empty_reply
    [(1, Fields (Headers true) get)] [(1, Fields (Headers true) empty_reply)].
Proof.
  split; [unfold fresh; simpl; intuition discriminate|].
  split; [exact complete_get|].
  split; [exact valid_empty|]. split; [lia|]. split; [reflexivity|].
  exists [],true,[]. split; [reflexivity|]. split; [constructor|].
  split; [reflexivity|]. split; [unfold trailer_free; simpl; tauto|reflexivity].
Qed.

Definition upload := [Head false post; Chunk false [x61]; Chunk true [x62]].
Example complex_request : request base (B "POST") post upload /\ body upload = [x61;x62].
Proof.
  split; [|reflexivity]. split; [exact valid_post|].
  exists false,[Chunk false [x61];Chunk true [x62]].
  split; [reflexivity|]. split; [apply Nonfinal,LastData|].
  intros n [N _]. exfalso. apply N. reflexivity.
Qed.
Definition download := [Head false ok; Chunk true [x61;x62]].
Example with_body : response base (B "POST") 200 ok download.
Proof.
  split; [exact valid_ok|]. split; [lia|]. split; [reflexivity|].
  exists [],false,[Chunk true [x61;x62]]. split; [reflexivity|].
  split; [constructor|]. split; [apply LastData|].
  split; [unfold trailer_free; lia|]. change (check_length ok [Chunk true [x61;x62]]).
  intros n [_ [_ F]]. inversion F; subst. reflexivity.
Qed.
Example nonfinal_first :
  response base (B "POST") 200 ok (Head false hints :: download).
Proof.
  apply (prepend_info _ _ _ _ _ [Head false hints] with_body).
  constructor; [|constructor]. exists 103,hints. split; [reflexivity|].
  split; [exact valid_hints|lia].
Qed.

(** The end of a field block and the end of its stream are independent. *)
Lemma divided {T : Type} (decode : T -> bytes -> option (T * list field))
    verify t u a b :
  decode t (a ++ b) = Some (u,post) ->
  run decode verify t None
    [First 3 (Headers false) false a; More 3 true b;
     Data 3 false false [x61]; Data 3 true false [x62]]
    [(3,Fields (Headers false) post); (3,Payload false [x61] 1);
     (3,Payload true [x62] 1)] u None.
Proof.
  intros H.
  eapply Consume with (x:=None); [reflexivity|].
  eapply Consume with (x:=Some (3,Fields (Headers false) post)).
  - cbn [step owner opened fragments Nat.eqb block]. rewrite H. reflexivity.
  - eapply Consume with (x:=Some (3,Payload false [x61] 1)); [reflexivity|].
    eapply Consume with (x:=Some (3,Payload true [x62] 1)); [reflexivity|constructor].
Qed.
