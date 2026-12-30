(** Bind a decision at the first generated response HEADERS to the
    decoded H2 prefix at the server, before any response octets leave. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFGiven
 HFH2Fields HFH2Frames HFH2Message HFH2Examples HFH2Push HFH2Control
 HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Ends HFXH2Wire HFXH2Msg
 HFXH2Ex HFYLocal HFYHead.
Import ListNotations String.StringSyntax.

Definition seen t i := events_of (kept_units Server i t).
Definition decision (p : policy2) env i t k := p env i (seen (firstn k t) i).
Definition issued (p : policy2) env i t k d :=
  (exists s, WRun lim top t s) /\
  (exists n f size fin, nth_error t k = Some (WSay Server n f size
    (Some (i,Msg (Fields (HFH2Frames.Headers fin) (fields d)))))) /\
  d = decision p env i t k.
Theorem suffix2 p env i t k d u l e :
  issued p env i t k d -> issued p env i u l e ->
  seen (firstn k t) i = seen (firstn l u) i -> d = e.
Proof. intros [_ [_ ->]] [_ [_ ->]] H. unfold decision. now rewrite H. Qed.
Theorem frozen2 p env i t k d :
  issued p env i t k d ->
  independent (code2 p env i) (seen (firstn k t) i) (status d).
Proof. intros [_ [_ ->]]. apply independent2. Qed.

Definition h200 := [(B ":status", B "200")].
Definition admit2 (src : origin) : policy2 := fun _ i es =>
  match es with
  | Head _ _ :: _ => Choose src 200 h200 [B "no"] (ApplyTo i)
  | _ => Choose (Connection Overload) 503 [(B ":status",B "503")] [] Reject
  end.
Definition reply2 src := Choose src 200 h200 [B "no"] (ApplyTo 1).
Definition answer2 := [Head false h200;Chunk true (B "no")].
Definition before := pass_ Client magic_len (head_ 1 4 (post_ ++ auth (B "a"))).
Definition late x := HFXH2Ex.early ++ out_ Client 0 (data_ 1 1 [x]).
Lemma reached2 src x :
  issued (admit2 src) env1 1 (told (late x)) 4 (reply2 src) /\
  firstn 4 (told (late x)) = told before /\
  Generated (told (late x)) Server 1 0 (said_units Server 1 (told (late x))) /\
  Delivered (told (late x)) Client 1 0 (kept_units Client 1 (told (late x))) /\
  events_of (said_units Server 1 (told (late x))) = answer2 /\
  events_of (kept_units Client 1 (told (late x))) = answer2 /\
  body answer2 = concat (pieces (reply2 src)).
Proof.
  split.
  - split; [eexists; apply told_runs; vm_compute; reflexivity|].
    split; [exists 0; eexists; exists None,false; vm_compute; reflexivity|vm_compute; reflexivity].
  - split; [vm_compute; reflexivity|]. split; [split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]|].
    split; [split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]|]. vm_compute; repeat split.
Qed.
Lemma answer2_valid : response base (B "POST") 200 h200 answer2.
Proof.
  split.
  - valid_section h200 (@nil field). exists (B "200").
    split; [reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [reflexivity|discriminate].
  - split; [lia|]. split; [reflexivity|]. exists [],false,[Chunk true (B "no")].
    split; [reflexivity|]. split; [constructor|]. split; [apply LastData|].
    split; [unfold trailer_free; lia|]. intros n [N _]. exfalso. apply N. reflexivity.
Qed.

Theorem early2 src x :
  HFH2Message.early base (B "POST") 200 h200
    (events_of (kept_units Client 1 (told (late x))))
    (code2 (admit2 src) env1 1) (seen (firstn 4 (told (late x))) 1)
    RstNoError false False.
Proof.
  destruct (reached2 src x) as (I & _ & _ & _ & _ & R & _).
  rewrite R. split; [exact answer2_valid|]. split; [exact (frozen2 _ _ _ _ _ _ I)|].
  intros _ H. discriminate.
Qed.

Theorem continued2 :
  firstn (length (told HFXH2Ex.early)) (told (late x61)) = told HFXH2Ex.early /\
  firstn (length (told HFXH2Ex.early)) (told (late x62)) = told HFXH2Ex.early /\
  body (events_of (said_units Client 1 (told (late x61)))) = [x61] /\
  body (events_of (said_units Client 1 (told (late x62)))) = [x62] /\
  decision (admit2 (ForRequest 1)) env1 1 (told (late x61)) 4 =
  decision (admit2 (ForRequest 1)) env1 1 (told (late x62)) 4 /\
  decision (admit2 (ForRequest 1)) env1 1 (told (late x61)) 3 <>
  decision (admit2 (ForRequest 1)) env1 1 (told (late x61)) 4.
Proof. vm_compute. repeat split; discriminate. Qed.
Theorem different2 x :
  issued (admit2 (ForRequest 1)) env1 1 (told (late x)) 4 (reply2 (ForRequest 1)) /\
  issued (admit2 (Connection Shutdown)) env1 1 (told (late x)) 4 (reply2 (Connection Shutdown)) /\
  source (reply2 (ForRequest 1)) <> source (reply2 (Connection Shutdown)).
Proof. split; [apply reached2|]. split; [apply reached2|discriminate]. Qed.

Theorem issued_stable p env i t k d u s :
  issued p env i t k d -> WRun lim top (t ++ u) s ->
  issued p env i (t ++ u) k d.
Proof.
  intros (_ & (n & f & size & fin & E) & D) R.
  assert (K : k < length t) by (apply nth_error_Some; congruence).
  split; [eauto|]. split.
  - exists n,f,size,fin. now rewrite nth_error_app1.
  - unfold decision. rewrite firstn_app. replace (k - length t) with 0 by lia.
    rewrite app_nil_r. exact D.
Qed.

Lemma post_valid : valid base (Request (B "POST")) (ask_ (B "POST")).
Proof.
  valid_section (ask_ (B "POST")) (@nil field). split; [reflexivity|]. left.
  split; [discriminate|]. split; [apply matchb_spec; reflexivity|].
  exists (B "http"),(B "/"). split; [reflexivity|]. split; [reflexivity|].
  split; [apply matchb_spec; reflexivity|].
  left. split; [left; reflexivity|]. split; [left; apply matchb_spec; reflexivity|].
  constructor; [apply matchb_spec; reflexivity|constructor].
Qed.

Theorem wire2 x :
  seen (firstn 4 (told (late x))) 1 = [Head false (ask_ (B "POST"))] /\
  request base (B "POST") (ask_ (B "POST"))
    (events_of (said_units Client 1 (told (late x)))) /\
  flat_map (span Server (said_ Server (told (late x))))
    (said_units Server 1 (told (late x))) = [(19,2)].
Proof.
  split; [vm_compute; reflexivity|]. split; [|vm_compute; reflexivity].
  split; [exact post_valid|]. exists false,[Chunk true [x]].
  split; [vm_compute; reflexivity|]. split; [apply LastData|].
  intros n [N _]. exfalso. apply N. reflexivity.
Qed.
