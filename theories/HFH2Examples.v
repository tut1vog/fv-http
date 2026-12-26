(** Positive and negative witnesses at the decoded field interface. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFGiven
  HFH2Fields HFH2Frames HFH2Message.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Definition get : list field :=
  [(B ":method",B "GET");(B ":scheme",B "https");
   (B ":authority",B "a");(B ":path",B "/")].
Definition hints : list field := [(B ":status", B "103")].
Definition ok : list field := [(B ":status", B "200");(B "content-length",B "2")].
Definition etag : list field := [(B "etag", [x22;x61;x22])].

Ltac valid_section ps rs :=
  constructor;
  [ repeat (apply Forall_cons; [split; [reflexivity|left; split; apply matchb_spec; vm_compute; reflexivity]|]);
    constructor
  | repeat (apply Forall_cons; [unfold connection_free, forbidden; cbn; intuition discriminate|]);
    constructor
  | left; reflexivity
  | exists ps,rs; split; [reflexivity|]; split;
    [ repeat (apply Forall_cons; [split; [reflexivity|left; cbn; intuition]|]); constructor
    | split; [repeat constructor|cbn [map fst]; repeat (apply NoDup_cons; [cbn; intuition discriminate|]); constructor] ]
  | ].

Lemma valid_get : valid base (Request (B "GET")) get.
Proof.
  valid_section get (@nil field). split; [reflexivity|]. left.
  split; [discriminate|]. split; [apply matchb_spec; reflexivity|].
  exists (B "https"),(B "/"). split; [reflexivity|]. split; [reflexivity|].
  split; [apply matchb_spec; reflexivity|].
  left. split; [right; reflexivity|]. split; [left; apply matchb_spec; reflexivity|].
  constructor; [apply matchb_spec; reflexivity|constructor].
Qed.

Lemma valid_hints : valid base (Response 103) hints.
Proof.
  valid_section hints (@nil field).
  exists (B "103"). split; [reflexivity|]. split; [apply matchb_spec; reflexivity|].
  split; [reflexivity|discriminate].
Qed.

Lemma valid_ok : valid base (Response 200) ok.
Proof.
  valid_section [(B ":status",B "200")] [(B "content-length",B "2")].
  exists (B "200"). split; [reflexivity|]. split; [apply matchb_spec; reflexivity|].
  split; [reflexivity|discriminate].
Qed.

Lemma valid_etag : valid base ResponseTrailer etag.
Proof. valid_section (@nil field) etag. exact I. Qed.

Definition path := [Head false hints; Head false ok; Chunk false (B "hi"); Head true etag].
Example stream_ok :
  response base (B "GET") 200 ok path /\ body path = B "hi".
Proof.
  split; [|reflexivity].
  split; [exact valid_ok|]. split; [lia|]. split; [reflexivity|].
  exists [Head false hints],false,[Chunk false (B "hi"); Head true etag].
  split; [reflexivity|]. split.
  - constructor; [|constructor]. exists 103,hints. split; [reflexivity|].
    split; [exact valid_hints|lia].
  - split; [apply Nonfinal, LastTrailer, valid_etag|].
    split; [unfold trailer_free; lia|]. change (check_length ok [Chunk false (B "hi");Head true etag]).
    intros n [_ [_ F]]. inversion F; subst. reflexivity.
Qed.

Example complete_get : request base (B "GET") get [Head true get].
Proof.
  split; [exact valid_get|]. exists true,[]. split; [reflexivity|].
  split; [reflexivity|]. intros n [N _]. exfalso. apply N. reflexivity.
Qed.

Example wrong_count :
  ~ response base (B "GET") 200 ok [Head false ok; Chunk true (B "x")].
Proof.
  apply (response_wrong _ _ _ _ _ 2); [reflexivity| |discriminate].
  split; [discriminate|]. split; constructor;
    [apply matchb_spec; reflexivity|constructor|reflexivity|constructor].
Qed.

Example repeated_method :
  ~ valid base (Request (B "GET")) ((B ":method",B "GET") :: get).
Proof. intros V. pose proof (method_required _ _ _ V). discriminate. Qed.

Example late_method :
  ~ valid base (Request (B "GET")) ((B "x",B "a") :: get).
Proof.
  intros V. pose proof (pseudo_first _ _ _ [] (B "x", B "a") get
    (B ":method",B "GET") (order _ _ _ V) eq_refl eq_refl (or_introl eq_refl)).
  discriminate.
Qed.
