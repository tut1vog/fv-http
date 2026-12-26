(** RFC 9113 §9.2.3 and RFC 8470. For a complete outbound HTTP/2
    frame sequence TLS supplies the exact length of the early prefix
    intersected with this sequence. Preface bytes are excluded. The
    cut can be inside a frame. Decode all streams in compression order. *)
From Stdlib Require Import List Bool ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec HFUri HFMethod HFH2Frames HFH2Envelope
  HFH2Fields HFH2Message HFHpack HFH2DetailWire HFH2Examples.
From FvHttp Require HFH2EnvelopeTLS HFH2ControlSettings HFH3SessionEarly.
Import ListNotations String.StringSyntax.
Module E := HFH3SessionEarly.

Definition belongs i f :=
  match f with
  | First j (Headers _) _ _ | More j _ _ | Data j _ _ _ => Nat.eqb i j
  | _ => false end.
Definition tag cut := if Nat.eqb cut 0 then E.OneRTT else E.ZeroRTT.

Inductive annotated i limit : nat -> bytes -> list frame -> list E.level -> Prop :=
| Empty : annotated i limit 0 [] [] []
| Frame cut w h pl tail f fs levels :
    cut <= length w ->
    extract limit w = Packet h pl tail -> to_block true h pl = inr f ->
    annotated i limit (cut - (length w - length tail)) tail fs levels ->
    annotated i limit cut w (f::fs) (if belongs i f then tag cut::levels else levels).

Theorem forget i limit cut w fs levels :
  annotated i limit cut w fs levels -> envelope true limit w fs.
Proof. induction 1; [constructor|econstructor; eauto]. Qed.
Theorem after_handshake i limit cut w fs levels :
  annotated i limit cut w fs levels -> cut = 0 -> ~E.early levels.
Proof.
  induction 1 as [|n w h pl tail f fs ls B X T R IH]; intros Z.
  - intros [].
  - subst n. specialize (IH eq_refl). destruct (belongs i f); [|exact IH].
    intros [K|K]; [discriminate|contradiction].
Qed.

Definition carried p c i limit cut w d u m fs levels :=
  exists frames events,
    annotated i limit cut w frames levels /\
    run (HFHpack.decode p) true d None frames events u None /\
    HFH2Message.request c m fs (project i events).
Theorem decoded p c i limit cut w d u m fs levels :
  carried p c i limit cut w d u m fs levels ->
  exists es, decoded_wire (HFHpack.decode p) true limit d w es u /\
    HFH2Message.request c m fs (project i es).
Proof.
  intros (ff&es&A&R&Q). exists es. split; [exists ff; split; [eapply forget; eauto|exact R]|exact Q].
Qed.

(** A user agent acts on per-request information. A relay instead
    needs previous-hop evidence or knowledge of safe replay. *)
Definition direct reg m levels (extra : Prop) :=
  E.permitted (c_safe (classify reg m) = true) extra levels.
Definition relay incoming previous outgoing levels
    (safe_retry complete possible_replay already_forwarded : Prop) :=
  E.intermediary_early (E.early previous \/ E.marked incoming) safe_retry levels /\
  E.forward incoming outgoing (In E.flag (conn_options outgoing))
    complete possible_replay already_forwarded.
Definition send p c i limit cut w d u m fs levels settings (admission : list field -> bytes -> list E.level -> Prop) :=
  carried p c i limit cut w d u m fs levels /\
  (E.early levels -> HFH2EnvelopeTLS.early_request (admission fs m levels) settings).

Theorem user_agent reg extra p c i limit cut w d u m fs levels settings :
  send p c i limit cut w d u m fs levels settings (fun _ verb pieces => direct reg verb pieces extra) ->
  E.early levels -> settings = HFH2ControlSettings.defaults /\
    (c_safe (classify reg m) = true \/ extra).
Proof. intros [_ S] H. destruct (S H) as [A D]. split; [exact D|exact (A H)]. Qed.
Theorem no_unknown reg m levels :
  is_standard_method m = false -> reg m = None -> E.early levels ->
  ~direct reg m levels False.
Proof.
  intros M R H D. destruct (D H) as [S|N]; [unfold classify in S; rewrite M,R in S; discriminate|exact N].
Qed.

Theorem relay_marker incoming previous outgoing levels safe complete replay prior :
  relay incoming previous outgoing levels safe complete replay prior ->
  E.marked incoming -> field_values E.flag outgoing = [B "1"].
Proof. intros [_ F]. eapply E.mark_preserved; exact F. Qed.

Inductive outcome := RejectedTLS | AcceptedHTTP (status : nat).
Definition agent_result levels result (new_connection abandoned resend auto why : Prop) next :=
  match result with
  | RejectedTLS => E.restart True new_connection abandoned resend levels
  | AcceptedHTTP 425 => E.retry_425 levels resend auto why next
  | _ => True end.
Theorem retry levels new_conn abandon resend auto why next :
  E.early levels ->
  agent_result levels (AcceptedHTTP 425) new_conn abandon resend auto why next ->
  resend /\ ~E.early next.
Proof. intros H R. exact (E.must_retry _ _ _ _ _ H R). Qed.
Theorem rejected levels new_conn abandon resend auto why next :
  E.early levels ->
  agent_result levels RejectedTLS new_conn abandon resend auto why next ->
  new_conn /\ (abandon \/ resend).
Proof. intros H R. exact (R I H). Qed.

Example first_byte :
  send arbitrary base 1 16384%Z 1 req_bytes initial initial (B "GET") get
    [E.ZeroRTT] HFH2ControlSettings.defaults
    (fun _ m levels => direct (fun _ => None) m levels False).
Proof.
  split.
  - exists [First 1 (Headers true) true request_block], req_events. split.
    + eapply (Frame 1 16384%Z 1 req_bytes _ request_block [] (First 1 (Headers true) true request_block) [] []);
        [cbn; lia|reflexivity|reflexivity|constructor].
    + split; [|exact complete_get].
      eapply Consume with (x:=Some (1,Fields (Headers true) get))
        (t':=initial) (w':=None); [vm_compute; reflexivity|constructor].
  - intros _. split; [intro; left; reflexivity|reflexivity].
Qed.

(** Role entry points. The facts about retries and method-specific
    knowledge come from the transaction, not from protocol negotiation.
    Use one wire derivation for both the fields and any trailers. *)
Definition clean_tail e :=
  match e with Head _ fs => ~ E.marked fs | Chunk _ _ => True end.
Definition message p c i limit cut w d u m fs levels settings :=
  exists frames events fin rest,
    annotated i limit cut w frames levels /\
    run (HFHpack.decode p) true d None frames events u None /\
    HFH2Message.request c m fs (project i events) /\
    project i events = Head fin fs :: rest /\ Forall clean_tail rest /\
    E.outbound fs (In E.flag (conn_options fs)) /\
    (E.early levels -> settings = HFH2ControlSettings.defaults).

Definition initiate reg extra p c i limit cut w d u m fs levels settings
    result new_connection abandoned resend auto why next :=
  message p c i limit cut w d u m fs levels settings /\
  direct reg m levels extra /\
  agent_result levels result new_connection abandoned resend auto why next.

Definition via incoming previous safe complete replay prior p c i limit cut w d u m fs levels settings :=
  message p c i limit cut w d u m fs levels settings /\
  relay incoming previous fs levels safe complete replay prior.

Theorem via_evidence incoming previous safe complete replay prior p c i limit cut w d u m fs levels settings :
  via incoming previous safe complete replay prior p c i limit cut w d u m fs levels settings ->
  E.early levels ->
  (E.early previous \/ E.marked incoming \/ safe) /\
  (E.marked incoming \/ ~complete \/ (replay /\ prior) -> field_values E.flag fs = [B "1"]) /\
  settings = HFH2ControlSettings.defaults.
Proof.
  intros [(ff&es&fin&rest&_&_&_&_&_&_&D) [A [[_ [N|Y]] F]]] H;
    specialize (A H); specialize (D H); unfold E.marked in *; intuition.
Qed.

Theorem agent_obligation reg extra p c i limit cut w d u m fs levels settings
    result new_conn abandoned resend auto why next :
  initiate reg extra p c i limit cut w d u m fs levels settings
    result new_conn abandoned resend auto why next ->
  send p c i limit cut w d u m fs levels settings (fun _ verb pieces => direct reg verb pieces extra) /\
  (result = AcceptedHTTP 425 -> E.early levels -> resend /\ ~E.early next).
Proof.
  intros [(ff&es&fin&rest&A&R&Q&_&_&_&D) [S T]]. split.
  - split; [exists ff,es; auto|intros H; split; auto].
  - intros -> H. exact (retry _ _ _ _ _ _ _ H T).
Qed.

Example mixed_retry :
  initiate (fun _ => None) False arbitrary base 1 16384%Z 1 req_bytes
    initial initial (B "GET") get [E.ZeroRTT] HFH2ControlSettings.defaults
    (AcceptedHTTP 425) False False True True False [E.OneRTT].
Proof.
  split.
  - exists [First 1 (Headers true) true request_block],req_events,true,[].
    split.
    + eapply (Frame 1 16384%Z 1 req_bytes _ request_block []
        (First 1 (Headers true) true request_block) [] []);
        [cbn; lia|reflexivity|reflexivity|constructor].
    + split.
      * eapply Consume with (x:=Some (1,Fields (Headers true) get))
          (t':=initial) (w':=None); [vm_compute; reflexivity|constructor].
      * split; [exact complete_get|]. split; [reflexivity|]. split; [constructor|].
        split; [split; [intros []|now left]|reflexivity].
  - split; [intro; left; reflexivity|]. split; [auto|intros _ [H|[]]; discriminate].
Qed.

(** A full SETTINGS frame in early data does not by itself subject
    the following request to the early method restriction. *)
Example control_only :
  annotated 1 16384%Z 9 ([x00;x00;x00;x04;x00;x00;x00;x00;x00] ++ req_bytes)
    [Other 0; First 1 (Headers true) true request_block] [E.OneRTT].
Proof.
  eapply (Frame 1 16384%Z 9 _ _ [] req_bytes (Other 0) _ [E.OneRTT]);
    [cbn; lia|reflexivity|reflexivity|].
  eapply (Frame 1 16384%Z 0 req_bytes _ request_block []
    (First 1 (Headers true) true request_block) [] []);
    [cbn; lia|reflexivity|reflexivity|constructor].
Qed.
