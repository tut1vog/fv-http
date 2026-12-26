(** RFC 9112 §§2-5, 10.1. Decisions apply at their named processing
    boundary. Should selects the recommended branch, Must keeps exceptions. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFContext HFVersion.
Import ListNotations.

(** Non-content lines already split at LF with an immediately preceding
    CR consumed. A sender assembles these with exactly one CRLF per line. *)
Definition Clean (lineData : bytes) := ~ In CR lineData /\ ~ In LF lineData.
Definition SentLines (ls : list bytes) (out : bytes) :=
  Forall Clean ls /\ out = flat_map (fun s => s ++ [CR; LF]) ls.
Inductive CrAction (c : bytes) : option bytes -> Prop :=
| NoCR : ~ In CR c -> CrAction c (Some c)
| BadCR : In CR c -> CrAction c None
| FixCR : CrAction c (Some (map (sub_byte CR SP) c)).
Lemma cleaned blf x c r : next_line blf x = LOk c r ->
  exists y, line blf true x = LOk y r /\ CrAction c (Some y).
Proof. intros H. unfold line. rewrite H. eexists. split; [reflexivity|constructor 3]. Qed.
Lemma bare_never_passes c y : In CR c -> CrAction c (Some y) -> ~ In CR y.
Proof.
  intros I A. inversion A; subst; [contradiction|].
  intros H. apply in_map_iff in H as (b & E & _). destruct b; discriminate E.
Qed.
Example lf_optional : line true false [LF] = LOk [] [] /\ line false false [LF] <> LOk [] [].
Proof. split; [reflexivity|discriminate]. Qed.
Definition FirstSpace (c : bytes) : Prop :=
  exists b tail, c = b :: tail /\ is_sp_htab b = true.
Definition FirstSent (fields : list bytes) := forall h t, fields = h :: t -> ~ FirstSpace h.
Inductive Prefield : list bytes -> option (list bytes) -> Prop :=
| EmptyFields : Prefield [] (Some [])
| FirstField h t : ~ FirstSpace h -> Prefield (h::t) (Some (h::t))
| RejectFields h t : FirstSpace h -> Prefield (h::t) None
| SkipFields h t r : FirstSpace h -> Prefield t r -> Prefield (h::t) r.
Lemma skipped x h t : Prefield x (Some (h::t)) -> ~ FirstSpace h.
Proof.
  remember (Some (h::t)) as y. intros P. induction P; inversion Heqy; subst; auto.
Qed.
Definition RequestBoundary (before after : bytes) := before = [] /\ after = [].
Lemma counted_crlf (d : bytes) : length (d ++ [CR; LF]) = length d + 2.
Proof. rewrite length_app. reflexivity. Qed.
Definition IgnoreBlanks (allowed : nat) := 1 <= allowed.
Definition BadGrammar (lv : level) (answer : option nat) (closed : bool) :=
  lv = Should -> answer = Some 400 /\ closed = true.

(** Version selected on this hop. Tunnels do not process messages. *)
Definition ForwardVersion (mine : list version) (normal sent : version) (workaround : bool) :=
  In sent mine /\ (sent = normal \/ (workaround = true /\ VLe sent normal)).
Definition Downgrade (lv : level) (mine : list version) (asked sent : version)
    (suspectLater specific : bool) :=
  asked = (1,1) /\ sent = (1,0) /\ In sent mine /\ suspectLater = true /\
  (lv = Should -> specific = true).
Example attribute_exception :
  Downgrade Must [(1,0);(1,1)] (1,1) (1,0) true false /\
  ~ Downgrade Should [(1,0);(1,1)] (1,1) (1,0) true false.
Proof. unfold Downgrade. simpl. intuition discriminate. Qed.
Definition RequestLineRange (lv : level) (limit : option nat) :=
  lv = Should -> forall n, limit = Some n -> 8000 <= n.
Definition ExcessMethod (lv : level) (code : nat) := lv = Should -> code = 501.
Definition ExcessTarget (code : nat) := code = 414.
Definition BadRequestLine (lv : level) (code : nat) (encodedLocation silentlyProcessed : bool) :=
  lv = Should -> (code = 400 \/ (code = 301 /\ encodedLocation = true)) /\
                 silentlyProcessed = false.
Definition UniqueDefault (context : bytes -> Prop) (a : bytes) :=
  context a /\ forall b, context b -> b = a.
Definition SafeFallback (context : bytes -> Prop) (choice : option bytes) :=
  match choice with Some a => UniqueDefault context a | None => True end.
Lemma safe_unique c a b :
  SafeFallback c (Some a) -> SafeFallback c (Some b) -> a = b.
Proof. intros [A _] [_ B]. auto. Qed.

Definition StatusWire (v s r : bytes) := v ++ SP :: s ++ SP :: r.
Lemma absent_reason rp v s : matches HTTP_version v -> matches status_code s ->
  StatusWire v s [] = v ++ SP :: s ++ [SP] /\
  StatusLine rp (StatusWire v s []) (version_of v) (decimal_value s) [].
Proof.
  intros V S. split; [reflexivity|].
  change (StatusLine rp (v ++ SP :: s ++ SP :: []) (version_of v)
    (decimal_value s) (trim_lws [SP])). apply SL_strict; auto. constructor.
Qed.
Definition IgnoreReason {A : Type} (client : version -> nat -> bytes -> A) :=
  forall v s r r', client v s r = client v s r'.
Definition StripColon (n gap value out : bytes) :=
  Forall (fun b => is_sp_htab b = true) gap /\ out = n ++ COLON :: value.
Example no_colon_gap : StripColon [x61] [HTAB;SP] [HTAB] [x61;COLON;HTAB].
Proof. split; repeat constructor. Qed.

(** Each split removes one maximal obs-fold (OWS CRLF RWS), as in
    Spec.Fields. The fragments exclude the OWS/RWS of those splits. *)
Inductive Joined : bytes -> list bytes -> bytes -> Prop :=
| Unchanged a : Joined a [] a
| Replaced a b tail k r : Joined b tail r ->
    Joined a (b::tail) (a ++ repeat SP (S k) ++ r).
Inductive destination := RequestServer | ResponseProxy | ResponseAgent | MessageHttp.
Inductive fold_action := DiscardReply (status : nat) | Interpret (value : bytes).
Definition MayGenerateFold (d : destination) := d = MessageHttp.
Inductive OnFold (a : bytes) (tail : list bytes) : destination -> fold_action -> Prop :=
| ReplaceAll d y : Joined a tail y -> OnFold a tail d (Interpret y)
| RefuseRequest : OnFold a tail RequestServer (DiscardReply 400)
| RefuseResponse : OnFold a tail ResponseProxy (DiscardReply 502).
Lemma mandatory_replace a t d act :
  (d = ResponseAgent \/ d = MessageHttp) -> OnFold a t d act ->
  exists y, act = Interpret y /\ Joined a t y.
Proof. intros D F. inversion F; subst; [eauto|intuition discriminate|intuition discriminate]. Qed.
Lemma gateway_alternatives a t act : OnFold a t ResponseProxy act ->
  act = DiscardReply 502 \/ exists y, act = Interpret y /\ Joined a t y.
Proof. intros H. inversion H; subst; eauto. Qed.
Example space_choices :
  OnFold [] [[]] ResponseProxy (Interpret [SP]) /\
  OnFold [] [[]] ResponseProxy (Interpret [SP; SP]).
Proof.
  split; constructor.
  - exact (Replaced [] [] [] 0 [] (Unchanged [])).
  - exact (Replaced [] [] [] 1 [] (Unchanged [])).
Qed.
