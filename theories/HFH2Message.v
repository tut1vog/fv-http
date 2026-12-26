(** RFC 9113 §§8.1-8.1.1. A stream projection of already decoded
    frames. Only normally terminated ordinary HTTP messages use this
    grammar; a successful CONNECT switches to tunnel semantics. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFGiven HFH2Fields HFH2Frames.
From Stdlib Require String.
From FvHttp Require HFUri.
Import ListNotations String.StringSyntax.

Definition end_stream e := match e with Head fin _ | Chunk fin _ => fin end.
Definition content e := match e with Head _ _ => [] | Chunk _ d => d end.
Definition body := flat_map content.
Definition octets := fold_right (fun e n => length (content e) + n) 0.

Theorem data_sum events : length (body events) = octets events.
Proof.
  unfold body, octets. induction events as [|e es IH]; [reflexivity|].
  cbn [flat_map fold_right]. rewrite length_app, IH. reflexivity.
Qed.

(** After the main header section. A trailing field section itself bears
    END_STREAM. There is no separate empty DATA requirement. *)
Inductive finish (c : policy) (k : section) : list event -> Prop :=
| LastData d : finish c k [Chunk true d]
| LastTrailer fs : valid c k fs -> finish c k [Head true fs]
| Nonfinal d es : finish c k es -> finish c k (Chunk false d :: es).

Definition closing c k (fin : bool) (es : list event) :=
  if fin then es = [] else finish c k es.

Theorem cannot_continue_headers c k fin es fs :
  closing c k fin es -> ~ In (Head false fs) es.
Proof.
  destruct fin; cbn [closing]; [intros ->; tauto|].
  intros E. induction E; cbn; intuition discriminate.
Qed.

Theorem trailer_clean c k fin es fs f :
  k = RequestTrailer \/ k = ResponseTrailer ->
  closing c k fin es -> In (Head true fs) es -> In f fs -> pseudo (fst f) = false.
Proof.
  intros K. destruct fin; cbn [closing]; [intros ->; contradiction|].
  intros E. induction E; cbn; intros [Z|Z] I; try discriminate; try contradiction.
  - injection Z as E. subst. eapply no_trailer_pseudo; [exact K|eapply order; eauto|assumption].
  - auto.
Qed.

Theorem exactly_last c k fin es fs :
  closing c k fin es ->
  map end_stream (Head fin fs :: es) = repeat false (length es) ++ [true].
Proof.
  destruct fin; cbn [closing]; [intros ->; reflexivity|].
  intros E. induction E; [reflexivity|reflexivity|].
  cbn [map end_stream length repeat app] in *. rewrite IHE. reflexivity.
Qed.

(** The receiver can recover a repeated decimal value under RFC 9110
    §8.6. The check does not require that it elect this recovery.
    A syntactically invalid field with no numeric interpretation is
    handled by separate field processing and forwarding constraints. *)
Definition check_length fs es :=
  forall n, Announces fs n -> n = octets es.

Definition match_content m st fs es :=
  if no_body m st then body es = [] else check_length fs es.

Definition numeric fs n :=
  exists v, field_values s_content_length fs = [v] /\
    matches content_length v /\ decimal_value v = n.

Definition not_sent fs := field_values s_content_length fs = [].

(** The comparison length for HEAD and 304 is the corresponding GET/200
    representation's length, supplied by the application. *)
Definition send_length m st fs es (hypothetical : nat) :=
  if ((100 <=? st) && (st <? 200)) || (st =? 204) || tunnel m st
  then not_sent fs
  else if bytes_eqb m s_HEAD || (st =? 304)
       then not_sent fs \/ numeric fs hypothetical
       else not_sent fs \/ numeric fs (octets es).

(** RFC 9110 §9.3.6 and RFC 9113 §§8.1.1, 8.5. A classic
    CONNECT request ends at the initial field section. Subsequent
    DATA belongs to the tunnel, independent of the length field.
    This projection does not treat END_STREAM as required at handoff. *)
Definition request_end c m fs fin es :=
  if bytes_eqb m s_CONNECT then es = []
  else closing c RequestTrailer fin es /\ check_length fs es.

Definition request c m (fs : list field) (events : list event) :=
  valid c (Request m) fs /\
  exists fin es, events = Head fin fs :: es /\
    request_end c m fs fin es.

Lemma ordinary_end c m fs fin es :
  m <> s_CONNECT ->
  (request_end c m fs fin es <-> closing c RequestTrailer fin es /\ check_length fs es).
Proof.
  intros M. unfold request_end. destruct (bytes_eqb m s_CONNECT) eqn:E;
    [now apply bytes_eqb_eq in E|reflexivity].
Qed.

Theorem connect_head c fs fin :
  valid c (Request s_CONNECT) fs ->
  request c s_CONNECT fs [Head fin fs].
Proof. intros V. split; [exact V|]. exists fin,[]. split; reflexivity. Qed.

Definition informational c (es : list event) :=
  Forall (fun e => exists st fs, e = Head false fs /\
    valid c (Response st) fs /\ 100 <= st < 200) es.

(** RFC 9110 §§15.3.5, 15.4.5. Empty DATA and a trailer section
    are distinct events even when both contribute zero content bytes. *)
Definition trailer_free st es :=
  st = 204 \/ st = 304 ->
  forall fin fields, ~ In (Head fin fields) es.

Definition response c m st fs (events : list event) :=
  valid c (Response st) fs /\ ~ (100 <= st < 200) /\ tunnel m st = false /\
  exists infos fin es, events = infos ++ Head fin fs :: es /\
    informational c infos /\ closing c ResponseTrailer fin es /\
    trailer_free st es /\ match_content m st fs es.

Theorem forbidden_trailer st before fin fields after :
  st = 204 \/ st = 304 ->
  ~ trailer_free st (before ++ Head fin fields :: after).
Proof.
  intros S H. apply (H S fin fields). apply in_or_app. right. now left.
Qed.

Definition fresh used (i : nat) := ~ In i used /\ i <> 0.
Definition exchange c used i m st req rsp out back :=
  fresh used i /\ request c m req (project i out) /\
  response c m st rsp (project i back).

Theorem never_reused c used i m st req rsp out back :
  exchange c used i m st req rsp out back ->
  In i used -> False.
Proof. intros [[N _] _] I. auto. Qed.

Theorem final_not_interim c m st fs events :
  response c m st fs events -> 100 <= st < 200 -> False.
Proof. intros [_ [N _]]. exact N. Qed.

Theorem interim_no_end c infos fs :
  informational c infos -> ~ In (Head true fs) infos.
Proof.
  unfold informational. rewrite Forall_forall. intros H I.
  destruct (H _ I) as (st & g & E & _). discriminate.
Qed.

Theorem prepend_info c m st fs events infos :
  response c m st fs events -> informational c infos ->
  response c m st fs (infos ++ events).
Proof.
  intros (V & N & T & old & fin & es & -> & H & C & A) I.
  split; [exact V|]. split; [exact N|]. split; [exact T|].
  exists (infos ++ old),fin,es. rewrite app_assoc. split; [reflexivity|].
  split; [apply Forall_app; auto|auto].
Qed.

Theorem info_no_content c infos :
  informational c infos -> body infos = [].
Proof.
  unfold informational, body. induction 1 as [|e es (st & fs & -> & _) _ IH].
  - reflexivity.
  - exact IH.
Qed.

Theorem response_length c m st fs events n :
  response c m st fs events -> no_body m st = false ->
  Announces fs n -> length (body events) = n.
Proof.
  intros (_ & _ & _ & infos & fin & es & -> & H & _ & _ & M) B A.
  unfold match_content in M. rewrite B in M.
  unfold body. rewrite flat_map_app. pose proof (info_no_content _ _ H) as I. unfold body in I. rewrite I.
  change (length (body es) = n). rewrite data_sum. symmetry. exact (M _ A).
Qed.

Theorem no_response_body c m st fs events :
  response c m st fs events -> no_body m st = true -> body events = [].
Proof.
  intros (_ & _ & _ & infos & fin & es & -> & H & _ & _ & M) B.
  unfold match_content in M. rewrite B in M. unfold body.
  rewrite flat_map_app. pose proof (info_no_content _ _ H) as I. unfold body in I. rewrite I. exact M.
Qed.

Theorem request_length c m fs events n :
  m <> s_CONNECT -> request c m fs events -> Announces fs n -> length (body events) = n.
Proof.
  intros K (_ & fin & es & -> & R) A. apply (ordinary_end _ _ _ _ _ K) in R as [_ M].
  change (length (body es) = n). rewrite data_sum. symmetry. exact (M _ A).
Qed.

Theorem request_wrong c m fs events n :
  m <> s_CONNECT -> Announces fs n -> length (body events) <> n -> ~ request c m fs events.
Proof. intros K A N R. apply N. exact (request_length _ _ _ _ _ K R A). Qed.

Theorem response_wrong c m st fs events n :
  no_body m st = false -> Announces fs n ->
  length (body events) <> n -> ~ response c m st fs events.
Proof. intros B A N R. apply N. exact (response_length _ _ _ _ _ _ R B A). Qed.

Theorem no_second_open c m fs fin es other :
  request c m fs (Head fin fs :: es) -> ~ In (Head false other) es.
Proof.
  intros (_ & f & xs & E & C). injection E as -> ->.
  unfold request_end in C. destruct (bytes_eqb m s_CONNECT); [subst; simpl; tauto|].
  destruct C as [C _].
  eapply cannot_continue_headers. exact C.
Qed.

Theorem no_unfinished_interim c m st fs first events n :
  valid c (Response n) first -> 100 <= n < 200 ->
  ~ response c m st fs (Head true first :: events).
Proof.
  intros V I (W & N & T & [|a infos] & fin & es & E & H & _).
  - cbn in E. injection E as _ F _. subst first.
    rewrite (status_unique _ _ _ _ V W) in I. contradiction.
  - cbn in E. injection E as <- _. eapply interim_no_end; [exact H|left; reflexivity].
Qed.

Theorem empty_data_end c k : closing c k false [Chunk true []].
Proof. constructor. Qed.

Theorem padded_length i fin d charge :
  octets (project i [(i,Payload fin d charge)]) = length d.
Proof. rewrite project_data. cbn [project flat_map octets fold_right content]. lia. Qed.

Example head_nonzero :
  match_content s_HEAD 200 [(s_content_length,[x34])] [] /\
  ~ check_length [(s_content_length,[x34])] [].
Proof.
  split; [reflexivity|]. intros C.
  assert (A : Announces [(s_content_length,[x34])] 4).
  { split; [discriminate|]. split; constructor; [apply matchb_spec; reflexivity|constructor|reflexivity|constructor]. }
  specialize (C 4 A). discriminate.
Qed.

Example no_content_204 :
  match_content [] 204 [(s_content_length,[x34])] [] /\
  ~ send_length [] 204 [(s_content_length,[x34])] [] 4.
Proof. split; [reflexivity|discriminate]. Qed.

(** A malformed message here has otherwise valid frames. Distinguish the
    §8.2.1 minimum-violation case, where a 400 is recommended. A missing
    Content-Length is not such a violation. *)
Inductive direction := IncomingRequest | IncomingResponse.
Inductive defect := Minimum | OtherMalformed.

Definition bad_section c k fs why :=
  match why with
  | Minimum => exists f, In f fs /\ minimal f = false
  | OtherMalformed => ~ valid c k fs
  end.

Theorem bad_section_invalid c k fs why : bad_section c k fs why -> ~ valid c k fs.
Proof.
  destruct why; [|auto]. intros [f [I B]].
  exact (fails_minimum _ _ _ _ I B).
Qed.

(** The associated request method must come from the same stream. *)
Definition malformed_request c es := forall m fs, ~ request c m fs es.
Definition malformed_response c m es := forall st fs, ~ response c m st fs es.

Theorem repeated_headers_malformed c fs fin other pre post :
  malformed_request c (Head fin fs :: pre ++ Head false other :: post).
Proof.
  intros m g [V (f & es & E & C)].
  injection E as F G T. subst f g es.
  apply (no_second_open c m fs fin (pre ++ Head false other :: post) other).
  - split; [exact V|]. eexists. eexists. split; [reflexivity|exact C].
  - apply in_or_app. right. left. reflexivity.
Qed.

Theorem mismatch_malformed c fs fin es n :
  field_values (HFUri.B ":method") fs <> [s_CONNECT] ->
  Announces fs n -> length (body es) <> n ->
  malformed_request c (Head fin fs :: es).
Proof.
  intros K A N m g [V (f & xs & E & C)].
  injection E as F G T. subst f g xs.
  assert (D : m <> s_CONNECT).
  { intros ->. apply K. exact (proj1 (required _ _ _ V)). }
  apply (ordinary_end _ _ _ _ _ D) in C as [_ M]. apply N. rewrite data_sum. symmetry. apply M. exact A.
Qed.

Inductive disposition := StreamProtocolError | Ignore | Accept.
Inductive action := HTTPReply (st : nat) | ForwardComplete | ForwardPrefix | EndStreamError.

(** Actions begin at detection. Previous partial forwarding is not
    reversed. A tunnel is outside this processing role. *)
Definition reaction d why (can_reply better deviation : Prop)
    (result : disposition) (actions : list action) :=
  result = StreamProtocolError /\
  (actions = [EndStreamError] \/
    (d = IncomingRequest /\ can_reply /\
     exists st, 200 <= st <= 599 /\ actions = [HTTPReply st;EndStreamError])) /\
  (d = IncomingRequest -> why = Minimum -> can_reply ->
    better \/ deviation \/ actions = [HTTPReply 400;EndStreamError]).

Theorem no_forward d why can better dev r actions :
  reaction d why can better dev r actions ->
  ~ In ForwardComplete actions /\ ~ In ForwardPrefix actions.
Proof.
  intros [_ [[->|[_ [_ [st [_ ->]]]]] _]]; cbn; intuition discriminate.
Qed.

Theorem client_reject why can better dev r actions :
  reaction IncomingResponse why can better dev r actions ->
  r = StreamProtocolError /\ actions = [EndStreamError].
Proof. intros [-> [[->|[H _]] _]]; [auto|discriminate]. Qed.

Theorem recommended_bad_request can better dev r actions :
  reaction IncomingRequest Minimum can better dev r actions ->
  can -> ~ better -> ~ dev -> actions = [HTTPReply 400;EndStreamError].
Proof. intros [_ [_ D]] A N M. specialize (D eq_refl eq_refl A). tauto. Qed.

Theorem optional_reply :
  reaction IncomingRequest OtherMalformed True False False StreamProtocolError
    [HTTPReply 400;EndStreamError] /\
  reaction IncomingRequest OtherMalformed True False False StreamProtocolError
    [EndStreamError].
Proof.
  unfold reaction. split; split; try reflexivity; split; try (intros _ E; discriminate).
  - right. split; [reflexivity|]. split; [trivial|]. exists 400. split; [lia|reflexivity].
  - left. reflexivity.
Qed.

(** The decision function's argument is the prefix actually received.
    Its default may not depend on unseen bytes or a successful future
    parse. This is a dependency contract, not an obligation to finish a
    response after a connection error. *)
Definition independent (decision : list event -> list event -> nat)
    (seen : list event) st := forall rest, decision seen rest = st.

Inductive reset := NoReset | RstNoError.
Definition early c m st fs events decision seen (signal : reset)
    (discard : bool) (other_reason : Prop) :=
  response c m st fs events /\ independent decision seen st /\
  (signal = RstNoError -> discard = true -> other_reason).

Theorem may_abort c m st fs events decision seen :
  response c m st fs events -> independent decision seen st ->
  early c m st fs events decision seen RstNoError false False /\
  early c m st fs events decision seen NoReset false False.
Proof.
  intros R D. unfold early. split; (split; [exact R|]; split; [exact D|congruence]).
Qed.

Theorem reset_alone c m st fs events decision seen disc :
  early c m st fs events decision seen RstNoError disc False -> disc = false.
Proof.
  intros [_ [_ H]]. destruct disc; [exact (False_rect _ (H eq_refl eq_refl))|reflexivity].
Qed.

Theorem other_reason_allowed c m st fs events decision seen :
  response c m st fs events -> independent decision seen st ->
  early c m st fs events decision seen RstNoError true True.
Proof. intros R D. split; [exact R|]. split; [exact D|auto]. Qed.
