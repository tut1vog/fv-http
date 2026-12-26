(** RFC 9113 §§2–5. Both participants use the same prefacing,
    SETTINGS and envelope decoders. Direction matters for every
    subsequent use of a setting and each credit update. *)
From Stdlib Require Import List Bool ZArith NArith Lia.
From FvHttp Require Import Bytes Spec HFH2Frames HFH2Push HFH2Control
  HFH2ControlSettings HFH2ControlSync HFH2State HFH2StateErrors
  HFH2StateFlow HFH2Envelope HFHpackWire HFHpackTable HFHpack HFHpackLimits.
From FvHttp Require HFH2EnvelopeSignals HFH2Message HFH2Fields HFH2Compression HFH2DetailFlow HFUri HFResource HFOrigin.
Import ListNotations.
Local Open Scope Z_scope.

Inductive action :=
| Connect (who : endpoint) (dest : HFOrigin.origin)
| Handshake (protocol : bytes)
| Output (who : endpoint) (data : bytes)
| Recognize (who : endpoint) (data : bytes)
| Goaway (last_id : nat) (cause : code)
| Rst (id : nat) (cause : code)
| TcpClose.
Definition preface who := prefix who ++ empty_settings.
Definition start (uri : bytes) t o :=
  HFOrigin.origin_of (HFUri.parse_ref uri) = Some o /\ negotiated t /\
  HFOrigin.o_scheme o =
    match t with TLS _ _ => HFResource.Https | Clear _ => HFResource.Http end.
Definition begin_connection t o :=
  Connect Client o ::
    match t with
    | TLS _ result => [Handshake result;Output Client (preface Client);Output Server (preface Server)]
    | Clear _ => [Output Client (preface Client);Recognize Server (preface Client);
                  Output Server (preface Server)]
    end.

Theorem scheme_policy uri t o :
  start uri t o <->
  HFOrigin.origin_of (HFUri.parse_ref uri) = Some o /\
  match t with
  | Clear known => known /\ HFOrigin.o_scheme o = HFResource.Http
  | TLS offers result => In [x68;x32] offers /\ ~ In [x68;x32;x63] offers /\
      result = [x68;x32] /\ HFOrigin.o_scheme o = HFResource.Https
  end.
Proof. destruct t; unfold start; cbn; tauto. Qed.

Theorem client_opens uri t o :
  start uri t o -> exists rest, begin_connection t o = Connect Client o :: rest /\
    In (Output Client (preface Client)) rest /\ In (Output Server (preface Server)) rest.
Proof. intros _. destruct t; eexists; split; [reflexivity|cbn; auto|reflexivity|cbn; auto]. Qed.

Theorem tls_writes uri offers result o :
  start uri (TLS offers result) o ->
  begin_connection (TLS offers result) o =
    [Connect Client o;Handshake [x68;x32];Output Client (magic ++ empty_settings);
      Output Server empty_settings] /\
  forall who eof tail, read_preface who eof (preface who ++ tail) = Read [] tail /\
    progress who HFH2ControlSync.fresh (Advertise []) [Settings []]
      (publish HFH2ControlSync.fresh defaults).
Proof.
  intros [_ [[_ [_ ->]] _]]. split; [reflexivity|]. intros.
  split; [unfold preface; rewrite <- app_assoc; apply empty_allowed|].
  apply Outgoing with (t:=HFH2ControlSettings.initial). reflexivity.
Qed.

Definition recognize eof input :=
  match read_preface Client eof input with
  | Read ps tail => Some (ps,tail,[Recognize Server input;Output Server (preface Server)])
  | _ => None end.
Theorem clear_reply eof input ps tail actions :
  recognize eof input = Some (ps,tail,actions) <->
  (exists x, input = magic ++ x /\ read_settings eof 16384 x = Read (Settings ps) tail) /\
    actions = [Recognize Server input;Output Server empty_settings].
Proof.
  unfold recognize. split.
  - destruct (read_preface _ _ _) eqn:E; try discriminate.
    injection 1 as -> -> <-. split; [apply (preface_exact _ _ _ _ _ E)|reflexivity].
  - intros [(x&X&E) ->]. unfold read_preface,read_preface_at.
    change (magic ++ x) with (prefix Client ++ x) in X.
    rewrite (proj2 (expect_exact eof _ _ _) X),E. reflexivity.
Qed.

Definition opening_fault who eof input :=
  match read_preface who eof input with
  | Failed _ => Some (Connection,ProtocolError) | _ => None end.
Theorem invalid_opening who eof input :
  opening_fault who eof input = Some (Connection,ProtocolError) <->
  exists e, read_preface who eof input = Failed e.
Proof. unfold opening_fault. destruct (read_preface _ _ _); split;
  try discriminate; try (intros [e E]; discriminate); eauto. Qed.

Definition outbound v a b c ty fl i j k l pl :=
  let h := receive_header a b c ty fl i j k l in
  capable (max_frame v) /\ send_header (max_frame v) a b c ty fl i j k l /\
    width h = true /\ stream_ok h = true /\ size h = Z.of_nat (length (pl:bytes)).
Definition packet_bytes a b c ty fl i j k l pl : bytes :=
  a::b::c::ty::fl::i::j::k::l::pl.

Lemma exact_cut limit a b c ty fl i j k l pl rest :
  let h := receive_header a b c ty fl i j k l in
  check limit h = None -> size h = Z.of_nat (length pl) ->
  extract limit (packet_bytes a b c ty fl i j k l pl ++ rest) = Packet h pl rest.
Proof.
  intros h C L. unfold packet_bytes. cbn [app extract]. fold h.
  rewrite C,L,Nat2Z.id. rewrite length_app.
  rewrite (proj2 (Nat.ltb_ge (length pl + length rest) (length pl)) ltac:(lia)).
  rewrite firstn_app,skipn_app,Nat.sub_diag,firstn_all,skipn_all,app_nil_r. reflexivity.
Qed.

Theorem roundtrip v a b c ty fl i j k l pl rest :
  outbound v a b c ty fl i j k l pl ->
  let h := receive_header a b c ty fl i j k l in
  stream_ok h = true /\ size h = Z.of_nat (length pl) /\
    extract (max_frame v) (packet_bytes a b c ty fl i j k l pl ++ rest) = Packet h pl rest.
Proof.
  intros (_&[U _]&W&S&L) h. split; [exact S|]. split; [exact L|].
  apply exact_cut; [|exact L]. unfold check. rewrite W,S.
  apply Z.ltb_ge in U. cbn [size receive_header]. now rewrite U.
Qed.

Theorem small_input limit a b c ty fl i j k l pl rest :
  let h := receive_header a b c ty fl i j k l in
  capable limit -> size h = Z.of_nat (length pl) -> size h <= 16384 ->
  width h = true -> stream_ok h = true ->
  extract limit (packet_bytes a b c ty fl i j k l pl ++ rest) = Packet h pl rest.
Proof. intros h C L B W S. apply exact_cut; [apply can_receive; assumption|exact L]. Qed.

Theorem advertised_range who v n :
  (exists t, set_one who (State v []) (5,n) = Applied t /\ max_frame (peer t) = n)
  <-> capable n.
Proof.
  destruct v. cbn [set_one peer]. unfold capable.
  destruct ((16384 <=? n) && (n <=? max_payload)) eqn:E.
  - apply andb_true_iff in E as [A B]. apply Z.leb_le in A,B.
    split; [auto|intros; eexists; split; reflexivity].
  - split; [intros (?&H&_); discriminate|].
    intros [A B]. apply Z.leb_le in A,B. rewrite A,B in E. discriminate.
Qed.

Definition dispatch limit h last :=
  match check limit h with
  | Some (Connection,e) => [Goaway last e;TcpClose]
  | Some (Stream,e) => [Rst (Z.to_nat (sid h)) e]
  | None => [] end.
Theorem size_report limit h last :
  stream_ok h = true ->
  (limit < size h \/ width h = false <->
    dispatch limit h last =
      match size_scope h with
      | Connection => [Goaway last FrameSizeError;TcpClose]
      | Stream => [Rst (Z.to_nat (sid h)) FrameSizeError] end).
Proof.
  intros I. unfold dispatch,check. rewrite I. destruct (limit <? size h) eqn:L.
  - apply Z.ltb_lt in L. destruct (size_scope h); intuition.
  - apply Z.ltb_ge in L. destruct (width h), (size_scope h); cbn; intuition (try discriminate; lia).
Qed.

(** SETTINGS may arrive after the first application write. The
    applicable maximum is a projection of the actual peer state. *)
Definition allowed_packet s h := check (max_frame (peer (effective s))) h.
Theorem early_application who ps t :
  apply_all (other who) HFH2ControlSettings.initial ps = Applied t ->
  let s := publish HFH2ControlSync.fresh defaults in
  path who HFH2ControlSync.fresh
    [(Advertise [],[Settings []]);(SendOther,[]);(Incoming (Settings ps),[Ack])]
    (adopt s t) /\
  forall h, allowed_packet s h = check 16384 h /\
    allowed_packet (adopt s t) h = check (max_frame (peer t)) h.
Proof.
  intros A s. split; [|auto].
  eapply HFH2ControlSync.Next with (t:=s).
  - apply Outgoing with (t:=HFH2ControlSettings.initial). reflexivity.
  - eapply HFH2ControlSync.Next; [apply Write; reflexivity|].
    eapply HFH2ControlSync.Next; [apply Adopt; exact A|constructor].
Qed.

(** Contiguous output for arbitrary numbers of fragments. *)
Fixpoint continuation i middle final :=
  match middle with
  | [] => [More i true final]
  | x::xs => More i false x :: continuation i xs final end.
Definition transmit_block i op a middle z :=
  First i op false a :: continuation i middle z.
Lemma continue_ok (d u : context) n op a middle z fs :
  decode arbitrary d (a ++ concat middle ++ z) = Some (u,fs) ->
  run (decode arbitrary) true d (Some (Pending (S n) op a))
    (continuation (S n) middle z) [(S n,Fields op fs)] u None.
Proof.
  revert a. induction middle as [|x xs I]; intros a H.
  - eapply HFH2Frames.Consume with (x:=Some (S n,Fields op fs)); [|constructor].
    cbn [step owner HFH2Frames.owner block]. rewrite Nat.eqb_refl. cbn [concat app] in H.
    cbn [block opened fragments]. now rewrite H.
  - eapply HFH2Frames.Consume with (x:=None) (t':=d)
      (w':=Some (Pending (S n) op (a ++ x))).
    + cbn [step HFH2Frames.owner]. now rewrite Nat.eqb_refl.
    + apply I. cbn [concat] in H. now rewrite <- !app_assoc in *.
Qed.

Theorem sender_fragments d history fs n op a middle z r :
  encode d history fs (a ++ concat middle ++ z) r ->
  run (decode arbitrary) true d None (transmit_block (S n) op a middle z)
    [(S n,Fields op fs)] (next d r) None.
Proof.
  intros E. eapply HFH2Frames.Consume with (x:=None); [reflexivity|].
  apply continue_ok. exact (in_order _ _ _ _ _ E).
Qed.

Theorem promise_pair c f parent i ps cs fs m st head events ok px :
  send_promise c f HFH2Push.Server True parent ps i Idle fs ->
  receive_slot HFH2Push.Client False False cs i Idle ->
  delivery c f i parent fs m st head events ok px ->
  parent <> i /\ (ps = Open \/ ps = HalfRemote) /\ (cs = Open \/ cs = HalfLocal) /\
  HFH2State.advance Server Idle Local HFH2State.Reserve = Some ReservedLocal /\
  HFH2State.advance Client Idle Remote HFH2State.Reserve = Some ReservedRemote /\
  HFH2Message.response c m st head (project i events).
Proof.
  intros (_&_&_&P&_) (_&_&Q&_) D. split; [eapply HFH2Push.separate_stream; eauto|].
  destruct D as (_&_&_&_&R&_). intuition.
Qed.

(** An informational response and a promised request are complete
    field sections in their own right. Only the final response can
    have subsequent DATA or trailer sections. *)
Inductive section_group c f : opener -> list field -> list HFH2Frames.event -> Prop :=
| Interim st fs :
    HFH2Message.informational c [Head false fs] ->
    HFH2Fields.valid c (HFH2Fields.Response st) fs -> (100 <= st < 200)%nat ->
    section_group c f (HFH2Frames.Headers false) fs []
| Pushed i fs : promised c f fs -> section_group c f (Promise i) fs []
| Final m st fin fs tail :
    HFH2Message.closing c HFH2Fields.ResponseTrailer fin tail ->
    HFH2Message.response c m st fs (Head fin fs :: tail) ->
    section_group c f (HFH2Frames.Headers fin) fs tail
| RequestGroup m fin fs tail :
    HFH2Message.request c m fs (Head fin fs :: tail) ->
    section_group c f (HFH2Frames.Headers fin) fs tail.

(** A table size change is always at the beginning. A successful
    parse that starts after a field cannot contain further changes. *)
Lemma after_field p maximum fuel t x r :
  parse fuel p maximum false t x = Some r -> changes r = [].
Proof.
  revert t x r. induction fuel; intros t [|h xs] r E; cbn [parse] in E;
    try discriminate; try (injection E as <-; reflexivity).
  destruct (HFHpack.update h); [discriminate|].
  destruct (read_field _ _ _ _) as [[f y]|]; [|discriminate].
  destruct (parse _ _ _ _ _ _) eqn:P; [|discriminate].
  injection E as <-. exact (IHfuel _ _ _ P).
Qed.

Definition starts_update p x maximum :=
  exists h xs k y, x = h::xs /\ HFHpack.update h = true /\
    integer (size_bound p) 5 x = Some (k,y) /\ (k <= maximum)%N.
Lemma change_prefix p d x r k tail :
  receive p d x = Some r -> changes r = k::tail ->
  starts_update p x k.
Proof.
  unfold receive. destruct (parse _ _ _ _ _ _) eqn:P; [|discriminate].
  destruct (obeys _ _); [|discriminate]. injection 1 as <-. intros C.
  destruct x as [|h xs]; cbn [length parse] in P.
  - injection P as <-. discriminate.
  - destruct (HFHpack.update h) eqn:U.
    + destruct (integer _ _ _) as [[n y]|] eqn:E; [|discriminate].
      destruct (n <=? ceiling d)%N; [|discriminate].
      destruct (parse _ _ _ _ _ _); [|discriminate]. injection P as <-.
      injection C as -> _. exists h,xs,k,y. repeat split; auto; lia.
    + destruct (read_field _ _ _ _) as [[f y]|]; [|discriminate].
      destruct (parse _ _ _ _ _ _) eqn:H; [|discriminate]. injection P as <-.
      cbn [prepend_field changes] in C. rewrite (after_field _ _ _ _ _ _ H) in C. discriminate.
Qed.

Theorem shrink_prefix p d x r v :
  (v < HFHpackTable.capacity (current d))%N ->
  receive p (acknowledge d v) x = Some r -> starts_update p x v.
Proof.
  intros L R. destruct (required_shrink p (acknowledge d v) x r ltac:(cbn [acknowledge low current]; lia) R)
    as (k&t&C&K).
  destruct (change_prefix _ _ _ _ _ _ R C) as (h&xs&j&y&E&U&V&B).
  exists h,xs,j,y. cbn [low acknowledge] in K. repeat split; auto; lia.
Qed.

Definition after_setting who s ps t d history fs x r writes :=
  started s = true /\ progress who s (Incoming (Settings ps)) [Ack] t /\
  encode (acknowledge d (HFH2Compression.limit (peer (effective t)))) history fs x r /\
  writes = [ack_frame;x].
Theorem sent_shrink who s ps t d history fs x r writes :
  after_setting who s ps t d history fs x r writes ->
  let v := HFH2Compression.limit (peer (effective t)) in
  (v < HFHpackTable.capacity (current d))%N ->
  writes = [ack_frame;x] /\ starts_update arbitrary x v /\
    decode arbitrary (acknowledge d v) x = Some (next (acknowledge d v) r,fs).
Proof.
  intros (_&_&E&W) v L. split; [exact W|]. split.
  - eapply shrink_prefix; [exact L|exact (proj1 (proj2 E))].
  - apply in_order with (history:=history). exact E.
Qed.

Theorem bad_shrink who s t out p n op x :
  progress who (HFH2Compression.control s) (Incoming Ack) out t ->
  let v := HFH2Compression.limit (confirmed t) in
  let d := HFH2Compression.decoder s in
  (v < HFHpackTable.capacity (current d))%N -> ~ starts_update p x v ->
  step (decode p) true (HFH2Compression.advance (Incoming Ack) t d) None
    (First (S n) op true x) = ConnectionError HFH2Frames.CompressionError.
Proof.
  intros P v d L B. cbn [step block HFH2Compression.advance]. unfold decode.
  change (HFH2Compression.limit (confirmed t)) with v.
  destruct (receive p (acknowledge d v) x) eqn:R; [|reflexivity].
  exfalso. apply B. eapply shrink_prefix; eauto.
Qed.

Lemma parsed_bounds fuel p m :
  forall t x b r, parse fuel p m b t x = Some r ->
    Forall (fun k => (k <= m)%N) (changes r).
Proof.
  induction fuel; intros t [|h xs] b r E; cbn [parse] in E;
    try discriminate; try (injection E as <-; constructor).
  destruct (HFHpack.update h).
  - destruct b; [|discriminate]. destruct (integer _ _ _) as [[k y]|]; [|discriminate].
    destruct (k <=? m)%N eqn:L; [|discriminate].
    destruct (parse _ _ _ _ _ _) eqn:P; [|discriminate].
    injection E as <-. constructor; [now apply N.leb_le|exact (IHfuel _ _ _ _ P)].
  - destruct (read_field _ _ _ _) as [[f y]|]; [|discriminate].
    destruct (parse _ _ _ _ _ _) eqn:P; [|discriminate].
    injection E as <-. exact (IHfuel _ _ _ _ P).
Qed.
Theorem encoding_bounds who s ps t d history fs x r writes :
  after_setting who s ps t d history fs x r writes ->
  Forall (fun k => (k <= HFH2Compression.limit (peer (effective t)))%N) (changes r).
Proof.
  intros (_&_&[_ [E _]]&_). unfold receive in E.
  destruct (parse _ _ _ _ _ _) eqn:P; [|discriminate].
  destruct (obeys _ _); [|discriminate]. injection E as <-.
  exact (parsed_bounds _ _ _ _ _ _ _ P).
Qed.

(** Full frame ordering includes Other events. No state advances
    past a blocked or malformed frame. *)
Inductive processed p : context -> option pending -> list frame ->
    list (frame * option (nat * unit_event)) -> context -> option pending -> Prop :=
| Halt d w : processed p d w [] [] d w
| Dispatch d w f d' w' item rest log u q :
    step (decode p) true d w f = Advanced d' w' item ->
    processed p d' w' rest log u q ->
    processed p d w (f::rest) ((f,item)::log) u q.
Definition outputs (log : list (frame * option (nat * unit_event))) :=
  flat_map (fun sample => match snd sample with Some e => [e] | None => [] end) log.
Theorem log_order p d w frames es u q :
  run (decode p) true d w frames es u q <->
  exists log, processed p d w frames log u q /\ map fst log = frames /\ outputs log = es.
Proof.
  split.
  - induction 1 as [|t wait f t' wait' item fs xs u v K _ [log [P [E F]]]].
    + exists []. split; [constructor|auto].
    + exists ((f,item)::log). split; [econstructor; eauto|].
      split; [cbn; congruence|]. subst. destruct item; reflexivity.
  - intros (log&P&_&<-). induction P; [constructor|].
    eapply HFH2Frames.Consume with (x:=item) in IHP; [|exact H].
    destruct item; exact IHP.
Qed.

(** A duplex per hop. Only the indicated hop and direction can be
    affected by either a DATA debit or a WINDOW_UPDATE. *)
Definition route := (nat * endpoint)%type.
Definition lanes := route -> windows.
Definition startup : lanes := fun _ => HFH2StateFlow.initial.
Definition endpoint_eq (x y : endpoint) : {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition route_eq (x y : route) : {x=y}+{x<>y}.
Proof. decide equality; [apply endpoint_eq|apply Nat.eq_dec]. Defined.
Definition replace (m : lanes) k w : lanes := fun j => if route_eq j k then w else m j.
Definition grant (m : lanes) k i inc n :=
  exists w, 0 < inc <= max_window /\ apply_update (m k) i inc = MoreCredit w /\
    n = replace m k w.
Theorem any_connection_credit w inc :
  0 < inc <= max_window -> total w + inc <= max_window ->
  apply_update w 0%nat inc = MoreCredit (Windows (total w + inc) (credit w)).
Proof.
  intros P B. apply Z.ltb_ge in B.
  assert (A : (inc =? 0) = false) by (apply Z.eqb_neq; lia).
  unfold apply_update. cbn [Nat.eqb]. now rewrite A,B.
Qed.
Theorem isolated_grant m k i inc n :
  grant m k i inc n ->
  apply_update (m k) i inc = MoreCredit (n k) /\ forall j, j <> k -> n j = m j.
Proof.
  intros (w&_&U&->). unfold replace. destruct (route_eq k k); [|congruence].
  split; [assumption|]. intros j N. destruct (route_eq j k); congruence.
Qed.

Definition spend w f w' :=
  match f with
  | HFH2Frames.Data i fin _ pl => sent w i pl fin w'
  | _ => w' = w end.
Theorem initial_charge hop who i fin padded pl w :
  spend (startup (hop,who)) (HFH2Frames.Data i fin padded pl) w ->
  total w = 65535 - Z.of_nat (length pl) /\ credit w i = 65535 - Z.of_nat (length pl).
Proof. intros S. exact (both_charged _ _ _ _ _ S). Qed.
Theorem control_free w f :
  (forall i fin pad pl, f <> HFH2Frames.Data i fin pad pl) ->
  forall w', spend w f w' <-> w' = w.
Proof. destruct f; intros H w'; try reflexivity. exfalso. eapply H. reflexivity. Qed.

Theorem live_data who s w i fin pl w' :
  s = Open \/ s = HalfRemote -> pl <> [] ->
  spend w (HFH2Frames.Data i fin false pl) w' ->
  HFH2State.advance who s Local (HFH2State.Data fin) = Some (ending s Local fin) /\
  Z.of_nat (length pl) <= total w /\ Z.of_nat (length pl) <= credit w i.
Proof.
  intros H N S. split; [destruct H as [-> | ->]; reflexivity|].
  exact (sender_observes _ _ _ _ _ S N).
Qed.
Theorem half_credit who w n inc :
  0 < inc <= max_window -> credit w (S n) + inc <= max_window ->
  HFH2State.advance who HalfLocal Remote Update = Some HalfLocal /\
  HFH2State.advance who HalfLocal Local Update = Some HalfLocal /\
  apply_update w (S n) inc = MoreCredit (put w (S n) (credit w (S n) + inc)).
Proof. intros. split; [reflexivity|]. split; [reflexivity|now apply arbitrary_credit]. Qed.

Definition peer_transition who s b i op b' :=
  owner i = who /\ transition who (peer (effective s)) b Local i op b'.
Theorem after_concurrency who s t out ps b i op b' n :
  progress who s (Incoming (Settings ps)) out t ->
  concurrent (peer (effective t)) = Some n ->
  peer_transition who t b i op b' -> enters (view b i) (view b' i) ->
  apply_all (other who) (effective s) ps = Applied (effective t) /\
    Z.of_nat (count_for who b) < n.
Proof.
  intros P E [I T] A. split; [exact (proj1 (settings_now _ _ _ _ _ P))|].
  pose proof (no_over_limit _ _ _ _ _ _ _ T A) as B.
  unfold may_start in B. now rewrite I,E in B.
Qed.

Theorem reduced_cap who n s b :
  concurrent (peer (effective s)) = Some n ->
  n <= Z.of_nat (count_for who b) ->
  (forall i op b', peer_transition who s b i op b' -> ~ enters (view b i) (view b' i)) /\
  forall i, in_range i -> view b i = Open ->
    transition who (peer (effective s)) b Local i Reset (write b i Closed) /\
    transition who (peer (effective s)) b Remote i (HFH2State.Data false) (write b i Open).
Proof.
  intros E L. split.
  - intros i op b' [I T] A. pose proof (no_over_limit _ _ _ _ _ _ _ T A) as X.
    unfold may_start in X. rewrite E,I in X. lia.
  - intros i R O. split; split; try exact I; constructor; unfold identifier,space,enters;
      rewrite O; cbn; intuition discriminate.
Qed.

(** A barrier is sent after RST_STREAM with no earlier unanswered
    SETTINGS. Only its own acknowledgement will settle it. *)
Definition barrier who s t :=
  awaiting s = [] /\ received s = true /\
  exists ps u ws, progress who s (Advertise ps) ws u /\ progress who u (Incoming Ack) [] t.
Theorem witnessed who s t : barrier who s t ->
  awaiting t = [] /\ confirmed t = advertised t.
Proof.
  intros (A&R&ps&u&ws&P&Q). inversion P; subst.
  inversion Q; subst. cbn [publish awaiting] in *. rewrite A in *.
  match goal with H : [] ++ [_] = _ :: _ |- _ => injection H as <- <- end.
  auto.
Qed.

Inductive race who : state -> operation -> Prop :=
| BeforeReset s op : (s = Open \/ s = HalfLocal) ->
    HFH2State.advance who s Local Reset = Some Closed -> race who s op.
Definition closed_case who s op (acknowledged : Prop) decision :=
  match decision with
  | Discard => True
  | FailConnection StreamClosed => op <> Priority /\ ~ race who s op
  | FailConnection ProtocolError => op <> Priority /\ acknowledged
  | _ => False end.

Theorem closed_choices who s op ack :
  (closed_case who s op ack (FailConnection StreamClosed) <->
    op <> Priority /\ s <> Open /\ s <> HalfLocal) /\
  closed_case who s Update ack Discard /\ closed_case who s Reset ack Discard.
Proof.
  split; [|split; exact I]. cbn [closed_case]. split.
  - intros [P N]. split; [exact P|]. split; intros E; subst; apply N; constructor; auto.
  - intros (P&O&H). split; [assumption|]. inversion 1. tauto.
Qed.
Theorem ack_proves_close who s t old op :
  barrier who s t -> op <> Priority ->
  closed_case who old op (barrier who s t) (FailConnection ProtocolError) /\
  awaiting t = [] /\ confirmed t = advertised t.
Proof. intros B N. split; [exact (conj N B)|exact (witnessed _ _ _ B)]. Qed.

(** Discard at the application boundary. Decode and update before
    returning the new connection state. *)
Record shared := Shared { compression : context; streams : book; balance : windows }.
Definition discard_item b w (ev : option (nat * unit_event)) :=
  match ev with
  | Some (_,Fields (Promise i) _) => (write b i ReservedRemote,w)
  | Some (_,Payload _ _ n) => (b, Windows (total w - Z.of_nat n) (credit w))
  | _ => (b,w) end.
Definition absorb p (s : shared) wait f :=
  match step (decode p) true (compression s) wait f with
  | ConnectionError why => inl why
  | Advanced d q item =>
    let '(b,w) := discard_item (streams s) (balance s) item in
    inr (Shared d b w,q)
  end.
Definition after_reset who old op p s wait f result :=
  race who old op /\ result = absorb p s wait f.
Theorem discard_after_reset who old op p s wait f r :
  after_reset who old op p s wait f r ->
  closed_case who old op False Discard /\
  (forall d q item, step (decode p) true (compression s) wait f = Advanced d q item ->
    exists t, r = inr (t,q) /\ compression t = d /\
      (streams t,balance t) = discard_item (streams s) (balance s) item).
Proof.
  intros [R ->]. split; [exact I|]. intros d q item K. unfold absorb. rewrite K.
  destruct (discard_item _ _ _). eexists. auto.
Qed.

Theorem discarded_headers p d b w i fin x r :
  accepts p d x r ->
  absorb p (Shared d b w) None (First (S i) (HFH2Frames.Headers fin) true x) =
    inr (Shared (next d r) b w,None).
Proof. intros [_ A]. unfold absorb. cbn [step block compression]. unfold decode. now rewrite A. Qed.
Theorem discarded_promise p d b w i id x r :
  accepts p d x r -> view b id = Idle ->
  exists t, absorb p (Shared d b w) None (First (S i) (Promise id) true x) = inr (t,None) /\
    compression t = next d r /\ view (streams t) id = ReservedRemote /\
    HFH2State.advance Client (view b id) Remote HFH2State.Reserve = Some (view (streams t) id).
Proof.
  intros [_ A] V. unfold absorb. cbn [step block compression]. unfold decode. rewrite A.
  eexists. split; [reflexivity|]. cbn [compression streams]. rewrite write_here,V. auto.
Qed.
Theorem discarded_data p d b w i fin pad pl data :
  unpad true pad pl = Some data ->
  absorb p (Shared d b w) None (HFH2Frames.Data (S i) fin pad pl) =
    inr (Shared d b (Windows (total w - Z.of_nat (length pl)) (credit w)),None).
Proof. intro A. unfold absorb. cbn [step]. now rewrite A. Qed.

Definition state_error who s op :=
  match HFH2State.advance who s Remote op with
  | Some _ => None
  | None => match s with Closed => None | _ => Some (disallowed s) end
  end.
Theorem unlisted_frame who s op :
  s <> Closed -> s <> HalfRemote ->
  (state_error who s op = Some (Connection,ProtocolError) <->
    HFH2State.advance who s Remote op = None).
Proof.
  intros A B. unfold state_error. destruct (HFH2State.advance _ _ _ _);
    destruct s; cbn; intuition congruence.
Qed.

(** Sends cease at reset. Priority and another reset in response to a
    late non-reset frame are distinct exceptions. *)
Definition repeat_reset s op (closed_at now rtt : nat) :=
  s = Closed /\ op <> Reset /\ (closed_at + rtt < now)%nat.
Theorem reset_rules who s op t now rtt :
  HFH2State.advance who s Local Reset = Some Closed ->
  (forall f u, HFH2State.advance who Closed Local f = Some u -> f = Priority) /\
  (repeat_reset Closed op t now rtt <->
    reset_permitted op True (t + rtt < now)%nat False).
Proof.
  intros _. split.
  - intros f u K. exact (proj1 (closed_send _ _ _ K)).
  - unfold repeat_reset,reset_permitted. tauto.
Qed.

(** Same-tick transport pump. A segment is appended exactly once,
    then complete envelopes are processed in order until an incomplete
    suffix or the first framing error. *)
Inductive pump limit : bytes -> list (header * bytes) -> bytes -> option fault -> Prop :=
| EmptyInput x : extract limit x = Incomplete -> pump limit x [] x None
| StopInput x e : extract limit x = Error e -> pump limit x [] x (Some e)
| FullInput x h pl y frames z e : extract limit x = Packet h pl y ->
    pump limit y frames z e -> pump limit x ((h,pl)::frames) z e.
Definition tick limit (time : nat) buffered arriving actions rest failure :=
  exists frames, pump limit (buffered ++ arriving) frames rest failure /\
    actions = (time,arriving) :: map (fun packet => (time,snd packet)) frames.
Theorem pumped limit time buffered arriving actions rest failure :
  tick limit time buffered arriving actions rest failure ->
  Forall (fun a => fst a = time) actions /\
  (failure = None -> extract limit rest = Incomplete) /\
  (forall e, failure = Some e -> extract limit rest = Error e).
Proof.
  intros (frames&P&->). split.
  - constructor; [reflexivity|]. rewrite Forall_forall. intros a I.
    apply in_map_iff in I as (y&<-&_). reflexivity.
  - induction P; intuition congruence.
Qed.

Definition tune w i rate delay reserved budget deadline sent_at :=
  HFH2DetailFlow.RoomForFlight w i rate delay /\ 0 <= reserved /\
  reserved + total w <= budget /\ sent_at <= deadline.
Theorem feasible w i rate delay reserved budget deadline sent_at :
  tune w i rate delay reserved budget deadline sent_at <->
  rate * delay < Z.min (total w) (credit w i) /\ 0 <= reserved /\
  reserved + total w <= budget /\ sent_at <= deadline.
Proof. unfold tune. rewrite HFH2DetailFlow.bottleneck. reflexivity. Qed.

Definition priority_choice signals alternative (better justified : Prop) choice :=
  HFH2DetailFlow.Schedule signals alternative choice /\
  (choice = HFH2DetailFlow.LegacyHints -> ~ better \/ justified) /\
  (alternative = true -> choice = HFH2DetailFlow.Alternative \/ justified).
Theorem alternatives signals better choice :
  priority_choice signals true better False choice <-> choice = HFH2DetailFlow.Alternative.
Proof. unfold priority_choice. split; [tauto|intros ->; cbn; intuition discriminate]. Qed.
Example fallback_hint :
  priority_choice true false False False HFH2DetailFlow.LegacyHints.
Proof. unfold priority_choice. cbn. intuition discriminate. Qed.

(** Error reports select an actual connection fault from this frame.
    A stream-only finding may still be escalated when there is no
    connection finding. *)
Fixpoint first_connection (fs : list fault) : option code :=
  match fs with
  | [] => None
  | (Connection,c)::_ => Some c
  | (Stream,_)::rest => first_connection rest end.
Lemma report_origin fs :
  (first_connection fs = None <-> forall c, ~ In (Connection,c) fs) /\
  (forall c, first_connection fs = Some c -> In (Connection,c) fs).
Proof.
  induction fs as [|[s x] fs [A B]]; [cbn; intuition discriminate|].
  destruct s; cbn.
  - split.
    + rewrite A. split; intros H c.
      * intros [E|I]; [discriminate|exact (H c I)].
      * intros I. apply (H c). auto.
    + intros c E. right. auto.
  - split.
    + split; [discriminate|]. intros H. exfalso. apply (H x). auto.
    + intros c E. injection E as ->. auto.
Qed.
Definition describe (blocks corrupt : bool) local :=
  if blocks || corrupt then Connection else local.
Theorem breaks_connection b c :
  describe b c Stream = Connection <-> b = true \/ c = true.
Proof. destruct b,c; cbn; intuition discriminate. Qed.

Fixpoint last_success (ids : list nat) :=
  match ids with [] => O | i::is' => Nat.max i (last_success is') end.
Lemma upper_bound ids i : In i ids -> (i <= last_success ids)%nat.
Proof. induction ids; cbn; [contradiction|]. intros [-> | I]; [lia|specialize (IHids I); lia]. Qed.
Definition error_exit ids why := [Goaway (last_success ids) why;TcpClose].
Theorem exit_sequence ids why :
  error_exit ids why = [Goaway (last_success ids) why;TcpClose] /\
  truthful (fun i => In i ids) (fun i => In i ids) (HFH2Push.Goaway (last_success ids)).
Proof.
  split; [reflexivity|]. intros i L. cbn [guarantees] in L. split; intro I;
    pose proof (upper_bound _ _ I); lia.
Qed.
Definition report_frame ids fs :=
  match first_connection fs with
  | Some why => error_exit ids why
  | None => [] end.
Theorem actual_connection ids fs c :
  In (Connection,c) fs ->
  exists why, In (Connection,why) fs /\
    report_frame ids fs = [Goaway (last_success ids) why;TcpClose].
Proof.
  intros I. unfold report_frame. destruct (first_connection fs) eqn:E.
  - eexists. split; [exact (proj2 (report_origin fs) _ E)|reflexivity].
  - exfalso. exact (proj1 (proj1 (report_origin fs)) E c I).
Qed.
Inductive phase := Normal | Graceful.
Definition prior_ok phase0 next prior :=
  Forall (fun old => old = next \/ (phase0 = Graceful /\ old = NoError)) prior.
Theorem normal_consistency next prior :
  prior_ok Normal next prior <-> Forall (fun old => old = next) prior.
Proof. unfold prior_ok. rewrite !Forall_forall. split; intros H x I; specialize (H x I); intuition discriminate. Qed.
Definition grace_failure ids why :=
  Goaway (Z.to_nat 2147483647) NoError :: error_exit ids why.
Theorem additional_error ids why :
  prior_ok Graceful why [NoError] /\
  grace_failure ids why =
    [Goaway (Z.to_nat 2147483647) NoError;Goaway (last_success ids) why;TcpClose].
Proof. split; [constructor; auto|reflexivity]. Qed.

(** §5.5. Agreements are keyed by both connection and extension.
    The signal must have occurred in the strict past. *)
Inductive addition := FrameType | SettingKey | ErrorCode | FrameLayout
  | MessageComposition | PseudoField | ExistingState | OtherBreaking.
Definition changes_core a :=
  match a with FrameType | SettingKey | ErrorCode => false | _ => true end.
Record offer := Offer { link : nat; extension_id : nat; positive : bool; moment : nat }.
Definition permitted (signals : list offer) connection id now a (reason : Prop) :=
  changes_core a = false \/ (reason /\
    exists t, (t < now)%nat /\ In (Offer connection id true t) signals).
Theorem prior_agreement signals connection id now a reason :
  changes_core a = true ->
  (permitted signals connection id now a reason <->
    reason /\ exists t, (t < now)%nat /\ In (Offer connection id true t) signals).
Proof. unfold permitted. intros ->. intuition discriminate. Qed.
Theorem no_cross_connection signals connection id now a reason :
  changes_core a = true ->
  Forall (fun s => link s <> connection) signals ->
  ~ permitted signals connection id now a reason.
Proof.
  intros C F P. apply (prior_agreement _ _ _ _ _ _ C) in P as [_ (t&_&I)].
  exact (proj1 (Forall_forall _ _) F _ I eq_refl).
Qed.
Theorem new_elements connection id now :
  permitted [] connection id now FrameType False /\
  permitted [] connection id now SettingKey False /\
  permitted [] connection id now ErrorCode False.
Proof. unfold permitted. cbn. auto. Qed.
Definition supported {A B : Type} (lookup : A -> option B) (enabled : B -> bool) x :=
  match lookup x with
  | Some y => if enabled y then Some y else None
  | None => None end.
Theorem ignore_other {A B} (lookup : A -> option B) enabled x :
  supported lookup enabled x = None <->
  lookup x = None \/ exists y, lookup x = Some y /\ enabled y = false.
Proof.
  unfold supported. destruct (lookup x) as [y|]; [destruct (enabled y) eqn:E|].
  - split; [discriminate|]. intros [F|(z&F&H)]; congruence.
  - split; [eauto|auto].
  - intuition.
Qed.
Theorem unknown_reason n enabled :
  HFH2EnvelopeSignals.registry n = None ->
  supported HFH2EnvelopeSignals.registry enabled n = None /\
  HFH2EnvelopeSignals.interpret n None.
Proof.
  intros N. split; [apply ignore_other; auto|].
  exact (proj1 (HFH2EnvelopeSignals.unsupported_code _ N)).
Qed.

(** Process buffered bytes to the first incomplete input or error.
    The fuel bound follows from consuming nine header bytes per step. *)
Lemma pump_total limit n : forall x, (length x <= n)%nat ->
  exists frames rest err, pump limit x frames rest err.
Proof.
  induction n as [|n I]; intros x B.
  - destruct x; [exists [],[],None; constructor; reflexivity|cbn in B; lia].
  - destruct (extract limit x) as [|f|h pl tail] eqn:E.
    + exists [],x,None. now constructor.
    + exists [],x,(Some f). now constructor.
    + destruct (extracted _ _ _ _ _ E) as (_&_&pre&L&X).
      rewrite X,!length_app in B.
      destruct (I tail ltac:(lia)) as (fs&r&e&P).
      exists ((h,pl)::fs),r,e. econstructor; eauto.
Qed.
Theorem immediate limit time buffered arriving :
  exists actions rest e, tick limit time buffered arriving actions rest e /\
    Forall (fun a => fst a = time) actions /\
    (e = None -> extract limit rest = Incomplete).
Proof.
  destruct (pump_total limit _ (buffered ++ arriving) (Nat.le_refl _)) as (fs&r&e&P).
  set (a := (time,arriving)::map (fun packet => (time,snd packet)) fs).
  assert (T : tick limit time buffered arriving a r e) by (exists fs; auto).
  exists a,r,e. destruct (pumped _ _ _ _ _ _ _ T) as [A [B _]]. auto.
Qed.
Theorem receive_minimum limit a b c ty fl i j k l pl rest :
  let h := receive_header a b c ty fl i j k l in
  capable limit -> size h = Z.of_nat (length pl) -> size h <= 16384 ->
  width h = true -> stream_ok h = true ->
  exists tail r e, pump limit (packet_bytes a b c ty fl i j k l pl ++ rest)
     ((h,pl)::tail) r e /\ pump limit rest tail r e.
Proof.
  intros h C L U W S. destruct (pump_total limit _ rest (Nat.le_refl _)) as (fs&r&e&P).
  exists fs,r,e. split; [eapply FullInput; [apply small_input; eauto|exact P]|assumption].
Qed.

Theorem section_control c f op fs tail :
  section_group c f op fs tail ->
  (exists k, HFH2Fields.layout (HFH2Fields.negotiated c) k fs /\
    HFH2Fields.control c k fs) /\
  (forall i, op = Promise i -> tail = []).
Proof.
  destruct 1 as [st xs I V B|i xs [(m&V&_) _]|m st fin xs es C [V _]|m fin xs es [V _]].
  all: split; [eexists; exact (conj (HFH2Fields.order _ _ _ V) (HFH2Fields.required _ _ _ V))|
    intros; congruence].
Qed.
Theorem group_wire d hist c f op fs tail n a mid z r :
  section_group c f op fs tail -> encode d hist fs (a ++ concat mid ++ z) r ->
  run (decode arbitrary) true d None (transmit_block (S n) op a mid z)
      [(S n,Fields op fs)] (next d r) None /\
  (exists k, HFH2Fields.layout (HFH2Fields.negotiated c) k fs /\
    HFH2Fields.control c k fs) /\ (forall i, op = Promise i -> tail = []).
Proof.
  intros G E. split; [exact (sender_fragments _ _ _ _ _ _ _ _ _ E)|].
  exact (section_control _ _ _ _ _ G).
Qed.

(** The sender's ACK and the decoder's FIFO head refer to the same
    advertised snapshot. The next complete block uses that ceiling. *)
Theorem ack_both who s ps t d hist fs x r writes remote remote' p got :
  after_setting who s ps t d hist fs x r writes ->
  progress (other who) remote (Incoming Ack) [] remote' ->
  awaiting remote = peer (effective t) :: awaiting remote' ->
  accepts p (acknowledge d (HFH2Compression.limit (confirmed remote'))) x got ->
  let v := HFH2Compression.limit (peer (effective t)) in
  (v < HFHpackTable.capacity (current d))%N ->
  writes = [ack_frame;x] /\ starts_update arbitrary x v /\
  plain got = fs /\ next (acknowledge d v) r = next (acknowledge d v) got.
Proof.
  intros E Q R A v L. destruct (ack_fifo _ _ _ _ Q) as [B _]. rewrite R in B.
  injection B as H. rewrite <- H in A.
  destruct (sent_shrink _ _ _ _ _ _ _ _ _ _ E L) as (W&U&_).
  split; [exact W|]. split; [exact U|].
  exact (HFH2Compression.transmit _ _ _ _ _ _ _ (proj1 (proj2 (proj2 E))) A).
Qed.

(** Half-closed receivers can accept a further DATA frame as soon
    as both grants suffice. Only connection credit remains relevant
    for incoming DATA after the stream has closed. *)
Theorem accept_half who w n inc pl :
  0 < inc <= max_window -> credit w (S n) + inc <= max_window ->
  Z.of_nat (length pl) <= total w ->
  Z.of_nat (length pl) <= credit w (S n) + inc ->
  exists w' w'',
    HFH2State.advance who HalfLocal Local Update = Some HalfLocal /\
    apply_update w (S n) inc = MoreCredit w' /\
    HFH2State.advance who HalfLocal Remote (HFH2State.Data false) = Some HalfLocal /\
    sent w' (S n) pl false w''.
Proof.
  intros P B T C. eexists _,_. split; [reflexivity|].
  split; [exact (arbitrary_credit _ _ _ P B)|]. split; [reflexivity|].
  unfold sent,may_send,allowed_data. split; [right|reflexivity].
  cbn [total credit put]. rewrite Nat.eqb_refl. lia.
Qed.

Definition reset_barrier who b i v s t :=
  transition who v b Local i Reset (write b i Closed) /\ barrier who s t.
Theorem ordered_ack who b i v s t op :
  reset_barrier who b i v s t -> op <> Priority ->
  view (write b i Closed) i = Closed /\
  closed_case who (view b i) op (barrier who s t) (FailConnection ProtocolError) /\
  awaiting t = [] /\ confirmed t = advertised t.
Proof. intros [_ B] N. split; [apply write_here|now apply ack_proves_close]. Qed.
Theorem race_discard who old op p s wait f r action :
  after_reset who old op p s wait f r ->
  closed_case who old op False action ->
  action = Discard /\ r = absorb p s wait f.
Proof.
  intros [R E] A. split; [|exact E]. destruct action as [|why]; [reflexivity|].
  destruct why; cbn [closed_case] in A; tauto.
Qed.

(** Combine the parent-stream checks with identifier allocation in
    both stream maps. The sender and receiver see opposite halves. *)
Theorem reserve_both c f sb cb sv cv parent i fs :
  send_promise c f HFH2Push.Server True parent (view sb parent) i (view sb i) fs ->
  receive_slot HFH2Push.Client False False (view cb parent) i (view cb i) ->
  next_id Server (seen sb) i -> next_id Server (seen cb) i ->
  transition Server sv sb Local i HFH2State.Reserve (write sb i ReservedLocal) /\
  transition Client cv cb Remote i HFH2State.Reserve (write cb i ReservedRemote) /\
  view (write sb i ReservedLocal) i = ReservedLocal /\
  view (write cb i ReservedRemote) i = ReservedRemote.
Proof.
  intros (_&_&_&_&(_&_&A)&_) (_&_&_&(_&_&B)) X Y.
  split.
  - split; [constructor|exact I].
    + rewrite A. reflexivity.
    + split; [exact (proj1 (proj1 X))|intros; exact X].
    + exact (proj1 (reserve_exempt _ _ _)).
  - split.
    + split; [constructor|exact I].
      * rewrite B. reflexivity.
      * split; [exact (proj1 (proj1 Y))|intros; exact Y].
      * exact (proj2 (reserve_exempt _ _ _)).
    + split; apply write_here.
Qed.

Theorem finish_over_limit who v b i :
  view b i = HalfLocal -> in_range i ->
  transition who v b Remote i (HFH2State.Data true) (write b i Closed) /\
  active_state (view (write b i Closed) i) = false.
Proof.
  intros H R. split; [|rewrite write_here; reflexivity].
  split; [constructor|exact I]; unfold identifier,space,enters;
    rewrite H; cbn; intuition discriminate.
Qed.

Definition control_updates (b : book) i (w w' : windows) :=
  view b i = HalfLocal /\ w' = w.
Theorem ignore_ended_update who b i w :
  view b i = HalfLocal ->
  HFH2State.advance who (view b i) Remote Update = Some HalfLocal /\
    control_updates b i w w.
Proof. intro E. unfold control_updates. rewrite E. auto. Qed.

(** In-flight updates cannot force a failure. Acknowledgement after
    closure is distinct from an elapsed-time estimate. *)
Theorem flexible_late who old op :
  op = Reset \/ op = Update ->
  closed_case who old op False Discard /\
  ((old = Open \/ old = HalfLocal) ->
    forall action, closed_case who old op False action -> action = Discard).
Proof.
  intros _. split; [exact I|]. intros H [|why] A; [reflexivity|].
  assert (R : race who old op).
  { constructor; [exact H|destruct H as [-> | ->]; reflexivity]. }
  destruct why; cbn [closed_case] in A; tauto.
Qed.


Definition finish_trace phase0 (prior : list (nat * code)) ids reason trace :=
  prior_ok phase0 reason (map snd prior) /\
  Forall (fun p => (last_success ids <= fst p)%nat) prior /\
  trace = map (fun p => Goaway (fst p) (snd p)) prior ++ error_exit ids reason.
Theorem graceful_end ids why high :
  (last_success ids <= high)%nat ->
  finish_trace Graceful [(high,NoError)] ids why (Goaway high NoError :: error_exit ids why).
Proof.
  intros B. split; [constructor; auto|]. split; [|reflexivity].
  constructor; [exact B|constructor].
Qed.
Theorem single_error prior ids reason trace :
  finish_trace Normal prior ids reason trace ->
  Forall (fun p => snd p = reason) prior /\
    exists prefix, trace = prefix ++ [Goaway (last_success ids) reason;TcpClose].
Proof.
  intros (P&_&->). apply normal_consistency in P.
  split; [now rewrite Forall_map in P|eexists; reflexivity].
Qed.
