(** RFC 9113 §§3–6. Connection effects at the seams between the
    SETTINGS parser, frame reader, error handler and stream machine. *)
From Stdlib Require Import List Bool ZArith NArith Lia.
From FvHttp Require Import Bytes Spec HFH2Frames HFH2Push HFH2Control
  HFH2ControlSettings HFH2ControlSync HFH2State HFH2StateErrors
  HFH2StateFlow HFH2Envelope HFHpackWire HFHpackTable HFHpack HFHpackLimits
  HFH2StartCompletion.
From FvHttp Require HFH2DetailFlow HFH2FrameCompletion HFH2Compression HFH2EnvelopeSignals.
Import ListNotations.
Local Open Scope Z_scope.

(** For any sequence, including repeats and extensions, the first
    unsuccessful setting and all earlier effects are identifiable. *)
Lemma first_failure who s ps e :
  apply_all who s ps = ConnectionFailure e <->
  exists prefix key value tail state,
    ps = prefix ++ (key,value)::tail /\ apply_all who s prefix = Applied state /\
    set_one who state (key,value) = ConnectionFailure e.
Proof.
  split.
  - revert s. induction ps as [|[k v] ps I]; intros s H; [discriminate|].
    cbn [apply_all] in H. destruct (set_one who s (k,v)) eqn:E.
    + destruct (I _ H) as (a&j&w&b&t&->&F&G).
      exists ((k,v)::a),j,w,b,t. cbn [apply_all app]. rewrite E. auto.
    + injection H as ->. exists [],k,v,ps,s. auto.
  - intros (a&k&v&b&t&->&A&E). rewrite ordered,A. cbn [apply_all]. now rewrite E.
Qed.

Theorem setting_cause who s k v e :
  set_one who s (k,v) = ConnectionFailure e ->
  ((k = 2 \/ k = 5) /\ e = Protocol) \/
  (k = 4 /\ e = FlowControl).
Proof.
  destruct (in_dec Z.eq_dec k [1;2;3;4;5;6]) as [K|K].
  - destruct s as [[a b c d f g] w]. cbn in K.
    destruct K as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]];
      cbn [set_one peer active]; try discriminate;
      repeat match goal with |- context[if ?q then _ else _] => destruct q end;
      intuition congruence.
  - rewrite (HFH2ControlSettings.unknown _ _ _ v K). discriminate.
Qed.

Inductive result_settings :=
| Await | Aborted (e : error) | Ready (state : session) (writes : list packet) (tail : bytes).
Definition handle who s limit eof input :=
  match read_settings eof limit input with
  | Wait => Await
  | Failed e => Aborted e
  | Read Ack tail =>
    match received s,awaiting s with
    | true,v::vs => Ready (confirm s v vs) [] tail
    | _,_ => Aborted Protocol end
  | Read (Settings ps) tail =>
    match apply_all (other who) (effective s) ps with
    | Applied t => Ready (adopt s t) (if started s then [Ack] else []) tail
    | ConnectionFailure e => Aborted e end
  end.
Theorem setting_protocol who s limit eof input :
  handle who s limit eof input = Aborted Protocol <->
    read_settings eof limit input = Failed Protocol \/
    (exists rest, read_settings eof limit input = Read Ack rest /\
      (received s = false \/ awaiting s = [])) \/
    (exists ps rest prefix key value tail t,
       read_settings eof limit input = Read (Settings ps) rest /\
       ps = prefix ++ (key,value)::tail /\
       apply_all (other who) (effective s) prefix = Applied t /\
       set_one (other who) t (key,value) = ConnectionFailure Protocol /\
       (key = 2 \/ key = 5)).
Proof.
  split.
  - unfold handle. destruct (read_settings _ _ _) as [|e|[ps|] rest] eqn:E;
      try discriminate.
    + injection 1 as ->. auto.
    + destruct (apply_all _ _ _) eqn:A; [discriminate|]. injection 1 as ->.
      apply first_failure in A as (a&k&v&b&t&X&Y&Z).
      right. right. exists ps,rest,a,k,v,b,t. pose proof (setting_cause _ _ _ _ _ Z).
      intuition congruence.
    + intros H. right. left. exists rest. destruct (received s), (awaiting s); intuition discriminate.
  - unfold handle. intros [E|[(r&E&A)|(ps&r&a&k&v&b&t&E&X&Y&Z&_)]];
      rewrite E; [reflexivity| |].
    + destruct (received s),(awaiting s); intuition discriminate.
    + assert (B : apply_all (other who) (effective s) ps = ConnectionFailure Protocol).
      { apply first_failure. exists a,k,v,b,t. auto. }
      now rewrite B.
Qed.

Theorem setting_commit who s limit eof input p tail out t :
  read_settings eof limit input = Read p tail ->
  (handle who s limit eof input = Ready t out tail <->
   progress who s (Incoming p) out t).
Proof.
  intros E. unfold handle. rewrite E. split.
  - destruct p.
    + destruct (apply_all _ _ _) eqn:A; [|discriminate].
      injection 1 as <- <-. now constructor.
    + destruct (received s) eqn:R, (awaiting s) eqn:A; try discriminate.
      injection 1 as <- <-. now constructor.
  - inversion 1; subst.
    + match goal with A : apply_all _ _ _ = _ |- _ => now rewrite A end.
    + match goal with R : received _ = _, A : awaiting _ = _ |- _ => now rewrite R,A end.
Qed.

(** Application decisions read the updated peer snapshot, including
    the complete sequence of shifts of active DATA windows. *)
Record use := Use {
  table_size : N; pushes : bool; opens : bool; count : nat;
  frame_size : Z; start_charge : Z; ongoing : list Z;
  section : list field; effort : attempt }.
Definition respects who t u :=
  let v := peer t in
  (table_size u <= HFH2Compression.limit v)%N /\
  (pushes u = true -> push_allowed who v) /\
  (opens u = true -> may_start v (count u)) /\
  0 <= frame_size u <= max_frame v /\ 0 <= start_charge u <= initial_window v /\
  Forall2 (fun charge available => charge = 0 \/ 0 < charge <= available) (ongoing u) (active t) /\ advisory v (section u) (effort u).
Definition apply_then_send who s limit input tail t out u :=
  handle who s limit false input = Ready t out tail /\ respects who (effective t) u.
Theorem next_write who s limit input ps tail u :
  started s = true -> read_settings false limit input = Read (Settings ps) tail ->
  ((exists t out, apply_then_send who s limit input tail t out u) <->
   exists next, apply_all (other who) (effective s) ps = Applied next /\ respects who next u).
Proof.
  intros B R. split.
  - intros (t&out&H&U). apply (setting_commit _ _ _ _ _ _ _ _ _ R) in H.
    exists (effective t). split; [exact (proj1 (settings_now _ _ _ _ _ H))|exact U].
  - intros (n&A&U). exists (adopt s n),[Ack]. split; [|exact U].
    unfold handle. now rewrite R,A,B.
Qed.

Theorem early_then_adjust tail input ps u :
  read_preface Server false input = Read ps tail ->
  let s := publish HFH2ControlSync.fresh defaults in
  (exists next out, apply_then_send Client s 16384 input tail next out u) <->
  exists settings, apply_all Server HFH2ControlSettings.initial ps = Applied settings /\
    path Client HFH2ControlSync.fresh
      [(Advertise [],[Settings []]);(SendOther,[]);(Incoming (Settings ps),[Ack])]
      (adopt s settings) /\ respects Client settings u.
Proof.
  intros P s. destruct (preface_exact _ _ _ _ _ P) as (x&X&K).
  change (input = x) in X. subst x.
  rewrite (next_write Client s _ _ _ _ _ eq_refl K).
  split.
  - intros (t&A&R). exists t. split; [exact A|].
    split; [exact (proj1 (early_application Client ps t A))|exact R].
  - intros (t&A&_&R). exists t. auto.
Qed.

(** The handler is invoked after SETTINGS identification. The general
    reader covers short headers, wrong stream, declared length, ACK
    size and EOF. Setting failures preserve the more specific code. *)
Theorem parameter_error who s limit eof input ps rest e :
  read_settings eof limit input = Read (Settings ps) rest ->
  apply_all (other who) (effective s) ps = ConnectionFailure e ->
  handle who s limit eof input = Aborted e /\
  (e = Protocol \/ e = FlowControl) /\
  forall out t, ~ progress who s (Incoming (Settings ps)) out t.
Proof.
  intros K A. split; [unfold handle; now rewrite K,A|]. split.
  - apply first_failure in A as (a&k&v&b&t&_&_&F).
    pose proof (setting_cause _ _ _ _ _ F). tauto.
  - exact (fault_stops _ _ _ _ A).
Qed.
Theorem setting_wire_failure who s limit eof input e :
  read_settings eof limit input = Failed e -> handle who s limit eof input = Aborted e.
Proof. intro E. unfold handle. now rewrite E. Qed.

(** Failures detected after padding removal and before HPACK.
    Invalid padding itself retains its protocol error. *)
Definition reject last h f :=
  match f with
  | (Connection,why) => [Goaway last why;TcpClose]
  | (Stream,why) => [Rst (Z.to_nat (sid h)) why] end.
Definition read_packet limit last h pl :=
  match check limit h with
  | Some f => reject last h f
  | None => match to_block true h pl with
            | inl f => reject last h f | inr _ => [] end end.
Theorem size_first limit last h pl :
  stream_ok h = true -> limit < size h \/ width h = false ->
  read_packet limit last h pl = reject last h (size_scope h,FrameSizeError).
Proof.
  intros I [L|W]; unfold read_packet.
  - now rewrite (too_large _ _ I L).
  - unfold check. rewrite I,W,orb_true_r. reflexivity.
Qed.
Theorem missing_priority limit last h pl unpadded :
  check limit h = None -> kind h = 1 -> has_priority h = true ->
  unpad true (padded h) pl = Some unpadded -> (length unpadded < 5)%nat ->
  read_packet limit last h pl = [Goaway last FrameSizeError;TcpClose].
Proof.
  intros C K P U L. unfold read_packet,to_block,strip_priority. rewrite C,K,U,P.
  destruct unpadded as [|a [|b [|c [|d [|e xs]]]]]; try reflexivity. cbn in L. lia.
Qed.
Theorem missing_promised_id limit last h pl unpadded :
  check limit h = None -> kind h = 5 ->
  unpad true (padded h) pl = Some unpadded -> (length unpadded < 4)%nat ->
  read_packet limit last h pl = [Goaway last FrameSizeError;TcpClose].
Proof.
  intros C K U L. unfold read_packet,to_block. rewrite C,K,U.
  destruct unpadded as [|a [|b [|c [|d xs]]]]; try reflexivity. cbn in L. lia.
Qed.

(** A stream's reset history includes the peer queue. The old queue
    is consumed in order and never delivered to the application.
    The parser is total even on malformed input, which terminates
    processing instead of being misclassified as a harmless discard. *)
Inductive queued :=
| Encoded (f : frame)
| Credit (inc : Z)
| StreamPriority
| StreamReset
| UnknownType.
Definition frame_of i q :=
  match q with Encoded f => f | _ => Other i end.
Definition backlog p i s wait q := absorb p s wait (frame_of i q).
Inductive outcome :=
| Drained (s : shared) (wait : option pending)
| Broken (e : HFH2Frames.fault).
Fixpoint drain p i s wait qs :=
  match qs with
  | [] => Drained s wait
  | q::rest =>
    match backlog p i s wait q with
    | inl e => Broken e
    | inr (next,w) => drain p i next w rest end end.
Inductive trace_event :=
| Queued (i : nat) (q : queued)
| ResetSent (i : nat)
| ResetSeen (i : nat)
| Received (i : nat) (q : queued)
| SettingSent (ps : list parameter)
| SettingSeen (ps : list parameter)
| EchoSent | EchoSeen.
Definition resetting i qs :=
  map (Queued i) qs ++ [ResetSent i;ResetSeen i] ++ map (Received i) qs.
Definition actual_reset who v b i p d w qs trace result :=
  transition who v b Local i Reset (write b i Closed) /\
  trace = resetting i qs /\
  result = drain p i (Shared d (write b i Closed) w) None qs.
Theorem queue_preserved who v b i p d w qs trace result :
  actual_reset who v b i p d w qs trace result ->
  view (write b i Closed) i = Closed /\
  trace = map (Queued i) qs ++ [ResetSent i;ResetSeen i] ++ map (Received i) qs /\
  result = drain p i (Shared d (write b i Closed) w) None qs.
Proof. intros (_&->&->). split; [apply write_here|auto]. Qed.
Theorem queue_possible who v b i p d w qs :
  transition who v b Local i Reset (write b i Closed) ->
  exists trace result, actual_reset who v b i p d w qs trace result.
Proof. intro K. eexists _,_. unfold actual_reset. eauto. Qed.

(** Only stream-associated controls occur in this queue. On a reset
    stream WINDOW_UPDATE affects neither the stream nor connection
    credit, repeated resets do not elicit a reset. Every control is
    still checked for forbidden interleaving. *)
Theorem ignore_control p i s q :
  (forall f, q <> Encoded f) ->
  backlog p i s None q = inr (s,None) /\
  forall wait, backlog p i s (Some wait) q = inl HFH2Frames.ProtocolError.
Proof.
  destruct s,q; intros H; try (exfalso; exact (H f eq_refl)); split; reflexivity.
Qed.
Theorem queued_data p n d b w fin pad pl data qs :
  unpad true pad pl = Some data ->
  drain p (S n) (Shared d b w) None
    (Encoded (HFH2Frames.Data (S n) fin pad pl)::qs) =
  drain p (S n) (Shared d b (Windows (total w - Z.of_nat (length pl)) (credit w))) None qs.
Proof.
  intros U. cbn [drain]. unfold backlog. cbn [frame_of]. now rewrite (discarded_data p d b w n fin pad pl data U).
Qed.
Theorem queued_promise p d b w n id x r qs :
  accepts p d x r ->
  drain p (S n) (Shared d b w) None (Encoded (First (S n) (Promise id) true x)::qs) =
  drain p (S n) (Shared (next d r) (write b id ReservedRemote) w) None qs.
Proof.
  intros [_ A]. cbn [drain]. unfold backlog,absorb. cbn [frame_of step block compression].
  unfold decode. now rewrite A.
Qed.

(** SETTINGS sent after reset. All earlier stream frames have been
    drained before the ACK can be observed in this FIFO history. *)
Definition synchronized who v b i p d w qs s remote ps final trace :=
  exists prefix after u t out,
    actual_reset who v b i p d w qs prefix (Drained after None) /\
    awaiting s = [] /\ received s = true /\ started remote = true /\
    progress who s (Advertise ps) out u /\
    progress (other who) remote (Incoming (Settings ps)) [Ack] t /\
    progress who u (Incoming Ack) [] final /\
    trace = prefix ++ [SettingSent ps;SettingSeen ps;EchoSent;EchoSeen].
Theorem ack_after_reset who v b i p d w qs s remote ps final trace op :
  synchronized who v b i p d w qs s remote ps final trace ->
  op <> Priority ->
  trace = map (Queued i) qs ++ [ResetSent i;ResetSeen i] ++ map (Received i) qs ++
    [SettingSent ps;SettingSeen ps;EchoSent;EchoSeen] /\
  closed_case who (view b i) op (barrier who s final) (FailConnection ProtocolError) /\
  awaiting final = [] /\ confirmed final = advertised final.
Proof.
  intros (prefix&after&u&t&out&(R&X&D)&A&B&C&P&Q&K&->) N.
  split; [rewrite X; unfold resetting; now rewrite <- !app_assoc|].
  apply ack_proves_close; [|assumption]. split; [exact A|]. split; [exact B|].
  exists ps,u,out. auto.
Qed.
Theorem in_flight_obligation who v b i p d w qs trace result fin decision :
  actual_reset who v b i p d w qs trace result ->
  (view b i = Open \/ view b i = HalfLocal) ->
  closed_case who (view b i) (HFH2State.Data fin) False decision ->
  decision = Discard /\
  result = drain p i (Shared d (write b i Closed) w) None qs.
Proof.
  intros (_&_&R) S A. split; [|exact R].
  assert (X : race who (view b i) (HFH2State.Data fin)).
  { constructor; [exact S|destruct S as [-> | ->]; reflexivity]. }
  destruct decision as [|why]; [reflexivity|].
  destruct why; cbn [closed_case] in A; tauto.
Qed.

(** §6.1 combined with the more specific §5.1 rules. A closed
    stream may have been reset with frames in flight. Start with
    the ordinary stream fault, then apply the permitted escalation
    or the explicit in-flight exception. *)
Inductive reaction := AcceptData | DropData | Signal (f : fault).
Definition data_decision s (queued_before : bool) :=
  match s with
  | Open | HalfLocal => AcceptData
  | Closed => if queued_before then DropData else Signal (Connection,StreamClosed)
  | _ => Signal (disallowed s) end.
Theorem data_effect who v b i fin pending :
  view b i <> Open -> view b i <> HalfLocal -> view b i <> Closed ->
  exists f, data_decision (view b i) pending = Signal f /\
    unexpected who v b i (HFH2State.Data fin) f /\ covers (Stream,StreamClosed) f.
Proof.
  intros O L C. exists (disallowed (view b i)). split.
  - destruct (view b i); try contradiction; reflexivity.
  - exact (HFH2FrameCompletion.data_fault _ _ _ _ _ O L C).
Qed.
Theorem closed_reaction who v b i p d w q qs trace result fin :
  actual_reset who v b i p d w (q::qs) trace result ->
  (view b i = Open \/ view b i = HalfLocal) ->
  data_decision (view (write b i Closed) i) true = DropData /\
  data_decision Closed false = Signal (Connection,StreamClosed) /\
  (forall decision, closed_case who (view b i) (HFH2State.Data fin) False decision ->
    decision = Discard) /\
  result = drain p i (Shared d (write b i Closed) w) None (q::qs).
Proof.
  intros R X. rewrite write_here. split; [reflexivity|]. split; [reflexivity|].
  split.
  - intros z H. exact (proj1 (in_flight_obligation _ _ _ _ _ _ _ _ _ _ _ _ R X H)).
  - exact (proj2 (proj2 R)).
Qed.

(** A per-connection switch point is agreed before either endpoint
    acts. The two offers are positive, scoped to the identifier, and
    observed before the switch, even when the first use is later. *)
Record agreement := Agreement {
  client_signals : list offer; server_signals : list offer;
  activation : nat }.
Definition on_at signals conn id at_tick :=
  exists t, (t < at_tick)%nat /\ In (Offer conn id true t) signals.
Definition live a conn id now :=
  on_at (client_signals a) conn id (activation a) /\
  on_at (server_signals a) conn id (activation a) /\ (activation a <= now)%nat.
Definition allowed_change who a conn id now change (why : Prop) :=
  let theirs := match who with Client => server_signals a | Server => client_signals a end in
  permitted theirs conn id now change why /\ (changes_core change = true -> live a conn id now).
Theorem coordinated who a conn id now change why :
  changes_core change = true ->
  (allowed_change who a conn id now change why <-> why /\ live a conn id now).
Proof.
  intros C. unfold allowed_change. rewrite prior_agreement by exact C.
  split; [tauto|]. intros [Y L]. split; [|auto]. split; [exact Y|].
  destruct L as [(u&U&X) [(v&V&R) B]]. destruct who.
  - exists v. split; [lia|assumption].
  - exists u. split; [lia|assumption].
Qed.
Theorem shared_switch a conn id now change why :
  changes_core change = true ->
  (allowed_change Client a conn id now change why <->
   allowed_change Server a conn id now change why).
Proof. intro C. now rewrite !coordinated by exact C. Qed.

(** A same-tick driver. Process the complete envelope before requesting
    the next one, with the updated state. On a fatal error the rest
    remains unread. The driver is parametric in endpoint semantics. *)
Section Driver.
Context {T : Type}.
Variable react : T -> header -> bytes -> option T.
Inductive process (limit : Z) (time : nat) : T -> bytes ->
    list (nat * header * bytes) -> option T -> bytes -> Prop :=
| NeedMore s input :
    extract limit input = Incomplete -> process limit time s input [] (Some s) input
| Bad s input e :
    extract limit input = Error e -> process limit time s input [] None input
| Stop s input h pl rest :
    extract limit input = Packet h pl rest -> react s h pl = None ->
    process limit time s input [(time,h,pl)] None rest
| Continue s input h pl rest u log final tail :
    extract limit input = Packet h pl rest -> react s h pl = Some u ->
    process limit time u rest log final tail ->
    process limit time s input ((time,h,pl)::log) final tail.

Lemma drive_total n limit time : forall s input, (length input <= n)%nat ->
  exists log result tail, process limit time s input log result tail.
Proof.
  induction n as [|n I]; intros s input L.
  - destruct input; [exists [],(Some s),[]; constructor; reflexivity|cbn in L; lia].
  - destruct (extract limit input) as [|e|h pl rest] eqn:E.
    + exists [],(Some s),input. now constructor.
    + exists [],None,input. econstructor; eauto.
    + destruct (react s h pl) as [u|] eqn:R.
      * destruct (extracted _ _ _ _ _ E) as (_&_&a&A&X). rewrite X,!length_app in L.
        destruct (I u rest ltac:(lia)) as (log&r&t&P).
        exists ((time,h,pl)::log),r,t. eapply Continue; eauto.
      * exists [(time,h,pl)],None,rest. now apply Stop.
Qed.
Theorem no_delay limit time s buffered arriving :
  exists log final tail,
    process limit time s (buffered ++ arriving) log final tail /\
    Forall (fun e => fst (fst e) = time) log /\
    (forall u, final = Some u -> extract limit tail = Incomplete).
Proof.
  destruct (drive_total _ limit time s (buffered ++ arriving) (Nat.le_refl _)) as (l&r&t&P).
  exists l,r,t. split; [exact P|]. generalize dependent (buffered ++ arriving).
  intros input P. induction P.
  - split; [constructor|auto].
  - split; [constructor|discriminate].
  - split; [repeat constructor|discriminate].
  - destruct IHP as [A B]. split; [constructor; auto|exact B].
Qed.
End Driver.
Definition react_update (otherwise : windows -> header -> bytes -> option windows) w h pl :=
  if kind h =? 8 then
    match HFH2StateFlow.update w (Z.to_nat (sid h)) pl with
    | MoreCredit u => Some u
    | Reject (Connection,_) => None
    | Reject (Stream,_) => Some w end
  else otherwise w h pl.
Theorem credit_before_next otherwise w h pl input rest limit time log final tail u :
  extract limit input = Packet h pl rest -> kind h = 8 ->
  HFH2StateFlow.update w (Z.to_nat (sid h)) pl = MoreCredit u ->
  process (react_update otherwise) limit time w input log final tail ->
  exists events, log = (time,h,pl)::events /\
    process (react_update otherwise) limit time u rest events final tail.
Proof.
  intros E K U P.
  assert (A : react_update otherwise w h pl = Some u).
  { unfold react_update. now rewrite K,Z.eqb_refl,U. }
  inversion P; subst; try congruence.
  all: match goal with F : extract _ _ = Packet _ _ _ |- _ =>
      rewrite E in F; injection F as <- <- <- end.
  all: try congruence. eexists. split; [reflexivity|]. congruence.
Qed.

(** A policy for a resource-constrained hop. Grant back exactly
    what was consumed on both ledgers on the current tick. Incoming
    and outstanding data share the same budget. *)
Definition replenished w i amount :=
  put (Windows (total w + amount) (credit w)) i (credit w i + amount).
Definition return_now w n amount (time : nat) events :=
  exists mid,
    apply_update w O amount = MoreCredit mid /\
    apply_update mid (S n) amount = MoreCredit (replenished w (S n) amount) /\
    events = [(time,O,amount);(time,S n,amount)].
Theorem balanced w n amount buffered other budget rate delay time :
  0 < amount <= buffered -> 0 <= other ->
  0 <= total w -> 0 <= credit w (S n) ->
  total w + buffered + other <= budget -> budget <= max_window ->
  credit w (S n) + amount <= max_window ->
  exists events, return_now w n amount time events /\
    let u := replenished w (S n) amount in
    total u + (buffered - amount) + other <= budget /\
    (HFH2DetailFlow.RoomForFlight u (S n) rate delay <->
      rate * delay < Z.min (total w) (credit w (S n)) + amount).
Proof.
  intros A B C D E F G. eexists. split.
  - unfold return_now. eexists. split.
    + apply any_connection_credit; lia.
    + split; [apply arbitrary_credit; cbn [credit]; lia|reflexivity].
  - cbn zeta. rewrite HFH2DetailFlow.bottleneck. unfold replenished.
    cbn [put total credit]. rewrite Nat.eqb_refl. lia.
Qed.

(** §6.8. A protected store with a single reference monitor for
    every access path. An attempt contributes exactly one observation,
    including denial. A payload cannot be learnt by comparing denials. *)
Inductive channel := Console | Archive | Backup | RawMedia.
Record attempt_read := ReadAs { principal : nat; via : channel }.
Definition inspect (acl : nat -> bool) (secret : bytes) a :=
  if acl (principal a) then Some secret else None.
Definition observations acl secret attempts := map (inspect acl secret) attempts.
Definition audit acl (secret : bytes) attempts :=
  map (fun a => (principal a,secret)) (filter (fun a => acl (principal a)) attempts).
Definition persist (acl : nat -> bool) pl attempts observed log :=
  exists g, HFH2EnvelopeSignals.parse_notice pl = Some g /\
    observed = observations acl (HFH2EnvelopeSignals.debug g) attempts /\
    log = audit acl (HFH2EnvelopeSignals.debug g) attempts.
Theorem all_reads acl pl attempts observed log :
  persist acl pl attempts observed log ->
  length observed = length attempts /\
  HFH2FrameCompletion.authorized_debug (fun i => acl i = true) log /\
  forall n a, nth_error attempts n = Some a ->
    (nth_error observed n = Some None <-> acl (principal a) = false) /\
    (forall data, nth_error observed n = Some (Some data) ->
      In (principal a,data) log /\ acl (principal a) = true).
Proof.
  intros (g&_&->&->). unfold observations,audit. split; [apply length_map|].
  split.
  - intros i data I. apply in_map_iff in I as (a&E&I). injection E as <- <-.
    exact (proj2 (proj1 (filter_In _ _ _) I)).
  - intros n a N. rewrite nth_error_map,N. cbn [option_map]. unfold inspect.
    destruct (acl (principal a)) eqn:A.
    + split; [intuition discriminate|]. intros data E. injection E as <-.
      split; [apply in_map_iff; exists a; split; [reflexivity|]; apply filter_In; split; [eapply nth_error_In; eauto|assumption]|auto].
    + intuition discriminate.
Qed.
Theorem no_leak acl attempts pl pl' seen log seen' log' :
  Forall (fun a => acl (principal a) = false) attempts ->
  persist acl pl attempts seen log -> persist acl pl' attempts seen' log' ->
  seen = seen' /\ log = [] /\ log' = [].
Proof.
  intros D (g&_&->&->) (h&_&->&->). unfold observations,audit.
  induction D as [|a xs A _ [L [M N]]]; [auto|].
  cbn [map inspect filter]. rewrite A,L,M,N. unfold inspect. now rewrite A.
Qed.
Theorem log_complete acl secret attempts :
  length (audit acl secret attempts) =
    length (filter (fun a => acl (principal a)) attempts).
Proof. apply length_map. Qed.

(** Verification on a complete declared SETTINGS header. *)
Theorem truncated_setting who s limit a b c fl i j k l body :
  stream_id i j k l = 0 ->
  ((limit <? u24 a b c) || negb (u24 a b c mod 6 =? 0) ||
   (Z.odd (u8 fl) && negb (u24 a b c =? 0))) = false ->
  (length body < Z.to_nat (u24 a b c))%nat ->
  handle who s limit true (a::b::c::x04::fl::i::j::k::l::body) = Aborted Protocol.
Proof.
  intros I W L. apply setting_wire_failure.
  exact (HFH2FrameCompletion.truncated true limit a b c fl i j k l body I W L).
Qed.
Theorem short_setting who s limit w :
  (length w < 9)%nat -> handle who s limit true w = Aborted Protocol.
Proof. intro L. apply setting_wire_failure. now apply HFH2FrameCompletion.incomplete_header. Qed.

(** The full field-block parser can span as many queued frames as
    needed. Its completed events fold left over stream and credit
    state without a delivery event. *)
Definition discard (pair : book * windows) ev :=
  discard_item (fst pair) (snd pair) (Some ev).
Theorem drain_run p i d pending frames events u final :
  run (decode p) true d pending frames events u final ->
  forall b w qs,
  drain p i (Shared d b w) pending (map Encoded frames ++ qs) =
    let '(b',w') := fold_left discard events (b,w) in
    drain p i (Shared u b' w') final qs.
Proof.
  induction 1 as [ctx waiting|t wait f t' wait' item fs xs u v A P IH]; intros b w qs.
  - reflexivity.
  - cbn [map app drain]. unfold backlog,absorb. cbn [frame_of compression streams balance].
    rewrite A. destruct item as [ev|].
    + cbn [fold_left]. unfold discard. cbn [fst snd].
      destruct (discard_item b w (Some ev)). apply IH.
    + apply IH.
Qed.

Definition on_stream i q :=
  match frame_of i q with
  | First j _ _ _ | More j _ _ | HFH2Frames.Data j _ _ _ | Other j => j = i end.
Definition flight who v b i p d w qs trace result :=
  Forall (on_stream i) qs /\ (view b i = Open \/ view b i = HalfLocal) /\
    actual_reset who v b i p d w qs trace result.
Theorem flight_state who v b i p d w fs trace result events u final :
  flight who v b i p d w (map Encoded fs) trace result ->
  run (decode p) true d None fs events u final ->
  trace = resetting i (map Encoded fs) /\
  result = let '(b',w') := fold_left discard events (write b i Closed,w) in
    Drained (Shared u b' w') final.
Proof.
  intros (_&_&_&X&->) P. split; [exact X|].
  pose proof (drain_run _ i _ _ _ _ _ _ P (write b i Closed) w []) as R.
  rewrite app_nil_r in R. rewrite R. destruct (fold_left _ _ _). reflexivity.
Qed.

Theorem queued_closed_data who v b n p d w fin pad pl data qs trace result :
  let i := S n in
  flight who v b i p d w (Encoded (HFH2Frames.Data i fin pad pl)::qs) trace result ->
  unpad true pad pl = Some data ->
  data_decision (view (write b i Closed) i) true = DropData /\
  result = drain p i (Shared d (write b i Closed)
    (Windows (total w - Z.of_nat (length pl)) (credit w))) None qs.
Proof.
  intros i (_&S&R) U. destruct (closed_reaction _ _ _ _ _ _ _ _ _ _ _ fin R S)
    as (D&_&_&X). split; [exact D|]. rewrite X. now apply queued_data with (data:=data).
Qed.

Theorem closed_without_race :
  data_decision Closed false = Signal (Connection,StreamClosed) /\
    covers (Stream,StreamClosed) (Connection,StreamClosed).
Proof. cbn [covers data_decision]. auto. Qed.

(** Every non-PRIORITY operation can use the subsequent SETTINGS
    confirmation as a barrier. The frame under review follows the
    observed ACK rather than one of the drained entries. *)
Theorem post_confirmation who v b i p d w qs s remote ps final trace fin :
  synchronized who v b i p d w qs s remote ps final trace ->
  exists before, trace = before ++ [EchoSeen] /\
    In (ResetSent i) before /\ In (ResetSeen i) before /\
    closed_case who (view b i) (HFH2State.Data fin) (barrier who s final)
      (FailConnection ProtocolError) /\
    covers (Stream,StreamClosed) (Connection,ProtocolError).
Proof.
  intro H. destruct (ack_after_reset _ _ _ _ _ _ _ _ _ _ _ _ _ (HFH2State.Data fin) H
    ltac:(discriminate)) as (E&C&_).
  exists (map (Queued i) qs ++ [ResetSent i;ResetSeen i] ++
    map (Received i) qs ++ [SettingSent ps;SettingSeen ps;EchoSent]).
  split; [rewrite E,<- !app_assoc; reflexivity|].
  rewrite !in_app_iff. cbn [In covers]. tauto.
Qed.

(** The complete access log stays behind the same guard as the
    diagnostic payload. Public metadata never contains those bytes. *)
Definition expose_log (acl : nat -> bool) (a : attempt_read) (log : list (nat * bytes)) :=
  if acl (principal a) then Some log else None.
Theorem archive_denied acl pl attempts seen log a :
  persist acl pl attempts seen log -> acl (principal a) = false ->
  expose_log acl a log = None /\
  forall n, nth_error attempts n = Some a -> nth_error seen n = Some None.
Proof.
  intros P N. split; [unfold expose_log; now rewrite N|].
  intros n A. exact (proj2 (proj1 (proj2 (proj2 (all_reads _ _ _ _ _ P)) n a A)) N).
Qed.
Theorem archive_available acl pl attempts seen log a :
  persist acl pl attempts seen log -> acl (principal a) = true ->
  expose_log acl a log = Some log /\
  forall n, nth_error attempts n = Some a ->
    exists data, nth_error seen n = Some (Some data) /\ In (principal a,data) log.
Proof.
  intros P Y. split; [unfold expose_log; now rewrite Y|].
  intros n A. pose proof (all_reads _ _ _ _ _ P) as (_&_&K).
  destruct P as (g&_&->&_). specialize (K n a A). unfold observations in *.
  rewrite nth_error_map,A in *. cbn [option_map] in *. unfold inspect in *. rewrite Y in *.
  eexists. split; [reflexivity|exact (proj1 (proj2 K _ eq_refl))].
Qed.

(** Interpret each successfully parsed parameter failure as a
    connection fault. The frame-size and window exceptions keep their
    specific codes. *)
Definition fault_of e : fault :=
  (Connection, match e with
   | Protocol => ProtocolError | FrameSize => FrameSizeError | FlowControl => FlowError
   | Compression => OtherCode 9 | SettingsTimeout => OtherCode 4 end).
Definition report_setting last h outcome :=
  match outcome with Aborted e => reject last h (fault_of e) | _ => [] end.
Theorem protocol_exit who s limit eof input last h :
  report_setting last h (handle who s limit eof input) =
      [Goaway last ProtocolError;TcpClose] <->
    handle who s limit eof input = Aborted Protocol.
Proof.
  destruct (handle _ _ _ _ _) as [|[]|]; split; try discriminate; reflexivity.
Qed.
Theorem ready_case who v b i p d w qs :
  Forall (on_stream i) qs ->
  (view b i = Open \/ view b i = HalfLocal) ->
  transition who v b Local i Reset (write b i Closed) ->
  exists trace result, flight who v b i p d w qs trace result.
Proof.
  intros A B K. destruct (queue_possible _ _ _ _ p d w qs K) as (trace&r&H).
  exists trace,r. unfold flight. auto.
Qed.

(** A multi-fragment promise has the same table and reservation
    effects as a single complete promise on this reset stream. *)
Theorem fragmented_promise p d b w n a mid z id u fs :
  decode p d (a ++ concat mid ++ z) = Some (u,fs) ->
  drain p (S n) (Shared d b w) None
    (map Encoded (First (S n) (Promise id) false a ::
      HFH2FrameCompletion.continuations (S n) mid z)) =
    Drained (Shared u (write b id ReservedRemote) w) None.
Proof.
  intro D. pose proof (HFH2FrameCompletion.arbitrary_fragments (decode p) true d n
    (Promise id) a mid z u fs D) as R.
  pose proof (drain_run _ (S n) _ _ _ _ _ _ R b w []) as Q.
  rewrite app_nil_r in Q. exact Q.
Qed.
