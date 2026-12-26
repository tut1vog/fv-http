(** RFC 9113 §§5.1, 5.4, 5.5. The fault prescribed at a stream state
    and the choice of how to report it are different decisions. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes HFH2Frames HFH2Push HFH2Control HFH2ControlSettings HFH2State.
Import ListNotations.

Inductive scope := Stream | Connection.
Inductive code := ProtocolError | StreamClosed | Refused | FlowError
                | FrameSizeError | InternalError | NoError | OtherCode (n : nat).
Definition fault := (scope * code)%type.

Definition disallowed s :=
  match s with HalfRemote => (Stream,StreamClosed) | _ => (Connection,ProtocolError) end.

(** [unexpected] is for new stream IDs and active, non-closed streams.
    Already closed streams use the late-frame rules below. *)
Inductive unexpected who v b i op : fault -> Prop :=
| WrongState :
    view b i <> Closed -> advance who (view b i) Remote op = None ->
    unexpected who v b i op (disallowed (view b i))
| WrongIdentifier t :
    advance who (view b i) Remote op = Some t -> ~ identifier who Remote b i t ->
    unexpected who v b i op (Connection,ProtocolError)
| OverLimit t why :
    advance who (view b i) Remote op = Some t -> identifier who Remote b i t ->
    ~ space v b i t -> (why = ProtocolError \/ why = Refused) ->
    unexpected who v b i op (Stream,why)
| OpeningLimit t why :
    advance who (view b i) Remote op = Some t -> identifier who Remote b i t ->
    ~ activation who v b Remote i op -> (why = ProtocolError \/ why = Refused) ->
    unexpected who v b i op (Stream,why).

Theorem no_step_on_error who v b i op f :
  unexpected who v b i op f -> forall next, ~ transition who v b Remote i op next.
Proof.
  intros E next [T P]. inversion T as [t A I S]; subst.
  inversion E; subst; congruence.
Qed.

Theorem bad_idle who v b i op :
  view b i = Idle -> op <> Priority -> op <> Reserve ->
  (forall e, op <> Headers e) -> unexpected who v b i op (Connection,ProtocolError).
Proof.
  intros H P R N. replace (Connection,ProtocolError) with (disallowed (view b i))
    by (rewrite H; reflexivity).
  apply WrongState; rewrite H; [discriminate|].
  destruct op; try reflexivity; try contradiction. exfalso. eapply N. reflexivity.
Qed.

Theorem no_idle_server_headers v b i e :
  view b i = Idle -> unexpected Client v b i (Headers e) (Connection,ProtocolError).
Proof.
  intros H. replace (Connection,ProtocolError) with (disallowed (view b i))
    by (rewrite H; reflexivity).
  apply WrongState; rewrite H; [discriminate|reflexivity].
Qed.

Theorem reserved_local_error who v b i op :
  view b i = ReservedLocal -> op <> Reset -> op <> Update -> op <> Priority ->
  unexpected who v b i op (Connection,ProtocolError).
Proof.
  intros H R U P. replace (Connection,ProtocolError) with (disallowed (view b i))
    by (rewrite H; reflexivity).
  apply WrongState; rewrite H; [discriminate|]. destruct op; try contradiction; reflexivity.
Qed.

Theorem reserved_remote_error who v b i op :
  view b i = ReservedRemote -> op <> Reset -> op <> Priority ->
  (forall e, op <> Headers e) -> unexpected who v b i op (Connection,ProtocolError).
Proof.
  intros H R P N. replace (Connection,ProtocolError) with (disallowed (view b i))
    by (rewrite H; reflexivity).
  apply WrongState; rewrite H; [discriminate|].
  destruct op; try contradiction; try reflexivity. exfalso. eapply N. reflexivity.
Qed.

Theorem after_remote_end who v b i op :
  view b i = HalfRemote -> op <> Update -> op <> Priority -> op <> Reset ->
  unexpected who v b i op (Stream,StreamClosed).
Proof.
  intros H U P R. replace (Stream,StreamClosed) with (disallowed (view b i))
    by (rewrite H; reflexivity).
  apply WrongState; rewrite H; [discriminate|]. destruct op; try contradiction; reflexivity.
Qed.

Theorem over_limit_choice who v b i op t :
  advance who (view b i) Remote op = Some t -> identifier who Remote b i t ->
  ~ space v b i t ->
  unexpected who v b i op (Stream,ProtocolError) /\
  unexpected who v b i op (Stream,Refused).
Proof. intros A I L. split; eapply OverLimit; eauto. Qed.

(** Late frames after local reset. The observer supplies three concrete
    effects when applicable: HPACK updated, reservation recorded, and
    DATA payload charged against the connection window. *)
Record effects := Effects {
  decoded : Prop;
  reserved : nat -> Prop;
  charged : nat -> Prop
}.
Definition minimal e a :=
  match e with
  | Fields (HFH2Frames.Headers _) _ => decoded a
  | Fields (Promise id) _ => decoded a /\ reserved a id
  | Payload _ _ n => charged a n
  | Management => True
  end.

Inductive closed_result := Discard | FailConnection (reason : code).
Definition late (op : operation) (could_precede_reset evidence : Prop) e a result :=
  match result with
  | Discard => minimal e a
  | FailConnection why =>
      ~ could_precede_reset /\ op <> Priority /\ op <> Update /\
      ((why = StreamClosed /\ op <> Reset) \/ (why = ProtocolError /\ evidence))
  end.

Theorem in_flight op evidence e a result :
  late op True evidence e a result -> result = Discard /\ minimal e a.
Proof. destruct result; cbn [late]; tauto. Qed.

Theorem promise_after_reset op evidence id fs a result :
  late op True evidence (Fields (Promise id) fs) a result ->
  result = Discard /\ decoded a /\ reserved a id.
Proof. apply in_flight. Qed.

Theorem charge_after_reset fin evidence d n a result :
  late (Data fin) True evidence (Payload fin d n) a result -> charged a n.
Proof. intros H. exact (proj2 (in_flight _ _ _ _ _ H)). Qed.

Theorem late_update p ev e a result : late Update p ev e a result -> result = Discard.
Proof. destruct result; [auto|]. intros [_ [_ [N _]]]. contradiction. Qed.

Definition timer_evidence (timer_used justified : Prop) := timer_used -> justified.

Example closed_choices e a : minimal e a ->
  late (Data true) False True e a Discard /\
  late (Data true) False True e a (FailConnection StreamClosed) /\
  late (Data true) False True e a (FailConnection ProtocolError).
Proof. cbn [late]. intuition discriminate. Qed.

(** §5.4. The input set is for one offending frame. Stream errors can
    be escalated, connection errors cannot be downgraded. *)
Definition covers (original reported : fault) :=
  let '(s,c) := original in
  let '(t,d) := reported in
  (s = t \/ t = Connection) /\ (d = c \/ d = ProtocolError \/ d = InternalError).

Definition by_scope (s : scope) (fs : list fault) := filter (fun f =>
  match fst f,s with Stream,Stream | Connection,Connection => true | _,_ => false end) fs.

Definition report (detected emitted : list fault) (justified : Prop) :=
  (forall f, In f emitted -> exists original, In original detected /\ covers original f) /\
  (detected <> [] -> emitted <> []) /\
  (by_scope Connection detected <> [] -> by_scope Connection emitted <> []) /\
  ((length (by_scope Stream emitted) <= 1 /\ length (by_scope Connection emitted) <= 1)
   \/ justified).

Theorem must_report_connection fs out exc :
  report fs out exc -> by_scope Connection fs <> [] -> by_scope Connection out <> [].
Proof. intros [_ [_ [H _]]]. exact H. Qed.

Theorem can_escalate c : covers (Stream,c) (Connection,c).
Proof. unfold covers. auto. Qed.
Theorem generic_error c : covers (Connection,c) (Connection,ProtocolError) /\
  covers (Connection,c) (Connection,InternalError).
Proof. unfold covers. auto. Qed.
Theorem no_demote c d : ~ covers (Connection,c) (Stream,d).
Proof. unfold covers. intuition discriminate. Qed.

Definition consistency (prior : list code) next (justified : Prop) :=
  Forall (fun c => c = next \/ c = NoError) prior \/ justified.

Definition connection_end (possible justified : Prop) (goaway closed : bool) :=
  (possible -> goaway = true \/ justified) /\ closed = true.

Theorem shutdown possible justified closed :
  connection_end possible justified true closed -> closed = true.
Proof. intros [_ H]. exact H. Qed.
Example graceful_error c : consistency [NoError] c False.
Proof. left. constructor; [right; reflexivity|constructor]. Qed.

Definition reset_permitted op (earlier late_after_rtt deviation : Prop) :=
  op <> Reset /\ (earlier -> late_after_rtt \/ deviation).

Theorem no_loop earlier late_after_rtt deviation :
  ~ reset_permitted Reset earlier late_after_rtt deviation.
Proof. intros [N _]. contradiction. Qed.
Example late_reset : reset_permitted (Data false) True True False.
Proof. split; [discriminate|auto]. Qed.

(** §5.5. Unknown types are discarded outside blocks. No extension can
    interrupt an incomplete field block. *)
Definition unknown {T : Type} decode verify (ctx : T) w i :=
  HFH2Frames.step decode verify ctx w (Other i).
Theorem unknown_idle {T : Type} decode verify (ctx : T) i :
  unknown decode verify ctx None i = Advanced ctx None (Some (i,Management)).
Proof. reflexivity. Qed.
Theorem unknown_mid_block {T : Type} decode verify (ctx : T) q i :
  unknown decode verify ctx (Some q) i =
  ConnectionError HFH2Frames.ProtocolError.
Proof. reflexivity. Qed.

Definition extension (changes agreed justified setting disabled : Prop) :=
  (changes -> justified /\ agreed) /\ (setting -> disabled).
Theorem agreement_required agreed justified setting disabled :
  extension True agreed justified setting disabled -> agreed.
Proof. unfold extension. tauto. Qed.

Definition unlisted (is_connection_protocol_error justified : Prop) :=
  is_connection_protocol_error \/ justified.
Inductive interpretation := NoInference | NoSupport.
Definition priority_policy (absent context justified : Prop) choice :=
  (absent -> context \/ justified) /\ (choice = NoSupport -> absent).

Theorem absence_freedom :
  priority_policy True True False NoInference /\ priority_policy True True False NoSupport.
Proof. unfold priority_policy. intuition. Qed.

Definition one_stream_report (prior : option code) (new : option code) :=
  match prior with None => True | Some _ => new = None end.

Definition reset_wire (id : nat) (pl : bytes) : option fault :=
  if id =? 0 then Some (Connection,ProtocolError)
  else if length pl =? 4 then None else Some (Connection,FrameSizeError).

Theorem reset_nonzero pl : reset_wire 0 pl = Some (Connection,ProtocolError).
Proof. reflexivity. Qed.

Theorem reset_width n pl : length pl <> 4 ->
  reset_wire (S n) pl = Some (Connection,FrameSizeError).
Proof. intros N. apply Nat.eqb_neq in N. unfold reset_wire. rewrite N. reflexivity. Qed.
