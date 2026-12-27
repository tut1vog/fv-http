(** One HTTP/2 connection, both directions, frame by frame.

    [observe] passes a frame through the final HF entries: envelope,
    field-block adjacency, header compression, settings, stream states and
    the sender's flow control. It holds only what those entries hold. A
    program that writes nothing until [observe] has let it pass follows
    them whatever the peer does. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec Response Origin HFUri HFH2Fields HFH2Frames HFH2Message HFH2Push HFH2Control HFH2ControlSettings
  HFHpackWire HFHpackTable HFHpack HFHpackLimits HFH2State HFH2EnvelopeSignals HFH2AuditSession RefH2Message.
From FvHttp Require HFH2Envelope HFH2ControlSync HFH2Compression HFH2DebtHistory HFHpackAudit HFH2Audit.
Import ListNotations String.StringSyntax.

Definition lim : HFHpack.policy :=
  let b := HFHpackWire.Bound (Some 65536%N) (Some 8) in HFHpack.Policy b b b b.
Lemma lim_bounded : bounded lim.
Proof. repeat split; do 2 eexists; split; reflexivity. Qed.

(** What the other side still has to be told, in the order of arrival. *)
Inductive debt := AckSettings (table : N) | Pong (pl : bytes) | Refill (i : nat) (n : Z).

Record watch := Watch {
  w_snap : snapshot;
  w_seen : list observation;
  w_flow : HFH2DebtHistory.sender;
  w_ctl : HFH2ControlSync.session;
  w_in : HFHpack.context;
  w_out : HFHpack.context;
  w_part_in : option pending;
  w_part_out : option pending;
  w_due : list debt
}.
Definition watch0 := Watch HFH2AuditSession.start [] HFH2DebtHistory.fresh HFH2ControlSync.fresh HFHpack.initial HFHpack.initial None None [].

Definition way d := match d with Local => HFH2DebtHistory.Out | Remote => HFH2DebtHistory.In_ end.
Definition streams_of w := streams (w_snap w).
Definition idle b i := match view b i with Idle => true | _ => false end.
Definition shut b i := match view b i with HFH2Push.Closed => true | _ => false end.
Definition remote d := match d with Remote => true | Local => false end.

(** ** Streams *)
Definition same_end (a b : endpoint) := match a,b with Client,Client | Server,Server => true | _,_ => false end.
Definition book_move who d i op b : option book :=
  match advance who (view b i) d op with
  | Some t =>
      if (0 <? Z.of_nat i)%Z && (Z.of_nat i <=? 2147483647)%Z &&
         (negb (allocate (view b i) t) ||
          (same_end (owner i) (initiator who d) &&
           forallb (fun j => negb (same_end (owner j) (initiator who d)) || (j <? i)) (seen b)))
      then Some (write b i t) else None
  | None => None end.
(** A stream on which the peer has answered in full was not left
    unprocessed. *)
Definition half_heard b i := match view b i with HalfRemote => true | _ => false end.
Definition spared who b g := forallb (fun i => negb (same_end (owner i) who && half_heard b i) || (Z.of_nat i <=? last g)%Z) (seen b).
Definition go who s o : option snapshot :=
  match o with
  | Frame d i e =>
      match message_op e with
      | Some op => if negb (remote d) && idle (streams s) i && match received s with None => false | _ => true end then None
                   else option_map (advance_book s) (book_move who d i op (streams s))
      | None => None end
  | Control d i op =>
      match op with
      | Priority | Update => option_map (advance_book s) (book_move who d i op (streams s))
      | Reset => if remote d then option_map (advance_book s) (book_move who d i op (streams s)) else None
      | _ => None end
  | Drain g => if (0 <=? last g)%Z && (last g <=? limit_of (received s))%Z && spared who (streams s) g
               then Some (Snap (streams s) (Some g) (resets s)) else None
  | InFlight _ _ _ => None
  end.
Fixpoint goes who s os :=
  match os with [] => Some s | o :: l => match go who s o with Some t => goes who t l | None => None end end.

(** What this endpoint may say in its GOAWAY: no stream of the peer above
    the one it names has been seen (RFC 9113 §6.8). *)
Definition candid who b (pl : bytes) :=
  match parse_notice pl with
  | Some g => (0 <=? last g)%Z && forallb (fun j => same_end (owner j) who || (Z.of_nat j <=? last g)%Z) (seen b)
  | None => false end.
(** A credit or a reset for a stream that is already over is not an
    observation of that stream. This endpoint resets no single stream and
    sends no promise; a promise from the peer is refused, since the client
    has switched them off and a server is never sent one. *)
Definition seen_as who d (h : HFH2Envelope.header) pl item b : option (list observation) :=
  match item with
  | None => (* a server opens no stream with HEADERS *)
      if match who with Client => remote d && (HFH2Envelope.kind h =? 1)%Z && idle b (Z.to_nat (HFH2Envelope.sid h)) | Server => false end then None else Some []
  | Some (i,e) =>
      match e with
      | Management =>
          if (HFH2Envelope.kind h =? 2)%Z then Some [Control d i Priority]
          else if (HFH2Envelope.kind h =? 8)%Z then
            if (i =? 0) || (remote d && shut b i) then Some [] else Some [Control d i Update]
          else if (HFH2Envelope.kind h =? 7)%Z then
            if remote d then option_map (fun g => [Drain g]) (parse_notice pl) else if candid who b pl then Some [] else None
          else if (HFH2Envelope.kind h =? 3)%Z then
            if remote d then if shut b i then Some [] else Some [Control d i Reset] else None
          else if (HFH2Envelope.kind h =? 5)%Z then None else Some []
      | Fields (Promise _) _ => None
      | _ => Some [Frame d i e]
      end
  end.

(** ** Settings and the answers they require *)
Definition credit_of (pl : bytes) := match pl with [a;b;c;d] => stream_id a b c d | _ => 0%Z end.
(** DATA uses up the window of the connection and, unless it is the last,
    that of its stream. All of it is given back at once. *)
Definition refills (h : HFH2Envelope.header) :=
  if (HFH2Envelope.kind h =? 0)%Z && (0 <? HFH2Envelope.size h)%Z then
    Refill 0 (HFH2Envelope.size h) :: if HFH2Envelope.flag h 0 then [] else [Refill (Z.to_nat (HFH2Envelope.sid h)) (HFH2Envelope.size h)]
  else [].
Definition nothing (pl : bytes) := match pl with [] => true | _ => false end.
Definition settle who d (h : HFH2Envelope.header) pl (c : HFH2ControlSync.session) inn out due :
    option (HFH2ControlSync.session * HFHpack.context * HFHpack.context * list debt) :=
  if (HFH2Envelope.kind h =? 4)%Z then
    match d with
    | Remote =>
        if HFH2Envelope.ack h then
          match HFH2ControlSync.awaiting c with
          | v :: vs => if HFH2ControlSync.received c && nothing pl then Some (HFH2ControlSync.confirm c v vs, acknowledge inn (HFH2Compression.limit v), out, due) else None
          | [] => None end
        else
          match parameters pl with
          | Some ps =>
              match apply_all (other who) (HFH2ControlSync.effective c) ps with
              | Applied t => if HFH2ControlSync.started c then Some (HFH2ControlSync.adopt c t, inn, out, due ++ [AckSettings (HFH2Compression.limit (peer t))]) else None
              | _ => None end
          | None => None end
    | Local =>
        if HFH2Envelope.ack h then
          match due with
          | AckSettings k :: rest => if nothing pl && HFH2ControlSync.started c then Some (c, inn, acknowledge out k, rest) else None
          | _ => None end
        else if negb (HFH2ControlSync.started c) then
          match parameters pl with
          | Some ps =>
              match apply_all who (State (HFH2ControlSync.advertised c) []) ps with
              | Applied t => Some (HFH2ControlSync.publish c (peer t), inn, out, due)
              | _ => None end
          | None => None end
        else None
    end
  else if match d with Local => HFH2ControlSync.started c | Remote => HFH2ControlSync.received c end then
    if (HFH2Envelope.kind h =? 6)%Z then
      match d with
      | Remote => Some (c, inn, out, if HFH2Envelope.ack h then due else due ++ [Pong pl])
      | Local => match due with
                 | Pong p :: rest => if HFH2Envelope.ack h && bytes_eqb p pl then Some (c,inn,out,rest) else None
                 | _ => None end
      end
    else if (HFH2Envelope.kind h =? 8)%Z && negb (remote d) then
      match due with
      | Refill i n :: rest => if (Z.of_nat i =? HFH2Envelope.sid h)%Z && (credit_of pl =? n)%Z then Some (c,inn,out,rest) else None
      | _ => None end
    else Some (c,inn,out,if remote d then due ++ refills h else due)
  else None.

(** ** Exchanges *)
Definition asking who := match who with Client => Local | Server => Remote end.
Definition replying who := match who with Client => Remote | Server => Local end.
Definition request_of who i os := project i (half (asking who) os).
Definition reply_of who i os := project i (half (replying who) os).
Definition head_fields (es : list HFH2Frames.event) := match es with Head _ fs :: _ => fs | _ => [] end.
Definition only (vs : list bytes) := match vs with [v] => Some v | _ => None end.
(** Interim responses come before the response (RFC 9110 §15.2). *)
Fixpoint skim (es : list HFH2Frames.event) :=
  match es with
  | Head false fs :: l =>
      match only (field_values (HFUri.B ":status") fs) with
      | Some c => if (100 <=? decimal_value c) && (decimal_value c <? 200) && section_ok (Response (decimal_value c)) fs then skim l else es
      | None => es end
  | _ => es end.
Definition answer_of who i os := skim (reply_of who i os).
Definition replied m es :=
  match only (field_values (HFUri.B ":status") (head_fields es)) with Some c => responded m (decimal_value c) es | None => false end.
(** What the endpoint takes for the request: a whole message, or a CONNECT
    that the server turns down. *)
Definition taken who m es := requested m es || match who with Server => declined m es | Client => false end.
Definition asked_for who m fs es := HFH2Message.request base m fs es \/ who = Server /\ turned_down m fs es.
Lemma taken_ok who m es : taken who m es = true -> exists fs, asked_for who m fs es /\ exists fin l, es = Head fin fs :: l.
Proof.
  unfold taken. intros H. apply orb_true_iff in H as [H|H].
  - apply requested_ok in H as (fs & H & E). exists fs. split; [now left|exact E].
  - destruct who; [discriminate|]. apply declined_ok in H as (fs & H). exists fs. split; [right; auto|]. destruct H as (_ & fin & l & E & _). eauto.
Qed.
(** [app]: the answer to this request is this one, as field sections and
    contents. *)
Definition service := list field -> bytes -> list field -> bytes -> bool.
Definition judged who (app : service) i os :=
  let rq := request_of who i os in let rp := answer_of who i os in
  match only (field_values (HFUri.B ":method") (head_fields rq)) with
  | Some m => taken who m rq && replied m rp && app (head_fields rq) (body rq) (head_fields rp) (body rp)
  | _ => false end.
(** What the peer has said on a stream is a whole message, once it says
    that it is the end. *)
Definition sound who i os :=
  match only (field_values (HFUri.B ":method") (head_fields (request_of who i os))) with
  | Some m => match who with Client => replied m (answer_of who i os) | Server => taken Server m (request_of who i os) end
  | None => false end.
(** A GOAWAY that disowns the stream excludes an answer on it. *)
Definition owned who s i := match who with Client => (Z.of_nat i <=? limit_of (received s))%Z | Server => true end.
Definition judges who app s os (new : list observation) :=
  forallb (fun o => match o with
    | Frame _ i _ => (negb (half_heard (streams s) i || shut (streams s) i) || (sound who i os && owned who s i)) &&
                     (negb (shut (streams s) i) || judged who app i os)
    | _ => true end) new.

(** This endpoint sends one field section on a stream, never a trailer.
    A CONNECT is judged on its head, which the server answers at once: with
    :scheme, :path or :protocol, or without a port, it is malformed. *)
Definition sent_section who (fs : list field) :=
  match who with
  | Client => match only (field_values (HFUri.B ":method") fs) with Some m => section_ok (Request m) fs | None => false end
  | Server => match only (field_values (HFUri.B ":status") fs) with Some c => section_ok (Response (decimal_value c)) fs | None => false end
  end.
Definition speaks who (o : observation) :=
  match o with
  | Frame Local _ (Fields _ fs) => sent_section who fs
  | Frame Remote _ (Fields _ fs) =>
      match who, only (field_values (HFUri.B ":method") fs) with
      | Server, Some m => negb (bytes_eqb m s_CONNECT) || section_ok (Request m) fs | _,_ => true end
  | _ => true end.

(** ** One frame *)
Definition opens (h : HFH2Envelope.header) b :=
  let i := Z.to_nat (HFH2Envelope.sid h) in
  if (HFH2Envelope.kind h =? 1)%Z && idle b i then [HFH2DebtHistory.Opens i] else [].
(** A credit that spoils the window of one stream (RFC 9113 §6.9.1) ends
    the connection here, since no stream is reset alone. *)
Definition keeps d (h : HFH2Envelope.header) (s u : HFH2DebtHistory.sender) :=
  let i := Z.to_nat (HFH2Envelope.sid h) in
  negb (remote d && (HFH2Envelope.kind h =? 8)%Z) || negb (existsb (Nat.eqb i) (HFH2DebtHistory.sending s)) || existsb (Nat.eqb i) (HFH2DebtHistory.sending u).
Definition observe who app d (h : HFH2Envelope.header) (pl : bytes) (w : watch) : option watch :=
  if match HFH2Envelope.check 16384 h with None => true | _ => false end && (HFH2Envelope.size h =? Z.of_nat (length pl))%Z then
  match HFH2Envelope.to_block true h pl with
  | inl _ => None
  | inr f =>
      let ctx := match d with Local => w_out w | Remote => w_in w end in
      let part := match d with Local => w_part_out w | Remote => w_part_in w end in
      match HFH2Frames.step (HFHpack.decode lim) true ctx part f with
      | Advanced ctx' part' item =>
          let ci := match d with Local => w_in w | Remote => ctx' end in
          let co := match d with Local => ctx' | Remote => w_out w end in
          match settle who d h pl (w_ctl w) ci co (w_due w), seen_as who d h pl item (streams_of w),
                HFH2DebtHistory.run (w_flow w) (opens h (streams_of w) ++ [HFH2DebtHistory.Frame (way d) h pl]) with
          | Some (c,ci',co',due), Some os, HFH2DebtHistory.Fine u =>
              match goes who (w_snap w) os with
              | Some s =>
                  let all := w_seen w ++ os in
                  if judges who app s all os && forallb (speaks who) os && keeps d h (w_flow w) u then
                    Some (Watch s all u c ci' co'
                      (match d with Local => w_part_in w | Remote => part' end)
                      (match d with Local => part' | Remote => w_part_out w end) due)
                  else None
              | None => None end
          | _,_,_ => None end
      | _ => None end
  end
  else None.

Record passed who app d h pl w w' : Prop := {
  pa_envelope : HFH2Envelope.check 16384 h = None /\ HFH2Envelope.size h = Z.of_nat (length pl);
  (** The frame continues the open field block or stands outside one, and
      a completed block is decoded with the table of this direction. *)
  pa_frame : exists f ctx item os,
    HFH2Envelope.to_block true h pl = inr f /\
    HFH2Frames.step (HFHpack.decode lim) true (match d with Local => w_out w | Remote => w_in w end)
      (match d with Local => w_part_out w | Remote => w_part_in w end) f =
      Advanced ctx (match d with Local => w_part_out w' | Remote => w_part_in w' end) item /\
    settle who d h pl (w_ctl w) (match d with Local => w_in w | Remote => ctx end)
      (match d with Local => ctx | Remote => w_out w end) (w_due w) =
      Some (w_ctl w', w_in w', w_out w', w_due w') /\
    seen_as who d h pl item (streams_of w) = Some os /\
    w_seen w' = w_seen w ++ os /\ goes who (w_snap w) os = Some (w_snap w') /\
    judges who app (w_snap w') (w_seen w') os = true /\ forallb (speaks who) os = true;
  pa_part : match d with Local => w_part_in w' = w_part_in w | Remote => w_part_out w' = w_part_out w end;
  pa_flow : HFH2DebtHistory.run (w_flow w) (opens h (streams_of w) ++ [HFH2DebtHistory.Frame (way d) h pl]) = HFH2DebtHistory.Fine (w_flow w');
  pa_keeps : keeps d h (w_flow w) (w_flow w') = true }.

Theorem observed who app d h pl w w' : observe who app d h pl w = Some w' -> passed who app d h pl w w'.
Proof.
  unfold observe. destruct (_ && _) eqn:V; [|discriminate]. apply andb_true_iff in V as [V Z0]. apply Z.eqb_eq in Z0.
  destruct (HFH2Envelope.check _ _) eqn:K; [discriminate|]. destruct (HFH2Envelope.to_block _ _ _) as [|f] eqn:B; [discriminate|].
  destruct (HFH2Frames.step _ _ _ _ _) as [ctx part item|] eqn:S; [|discriminate].
  destruct (settle _ _ _ _ _ _ _ _) as [[[[c ci] co] due]|] eqn:T; [|discriminate].
  destruct (seen_as _ _ _ _ _ _) as [os|] eqn:O; [|discriminate].
  destruct (HFH2DebtHistory.run _ _) as [u| | |] eqn:F; try discriminate.
  destruct (goes _ _ _) as [s|] eqn:G; [|discriminate].
  destruct (judges _ _ _ _ _ && _ && _) eqn:J; [|discriminate]. apply andb_true_iff in J as [J J2]. apply andb_true_iff in J as [J J']. intros [= <-].
  constructor; cbn; auto.
  - exists f,ctx,item,os. destruct d; auto 12.
  - now destruct d.
Qed.

(** ** Runs *)
Definition packet := (direction * HFH2Envelope.header * bytes)%type.
Inductive Kept who app : list packet -> watch -> Prop :=
| K_start : Kept who app [] watch0
| K_step l w d h pl w' : Kept who app l w -> passed who app d h pl w w' -> Kept who app (l ++ [(d,h,pl)]) w'.

(** *** Flow control *)
Definition framed (x : HFH2DebtHistory.item) := match x with HFH2DebtHistory.Frame _ _ _ => true | _ => false end.
Definition as_item (p : packet) := let '(d,h,pl) := p in HFH2DebtHistory.Frame (way d) h pl.
Lemma fresh_sane : HFH2DebtHistory.sane HFH2DebtHistory.fresh.
Proof. split; [exact HFH2DebtHistory.start_agrees|]. split; [cbn; lia|intros i []]. Qed.
Theorem kept_flow who app l w : Kept who app l w ->
  exists items, filter framed items = map as_item l /\ HFH2DebtHistory.run HFH2DebtHistory.fresh items = HFH2DebtHistory.Fine (w_flow w) /\ HFH2DebtHistory.sender_complies HFH2DebtHistory.fresh items.
Proof.
  intros K. assert (H : exists items, filter framed items = map as_item l /\ HFH2DebtHistory.run HFH2DebtHistory.fresh items = HFH2DebtHistory.Fine (w_flow w)).
  { induction K as [|l w d h pl w' K (xs & F & R) P]; [exists []; auto|].
    exists (xs ++ opens h (streams_of w) ++ [HFH2DebtHistory.Frame (way d) h pl]). split.
    - rewrite !filter_app, F, map_app. f_equal. unfold opens. now destruct (_ && _).
    - rewrite HFH2DebtHistory.run_app, R. exact (pa_flow _ _ _ _ _ _ _ P). }
  destruct H as (xs & F & R). exists xs. split; [exact F|]. split; [exact R|].
  split; [exact fresh_sane|]. rewrite R. split; discriminate.
Qed.

(** *** Stream states *)
Lemma same_end_eq a b : same_end a b = true <-> a = b.
Proof. destruct a,b; split; (reflexivity || discriminate). Qed.
Theorem book_moved who d i op b n v : concurrent v = None -> book_move who d i op b = Some n -> HFH2Audit.checked who v b d i op n.
Proof.
  intros N. unfold book_move. destruct (advance _ _ _ _) as [t|] eqn:A; [|discriminate].
  destruct (_ && _) eqn:C; [|discriminate]. intros [= <-].
  apply andb_true_iff in C as [R C]. apply andb_true_iff in R as [R0 R1]. apply Z.ltb_lt in R0. apply Z.leb_le in R1.
  assert (S : forall u, space v b i u) by (intros u _; unfold may_start; now rewrite N).
  split; [|unfold activation; destruct op; auto]. apply Take; [exact A| |apply S]. split; [split; assumption|].
  intros L. rewrite L in C. cbn [negb orb] in C. apply andb_true_iff in C as [O F]. apply same_end_eq in O.
  split; [split; [split; assumption|exact O]|]. intros j J W. rewrite forallb_forall in F. specialize (F _ J).
  apply orb_true_iff in F as [F|F]; [|now apply Nat.ltb_lt].
  apply negb_true_iff in F. rewrite W in F. destruct (initiator who d); discriminate.
Qed.

Definition open_limits := Limits defaults defaults.
Lemma went s o t : go Client s o = Some t -> move open_limits s o t.
Proof.
  destruct o as [d i e|d i op|g|]; cbn [go]; try discriminate.
  - destruct (message_op e) as [op|] eqn:M; [|discriminate]. destruct (_ && _) eqn:G; [discriminate|].
    destruct (book_move _ _ _ _ _) as [n|] eqn:B; [|discriminate]. intros [= <-].
    eapply Ordinary; [exact M| |].
    + intros -> I. unfold idle in G. rewrite I in G. unfold open_allowed. now destruct (received s).
    + eapply book_moved; [|exact B]. unfold bound. now destruct (owner i).
  - assert (K : forall t, option_map (advance_book s) (book_move Client d i op (streams s)) = Some t -> op = Priority \/ op = Update \/ op = Reset /\ d = Remote ->
      move open_limits s (Control d i op) t).
    { intros u. destruct (book_move _ _ _ _ _) as [n|] eqn:B; [|discriminate]. intros [= <-] O.
      assert (H : move open_limits s (Control d i op) (Snap n (received s) (match d,op with Local,Reset => i :: resets s | _,_ => resets s end))).
      { apply Manage; [tauto|]. eapply book_moved; [|exact B]. unfold bound. now destruct (owner i). }
      destruct O as [-> |[-> |[-> ->]]]; try destruct d; exact H. }
    destruct op; try discriminate; try (destruct d; try discriminate); cbn [remote]; intros H; apply K; auto.
  - destruct (_ && _) eqn:G; [|discriminate]. intros [= <-]. apply andb_true_iff in G as [G _]. apply andb_true_iff in G as [A B].
    apply Z.leb_le in A,B. constructor. lia.
Qed.
Lemma run_snoc l s os t o u : HFH2AuditSession.run l s os t -> move l t o u -> HFH2AuditSession.run l s (os ++ [o]) u.
Proof. induction 1; intros M; cbn [app]; [econstructor; [exact M|constructor]|econstructor; eauto]. Qed.
Lemma goes_run s0 : forall os l s t, HFH2AuditSession.run open_limits s0 l s -> goes Client s os = Some t ->
  HFH2AuditSession.run open_limits s0 (l ++ os) t.
Proof.
  induction os as [|o os IH]; intros l s t R G; cbn [goes] in G.
  - injection G as <-. now rewrite app_nil_r.
  - destruct (go _ _ _) as [u|] eqn:E; [|discriminate].
    replace (l ++ o :: os) with ((l ++ [o]) ++ os) by (now rewrite <- app_assoc).
    eapply IH; [|exact G]. eapply run_snoc; [exact R|now apply went].
Qed.
(** The client's observations are a session of the audited kind. *)
Theorem kept_session app l w : Kept Client app l w ->
  HFH2AuditSession.run open_limits HFH2AuditSession.start (w_seen w) (w_snap w).
Proof.
  induction 1 as [|l w d h pl w' K IH P]; [constructor|].
  destruct (pa_frame _ _ _ _ _ _ _ P) as (f & c & i & os & _ & _ & _ & _ & -> & G & _). eapply goes_run; eauto.
Qed.
Lemma go_history who s o t : go who s o = Some t -> HFH2State.history who (streams s) (streams t).
Proof.
  assert (K : forall d i op u, option_map (advance_book s) (book_move who d i op (streams s)) = Some u ->
    HFH2State.history who (streams s) (streams u)).
  { intros d i op u. destruct (book_move _ _ _ _ _) eqn:B; [|discriminate]. intros [= <-].
    eapply Go; [constructor|]. apply (book_moved _ _ _ _ _ _ defaults eq_refl B). }
  destruct o as [d i e|d i op|g|]; cbn [go]; try discriminate.
  - destruct (message_op e); [|discriminate]. destruct (_ && _); [discriminate|]. apply K.
  - destruct op; try discriminate; try (destruct (remote d); [|discriminate]); apply K.
  - destruct (_ && _); [|discriminate]. intros [= <-]. constructor.
Qed.
Lemma history_app who b c d : HFH2State.history who b c -> HFH2State.history who c d -> HFH2State.history who b d.
Proof. intros A B. induction B as [|x y z v dr i op H IH T]; [exact A|]. exact (Go _ _ _ _ _ _ _ _ (IH A) T). Qed.
Lemma goes_history who os : forall s t, goes who s os = Some t -> HFH2State.history who (streams s) (streams t).
Proof.
  induction os as [|o os IH]; intros s t G; cbn [goes] in G; [injection G as <-; constructor|].
  destruct (go _ _ _) as [u|] eqn:E; [|discriminate]. eapply history_app; [eapply go_history; exact E|auto].
Qed.
Theorem kept_streams who app l w : Kept who app l w -> HFH2State.history who blank (streams_of w).
Proof.
  induction 1 as [|l w d h pl w' K IH P]; [constructor|].
  destruct (pa_frame _ _ _ _ _ _ _ P) as (f & c & i & os & _ & _ & _ & _ & _ & G & _).
  eapply history_app; [exact IH|]. eapply goes_history. exact G.
Qed.

(** *** Exchanges *)
Lemma goes_app who a : forall b s, goes who s (a ++ b) = match goes who s a with Some t => goes who t b | None => None end.
Proof. induction a as [|o a IH]; intros b s; [reflexivity|]. cbn [app goes]. destruct (go _ _ _); auto. Qed.
Theorem kept_goes who app l w : Kept who app l w -> goes who HFH2AuditSession.start (w_seen w) = Some (w_snap w).
Proof.
  induction 1 as [|l w d h pl w' K IH P]; [reflexivity|].
  destruct (pa_frame _ _ _ _ _ _ _ P) as (f & c & i & os & _ & _ & _ & _ & -> & G & _). now rewrite goes_app, IH.
Qed.

Definition frame_on i o := exists d e, o = Frame d i e.
Lemma moved_view who d i op b n : book_move who d i op b = Some n ->
  exists t, advance who (view b i) d op = Some t /\ view n i = t /\
    forall j, j <> i -> view b j <> Idle -> view n j = view b j.
Proof.
  unfold book_move. destruct (advance _ _ _ _) as [t|]; [|discriminate]. destruct (_ && _); [|discriminate].
  intros [= <-]. exists t. split; [reflexivity|]. split; [apply write_here|]. intros j N I. cbn [view write].
  rewrite (proj2 (Nat.eqb_neq _ _) N). destruct (_ && _); [|reflexivity]. now destruct (view b j).
Qed.
Lemma never_idle who s d op t e : message_op e = Some op -> advance who s d op = Some t -> t <> Idle.
Proof.
  destruct e as [[fin|id] fs|fin x n|]; try discriminate; intros [= <-]; cbn [advance];
    destruct s, d; try discriminate; try destruct (initiator who _); try discriminate; intros [= <-]; destruct fin; discriminate.
Qed.
Lemma quiet_move who s d op t : advance who s d op = Some t -> op = Priority \/ op = Update -> t = s.
Proof. intros A [->| ->]; cbn [advance] in A; [congruence|]. destruct s, d; congruence. Qed.
Lemma go_frame who s o t i : go who s o = Some t -> frame_on i o -> view (streams t) i <> Idle.
Proof.
  intros G (d & e & ->). cbn [go] in G. destruct (message_op e) as [op|] eqn:M; [|discriminate].
  destruct (_ && _); [discriminate|]. destruct (book_move _ _ _ _ _) as [n|] eqn:B; [|discriminate]. injection G as <-.
  apply moved_view in B as (u & A & V & _). cbn [advance_book streams]. rewrite V. eapply never_idle; eauto.
Qed.
Definition cut_off i := Control Remote i Reset.
Lemma go_other who s o t i : go who s o = Some t -> ~ frame_on i o -> o <> cut_off i -> view (streams s) i <> Idle ->
  view (streams t) i = view (streams s) i.
Proof.
  intros G F C I. destruct o as [d j e|d j op|g|]; cbn [go] in G; try discriminate.
  - destruct (message_op e); [|discriminate]. destruct (_ && _); [discriminate|].
    destruct (book_move _ _ _ _ _) as [n|] eqn:B; [|discriminate]. injection G as <-.
    apply moved_view in B as (u & _ & _ & V). cbn [advance_book streams]. apply V; [|exact I].
    intros ->. apply F. do 2 eexists. reflexivity.
  - assert (Q : op = Priority \/ op = Update \/ (op = Reset /\ d = Remote)) by (destruct op; try discriminate; auto; destruct d; try discriminate; auto).
    assert (G' : option_map (advance_book s) (book_move who d j op (streams s)) = Some t) by (destruct op; try discriminate; try exact G; destruct d; [discriminate|exact G]).
    destruct (book_move _ _ _ _ _) as [n|] eqn:B; [|discriminate]. injection G' as <-.
    apply moved_view in B as (u & A & W & V). cbn [advance_book streams]. destruct (Nat.eq_dec i j) as [->|N]; [|auto].
    rewrite W. destruct Q as [Q|[Q|[-> ->]]]; [eapply quiet_move; eauto..|]. now destruct C.
  - destruct (_ && _); [|discriminate]. now injection G as <-.
Qed.

(** The exchange on a stream was complete when the stream closed. *)
Record over who app i os a s : Prop := {
  ov_prefix : exists r, os = a ++ r /\ forall o, In o r -> ~ frame_on i o;
  ov_state : goes who HFH2AuditSession.start a = Some s;
  ov_closed : view (streams s) i = HFH2Push.Closed;
  ov_judged : judged who app i a = true;
  ov_owned : owned who s i = true }.

Lemma alone who d h pl item b os : seen_as who d h pl item b = Some os -> os = [] \/ exists o, os = [o].
Proof.
  unfold seen_as. destruct item as [[i e]|]; [|destruct (match who with Client => _ | Server => _ end); [discriminate|intros [= <-]; auto]].
  destruct e as [[fin|id] fs|fin x n|]; try discriminate; try (intros [= <-]; eauto).
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; try discriminate; try (intros [= <-]; eauto).
  destruct (parse_notice pl); [|discriminate]. intros [= <-]. eauto.
Qed.
Lemma direction_eq (a b : direction) : {a = b} + {a <> b}.
Proof. decide equality. Qed.
Lemma is_reset op : {op = Reset} + {op <> Reset}.
Proof. destruct op; (now left) || (right; discriminate). Qed.
Theorem kept_over who app l w : Kept who app l w -> forall i, (exists o, In o (w_seen w) /\ frame_on i o) ->
  view (streams_of w) i <> Idle /\ (view (streams_of w) i = HFH2Push.Closed -> (exists a s, over who app i (w_seen w) a s) \/ In (cut_off i) (w_seen w)).
Proof.
  induction 1 as [|l w d h pl w' K IH P]; intros i (o & I & F); [destruct I|].
  pose proof (kept_goes _ _ _ _ (K_step _ _ _ _ _ _ _ _ K P)) as Z0.
  destruct (pa_frame _ _ _ _ _ _ _ P) as (f & c & it & os & _ & _ & _ & S & E & G & J & _).
  destruct (alone _ _ _ _ _ _ _ S) as [->|(n & ->)].
  - rewrite app_nil_r in E. cbn [goes] in G. injection G as G. unfold streams_of. rewrite E, <- G in *. apply IH. eauto.
  - cbn [goes] in G. destruct (go _ _ _) as [t|] eqn:G1; [|discriminate]. injection G as ->.
    rewrite E in I. apply in_app_or in I.
    destruct n as [dn j en|dn j op|g|j en an]; [destruct (Nat.eq_dec j i) as [->|N]|..].
    3:{ destruct (Nat.eq_dec j i) as [->|N]; [destruct (direction_eq dn Remote) as [->|D]; [destruct (is_reset op) as [->|D]|]|].
      1:{ split; [|intros _; right; rewrite E; apply in_or_app; right; now left].
          cbn [go remote] in G1. destruct (book_move _ _ _ _ _) as [m|] eqn:B; [|discriminate]. injection G1 as G1. unfold streams_of. rewrite <- G1.
          apply moved_view in B as (u & A & V & _). cbn [advance_book streams]. rewrite V. intros ->.
          revert A. cbn [advance]. now destruct (view (streams (w_snap w)) i). }
      all: match type of G1 with go _ _ ?o = _ => assert (F' : ~ frame_on i o) by (intros (? & ? & Q); congruence);
             assert (C' : o <> cut_off i) by (unfold cut_off; congruence) end;
           destruct I as [I|[I|[]]]; [|subst o; contradiction];
           destruct (IH i (ex_intro _ o (conj I F))) as [NI C];
           pose proof (go_other _ _ _ _ _ G1 F' C' NI) as V; unfold streams_of in *; rewrite V;
           (split; [exact NI|]); intros H; destruct (C H) as [(a & s & [(r & R1 & R2) O2 O3 O4 O5])|X];
           [left; exists a, s; constructor; auto; rewrite E, R1, <- app_assoc; eexists; (split; [reflexivity|]);
            intros x X; apply in_app_or in X as [X|[<-|[]]]; auto|right; rewrite E; apply in_or_app; now left]. }
    1:{ assert (F' : frame_on i (Frame dn i en)) by (do 2 eexists; reflexivity).
        split; [eapply go_frame; eauto|]. intros V. left. exists (w_seen w'), (w_snap w').
        cbn [judges forallb] in J. unfold half_heard, shut, streams_of in *. rewrite V in J. cbn [negb orb] in J.
        rewrite andb_true_r in J. apply andb_true_iff in J as [O J]. apply andb_true_iff in O as [_ O].
        constructor; auto. exists []. split; [now rewrite app_nil_r|intros ? []]. }
    all: match type of G1 with go _ _ ?o = _ => assert (F' : ~ frame_on i o) by (intros (? & ? & Q); congruence);
        assert (C' : o <> cut_off i) by (unfold cut_off; congruence) end;
      destruct I as [I|[<-|[]]]; [|contradiction];
      destruct (IH i (ex_intro _ o (conj I F))) as [NI C];
      pose proof (go_other _ _ _ _ _ G1 F' C' NI) as V; unfold streams_of in *; rewrite V;
      (split; [exact NI|]); intros H; destruct (C H) as [(a & s & [(r & R1 & R2) O2 O3 O4 O5])|X];
      [left; exists a, s; constructor; auto; rewrite E, R1, <- app_assoc; eexists; (split; [reflexivity|]);
       intros x X; apply in_app_or in X as [X|[<-|[]]]; auto|right; rewrite E; apply in_or_app; now left].
Qed.

(** The method and the status code the exchange on stream [i] names. *)
Definition labelled who i os m st :=
  only (field_values (HFUri.B ":method") (head_fields (request_of who i os))) = Some m /\
  exists c, only (field_values (HFUri.B ":status") (head_fields (answer_of who i os))) = Some c /\ decimal_value c = st.
Lemma skimmed es : exists infos, es = infos ++ skim es /\ informational base infos.
Proof.
  induction es as [|e l (infos & E & F)]; [exists []; split; [reflexivity|constructor]|]. cbn [skim].
  destruct e as [[] fs|fin d]; try (exists []; split; [reflexivity|constructor]).
  destruct (only _) as [c|]; [|exists []; split; [reflexivity|constructor]].
  destruct (_ && _) eqn:A; [|exists []; split; [reflexivity|constructor]]. rewrite !andb_true_iff in A. destruct A as [[A B] S].
  exists (Head false fs :: infos). split; [cbn [Datatypes.app]; now rewrite <- E|]. constructor; [|exact F].
  exists (decimal_value c), fs. split; [reflexivity|]. split; [now apply section_valid|]. apply Nat.leb_le in A. apply Nat.ltb_lt in B. auto.
Qed.
Lemma info_free infos : informational base infos -> body infos = [].
Proof. induction 1 as [|e l (st & fs & -> & _) F IH]; [reflexivity|exact IH]. Qed.
Lemma skim_body es : body (skim es) = body es.
Proof. destruct (skimmed es) as (i & E & F). apply (f_equal body) in E. unfold body in *. rewrite flat_map_app in E. rewrite E. change (flat_map _ i) with (body i). now rewrite (info_free _ F). Qed.
Lemma replied_ok m es : replied m (skim es) = true -> exists c fs, only (field_values (HFUri.B ":status") (head_fields (skim es))) = Some c /\
  HFH2Message.response base m (decimal_value c) fs es /\ exists fin l, skim es = Head fin fs :: l.
Proof.
  unfold replied. destruct (only _) as [c|] eqn:C; [|discriminate]. intros R. apply responded_ok in R as (fs & R & fin & l & E).
  exists c, fs. split; [reflexivity|]. split; [|eauto]. destruct (skimmed es) as (infos & E' & F). destruct R as (V & N & T & i2 & f2 & e2 & E2 & F2 & K).
  split; [exact V|]. split; [exact N|]. split; [exact T|]. exists (infos ++ i2), f2, e2. split; [rewrite E' at 1; rewrite E2, <- app_assoc; reflexivity|].
  split; [apply Forall_app; auto|exact K].
Qed.
Lemma judged_split who app i os : judged who app i os = true -> exists m st rq rp,
  asked_for who m rq (request_of who i os) /\ HFH2Message.response base m st rp (reply_of who i os) /\
  app rq (body (request_of who i os)) rp (body (reply_of who i os)) = true /\
  (exists fin l, request_of who i os = Head fin rq :: l) /\ labelled who i os m st.
Proof.
  unfold judged, labelled. destruct (only _) as [m|]; [|discriminate].
  rewrite !andb_true_iff. intros [[Q R] A]. apply taken_ok in Q as (rq & Q & X). apply replied_ok in R as (c & rp & C & R & f2 & l2 & Y).
  exists m, (decimal_value c), rq, rp. unfold answer_of in *. rewrite C, Y in *. rewrite <- Y, skim_body, Y in A. destruct X as (f1 & l1 & X). rewrite X in *. cbn [head_fields] in A.
  split; [exact Q|]. split; [exact R|]. split; [exact A|]. split; [eauto|]. split; [reflexivity|eauto].
Qed.
Lemma started_on who s o t i : go who s o = Some t -> frame_on i o -> i <> 0.
Proof.
  intros G (d & e & ->) ->. cbn [go] in G. destruct (message_op e); [|discriminate].
  destruct (_ && _); [discriminate|]. unfold book_move in G. destruct (advance _ _ _ _); discriminate.
Qed.
Lemma project_in i xs e l : project i xs = e :: l -> exists u, In (i,u) xs.
Proof.
  induction xs as [|[j u] xs IH]; [discriminate|]. unfold project. cbn [flat_map]. unfold for_stream at 1. cbn [fst].
  destruct (Nat.eqb_spec i j) as [->|N]; [intros _; exists u; now left|].
  intros H. destruct (IH H) as (v & I). exists v. now right.
Qed.
Lemma half_in d i u os : In (i,u) (half d os) -> In (Frame d i u) os.
Proof.
  unfold half. intros I. apply in_flat_map in I as (o & I & J). destruct d, o as [[] j e| | |]; try destruct J as [J|[]]; try contradiction;
    injection J as -> ->; exact I.
Qed.
(** HF's exchange, or a CONNECT turned down: an answer without a tunnel. *)
Definition dealt who i m st rq rp os := fresh [] i /\ asked_for who m rq (project i (half (asking who) os)) /\ HFH2Message.response base m st rp (project i (half (replying who) os)).
Lemma dealt_exchange who i m st rq rp os : dealt who i m st rq rp os -> m <> s_CONNECT \/ who = Client -> HFH2Message.exchange base [] i m st rq rp (half (asking who) os) (half (replying who) os).
Proof. intros (F & [Q|[W [M _]]] & R) N; [exact (conj F (conj Q R))|]. destruct N as [N|N]; [contradiction|congruence]. Qed.
Theorem over_exchange who app i os a s : over who app i os a s -> exists m st rq rp,
  dealt who i m st rq rp a /\
  app rq (body (project i (half (asking who) a))) rp (body (project i (half (replying who) a))) = true /\
  request_of who i os = request_of who i a /\ reply_of who i os = reply_of who i a /\ labelled who i a m st.
Proof.
  intros [(r & E & N) G C J O]. destruct (judged_split _ _ _ _ J) as (m & st & rq & rp & Q & R & A & (fin & l & X) & Y0).
  exists m, st, rq, rp. split; [split; [|split; assumption]|].
  - split; [intros []|]. apply project_in in X as (u & I). apply half_in, in_split in I as (b & c & I). subst a.
    rewrite goes_app in G. destruct (goes _ _ b) as [t|]; [|discriminate]. cbn [goes] in G.
    destruct (go who t _) as [v|] eqn:G1; [|discriminate]. eapply started_on; [exact G1|]. do 2 eexists. reflexivity.
  - split; [exact A|]. subst os.
    assert (Z : forall d, project i (half d r) = []).
    { intros d. destruct (project i (half d r)) as [|e k] eqn:P; [reflexivity|]. exfalso.
      apply project_in in P as (u & I). apply half_in in I. apply (N _ I). do 2 eexists. reflexivity. }
    assert (H : forall d, project i (half d (a ++ r)) = project i (half d a)).
    { intros d. unfold project, half in *. rewrite !flat_map_app. rewrite (Z d). apply app_nil_r. }
    split; [apply H|]. split; [apply H|exact Y0].
Qed.

(** For the client, the whole audited exchange, from the opening frame on. *)
Definition mine i (o : observation) := match o with Frame Local j _ => j = i | _ => False end.
Lemma dormant i pre : forall s t, goes Client s pre = Some t -> owner i = Server \/ (forall o, In o pre -> ~ mine i o) ->
  view (streams s) i = Idle \/ view (streams s) i = HFH2Push.Closed ->
  view (streams t) i = Idle \/ view (streams t) i = HFH2Push.Closed.
Proof.
  induction pre as [|o pre IH]; intros s t G N V; cbn [goes] in G; [now injection G as <-|].
  destruct (go _ _ _) as [u|] eqn:G1; [|discriminate]. eapply IH; [exact G|destruct N as [N|N]; [now left|right; intros x X; apply N; now right]|].
  assert (N' : owner i = Server \/ ~ mine i o) by (destruct N as [N|N]; [now left|right; apply N; now left]). clear IH G N.
  assert (K : forall d j op n, book_move Client d j op (streams s) = Some n ->
    (j = i -> (exists e, message_op e = Some op) /\ (owner i = Server \/ d = Remote) \/ op = Priority \/ op = Update \/ op = Reset) ->
    view n i = Idle \/ view n i = HFH2Push.Closed).
  { intros d j op n B H. unfold book_move in B. destruct (advance _ _ _ _) as [x|] eqn:A; [|discriminate].
    destruct (_ && _) eqn:K; [|discriminate]. injection B as <-. cbn [view write]. destruct (Nat.eqb_spec i j) as [->|D].
    - destruct (H eq_refl) as [[(e & M) O]|Q].
      + exfalso. apply andb_true_iff in K as [_ K].
        destruct e as [[fin|id] fs|fin y k|]; try discriminate; injection M as <-;
          destruct V as [V|V]; rewrite V in A, K; destruct d; try discriminate.
        destruct O as [O|O]; [|discriminate]. rewrite O in K. injection A as <-. destruct fin; discriminate.
      + destruct Q as [Q|[Q| ->]]; [rewrite (quiet_move _ _ _ _ _ A ltac:(auto)); exact V..|].
        exfalso. cbn [advance] in A. destruct V as [V|V]; rewrite V in A; discriminate.
    - destruct (allocate _ _ && _ && _); [|exact V]. destruct V as [V|V]; rewrite V; auto. }
  destruct o as [d j e|d j op|g|]; cbn [go] in G1; try discriminate.
  - destruct (message_op e) as [op|] eqn:M; [|discriminate]. destruct (_ && _); [discriminate|].
    destruct (book_move _ _ _ _ _) as [n|] eqn:B; [|discriminate]. injection G1 as <-. cbn [advance_book streams].
    eapply K; [exact B|]. intros ->. left. split; [eauto|]. destruct N' as [N|N]; [now left|].
    destruct d; [exfalso; apply N; reflexivity|now right].
  - assert (Q : op = Priority \/ op = Update \/ op = Reset) by (destruct op; try discriminate; auto).
    assert (G' : option_map (advance_book s) (book_move Client d j op (streams s)) = Some u) by (destruct op; try discriminate; try exact G1; destruct (remote d); [exact G1|discriminate]).
    destruct (book_move _ _ _ _ _) as [n|] eqn:B; [|discriminate]. injection G' as <-. cbn [advance_book streams]. eauto.
  - destruct (_ && _); [|discriminate]. now injection G1 as <-.
Qed.
Lemma first_mine i u os : In (Frame Local i u) os ->
  exists pre v tail, os = pre ++ Frame Local i v :: tail /\ forall o, In o pre -> ~ mine i o.
Proof.
  induction os as [|o os IH]; [intros []|]. intros I.
  assert (T : mine i o \/ ~ mine i o).
  { destruct o as [[] j e| | |]; cbn [mine]; try tauto. destruct (Nat.eq_dec j i); auto. }
  destruct T as [T|T].
  - destruct o as [[] j e| | |]; try contradiction. cbn in T. subst j. exists [], e, os. split; [reflexivity|intros ? []].
  - destruct I as [->|I]; [exfalso; apply T; reflexivity|]. destruct (IH I) as (pre & v & tail & -> & N).
    exists (o :: pre), v, tail. split; [reflexivity|]. intros x [<-|X]; auto.
Qed.
Lemma goes_real s os t : goes Client s os = Some t -> HFH2AuditSession.run open_limits s os t.
Proof. intros G. apply (goes_run s os [] s t (HFH2AuditSession.Done _ _) G). Qed.
Theorem over_session app i os a s : over Client app i os a s -> exists prefix b m st rq rp,
  a = prefix ++ b /\ HFH2AuditSession.session_exchange open_limits base prefix i m st rq rp b s /\ labelled Client i a m st.
Proof.
  intros [_ G C J O]. destruct (judged_split _ _ _ _ J) as (m & st & rq & rp & Q & R & A & (fin & l & X) & Y0). destruct Q as [Q|[Q _]]; [|discriminate Q].
  pose proof X as Y. apply project_in in Y as (u & I). apply half_in in I. apply first_mine in I as (pre & v & tail & E & N).
  subst a. pose proof G as G0. rewrite goes_app in G. destruct (goes _ _ pre) as [t|] eqn:P; [|discriminate].
  pose proof G as G'. cbn [goes] in G'. destruct (go Client t _) as [z|] eqn:G1; [|discriminate].
  assert (F : frame_on i (Frame Local i v)) by (do 2 eexists; reflexivity).
  assert (V : view (streams t) i = Idle /\ owner i = Client).
  { pose proof G1 as H. cbn [go] in H. destruct (message_op v) as [op|] eqn:M; [|discriminate].
    destruct (_ && _); [discriminate|]. destruct (book_move _ _ _ _ _) as [n|] eqn:B; [|discriminate].
    unfold book_move in B. destruct (advance _ _ _ _) as [x|] eqn:W; [|discriminate].
    destruct (_ && _) eqn:K; [|discriminate].
    assert (D0 : view (streams t) i = Idle \/ view (streams t) i = HFH2Push.Closed).
    { eapply dormant; [exact P|now right|now left]. }
    apply andb_true_iff in K as [_ K]. destruct v as [[f|id] fs|f y k|]; try discriminate; injection M as <-;
      destruct D0 as [D0|D0]; rewrite D0 in W, K; try discriminate. injection W as <-. split; [exact D0|].
    destruct (owner i); [reflexivity|]. destruct f; discriminate. }
  destruct V as [V OW].
  assert (Z : forall d, project i (half d pre) = []).
  { intros d. destruct (project i (half d pre)) as [|e k] eqn:W; [reflexivity|]. exfalso.
    apply project_in in W as (w & I). apply half_in in I. destruct d; [exact (N _ I eq_refl)|].
    apply in_split in I as (b & c & ->). rewrite goes_app in P. destruct (goes _ _ b) as [g|] eqn:G2; [|discriminate].
    cbn [goes] in P. destruct (go _ _ _) as [h|] eqn:G3; [|discriminate].
    assert (D0 : view (streams g) i = Idle \/ view (streams g) i = HFH2Push.Closed).
    { eapply dormant; [exact G2| |now left]. right. intros o I. apply N. apply in_or_app. now left. }
    cbn [go] in G3. destruct (message_op w) as [op|] eqn:M; [|discriminate]. cbn [remote negb andb] in G3.
    destruct (book_move _ _ _ _ _) as [n|] eqn:B; [|discriminate]. unfold book_move in B.
    destruct (advance _ _ _ _) as [x|] eqn:W; [|discriminate].
    destruct w as [[f|id] fs|f y j|]; try discriminate; injection M as <-; destruct D0 as [D0|D0]; rewrite D0 in W; discriminate. }
  assert (H : forall d, project i (half d (pre ++ Frame Local i v :: tail)) = project i (half d (Frame Local i v :: tail))).
  { intros d. unfold project, half in *. rewrite !flat_map_app. now rewrite (Z d). }
  unfold request_of, reply_of in *. cbn [asking replying] in *. rewrite H in *.
  exists pre, (Frame Local i v :: tail), m, st, rq, rp. split; [reflexivity|]. split; [|exact Y0]. exists t. split; [now apply goes_real|].
  split; [exact V|]. split.
  { unfold half, project in X. cbn [flat_map Datatypes.app] in X. unfold for_stream at 1 in X. cbn [fst snd] in X. rewrite Nat.eqb_refl in X.
    pose proof G1 as H1. cbn [go] in H1. destruct v as [[f|id] fs|f y k|]; try discriminate.
    all: cbn [Datatypes.app] in X; first [discriminate | injection X as -> -> _; eauto]. }
  split; [now apply goes_real|]. split; [exact C|]. split; [now apply Z.leb_le in O|].
  split; [|split; assumption]. split; [|eapply started_on; eauto].
  (* The identifier is new, or it could not have been idle. *)
  intros I. pose proof G1 as H1. cbn [go] in H1. destruct v as [[f|id] fs|f y k|]; try discriminate; cbn [message_op] in H1.
  - match type of H1 with (if ?c then _ else _) = _ => destruct c end; [discriminate|].
    destruct (book_move _ _ _ _ _) as [n|] eqn:B; [|discriminate].
    unfold book_move in B. rewrite V in B. cbn [advance initiator] in B.
    destruct (_ && _) eqn:K; [|discriminate]. apply andb_true_iff in K as [_ K].
    assert (AL : allocate Idle (ending HFH2Push.Open Local f) = true) by (now destruct f).
    rewrite AL, OW in K. cbn [negb orb same_end andb] in K. rewrite forallb_forall in K. specialize (K _ I).
    rewrite OW in K. cbn [same_end negb orb] in K. now rewrite Nat.ltb_irrefl in K.
  - unfold book_move in H1. rewrite V in H1.
    match type of H1 with (if ?c then _ else _) = _ => destruct c end; discriminate.
Qed.

(** *** Settings and header compression *)
Lemma table_step t w f t' w' item : HFH2Frames.step (HFHpack.decode lim) true t w f = Advanced t' w' item ->
  t' = t \/ (exists x r, HFHpack.receive lim t x = Some r /\ t' = HFHpack.next t r /\ forall i, f <> Other i).
Proof.
  assert (B : forall i op last x, HFH2Frames.block (HFHpack.decode lim) t i op last x = Advanced t' w' item ->
    t' = t \/ (exists x r, HFHpack.receive lim t x = Some r /\ t' = HFHpack.next t r)).
  { intros i op [] x; cbn [HFH2Frames.block]; [|intros [= <- _ _]; now left]. unfold HFHpack.decode.
    destruct (HFHpack.receive lim t x) as [r|] eqn:R; [|discriminate]. cbn [option_map]. intros [= <- _ _]. right. eauto. }
  assert (B' : forall i op last x, HFH2Frames.block (HFHpack.decode lim) t i op last x = Advanced t' w' item -> (forall i, f <> Other i) ->
    t' = t \/ (exists x r, HFHpack.receive lim t x = Some r /\ t' = HFHpack.next t r /\ forall i, f <> Other i)).
  { intros i op last x H N. destruct (B _ _ _ _ H) as [->|(y & r & R & E)]; [now left|right; eauto]. }
  destruct w as [q|], f as [[|i] op last x|[|i] last x|[|i] fin pd x|i]; cbn [HFH2Frames.step]; try discriminate.
  - destruct (_ =? _); [|discriminate]. intros H. eapply B'; [exact H|discriminate].
  - intros H. eapply B'; [exact H|discriminate].
  - destruct (unpad _ _ _); [|discriminate]. intros [= <- _ _]. now left.
  - intros [= <- _ _]. now left.
Qed.
Lemma settings_apart h pl f : HFH2Envelope.to_block true h pl = inr f -> HFH2Envelope.kind h = 4%Z -> exists i, f = Other i.
Proof. intros B K. unfold HFH2Envelope.to_block in B. rewrite K in B. injection B as <-. eauto. Qed.

Lemma settled who d h pl c inn out due c' inn' out' due' :
  settle who d h pl c inn out due = Some (c',inn',out',due') ->
  (exists e ws, HFH2ControlSync.progress who c e ws c' /\ inn' = HFH2Compression.advance e c' inn /\
    (HFH2Envelope.kind h <> 4%Z -> forall x, HFH2Compression.advance e c' x = x)) /\
  (out' = out \/ exists k, out' = acknowledge out k) /\
  (HFH2Envelope.kind h <> 4%Z -> d = Remote -> HFH2ControlSync.received c' = true).
Proof.
  unfold settle. destruct (Z.eqb_spec (HFH2Envelope.kind h) 4) as [K|K].
  - destruct d.
    + destruct (HFH2Envelope.ack h).
      * destruct due as [|[k|p|i n] rest]; try discriminate. destruct (nothing pl && _) eqn:S; [|discriminate]. apply andb_true_iff in S as [_ S].
        intros [= <- <- <- _]. split; [exists HFH2ControlSync.SendOther, []; split; [now constructor|split; [reflexivity|contradiction]]|]. split; [eauto|contradiction].
      * destruct (negb _); [|discriminate]. destruct (parameters pl) as [ps|]; [|discriminate]. destruct (apply_all _ _ _) as [t|] eqn:A; [|discriminate].
        intros [= <- <- <- _]. split; [|split; [now left|contradiction]].
        do 2 eexists. split; [eapply HFH2ControlSync.Outgoing; exact A|split; [reflexivity|contradiction]].
    + destruct (HFH2Envelope.ack h).
      * destruct (HFH2ControlSync.awaiting c) as [|v vs] eqn:A; [discriminate|]. destruct (HFH2ControlSync.received c && _) eqn:R; [|discriminate].
        apply andb_true_iff in R as [R _]. intros [= <- <- <- _]. split; [|split; [now left|contradiction]].
        do 2 eexists. split; [eapply HFH2ControlSync.Confirm; eassumption|split; [reflexivity|contradiction]].
      * destruct (parameters pl) as [ps|]; [|discriminate]. destruct (apply_all _ _ _) as [t|] eqn:A; [|discriminate].
        destruct (HFH2ControlSync.started c); [|discriminate]. intros [= <- <- <- _]. split; [|split; [now left|contradiction]].
        do 2 eexists. split; [eapply HFH2ControlSync.Adopt; eassumption|split; [reflexivity|contradiction]].
  - assert (P : forall c0 i0 o0 d0, Some (c,inn,out,d0) = Some (c0,i0,o0,due') -> match d with Local => HFH2ControlSync.started c | Remote => HFH2ControlSync.received c end = true ->
      (exists e ws, HFH2ControlSync.progress who c e ws c0 /\ i0 = HFH2Compression.advance e c0 inn /\ (HFH2Envelope.kind h <> 4%Z -> forall x, HFH2Compression.advance e c0 x = x)) /\ (o0 = out \/ exists k, o0 = acknowledge out k) /\
      (HFH2Envelope.kind h <> 4%Z -> d = Remote -> HFH2ControlSync.received c0 = true)).
    { intros c0 i0 o0 d0 [= <- <- <- _] R. split; [|split; [now left|intros _ ->; exact R]].
      destruct d; [exists HFH2ControlSync.SendOther|exists HFH2ControlSync.ReceiveOther]; exists []; (split; [now constructor|split; reflexivity]). }
    destruct (match d with Local => HFH2ControlSync.started c | Remote => HFH2ControlSync.received c end) eqn:R; [|discriminate].
    destruct (Z.eqb (HFH2Envelope.kind h) 6).
    + destruct d; [|intros H; exact (P _ _ _ _ H eq_refl)]. destruct due as [|[k|p|i n] rest]; try discriminate.
      destruct (_ && _); [|discriminate]. intros H; exact (P _ _ _ _ H eq_refl).
    + destruct (_ && _); [|intros H; exact (P _ _ _ _ H eq_refl)]. destruct due as [|[k|p|i n] rest]; try discriminate.
      destruct (_ && _); [|discriminate]. intros H; exact (P _ _ _ _ H eq_refl).
Qed.

(** The settings exchange and the table for received blocks. *)
Theorem kept_settings who app l w : Kept who app l w ->
  HFH2Compression.reachable who lim (HFH2Compression.Pair (w_ctl w) (w_in w)).
Proof.
  induction 1 as [|l w d h pl w' K IH P]; [constructor|].
  destruct (pa_frame _ _ _ _ _ _ _ P) as (f & c & it & os & B & S & T & _).
  apply settled in T as ((e & ws & G & A & U) & _ & R). rewrite A.
  destruct d; [|].
  - eapply HFH2Compression.Step; [exact IH|]. exact (HFH2Compression.ControlStep who lim (HFH2Compression.Pair (w_ctl w) (w_in w)) e ws (w_ctl w') G).
  - destruct (table_step _ _ _ _ _ _ S) as [->|(x & r & V & -> & O)].
    + eapply HFH2Compression.Step; [exact IH|]. exact (HFH2Compression.ControlStep who lim (HFH2Compression.Pair (w_ctl w) (w_in w)) e ws (w_ctl w') G).
    + assert (N : HFH2Envelope.kind h <> 4%Z) by (intros Q; destruct (settings_apart _ _ _ B Q) as (i & ->); exact (O i eq_refl)).
      specialize (R N eq_refl).
      specialize (U N). rewrite U.
      eapply HFH2Compression.Step; [eapply HFH2Compression.Step; [exact IH|]|].
      * exact (HFH2Compression.ControlStep who lim (HFH2Compression.Pair (w_ctl w) (w_in w)) e ws (w_ctl w') G).
      * rewrite U. exact (HFH2Compression.FieldBlock who lim (HFH2Compression.Pair (w_ctl w') _) x r R (conj lim_bounded V)).
Qed.

(** The table of the blocks this endpoint sends, as its peer keeps it. A
    new limit counts from the acknowledgment on. *)
Definition sending_side who := match who with Client => HFHpackAudit.Request | Server => HFHpackAudit.Response end.
Lemma sequence_snoc p d s xs t a u : HFHpackAudit.sequence p d s xs t -> HFHpackAudit.step p t d a = Some u ->
  HFHpackAudit.sequence p d s (xs ++ [a]) u.
Proof. induction 1; intros S; cbn [app]; [econstructor; [exact S|constructor]|econstructor; eauto]. Qed.
Theorem kept_table who app l w : Kept who app l w -> exists acts s,
  HFHpackAudit.sequence lim (sending_side who) HFHpackAudit.start acts s /\ s (sending_side who) = w_out w.
Proof.
  assert (H : forall c acts s, HFHpackAudit.sequence lim (sending_side who) HFHpackAudit.start acts s -> s (sending_side who) = c ->
    forall a c', HFHpackAudit.run lim a c = Some c' ->
    exists acts s, HFHpackAudit.sequence lim (sending_side who) HFHpackAudit.start acts s /\ s (sending_side who) = c').
  { intros c acts s S E a c' R. exists (acts ++ [a]), (HFHpackAudit.store s (sending_side who) c'). split.
    - eapply sequence_snoc; [exact S|]. unfold HFHpackAudit.step. rewrite E, R. reflexivity.
    - now destruct who. }
  induction 1 as [|l w d h pl w' K (acts & s & S & E) P]; [exists [], HFHpackAudit.start; split; [constructor|reflexivity]|].
  destruct (pa_frame _ _ _ _ _ _ _ P) as (f & c & it & os & B & S1 & T & _). apply settled in T as (_ & T & _).
  assert (X : exists acts s, HFHpackAudit.sequence lim (sending_side who) HFHpackAudit.start acts s /\
    s (sending_side who) = match d with Local => c | Remote => w_out w end).
  { destruct d; [|eauto]. destruct (table_step _ _ _ _ _ _ S1) as [->|(x & r & V & -> & _)]; [eauto|].
    eapply H; [exact S|exact E|]. cbn [HFHpackAudit.run]. instantiate (1 := HFHpackAudit.Block x). cbn. now rewrite V. }
  destruct X as (a1 & s1 & S2 & E2). destruct T as [->|(k & ->)]; [eauto|].
  eapply H; [exact S2|exact E2|]. instantiate (1 := HFHpackAudit.Limit k). reflexivity.
Qed.

(** *** Answers to SETTINGS, PING and DATA *)
Inductive answer := Acked | Echoed (pl : bytes) | Credited (i n : Z).
Definition owing (x : debt) := match x with AckSettings _ => Acked | Pong p => Echoed p | Refill i n => Credited (Z.of_nat i) n end.
Definition wanted (p : packet) : list answer :=
  match p with
  | (Remote,h,pl) => if (HFH2Envelope.kind h =? 4)%Z then if HFH2Envelope.ack h then [] else [Acked]
                     else if (HFH2Envelope.kind h =? 6)%Z then if HFH2Envelope.ack h then [] else [Echoed pl]
                     else map owing (refills h)
  | _ => [] end.
Definition given (p : packet) : list answer :=
  match p with
  | (Local,h,pl) => if (HFH2Envelope.kind h =? 4)%Z then if HFH2Envelope.ack h then [Acked] else []
                    else if (HFH2Envelope.kind h =? 6)%Z then [Echoed pl]
                    else if (HFH2Envelope.kind h =? 8)%Z then [Credited (HFH2Envelope.sid h) (credit_of pl)] else []
  | _ => [] end.
Lemma nat_kinds z : (z =? 8)%Z = true -> (z =? 4)%Z = false /\ (z =? 6)%Z = false.
Proof. intros E. apply Z.eqb_eq in E. now subst. Qed.
Theorem kept_answers who app l w : Kept who app l w -> flat_map wanted l = flat_map given l ++ map owing (w_due w).
Proof.
  induction 1 as [|l w d h pl w' K IH P]; [reflexivity|].
  destruct (pa_frame _ _ _ _ _ _ _ P) as (f & c & it & os & _ & _ & T & _).
  rewrite !flat_map_app, IH, <- !app_assoc. f_equal. cbn [flat_map]. rewrite !app_nil_r.
  unfold settle in T. unfold wanted, given. destruct (Z.eqb (HFH2Envelope.kind h) 4) eqn:K4.
  - destruct d.
    + destruct (HFH2Envelope.ack h).
      * destruct (w_due w) as [|[k|p|i n] rest]; try discriminate. destruct (_ && _); [|discriminate].
        injection T as _ _ _ <-. cbn. now rewrite app_nil_r.
      * destruct (negb _); [|discriminate]. destruct (parameters pl); [|discriminate]. destruct (apply_all _ _ _); [|discriminate].
        injection T as _ _ _ <-. now rewrite app_nil_r.
    + destruct (HFH2Envelope.ack h).
      * destruct (HFH2ControlSync.awaiting _); [discriminate|]. destruct (_ && _); [|discriminate]. injection T as _ _ _ <-. now rewrite app_nil_r.
      * destruct (parameters pl); [|discriminate]. destruct (apply_all _ _ _); [|discriminate].
        destruct (HFH2ControlSync.started _); [|discriminate]. injection T as _ _ _ <-. now rewrite map_app.
  - destruct (match d with Local => HFH2ControlSync.started _ | Remote => HFH2ControlSync.received _ end); [|discriminate].
    destruct (Z.eqb (HFH2Envelope.kind h) 6) eqn:K6.
    + destruct d.
      * destruct (w_due w) as [|[k|p|i n] rest]; try discriminate. destruct (HFH2Envelope.ack h && _) eqn:A; [|discriminate].
        apply andb_true_iff in A as [_ A]. apply bytes_eqb_eq in A as ->. injection T as _ _ _ <-. cbn. now rewrite app_nil_r.
      * injection T as _ _ _ <-. destruct (HFH2Envelope.ack h); [now rewrite app_nil_r|now rewrite map_app].
    + destruct d; cbn [remote negb] in T; [destruct (Z.eqb (HFH2Envelope.kind h) 8)|]; cbn [andb] in T.
      * destruct (w_due w) as [|[k|p|i n] rest]; try discriminate. destruct (_ && _) eqn:A; [|discriminate].
        apply andb_true_iff in A as [A B]. apply Z.eqb_eq in A, B. injection T as _ _ _ <-. cbn. now rewrite app_nil_r, A, B.
      * injection T as _ _ _ <-. now rewrite app_nil_r.
      * rewrite andb_false_r in T. injection T as _ _ _ <-. now rewrite map_app.
Qed.

(** *** Field sections *)
Theorem kept_sections who app l w : Kept who app l w ->
  forall i op fs, In (Frame Local i (Fields op fs)) (w_seen w) ->
  exists k, match who,k with Client,Request _ | Server,Response _ => True | _,_ => False end /\ HFH2Fields.send base k fs.
Proof.
  induction 1 as [|l w d h pl w' K IH P]; intros i op fs I; [destruct I|].
  destruct (pa_frame _ _ _ _ _ _ _ P) as (f & c & it & os & _ & _ & _ & _ & E & _ & _ & S).
  rewrite E in I. apply in_app_or in I as [I|I]; [eauto|].
  rewrite forallb_forall in S. specialize (S _ I). cbn [speaks] in S. unfold sent_section in S.
  destruct who.
  - destruct (only _) as [m|]; [|discriminate]. exists (Request m). split; [exact Logic.I|]. now apply section_sent.
  - destruct (only _) as [m|]; [|discriminate]. exists (Response (decimal_value m)). split; [exact Logic.I|]. now apply section_sent.
Qed.
