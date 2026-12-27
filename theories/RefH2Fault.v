(** Why a frame of the peer ends the connection, in three classes.

    The audit of [RefH2Watch] is sound and not proved complete, so what it
    refuses need not be a fault of the peer. [verdict] says what is known:

    - [Violation]: one of the rules of HF in [breach] is broken. Each of
      them speaks of the frame and of the state of the connection, not of
      the audit ([verdict_breach]).
    - [LocalLimit]: HF admits the frame or the request, and a bound or a
      missing feature of this endpoint stands against it ([limited]).
    - [AuditOnly]: neither is shown. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec HFUri HFH2Fields HFH2Frames HFH2Message HFH2Push HFH2Control HFH2ControlSettings HFH2State HFH2EnvelopeSignals HFH2AuditSession
  RefH2Message RefH2Watch.
From FvHttp Require HFH2Envelope HFH2StateErrors HFH2StateFlow HFH2ControlSync HFH2DebtHistory HFHpack.
Import ListNotations String.StringSyntax.

Inductive verdict := Violation | LocalLimit | AuditOnly.

(** The frame operation that an observation stands for. *)
Definition operates (o : observation) : option (nat * operation) :=
  match o with Frame Remote i e => option_map (pair i) (message_op e) | Control Remote i op => Some (i,op) | _ => None end.
Definition reset_here (os : list observation) i := In (Control Local i Reset) os.
Definition reset_hereb (os : list observation) i := existsb (fun o => match o with Control Local j Reset => j =? i | _ => false end) os.
Lemma reset_hereb_ok os i : reset_hereb os i = false -> ~ reset_here os i.
Proof. intros H I. assert (T : reset_hereb os i = true); [|congruence]. apply existsb_exists. exists (Control Local i Reset). split; [exact I|apply Nat.eqb_refl]. Qed.
Definition settings_event (h : HFH2Envelope.header) pl :=
  if (HFH2Envelope.kind h =? 4)%Z then if HFH2Envelope.ack h then None else option_map (fun ps => HFH2ControlSync.Incoming (HFH2Control.Settings ps)) (parameters pl)
  else Some HFH2ControlSync.ReceiveOther.

(** What the frame is observed as, once its block is read. *)
Definition carries who h pl w os := exists f ctx part item, HFH2Envelope.to_block true h pl = inr f /\
  HFH2Frames.step (HFHpack.decode lim) true (w_in w) (w_part_in w) f = Advanced ctx part item /\ seen_as who Remote h pl item (streams_of w) = Some os.
(** Its operation on a stream. HEADERS count from their first frame. *)
Definition does who h pl w i op := i = Z.to_nat (HFH2Envelope.sid h) /\
  ((exists o, carries who h pl w [o] /\ operates o = Some (i,op)) \/ (HFH2Envelope.kind h = 1%Z /\ HFH2Envelope.done_headers h = false /\ op = Headers false)).

(** ** The rules of HF *)
Inductive breach who (h : HFH2Envelope.header) (pl : bytes) (w : watch) : Prop :=
| Br_envelope f : (* RFC 9113 §§4.2, 6: padding, priority and promise fields *)
    HFH2Envelope.to_block true h pl = inl f -> breach who h pl w
| Br_block f e : (* §§4.3, 6.10; RFC 7541: no decoder can read it, whatever its bounds *)
    HFH2Envelope.to_block true h pl = inr f -> HFH2Frames.step (HFHpack.decode HFHpack.arbitrary) true (w_in w) (w_part_in w) f = ConnectionError e -> breach who h pl w
| Br_settings e : (* §§3.4, 6.5: the settings exchange has no such step *)
    settings_event h pl = Some e -> (forall out t, ~ HFH2ControlSync.progress who (w_ctl w) e out t) -> breach who h pl w
| Br_push f ctx part i p fs : (* §8.4 *)
    HFH2Envelope.to_block true h pl = inr f -> HFH2Frames.step (HFHpack.decode lim) true (w_in w) (w_part_in w) f = Advanced ctx part (Some (i,Fields (Promise p) fs)) ->
    who = Server \/ HFH2ControlSync.reject_promise (w_ctl w) -> breach who h pl w
| Br_state i op f : (* §5.1, HF's [unexpected] *)
    does who h pl w i op -> HFH2StateErrors.unexpected who defaults (streams_of w) i op f -> breach who h pl w
| Br_closed i op e : (* §5.1: a frame on a closed stream that this side never reset *)
    does who h pl w i op -> view (streams_of w) i = HFH2Push.Closed -> HFH2StateErrors.late op (reset_here (w_seen w) i) True e (HFH2StateErrors.Effects False (fun _ => False) (fun _ => False)) (HFH2StateErrors.FailConnection HFH2StateErrors.StreamClosed) -> breach who h pl w
| Br_goaway g : (* §6.8: the last stream goes up *)
    carries who h pl w [Drain g] -> (forall processed dispatched, ~ announce processed dispatched (received (w_snap w)) g) -> breach who h pl w
| Br_flow : (* §6.9: the windows of the connection *)
    HFH2DebtHistory.run (w_flow w) (opens h (streams_of w) ++ [HFH2DebtHistory.Frame HFH2DebtHistory.In_ h pl]) = HFH2DebtHistory.PeerFault -> breach who h pl w
| Br_credit f : (* §6.9.1: the window of one stream *)
    HFH2StateFlow.apply_update (HFH2DebtHistory.window (w_flow w)) (Z.to_nat (HFH2Envelope.sid h)) (credit_of pl) = HFH2StateFlow.Reject f -> breach who h pl w
| Br_head i fin fs : (* §§8.2, 8.3, 8.5: no request has this field section *)
    who = Server -> carries who h pl w [Frame Remote i (Fields (HFH2Frames.Headers fin) fs)] -> view (streams_of w) i = Idle -> (forall m, ~ valid wide (Request m) fs) -> breach who h pl w
| Br_request i e s : (* §8.1.1: the client has ended a request that is none *)
    who = Server -> carries who h pl w [Frame Remote i e] -> goes who (w_snap w) [Frame Remote i e] = Some s -> half_heard (streams s) i || shut (streams s) i = true ->
    ~ lawful (request_of Server i (w_seen w ++ [Frame Remote i e])) -> breach who h pl w
| Br_answer i e fin fs l : (* §§8.2, 8.3.2: after any interim responses, no response has this field section *)
    who = Client -> carries who h pl w [Frame Remote i e] -> skim (reply_of Client i (w_seen w ++ [Frame Remote i e])) = Head fin fs :: l ->
    (forall st, ~ valid wide (Response st) fs) -> breach who h pl w.

(** ** What stands against a lawful frame *)
Inductive limited who (h : HFH2Envelope.header) (pl : bytes) (w : watch) : Prop :=
| Li_block f ctx part item : (* the bounds [lim] of the field decoder *)
    HFH2Envelope.to_block true h pl = inr f -> HFH2Frames.step (HFHpack.decode lim) true (w_in w) (w_part_in w) f = ConnectionError CompressionError ->
    HFH2Frames.step (HFHpack.decode HFHpack.arbitrary) true (w_in w) (w_part_in w) f = Advanced ctx part item -> limited who h pl w
| Li_scheme i e s : (* a scheme other than http and https *)
    who = Server -> carries who h pl w [Frame Remote i e] -> field_values (HFUri.B ":scheme") (head_fields (request_of Server i (w_seen w ++ [Frame Remote i e]))) = [s] -> lower s <> s_http -> lower s <> s_https -> limited who h pl w.

(** ** The classifier *)
Definition on_state who w i op :=
  let v := view (streams_of w) i in
  match advance who v Remote op with
  | None => match v with
            | HFH2Push.Closed => match op with Priority | Update | Reset => AuditOnly | _ => if reset_hereb (w_seen w) i then AuditOnly else Violation end
            | _ => Violation end
  | Some t => if allocate v t && negb (same_end (owner i) (initiator who Remote)) then Violation else AuditOnly end.
Definition rejects_promise (c : HFH2ControlSync.session) :=
  (push (HFH2ControlSync.confirmed c) =? 0)%Z && (push (HFH2ControlSync.advertised c) =? 0)%Z && forallb (fun v => push v =? 0)%Z (HFH2ControlSync.awaiting c).
Definition on_request w s i e :=
  let es := request_of Server i (w_seen w ++ [Frame Remote i e]) in
  let fs := head_fields es in
  if match e with Fields (HFH2Frames.Headers _) gs => idle (streams_of w) i && negb (plausible gs) | _ => false end then Violation
  else if (half_heard (streams s) i || shut (streams s) i) && negb (lawfulb es) then Violation
  else match field_values (HFUri.B ":scheme") fs with [v] => if web_scheme v then AuditOnly else LocalLimit | _ => AuditOnly end.
Definition on_answer w i e :=
  match skim (reply_of Client i (w_seen w ++ [Frame Remote i e])) with Head _ fs :: _ => if answering fs then AuditOnly else Violation | _ => AuditOnly end.
Definition verdict_of who (h : HFH2Envelope.header) (pl : bytes) (w : watch) : verdict :=
  match HFH2Envelope.to_block true h pl with
  | inl _ => Violation
  | inr f =>
      match HFH2Frames.step (HFHpack.decode lim) true (w_in w) (w_part_in w) f with
      | ConnectionError e =>
          match HFH2Frames.step (HFHpack.decode HFHpack.arbitrary) true (w_in w) (w_part_in w) f, e with
          | ConnectionError _, _ => Violation | _, CompressionError => LocalLimit | _,_ => AuditOnly end
      | Advanced ctx _ item =>
          match settle who Remote h pl (w_ctl w) ctx (w_out w) (w_due w) with
          | None =>
              if (HFH2Envelope.kind h =? 4)%Z then
                if HFH2Envelope.ack h then AuditOnly else
                match parameters pl with
                | Some ps => match apply_all (other who) (HFH2ControlSync.effective (w_ctl w)) ps with ConnectionFailure _ => Violation | _ => AuditOnly end
                | None => AuditOnly end
              else if HFH2ControlSync.received (w_ctl w) then AuditOnly else Violation
          | Some _ =>
          match seen_as who Remote h pl item (streams_of w) with
          | None =>
              match item with
              | Some (_,Fields (Promise _) _) => if same_end who Server || rejects_promise (w_ctl w) then Violation else AuditOnly
              | None => match who, view (streams_of w) (Z.to_nat (HFH2Envelope.sid h)) with Client, Idle => Violation | _,_ => AuditOnly end
              | _ => AuditOnly end
          | Some os =>
          match HFH2DebtHistory.run (w_flow w) (opens h (streams_of w) ++ [HFH2DebtHistory.Frame HFH2DebtHistory.In_ h pl]) with
          | HFH2DebtHistory.Fine u =>
              if keeps Remote h (w_flow w) u then
              match goes who (w_snap w) os, os with
              | Some s, [Frame Remote i e] => match who with Server => on_request w s i e | Client => on_answer w i e end
              | None, [Drain g] => if (limit_of (received (w_snap w)) <? last g)%Z then Violation else AuditOnly
              | None, [o] => match operates o with Some (i,op) => if i =? Z.to_nat (HFH2Envelope.sid h) then on_state who w i op else AuditOnly | None => AuditOnly end
              | _,_ => AuditOnly end
              else match HFH2StateFlow.apply_update (HFH2DebtHistory.window (w_flow w)) (Z.to_nat (HFH2Envelope.sid h)) (credit_of pl) with HFH2StateFlow.Reject _ => Violation | _ => AuditOnly end
          | HFH2DebtHistory.PeerFault => Violation
          | _ => AuditOnly end end end end end.

Lemma unfinished w h pl f ctx part : HFH2Envelope.to_block true h pl = inr f -> HFH2Frames.step (HFHpack.decode lim) true (w_in w) (w_part_in w) f = Advanced ctx part None ->
  HFH2Envelope.kind h = 1%Z -> HFH2Envelope.done_headers h = false.
Proof.
  intros B S K. unfold HFH2Envelope.to_block in B. rewrite K in B. destruct (unpad _ _ _); [|discriminate]. destruct (HFH2Envelope.strip_priority _ _); [|discriminate].
  injection B as <-. destruct (HFH2Envelope.done_headers h); [exfalso|reflexivity]. destruct (w_part_in w); [discriminate|]. destruct (Z.to_nat _); [discriminate|].
  unfold HFH2Frames.step, HFH2Frames.block in S. destruct (HFHpack.decode lim (w_in w) _) as [[? ?]|]; discriminate.
Qed.
Lemma on_state_ok who h pl w i op : does who h pl w i op -> on_state who w i op = Violation -> breach who h pl w.
Proof.
  intros I. unfold on_state. destruct (advance _ _ _ _) as [t|] eqn:A.
  - destruct (_ && _) eqn:C; [|discriminate]. intros _. apply andb_true_iff in C as [L O].
    eapply Br_state; [exact I|]. eapply HFH2StateErrors.WrongIdentifier; [exact A|]. intros [_ N]. destruct (N L) as [[_ P] _].
    apply negb_true_iff in O. rewrite P in O. destruct (initiator who Remote); discriminate.
  - destruct (view (streams_of w) i) eqn:V.
    all: try (intros _; eapply Br_state; [exact I|]; apply HFH2StateErrors.WrongState; [rewrite V; discriminate|rewrite V; exact A]).
    intros H. eapply (Br_closed _ _ _ _ i op Management); [exact I|exact V|]. cbn [HFH2StateErrors.late].
    assert (R : reset_hereb (w_seen w) i = false /\ op <> Priority /\ op <> Update /\ op <> Reset) by (destruct op; try discriminate H; destruct (reset_hereb _ _); try discriminate H; repeat split; discriminate).
    destruct R as (R & P & U & S). split; [now apply reset_hereb_ok|]. auto.
Qed.
Theorem verdict_breach who h pl w : verdict_of who h pl w = Violation -> breach who h pl w.
Proof.
  unfold verdict_of. destruct (HFH2Envelope.to_block _ _ _) as [f|f] eqn:B; [intros _; eapply Br_envelope; exact B|].
  destruct (HFH2Frames.step (HFHpack.decode lim) _ _ _ _) as [ctx part item|e] eqn:S.
  2: { destruct (HFH2Frames.step (HFHpack.decode HFHpack.arbitrary) _ _ _ _) as [? ? ?|e'] eqn:S'; [destruct e; discriminate|]. intros _. eapply Br_block; eauto. }
  destruct (settle _ _ _ _ _ _ _ _) as [q|].
  2: { destruct (HFH2Envelope.kind h =? 4)%Z eqn:K.
    - destruct (HFH2Envelope.ack h) eqn:Ak; [discriminate|]. destruct (parameters pl) as [ps|] eqn:P; [|discriminate]. destruct (apply_all _ _ _) eqn:Ap; try discriminate.
      intros _. eapply Br_settings; [unfold settings_event; rewrite K, Ak, P; reflexivity|]. intros out t H. inversion H; subst. congruence.
    - destruct (HFH2ControlSync.received _) eqn:R; [discriminate|]. intros _. eapply Br_settings; [unfold settings_event; rewrite K; reflexivity|]. intros out t H. inversion H; subst. congruence. }
  destruct (seen_as _ _ _ _ _ _) as [os|] eqn:N.
  2: { destruct item as [[i [[fin|p] fs|fin d n|]]|]; try discriminate.
    - destruct (_ || _) eqn:P; [|discriminate]. intros _. eapply Br_push; [exact B|exact S|]. apply orb_true_iff in P as [P|P]; [left; now apply same_end_eq|right].
      unfold rejects_promise in P. rewrite !andb_true_iff, !Z.eqb_eq in P. destruct P as [[P1 P2] P3]. split; [exact P1|]. split; [exact P2|]. apply Forall_forall. intros v I. rewrite forallb_forall in P3. now apply Z.eqb_eq, P3.
    - destruct who; [|discriminate]. destruct (view _ _) eqn:V; try discriminate. intros _. eapply (Br_state _ _ _ _ (Z.to_nat (HFH2Envelope.sid h)) (Headers false)); [split; [reflexivity|right]|].
      { assert (K : HFH2Envelope.kind h = 1%Z) by (cbn [seen_as remote andb] in N; destruct (HFH2Envelope.kind h =? 1)%Z eqn:K; [now apply Z.eqb_eq|discriminate N]).
        split; [exact K|]. split; [exact (unfinished _ _ _ _ _ _ B S K)|reflexivity]. }
      apply HFH2StateErrors.no_idle_server_headers with (e := false). exact V. }
  destruct (HFH2DebtHistory.run _ _) as [u| | |] eqn:F; try discriminate; [|intros _; now apply Br_flow].
  destruct (keeps _ _ _ _).
  2: { destruct (HFH2StateFlow.apply_update _ _ _) as [|f'] eqn:A; try discriminate; intros _; eapply Br_credit; exact A. }
  assert (Ca : carries who h pl w os) by (exists f,ctx,part,item; auto).
  destruct (goes _ _ _) as [s|] eqn:G.
  - destruct os as [|[[|] i e|d i op|g|] [|]]; try discriminate. destruct who.
    { unfold on_answer. destruct (skim _) as [|[fin fs|] l] eqn:K; try discriminate. destruct (answering fs) eqn:Aw; [discriminate|]. intros _.
      eapply Br_answer; [reflexivity|exact Ca|exact K|]. intros st V. rewrite (answering_complete _ _ V) in Aw. discriminate. }
    unfold on_request.
    destruct (match e with Fields (HFH2Frames.Headers _) gs => _ | _ => false end) eqn:Q.
    + intros _. destruct e as [[fin|p] gs|fin d n|]; try discriminate. apply andb_true_iff in Q as [Id P]. eapply (Br_head _ _ _ _ i fin gs); [reflexivity|exact Ca|unfold idle in Id; now destruct (view _ i)|].
      intros m V. destruct (plausible_complete _ _ V) as [X _]. rewrite X in P. discriminate.
    + destruct (_ && _) eqn:L.
      * intros _. apply andb_true_iff in L as [Cl L]. eapply Br_request; [reflexivity|exact Ca|exact G|exact Cl|]. intros X. rewrite (lawful_complete _ X) in L. discriminate.
      * destruct (field_values _ _) as [|v [|]]; try discriminate. destruct (web_scheme v); discriminate.
  - destruct os as [|o [|]]; try discriminate; [|destruct o; discriminate].
    assert (K : match operates o with Some (i,op) => if i =? Z.to_nat (HFH2Envelope.sid h) then on_state who w i op else AuditOnly | None => AuditOnly end = Violation -> breach who h pl w).
    { destruct (operates o) as [[i op]|] eqn:Op; [|discriminate]. destruct (i =? _) eqn:E; [|discriminate]. apply Nat.eqb_eq in E. apply on_state_ok. split; [exact E|]. left. eauto. }
    destruct o as [d i e|d i op|g|]; try exact K. destruct (_ <? _)%Z eqn:L; [|discriminate]. intros _.
    eapply Br_goaway; [exact Ca|]. intros p1 p2 [[_ Up] _]. apply Z.ltb_lt in L. lia.
Qed.
Theorem verdict_limited who h pl w : verdict_of who h pl w = LocalLimit -> limited who h pl w.
Proof.
  unfold verdict_of. destruct (HFH2Envelope.to_block _ _ _) as [f|f] eqn:B; [discriminate|].
  destruct (HFH2Frames.step (HFHpack.decode lim) _ _ _ _) as [ctx part item|e] eqn:S.
  2: { destruct (HFH2Frames.step (HFHpack.decode HFHpack.arbitrary) _ _ _ _) as [? ? ?|e'] eqn:S'; [|discriminate]. destruct e; try discriminate. intros _. eapply Li_block; eauto. }
  destruct (settle _ _ _ _ _ _ _ _).
  2: { repeat match goal with |- context [if ?b then _ else _] => destruct b | |- context [match ?x with _ => _ end] => destruct x end; discriminate. }
  destruct (seen_as _ _ _ _ _ _) as [os|] eqn:N; [|destruct item as [[? [[|] ?|? ? ?|]]|]; try discriminate; [destruct (_ || _); discriminate|destruct who; [destruct (view _ _)|]; discriminate]].
  destruct (HFH2DebtHistory.run _ _); try discriminate. destruct (keeps _ _ _ _); [|destruct (HFH2StateFlow.apply_update _ _ _); discriminate].
  destruct (goes _ _ _) as [s1|] eqn:G.
  - destruct os as [|[[|] i e|d i op|g|] [|]]; try discriminate. destruct who; [unfold on_answer; destruct (skim _) as [|[? fs|] ?]; try discriminate; destruct (answering fs); discriminate|]. unfold on_request.
    destruct (match e with Fields (HFH2Frames.Headers _) gs => _ | _ => false end); [discriminate|]. destruct (_ && _); [discriminate|].
    destruct (field_values _ _) as [|v [|]] eqn:Sc; try discriminate. destruct (web_scheme v) eqn:W; [discriminate|]. intros _. unfold web_scheme in W. apply orb_false_iff in W as [W1 W2].
    eapply Li_scheme; [reflexivity|exists f,ctx,part,item; exact (conj B (conj S N))|exact Sc|intros X; rewrite X in W1; discriminate|intros X; rewrite X in W2; discriminate].
  - assert (K : forall i op, on_state who w i op <> LocalLimit).
    { intros i op. unfold on_state. destruct (advance _ _ _ _); [destruct (_ && _); discriminate|]. destruct (view _ _); try discriminate. destruct op; try discriminate; destruct (reset_hereb _ _); discriminate. }
    destruct os as [|o [|]]; try discriminate; [|destruct o; discriminate].
    destruct o as [d i e|d i op|g|]; [| |destruct (_ <? _)%Z; discriminate|discriminate]; destruct (operates _) as [[j op']|]; try discriminate; destruct (j =? _); try discriminate; intros X; destruct (K _ _ X).
Qed.
