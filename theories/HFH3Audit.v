(** RFC 9114 §§4.1, 5, 6, 7.2.5-6 and RFC 9204 §§2.2, 4.2, 4.4.
    One connection. A registry records successfully typed peer streams.
    Logs below are per receiving endpoint, shared across HTTP streams. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFHpackWire HFQpackTable HFQpackSection
  HFQpackState HFQpackDecode HFQpackBridge HFH3ControlWire HFH3Control
  HFH3Session HFH3Fields HFH3Frames HFH3Lifecycle HFH3Transport.
From FvHttp Require HFGoaway HFH3Transition.
Import ListNotations.

Definition typed who (seen : registry) id k :=
  identifiers (opposite who) Uni id /\ In (id,k) seen.

Definition carrier who seen id :=
  identifiers AtClient Bidi id \/ (who = AtClient /\ typed who seen id Pushed).

(** A push ID is not the stream ID of either the promise or the push.
    The first argument identifies the stream carrying the field section. *)
Inductive source :=
| Block (id : nat) (push : option nat) (wire : bytes)
| Update (id : nat) (wire rest : bytes)
| Local.

Definition observed (p : limits) who seen d src op d' :=
  decoder_step d op d' /\
  match src,op with
  | Block id push wire, Begin s =>
      carrier who seen id /\
      (forall pid, push = Some pid -> who = AtClient /\
        identifiers AtClient Bidi id /\ in_range pid) /\
      receive_block p d id wire s d'
  | Update id wire rest, Instruction cmd =>
      typed who seen id HFH3Control.Encoder /\
      HFQpackWire.read_instruction p wire = Some (cmd,rest)
  | Local, Deliver _ _ _ | Local, Notify _ => True
  | Local, Abandon id _ => carrier who seen id
  | _,_ => False
  end.

Definition on_id id op :=
  match op with
  | Begin s | Deliver s _ _ => stream s = id
  | Abandon i _ => i = id
  | _ => False end.
Definition log := list (source * operation).
Inductive trace p who seen : decoder -> log -> decoder -> Prop :=
| done d : trace p who seen d [] d
| more d src op next tail final :
    observed p who seen d src op next ->
    (forall id f, op = Abandon id f -> Forall (fun x => ~on_id id (snd x)) tail) ->
    trace p who seen next tail final ->
    trace p who seen d ((src,op)::tail) final.

Definition receiver_log p who seen view xs d :=
  streams who seen /\ trace p who seen (from_local view) xs d.

Lemma trace_sound p who seen d xs final :
  trace p who seen d xs final -> sound d -> sound final.
Proof. induction 1; auto. intros S. apply IHtrace. eapply decoder_preserved; eauto. exact (proj1 H). Qed.

Theorem bounded_log p who seen view xs d :
  receiver_log p who seen view xs d -> decoder_bound d.
Proof.
  intros [_ T]. apply (trace_sound _ _ _ _ _ _ T).
  unfold from_local. eapply decoder_invariant. constructor.
Qed.

Theorem blocked_head id s d p who seen fs f tail final rest later :
  take_first id (pending d) = Some (s,rest) -> actual d < ric s ->
  stream later = id ->
  ~ trace p who seen d ((Local,Deliver later fs f)::tail) final.
Proof.
  intros A L E T. inversion T; subst.
  match goal with H : observed _ _ _ _ _ _ _ |- _ =>
    pose proof (not_early _ _ _ _ _ (proj1 H)) as R;
    destruct H as [D _]; inversion D; subst end.
  assert (later = s) by congruence. subst. lia.
Qed.

Theorem abandoned p who seen d id f tail final :
  trace p who seen d ((Local,Abandon id f)::tail) final ->
  (0 < maximum (resident_table d) -> f = Some (HFQpackState.Cancel id)) /\
  Forall (fun x => ~on_id id (snd x)) tail.
Proof.
  intros T. inversion T; subst. split; [|eauto].
  match goal with H : observed _ _ _ _ _ _ _ |- _ =>
    exact (mandatory_cancel _ _ _ _ (proj1 H)) end.
Qed.

(** A complete application projection must consume all received sections
    and all deliveries, in order, on the physical carrier stream. *)
Definition arrivals id (xs : log) :=
  flat_map (fun x => match x with
    | (Block i pid _,Begin s) => if i =? id then [(pid,s)] else []
    | _ => [] end) xs.
Definition deliveries id (xs : log) :=
  flat_map (fun x => match snd x with
    | Deliver s fs f => if stream s =? id then [(s,fs,f)] else []
    | _ => [] end) xs.

Record item := Item {
  promise : option nat;
  compressed : section;
  decoded : list field;
  notice : option feedback
}.
Definition sections id xs (items : list item) :=
  arrivals id xs = map (fun x => (promise x,compressed x)) items /\
  deliveries id xs = map (fun x => (compressed x,decoded x,notice x)) items.

Lemma delivered_ack p who seen d xs final id s fs f :
  trace p who seen d xs final -> In (s,fs,f) (deliveries id xs) ->
  stream s = id /\ (ric s <> 0 -> f = Some (Ack id)).
Proof.
  intros T. induction T; [intros []|].
  unfold deliveries in *. cbn [flat_map snd]. intros M. apply in_app_or in M.
  destruct M as [M|M]; [|auto]. destruct op; try contradiction.
  destruct (stream s0 =? id) eqn:E; [|contradiction].
  apply Nat.eqb_eq in E. destruct M as [Q|[]]. injection Q as -> -> ->.
  split; [assumption|]. rewrite <- E. exact (report_nonzero _ _ _ _ _ (proj1 H)).
Qed.

Theorem promise_ack p who seen view xs final id items x pid :
  receiver_log p who seen view xs final -> sections id xs items -> In x items ->
  promise x = Some pid -> ric (compressed x) <> 0 -> notice x = Some (Ack id).
Proof.
  intros [_ T] [_ D] I _ R.
  assert (M : In (compressed x,decoded x,notice x) (deliveries id xs)).
  { rewrite D. apply in_map_iff. exists x. auto. }
  eapply (proj2 (delivered_ack _ _ _ _ _ _ id (compressed x) (decoded x) (notice x) T M)); auto.
Qed.

Inductive assembly (check : nat -> list field -> Prop) : list item -> list event -> Prop :=
| end_message : assembly check [] []
| data_frame b xs es : assembly check xs es -> assembly check xs (Data b::es)
| unknown_frame xs es : assembly check xs es -> assembly check xs (Unknown::es)
| header_frame x xs es : promise x = None -> assembly check xs es ->
    assembly check (x::xs) (Headers (decoded x)::es)
| promise_frame x pid xs es : promise x = Some pid -> check pid (decoded x) ->
    assembly check xs es -> assembly check (x::xs) (Promise::es).

Definition completed id xs final check events :=
  (forall s, In s (pending final) -> stream s <> id) /\
  (forall f, ~In (Local,Abandon id f) xs) /\
  exists items, sections id xs items /\ assembly check items events.

Theorem no_blocked_completion id xs d check events :
  In id (blocked_ids (actual d) (pending d)) -> ~completed id xs d check events.
Proof.
  rewrite blocked_iff. intros [s [I [E _]]] [N _]. exact (N s I E).
Qed.

Record endpoint who := Endpoint {
  profile : limits;
  registered : registry;
  advertised : HFH3ControlSettings.parameters;
  journal : log;
  last_state : decoder;
  checked : receiver_log profile who registered advertised journal last_state
}.
Arguments journal {who}.
Arguments last_state {who}.
Arguments registered {who}.

Definition paired (server : endpoint AtServer) (client : endpoint AtClient)
    ext hop other check id rid q r m :=
  in_range id /\ exchange ext hop other id rid q r m /\
  completed id (journal server) (last_state server) (fun _ _ => False) q /\
  completed rid (journal client) (last_state client) check r.

Theorem same_carrier server client ext hop other check id rid q r m :
  paired server client ext hop other check id rid q r m ->
  identifiers AtClient Bidi id /\ rid = id /\
  completed id (journal client) (last_state client) check r.
Proof.
  intros [R [E [_ C]]]. destruct (request_pair _ _ _ _ _ _ _ _ R E) as [I ->]. auto.
Qed.

(** A reset before FIN or before section processing finishes, or an
    explicit decision to abandon reading. Connection loss is separate. *)
Definition stop_reading d id (reset fin all_processed abandoned_read : Prop) f next :=
  ((reset /\ (~fin \/ ~all_processed)) \/ abandoned_read) ->
  decoder_step d (Abandon id f) next.

Theorem reset_pending d id f next s :
  In s (pending d) -> stream s = id ->
  stop_reading d id True True
    (forall x, In x (pending d) -> stream x <> id) False f next ->
  (0 < maximum (resident_table d) -> f = Some (HFQpackState.Cancel id)) /\
  (forall x, In x (pending next) -> stream x <> id).
Proof.
  intros I E A. specialize (A (or_introl (conj Logic.I (or_intror (fun P => P s I E))))).
  split; [exact (mandatory_cancel _ _ _ _ A)|].
  inversion A; subst. intros x X. exact (proj2 (proj1 (remove_spec _ _ _) X)).
Qed.

(** A processed push must use its own typed stream and the method of
    the promised request. Promise and stream arrival order is unconstrained. *)
Definition matched_push (bindings : list (nat * nat)) (client : endpoint AtClient) ext hop other
    reqid sid pid limit used req_items req_item m r :=
  identifiers AtClient Bidi reqid /\ typed AtClient (registered client) sid Pushed /\
  in_range pid /\ push_registration AtClient limit used pid = None /\
  sections reqid (journal client) req_items /\ In req_item req_items /\
  promise req_item = Some pid /\ request_control other (decoded req_item) m /\
  In (sid,pid) bindings /\ NoDup (map fst bindings) /\ NoDup (map snd bindings) /\
  pushed ext hop other sid m r /\
  completed sid (journal client) (last_state client) (fun _ _ => False) r.

Theorem push_distinct bindings client ext hop other reqid sid pid limit used items x m r :
  matched_push bindings client ext hop other reqid sid pid limit used items x m r ->
  reqid <> sid /\
  (ric (compressed x) <> 0 -> notice x = Some (Ack reqid)).
Proof.
  intros [[_ R] [[[_ S] _] [_ [_ [A [I [P _]]]]]]]. split.
  - intros E. subst. cbn [opposite residue] in *. congruence.
  - eapply promise_ack; [apply checked|exact A|exact I|exact P].
Qed.

(** A request or promise is initiated only once, even after its ordinary
    stream is retired. A repeated promise is not a new push ID. *)
Definition initiate who (used : list nat) (cut : option nat) id :=
  HFGoaway.may_initiate cut /\ ~ In id used /\ in_range id /\
  HFGoaway.kind_ok (goaway_side who) id = true.

Definition notice_on who seen control old cut :=
  typed who seen control Control /\ in_range cut /\
  HFGoaway.receive (goaway_side who) true old cut = HFGoaway.Cut cut.

Theorem shutdown_step who seen control old cut peer max :
  notice_on who seen control old cut ->
  goaway_update who peer old max cut = Live (Active peer (Some cut) max) /\
  (forall used id, ~ initiate who used (Some cut) id).
Proof.
  intros [_ [_ E]]. split; [unfold goaway_update; now rewrite E|].
  intros used id [N _]. exact (HFGoaway.no_new_requests_or_promises _ N).
Qed.

Theorem client_cut seen control old cut id :
  notice_on AtClient seen control old cut ->
  identifiers AtClient Bidi cut /\
  (cut <= id -> status_of (Some cut) id = NotProcessed).
Proof.
  intros [_ [R H]]. split; [split; [exact R|]|apply not_processed_above].
  destruct (Nat.eq_dec (cut mod 4) 0) as [E|N]; [exact E|].
  change (HFGoaway.receive HFGoaway.Client true old cut = HFGoaway.Cut cut) in H.
  rewrite (HFGoaway.wrong_stream _ _ N) in H. discriminate.
Qed.

Definition peer_end who seen id k (connection_live : Prop) outcome :=
  typed who seen id k /\ (connection_live -> outcome = ended_stream (Some k)).

Theorem critical_lost who seen id k result :
  peer_end who seen id k True result ->
  (k = Control \/ k = HFH3Control.Encoder \/ k = HFH3Control.Decoder) ->
  result = Some ClosedCritical.
Proof.
  intros [_ E] K. rewrite (E I). apply critical_end.
  destruct K as [-> | [-> | ->]]; reflexivity.
Qed.

Definition retire m (recv sent transport_ack waits : Prop) :=
  finished m sent waits recv /\ HFH3Transition.quic_finished recv sent transport_ack.
Theorem section_ack_not_transport m fs f d d' s :
  decoder_step d (Deliver s fs f) d' -> ric s <> 0 ->
  f = Some (Ack (stream s)) /\ ~ retire m True True False False.
Proof.
  intros D N. split; [exact (report_nonzero _ _ _ _ _ D N)|].
  intros [_ [_ F]]. exact F.
Qed.

Example push_cut_arbitrary :
  notice_on AtServer [(2,Control)] 2 None 5 /\
  ~ notice_on AtClient [(3,Control)] 3 None 5.
Proof.
  split.
  - split; [split; [split; [unfold in_range; cbn; lia|reflexivity]|left; reflexivity]|].
    split; [unfold in_range; cbn; lia|reflexivity].
  - intros [_ [_ E]]. discriminate.
Qed.

(** One row per completed ordinary transaction. The same ID can occur
    on an independent connection, but is never freed here by FIN. *)
Record transaction := Transaction {
  request_id : nat;
  response_id : nat;
  request_events : list event;
  response_events : list event;
  method : bytes
}.

Definition completed_set server client ext hop other check rows :=
  NoDup (map request_id rows) /\
  Forall (fun row => paired server client ext hop other check
    (request_id row) (response_id row) (request_events row)
    (response_events row) (method row)) rows.

Lemma distinct_rows rows x y :
  NoDup (map request_id rows) -> In x rows -> In y rows ->
  request_id x = request_id y -> x = y.
Proof.
  induction rows as [|z zs IH]; [intros _ []|].
  intros N X Y E. inversion N as [|a l F D]; subst.
  destruct X as [<-|X], Y as [<-|Y]; auto.
  - exfalso. apply F. rewrite E. now apply in_map.
  - exfalso. apply F. rewrite <- E. now apply in_map.
Qed.

Theorem one_response server client ext hop other check rows x y :
  completed_set server client ext hop other check rows ->
  In x rows -> In y rows -> response_id x = response_id y -> x = y.
Proof.
  intros [D A] X Y E. rewrite Forall_forall in A.
  destruct (A x X) as [_ [[_ [L _]] _]].
  destruct (A y Y) as [_ [[_ [R _]] _]].
  apply (distinct_rows _ _ _ D X Y). congruence.
Qed.
