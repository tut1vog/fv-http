(** One peer's stream registry, HTTP/3 §§6 and 7, QPACK §4.2. This is a
    receiver view. QUIC provides the initiating endpoint and a unique
    stream ID. It does not identify the unidirectional stream type. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3ControlSettings.
From FvHttp Require HFGoaway HFH3Fields.
Import ListNotations.

Inductive side := AtClient | AtServer.
Inductive failure :=
| StreamCreation | ClosedCritical | Unexpected | BadFrame
| BadID | BadSettings | MissingSettings | GeneralProtocol.

Inductive incoming :=
| Control | Encoder | Decoder | Pushed | Requested
| ExtensionStream (code : nat) | IgnoreStream (code : nat).

Definition classify (supported : nat -> bool) ty :=
  match ty with
  | 0 => Control
  | 1 => Pushed
  | 2 => Encoder
  | 3 => Decoder
  | _ => if supported ty then ExtensionStream ty else IgnoreStream ty
  end.
Definition extension_table supported :=
  forall n, supported (reserved_type n) = false.
Definition critical k :=
  match k with Control | Encoder | Decoder => true | _ => false end.

Definition bidirectional who negotiated :=
  match who with
  | AtClient => if negotiated : bool then None else Some StreamCreation
  | AtServer => None
  end.

Definition registry := list (nat * incoming).
Definition occupied k (seen : registry) : Prop := In k (map snd seen).
Definition admission who k seen :=
  match k with
  | Pushed => who = AtClient
  | _ => critical k = true -> ~ occupied k seen
  end.

Inductive open_result :=
| Added (seen : registry)
| Refused (cause : failure).
Inductive register who seen id k : open_result -> Prop :=
| open_once :
    admission who k seen -> register who seen id k (Added ((id,k) :: seen))
| refuse_duplicate :
    ~ admission who k seen -> register who seen id k (Refused StreamCreation).

Theorem registering_critical who seen id k out :
  critical k = true -> occupied k seen ->
  register who seen id k out -> out = Refused StreamCreation.
Proof.
  intros K O R. destruct R as [A|N]; [|reflexivity].
  destruct k; try discriminate; exfalso; exact (A eq_refl O).
Qed.

Theorem duplicate_control who seen id first out :
  register who ((first,Control) :: seen) id Control out ->
  out = Refused StreamCreation.
Proof. apply registering_critical; [reflexivity|left; reflexivity]. Qed.

Theorem client_never_pushes seen id out :
  register AtServer seen id Pushed out -> out = Refused StreamCreation.
Proof.
  intros R. destruct R as [A|N]; [discriminate|reflexivity].
Qed.

Theorem allow_qpack who seen id k :
  (k = Encoder \/ k = Decoder) -> ~ occupied k seen ->
  register who seen id k (Added ((id,k) :: seen)).
Proof. intros [-> | ->] N; constructor; intros _; exact N. Qed.

Definition ended_stream (k : option incoming) :=
  match k with
  | Some typ => if critical typ then Some ClosedCritical else None
  | None => None
  end.
Definition critical_duty k (sent_fin_or_reset asked_to_stop : Prop) :=
  critical k = true -> ~ sent_fin_or_reset /\ ~ asked_to_stop.

Theorem premature_end : ended_stream None = None.
Proof. reflexivity. Qed.
Theorem critical_end k :
  critical k = true -> ended_stream (Some k) = Some ClosedCritical.
Proof. intros K. unfold ended_stream. rewrite K. reflexivity. Qed.

Inductive uni_header :=
| NeedType (pending : bytes)
| EarlyEnd
| Typed (k : incoming) (remaining : bytes).
Definition read_type supported e input :=
  match take_integer input with
  | Some (ty,rest) => Typed (classify supported ty) rest
  | None => match e with Open => NeedType input | _ => EarlyEnd end
  end.

Theorem unknown_reserved supported n :
  extension_table supported ->
  classify supported (reserved_type n) = IgnoreStream (reserved_type n).
Proof.
  intros H. specialize (H n).
  replace (reserved_type n) with (33 + 31 * n) in * by (unfold reserved_type; lia).
  change ((if supported (33 + 31*n) then ExtensionStream (33 + 31*n)
           else IgnoreStream (33 + 31*n)) = IgnoreStream (33 + 31*n)).
  rewrite H. reflexivity.
Qed.

Inductive read_action := Drain | Stop (code : nat).
Definition reserved_code code := exists n, code = reserved_type n.
Definition ignore_unknown act (further connection_error why : Prop) :=
  ~ further /\ ~ connection_error /\
  match act with
  | Drain => True
  | Stop code => code = 259 \/ reserved_code code \/ why
  end.
Definition pad_end e code (why : Prop) :=
  e = Fin \/ (e = Reset /\ (code = 256 \/ reserved_code code \/ why)).
Definition send_type (changes known_supported : Prop) :=
  changes -> known_supported.
Definition pre_type (discarded why : Prop) := ~ discarded \/ why.
Definition pre_push_id (aborted why : Prop) := ~ aborted \/ why.

Theorem ignore_choices :
  ignore_unknown Drain False False False /\
  ignore_unknown (Stop 259) False False False.
Proof. unfold ignore_unknown. intuition. Qed.

Theorem reserved_idle :
  pad_end Fin 0 False /\ pad_end Reset 256 False.
Proof. unfold pad_end. intuition. Qed.

Theorem opt_in :
  send_type False False /\ ~ send_type True False.
Proof. unfold send_type. tauto. Qed.

(** Transport parameters and obligations at connection start. *)
Definition transport_uni streams credit (why : Prop) :=
  3 <= streams /\ (1024 <= credit \/ why).
Definition transport_bidi streams window (why_min why_parallel : Prop) :=
  ((0 < streams /\ 0 < window) \/ why_min) /\ (100 <= streams \/ why_parallel).
Definition critical_first (ready additional why : Prop) :=
  additional -> ready \/ why.
Definition control_credit (sufficient why : Prop) := sufficient \/ why.
Definition qpack_open (encoder decoder uses_encoder : Prop) capacity :=
  (uses_encoder -> encoder) /\ (capacity <> 0 -> decoder).

Theorem three_required n credit why :
  transport_uni n credit why -> 3 <= n.
Proof. intros [H _]. exact H. Qed.
Example optional_streams : qpack_open False False False 0.
Proof. unfold qpack_open. intuition. Qed.

(** Placement is separate from payload layout and sequencing. *)
Definition placement who k f :=
  match f with
  | FProhibited _ => false
  | FData _ | FHeaders _ =>
      match k with Requested | Pushed => true | _ => false end
  | FSettings _ | FCancel _ | FGoaway _ =>
      match k with Control => true | _ => false end
  | FMaxPush _ =>
      match who,k with AtServer,Control => true | _,_ => false end
  | FPromise _ _ =>
      match who,k with AtClient,Requested => true | _,_ => false end
  | FUnknown _ _ =>
      match k with Control | Requested | Pushed => true | _ => false end
  end.

Definition placement_error who k f :=
  if placement who k f then None else Some Unexpected.

Theorem only_control who k pairs :
  placement who k (FSettings pairs) = true -> k = Control.
Proof. destruct k; discriminate || reflexivity. Qed.

Theorem no_message_on_control who pl :
  placement_error who Control (FData pl) = Some Unexpected /\
  placement_error who Control (FHeaders pl) = Some Unexpected.
Proof. split; reflexivity. Qed.

Theorem no_client_promise k id pl :
  placement_error AtServer k (FPromise id pl) = Some Unexpected.
Proof. reflexivity. Qed.

Theorem no_server_maximum k id :
  placement_error AtClient k (FMaxPush id) = Some Unexpected.
Proof. reflexivity. Qed.

Theorem reserved_never_sent who k ty :
  placement who k (FProhibited ty) = false.
Proof. reflexivity. Qed.

Definition within (limit : option nat) (id : nat) :=
  match limit with Some bound => id <= bound | None => False end.

Definition max_update (old : option nat) (id : nat) :=
  match old with Some x => x <=? id | None => true end.
Definition cancel_valid who limit (promised : list nat) id :=
  within limit id /\ (who = AtServer -> In id promised).

(** A promise can be repeated verbatim on another request stream.
    The equality is of decoded ordered pairs, including duplicate lines. *)
Definition promises := list (nat * list field).
Definition consistent (past : promises) id fs :=
  forall old, In (id,old) past -> fs = old.
Definition promise_sent limit past id fs (long_gap why : Prop) :=
  within limit id /\ consistent past id fs /\ (long_gap -> why).
Definition compare_promise past id fs (compared associated why_c why_a : Prop) :=
  (exists old, In (id,old) past) ->
  (compared \/ why_c) /\ (consistent past id fs -> associated \/ why_a).
Definition promise_result limit past id fs (noticed : Prop) (out : option failure) :=
  (~ within limit id -> out = Some BadID) /\
  (within limit id -> noticed -> ~ consistent past id fs -> out = Some GeneralProtocol).

Theorem promise_changed past id fs old limit out :
  In (id,old) past -> fs <> old -> within limit id ->
  promise_result limit past id fs True out -> out = Some GeneralProtocol.
Proof.
  intros E N W [_ X]. apply X; [exact W|exact I|]. intros C. exact (N (C old E)).
Qed.

Theorem reordered_cancel limit id :
  within limit id ->
  cancel_valid AtClient limit [] id /\ ~ cancel_valid AtServer limit [] id.
Proof. unfold cancel_valid. cbn. intuition discriminate. Qed.

Inductive push_phase := NotOpened | Sending | Sent.
Definition on_cancel phase (created reset why : Prop) :=
  match phase with
  | NotOpened => ~ created \/ why
  | Sending => reset \/ why
  | Sent => True
  end.
Definition notify_cancel (unfulfilled notified why : Prop) :=
  unfulfilled -> notified \/ why.
Definition cancel_before_stream (received send_cancel why : Prop) :=
  received -> ~ send_cancel \/ why.
Definition late_push (aborted_with_cancelled why : Prop) :=
  aborted_with_cancelled \/ why.

Theorem after_sent :
  on_cancel Sent False True False /\ on_cancel Sent False False False.
Proof. split; exact I. Qed.

Definition push_registration who limit used id :=
  if existsb (Nat.eqb id) used then Some BadID
  else match who,limit with
       | AtServer,_ => Some StreamCreation
       | AtClient,None => Some BadID
       | AtClient,Some b => if id <=? b then None else Some BadID
       end.

Theorem duplicate_push bound ids id :
  In id ids -> push_registration AtClient bound ids id = Some BadID.
Proof.
  intros I0. assert (X : existsb (Nat.eqb id) ids = true).
  { apply existsb_exists. exists id. split; [exact I0|apply Nat.eqb_refl]. }
  unfold push_registration. rewrite X. reflexivity.
Qed.

(** Incremental control-stream processing. Settings are committed as
    a unit only after their complete payload has been decoded. *)
Inductive control_state :=
| NeedSettings
| Active (peer : parameters) (last_goaway maximum_push : option nat).
Inductive outcome := Live (state : control_state) | Fatal (reason : failure).

Record context := Ctx {
  receiver : side;
  known_extension : nat -> Prop;
  defaults : parameters;
  local_max_push : option nat;
  local_promises : list nat;
  early_compatible : settings_list -> parameters -> Prop
}.

Definition goaway_side who :=
  match who with AtClient => HFGoaway.Client | AtServer => HFGoaway.Server end.
Definition goaway_update who peer old max id :=
  match HFGoaway.receive (goaway_side who) true old id with
  | HFGoaway.Cut n => Live (Active peer (Some n) max)
  | _ => Fatal BadID
  end.
Definition increase peer old max id :=
  if max_update max id then Live (Active peer old (Some id)) else Fatal BadID.

Definition control_enter c fs p :=
  process_settings (known_extension c) (defaults c) fs (Applied p) /\
  early_compatible c fs p.
Definition first_bad c fs :=
  process_settings (known_extension c) (defaults c) fs SettingsError \/
  exists p, process_settings (known_extension c) (defaults c) fs (Applied p) /\
      ~ early_compatible c fs p.

Definition cancel_ok c max id :=
  let bound := match receiver c with AtClient => local_max_push c | AtServer => max end in
  cancel_valid (receiver c) bound (local_promises c) id.

Definition transition c st f out :=
  match st with
  | NeedSettings =>
      match f with
      | FSettings fs =>
          (exists p, control_enter c fs p /\ out = Live (Active p None None)) \/
          (first_bad c fs /\ out = Fatal BadSettings)
      | _ => out = Fatal MissingSettings
      end
  | Active p g m =>
    if placement (receiver c) Control f then
      match f with
      | FCancel id =>
          (cancel_ok c m id /\ out = Live st) \/
          (~ cancel_ok c m id /\ out = Fatal BadID)
      | FGoaway id => out = goaway_update (receiver c) p g m id
      | FMaxPush id => out = increase p g m id
      | FUnknown _ _ => out = Live st
      | _ => out = Fatal Unexpected
      end
    else out = Fatal Unexpected
  end.

Theorem first_is_settings c f st :
  transition c NeedSettings f (Live st) ->
  exists fs p, f = FSettings fs /\ control_enter c fs p /\ st = Active p None None.
Proof.
  destruct f; try discriminate.
  cbn [transition]. intros [(p & C & E)|[_ F]]; [|discriminate].
  injection E as ->. eauto.
Qed.

Theorem first_missing c f :
  (forall fs, f <> FSettings fs) -> transition c NeedSettings f (Fatal MissingSettings).
Proof. intros N. destruct f; try reflexivity. exfalso. eapply N. reflexivity. Qed.

Theorem repeated_settings c p g m fs out :
  transition c (Active p g m) (FSettings fs) out <-> out = Fatal Unexpected.
Proof. reflexivity. Qed.

Theorem late_unknown c p g m ty pl out :
  transition c (Active p g m) (FUnknown ty pl) out <-> out = Live (Active p g m).
Proof. reflexivity. Qed.

Theorem goaway_increase c p prev max id :
  prev < id ->
  transition c (Active p (Some prev) max) (FGoaway id) (Fatal BadID).
Proof.
  intros L. cbn [transition placement]. unfold goaway_update.
  rewrite (HFGoaway.increased _ _ _ L). reflexivity.
Qed.

Theorem max_decrease c p g prev id :
  receiver c = AtServer -> id < prev ->
  transition c (Active p g (Some prev)) (FMaxPush id) (Fatal BadID).
Proof.
  intros R L. unfold transition. rewrite R. cbn [placement increase max_update].
  apply Nat.leb_gt in L. unfold increase, max_update. rewrite L. reflexivity.
Qed.

Theorem settings_stable c p g m f st :
  transition c (Active p g m) f (Live st) ->
  exists g' m', st = Active p g' m'.
Proof.
  unfold transition. destruct (placement (receiver c) Control f); [|discriminate].
  destruct f; try discriminate.
  - intros [[_ E]|[_ F]]; [injection E as ->; eauto|discriminate].
  - unfold goaway_update. destruct (HFGoaway.receive _ _ _ _); try discriminate.
    intros E. injection E as ->. eauto.
  - unfold increase. destruct (max_update m id); [|discriminate].
    intros E. injection E as ->. eauto.
  - intros E. injection E as ->. eauto.
Qed.

Inductive control_trace : control_state -> list (context * frame) -> control_state -> Prop :=
| ctrl_nil st : control_trace st [] st
| ctrl_more st c f st' rest last :
    transition c st f (Live st') ->
    control_trace st' rest last ->
    control_trace st ((c,f) :: rest) last.

Theorem remains_active p g m frames st :
  control_trace (Active p g m) frames st ->
  (exists g' m', st = Active p g' m') /\
  forall c fs, ~ In (c,FSettings fs) frames.
Proof.
  revert g m st. induction frames as [|[c f] rest IH]; intros g m st T.
  - inversion T; subst. split; [eauto|intros c fs F; inversion F].
  - inversion T as [|? ? ? s ? ? H R]; subst.
    destruct (settings_stable _ _ _ _ _ _ H) as (g' & m' & ->).
    destruct (IH g' m' st R) as [S N]. split; [exact S|].
    intros d fs [E|I0]; [|exact (N d fs I0)].
    injection E as -> ->. apply repeated_settings in H. discriminate.
Qed.

Theorem exactly_one c f rest st :
  control_trace NeedSettings ((c,f) :: rest) st ->
  exists fs p g m, f = FSettings fs /\ control_enter c fs p /\
    st = Active p g m /\ forall d xs, ~ In (d,FSettings xs) rest.
Proof.
  intros T. inversion T as [|? ? ? s ? ? H R]; subst.
  destruct (first_is_settings _ _ _ H) as (fs & p & E & A & ->).
  destruct (remains_active _ _ _ _ _ R) as [(g & m & Z) N].
  exists fs,p,g,m. auto.
Qed.

(** A retained prefix is combined with the next chunk. After one
    complete frame, the caller continues on the unconsumed suffix,
    retaining the same transport end marker. *)
Inductive wire_result :=
| Buffering (p : bytes) (state : control_state)
| Advance (remaining : bytes) (state : control_state)
| Close (reason : failure).

Definition ingest c st pending chunk e r :=
  match read_one e (pending ++ chunk) with
  | More p => r = Buffering p st
  | Done | Aborted => r = Close ClosedCritical
  | FrameError => r = Close BadFrame
  | Next f rest =>
    (exists st', transition c st f (Live st') /\ r = Advance rest st') \/
    (exists err, transition c st f (Fatal err) /\ r = Close err)
  end.

Theorem retain_partial c st pending chunk r :
  envelope (pending ++ chunk) = None ->
  (ingest c st pending chunk Open r <-> r = Buffering (pending ++ chunk) st).
Proof. intros E. unfold ingest, read_one. rewrite E. reflexivity. Qed.

Theorem never_fin c st :
  ingest c st [] [] Fin (Close ClosedCritical) /\
  ingest c st [] [] Reset (Close ClosedCritical).
Proof. split; reflexivity. Qed.

Theorem wire_progress c st pending chunk e tail st' :
  ingest c st pending chunk e (Advance tail st') ->
  length tail < length (pending ++ chunk).
Proof.
  unfold ingest. destruct (read_one e (pending ++ chunk)) eqn:E; try discriminate.
  intros [(s & _ & H)|(err & _ & H)]; [|discriminate].
  injection H as -> _. destruct (exact_next _ _ _ _ E) as (f0 & _ & _ & L).
  exact L.
Qed.

(** The peer identity, parameter registry and early-data agreement are
    fixed. The local MAX_PUSH_ID and issued promises can change between
    receive steps. *)
Definition same_peer a b :=
  receiver a = receiver b /\ known_extension a = known_extension b /\
  defaults a = defaults b /\ early_compatible a = early_compatible b.

Inductive streams who : registry -> Prop :=
| streams_nil : streams who []
| streams_add seen id k :
    streams who seen -> ~ In id (map fst seen) ->
    register who seen id k (Added ((id,k) :: seen)) ->
    streams who ((id,k) :: seen).

Theorem unique_critical who seen k x y :
  streams who seen -> critical k = true ->
  In (x,k) seen -> In (y,k) seen -> x = y.
Proof.
  intros S K. induction S as [|seen id t T IH F A].
  - intros H. contradiction.
  - inversion A as [D|]; subst. intros [X|X] [Y|Y].
    + congruence.
    + injection X as _ ->. assert (occupied k seen).
      { unfold occupied. apply (in_map snd) in Y. exact Y. }
      destruct k; try discriminate; exfalso; apply (D eq_refl); assumption.
    + injection Y as _ ->. assert (occupied k seen).
      { unfold occupied. apply (in_map snd) in X. exact X. }
      destruct k; try discriminate; exfalso; apply (D eq_refl); assumption.
    + exact (IH X Y).
Qed.

Definition session c seen id frames state :=
  streams (receiver c) seen /\ In (id,Control) seen /\
  Forall (fun cf => same_peer c (fst cf)) frames /\
  control_trace NeedSettings frames state.

Theorem one_control c seen id frames state id' frames' state' :
  session c seen id frames state -> session c seen id' frames' state' -> id = id'.
Proof.
  intros [S [I0 _]] [_ [I1 _]].
  exact (unique_critical _ _ Control _ _ S eq_refl I0 I1).
Qed.

Definition sender_start controls first (started_at_beginning : Prop) why :=
  (exists id : nat, controls = [id]) /\ started_at_beginning /\
  exists pairs, first = FSettings pairs /\ send_settings pairs why.
Definition sender_later who f :=
  placement who Control f = true /\ (forall pairs, f <> FSettings pairs).
Theorem no_later_settings who pairs :
  ~ sender_later who (FSettings pairs).
Proof. intros [_ N]. exact (N pairs eq_refl). Qed.

(** RFC 9114 §4.6. Push eligibility uses the cacheability of the
    promised request, distinct from the cacheability of its response. *)
Definition sequential (next id : nat) (why : Prop) := id = next \/ why.
Definition pushable fs (authoritative : bytes -> Prop)
    (cacheable safe content trailers : Prop) :=
  cacheable /\ safe /\ ~ content /\ ~ trailers /\
  exists a, field_values HFH3Fields.authority_name fs = [a] /\ a <> [] /\ authoritative a.
Definition verify_origin (already checked failed authoritative : Prop) :=
  (~ already -> checked) /\ (failed -> ~ authoritative).
Definition reject_promise (cacheable safe_known has_content authoritative
    cancelled why used stored : Prop) :=
  (~ cacheable \/ ~ safe_known \/ has_content \/ ~ authoritative) ->
  (cancelled \/ why) /\ ~ used /\ ~ stored.
Definition prefer_initial (before_reference why : Prop) := before_reference \/ why.
Definition wait_for_promise (expired abort discard why : Prop) :=
  expired -> (abort /\ discard) \/ why.
Definition cache_push (response_cacheable stored : Prop) :=
  stored -> response_cacheable.
Definition associated_use (considered : bool) (ids : list nat) : option (list nat) :=
  if considered then Some ids else None.
Inductive push_delivery := Store | ApplicationOnly | Drop.
Definition external_push (response_cacheable : Prop) act :=
  cache_push response_cacheable (act = Store).

Theorem unverified_origin already checked failed authoritative
    cacheable safe has_content cancelled why used stored :
  verify_origin already checked failed authoritative -> failed ->
  reject_promise cacheable safe has_content authoritative cancelled why used stored ->
  ~ used /\ ~ stored.
Proof. unfold verify_origin, reject_promise. intuition. Qed.

Theorem separate_app :
  external_push False ApplicationOnly /\ external_push False Drop.
Proof. unfold external_push, cache_push. intuition discriminate. Qed.

Theorem push_limit max id used :
  ~ within max id -> push_registration AtClient max used id = Some BadID.
Proof.
  unfold push_registration. destruct (existsb (Nat.eqb id) used); [reflexivity|].
  destruct max as [n|]; [|reflexivity]. cbn [within]. intros N.
  apply Nat.nle_gt in N. apply Nat.leb_gt in N. rewrite N. reflexivity.
Qed.
