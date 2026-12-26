(** RFC 9113 §§6–7. Complete, successful frame sequences for one
    direction. Prefixes ending in an open block remain legal prefixes. *)
From Stdlib Require Import List Arith Bool Lia ZArith.
From FvHttp Require Import Bytes Spec HFH2Frames.
Import ListNotations.

Section Fragments.
Context {T : Type}.
Variable decode : T -> bytes -> option (T * list field).

Definition sent t frames events u := run decode true t None frames events u None.
Definition id_ok f :=
  match f with First i _ _ _ | More i _ _ | Data i _ _ _ => i <> 0 | Other _ => True end.
Theorem all_nonzero verify t w frames events u end_ :
  run decode verify t w frames events u end_ -> Forall id_ok frames.
Proof.
  induction 1; constructor; auto.
  destruct w,f; cbn [id_ok]; try trivial; intros ->; discriminate.
Qed.
Theorem sender_nonzero t frames events u :
  sent t frames events u -> Forall id_ok frames.
Proof. intros R. eapply all_nonzero; exact R. Qed.

Definition continues f i :=
  match f with First j _ false _ | More j false _ => i = j | _ => False end.
Lemma provenance verify t w f u q x :
  step decode verify t w f = Advanced u (Some q) x ->
  continues f (owner q).
Proof.
  destruct w as [p|], f as [[|i] op last b|[|i] last b|[|i] fin pad d|i];
    try discriminate; cbn [step].
  - destruct (owner p =? S i); [|discriminate].
    destruct last; cbn [block]; [destruct (decode _ _) as [[? ?]|]; discriminate|].
    intros E; injection E as _ <- _. reflexivity.
  - destruct last; cbn [block]; [destruct (decode _ _) as [[? ?]|]; discriminate|].
    intros E; injection E as _ <- _. reflexivity.
  - destruct (unpad _ _ _); discriminate.
Qed.
Definition previous (prefix : list frame) w :=
  match w with None => True | Some q =>
    exists pre f, prefix = pre ++ [f] /\ continues f (owner q) end.
Lemma origin verify t w pre i last b rest events u v :
  run decode verify t w (pre ++ More i last b :: rest) events u v ->
  previous [] w -> exists p f, pre = p ++ [f] /\ continues f i.
Proof.
  assert (G : forall pre t w events start,
    run decode verify t w (pre ++ More i last b :: rest) events u v ->
    previous start w ->
    exists p f, start ++ pre = p ++ [f] /\ continues f i).
  { clear t w events pre. induction pre as [|a pre IH]; intros t w events start R P;
      inversion R as [|? ? ? t' w' x fs xs ? ? A R']; subst.
    - destruct w as [q|]; [|discriminate].
      destruct (contiguous _ _ _ _ _ _ _ _ A) as (l & d & E & _).
      injection E as -> _ _. rewrite app_nil_r. exact P.
    - specialize (IH t' w' xs (start ++ [a]) R').
      rewrite <- app_assoc in IH. apply IH.
      destruct w' as [q|]; [|exact I].
      exists start,a. split; [reflexivity|]. eapply provenance; exact A. }
  apply (G pre t w events []).
Qed.
Theorem no_orphan t pre i last b rest events u :
  sent t (pre ++ More i last b::rest) events u ->
  exists p f, pre = p ++ [f] /\ continues f i.
Proof. intros R. eapply origin; [exact R|exact I]. Qed.

Lemma pending_after verify t w f u w' x i :
  continues f i -> step decode verify t w f = Advanced u w' x ->
  exists q, w' = Some q /\ owner q = i.
Proof.
  destruct f as [j op last b|j last b| |]; try contradiction;
    destruct last; try contradiction; cbn [continues]; intros ->;
    destruct w as [p|],j as [|j]; try discriminate; cbn [step].
  - intros E; injection E as _ <- _. eauto.
  - destruct (owner p =? S j); [|discriminate].
    intros E; injection E as _ <- _. eauto.
Qed.
Lemma complete_tail verify t w pre f rest events u i :
  run decode verify t w (pre ++ f::rest) events u None -> continues f i ->
  exists last b more, rest = More i last b :: more.
Proof.
  revert t w events. induction pre as [|a pre IH]; intros t w events R C;
    inversion R as [|? ? ? t' w' x fs xs ? ? A R']; subst.
  - destruct (pending_after _ _ _ _ _ _ _ _ C A) as (q & -> & <-).
    inversion R' as [|? ? ? ? ? ? ? ? ? ? B _]; subst.
    destruct (contiguous _ _ _ _ _ _ _ _ B) as (l & d & -> & _). eauto.
  - eapply IH; eauto.
Qed.
Theorem sender_follows t pre f rest events u i :
  sent t (pre ++ f::rest) events u -> continues f i ->
  exists last b more, rest = More i last b :: more.
Proof. intros R. eapply complete_tail; exact R. Qed.

Definition continuations i middle final :=
  map (More i false) middle ++ [More i true final].
Lemma finish verify t n op a middle final u fs :
  decode t (a ++ concat middle ++ final) = Some (u,fs) ->
  run decode verify t (Some (Pending (S n) op a)) (continuations (S n) middle final)
    [(S n,Fields op fs)] u None.
Proof.
  revert a. induction middle as [|b middle IH]; intros a D.
  - eapply Consume with (x:=Some (S n,Fields op fs)).
    + rewrite final_fragment. change (concat [] ++ final) with final in D. rewrite D. reflexivity.
    + constructor.
  - eapply Consume with (x:=None).
    + cbn [step owner]. rewrite Nat.eqb_refl. reflexivity.
    + apply IH. rewrite <- app_assoc. cbn [concat] in D. rewrite <- app_assoc in D. exact D.
Qed.
Theorem arbitrary_fragments verify t n op a middle final u fs :
  decode t (a ++ concat middle ++ final) = Some (u,fs) ->
  run decode verify t None (First (S n) op false a :: continuations (S n) middle final)
    [(S n,Fields op fs)] u None.
Proof. intros D. eapply Consume with (x:=None); [reflexivity|apply finish; exact D]. Qed.
Theorem bad_padding t n fin p rest :
  bnat p <= length rest ->
  forallb (fun c => bnat c =? 0) (skipn (length rest - bnat p) rest) = false ->
  step decode true t None (Data (S n) fin true (p::rest)) = ConnectionError ProtocolError /\
  exists content, step decode false t None (Data (S n) fin true (p::rest)) =
    Advanced t None (Some (S n,Payload fin content (length (p::rest)))).
Proof.
  intros H F. apply Nat.leb_le in H. split.
  - apply pad_error. cbn [unpad]. rewrite H,F. reflexivity.
  - eexists. apply charged. cbn [unpad]. rewrite H. reflexivity.
Qed.
End Fragments.

From FvHttp Require Import HFH2Control HFH2ControlSettings HFH2ControlSync
  HFH2Envelope HFHpack HFH2Compression HFHpackAudit.
Section Wire.
Local Open Scope Z_scope.
Variables (eof : bool) (limit : Z) (a b c flags i j k l : byte) (body : bytes).
Let wire := a::b::c::x04::flags::i::j::k::l::body.
Let sid := stream_id i j k l.
Let len := u24 a b c.
Let ack := Z.odd (u8 flags).
Let bad := (limit <? len) || negb (len mod 6 =? 0) || (ack && negb (len =? 0)).
Lemma inspect_wire :
  read_settings eof limit wire =
  if negb (sid =? 0) then Failed Protocol
  else if bad then Failed FrameSize
  else if Nat.ltb (length body) (Z.to_nat len) then need eof
  else payload ack (firstn (Z.to_nat len) body) (skipn (Z.to_nat len) body).
Proof. reflexivity. Qed.
Theorem stream_error : sid <> 0 -> read_settings eof limit wire = Failed Protocol.
Proof. intros I. rewrite inspect_wire, (proj2 (Z.eqb_neq _ _) I). reflexivity. Qed.
Theorem width_error :
  sid = 0 -> len mod 6 <> 0 \/ (ack = true /\ len <> 0) ->
  read_settings eof limit wire = Failed FrameSize.
Proof.
  intros S B. rewrite inspect_wire,S. unfold bad.
  destruct B as [M|[A M]]; rewrite (proj2 (Z.eqb_neq _ _) M);
    [rewrite orb_true_r|rewrite A,orb_true_r]; reflexivity.
Qed.
Theorem truncated : sid = 0 -> bad = false -> (length body < Z.to_nat len)%nat ->
  read_settings eof limit wire = need eof.
Proof. intros S B L. rewrite inspect_wire,S,B,(proj2 (Nat.ltb_lt _ _) L). reflexivity. Qed.
Definition emitted p :=
  send_header limit a b c x04 flags i j k l /\
  Z.of_nat (length body) = len /\ read_settings true limit wire = Read p [].
Theorem sent_settings p :
  emitted p -> sid = 0 /\ len mod 6 = 0 /\ (ack = true -> body = []).
Proof.
  intros [_ [L R]].
  assert (Z0 : sid = 0).
  { destruct (Z.eq_dec sid 0) as [E|E]; auto.
    unfold wire in R. cbn [read_settings] in R.
    unfold sid in E. rewrite (proj2 (Z.eqb_neq _ _) E) in R. discriminate. }
  assert (B : bad = false).
  { destruct bad eqn:E; auto.
    unfold wire in R. cbn [read_settings] in R.
    unfold sid in Z0. unfold bad,len,ack in E. rewrite Z0 in R.
    cbn [negb orb] in R. rewrite E in R. discriminate. }
  unfold bad in B. rewrite !orb_false_iff,negb_false_iff,Z.eqb_eq in B.
  split; auto. split; [tauto|]. intros A.
  destruct B as [_ B]. rewrite A in B. cbn in B.
  apply negb_false_iff in B. apply Z.eqb_eq in B.
  apply length_zero_iff_nil. lia.
Qed.
End Wire.

Definition established who trace u :=
  path who HFH2ControlSync.fresh trace u /\ started u = true.
Theorem first_write who s trace u :
  path who s trace u -> started s = false -> started u = true ->
  exists ps tail, flat_map snd trace = Settings ps :: repeat Ack (deferred s) ++ tail.
Proof.
  intros R. induction R as [s|s e out t rest u P R IH]; intros S U; [congruence|].
  destruct (started t) eqn:T.
  - destruct (first_sent _ _ _ _ _ S P T) as (ps & _ & ->).
    exists ps,(flat_map snd rest). reflexivity.
  - destruct (IH eq_refl U) as (ps & tail & E).
    cbn [flat_map snd]. rewrite E.
    inversion P; subst; cbn [publish started] in T; try congruence.
    + rewrite S. exists ps,(Ack::tail).
      cbn [adopt deferred]. rewrite S. replace (Datatypes.S (deferred s)) with (deferred s + 1) by lia.
      rewrite repeat_app, <- app_assoc. reflexivity.
    + exists ps,tail. reflexivity.
    + exists ps,tail. reflexivity.
Qed.
Theorem both_start client server u v :
  established Client client u -> established Server server v ->
  exists ps qs tail rest, flat_map snd client = Settings ps :: tail /\
    flat_map snd server = Settings qs :: rest.
Proof.
  intros [C X] [S Y].
  destruct (first_write _ _ _ _ C eq_refl X) as (ps & a & A).
  destruct (first_write _ _ _ _ S eq_refl Y) as (qs & b & B).
  exists ps,qs,a,b. auto.
Qed.
Theorem deferred_ack who s ps out t trace u :
  progress who s (Incoming (Settings ps)) out t -> started s = false ->
  path who t trace u -> started u = true ->
  out = [] /\ exists qs tail, flat_map snd trace =
    Settings qs :: Ack :: repeat Ack (deferred s) ++ tail.
Proof.
  intros P S R U. destruct (settings_now _ _ _ _ _ P) as [_ [_ D]].
  destruct (D S) as [-> E]. split; [reflexivity|].
  assert (T : started t = false) by (inversion P; subst; exact S).
  destruct (first_write _ _ _ _ R T U) as (qs & tail & F).
  rewrite E in F. exists qs,tail. exact F.
Qed.
Theorem atomic who s xs ys out t :
  progress who s (Incoming (Settings (xs ++ ys))) out t ->
  exists mid, apply_all (other who) (effective s) xs = Applied mid /\
    apply_all (other who) mid ys = Applied (effective t).
Proof.
  intros P. destruct (settings_now _ _ _ _ _ P) as [A _]. rewrite ordered in A.
  destruct (apply_all _ _ _) eqn:E; [eauto|discriminate].
Qed.
Definition timed s elapsed rtt work budget decision :=
  0 < work /\ rtt + work <= budget /\ timeout s (budget < elapsed) decision.
Theorem not_early s elapsed rtt work budget :
  timed s elapsed rtt work budget (Terminate SettingsTimeout) ->
  rtt + work < elapsed.
Proof. intros [_ [B [E|[_ [L _]]]]]; [discriminate|lia]. Qed.
Theorem after_ack who s out t history fields bytes r n :
  progress who (control s) (Incoming Ack) out t ->
  encode (advance (Incoming Ack) t (decoder s)) history fields bytes r ->
  In n (changes r) ->
  awaiting (control s) = confirmed t :: awaiting t /\
  (n <= limit (confirmed t))%N.
Proof.
  intros P E I. destruct (acknowledged _ _ _ _ P) as (rest & A & B & C).
  split; [congruence|]. rewrite <- C. eapply sent_within_limit; eauto.
Qed.

(** Evaluate all six settings as a single, ordered packet. *)
Theorem six_settings who s h p c w f l t :
  apply_all who s [(1,h);(2,p);(3,c);(4,w);(5,f);(6,l)]%Z = Applied t ->
  peer t = Values h p (Some c) w f (Some l) /\
  active t = shift (initial_window (peer s)) w (active s).
Proof.
  destruct s as [[a b d e g j] xs].
  cbn [apply_all set_one peer active].
  repeat match goal with |- context [if ?x then _ else _] => destruct x eqn:?; cbn [apply_all set_one peer active] end;
    try discriminate; intros E; try injection E as <-; auto.
Qed.

From FvHttp Require Import HFH2Push HFH2State HFH2StateErrors HFH2StateFlow
  HFH2EnvelopeSignals HFH2DetailCodes HFH2Audit HFH2AuditSession HFH2Recovery HFH2Credit.

Theorem final_data who s t :
  HFH2State.advance who s Local (HFH2State.Data true) = Some t ->
  (t = HalfLocal \/ t = Closed) /\
  (forall fin, HFH2State.advance who t Local (HFH2State.Headers fin) = None) /\
  (forall fin, HFH2State.advance who t Local (HFH2State.Data fin) = None).
Proof. destruct s; cbn [HFH2State.advance]; try discriminate; intros E; injection E as <-; auto. Qed.
Theorem remote_data who s fin :
  (exists t, HFH2State.advance who s Remote (HFH2State.Data fin) = Some t) <->
  s = Open \/ s = HalfLocal.
Proof.
  destruct s; cbn [HFH2State.advance]; split; try (intros [t H]; discriminate);
    try (intros; intuition discriminate); eauto.
Qed.
Theorem data_fault who v b i fin :
  view b i <> Open -> view b i <> HalfLocal -> view b i <> Closed ->
  unexpected who v b i (HFH2State.Data fin) (disallowed (view b i)) /\
  covers (Stream,HFH2StateErrors.StreamClosed) (disallowed (view b i)).
Proof.
  intros O L C. split.
  - apply WrongState; [exact C|].
    destruct (view b i); try contradiction; reflexivity.
  - destruct (view b i); cbn [covers disallowed]; auto.
Qed.
Theorem closed_data fin race evidence d n a result :
  late (HFH2State.Data fin) race evidence (Payload fin d n) a result ->
  (result = Discard /\ charged a n) \/
  (~race /\ (result = FailConnection HFH2StateErrors.StreamClosed \/
    (result = FailConnection HFH2StateErrors.ProtocolError /\ evidence))).
Proof. destruct result; cbn [late minimal]; intuition congruence. Qed.
Theorem closed_window p ev result :
  late Update p ev Management (Effects True (fun _ => False) (fun _ => False)) result <->
  result = Discard.
Proof. split; [apply late_update|intros ->; exact I]. Qed.

Definition announcement c f enabled b parent id fs :=
  send_promise c f HFH2Push.Server enabled parent (view b parent) id (view b id) fs /\
  next_id HFH2Control.Server (seen b) id.
Theorem announced_id c f enabled b parent id fs :
  announcement c f enabled b parent id fs ->
  in_range id /\ Nat.Even id /\ view b id = Idle /\
  forall j, In j (seen b) -> owner j = HFH2Control.Server -> j < id.
Proof.
  intros [[_ [_ [_ [_ [[_ [E V]] _]]]]] [[I _] N]]. auto.
Qed.
Theorem choose_reserved b i j fin :
  i <> j -> view b i = ReservedLocal -> view b j = ReservedLocal ->
  HFH2State.advance HFH2Control.Server (view b j) Local (HFH2State.Headers fin) =
    Some (ending HalfRemote Local fin) /\
  view (write b j (ending HalfRemote Local fin)) i = ReservedLocal.
Proof.
  intros N I J. rewrite J. split; [reflexivity|].
  cbn [write view]. rewrite (proj2 (Nat.eqb_neq _ _) N),J. exact I.
Qed.

(** The HPACK block is complete, including its continuation bytes.
    [reset] indicates a race with the local RST_STREAM. *)
Definition take_push p c f l s t parent id old block new fs reset :=
  HFHpack.decode p old block = Some (new,fs) /\ promised c f fs /\
  if reset : bool then
    exists a, move l s (InFlight parent (Fields (Promise id) fs) a) t
  else move l s (Frame Remote parent (Fields (Promise id) fs)) t.
Theorem push_commits p c f l s t parent id old block new fs reset :
  take_push p c f l s t parent id old block new fs reset ->
  (exists r, HFHpack.receive p old block = Some r /\ new = HFHpack.next old r /\
      fs = plain r) /\ view (streams t) id = ReservedRemote /\
  (reset = true -> In parent (resets s)).
Proof.
  intros [D [_ M]]. unfold HFHpack.decode in D.
  destruct (HFHpack.receive p old block) as [r|] eqn:E; [|discriminate].
  injection D as <- <-. split; [exists r; auto|].
  destruct reset.
  - destruct M as [a M]. split; [exact (proj2 (proj2 (reset_promise _ _ _ _ _ _ _ M)))|].
    inversion M; subst; auto.
  - split; [|discriminate].
    inversion M as [d i e op n O _ _| |i j g n _ [_ [_ [T _]]]| |]; subst;
      [discriminate|].
    inversion T as [u A _ _]; subst. cbn [advance_book streams].
    rewrite write_here. destruct (view (streams s) id); inversion A; reflexivity.
Qed.

Definition ping_queue pl waiting output (why : Prop) :=
  ping_request pl /\ (output = (Header 8 6 1 0,pl)::waiting \/ why).
Theorem ping_first pl waiting output :
  ping_queue pl waiting output False ->
  exists pong, ping_reply false pl = Some pong /\ output = pong::waiting.
Proof. intros [_ [->|[]]]. eexists. split; reflexivity. Qed.
Definition notice_payload (a b c d e f g h : byte) (debug : bytes) :=
  a::b::c::d::e::f::g::h::debug.
Theorem debug_roundtrip a b c d e f g h debug :
  parse_notice (notice_payload a b c d e f g h debug) =
    Some (Notice (stream_id a b c d) (u32 e f g h) debug) /\
  length (notice_payload a b c d e f g h debug) = 8 + length debug.
Proof. auto. Qed.
Definition authorized_debug (allowed : nat -> Prop) (log : list (nat * bytes)) :=
  forall who data, In (who,data) log -> allowed who.
Theorem no_unauthorized_debug allowed log who :
  authorized_debug allowed log -> ~allowed who -> forall data, ~In (who,data) log.
Proof. intros P N d E. apply N. eapply P; exact E. Qed.
Theorem unsupported_choices n k supported result :
  registry n = Some k -> supported k = false ->
  (ReasonRead n supported result <-> result = None \/ result = Some Internal).
Proof. unfold ReasonRead. intros -> ->. reflexivity. Qed.

Theorem empty_end who w i s :
  s = Open \/ s = HalfRemote ->
  HFH2StateFlow.sent w i [] true (debit w i 0) /\
  HFH2State.advance who s Local (HFH2State.Data true) = Some (close_end s Local).
Proof. intros [-> | ->]; split; try apply may_finish_empty; reflexivity. Qed.

(** A scheduled receive records the actual transition even if its
    result is a protocol fault. No window is consulted for admission. *)
Section Dispatch.
Context {State Result : Type}.
Variable handle : State -> header -> bytes -> Result.
Definition nonflow resources s h pl (outcome : option Result) fault :=
  kind h <> 0%Z /\ nondata resources fault /\
  match fault with
  | None => outcome = Some (handle s h pl)
  | Some _ => outcome = None
  end.
Theorem processed s h pl outcome fault :
  nonflow True s h pl outcome fault ->
  fault = None /\ outcome = Some (handle s h pl).
Proof.
  intros [_ [N R]]. apply process_nondata in N. subst fault. auto.
Qed.
End Dispatch.

Section Credit.
Local Open Scope Z_scope.
(** Each ledger stores credit that has been freed but not yet granted.
    Stream and connection grants may happen at different times. *)
Definition release w i pending buffered consumed amount threshold urgent next remaining :=
  0 <= pending /\ 0 <= consumed <= buffered /\
  grant w i amount threshold urgent next /\
  0 <= remaining /\ remaining + amount = pending + consumed.
Theorem returned_stream w i p b d n th u next rest :
  release w (S i) p b d n th u next rest ->
  total next = total w /\ credit next (S i) + rest = credit w (S i) + p + d /\
  n <= p + b /\ (th <= n \/ u).
Proof.
  intros [P [D [G [R E]]]]. destruct (stream_only _ _ _ _ _ _ G) as [A [B _]].
  destruct G as [_ [T _]]. split; [exact A|]. split; [lia|]. split; auto; lia.
Qed.
Theorem returned_connection w p b d n th u next rest :
  release w 0%nat p b d n th u next rest ->
  credit next = credit w /\ total next + rest = total w + p + d /\
  n <= p + b /\ (th <= n \/ u).
Proof.
  intros [P [D [G [R E]]]]. destruct (connection_only _ _ _ _ _ G) as [A B].
  destruct G as [_ [T _]]. split; [exact B|]. split; [lia|]. split; auto; lia.
Qed.
Definition reserve_bytes w i := Z.max 0 (Z.min (total w) (credit w i)).
Theorem prepared_after_cut w i pl fin next old new :
  HFH2StateFlow.sent w i pl fin next -> new < old ->
  Z.of_nat (length pl) <= reserve_bytes w i /\
  (pl <> [] -> Z.of_nat (length pl) - credit (adjust w old new) i <= old - new).
Proof.
  intros H L. unfold reserve_bytes. cbn [adjust credit].
  destruct pl as [|x xs].
  - split; [apply Z.le_max_l|contradiction].
  - destruct (sender_observes _ _ _ _ _ H ltac:(discriminate)). lia.
Qed.
End Credit.

Theorem incomplete_header limit w :
  length w < 9 -> read_settings true limit w = Failed HFH2Control.Protocol /\
    read_settings false limit w = Wait.
Proof.
  destruct w as [|a [|b [|c [|d [|e [|f [|g [|h [|i rest]]]]]]]]];
    cbn [length]; intros; try solve [split; reflexivity]; lia.
Qed.

Section Effects.
Local Open Scope Z_scope.
Theorem effective_six who before h p c w f l after out count fs length k :
  progress who before (Incoming (Settings [(1,h);(2,p);(3,c);(4,w);(5,f);(6,l)])) out after ->
  let v := peer (effective after) in
  HFH2Compression.limit v = Z.to_N h /\
  (push_allowed HFH2Control.Server v <-> p = 1) /\
  (may_start v count <-> Z.of_nat count < c) /\
  active (effective after) = shift (initial_window (peer (effective before))) w (active (effective before)) /\
  (length <= max_frame v <-> length <= f) /\
  (advisory v fs Respect <-> section_size fs <= l) /\
  (k <= initial_window v <-> k <= w).
Proof.
  intros P. destruct (settings_now _ _ _ _ _ P) as [A _].
  destruct (six_settings _ _ _ _ _ _ _ _ _ A) as [V W].
  cbn zeta. rewrite V. unfold push_allowed, may_start, advisory.
  cbn [push concurrent max_fields max_frame initial_window].
  split; [reflexivity|]. intuition congruence.
Qed.
Theorem goaway_encoded limit a b c d e f g h data :
  let pl := notice_payload a b c d e f g h data in
  8 + Z.of_nat (length data) <= limit ->
  check limit (Header (Z.of_nat (length pl)) 7 0 0) = None /\
  parse_notice pl = Some (Notice (stream_id a b c d) (u32 e f g h) data).
Proof.
  cbn zeta. intros L. split; [|reflexivity].
  unfold check,HFH2Envelope.width,minimum,stream_ok. cbn [size kind sid].
  rewrite (proj2 (debug_roundtrip _ _ _ _ _ _ _ _ _)), Nat2Z.inj_add.
  replace (Z.of_nat 8) with 8 by reflexivity.
  rewrite (proj2 (Z.ltb_ge _ _) L).
  rewrite (proj2 (Z.leb_le 8 (8 + Z.of_nat (length data))) ltac:(lia)).
  reflexivity.
Qed.
End Effects.

(** The final decode is unique even if a recipient chooses not to
    inspect DATA padding. *)
Theorem same_run {T} (decode : T -> bytes -> option (T * list field))
    verify t w frames first u q :
  HFH2Frames.run decode verify t w frames first u q ->
  forall second v r, HFH2Frames.run decode verify t w frames second v r ->
    first = second /\ u = v /\ q = r.
Proof.
  intros R. induction R as [t w|t w f t' w' x frames xs u q A R IH];
    intros second v r S; inversion S as [|? ? ? t2 w2 y fs2 ys ? ? B D]; subst; auto.
  rewrite A in B. injection B as <- <- <-.
  destruct (IH _ _ _ D) as [-> [-> ->]]. auto.
Qed.
Theorem receive_fragments {T} (decode : T -> bytes -> option (T * list field))
    verify t n op a middle final u fs events v w :
  decode t (a ++ concat middle ++ final) = Some (u,fs) ->
  HFH2Frames.run decode verify t None
    (HFH2Frames.First (S n) op false a :: continuations (S n) middle final) events v w ->
  events = [(S n,Fields op fs)] /\ v = u /\ w = None.
Proof.
  intros D R. eapply same_run; [exact R|].
  apply arbitrary_fragments. exact D.
Qed.

Theorem reserve_sufficient w i pl fin next old new prepared action :
  HFH2StateFlow.sent w i pl fin next -> (new < old)%Z ->
  HFH2StateFlow.in_flight (reserve_bytes w i <= prepared)%Z action ->
  HFH2StateFlow.in_flight (Z.of_nat (length pl) <= prepared)%Z action.
Proof.
  intros S L [B A]. split; [|exact A].
  eapply Z.le_trans; [exact (proj1 (prepared_after_cut _ _ _ _ _ _ _ S L))|exact B].
Qed.

Theorem ack_zero_length a b c flags i j k l body limit p :
  emitted limit a b c flags i j k l body p ->
  Z.odd (u8 flags) = true -> u24 a b c = 0%Z.
Proof.
  intros E A. destruct (sent_settings _ _ _ _ _ _ _ _ _ _ _ E) as [_ [_ Z]].
  destruct E as [_ [L _]]. rewrite (Z A) in L. exact (eq_sym L).
Qed.
