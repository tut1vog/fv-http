(** A client-side, post-decompression observation. Both directions
    share a chronological stream book. Settings are supplied as two
    effective limits for an interval with no settings change. *)
From Stdlib Require Import List ZArith Bool Lia.
From FvHttp Require Import Bytes Spec HFH2Fields HFH2Frames HFH2Message HFH2Push
  HFH2Control HFH2ControlSettings HFH2State HFH2StateErrors HFH2EnvelopeSignals HFH2Audit.
Import ListNotations.

Record limits := Limits { by_client : values; by_server : values }.
Definition bound l i :=
  match owner i with Client => by_server l | Server => by_client l end.

Inductive observation :=
| Frame (d : direction) (i : nat) (e : unit_event)
| Control (d : direction) (i : nat) (op : operation)
| Drain (g : notice)
| InFlight (i : nat) (e : unit_event) (a : effects).

Definition message_op e :=
  match e with
  | Fields (HFH2Frames.Headers fin) _ => Some (Headers fin)
  | Payload fin _ _ => Some (Data fin)
  | _ => None
  end.

Record snapshot := Snap {
  streams : book;
  received : option notice;
  resets : list nat
}.
Definition start := Snap blank None [].
Definition advance_book s n := Snap n (received s) (resets s).

(** PUSH_PROMISE here is already checked for request semantics. Its
    parent is a client stream and its promised stream is reserved even
    when the parent was locally reset while the promise was in flight. *)
Definition reserve_in l s parent id n :=
  proper Client parent /\ push (by_client l) = 1%Z /\
  checked Client (bound l id) (streams s) Remote id Reserve n.

Inductive move l s : observation -> snapshot -> Prop :=
| Ordinary d i e op n :
    message_op e = Some op ->
    (d = Local -> view (streams s) i = Idle -> open_allowed (received s)) ->
    checked Client (bound l i) (streams s) d i op n ->
    move l s (Frame d i e) (advance_book s n)
| Manage d i op n :
    (op = Reset \/ op = Priority \/ op = Update) ->
    checked Client (bound l i) (streams s) d i op n ->
    move l s (Control d i op)
      (Snap n (received s)
        (match d,op with Local,Reset => i :: resets s | _,_ => resets s end))
| PromiseOn i id fs n :
    (view (streams s) i = Open \/ view (streams s) i = HalfLocal) ->
    reserve_in l s i id n ->
    move l s (Frame Remote i (Fields (Promise id) fs)) (advance_book s n)
| Shutdown g :
    (0 <= last g <= limit_of (received s))%Z ->
    move l s (Drain g) (Snap (streams s) (Some g) (resets s))
| DiscardLate i e a n :
    In i (resets s) -> view (streams s) i = Closed ->
    minimal e a ->
    (match e with Fields (Promise id) _ => reserve_in l s i id n
                  | _ => n = streams s end) ->
    move l s (InFlight i e a) (advance_book s n).

Inductive run l : snapshot -> list observation -> snapshot -> Prop :=
| Done s : run l s [] s
| Next s o t os u : move l s o t -> run l t os u -> run l s (o::os) u.

Definition half d os := flat_map (fun o =>
  match d,o with
  | Local, Frame Local i e | Remote, Frame Remote i e => [(i,e)]
  | _,_ => []
  end) os.

Lemma discarded d i e a os :
  half d (InFlight i e a :: os) = half d os.
Proof. destruct d; reflexivity. Qed.

Lemma retained_effects l s i e a t : move l s (InFlight i e a) t ->
  view (streams s) i = Closed /\ minimal e a.
Proof. intros M. inversion M; subst; auto. Qed.

Lemma move_history l s o t :
  move l s o t -> HFH2State.history Client (streams s) (streams t).
Proof.
  intros M. destruct M as [d i e op n _ _ T|d i op n _ T|
    i id fs n _ [_ [_ T]]|g _|i e a n _ _ _ E]; cbn [advance_book streams].
  - eapply Go; [constructor|exact T].
  - eapply Go; [constructor|exact T].
  - eapply Go; [constructor|exact T].
  - constructor.
  - destruct e as [[fin|id] fs| |]; try (subst n; constructor).
    destruct E as [_ [_ T]]. eapply Go; [constructor|exact T].
Qed.

Lemma run_closed l s os t i :
  run l s os t -> view (streams s) i = Closed -> view (streams t) i = Closed.
Proof.
  intros R. induction R as [|s o t os u M R IH]; auto.
  intros E. apply IH. eapply stays_closed; [exact (move_history _ _ _ _ M)|exact E].
Qed.

Theorem no_reopen_after_reset l s d i os t :
  run l s (Control d i Reset :: os) t -> view (streams t) i = Closed.
Proof.
  intros R. inversion R as [|? ? m ? ? M S]; subst.
  eapply run_closed; [exact S|]. inversion M; subst.
  cbn [streams]. eapply reset_terminal; eassumption.
Qed.

Theorem no_local_after_fin l s i e t :
  view (streams s) i = HalfLocal \/ view (streams s) i = Closed ->
  ~ move l s (Frame Local i e) t.
Proof.
  intros E M. inversion M as [d j f op n O _ [T _]| | | |]; subst.
  inversion T as [u A _ _]; subst.
  destruct e as [[fin|id] fs|fin data size|]; inversion O; subst;
    destruct E as [E|E]; rewrite E in A; discriminate.
Qed.

Lemma draining l s o t : move l s o t -> received s <> None -> received t <> None.
Proof. intros M. destruct M; cbn [advance_book received]; congruence. Qed.

Theorem stop_open l s os t i e u :
  received s <> None -> run l s os t -> view (streams t) i = Idle ->
  ~ move l t (Frame Local i e) u.
Proof.
  intros N R. assert (D : received t <> None).
  { induction R; auto. apply IHR. eapply draining; eauto. }
  intros I M. inversion M as [d j f op n O G T| | | |]; subst. exact (D (G eq_refl I)).
Qed.

(** A completed ordinary exchange uses the same chronological events
    for the lifecycle, the two projections and the identifier history.
    A GOAWAY guarantee of nonprocessing excludes a completed response. *)
Definition complete l c s i m st req rsp os t :=
  view (streams s) i = Idle /\
  (exists fin tail, os = Frame Local i (Fields (HFH2Frames.Headers fin) req) :: tail) /\
  run l s os t /\ view (streams t) i = Closed /\
  (Z.of_nat i <= limit_of (received t))%Z /\
  exchange c (seen (streams s)) i m st req rsp (half Local os) (half Remote os).

Theorem associated l c s i m st req rsp os t :
  complete l c s i m st req rsp os t ->
  proper Client i /\ ~ In i (seen (streams s)) /\
  HFH2Message.request c m req (project i (half Local os)) /\
  HFH2Message.response c m st rsp (project i (half Remote os)).
Proof.
  intros (I & (fin & tail & ->) & R & _ & _ & [[N _] A]).
  split; [|auto]. inversion R as [|? ? n ? ? M _]; subst.
  inversion M as [d j e op b O _ T| | | |]; subst. inversion O; subst.
  exact (proj1 (request_identifier _ _ _ _ _ T I)).
Qed.

Theorem cannot_finish_above_last l c s i m st req rsp os t g :
  received t = Some g -> (last g < Z.of_nat i)%Z ->
  ~ complete l c s i m st req rsp os t.
Proof.
  intros G L (_ & _ & _ & _ & B & _). rewrite G in B. unfold limit_of in B. lia.
Qed.

Definition session_exchange l c prefix i m st req rsp os t :=
  exists s, run l start prefix s /\ complete l c s i m st req rsp os t.

Theorem client_only l c prefix i m st req rsp os t :
  session_exchange l c prefix i m st req rsp os t -> Nat.Odd i.
Proof.
  intros [s [_ H]]. apply odd_client.
  exact (proj1 (associated _ _ _ _ _ _ _ _ _ _ H)).
Qed.

Theorem no_idle_reply l s i fin fs t :
  view (streams s) i = Idle ->
  ~ move l s (Frame Remote i (Fields (HFH2Frames.Headers fin) fs)) t.
Proof.
  intros I M. inversion M as [d j f op n O G [T _]| | | |]; subst.
  inversion O; subst. inversion T as [u A _ _]; subst. rewrite I in A. discriminate.
Qed.

Theorem no_frame_after_reset l s d i os t d' e u :
  run l s (Control d i Reset :: os) t ->
  ~ move l t (Frame d' i e) u.
Proof.
  intros R M. pose proof (no_reopen_after_reset _ _ _ _ _ _ R) as C.
  inversion M as [a j f op n O G [T _]| |j id fs n E _| |]; subst.
  - inversion T as [v A _ _]; subst. rewrite C in A.
    destruct e as [[fin|id] fs|fin data size|]; inversion O; subst; discriminate.
  - intuition congruence.
Qed.

Lemma decreases l s os t :
  run l s os t -> (limit_of (received t) <= limit_of (received s))%Z.
Proof.
  intros R. induction R as [|s o t os u M R IH]; [lia|].
  eapply Z.le_trans; [exact IH|]. destruct M; cbn [advance_book received]; try apply Z.le_refl.
  unfold limit_of at 1. tauto.
Qed.

Theorem no_remote_after_fin l s i e t :
  view (streams s) i = HalfRemote ->
  ~ move l s (Frame Remote i e) t.
Proof.
  intros C M. inversion M as [a j f op n O G [T _]| |j id fs n E _| |]; subst.
  - inversion T as [v A _ _]; subst. rewrite C in A.
    destruct e as [[fin|id] fs|fin data size|]; inversion O; subst; discriminate.
  - intuition congruence.
Qed.

Theorem reset_promise l s i id fs a t :
  move l s (InFlight i (Fields (Promise id) fs) a) t ->
  decoded a /\ reserved a id /\ view (streams t) id = ReservedRemote.
Proof.
  intros M. inversion M as [| | | |j e z n _ _ D R]; subst.
  destruct R as [_ [_ [T _]]]. destruct D as [D A].
  split; [exact D|]. split; [exact A|].
  inversion T as [u Q _ _]; subst. cbn [advance_book streams].
  rewrite write_here. destruct (view (streams s) id); inversion Q; reflexivity.
Qed.
