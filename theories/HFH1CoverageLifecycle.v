(** RFC 9112 §9. Connection policy superimposed on SStep/KStep.
    All observations are local to one connection except RelayRecovery. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFContext HFMethod
  HFOctets HFServerRead HFClientRead HFPersist.
Import ListNotations.

Definition SupportPersistence (lv : level) (supported : bool) :=
  lv = Should -> supported = true.
Definition ServerSignal (persist : bool) (st : nat) (fs : list field) :=
  (st < 100 \/ 200 <= st) -> SaysAlways persist fs.
Definition CloseHint (lv : level) (intendsClose : bool) (fields : list field) :=
  lv = Should -> intendsClose = true -> says_close fields = true.
Definition ClientAfterClose (furtherRequests : list request)
    (finalConsumed closed : bool) :=
  furtherRequests = [] /\ (finalConsumed = true -> closed = true).
Lemma last_means_shut qs closed :
  ClientAfterClose qs true closed -> qs = [] /\ closed = true.
Proof. intros [E H]. auto. Qed.
Definition ServerAfterClose (furtherProcessed : list request)
    (responseSent initiated : bool) :=
  furtherProcessed = [] /\ (responseSent = true -> initiated = true).
Definition PendingAfterClose (lv : level) (assumedProcessed : list request) :=
  lv = Should -> assumedProcessed = [].
Definition ReuseAfterBody (reuses fullyRead : bool) :=
  reuses = true -> fullyRead = true.
Inductive PipelineInbound : bool -> bool -> bool -> Prop :=
| SerialForward persistent pipelined : PipelineInbound persistent pipelined false
| ParallelForward : PipelineInbound true true true.

Inductive Remaining : list request -> list request -> Prop :=
| NoneLeft : Remaining [] []
| SkipOne q qs rs : Remaining qs rs -> Remaining (q::qs) rs
| RetryOne q qs rs : Remaining qs rs -> Remaining (q::qs) (q::rs).

(** Failed pipelined forwarding. Retry is of an unanswered subsequence.
    Replies are tagged by outbound connection, in forwarding order. *)
Inductive recovery :=
| Attempt (seq : list request)
| SendThenClose (sent : list (nat * response)) (closed : list nat)
| OtherRecovery.
Definition RelayRecovery (lv : level) (reg : bytes -> option props)
    (waiting : list request) (received : list (nat * response))
    (affected : list nat) (act : recovery) :=
  match act with
  | Attempt seq =>
      seq <> [] /\ Remaining waiting seq /\
      Forall (fun q => c_idempotent (classify reg (req_method q)) = true) seq
  | SendThenClose sent closed =>
      lv = Should -> sent = received /\ forall i, In i affected -> In i closed
  | OtherRecovery => lv <> Should
  end.
Lemma relay_fallback reg qs rs conns :
  RelayRecovery Should reg qs rs conns (SendThenClose rs conns).
Proof. simpl. auto. Qed.
Lemma relay_no_retry lv reg qs rs conns seq q :
  In q seq -> c_idempotent (classify reg (req_method q)) = false ->
  ~ RelayRecovery lv reg qs rs conns (Attempt seq).
Proof.
  intros I N [_ [_ F]]. rewrite Forall_forall in F. specialize (F q I). congruence.
Qed.

(** A shut transport may be observed in any state. §9.5 recommendations
    constrain local policy, without promising peer liveness. *)
Inductive transport (s : Type) : s -> option s -> Prop :=
| Remains x : transport s x (Some x)
| Disconnect x : transport s x None.
Definition Timeout (lv : level) (graceful : bool) := lv = Should -> graceful = true.
Definition Monitor (lv : level) (observed reacted : nat -> bool) (open closeSignal : nat -> bool) :=
  lv = Should -> forall t, open t = true ->
    observed t = true /\ (closeSignal t = true -> reacted t = true).
Definition Overload (lv : level) (canPersist sustained useFlowControl : bool) :=
  lv = Should -> canPersist = true -> sustained = true /\ useFlowControl = true.
Definition Sending (lv : level) (monitors refusedAndClosing : bool)
    (further : bytes) (closed : bool) :=
  lv = Should -> monitors = true /\ (refusedAndClosing = true -> further = [] /\ closed = true).
Lemma cease monitored further closed :
  Sending Should monitored true further closed -> further = [] /\ closed = true.
Proof. intros H. exact (proj2 (H eq_refl) eq_refl). Qed.

(** TLS boundary. A TLS provider reports only HTTP-bearing records
    here. Other records are handled outside the HTTP grammar. *)
Inductive payload := AppData (d : bytes) | OtherData (d : bytes).
Definition HttpOverTls (records : list payload) (wire : bytes) :=
  exists ds, records = map AppData ds /\ wire = concat ds.
Lemma tls_only records wire d :
  HttpOverTls records wire -> ~ In (OtherData d) records.
Proof. intros [ds [-> _]] I. apply in_map_iff in I as [x [E _]]. discriminate. Qed.
Definition tls_end (validAlert : bool) := if validAlert then EFin else ELost.
Lemma tls_fin alert : finished (tls_end alert) = alert.
Proof. destruct alert; reflexivity. Qed.

(** Result after the final response head. Zero chunk refers to the
    §9.8 completion recommendation, independent of trailer validation. *)
Inductive progress :=
| Fixed (declared received : nat)
| Chunks (zeroReceived : bool)
| ByClosure.
Definition CompleteAtEnd (lv : level) (alert : bool) (p : progress) (done : bool) :=
  match p with
  | Fixed n k => if n <=? k then (alert = false -> lv = Should -> done = true)
                 else done = false
  | Chunks true => alert = false -> lv = Should -> done = true
  | Chunks false => done = false
  | ByClosure => done = true -> alert = true
  end.
Lemma partial_count lv alert n k done :
  k < n -> CompleteAtEnd lv alert (Fixed n k) done -> done = false.
Proof. intros H. simpl. rewrite (proj2 (Nat.leb_gt n k) H). auto. Qed.
Lemma no_alert_by_close lv : ~ CompleteAtEnd lv false ByClosure true.
Proof. simpl. intuition discriminate. Qed.
Lemma full_count n k done : n <= k -> CompleteAtEnd Should false (Fixed n k) done -> done = true.
Proof. intros H. simpl. rewrite (proj2 (Nat.leb_le n k) H). auto. Qed.
Definition GracefulRecovery (lv : level) (recovered : bool) :=
  lv = Should -> recovered = true.
Definition Prepared (lv : level) (handlesMissingAlert : bool) :=
  lv = Should -> handlesMissingAlert = true.

Inductive tls_event := AttemptAlert | SentAlert | AwaitPeer | LocalClose.
Inductive ClientShutdown (expectMore : bool) : list tls_event -> Prop :=
| WaitForPeer : ClientShutdown expectMore [SentAlert;AwaitPeer;LocalClose]
| NoMore : expectMore = false -> ClientShutdown expectMore [SentAlert;LocalClose].
Inductive ServerShutdown : list tls_event -> Prop :=
| FailedAlert : ServerShutdown [AttemptAlert;LocalClose]
| ServerWait : ServerShutdown [AttemptAlert;SentAlert;AwaitPeer;LocalClose]
| ServerDone : ServerShutdown [AttemptAlert;SentAlert;LocalClose].
Lemma client_alert expectMore steps :
  ClientShutdown expectMore steps -> exists tail, steps = SentAlert :: tail.
Proof. intros H. inversion H; subst; eauto. Qed.
Lemma server_attempt steps :
  ServerShutdown steps -> exists tail, steps = AttemptAlert :: tail.
Proof. intros H. inversion H; subst; eauto. Qed.
Example quick_shutdown : ClientShutdown false [SentAlert;LocalClose] /\
  ServerShutdown [AttemptAlert;SentAlert;LocalClose].
Proof. split; constructor; reflexivity. Qed.
