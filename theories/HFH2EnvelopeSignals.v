(** RFC 9113 §§6.7-6.8, 7. Control signals and the last-stream boundary. *)
From Stdlib Require Import List Bool ZArith Lia.
From FvHttp Require Import Bytes HFH2Frames HFH2Push HFH2Control
  HFH2State HFH2StateErrors HFH2Envelope.
Import ListNotations.
Local Open Scope Z_scope.

Definition ping_request pl := length (pl : bytes) = 8%nat.
Definition ping_reply (is_ack : bool) (pl : bytes) :=
  if is_ack then None else Some (Header 8 6 1 0,pl).
Definition priority_ping (higher justified : Prop) := higher \/ justified.

Theorem ping_echo pl : ping_reply false pl = Some (Header 8 6 1 0,pl).
Proof. reflexivity. Qed.
Theorem no_pong_loop pl : ping_reply true pl = None.
Proof. reflexivity. Qed.
Theorem ping_stream limit n flags i :
  i <> 0 -> check limit (Header n 6 flags i) = Some (Connection,ProtocolError).
Proof.
  intros N. apply Z.eqb_neq in N. unfold check, stream_ok.
  cbn [kind sid]. rewrite N. reflexivity.
Qed.
Theorem ping_length limit n flags : n <> 8 ->
  check limit (Header n 6 flags 0) = Some (Connection,FrameSizeError).
Proof.
  intros N. apply Z.eqb_neq in N. unfold check, stream_ok, width.
  cbn [kind sid size]. rewrite N,orb_true_r. reflexivity.
Qed.

Record notice := Notice { last : Z; reason : Z; debug : bytes }.
Definition parse_notice pl :=
  match pl with
  | a::b::c::d::e::f::g::h::tail =>
      Some (Notice (stream_id a b c d) (u32 e f g h) tail)
  | _ => None
  end.
Definition limit_of (n : option notice) :=
  match n with None => 2147483647 | Some g => last g end.

Theorem goaway_stream limit n flags i :
  i <> 0 -> check limit (Header n 7 flags i) = Some (Connection,ProtocolError).
Proof.
  intros N. apply Z.eqb_neq in N. unfold check, stream_ok.
  cbn [kind sid]. rewrite N. reflexivity.
Qed.

Definition open_allowed (received : option notice) := received = None.
Definition graceful g (justified : Prop) :=
  (last g = 2147483647 /\ reason g = 0) \/ justified.
Definition graceful_followup g h (elapsed rtt : nat) :=
  (rtt <= elapsed)%nat /\ last h <= last g.
Definition close_policy (sent justified : Prop) := sent \/ justified.
Definition diagnostics (stored protected : Prop) := stored -> protected.

Definition announce (processed dispatched : nat -> Prop) prev g :=
  0 <= last g <= limit_of prev /\
  truthful processed dispatched (Goaway (Z.to_nat (last g))).

Inductive history processed dispatched : list notice -> Prop :=
| NoneSent : history processed dispatched []
| MoreNotices prev g :
    history processed dispatched prev ->
    announce processed dispatched (hd_error prev) g ->
    history processed dispatched (g :: prev).

Theorem stop_new g : ~ open_allowed (Some g).
Proof. discriminate. Qed.

Theorem never_increase p d g older :
  history p d (g::older) -> Forall (fun h => last g <= last h) older.
Proof.
  revert g. induction older as [|x xs IH]; intros g H; [constructor|].
  inversion H as [|? ? T [[B L] A]]; subst.
  change (last g <= last x) in L. constructor; [exact L|].
  specialize (IH _ T). rewrite Forall_forall in *.
  intros h I. specialize (IH _ I). lia.
Qed.

Theorem untouched p d prev g i :
  announce p d prev g -> last g < Z.of_nat i -> ~ p i /\ ~ d i.
Proof.
  intros [[B L] H] N. apply H. cbn [guarantees]. lia.
Qed.

Definition beyond (g : notice) (peer : endpoint) i :=
  owner i = peer /\ last g < Z.of_nat i.

(** This is the part of minimal processing which affects HPACK or the
    connection window, even when higher streams are disregarded. *)
Definition preserve (e : unit_event) (a : effects) :=
  match e with
  | Fields _ _ => decoded a
  | Payload _ _ n => charged a n
  | Management => True
  end.

Definition after_goaway g peer i e a (passed_up : Prop) :=
  beyond g peer i -> preserve e a /\ ~ passed_up.

Theorem keep_table g peer i op fs a p :
  beyond g peer i -> after_goaway g peer i (Fields op fs) a p -> decoded a.
Proof. intros I H. exact (proj1 (H I)). Qed.

Theorem keep_window g peer i fin d n a p :
  beyond g peer i -> after_goaway g peer i (Payload fin d n) a p -> charged a n.
Proof. intros I H. exact (proj1 (H I)). Qed.

Theorem no_debug_semantics p d prev i c x y :
  announce p d prev (Notice i c x) <-> announce p d prev (Notice i c y).
Proof. reflexivity. Qed.

Example two_goaways :
  history (fun _ => False) (fun _ => False)
      [Notice 3 0 [];Notice 2147483647 0 []].
Proof.
  apply MoreNotices.
  - apply MoreNotices; [apply NoneSent|].
    split; [cbn [limit_of hd_error last]; lia|intros i _; tauto].
  - split; [cbn [limit_of hd_error last]; lia|intros i _; tauto].
Qed.

(** The base error registry; an unknown value can remain opaque or be
    mapped to INTERNAL_ERROR. Neither permits an extension-specific
    action unless that extension is supported separately. *)
Inductive known :=
| NoError | Protocol | Internal | FlowControl | Timeout | StreamClosed
| FrameSize | RefusedStream | Cancel | Compression | Connect
| EnhanceCalm | InadequateSecurity | RequireH1.
Definition registry (n : Z) :=
  match n with
  | 0 => Some NoError | 1 => Some Protocol | 2 => Some Internal
  | 3 => Some FlowControl | 4 => Some Timeout | 5 => Some StreamClosed
  | 6 => Some FrameSize | 7 => Some RefusedStream | 8 => Some Cancel
  | 9 => Some Compression | 10 => Some Connect | 11 => Some EnhanceCalm
  | 12 => Some InadequateSecurity | 13 => Some RequireH1 | _ => None
  end.

Definition interpret n outcome :=
  match registry n with
  | Some v => outcome = Some v
  | None => outcome = None \/ outcome = Some Internal
  end.
Theorem unsupported_code n : registry n = None ->
  interpret n None /\ interpret n (Some Internal) /\
  forall v, interpret n (Some v) -> v = Internal.
Proof. intros E. unfold interpret. rewrite E. intuition congruence. Qed.
