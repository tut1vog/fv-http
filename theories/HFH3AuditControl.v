(** RFC 9114. Boundary with QUIC v1 and optional control actions. *)
From Stdlib Require Import List Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFUri HFH3ControlWire HFH3Fields HFH3ControlSettings
  HFH3Control HFH3SessionPolicy HFH3Session HFH3Transition.
From FvHttp Require HFH2EnvelopeTLS HFGoaway.
Import ListNotations String.StringSyntax.

(** QUIC supplies the state of open streams, the stream and connection
    credit, and a congestion budget. Units here are transport bytes.
    Only new stream data count against flow credit. *)
Record transport := Transport {
  accepts : nat -> Prop;
  allowance : nat -> nat;
  connection : nat;
  congestion : nat
}.
Definition admissible t id (data : bytes) charged :=
  accepts t id /\ h3_charge data <= allowance t id /\
  h3_charge data <= connection t /\ charged <= congestion t.
Theorem controlled t id data charged :
  admissible t id data charged ->
  accepts t id /\ length data <= Nat.min (allowance t id) (connection t) /\
  charged <= congestion t.
Proof. unfold admissible,h3_charge. intros [A [B [C D]]]. auto using Nat.min_glb. Qed.
Definition handshake version extension tls offers selected :=
  quic_version version extension /\ negotiated offers selected /\
  (version = 1 -> tls = HFH2EnvelopeTLS.TLS13 \/ tls = HFH2EnvelopeTLS.Later).
Theorem version_one extension tls offers selected :
  handshake 1 extension tls offers selected ->
  selected = alpn_h3 /\ tls <> HFH2EnvelopeTLS.Older /\ tls <> HFH2EnvelopeTLS.TLS12.
Proof. intros [_ [[_ H] V]]. specialize (V eq_refl). split; [exact H|destruct V as [->| ->]; split; discriminate]. Qed.

Definition reserved_send (idle : bool) ty e code why :=
  reserved_code ty /\ pad_end e code why.
Theorem idle_padding n supported :
  extension_table supported ->
  reserved_send true (reserved_type n) Fin 0 False /\
  classify supported (reserved_type n) = IgnoreStream (reserved_type n).
Proof.
  intros H. split; [split; [exists n; reflexivity|apply reserved_idle]|now apply unknown_reserved].
Qed.

Theorem advertise n ext defaults pairs view :
  process_settings ext defaults pairs (Applied view) ->
  values pairs 6 = [n] -> view 6 = Some n /\
  forall fs why, field_advice view fs why <-> peer_advice (Some n) fs why.
Proof.
  intros P V. assert (I : implemented ext 6) by (left; cbn; auto).
  pose proof (definite_value _ _ _ _ _ _ P I V) as E.
  split; [exact E|]. unfold field_advice. now rewrite E.
Qed.
Theorem no_upgrade ext hop k fs v :
  layout ext hop k fs -> ~ In (B "upgrade",v) fs.
Proof.
  intros L I. destruct (each_line _ _ _ _ _ L I) as [[P _]|[_ [_ [_ [_ [N _]]]]]].
  - discriminate.
  - apply N. do 4 right. now left.
Qed.

(** Sending the control frame does not itself stop a QUIC stream.
    STOP_SENDING and RESET_STREAM are distinct transport operations. *)
Definition cancel_frame sender limit promises id pl (before after : push_phase) :=
  cancel_valid (match sender with AtClient => AtServer | AtServer => AtClient end)
    limit promises id /\ take_integer pl = Some (id,[]) /\ after = before.
Theorem cancel_sent who limit promises id pl before after :
  cancel_frame who limit promises id pl before after ->
  decode (Raw 3 pl) = Some (FCancel id) /\ after = before.
Proof.
  intros [_ [E A]]. split; [change (singleton FCancel pl = Some (FCancel id)); unfold singleton; now rewrite E|exact A].
Qed.
Theorem both_cancel id pl phase :
  take_integer pl = Some (id,[]) ->
  cancel_frame AtClient (Some id) [id] id pl phase phase /\
  cancel_frame AtServer (Some id) [id] id pl phase phase.
Proof. unfold cancel_frame,cancel_valid,within. cbn. intro H; repeat split; auto; try discriminate. Qed.
Definition stop_late code why := late_push (code = wire_code Cancelled) why.
Theorem late_code code : stop_late code False -> code = 268.
Proof. intros [E|H]; [exact E|contradiction]. Qed.
Definition waiting (budget : nat) (old more saved : bytes) :=
  saved = old ++ more /\ length saved <= budget.
Theorem waiting_bound budget old more saved :
  waiting budget old more saved -> length more <= budget - length old.
Proof. intros [-> H]. rewrite length_app in H. lia. Qed.
Definition release limit id (charged : nat) (cancel : bool) remaining :=
  HFGoaway.refused limit id /\ remaining = if cancel then 0 else charged.
Theorem release_options limit id n :
  limit <= id -> release limit id n true 0 /\ release limit id n false n.
Proof. intros H. split; split; auto. Qed.

(** Advice to registration reviewers. Equivalence is an input to the
    review, not equality of code points or a ban on overlapping uses. *)
Definition reuse_advice (same : application_error -> Prop) (checked : Prop)
    (recommend : application_error -> Prop) :=
  checked /\ ((exists e, same e) -> exists e, same e /\ recommend e).
Theorem duplicate_error same checked recommend e :
  reuse_advice same checked recommend -> same e ->
  exists k, same k /\ recommend k.
Proof. intros [_ H] E. apply H. eauto. Qed.
