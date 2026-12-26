(** RFC 9113 §§4.3.1, 5.2-5.3 and 10. Observation models below
    state resource trade-offs. They impose no new peer requirements. *)
From Stdlib Require Import List ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFH2ControlSettings HFH2StateFlow.
Import ListNotations.
Local Open Scope Z_scope.

(** One decoder context per direction, shared by all streams in that
    direction. Stream identifiers cannot select separate tables. *)
Section CompressionState.
Context {T : Type}.
Variable decode : T -> bytes -> option (T * list field).
Record pair := Pair { incoming : T; outgoing : T }.
Definition apply_block (p : pair) (received : bool) (_ : nat) (wire : bytes) :=
  if received then
    match decode (incoming p) wire with
    | None => None | Some (next,fs) => Some (Pair next (outgoing p),fs)
    end
  else
    match decode (outgoing p) wire with
    | None => None | Some (next,fs) => Some (Pair (incoming p) next,fs)
    end.
Lemma shared_table p d i j b : apply_block p d i b = apply_block p d j b.
Proof. reflexivity. Qed.
Lemma directions_independent p i b q fs :
  apply_block p true i b = Some (q,fs) -> outgoing q = outgoing p.
Proof. simpl. destruct (decode _ _) as [[u l]|]; [inversion 1|discriminate]. reflexivity. Qed.
Lemma carry_across_streams p i j a b u fs v gs :
  decode (incoming p) a = Some (u,fs) ->
  decode u b = Some (v,gs) ->
  exists q, apply_block p true i a = Some (q,fs) /\
    apply_block q true j b = Some (Pair v (outgoing p),gs).
Proof. intros E F. simpl. rewrite E. eexists. split; [reflexivity|]. simpl. rewrite F. auto. Qed.
End CompressionState.

Definition RoomForFlight (w : windows) i (rate delay : Z) :=
  rate * delay < total w /\ rate * delay < credit w i.
Lemma bottleneck w i rate delay :
  RoomForFlight w i rate delay <-> rate * delay < Z.min (total w) (credit w i).
Proof. unfold RoomForFlight. lia. Qed.

(** Immediate replenishment at both levels can maintain a wide window.
    The trace models delivered WINDOW_UPDATEs, not network timing. *)
Definition Maximal := Windows max_window (fun _ => max_window).
Lemma replenish i n : 0 < n <= max_window ->
  exists w w',
    apply_update (debit Maximal (S i) n) 0 n = MoreCredit w /\
    apply_update w (S i) n = MoreCredit w' /\
    total w' = max_window /\ credit w' (S i) = max_window.
Proof.
  intros H. assert (N : (n =? 0) = false) by (apply Z.eqb_neq; lia).
  unfold apply_update. rewrite !N.
  cbn [Nat.eqb debit total credit put Maximal].
  replace (max_window - n + n) with max_window by lia.
  rewrite Z.ltb_irrefl. eexists. eexists. split; [reflexivity|].
  cbn [credit total]. rewrite Nat.eqb_refl.
  replace (max_window - n + n) with max_window by lia.
  rewrite Z.ltb_irrefl. split; [reflexivity|]. cbn [put credit total]. rewrite Nat.eqb_refl. auto.
Qed.

(** RFC 7540 dependency signaling is deprecated. Parsed fields may
    inform the local scheduler without prescribing its service order. *)
Inductive scheduling := Context | LegacyHints | Alternative.
Definition Schedule (signals otherScheme : bool) (choice : scheduling) :=
  match choice with
  | Context => True
  | LegacyHints => signals = true
  | Alternative => otherScheme = true
  end.
Example scheduling_choices : Schedule true false Context /\ Schedule true false LegacyHints.
Proof. split; simpl; auto. Qed.

(** CONNECT streams can leave independently maintained TCP state.
    A concurrent stream cap need not bound that state. *)
Definition committed (active retiring : nat) := (active + retiring)%nat.
Theorem active_cap_insufficient cap :
  exists a r, (a <= cap)%nat /\ (cap < committed a r)%nat.
Proof. exists cap,1%nat. unfold committed. lia. Qed.

(** Privacy considerations. The model intentionally includes timing
    and reuse in the observations. No claim of protocol anonymity. *)
Record observation := Observed {
  settingsSeen : values; creditsSeen : list Z; prioritiesSeen : list nat;
  originsOnChannel : list bytes; replyLatencies : list nat
}.
Definition distinguishable (a b : observation) := a <> b.
Lemma settings_visible a b :
  settingsSeen a <> settingsSeen b -> distinguishable a b.
Proof. unfold distinguishable. congruence. Qed.
Definition IndependentTime {Public Secret : Type} (duration : Public -> Secret -> nat) :=
  forall p a b, duration p a = duration p b.
Lemma independent {Public Secret : Type} (schedule : Public -> nat) :
  IndependentTime (fun p (_ : Secret) => schedule p).
Proof. intros p a b. reflexivity. Qed.
