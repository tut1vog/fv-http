(** * SD58-SD60, SD63: protocol-independent request structure integrity

    A carrier is any type [U] of units: byte offsets on one connection
    for HTTP/1.1, (connection, stream, offset) triples or frame positions
    for a multiplexed protocol.  Nothing here assumes that a message
    occupies a contiguous range of units.

    - SD58 carrier: the writer declares its messages [wmsg]: an event
      identity [w_id], an anchor unit [w_anchor] (where the message
      starts) and a footprint [w_foot] (the units that belong to it).  A
      reader message [rmsg] has an anchor and a footprint on the same
      carrier.  Units outside every footprint (frame headers, control
      frames, padding) may be consumed by the reader without being owned.
    - SD59 identity: event identity is [w_id]; connection and stream
      identity are functions of the units ([OnPart]); semantic content is
      not part of the carrier at all.  [owner_unique]: with distinct
      writer anchors a reader message has at most one owner, so its event
      identity is well defined; [owned_part]: a reader message stays on
      the connection or stream of its owner.
    - SD60 specification: [StructIntegrity W M]: every reader message
      starts where some writer message starts and takes no unit outside
      that message's footprint.  The writer is responsible for declaring
      [W]; the reader for [M]; integrity is the relation between them.
    - SD63: integrity survives normal rejection ([si_sublist]), early
      close ([si_shrink]) and legal reordering ([si_perm]); it is not
      vacuous ([si_straddle_fails], [si_midstart_fails]); it is
      independent of exclusivity and completeness ([si_not_exclusive],
      [exclusive_not_si], [si_not_complete]); a non-contiguous footprint
      is expressible ([si_interleaved]). *)
From Stdlib Require Import List Arith Lia Permutation.
Import ListNotations.

Section Carrier.
  Variable U : Type.

  Record wmsg := WM { w_id : nat; w_anchor : U; w_foot : U -> Prop }.
  Record rmsg := RM { r_anchor : U; r_foot : U -> Prop }.

  Definition Owns (m : rmsg) (w : wmsg) : Prop :=
    r_anchor m = w_anchor w /\ forall u, r_foot m u -> w_foot w u.

  (** SD60: the specification. *)
  Definition StructIntegrity (W : list wmsg) (M : list rmsg) : Prop :=
    forall m, In m M -> exists w, In w W /\ Owns m w.

  (** ** SD59: identities *)
  Definition WellAnchored (W : list wmsg) : Prop :=
    forall w w', In w W -> In w' W -> w_anchor w = w_anchor w' -> w = w'.

  Theorem owner_unique W m w w' : WellAnchored W -> In w W -> In w' W ->
    Owns m w -> Owns m w' -> w = w' /\ w_id w = w_id w'.
  Proof.
    intros A I I' [E _] [E' _]. assert (w = w') by (apply A; congruence). subst. auto.
  Qed.

  (** [part] is a connection or stream projection of the units. *)
  Definition OnPart {P} (part : U -> P) (foot : U -> Prop) (p : P) : Prop :=
    forall u, foot u -> part u = p.

  Theorem owned_part {P} (part : U -> P) m w p :
    Owns m w -> OnPart part (w_foot w) p -> OnPart part (r_foot m) p.
  Proof. intros [_ H] O u F. apply O, H, F. Qed.

  (** ** SD63: what integrity allows *)
  Theorem si_sublist W M M' : incl M' M -> StructIntegrity W M -> StructIntegrity W M'.
  Proof. intros I H m Hm. apply H, I, Hm. Qed.

  Theorem si_perm W M M' : Permutation M M' -> StructIntegrity W M -> StructIntegrity W M'.
  Proof.
    intros P. apply si_sublist. intros x Hx. apply (Permutation_in x (Permutation_sym P) Hx).
  Qed.

  Theorem si_shrink W M a f f' : (forall u, f' u -> f u) ->
    StructIntegrity W (RM a f :: M) -> StructIntegrity W (RM a f' :: M).
  Proof.
    intros S H m [<-|Hm].
    - destruct (H (RM a f) (or_introl eq_refl)) as (w & Iw & E & F).
      exists w. split; [exact Iw|]. split; [exact E|]. intros u Hu. apply F, S, Hu.
    - apply H. right. exact Hm.
  Qed.

  Definition Exclusive (M : list rmsg) : Prop :=
    forall j k a b, nth_error M j = Some a -> nth_error M k = Some b -> r_anchor a = r_anchor b -> j = k.

  Definition Complete (W : list wmsg) (M : list rmsg) : Prop :=
    forall w, In w W -> exists m, In m M /\ Owns m w.
End Carrier.

Arguments WM {U}. Arguments RM {U}.
Arguments Owns {U}. Arguments StructIntegrity {U}. Arguments Exclusive {U}. Arguments Complete {U}.

(** ** SD63: witnesses on a byte carrier *)
Definition iv (a b u : nat) : Prop := a <= u /\ u < b.
Definition w0 : wmsg nat := WM 0 0 (iv 0 5).
Definition w1 : wmsg nat := WM 1 5 (iv 5 9).

Theorem si_straddle_fails : ~ StructIntegrity [w0; w1] [RM 0 (iv 0 7)].
Proof.
  intros H. destruct (H _ (or_introl eq_refl)) as (w & [<-|[<-|[]]] & E & F); cbn in E.
  - assert (X : iv 0 5 6) by (apply F; split; lia). unfold iv in X. lia.
  - discriminate E.
Qed.

Theorem si_midstart_fails : ~ StructIntegrity [w0; w1] [RM 3 (iv 3 5)].
Proof.
  intros H. destruct (H _ (or_introl eq_refl)) as (w & [<-|[<-|[]]] & E & _); discriminate E.
Qed.

Lemma owns_refl {U} (i : nat) (a : U) f : Owns (RM a f) (WM i a f).
Proof. split; [reflexivity|]. intros u H. exact H. Qed.

(** A retry or mirror: two reader messages with one owner. *)
Theorem si_not_exclusive : StructIntegrity [w0] [RM 0 (iv 0 5); RM 0 (iv 0 5)] /\
  ~ Exclusive [RM 0 (iv 0 5); RM 0 (iv 0 5)].
Proof.
  split.
  - intros m [<-|[<-|[]]]; exists w0; (split; [left; reflexivity|apply owns_refl]).
  - intros H. specialize (H 0 1 _ _ eq_refl eq_refl eq_refl). discriminate H.
Qed.

Theorem exclusive_not_si : Exclusive [RM 3 (iv 3 5)] /\ ~ StructIntegrity [w0; w1] [RM 3 (iv 3 5)].
Proof.
  split; [|exact si_midstart_fails].
  intros [|[]] [|[]] a b A B _; cbn in *; congruence.
Qed.

Theorem si_not_complete : StructIntegrity [w0; w1] [] /\ ~ Complete [w0; w1] [].
Proof.
  split; [intros m []|]. intros H. destruct (H w0 (or_introl eq_refl)) as (m & [] & _).
Qed.

(** Two requests interleaved on one connection (frame positions 0-1,
    4-5 for the first, 2-3, 6 for the second): footprints that are not
    intervals, read in the order their last frames arrive. *)
Definition fa (u : nat) : Prop := u = 0 \/ u = 1 \/ u = 4 \/ u = 5.
Definition fb (u : nat) : Prop := u = 2 \/ u = 3 \/ u = 6.

Theorem si_interleaved : StructIntegrity [WM 0 0 fa; WM 1 2 fb] [RM 2 fb; RM 0 fa] /\
  ~ StructIntegrity [WM 0 0 fa; WM 1 2 fb] [RM 2 (fun u => fb u \/ u = 4)].
Proof.
  split.
  - intros m [<-|[<-|[]]].
    + exists (WM 1 2 fb). split; [right; left; reflexivity|apply owns_refl].
    + exists (WM 0 0 fa). split; [left; reflexivity|apply owns_refl].
  - intros H. destruct (H _ (or_introl eq_refl)) as (w & [<-|[<-|[]]] & E & F); cbn in E.
    + discriminate E.
    + destruct (F 4 (or_intror eq_refl)) as [?|[?|?]]; discriminate.
Qed.
