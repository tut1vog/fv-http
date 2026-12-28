(** * HF-X-VII, HFX62 and HFX69 (file HFXH3Cap): the largest capacity is
      the one announced, and both directions together
    RFC 9204 §3.2.3: the decoder announces its largest dynamic table
    capacity by SETTINGS_QPACK_MAX_TABLE_CAPACITY (identifier 1, default
    0), and the encoder uses that value, from which both ends compute
    MaxEntries and so the modulus of the encoded Required Insert Count.
    [HFXH3Joint.consistent_independent] takes the same capacity [m] on
    both ends of a direction.  Here that sameness is derived from the
    execution:
    - [Announces r sid t m]: on its control lane [sid], [r] writes first the
      stream type 0 and then a SETTINGS frame, sent by
      [HFH3ControlSettings.send_settings], which gives identifier 1 the
      value [m] (or leaves it out, and [m] is 0);
    - [Adopts w sid t m]: [w] reads that lane, and installs the SETTINGS
      frame it reads there by [process_settings], with [m] for identifier 1;
    - [capacity_agrees]: when both ends play the other direction, the two
      values are equal: the SETTINGS read are the SETTINGS written
      ([HFXH3Plays.units_agree]), and [send_settings] forbids a repeated
      identifier, so [process_settings] has one value to install;
    - [consistent_settled]: [consistent_independent] with each end's
      capacity bound to the SETTINGS of the execution in place of a shared
      [m];
    - [consistent_both]: both directions at once.
    This covers connections whose encoder uses the SETTINGS it has read.
    In 0-RTT a client may use a capacity remembered from an earlier
    connection; if that value is non-zero, RFC 9204 §3.2.3 requires the
    server to announce the same non-zero value, and [remembered_agrees]
    says that this duty is what binds the two.  A remembered value of zero
    (static table only until the server's SETTINGS are read, then the
    announced capacity) is not covered here. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3ControlSettings HFH3Transport
  HFQpackDecode HFXH3Free HFXH3Units HFXH3Plays HFXH3Life HFXH3Joint.
Import ListNotations.
Set Default Goal Selector "!".

Definition on_control (l : list (bytes * unit3)) (pairs : settings_list) : Prop :=
  exists x0 x1, nth_error l 0 = Some (x0, UType 0) /\ nth_error l 1 = Some (x1, UFrame (FSettings pairs)).
Definition announced (pairs : settings_list) (m : nat) : Prop :=
  values pairs 1 = [m] \/ (values pairs 1 = [] /\ m = 0).

Definition Announces (r : side) (sid : nat) (t : list xev) (m : nat) : Prop :=
  exists pairs why, on_control (said r sid t) pairs /\ send_settings pairs why /\ announced pairs m.
Definition Adopts (w : side) (sid : nat) (t : list xev) (m : nat) : Prop :=
  exists pairs ext view, on_control (heard w sid t) pairs /\ process_settings ext default_value pairs (Applied view) /\ view 1 = Some m.

Lemma values_cons a x l i : values ((a, x) :: l) i = if a =? i then x :: values l i else values l i.
Proof. unfold values. cbn. destruct (a =? i); reflexivity. Qed.
Lemma values_in l i y : In y (values l i) -> In (i, y) l.
Proof.
  induction l as [|[a x] l IH]; [intros []|]. rewrite values_cons. destruct (a =? i) eqn:E.
  - apply Nat.eqb_eq in E; subst. intros [<-|H]; [left; reflexivity|right; auto].
  - intros H. right. auto.
Qed.
Lemma values_nodup pairs i : NoDup (map fst pairs) -> length (values pairs i) <= 1.
Proof.
  induction pairs as [|[a x] l IH]; intros N; [cbn; lia|]. inversion N as [|? ? Na Nl]; subst.
  rewrite values_cons. destruct (a =? i) eqn:E; [|exact (IH Nl)].
  apply Nat.eqb_eq in E; subst. destruct (values l i) as [|y ys] eqn:V; [cbn; lia|exfalso]. apply Na.
  assert (Iy : In y (values l i)) by (rewrite V; left; reflexivity).
  apply in_map_iff. exists (i, y). split; [reflexivity|]. exact (values_in _ _ _ Iy).
Qed.

Lemma installed pairs ext view m : NoDup (map fst pairs) -> process_settings ext default_value pairs (Applied view) -> view 1 = Some m -> announced pairs m.
Proof.
  intros N P V. inversion P as [| |? Fb Int]; subst. destruct (Int 1) as [Im _].
  specialize (Im (or_introl (or_introl eq_refl))). pose proof (values_nodup _ 1 N) as L.
  destruct (values pairs 1) as [|v [|v' vs]] eqn:E; cbn in L.
  - right. rewrite V in Im. cbn in Im. injection Im as Im. split; [exact E|exact Im].
  - left. rewrite V in Im. cbn in Im. destruct Im as [Im|[]]. injection Im as ->. exact E.
  - lia.
Qed.

Lemma announced_unique pairs m m' : announced pairs m -> announced pairs m' -> m = m'.
Proof. unfold announced. intros [A|[A ->]] [B|[B ->]]; congruence. Qed.

Lemma on_control_prefix l l' pairs : l' = firstn (length l') l -> on_control l' pairs -> on_control l pairs.
Proof.
  intros E (x0 & x1 & A & B). exists x0, x1. rewrite E in A, B.
  apply nth_firstn in A. apply nth_firstn in B. auto.
Qed.

Lemma on_control_unique l pairs pairs' : on_control l pairs -> on_control l pairs' -> pairs = pairs'.
Proof. intros (x0 & x1 & _ & B) (y0 & y1 & _ & C). rewrite B in C. congruence. Qed.

(** The capacity the writer adopts is the capacity the reader announced. *)
Theorem capacity_agrees t st r sid p q m' b o p2 q2 m'' b2 i m1 m2 : XRun t st ->
  Out p q m' b r t o -> In_ p2 q2 m'' b2 (opposite r) t i ->
  Announces r sid t m2 -> Adopts (opposite r) sid t m1 -> m1 = m2.
Proof.
  intros R O I (pairs & why & Ca & [N _] & An) (pairs' & ext & view & Ch & P & V).
  pose proof (units_agree _ _ _ _ _ _ _ _ _ _ _ _ _ R O I sid) as U.
  pose proof (on_control_unique _ _ _ Ca (on_control_prefix _ _ _ U Ch)) as <-.
  exact (announced_unique _ _ _ (installed _ _ _ _ N P V) An).
Qed.

(** One direction, each end with the capacity of the execution's SETTINGS:
    the reader's own announced value, the writer's adopted one. *)
Theorem consistent_settled t st w sid p q m1 b o p2 q2 m2 b2 i p3 q3 m3 b3 o' p4 q4 m4 b4 i' :
  XRun t st -> Out p q m1 b w t o -> In_ p2 q2 m2 b2 (opposite w) t i ->
  Out p3 q3 m3 b3 (opposite w) t o' -> In_ p4 q4 m4 b4 w t i' ->
  Announces (opposite w) sid t m2 -> Adopts w sid t m1 -> Final (opposite w) t -> Consistent3 w t.
Proof.
  intros R O I O' I' An Ad F.
  assert (E : m1 = m2).
  { rewrite <- (opposite_twice w) in I', Ad. exact (capacity_agrees _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R O' I' An Ad). }
  subst m1. exact (consistent_independent _ _ _ _ _ _ _ _ _ _ _ _ R O I (ex_intro _ p3 (ex_intro _ q3 (ex_intro _ m3 (ex_intro _ b3 (ex_intro _ o' O'))))) (ex_intro _ p4 (ex_intro _ q4 (ex_intro _ m4 (ex_intro _ b4 (ex_intro _ i' I'))))) F).
Qed.

(** Both directions: each end writes as an encoder and reads as a
    decoder, each announces its capacity and adopts the other's. *)
Theorem consistent_both t st w sw sr p q c1 b o p2 q2 d1 b2 i p3 q3 c2 b3 o' p4 q4 d2 b4 i' :
  XRun t st ->
  Out p q c1 b w t o -> In_ p2 q2 d1 b2 w t i ->
  Out p3 q3 c2 b3 (opposite w) t o' -> In_ p4 q4 d2 b4 (opposite w) t i' ->
  Announces (opposite w) sr t d2 -> Adopts w sr t c1 ->
  Announces w sw t d1 -> Adopts (opposite w) sw t c2 ->
  Final (opposite w) t -> Final w t -> Consistent3 w t /\ Consistent3 (opposite w) t.
Proof.
  intros R O I O' I' A1 D1 A2 D2 F1 F2. split.
  - exact (consistent_settled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R O I' O' I A1 D1 F1).
  - rewrite <- (opposite_twice w) in O, I, A2, F2.
    exact (consistent_settled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R O' I O I' A2 D2 F2).
Qed.

(** 0-RTT: a client may write with a capacity [m0] remembered from an
    earlier connection before it reads the server's SETTINGS.  RFC 9204
    §3.2.3: "If the remembered value is non-zero, the server MUST send the
    same non-zero value in its SETTINGS frame."  That duty, and nothing
    in the execution, binds the remembered value to the announced one. *)
Definition Remembered (m0 : nat) (r : side) (sid : nat) (t : list xev) : Prop :=
  0 < m0 -> Announces r sid t m0.
Theorem remembered_agrees m0 r sid t m2 : 0 < m0 -> Remembered m0 r sid t -> Announces r sid t m2 -> m0 = m2.
Proof.
  intros P Rm (pairs & why & C & S & A). destruct (Rm P) as (pairs' & why' & C' & _ & A').
  pose proof (on_control_unique _ _ _ C C') as <-. exact (announced_unique _ _ _ A' A).
Qed.
