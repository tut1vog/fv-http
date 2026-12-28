(** * HF-X-VIII, HFX72 (file HFXConform): one shape for the two protocols
    An end of a connection conforms on its own: what it writes and what it
    reads follow HF's rules, with limits and sizes of its own, and nothing
    in the definition mentions the other end.  Two such ends over the
    transport contract understand each other.  This file puts the two
    protocols in that one shape.
    - [H2Conforms who t]: in HTTP/2 an end writes and reads frames by HF's
      rules, from the empty header table on ([HFXH2Free]);
    - [H3Conforms w t c d]: in HTTP/3 an end writes as a QPACK encoder with
      capacity [c] and reads as a decoder with capacity [d] ([HFXH3Plays]);
      it announces [d] in its SETTINGS and adopts [c] from the SETTINGS it
      reads ([HFXH3Cap], RFC 9204 §3.2.3); it has one control stream
      (RFC 9114 §6.2.1); and it does not read a stream it has abandoned
      ([HFXH3Joint.Final], RFC 9204 §2.2.2.2);
    - [h2_both], [h3_both]: two conforming ends understand each other in
      both directions.
    The HTTP/3 shape asks for a little more than the HTTP/2 one; the
    difference is the protocol's: QPACK lets the two tables drift apart,
    and the extra duties are the ones that keep the reader within the
    window (HF-X-VII).  Before an end has adopted the peer's SETTINGS, it
    writes with the static table, and [HFXH3Static.static_phase] needs
    nothing of the kind. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFH3ControlWire HFH3Control HFH3ControlSettings HFH3Transport
  HFXH3Free HFXH3Units HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap.
From FvHttp Require HFXH2Free.
Import ListNotations.
Set Default Goal Selector "!".

(** ** HTTP/2 *)
Definition H2Conforms (who : HFH2Control.endpoint) (t : list HFXH2Free.iev) : Prop :=
  HFXH2Free.SenderConforms who t /\ HFXH2Free.ReceiverConforms who t.

Theorem h2_both t s : HFXH2Free.IRun t s -> H2Conforms Client t -> H2Conforms Server t ->
  HFXH2Free.Consistent Client t /\ HFXH2Free.Consistent Server t.
Proof.
  intros R [Sc Rc] [Ss Rs]. split.
  - exact (HFXH2Free.consistent t s Client R Ss Rc).
  - exact (HFXH2Free.consistent t s Server R Sc Rs).
Qed.

(** ** HTTP/3 *)
Definition control_lane (l : list (bytes * unit3)) : Prop := exists x rest, l = (x, UType 0) :: rest.
Definition OneControl (w : side) (t : list xev) : Prop :=
  forall s1 s2, control_lane (said w s1 t) -> control_lane (said w s2 t) -> s1 = s2.

Definition H3Conforms (w : side) (t : list xev) (c d : nat) : Prop :=
  (exists p q b o, Out p q c b w t o) /\ (exists p q b i, In_ p q d b w t i) /\
  Final w t /\ OneControl w t /\ (exists sid, Announces w sid t d) /\ (exists sid, Adopts w sid t c).

Lemma on_control_lane l pairs : on_control l pairs -> control_lane l.
Proof.
  intros (x0 & x1 & A & _). destruct l as [|y l]; [discriminate|]. cbn in A. injection A as ->. exists x0, l. reflexivity.
Qed.

(** The stream an end adopts SETTINGS from is the peer's one control stream. *)
Lemma control_same t st r p q m b o p' q' m' b' i s1 s2 c d : XRun t st ->
  Out p q m b r t o -> In_ p' q' m' b' (opposite r) t i -> OneControl r t ->
  Adopts (opposite r) s1 t c -> Announces r s2 t d -> s1 = s2.
Proof.
  intros R O I One (pairs & ext & view & Ch & _) (pairs' & why & Ca & _).
  apply One; [|exact (on_control_lane _ _ Ca)].
  pose proof (units_agree _ _ _ _ _ _ _ _ _ _ _ _ _ R O I s1) as U.
  destruct (on_control_lane _ _ Ch) as (x & rest & E). rewrite E in U.
  destruct (said r s1 t) as [|y ys]; [discriminate|]. cbn in U. injection U as <- _. exists x, ys. reflexivity.
Qed.

Theorem h3_both t st w c1 d1 c2 d2 : XRun t st -> H3Conforms w t c1 d1 -> H3Conforms (opposite w) t c2 d2 ->
  Consistent3 w t /\ Consistent3 (opposite w) t.
Proof.
  intros R ((p & q & b & o & O) & (p2 & q2 & b2 & i & I) & F1 & One1 & (sw & A1) & (sr & D1))
           ((p3 & q3 & b3 & o' & O') & (p4 & q4 & b4 & i' & I') & F2 & One2 & (sw' & A2) & (sr' & D2)).
  assert (E1 : sr = sw').
  { rewrite <- (opposite_twice w) in I, D1. exact (control_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R O' I One2 D1 A2). }
  assert (E2 : sr' = sw) by exact (control_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R O I' One1 D2 A1).
  subst sr sr'.
  exact (consistent_both t st w sw sw' p q c1 b o p2 q2 d1 b2 i p3 q3 c2 b3 o' p4 q4 d2 b4 i' R O I O' I' A2 D1 A1 D2 F2 F1).
Qed.
