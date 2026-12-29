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
      It leaves the bound on blocked streams free (HS-F333): RFC 9204
      §2.1.2 binds it to the peer's SETTINGS, and [HFXBudget.H3Budgeted]
      is the condition that says so;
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
  HFHpackWire HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap.
From FvHttp Require HFXH3Ex.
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

(** ** Where a message comes from (HFX76)
    What the reader delivers on a request stream was written before, by the
    other end, in the HEADERS frame at the same place on that stream. *)
Lemma sayings_app who sid a c : sayings who sid (a ++ c) = sayings who sid a ++ sayings who sid c.
Proof. apply flat_map_app. Qed.

Theorem h3_origin t st w c1 d1 c2 d2 t1 t2 s fs f j : XRun t st -> H3Conforms w t c1 d1 -> H3Conforms (opposite w) t c2 d2 ->
  t = t1 ++ XDec (opposite w) (Deliver s fs f) j :: t2 ->
  exists txt blk, nth_error (sayings w (stream s) t1) j = Some (txt, UFrame (FHeaders blk), Some fs).
Proof.
  intros R ((p & q & b & o & O) & (p2 & q2 & b2 & i & I) & F1 & One1 & (sw & A1) & (sr & D1))
           ((p3 & q3 & b3 & o' & O') & (p4 & q4 & b4 & i' & I') & F2 & One2 & (sw' & A2) & (sr' & D2)) Et.
  assert (E1 : sr = sw').
  { rewrite <- (opposite_twice w) in I, D1. exact (control_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R O' I One2 D1 A2). }
  subst sr. rewrite <- (opposite_twice w) in I, D1.
  pose proof (capacity_agrees _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R O' I A2 D1) as Ec. subst c1. rewrite opposite_twice in I.
  set (u := t1 ++ [XDec (opposite w) (Deliver s fs f) j]).
  assert (Eu : t = u ++ t2) by (subst u; rewrite Et, <- app_assoc; reflexivity).
  rewrite Eu in R, O, I', O', I, F2.
  destruct (xrun_prefix _ _ _ R) as [su Ru]. destruct (out_prefix _ _ _ _ _ _ _ _ O) as [ou Ou].
  destruct (in_prefix _ _ _ _ _ _ _ _ I') as [iu Iu]. destruct (out_prefix _ _ _ _ _ _ _ _ O') as [ou' Ou'].
  destruct (in_prefix _ _ _ _ _ _ _ _ I) as [iu' Iu'].
  pose proof (final_prefix w _ _ F2) as Fu.
  destruct (consistent_independent _ _ _ _ _ _ _ _ _ _ _ _ Ru Ou Iu
    (ex_intro _ p3 (ex_intro _ q3 (ex_intro _ c2 (ex_intro _ b3 (ex_intro _ ou' Ou')))))
    (ex_intro _ p2 (ex_intro _ q2 (ex_intro _ d1 (ex_intro _ b2 (ex_intro _ iu' Iu'))))) Fu) as [_ D].
  destruct (D t1 [] s fs f j eq_refl) as (txt & blk & N). exists txt, blk.
  unfold u in N. rewrite sayings_app in N. cbn in N. rewrite app_nil_r in N. exact N.
Qed.

(** ** Agreement is not delivery (HFX77)
    [Consistent3] says that what is read and decoded is what was meant.  It
    says nothing of what has yet to be read: an execution in which the
    client has written a request and the server has read nothing is
    consistent, and nothing is delivered.  Complete delivery is a property
    of the rest of the execution (the transport delivering, the reader
    reading), not of interpretation. *)
Theorem agree_without_delivery : exists t st o i,
  XRun t st /\ Out unlimited unlimited 64 1 AtClient t o /\ In_ unlimited unlimited 64 1 AtServer t i /\
  Consistent3 AtClient t /\ In HFXH3Ex.t_head t /\
  forall t1 t2 s fs f j, t <> t1 ++ XDec AtServer (Deliver s fs f) j :: t2.
Proof.
  set (t := firstn 5 HFXH3Ex.ex_t). assert (E : HFXH3Ex.ex_t = t ++ skipn 5 HFXH3Ex.ex_t) by (symmetry; apply firstn_skipn).
  destruct HFXH3Ex.example_run as [st R]. destruct HFXH3Ex.client_writes as [o O]. destruct HFXH3Ex.server_reads as [i I].
  rewrite E in R, O, I. destruct (xrun_prefix _ _ _ R) as [st' R']. destruct (out_prefix _ _ _ _ _ _ _ _ O) as [o' O'].
  destruct (in_prefix _ _ _ _ _ _ _ _ I) as [i' I'].
  assert (N : forall t1 t2 s fs f j, t <> t1 ++ XDec AtServer (Deliver s fs f) j :: t2).
  { intros t1 t2 s fs f j Et. assert (Y : In (XDec AtServer (Deliver s fs f) j) t) by (rewrite Et; apply in_or_app; right; left; reflexivity).
    vm_compute in Y. repeat destruct Y as [Y|Y]; try discriminate Y; exact Y. }
  exists t, st', o', i'. split; [exact R'|]. split; [exact O'|]. split; [exact I'|]. split; [|split; [vm_compute; tauto|exact N]].
  split.
  - intros sid. reflexivity.
  - intros t1 t2 s fs f j Et. exfalso. exact (N _ _ _ _ _ _ Et).
Qed.
