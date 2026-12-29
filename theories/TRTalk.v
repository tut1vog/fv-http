(** * SD-2.0-IX: HTTP/1.1, HTTP/2 and HTTP/3 on either side

    [TRCross.Talk] is what the theorems on an intermediary ask of a
    connection.  Each version is shown to have it once; it is then good
    for the side of the client and for the side of the servers, whatever
    the other side speaks.

    - [talk1], [talk2], [talk3]: the facts of a connection of each version,
      for any list of events: neither conformance nor agreement is
      supposed.  For HTTP/2 the one premise is that the events are HF-X's.
    - [version], [facts_of], [asks_at]: the three in one, so that an
      intermediary is a pair of these ([talk_any]).
    - [nine], [nine_step], [nine_wrong]: the theorems of [TRCross] for each
      of the nine pairs, by one proof.
    - [mixed_step], [mixed_wrong]: the connections upstream of one
      intermediary may be of different versions. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import HFXRun HFXInst HFXH2Unit HFXH2Wire HFXH2Msg QAPair TRBook TRCommon TRHop TRStreams TROrigin TRGate TRVia2 TRConn3 TRCross.
From FvHttp Require HFHpack.
Import ListNotations.
Set Default Goal Selector "!".

(** ** HTTP/1.1: a request begins at an octet *)
Definition req1 (q : @spot bool) : Prop := fst q = true.
Theorem talk1 t : Talk (Wire t) req1.
Proof.
  constructor.
  - intros m r H. inversion H.
  - intros p q A. apply wire_answers in A as (? & ? & ? & ? & ? & _ & _ & _ & ->). reflexivity.
  - intros p q Q A. apply wire_answers in A as (? & ? & ? & ? & ? & _ & _ & -> & _). discriminate Q.
  - intros p q q' A A'. apply wire_answers in A as (g & ? & ? & a & n & _ & L & -> & ->). apply wire_answers in A' as (g' & ? & ? & a' & n' & _ & L' & E & ->). injection E as E. rewrite <- E, L in L'. injection L' as <- _. reflexivity.
  - intros p q S A. apply wire_answers in A as (g & ? & ? & a & n & _ & L & -> & _). apply wire_stray in S as (g' & ? & ? & _ & L' & E). injection E as E. rewrite E, L' in L. discriminate L.
  - intros a c Q S <- _. unfold req1, c_at in Q. cbn in Q. inversion S; subst; try discriminate Q; reflexivity.
Qed.

(** ** HTTP/2: it is the stream *)
Definition req2 (q : @spot line2) : Prop := exists i, q = (inl (i, true), 0).
Theorem talk2 pol limit t s : WRun pol limit t s -> Talk (Conn2 t) req2.
Proof.
  intros W. constructor.
  - intros m r. apply conn2_plain.
  - intros p q A. apply conn2_answers in A as (i & ? & ? & ? & ? & _ & _ & ->). exists i. reflexivity.
  - intros p q (i & ->) A. apply conn2_answers in A as (? & ? & ? & ? & ? & _ & E & _). discriminate E.
  - intros p q q' A A'. apply conn2_answers in A as (i & ? & ? & ? & ? & _ & -> & ->). apply conn2_answers in A' as (i' & ? & ? & ? & ? & _ & E & ->). now injection E as <- _.
  - intros p q S. inversion S as [f Q| |]; subst. apply re_stray_ in Q as (? & _ & Q). inversion Q.
  - intros a c (i & ->) H Ec _. apply conn2_says in H as [(c0 & -> & S)|(up & u & -> & _)]; [|discriminate Ec]. unfold c_at, re_claim in Ec. cbn in Ec. injection Ec as Ec _. cbn.
    destruct (of_said _ _ _ _ _ W S) as (up & j & v & r & f & z & l & h & _ & I & _ & L & _ & _ & La & _). rewrite L in Ec. injection Ec as _ ->. rewrite La. cbn [negb] in I. destruct v; [destruct I|]. destruct I as [I|[]]. now injection I.
Qed.

(** ** HTTP/3 *)
Definition req3 (q : @spot line3) : Prop := exists i, is_req i /\ q = ((i, true), 0).
Theorem talk3 t : Talk (Conn3 t) req3.
Proof.
  constructor.
  - intros m r. apply conn3_plain.
  - intros p q A. apply conn3_answers in A as (i & ? & ? & ? & ? & Rq & _ & _ & -> & _). exists i. auto.
  - intros p q (i & _ & ->) A. apply conn3_answers in A as (? & ? & ? & ? & ? & _ & _ & E & _). discriminate E.
  - intros p q q' A A'. apply conn3_answers in A as (i & ? & ? & ? & ? & _ & _ & -> & -> & _). apply conn3_answers in A' as (i' & ? & ? & ? & ? & _ & _ & E & -> & _). now injection E as <- _.
  - intros p q S A. apply conn3_stray in S as (i & f & ? & ? & ? & _ & _ & -> & U). apply conn3_answers in A as (i' & f' & ? & ? & ? & _ & _ & E & _ & N). injection E as <- <-. exact (N U).
  - intros a c (i & _ & ->) H Ec _. unfold c_at in Ec. injection Ec as Ec _. exact (proj2 (asks_whole _ _ _ H Ec)).
Qed.

(** ** Any of them *)
Section Any.
Variables (pol : HFHpack.policy) (limit : Z).
Inductive version := Http1 | Http2 | Http3.
Definition line_of (v : version) : Type := match v with Http1 => bool | Http2 => line2 | Http3 => line3 end.
(** What happened on one connection. *)
Inductive conn : version -> Type :=
| On1 (t : list xev) : conn Http1
| On2 (t : list wev) : (exists s, WRun pol limit t s) -> conn Http2
| On3 (t : list cev) : conn Http3.
Definition facts_of {v} (k : conn v) : @fact nat (line_of v) -> Prop :=
  match k in conn v return @fact nat (line_of v) -> Prop with On1 t => Wire t | On2 t _ => Conn2 t | On3 t => Conn3 t end.
Definition asks_at (v : version) : @spot (line_of v) -> Prop := match v with Http1 => req1 | Http2 => req2 | Http3 => req3 end.
Theorem talk_any v (k : conn v) : Talk (facts_of k) (asks_at v).
Proof. destruct k as [t|t W|t]; cbn; [exact (talk1 t)|destruct W as (s & W); exact (talk2 _ _ _ _ W)|exact (talk3 t)]. Qed.

(** One proof for the nine pairs.  [vd]: what the client speaks; [vu]:
    what is spoken to the servers. *)
Section Pair.
Variables (vd vu : version) (down : conn vd) (ups : nat -> conn vu).
Context {Rq : Type}.
Variable Asked : Rq -> @spot (line_of vd) -> Prop.
Variable Sent : nat -> @spot (line_of vu) -> Origin Rq -> Prop.
Variable Given : @spot (line_of vd) -> Rq -> option (nat * @spot (line_of vu)) -> Prop.
Local Abbreviation Dn := (facts_of down).
Local Abbreviation Up := (fun c => facts_of (ups c)).
Hypothesis Ld : Log_down Dn Asked Sent Given (asks_at vd).
Hypothesis Lu : Log_up Sent (asks_at vu).
Hypothesis Hd : Held Asked Sent.
Local Abbreviation All := (Whole_run Dn Up Asked Sent Given).
Let Ds := down_side _ _ _ _ _ (talk_any _ down) Ld.
Let Us := up_side _ _ _ (fun c => talk_any _ (ups c)) Lu.
Theorem nine : Core All <-> No_clash_ Dn Up Sent Given.
Proof. exact (cross_exact _ _ _ _ _ Ds Us Hd). Qed.
Theorem nine_step : In_step Dn Up Sent Given <-> Core All /\ Known All.
Proof. exact (cross_is _ _ _ _ _ Ds Us Hd). Qed.
Theorem nine_wrong m i c p q o : Given m i (Some (c, p)) -> Dn (Answers m q) -> For_ Up Sent c p o -> o <> ClientRequest i -> ~ Core All.
Proof. exact (cross_wrong _ _ _ _ _ Ds Us Hd m i c p q o). Qed.
Theorem nine_unknown m i c p q : Given m i (Some (c, p)) -> Dn (Answers m q) -> (forall o, ~ For_ Up Sent c p o) -> ~ In_step Dn Up Sent Given /\ (Core All -> ~ Known All).
Proof. exact (cross_unknown _ _ _ _ _ Ds Us Hd m i c p q). Qed.
Theorem nine_twice m m' i j c p q q' o : Given m i (Some (c, p)) -> Dn (Answers m q) -> Given m' j (Some (c, p)) -> Dn (Answers m' q') -> i <> j -> For_ Up Sent c p o -> ~ Core All.
Proof. exact (cross_twice _ _ _ _ _ Ds Us Hd m m' i j c p q q' o). Qed.
Theorem nine_right m i c p q : In_step Dn Up Sent Given -> Given m i (Some (c, p)) -> Dn (Answers m q) -> Asked i q /\ exists q', Up c (Answers p q') /\ Sent c q' (ClientRequest i) /\ All (Relays (up_at c q') (dn_ q)).
Proof. exact (cross_right _ _ _ _ _ Ds m i c p q). Qed.
End Pair.

(** ** Upstream connections of different versions

    The lines of the three are put side by side. *)
Definition line_any : Type := (bool + (line2 + line3))%type.
Definition any_ (v : version) : line_of v -> line_any := match v return line_of v -> line_any with Http1 => fun l => inl l | Http2 => fun l => inr (inl l) | Http3 => fun l => inr (inr l) end.
Lemma any_one v a b : any_ v a = any_ v b -> a = b.
Proof. destruct v; cbn; intros H; congruence. Qed.
Definition asks_any (q : @spot line_any) : Prop := exists v q0, asks_at v q0 /\ q = re_at (any_ v) q0.
Lemma any_req v q0 : asks_any (re_at (any_ v) q0) -> asks_at v q0.
Proof. intros (v' & q1 & A & E). destruct q0 as [l0 p0], q1 as [l1 p1]. unfold re_at in E. cbn [fst snd] in E. injection E as E <-. destruct v, v'; cbn in E; try discriminate E; injection E as <-; exact A. Qed.
Theorem talk_side v (k : conn v) : Talk (Re (any_ v) (facts_of k)) asks_any.
Proof.
  pose proof (talk_any _ k) as T. constructor.
  - intros m r H. apply re_relays_ in H as (? & ? & _ & _ & H). exact (t_plain _ _ T _ _ H).
  - intros p q H. apply re_answers_ in H as (p0 & q0 & -> & -> & H). exists v, q0. split; [exact (t_asks _ _ T _ _ H)|reflexivity].
  - intros p q Q H. apply re_answers_ in H as (p0 & q0 & -> & -> & H). exact (t_way _ _ T _ _ (any_req _ _ Q) H).
  - intros p q q' H H'. apply re_answers_ in H as (p0 & q0 & -> & -> & H). apply re_answers_ in H' as (p1 & q1 & E & -> & H'). apply (re_same _ (any_one v)) in E. subst p1. now rewrite (t_one _ _ T _ _ _ H H').
  - intros p q S A. apply re_stray_ in S as (p0 & -> & S). apply re_answers_ in A as (p1 & q1 & E & _ & A). apply (re_same _ (any_one v)) in E. subst p1. exact (t_none _ _ T _ _ S A).
  - intros a c Q H E U. apply re_says_ in H as (c0 & -> & H). rewrite re_spot in E. subst a. exact (t_last _ _ T _ _ (any_req _ _ Q) H eq_refl U).
Qed.
Section Mixed.
Variables (vd : version) (vs : nat -> version) (down : conn vd) (ups : forall c, conn (vs c)).
Context {Rq : Type}.
Variable Asked : Rq -> @spot (line_of vd) -> Prop.
Variable Sent : nat -> @spot line_any -> Origin Rq -> Prop.
Variable Given : @spot (line_of vd) -> Rq -> option (nat * @spot line_any) -> Prop.
Local Abbreviation Dn := (facts_of down).
Local Abbreviation Up := (fun c => Re (any_ (vs c)) (facts_of (ups c))).
Hypothesis Ld : Log_down Dn Asked Sent Given (asks_at vd).
Hypothesis Lu : Log_up Sent asks_any.
Hypothesis Hd : Held Asked Sent.
Local Abbreviation All := (Whole_run Dn Up Asked Sent Given).
Theorem mixed_step : In_step Dn Up Sent Given <-> Core All /\ Known All.
Proof. exact (cross_is _ _ _ _ _ (down_side _ _ _ _ _ (talk_any _ down) Ld) (up_side _ _ _ (fun c => talk_side _ (ups c)) Lu) Hd). Qed.
Theorem mixed_wrong m i c p q o : Given m i (Some (c, p)) -> Dn (Answers m q) -> For_ Up Sent c p o -> o <> ClientRequest i -> ~ Core All.
Proof. exact (cross_wrong _ _ _ _ _ (down_side _ _ _ _ _ (talk_any _ down) Ld) (up_side _ _ _ (fun c => talk_side _ (ups c)) Lu) Hd m i c p q o). Qed.
(** Each connection is in step or not by itself, as in its own terms. *)
Theorem mixed_each c : Core (Up c) <-> Core (facts_of (ups c)).
Proof. exact (re_core _ (any_one (vs c)) _). Qed.
End Mixed.
End Any.
