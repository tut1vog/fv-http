(** * HS682 to HS684 (file HSH3Seen): what the record settles, and what
      needs evidence from inside an endpoint

    HS678 and HS679 gave two executions of one HTTP/3 connection that the
    connection record cannot tell apart and that SD 2.1 judges the other
    way ([HSH3Lanes.mix_two_verdicts]).  This file turns that single
    counterexample into a statement about properties: a property is
    *settled* by a view of an execution when any two runs that the view
    equates agree on it.  Three levels come out, and they are strict:

    - settled by the connection record alone ([On_record]): [TRConn3.In_turn],
      and the three desync components that [TRMade3.desync_is] reads off
      the record ([Wire_part]);
    - settled by the record together with the client's use facts
      ([On_use]) but not by the record alone: which responses the client
      took ([take_on_use], [take_not_on_record]);
    - settled by neither ([astray_not_on_use], [plus_not_on_use],
      [own_not_on_use]): these need evidence from inside an endpoint
      about what a response was made for.

    [plus_split] places SD 2.1's verdict in that frame: of its four
    components, three are on the record and the fourth, [TRMade3.Astray],
    is the one that is not; on the HS678 pair the first three are absent,
    so the whole of the difference is attribution ([mix_part_free]). *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXH3End HFXConform HFXBudget HFXH3JointEx HFXBackH3 HXMade3 HXMade3Ex HXMade3Put
  HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit HSH3Once HSH3Byte HSH3Src
  HSH3Mix HSH3Cut HSH3Fin HSH3Blk HSH3Msg HSH3Read HSH3Hold HSH3Live HSH3Part HSH3Core HSH3Safe
  HSH3Why HSH3Early HSH3Made HSH3Turn HSH3Blind HSH3Lanes
  TRCommon TRGate TRDesync TRDesyncThree TRExact3 TRConn3 TRUnits TRUnits3 TRBreach TRBreach3 TRMade3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** HS682: a view settles a property

    The view is given as the relation "these two executions look the
    same"; a property is settled when the runs it equates agree on it.
    Nothing here is about HTTP: the same three lemmas serve any layer
    that has runs and an equivalence on them, HTTP/2's included. *)

Section Split.
Context {T : Type}.
Variables (run : T -> Prop) (same : T -> T -> Prop).

Definition Settles (P : T -> Prop) : Prop :=
  forall t1 t2, run t1 -> run t2 -> same t1 t2 -> (P t1 <-> P t2).

(** A property read off a value the view determines is settled by it. *)
Lemma view_settles {V} (view : T -> V) (P : T -> Prop) (Q : V -> Prop) :
  (forall t1 t2, same t1 t2 -> view t1 = view t2) ->
  (forall t, run t -> (P t <-> Q (view t))) -> Settles P.
Proof.
  intros Vw F t1 t2 R1 R2 S. rewrite (F _ R1), (F _ R2), (Vw _ _ S). reflexivity.
Qed.

(** And the other way round: a settled property agrees, on runs, with a
    property that the view alone decides, off runs as well. *)
Lemma settles_read (P : T -> Prop) :
  (forall t, same t t) -> (forall t1 t2, same t1 t2 -> same t2 t1) ->
  (forall t1 t2 t3, same t1 t2 -> same t2 t3 -> same t1 t3) ->
  Settles P -> exists Q : T -> Prop,
    (forall t1 t2, same t1 t2 -> (Q t1 <-> Q t2)) /\ (forall t, run t -> (P t <-> Q t)).
Proof.
  intros Rf Sy Tr S. exists (fun t => exists t', run t' /\ same t t' /\ P t').
  split.
  - intros t1 t2 E. split.
    + intros (t' & R' & S' & P'). exists t'. split; [exact R'|split; [exact (Tr _ _ _ (Sy _ _ E) S')|exact P']].
    + intros (t' & R' & S' & P'). exists t'. split; [exact R'|split; [exact (Tr _ _ _ E S')|exact P']].
  - intros t R. split.
    + intros Pt. exists t. split; [exact R|split; [exact (Rf t)|exact Pt]].
    + intros (t' & R' & S' & P'). exact (proj1 (S t' t R' R (Sy _ _ S')) P').
Qed.
End Split.

(** A coarser view settles no more than a finer one. *)
Lemma settles_finer {T} (run : T -> Prop) (same fine : T -> T -> Prop) (P : T -> Prop) :
  (forall t1 t2, fine t1 t2 -> same t1 t2) -> Settles run same P -> Settles run fine P.
Proof. intros Le S t1 t2 R1 R2 F. exact (S t1 t2 R1 R2 (Le _ _ F)). Qed.

(** ** The two views of an SD 2.1 execution

    The record is the connection projection [TRMade3.conn]: the events on
    the wire, which both endpoints and any observer between them have.
    The use facts are the [TRMade3.WTake] steps: which response octet the
    client took for which request.  They are not on the wire, but a
    client knows its own. *)

Definition Ran (t : list wev) : Prop := exists s, WRun t s.

Definition Same_record (t1 t2 : list wev) : Prop := conn t1 = conn t2.

Definition Same_use (t1 t2 : list wev) : Prop :=
  conn t1 = conn t2 /\ forall i p n, Takes t1 i p n <-> Takes t2 i p n.

Definition On_record (P : list wev -> Prop) : Prop := Settles Ran Same_record P.
Definition On_use (P : list wev -> Prop) : Prop := Settles Ran Same_use P.

Lemma use_is_finer (P : list wev -> Prop) : On_record P -> On_use P.
Proof.
  intros S. refine (settles_finer Ran Same_record Same_use P _ S).
  intros t1 t2 (E & _). exact E.
Qed.

(** The take events, as a list, for the runs built by lifting. *)
Fixpoint takes_of (t : list wev) : list (nat * nat * nat) :=
  match t with
  | [] => []
  | WOf _ :: r => takes_of r
  | WTake i p n :: r => (i, p, n) :: takes_of r
  end.

Lemma takes_of_in t i p n : In (i, p, n) (takes_of t) <-> Takes t i p n.
Proof.
  unfold Takes. induction t as [|[e|j q k] r IH]; cbn [takes_of In].
  - split; [intros []|intros []].
  - split.
    + intros I. right. exact (proj1 IH I).
    + intros [E|I]; [discriminate E|exact (proj2 IH I)].
  - split.
    + intros [E|I]; [injection E as E1 E2 E3; subst; left; reflexivity
                    |right; exact (proj1 IH I)].
    + intros [E|I]; [injection E as E1 E2 E3; subst; left; reflexivity
                    |right; exact (proj2 IH I)].
Qed.

Lemma takes_of_lift m : takes_of (map WOf m) = [].
Proof. induction m as [|e r IH]; cbn [map takes_of]; [reflexivity|exact IH]. Qed.

(** ** HS683: what the record settles

    Anything read off the projection is settled by it, with no proof
    beyond [view_settles]: [TRConn3.In_turn], and the three desync
    components [TRMade3.desync_is] takes from the record. *)

Definition Wire_part (c : list cev) : Prop :=
  D_message (deeds3 c) \/ D_state (deeds3 c)
  \/ D_unsourced (Took3 c) (Unsent3 c).

Lemma record_of (Q : list cev -> Prop) : On_record (fun t => Q (conn t)).
Proof.
  refine (view_settles Ran Same_record conn _ Q _ _).
  - intros t1 t2 E. exact E.
  - intros t _. reflexivity.
Qed.

Theorem turn_on_record : On_record (fun t => In_turn (conn t)).
Proof. exact (record_of In_turn). Qed.

Theorem part_on_record : On_record (fun t => Wire_part (conn t)).
Proof. exact (record_of Wire_part). Qed.

Theorem message_on_record : On_record (fun t => D_message (deeds3 (conn t))).
Proof. exact (record_of (fun c => D_message (deeds3 c))). Qed.

(** A use fact is settled by the record and the use facts together. *)
Theorem take_on_use i p n : On_use (fun t => Takes t i p n).
Proof. intros t1 t2 _ _ (_ & E). exact (E i p n). Qed.

(** ** HS684: what the record does not settle

    The witnesses are HS678's: one connection, two executions of it. *)

(** Lifting a run of the projection gives an execution with no use facts. *)
Lemma mix_lift : exists t s, WRun t s /\ conn t = mix_c /\ takes_of t = [].
Proof.
  destruct mix_live as (s & R & _).
  destruct (blank_run _ _ R) as (m & M & U & _).
  destruct (mrun_w _ _ M) as (W & I).
  exists (map WOf m), s. split; [exact W|].
  split; [unfold conn; now rewrite I, U|exact (takes_of_lift m)].
Qed.

(** The use facts are not on the record: the same connection runs with
    the client having taken the response and with it having taken
    nothing. *)
Theorem take_not_on_record : ~ On_record (fun t => Takes t 0 0 0).
Proof.
  intros S. destruct mix_two_verdicts as (t1 & t2 & s & W1 & _ & C1 & _ & _ & _ & T1 & _).
  destruct mix_lift as (t0 & s0 & W0 & C0 & Z).
  assert (T0 : Takes t0 0 0 0).
  { refine (proj1 (S t1 t0 (ex_intro _ s W1) (ex_intro _ s0 W0) _) T1).
    unfold Same_record. now rewrite C1, C0. }
  apply (proj2 (takes_of_in t0 0 0 0)) in T0. rewrite Z in T0. exact T0.
Qed.

(** SD 2.1's verdict splits into what the record has and what it has not:
    [TRMade3.desync_is] reads three components off the projection, and the
    fourth is attribution. *)

Theorem plus_split t s : WRun t s -> (Desync_plus t <-> Wire_part (conn t) \/ Astray t).
Proof. intros W. rewrite (desync_is _ _ W). unfold Wire_part. tauto. Qed.

(** On the HS678 pair the three record components are absent, so the whole
    of the difference between the two verdicts is attribution. *)

Lemma mix_part_free : exists t1 t2 s,
  WRun t1 s /\ WRun t2 s /\ conn t1 = mix_c /\ conn t2 = mix_c
  /\ Same_use t1 t2 /\ ~ Wire_part mix_c /\ ~ Astray t1 /\ Astray t2.
Proof.
  destruct mix_two_verdicts
    as (t1 & t2 & s & W1 & W2 & C1 & C2 & _ & _ & _ & Tk & N1 & D2).
  assert (NP : ~ (Wire_part (conn t1) \/ Astray t1))
    by (intros H; exact (N1 (proj2 (plus_split t1 s W1) H))).
  assert (NW : ~ Wire_part mix_c) by (rewrite <- C1; intros H; apply NP; now left).
  assert (A2 : Astray t2).
  { destruct (proj1 (plus_split t2 s W2) D2) as [H|H]; [|exact H].
    rewrite C2 in H. destruct (NW H). }
  exists t1, t2, s. split; [exact W1|]. split; [exact W2|]. split; [exact C1|].
  split; [exact C2|]. split; [split; [now rewrite C1, C2|exact Tk]|].
  split; [exact NW|]. split; [intros H; apply NP; now right|exact A2].
Qed.

(** ** HS684: three properties the record and the use facts leave open *)

Theorem astray_not_on_use : ~ On_use Astray.
Proof.
  intros S. destruct mix_part_free as (t1 & t2 & s & W1 & W2 & _ & _ & U & _ & NA & A2).
  exact (NA (proj2 (S t1 t2 (ex_intro _ s W1) (ex_intro _ s W2) U) A2)).
Qed.

Theorem plus_not_on_use : ~ On_use Desync_plus.
Proof.
  intros S. destruct mix_two_verdicts
    as (t1 & t2 & s & W1 & W2 & C1 & C2 & _ & _ & _ & Tk & N1 & D2).
  refine (N1 (proj2 (S t1 t2 (ex_intro _ s W1) (ex_intro _ s W2) _) D2)).
  split; [now rewrite C1, C2|exact Tk].
Qed.

Theorem own_not_on_use : ~ On_use (fun t => Own_stream (inner t)).
Proof.
  intros S. destruct mix_two_sources
    as (m1 & m2 & s & M1 & U1 & _ & _ & _ & O1 & M2 & U2 & _ & _ & _ & N2).
  destruct (mrun_w _ _ M1) as (W1 & I1). destruct (mrun_w _ _ M2) as (W2 & I2).
  apply N2. rewrite <- I2.
  refine (proj1 (S (map WOf m1) (map WOf m2) (ex_intro _ s W1) (ex_intro _ s W2) _) _).
  - split; [unfold conn; now rewrite I1, I2, U1, U2|].
    intros i p n. unfold Takes. split; intros I; apply in_map_iff in I as (x & E & _);
      discriminate E.
  - rewrite I1. exact O1.
Qed.

(** ** The table HS683 and HS684 make

    Level one is the record, level two the record with the client's use
    facts, level three neither.  The levels are strict: a use fact sits in
    the second and not the first, attribution in the third. *)

Theorem seen_table :
  On_record (fun t => In_turn (conn t))
  /\ On_record (fun t => Wire_part (conn t))
  /\ On_use (fun t => Takes t 0 0 0) /\ ~ On_record (fun t => Takes t 0 0 0)
  /\ ~ On_use Astray /\ ~ On_use Desync_plus
  /\ ~ On_use (fun t => Own_stream (inner t))
  /\ (forall t s, WRun t s -> (Desync_plus t <-> Wire_part (conn t) \/ Astray t)).
Proof.
  split; [exact turn_on_record|]. split; [exact part_on_record|].
  split; [exact (take_on_use 0 0 0)|]. split; [exact take_not_on_record|].
  split; [exact astray_not_on_use|]. split; [exact plus_not_on_use|].
  split; [exact own_not_on_use|]. exact plus_split.
Qed.
