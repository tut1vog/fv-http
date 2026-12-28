(** * SD-II-VI, V-16 (file UBegun): the table of begun responses

    V-16 (the user's acceptance of SD-TR, PR #879): the HCC-X observation
    cannot tell [half_right] from [half_wrong]; a new observation has to
    state, for every response that the gateway has begun to deliver, the
    client transaction it belongs to, the source it was made from (an
    upstream response relayed, the gateway's own answer, or a replacement
    of an upstream response), what was delivered, whether it ended, and
    the ground of a later abort.  "Begun" is judged by what the gateway
    has written on the stream ([RTAbort.g_said] non-empty), not by the
    stream having an answer slot (SD-TR's requirement).

    This file gives that table on RT-III's executions ([RTAbort.cut]),
    as a function of [(t, u, x)] and a list of candidate streams:

    - [bsrc]: [BRelay n o] (the [n]-th response read upstream, of origin
      [o]), [BOwn], [BReplace n o] (the gateway's answer in place of the
      [n]-th response), [BFail] (the gateway's answer because the
      connection closed), [BNone] (no decision recorded);
    - [brow]: stream, source, the units delivered ([b_said]), whether
      the delivery ended ([b_ended], [row_ended]: the end of [b_said]), whether the stream was reset at
      the gateway ([b_reset]);
    - [begun_table t x ids]: one row per stream of [ids] that has begun;

    Results: [begun_iff] (a row exactly for every begun stream of [ids],
    and only one), [row_said] (the row's delivery is the gateway's own
    log), [begun_answered] (at every moment of a run of a right gateway,
    [RTAbort.Held], a begun stream has an answer that the delivery
    follows), [src_relay] and [src_local] (the row's source agrees with
    RT-III's [source_cut]: a relay of origin [b] is [Relayed b], an own,
    replacing or failure answer is [Local]).

    Not yet here: the first irrevocable delivery event and the ownership
    check (V-16's regressions [half_right], [half_wrong], [begun_wrong]),
    which need SD-TR's #879; and V-17's in-flight transactions.  SD-TR
    has shown (TRV02.short_of_evidence, not yet in a PR) that this table
    alone does not separate [cancel_half] and the abandoned
    [cancel_unsent] from unsettled runs with the same [observed_cut]: the
    observation also needs, from the execution, whether every stream the
    client began reached the gateway and ended there, and the list of
    requests the gateway gave up (the desk's [k_left], which is not in
    [(t, u, x)]).  Until then neither is relaxed to Safe. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import RTSys RTObs RTAbort XTwo.
From FvHttp Require RefH2Duo XOne RTAbortObs HFH2State HFH2Frames.
Import ListNotations.

Inductive bsrc := BRelay (n : nat) (o : option XOne.iid) | BOwn | BReplace (n : nat) (o : option XOne.iid) | BFail | BNone.

Record brow := BRow { b_stream : nat; b_src : bsrc; b_said : list HFH2Frames.event; b_ended : bool; b_reset : bool }.

Definition bsrc_of (t : list event) (x : cut) (i : nat) : bsrc :=
  match find (settled_by i) t with
  | Some (ERelay _ n) => BRelay n (origin_of t (x_core x) n)
  | Some (EOwn _) => BOwn
  | Some (EReplace _ n) => BReplace n (origin_of t (x_core x) n)
  | _ => match failed x i with Some _ => BFail | None => BNone end
  end.

Definition begun (x : cut) (i : nat) : bool := match g_said (x_core x) i with [] => false | _ => true end.

Definition row_of (t : list event) (x : cut) (i : nat) : brow :=
  BRow i (bsrc_of t x i) (g_said (x_core x) i) (RefH2Duo.ended (g_said (x_core x) i))
       (given_up (gw_seen (x_core x)) i).

Definition begun_table (t : list event) (x : cut) (ids : list nat) : list brow :=
  map (row_of t x) (filter (begun x) (nodup Nat.eq_dec ids)).

Theorem begun_iff t x ids i :
  In i (map b_stream (begun_table t x ids)) <-> In i ids /\ g_said (x_core x) i <> [].
Proof.
  unfold begun_table. rewrite map_map. cbn [b_stream row_of]. rewrite map_id, filter_In, nodup_In.
  unfold begun. destruct (g_said (x_core x) i); split; intros (A & B); split; auto; try discriminate; try congruence.
Qed.

Theorem begun_once t x ids : NoDup (map b_stream (begun_table t x ids)).
Proof.
  unfold begun_table. rewrite map_map. cbn [b_stream row_of]. rewrite map_id.
  apply NoDup_filter. apply NoDup_nodup.
Qed.

Theorem row_said t x ids r : In r (begun_table t x ids) ->
  b_said r = g_said (x_core x) (b_stream r) /\ b_said r <> [] /\ b_src r = bsrc_of t x (b_stream r).
Proof.
  unfold begun_table. intros I. apply in_map_iff in I as (i & <- & I). apply filter_In in I as (_ & B).
  cbn [b_said b_stream b_src row_of]. unfold begun in B. split; [reflexivity|split; [destruct (g_said (x_core x) i); [discriminate|discriminate]|reflexivity]].
Qed.

(** [b_ended] is the end of the delivery itself: of the answer the
    gateway wrote, not of the request it read (SD-TR's check). *)
Theorem row_ended t x ids r : In r (begun_table t x ids) -> b_ended r = RefH2Duo.ended (b_said r).
Proof. unfold begun_table. intros I. apply in_map_iff in I as (i & <- & _). reflexivity. Qed.

Theorem begun_answered jobs t x i : Held jobs t x -> g_said (x_core x) i <> [] ->
  exists fs b, answer_of x i = Some (fs, b) /\ RefH2Duo.Script fs b (g_said (x_core x) i).
Proof.
  intros H N. destruct (hd_answer _ _ _ H i) as [E|(fs & b & A & _ & S)]; [contradiction|exists fs, b; split; assumption].
Qed.

Theorem src_relay t x i n b : bsrc_of t x i = BRelay n (Some b) -> RTAbortObs.source_cut t x i = Some (Relayed b).
Proof.
  unfold bsrc_of, RTAbortObs.source_cut, src_of. destruct (find (settled_by i) t) as [e|]; [destruct e|]; try (destruct (failed x i); discriminate).
  all: try discriminate. intros [= <- E]. rewrite E. reflexivity.
Qed.

Theorem src_local t x i : bsrc_of t x i = BOwn \/ (exists n o, bsrc_of t x i = BReplace n o) \/ bsrc_of t x i = BFail ->
  RTAbortObs.source_cut t x i = Some Local.
Proof.
  unfold bsrc_of, RTAbortObs.source_cut, src_of. destruct (find (settled_by i) t) as [e|]; [destruct e|]; try (destruct (failed x i)).
  all: intros [E|[(n' & o & E)|E]]; try discriminate; reflexivity.
Qed.
