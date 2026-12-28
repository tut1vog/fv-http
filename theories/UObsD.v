(** * SD-II-VI, V-16 and V-17 (file UObsD): the observation of a desk

    SD-TR's Walk, Dom, Settled and verdicts are on [RTSettled.desk]; the
    observation of the next round takes the desk, and wraps the
    [(t, u, x)] functions (SD-TR's request).  [obsD s] has four parts:

    - [od_cut]: RT-III's [observed_cut] of [(k_t s, k_u s, k_x s)];
    - [od_begun]: V-16's table of begun responses ([UBegun.begun_table])
      over every stream the gateway has written on ([TRRun.said_streams]),
      so that no begun response is left out ([begunD_all]);
    - [od_started]: V-17, for every stream the client began, whether it is
      over at the client, has arrived at the gateway, and is over there
      ([srow]);
    - [od_left]: the requests the gateway gave up ([k_left]);
    - [od_decided]: the streams the client began whose answer the gateway
      has decided ([RTAbort.answer_of], [decided_iff]).

    Every part is computed from the execution's desk: nothing is declared.

    Results: [begunD_all] (a row exactly for every begun stream);
    [startedD_settled] (the three flags of every started row are true
    exactly when [st_client] and [st_arrived] of [TRSettle.Settled] hold
    and every stream the client began is over at the gateway);
    [settled_flags] (so [Settled] sets every flag; [st_gate] itself also
    covers streams the gateway saw that the client did not begin, which
    the rows do not list); [arrived_rows] (with
    [TRSettle.arrivedb_ok]: the arrival flags are [TRSettle.Arrived]).
    So SD-TR's [cancel_half] and [cancel_unsent] pairs
    ([TRV02.short_of_evidence]), which have the same [observed_cut], are
    told apart by [od_started] and [od_left]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFH2State HFH2AuditSession RTSys RTObs RTAbort RTAbortObs RTSettled RTOver TRSettle TRRun.
From FvHttp Require UBegun XTwo XOne XOneH1B XOneView UV02T UCand UCand2.
Import ListNotations.
Local Abbreviation L := HFH2State.Local.

Record srow := SRow { s_stream : nat; s_client_over : bool; s_arrived : bool; s_gate_over : bool }.

Record obsD := ObsD {
  od_cut : XTwo.two (@XOne.obs XOneView.view1) XOneH1B.hobs;
  od_begun : list UBegun.brow;
  od_started : list srow;
  od_left : list nat;
  od_decided : list nat }.

Definition started (s : desk) : list nat := nodup Nat.eq_dec (map fst (half L (cl_seen (x_core (k_x s))))).

Definition srow_of (s : desk) (i : nat) : srow :=
  let y := x_core (k_x s) in
  SRow i (closed_at (cl_seen y) i) (existsb (fun q => fst q =? i) (half L (gw_seen y))) (closed_at (gw_seen y) i).

Definition obsD_of (s : desk) : obsD :=
  ObsD (observed_cut (k_t s) (k_u s) (k_x s))
       (UBegun.begun_table (k_t s) (k_x s) (said_streams (x_core (k_x s))))
       (map (srow_of s) (started s)) (k_left s)
       (filter (fun i => match answer_of (k_x s) i with Some _ => true | None => false end) (started s)).

Theorem begunD_all s i :
  In i (map UBegun.b_stream (od_begun (obsD_of s))) <-> g_said (x_core (k_x s)) i <> [].
Proof.
  cbn [od_begun obsD_of]. rewrite UBegun.begun_iff. split; [intros (_ & N); exact N|intros N; split; [exact (said_in _ _ N)|exact N]].
Qed.

Lemma started_in s i : In i (started s) <-> exists e, In (i, e) (half L (cl_seen (x_core (k_x s)))).
Proof.
  unfold started. rewrite nodup_In, in_map_iff. split.
  - intros ([j e] & E & I). cbn in E. subst j. eauto.
  - intros (e & I). exists (i, e). auto.
Qed.

Definition all_flags (r : srow) : bool := s_client_over r && s_arrived r && s_gate_over r.

Theorem startedD_settled s :
  (forall r, In r (od_started (obsD_of s)) -> all_flags r = true) <->
  ((forall i e, In (i, e) (half L (cl_seen (x_core (k_x s)))) -> closed_at (cl_seen (x_core (k_x s))) i = true) /\
   (forall i e, In (i, e) (half L (cl_seen (x_core (k_x s)))) -> exists e', In (i, e') (half L (gw_seen (x_core (k_x s))))) /\
   (forall i e, In (i, e) (half L (cl_seen (x_core (k_x s)))) -> closed_at (gw_seen (x_core (k_x s))) i = true)).
Proof.
  cbn [od_started obsD_of]. split.
  - intros H. assert (H' : forall i e, In (i, e) (half L (cl_seen (x_core (k_x s)))) -> all_flags (srow_of s i) = true).
    { intros i e I. apply H. apply in_map. apply started_in. eauto. }
    split; [|split].
    + intros i e I. pose proof (H' i e I) as F. unfold all_flags, srow_of in F. cbn in F. rewrite !andb_true_iff in F. tauto.
    + intros i e I. pose proof (H' i e I) as F. unfold all_flags, srow_of in F. cbn in F. rewrite !andb_true_iff in F.
      destruct F as ((_ & A) & _). apply existsb_exists in A as ([j e'] & J & E). apply Nat.eqb_eq in E. cbn in E. subst j. eauto.
    + intros i e I. pose proof (H' i e I) as F. unfold all_flags, srow_of in F. cbn in F. rewrite !andb_true_iff in F. tauto.
  - intros (C & A & G) r R. apply in_map_iff in R as (i & <- & I). apply started_in in I as (e & I).
    unfold all_flags, srow_of. cbn. rewrite (C i e I), (G i e I). cbn.
    destruct (A i e I) as (e' & J). rewrite (proj2 (existsb_exists _ _)); [reflexivity|]. exists (i, e'). split; [exact J|apply Nat.eqb_refl].
Qed.

Theorem settled_flags s : Settled s -> forall r, In r (od_started (obsD_of s)) -> all_flags r = true.
Proof. intros [H1 H2 H3 _ _ _]. apply (proj2 (startedD_settled s)). split; [exact H1|split; [exact H2|]]. intros i e I. destruct (H2 i e I) as (e' & J). exact (H3 i e' J). Qed.

Theorem arrived_rows s : Arrived s <-> forall r, In r (od_started (obsD_of s)) -> s_arrived r = true.
Proof.
  rewrite <- arrivedb_ok. unfold arrivedb. rewrite forallb_forall. cbn [od_started obsD_of]. split.
  - intros H r R. apply in_map_iff in R as (i & <- & I). apply started_in in I as (e & I).
    specialize (H (i, e) I). exact H.
  - intros H [i e] I. apply (H (srow_of s i)). apply in_map. apply started_in. eauto.
Qed.

Theorem left_exact s : od_left (obsD_of s) = k_left s.
Proof. reflexivity. Qed.

(** The streams the client began on which the gateway has decided its
    answer, written or not (SD-TR's request: a decision to answer alone,
    reset before any unit is written, is otherwise not seen). *)
Theorem decided_iff s i : In i (od_decided (obsD_of s)) <->
  (exists e, In (i, e) (half L (cl_seen (x_core (k_x s))))) /\ answer_of (k_x s) i <> None.
Proof.
  cbn [od_decided obsD_of]. rewrite filter_In, started_in.
  destruct (answer_of (k_x s) i); split; intros (A & B); split; auto; try discriminate; try congruence.
Qed.

(** ** The verdicts on a desk (names for SD-TR's TR13 to TR16)

    Over [UV02T]'s two-hop judge [J21q]: Safe asks in addition that every
    stream the client began is over at both ends and has arrived
    ([DSettledObs]).  V-16's ownership check on [od_begun] is not yet in
    [DViol]: it waits for SD-TR's misdelivery predicate. *)
Definition DSettledObs (o : obsD) : Prop := forall r, In r (od_started o) -> all_flags r = true.
Definition DSafe (o : obsD) : Prop := UV02T.TSafeQ (od_cut o) /\ DSettledObs o.
Definition DViol (o : obsD) : Prop := UV02T.TViolQ (od_cut o).
Definition DGap (o : obsD) : Prop :=
  UCand2.TWFV UV02T.J21q (od_cut o) /\ ~ UCand2.TConflictV UV02T.J21q (od_cut o) /\
  ~ (UCand.TCompleteR UV02T.J21q (od_cut o) /\ DSettledObs o).
Definition DIll (o : obsD) : Prop := UV02T.TIllQ (od_cut o).

Theorem dverdicts o : ~ (DSafe o /\ DViol o) /\ ~ (DSafe o /\ DGap o) /\ ~ (DViol o /\ DGap o) /\
  (DIll o -> ~ DSafe o /\ ~ DViol o /\ ~ DGap o).
Proof.
  unfold DSafe, DViol, DGap, DIll, UV02T.TSafeQ, UV02T.TViolQ, UV02T.TIllQ. tauto.
Qed.

(** Safe on a desk is the old two-hop Safe and the three facts of V-17. *)
Theorem dsafe_settled s : DSafe (obsD_of s) -> UV02T.TSafeQ (observed_cut (k_t s) (k_u s) (k_x s)) /\
  (forall i e, In (i, e) (half L (cl_seen (x_core (k_x s)))) -> closed_at (cl_seen (x_core (k_x s))) i = true) /\
  (forall i e, In (i, e) (half L (cl_seen (x_core (k_x s)))) -> exists e', In (i, e') (half L (gw_seen (x_core (k_x s))))).
Proof.
  intros (S & D). destruct (proj1 (startedD_settled s) D) as (C & A & _). split; [exact S|split; [exact C|exact A]].
Qed.
