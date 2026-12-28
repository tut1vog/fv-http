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
From FvHttp Require UBegun XTwo XTwoHF XOne XOneH1B XOneView UV02T UCand UCand2 UViewC.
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

    V-16's ownership conflict [DMis]: a begun response relayed from the
    [n]-th upstream response on a stream that the forwarding record does
    not pair with [n].  [DDone]: the execution is settled as far as the
    observation shows: every stream the client began is over at both ends
    and has arrived; upstream, the connection has ended or every request
    has its response; every request the gateway read was sent on, given
    up, or answered by the gateway; every final response read upstream has
    its disposition.  Both are SD-TR's (TR13 to TR16, [TRBegun]); the
    proofs there give: in the first round's domain [~ ok] iff [DMis]
    ([TRBegun.mis_exactly]); [DDone] implies [TRSettle.Settled], and for a
    right gateway the converse ([TRBegun.done_settled],
    [TRBegun.settled_done]).

    The verdicts keep V-C9's validity and the two-hop conflicts of
    [UV02T.J21q] and add [DMis] as a conflict; [DSafe] asks [DDone] in
    place of [UCand.TCompleteR] (a change of the completeness layer only:
    no conflict is relaxed).  No target-identity obligation is in
    [DSafe]: [Settled] does not need it; whether HCC-X keeps one is the
    follow-up of docs/sd-ii-vi.md section 十九. *)
Definition DSettledObs (o : obsD) : Prop := forall r, In r (od_started o) -> all_flags r = true.

Definition DMis (o : obsD) : Prop :=
  exists r n b, In r (od_begun o) /\ UBegun.b_src r = UBegun.BRelay n b /\ ~ In (UBegun.b_stream r, n) (XTwo.fq (od_cut o)).

Record DDone (o : obsD) : Prop := {
  dd_streams : DSettledObs o;
  dd_upstream : XOneH1B.hclose (XTwo.tb (od_cut o)) = true \/
    List.length (XOneH1B.bw (XOneH1B.hq (XTwo.tb (od_cut o)))) <= List.length (XOneH1B.br (XOneH1B.hr (XTwo.tb (od_cut o))));
  dd_requests : forall i, In i (XOne.rkeys (XOne.rqs (XTwo.ta (od_cut o)))) ->
    (exists n, In (i, n) (XTwo.fq (od_cut o))) \/ In i (od_left o) \/ In i (od_decided o);
  dd_responses : forall v, In v (XOne.r (XOne.rsp (XTwo.ob UV02T.J21q (od_cut o)))) ->
    XTwo.finalB UV02T.J21q (XOne.rv v) = true -> XTwo.Disposed UV02T.J21q (od_cut o) v }.

Definition DValid (o : obsD) : Prop := UCand2.TWFV UV02T.J21q (od_cut o).
Definition DConf (o : obsD) : Prop := UCand2.TConflictV UV02T.J21q (od_cut o) \/ DMis o.
Definition DSafe (o : obsD) : Prop := DValid o /\ ~ DConf o /\ DDone o.
Definition DViol (o : obsD) : Prop := DValid o /\ DConf o.
Definition DGap (o : obsD) : Prop := DValid o /\ ~ DConf o /\ ~ DDone o.
Definition DIll (o : obsD) : Prop := ~ DValid o.

Theorem dverdicts o : ~ (DSafe o /\ DViol o) /\ ~ (DSafe o /\ DGap o) /\ ~ (DViol o /\ DGap o) /\
  (DIll o -> ~ DSafe o /\ ~ DViol o /\ ~ DGap o).
Proof. unfold DSafe, DViol, DGap, DIll. tauto. Qed.

(** Safe on a desk gives V-17's facts. *)
Theorem dsafe_settled s : DSafe (obsD_of s) ->
  (forall i e, In (i, e) (half L (cl_seen (x_core (k_x s)))) -> closed_at (cl_seen (x_core (k_x s))) i = true) /\
  (forall i e, In (i, e) (half L (cl_seen (x_core (k_x s)))) -> exists e', In (i, e') (half L (gw_seen (x_core (k_x s))))).
Proof.
  intros (_ & _ & D). destruct (proj1 (startedD_settled s) (dd_streams _ D)) as (C & A & _). split; [exact C|exact A].
Qed.

(** A v0.1-style violation of the two-hop layer stays one. *)
Theorem dviol_of o : UV02T.TViolQ (od_cut o) -> DViol o.
Proof. intros (W & C). split; [exact W|left; exact C]. Qed.

(** ** What a right gateway still has to show for [DValid] and [~ DConf]

    RT-III proves validity and no conflict under v0.1's [J21]
    ([RTAbortObs.abort_consistent]).  Under [J21q] validity is the same,
    and the conflicts differ only in two places: V-C2's [SameStartD] on
    hop B, and the response conversion [UConvR.fwd1r] in [ConvR]. *)
Theorem valid_q t : XTwo.TWF XTwoHF.J21 t -> ~ XTwo.TConflict XTwoHF.J21 t -> UCand2.TWFV UV02T.J21q t.
Proof.
  intros W N. split; [exact W|split; intros X; apply N; unfold XTwo.TConflict; tauto].
Qed.

Theorem noconf_q t : ~ XTwo.TConflict XTwoHF.J21 t -> ~ UCand.SameStartD (XTwo.tb t) -> ~ XTwo.ConvR UV02T.J21q t ->
  ~ UCand2.TConflictV UV02T.J21q t.
Proof.
  intros N S R C. unfold UCand2.TConflictV in C.
  destruct C as [[A|B]|[Q|[Rr|[As|[O|D]]]]].
  - apply N. left. left. exact A.
  - destruct B as [B|B]; [apply N; left; right; exact (UViewC.conflictC_conflict _ B)|exact (S B)].
  - apply N. right. left. exact Q.
  - exact (R Rr).
  - apply N. unfold XTwo.TConflict. tauto.
  - apply N. unfold XTwo.TConflict. tauto.
  - apply N. unfold XTwo.TConflict. tauto.
Qed.
