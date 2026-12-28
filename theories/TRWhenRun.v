(** * SD-TR: the candidate on the executions of RTSys

    - [walk_owner]: the record says who a response belongs to, whether or
      not it was handed on rightly.
    - [run_hop]: the origin answers in order.
    - [run_two]: the candidate is [Sync] and [OnceGiven].  The histories
      of an execution of this domain fix who was given what, and not in
      which pieces it was sent, so [OnceGiven] is not settled by the
      execution.
    - [run_facts]: the conditions of [TRFacts.step_exactly] are met. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFAssoc HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst XOneView XTwo RefH2Watch RefH2Run RTSys RTObs RTAbort RTAbortObs RTSettled RTGen RTHops RTProxy TREnd TRRep TRConv TRMach TRRun TREarly TRGround TRConsume TRBound TRReal TRSettle TRJoint TRJointRun TRHcc TRJointHcc TRSync TRSyncRun TRApart TRWhen TRFacts.
From FvHttp Require RefRelay RefLife.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation U0 := RefRelay.upc.
Local Abbreviation O0 := RefLife.origin.
(** The record of an execution says who a response belongs to, in step or not. *)
Lemma walk_owner jobs p s n k : Walk jobs p s -> In n (map fst (gots (k_t s))) -> (owner (gather (all_facts p)) 0 n = Some k <-> In (k, n) (fwd_pairs (k_t s))).
Proof.
  intros W I. destruct (walk_store _ _ _ W) as (m & P & H). pose proof (run_reach _ _ _ _ (desk_run _ _ (walk_at _ _ _ W))) as X. assert (Fe : Fine empty_store) by (constructor; [intros [|? u] ? ? ? ? E; discriminate E|intros ? ? []]).
  assert (G : gather (all_facts p) = lift m /\ Fine m).
  { unfold TRMach.play in P. assert (O : forall m', runs_on empty_store (no_puts p) = Some m' -> InOrder (m_sent m')) by (intros m' P'; rewrite P in P'; injection P' as <-; rewrite (ho_sent _ _ _ H); exact (fwds_order _ _ _ X)).
    pose proof (run_same _ _ Fe O) as Q. rewrite P in Q. cbn [option_map] in Q. split.
    - rewrite <- gather_unplaced, <- no_puts_facts. unfold gather. change no_facts with (lift empty_store). symmetry. exact (goes_gathers _ _ _ Q).
    - constructor; [exact (O _ P)|]. intros j sp J. rewrite (ho_took _ _ _ H) in J. rewrite (ho_sent _ _ _ H), sents_spans. destruct (lv_q _ _ (same_places _ _ _ X)) as (z & ->). rewrite map_app. apply in_or_app. left. exact (in_map snd _ _ J). }
  destruct G as [-> Fm]. rewrite (lift_owner _ _ Fm). exact (belongs_is _ _ _ X _ _ _ _ H I).
Qed.
Section Joined.
Variables (jobs : list job) (e : exe) (h : hist).
Hypothesis W : Walk jobs (fst e) (snd e).
Hypothesis H : TRJointHcc.Realizes jobs e h.
(** The origin of this domain answers in order as well. *)
Theorem run_hop : HopLinked h.
Proof.
  destruct e as [p s]. cbn [fst snd] in *. destruct H as (r & [A F Xr El Cv]). cbn [fst snd] in *. exists r. split; [exact (actual_account _ _ A)|]. intros c k (y & x & i & N & O & Si & D). apply D.
  destruct (Nat.eq_dec c 0) as [->|C]; [|rewrite (El _ C) in N; destruct k; discriminate N].
  pose proof (desk_run _ _ (walk_at _ _ _ W)) as Rn. pose proof (run_reach _ _ _ _ Rn) as X. pose proof (run_asked _ _ _ _ Rn) as Ak. destruct (exec_facts _ _ _ X) as [Fa _]. pose proof (follows_log _ _ _ _ F) as Lg. rewrite Lg in O, Si.
  destruct (x_core (k_x s)) as [yc yg yo] eqn:Ec. cbn [y_g y_o] in *. destruct (reads_got _ _ _ _ _ Xr) as (Eg & _).
  assert (G : nth_error (c_got (g_up yg)) k = Some (rd_owner y, rd_rsp y)) by (rewrite <- Eg, nth_error_map, N; reflexivity).
  destruct (got_same _ _ _ X Ak _ _ _ G) as (Ek & _). rewrite Ek in Si.
  apply (walk_owner _ _ _ _ _ W) in O; [|rewrite (proj1 (fa_gots _ _ Fa)); apply in_seq; split; [lia|]; cbn; apply nth_error_Some; cbn [y_g]; now rewrite G].
  apply (pairs_num _ _ Fa) in O. rewrite (ids_walk _ _ _ W) in Si. congruence.
Qed.
Theorem run_two : Sync2 h <-> Sync h /\ OnceGiven h.
Proof.
  assert (Rl : Real h) by (destruct H as (r & J); exists r; exact (jn_actual _ _ _ _ _ J)). destruct (run_parts _ _ _ W H) as (_ & T & _). apply transformation_split in T as (K & _). pose proof (sync_two _ Rl) as Z. pose proof run_hop. tauto.
Qed.
(** Refused exactly if step was lost, by the facts. *)
Theorem run_facts r : Joined jobs (fst e) (snd e) h r -> (Sync2 h <-> ~ OutOfStep h r).
Proof.
  intros J. pose proof (jn_follows _ _ _ _ _ J) as F. apply step_exactly; [exact (jn_actual _ _ _ _ _ J)|exact (real_shown _ _ _ _ W F)|]. rewrite (follows_log _ _ _ _ F). exact (walk_unplaced _ _ _ W).
Qed.
End Joined.
