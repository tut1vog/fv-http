(** * FS-S10-B: SD 2.2, candidate for HTTP/1.1: a desync, none, or not
      settled (FS24)

    That no desync is found is not that there is none to come.  The verdict
    is not made three-valued: the proposition of a desync stays
    ([FSCandSide.Desync22]), and beside it is said which ends are not in
    force yet.

    - [In_force]: the end of a response is in force: it is all written, or
      the server has shut, and it is known what that makes of it;
    - [Unsettled]: the client has ended a response exactly where the server
      has stopped so far, more of it was made, and its end is not in force;
    - [Viol], [Pending], [Safe].  [state_apart], [state_some]: no two of
      them, and it cannot be that none;
    - [safe_is]: [Safe] is the core together with nothing unsettled.  So
      the core alone is not to be reported as safe;
    - [settled_shut]: the condition under which nothing is unsettled: the
      server has shut, and what each response stands for was asked;
      [settled_full]: or every response is written to its end;
    - [grows_viol], [cut_viol]: what is unsettled is a desync with one more
      octet, and at the shut if the response was given up;
      [whole_settles]: and is settled at the shut if it was whole;
      [force_stays]: an end in force stays so;
    - [withdrawn_is]: a verdict of SD 2.1 that is withdrawn is [Pending], or
      the response was whole for its request.  Never is it called safe for
      want of a decision;
    - [old_safe_open]: what SD 2.1 called safe is unsettled only at a
      response that does not end itself.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TRBook TRSafe TRSettled TRHop TRCommon TRDesync TRSpots TRRelay TRLinks TRMade1 FSEnd FSEnd21 FSCand FSCandSide.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition In_force (t : list xev) (g : HFXRun.rinst) : Prop := stop g <= wrote_ t \/ In XsShut t /\ (~ Framed g \/ Is_whole by_request t g \/ Is_cut by_request t g).
Definition Ended_here (t : list xev) (g : HFXRun.rinst) : Prop := exists l s i f s', In (g, l, s) (gives_ t) /\ In (i, ri_at g, wrote_ t, f, s') (files_ t) /\ ri_at g < wrote_ t < stop g.
Definition Unsettled (t : list xev) : Prop := exists g, Ended_here t g /\ ~ In_force t g.

Lemma ended_edge t g : Ended_here t g -> Framed g -> Edge t.
Proof. intros (l & s & i & f & s' & I & K & L) Fr. exists g, l, s, i, f, s'. auto. Qed.
Lemma edge_ended t : Edge t -> exists g, Ended_here t g /\ Framed g.
Proof. intros (g & l & s & i & f & s' & I & Fr & K & L). exists g. split; [exists l, s, i, f, s'; auto|exact Fr]. Qed.
(** What it takes for every end to be in force. *)
Theorem settled_full t : (forall g, In g (gens t) -> stop g <= wrote_ t) -> ~ Unsettled t.
Proof. intros H (g & (l & s & i & f & s' & I & _) & N). apply N. left. exact (H g (gives_in _ _ _ _ I)). Qed.
Theorem settled_shut t : In XsShut t -> (forall g, Ended_here t g -> exists y, nth_error (begun t) (ri_group g) = Some y) -> ~ Unsettled t.
Proof.
  intros Sh Q (g & E & N). destruct (Q g E) as (y & Y). apply N. right. split; [exact Sh|]. right. right. exists y. split; [exact Y|]. intros V. apply N. right. split; [exact Sh|]. right. left. exists y. auto.
Qed.

Section One.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Local Abbreviation Desync22 := (Desync22 r cc sc).
Local Abbreviation Core22 := (Core22 r cc sc).
Local Abbreviation Old t := (Desync_on (pledge1 r cc sc t)).
Definition Viol (t : list rev1) : Prop := Desync22 t.
Definition Pending (t : list rev1) : Prop := ~ Viol t /\ Unsettled (conn t).
Definition Safe (t : list rev1) : Prop := ~ Viol t /\ ~ Unsettled (conn t).
Theorem state_apart t : ~ (Viol t /\ Pending t) /\ ~ (Viol t /\ Safe t) /\ ~ (Pending t /\ Safe t).
Proof. unfold Pending, Safe. tauto. Qed.
Theorem state_some t : ~ ~ (Viol t \/ Pending t \/ Safe t).
Proof. unfold Pending, Safe. tauto. Qed.
Theorem safe_is t b : RRun r cc sc t b -> (Safe t <-> Core22 t /\ ~ Unsettled (conn t)).
Proof. intros R. unfold Safe, Viol. rewrite (exact22 r cc sc So _ _ R). reflexivity. Qed.

(** ** An end in force stays *)
Theorem force_stays t t' b g : QARead.Run r cc sc (t ++ t') b -> In_force t g -> In_force (t ++ t') g.
Proof.
  intros R [L|[Sh H]]; [left; pose proof (wrote_more t t'); lia|right]. split; [apply in_or_app; now left|]. pose proof (shut_still _ _ _ _ _ _ R Sh) as W. destruct (judge_same _ _ g W) as [J1 J2]. tauto.
Qed.
(** ** What becomes of what is unsettled *)
Lemma deed_viol t : Desync (cand_deeds r cc sc (conn t)) -> Viol t.
Proof. intros D. apply desync22_is. now left. Qed.
Lemma read_there c i a z f s : In (i, a, z, f, s) (files_ c) -> a < z -> cand_deeds r cc sc c (Got false a z true).
Proof. intros J L. apply F_rest; [reflexivity|]. left. apply TRShape.Q_deed; [reflexivity|]. exact (H_read c i a z f s J L). Qed.
Theorem grows_viol t t' : Unsettled (conn t) -> wrote_ (conn t) < wrote_ (conn (t ++ t')) -> Viol (t ++ t').
Proof.
  intros (g & (l & s & i & f & s' & I & K & L) & _) G. apply deed_viol. rewrite conn_app in *. left.
  apply (DM_short _ false (ri_at g) (Nat.min (stop g) (wrote_ (conn t ++ conn t'))) Open_ (wrote_ (conn t))); [apply (F_sent _ _ _ g l s); now apply in_flat|apply (read_there _ i _ _ f s'); [now apply in_flat|lia]|lia].
Qed.
Theorem cut_viol t t' b' g : RRun r cc sc (t ++ t') b' -> Ended_here (conn t) g -> Framed g -> In XsShut (conn (t ++ t')) -> Is_cut by_request (conn (t ++ t')) g -> Viol (t ++ t').
Proof.
  intros R (l & s & i & f & s' & I & K & L) Fr Sh V. rewrite conn_app in *. pose proof (wrote_more (conn t) (conn t')) as Mo.
  destruct (Nat.lt_ge_cases (wrote_ (conn t)) (wrote_ (conn t ++ conn t'))) as [G|G].
  - apply deed_viol. rewrite conn_app. left. apply (DM_short _ false (ri_at g) (Nat.min (stop g) (wrote_ (conn t ++ conn t'))) Open_ (wrote_ (conn t))); [apply (F_sent _ _ _ g l s); now apply in_flat|apply (read_there _ i _ _ f s'); [now apply in_flat|lia]|lia].
  - assert (E : wrote_ (conn t ++ conn t') = wrote_ (conn t)) by lia. apply deed_viol. rewrite conn_app. left. apply (DM_cut _ false (ri_at g) (wrote_ (conn t ++ conn t')) (wrote_ (conn t))); [|apply (read_there _ i _ _ f s'); [now apply in_flat|lia]|lia].
    refine (F_cut _ _ _ g l s _ Fr Sh _ V); [now apply in_flat|lia].
Qed.
Theorem whole_settles t g : In XsShut (conn t) -> Is_whole by_request (conn t) g -> In_force (conn t) g.
Proof. intros Sh V. right. auto. Qed.
(** An end in force that the client agrees with is no desync by itself: it
    is one just where the server gave the response up. *)
Theorem ended_force t b g : RRun r cc sc t b -> Ended_here (conn t) g -> Framed g -> In_force (conn t) g -> ~ Viol t -> In XsShut (conn t) /\ Is_whole by_request (conn t) g.
Proof.
  intros R E Fr [L|[Sh [N|[V|V]]]] Nv; [destruct E as (? & ? & ? & ? & ? & _ & _ & L'); lia|now destruct N|now split|].
  destruct Nv. rewrite <- (app_nil_r t) in R |- *. apply (cut_viol _ _ _ g R); rewrite ?app_nil_r; assumption.
Qed.

(** ** Against SD 2.1 *)
Theorem withdrawn_is t b : RRun r cc sc t b -> Old t -> ~ Viol t ->
  exists g, Ended_here (conn t) g /\ Framed g /\ ~ ~ (Pending t \/ In XsShut (conn t) /\ Is_whole by_request (conn t) g).
Proof.
  intros R O N. apply (old_new _ _ _ So _ _ R) in O as [D|D]; [now destruct N|]. apply edge_ended in D as (g & E & Fr). exists g. split; [exact E|]. split; [exact Fr|]. intros X.
  assert (U : ~ In_force (conn t) g) by (intros F; apply X; right; exact (ended_force _ _ _ R E Fr F N)). apply X. left. split; [exact N|]. exists g. auto.
Qed.
Theorem old_safe_open t b : RRun r cc sc t b -> ~ Old t -> ~ Viol t /\ forall g, Ended_here (conn t) g -> ~ Framed g.
Proof.
  intros R N. destruct (safe22 _ _ _ So _ _ R N) as [V Ed]. split; [exact V|]. intros g E Fr. exact (Ed (ended_edge _ _ E Fr)).
Qed.
Theorem old_safe t b : RRun r cc sc t b -> ~ Old t -> (forall g, In g (gens (conn t)) -> Framed g \/ In XsShut (conn t)) -> Safe t.
Proof.
  intros R N H. destruct (old_safe_open _ _ R N) as [V O]. split; [exact V|]. intros (g & E & F). pose proof (O _ E) as Nf. destruct E as (l & s & i & f & s' & I & _). destruct (H g (gives_in _ _ _ _ I)) as [Fr|Sh]; [now apply Nf|]. apply F. right. auto.
Qed.
End One.
