(** * MT47, MT49 (file MTHttpCrit): an execution layer under H1 and an independent HTTP criterion

    MT47.  In [MTHttp.H1] the trace type is the observation ([obsI] is
    the identity), so information kept from execution to observation is
    trivial there.  MT-III-A needs an execution layer below it, without
    changing [H1]:
    - [HRun c]: a run of the component, its history of steps (states,
      internal and visible events) and its final state;
    - [HReachR c]: the runs from an initial state through [hstepE];
    - [hbeta c]: the port trace of a run ([proj] by the label), and
      [hobs_of c] its H1 alone observation ([map PR]).
    [hbeta_img]: the observations of reachable runs are exactly the port
    traces [MTHttpCompose.AloneTr c]; [hobs_img]: and their [map PR] are
    exactly the H1 alone observations.  The projection forgets states and
    internal events.

    MT49, an independent baseline.  [CommitOK Rq h b]: every request the
    back end has committed corresponds, in order, under a relation [Rq]
    between requests and forwarded writes, to a prefix of the writes it
    received in the run ([writes h]): the back end takes no request that
    was not written, and keeps their order.  It reads the execution (the
    final state's [b_got], the history's received writes); it mentions no
    SD, DA, PES or P3 definition ([scripts/mt-indep.py]).  [Rq] is a
    parameter fixed with the criterion.

    - [buf_commit_sufficient]: for the buffered back end [MTHttpBuf.bufC]
      and every reader, [CommitOK] is observationally sufficient for the
      port observation ([MTSufficiency.ObsSufficient]): on reachable runs
      it equals [CommitObs] of the port trace.  The witness reads the last
      [BRead] and the [BRecv] events ([buf_got_last]).  What the
      observation must contain: the forwarded writes ([BRecv]) and the
      committed list carried by [BRead].
    - [hidden_insufficient]: a criterion on internal state is not
      sufficient in general: [MTHttp.cmv true] reaches state 0 and state
      1 with the same empty observation.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd ReqFwdSp INVCore INVEvent PCCore PCComp
  PSRealize MTSufficiency MTPortTrace MTHttp MTHttpCompose MTHttpBuf.
Import ListNotations.

(** ** MT47: runs and their port projection *)
Definition HRun (c : HComp) : Type := (list (tr (hs c) (he c)) * hs c)%type.
Definition HReachR (c : HComp) (x : HRun c) : Prop := HReach (hs c) (he c) (hinit c) (hstepE c) (fst x) (snd x).
Definition hbeta (c : HComp) (x : HRun c) : list bev := proj bev (hlab c) (evs (fst x)).
Definition hobs_of (c : HComp) (x : HRun c) : hobs := map PR (hbeta c x).

Theorem hbeta_img c t0 : Img (HReachR c) (hbeta c) t0 <-> AloneTr c t0.
Proof.
  split.
  - intros ((h & s) & R & E). exists h, s. split; [exact R|exact E].
  - intros (h & s & R & E). exists (h, s). split; [exact R|exact E].
Qed.

Theorem hobs_img c t : Img (HReachR c) (hobs_of c) t <-> ctrace c CAlone t.
Proof.
  split.
  - intros (x & R & <-). exists (hbeta c x). split; [|reflexivity]. apply hbeta_img. exists x. auto.
  - intros (t0 & F & ->). apply hbeta_img in F as (x & R & E). exists x. split; [exact R|unfold hobs_of; rewrite E; reflexivity].
Qed.

(** ** MT49: commit integrity *)
Definition recv_of (e : bev) : list qwrite := match e with BRecv w => [w] | _ => [] end.
Definition recvs (l : list bev) : list qwrite := flat_map recv_of l.
Definition got_step (g : list request) (e : bev) : list request := match e with BRead g' _ => g' | _ => g end.
Definition last_got (l : list bev) : list request := fold_left got_step l [].

Definition GotPrefix (Rq : request -> qwrite -> Prop) (got : list request) (ws : list qwrite) : Prop :=
  exists ws1 ws2, ws = ws1 ++ ws2 /\ Forall2 Rq got ws1.

Section Commit.
  Variables (Rq : request -> qwrite -> Prop) (mr : rdr).

  Definition writes (h : list (tr bst bev)) : list qwrite := recvs (evs h).

  (** The execution-level criterion. *)
  Definition CommitOK (x : HRun (bufC mr)) : Prop := GotPrefix Rq (b_got (snd x)) (writes (fst x)).

  (** Its observation-level form. *)
  Definition CommitObs (o : list bev) : Prop := GotPrefix Rq (last_got o) (recvs o).

  Lemma last_got_snoc l e : last_got (l ++ [e]) = got_step (last_got l) e.
  Proof. unfold last_got. rewrite fold_left_app. reflexivity. Qed.

  Lemma buf_got_last h b : HReach bst bev (fun b => b = binit) (hstepE (bufC mr)) h b -> b_got b = last_got (evs h).
  Proof.
    induction 1 as [b Ib|h b e b' R IH (St & _)].
    - subst b. reflexivity.
    - rewrite evs_app. change (evs [(b, e, b')]) with [e]. rewrite last_got_snoc, <- IH.
      destruct St; reflexivity.
  Qed.

  Lemma hbeta_buf (x : HRun (bufC mr)) : hbeta (bufC mr) x = evs (fst x).
  Proof. unfold hbeta. cbn [hlab bufC]. apply proj_some. Qed.

  Theorem buf_commit_sufficient :
    ObsSufficient (HRun (bufC mr)) (list bev) (HReachR (bufC mr)) (hbeta (bufC mr)) CommitOK.
  Proof.
    exists CommitObs. intros [h b] R. unfold CommitOK, CommitObs, writes. rewrite hbeta_buf. cbn [fst snd].
    rewrite (buf_got_last h b R). reflexivity.
  Qed.

  (** The same criterion read on the H1 alone observation. *)
  Theorem buf_commit_hobs :
    ObsSufficient (HRun (bufC mr)) hobs (HReachR (bufC mr)) (hobs_of (bufC mr)) CommitOK.
  Proof.
    apply (factor_sufficient _ hobs (list bev) (HReachR (bufC mr)) (hobs_of (bufC mr)) (hbeta (bufC mr)) CommitOK
      (fun o => flat_map (fun x => match x with PR v => [v] | _ => [] end) o)).
    - intros x _. unfold hobs_of. induction (hbeta (bufC mr) x) as [|v l IH]; [reflexivity|cbn; rewrite <- IH; reflexivity].
    - exact buf_commit_sufficient.
  Qed.
End Commit.

(** ** A criterion on hidden state is not sufficient *)
Theorem hidden_insufficient :
  ~ ObsSufficient (HRun (cmv true)) (list bev) (HReachR (cmv true)) (hbeta (cmv true)) (fun x => snd x = 0).
Proof.
  apply obs_insufficient. exists ([], 0), ([(0, false, 1)], 1).
  split; [apply HInit; reflexivity|split].
  - apply (HNext _ _ _ _ [] 0 false 1); [apply HInit; reflexivity|split; [right; repeat split|exact Logic.I]].
  - split; [reflexivity|split; [reflexivity|discriminate]].
Qed.

(** ** Both verdicts are reached *)
Definition q0 : request := mkRequest [] [] (1, 1) [] [] [].
Definition mr0 : rdr := fun _ => MAcc q0 [] false.

Theorem commit_nonvacuous Rq mr :
  (exists x, HReachR (bufC mr) x /\ CommitOK Rq mr x) /\
  (exists y, HReachR (bufC mr0) y /\ ~ CommitOK Rq mr0 y).
Proof.
  split.
  - exists ([], binit). split; [apply HInit; reflexivity|]. exists [], []. split; [reflexivity|constructor].
  - set (b1 := BS [] 0 [] [q0] false).
    exists ([(binit, BRead [q0] false, b1)], b1). split.
    + apply (HNext _ _ _ _ [] binit (BRead [q0] false) b1); [apply HInit; reflexivity|split; [|exact Logic.I]].
      exact (BBAcc mr0 binit q0 [] false eq_refl eq_refl).
    + intros (ws1 & ws2 & E & F). cbn in E. destruct ws1; [inversion F|discriminate E].
Qed.

(** ** MT50: what remains for an SD on this observation

    For any SD map [alpha] from port observations and any SD predicate,
    correctness against [CommitOK] on reachable runs is exactly
    [SDMatches CommitObs]: stage 1 is discharged once and for all by
    [buf_commit_sufficient]; what is left is a statement about
    observations only, on the reachable image (the port traces of the
    component). *)
Theorem buf_sd_reduces Rq mr (A : Type) (alpha : list bev -> A) (SDsafe : A -> Prop) :
  SDCorrect (HRun (bufC mr)) (list bev) A (HReachR (bufC mr)) (hbeta (bufC mr)) (CommitOK Rq mr) alpha SDsafe <->
  SDMatches (HRun (bufC mr)) (list bev) A (HReachR (bufC mr)) (hbeta (bufC mr)) alpha SDsafe (CommitObs Rq).
Proof.
  assert (W : forall x, HReachR (bufC mr) x -> (CommitOK Rq mr x <-> CommitObs Rq (hbeta (bufC mr) x))).
  { intros [h b] R. unfold CommitOK, CommitObs, writes. rewrite hbeta_buf. cbn [fst snd].
    rewrite (buf_got_last mr h b R). reflexivity. }
  rewrite sd_correct_iff. split.
  - intros (QO & H1 & H3) o Io. rewrite <- (H3 o Io). exact (witness_unique _ _ _ _ _ (CommitObs Rq) QO W H1 o Io).
  - intros H. exists (CommitObs Rq). split; [exact W|exact H].
Qed.
