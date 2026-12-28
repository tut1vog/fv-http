(** * QA-I, QA06 (file QASync): which conditions of [TRWhen.Sync2] an
      execution settles

    [Settled_ R P]: any two histories that an execution is realized by
    agree on [P].  On the executions of two hops of [TRJointRun], with a
    gateway that may choose wrongly:

    - [six_settled]: six of the seven conditions are settled;
    - [five_free]: five of them, all but [Attribution], hold in every such
      history, so this domain does not put them to the test;
    - [attribution_is]: [Attribution] is a fact of the execution, that the
      gateway's choices are in order ([TRMach.OK]).

    The seventh, [TRWhen.OnceGiven], is the subject of QA-F02, which is
    answered in the line SD-TR and not repeated here.  [settled_sync2]
    says what that leaves: the verdict of [Sync2] is settled exactly if
    [OnceGiven] is, wherever [Sync] holds. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFAssoc HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst XOneView XTwo RefH2Watch RefH2Run RTSys RTObs RTAbort RTAbortObs RTSettled RTGen RTHops RTProxy TREnd TRRep TRConv TRMach TRRun TREarly TRGround TRConsume TRBound TRReal TRSettle TRJoint TRJointRun TRHcc TRJointHcc TRSync TRSyncRun TRApart TRWhen TRWhenRun.
Import ListNotations.
Set Default Goal Selector "!".

Definition Settled_ {E : Type} (R : E -> hist -> Prop) (e : E) (P : hist -> Prop) : Prop := forall h h', R e h -> R e h' -> (P h <-> P h').
Definition Level (h : hist) : Prop := forall c, ~ BadSwitch (wire c h).

Section Run.
Variables (jobs : list job) (e : exe).
Hypothesis W : Walk jobs (fst e) (snd e).
Local Abbreviation R := (TRJointHcc.Realizes jobs).
Theorem five_free h : R e h -> Boundary h /\ KindTold h /\ Level h /\ HopLinked h /\ EndGrounded h.
Proof.
  intros H. destruct (run_parts _ _ _ W H) as (B & T & G & _). split; [exact B|]. split; [exact (phase_told _ (proj1 (proj1 (transformation_split h) T)))|]. split; [|split; [exact (run_hop _ _ _ W H)|exact G]].
  intros c. destruct e as [p s]. cbn [fst snd] in *. destruct H as (r & [_ _ X El _]). cbn [fst snd] in *. destruct (Nat.eq_dec c 0) as [->|N]; [exact (no_tunnel _ _ _ W _ X)|]. rewrite (El _ N). intros (t1 & x & t2 & ? & ? & Q & _). destruct t1; discriminate Q.
Qed.
Theorem attribution_is h : R e h -> (Attribution h <-> OK (fst e)).
Proof. intros H. exact (proj2 (proj2 (proj2 (run_parts _ _ _ W H)))). Qed.
Theorem six_settled : Settled_ R e Boundary /\ Settled_ R e Attribution /\ Settled_ R e KindTold /\ Settled_ R e Level /\ Settled_ R e HopLinked /\ Settled_ R e EndGrounded.
Proof.
  assert (C : forall P : hist -> Prop, (forall h, R e h -> P h) -> Settled_ R e P) by (intros P A h h' H H'; split; intros _; auto).
  split; [apply C; intros h H; apply (five_free _ H)|]. split; [intros h h' H H'; rewrite (attribution_is _ H), (attribution_is _ H'); tauto|].
  split; [apply C; intros h H; apply (five_free _ H)|]. split; [apply C; intros h H; apply (five_free _ H)|]. split; apply C; intros h H; apply (five_free _ H).
Qed.
Theorem settled_sync2 : OK (fst e) -> (Settled_ R e Sync2 <-> Settled_ R e OnceGiven).
Proof.
  intros K. assert (Q : forall h, R e h -> (Sync2 h <-> OnceGiven h)) by (intros h H; rewrite (run_two _ _ _ W H), (run_sync _ _ _ W H); tauto).
  split; intros A h h' H H'; specialize (A _ _ H H'); pose proof (Q _ H); pose proof (Q _ H'); tauto.
Qed.
End Run.
