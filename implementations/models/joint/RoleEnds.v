(** * DELTA46: the end of a request, at each role

    One request [i] of the proxy to the origin comes to its end more than
    once, and not at one moment:

    - [ProxySettled]: at the proxy: the request is written, and its response
      has come and was read to its last octet;
    - [OriginRequestCompleted], [OriginRequestAbandoned]
      ([DMNginx.NgxEnds]): at the origin: the request was read to its end, or
      it never will be;
    - [JointTransactionClosed]: at both.

    What follows from what:

    - [settled_open]: [ProxySettled] says of the origin nothing but that it
      has answered.  Either the transaction is closed, or the request is open
      at the origin; and both occur ([EarlyRun.early_answer]);
    - [closed_stays]: a closed transaction stays closed, whatever comes;
    - [next_closes]: when the origin is at a later request, the one before was
      completed.  So if the proxy had settled it, it is closed.  This is where
      the two ends meet: at the origin's next request, not at the proxy's;
    - [reuse_ends]: so at a reuse each request before is settled, and all but
      the last that the origin was given are closed.

    Not said: that an open request is closed at some time.  The origin may
    wait for as long as nothing arrives.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNginx Require Import NgxEnds.
From DMNgxProxy Require NgxProxy.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.

Definition ProxySettled (p : X.pst) (s : D.st) (i : nat) : Prop := Settled p s i.
Definition JointTransactionClosed (p : X.pst) (s : D.st) (i : nat) : Prop := ProxySettled p s i /\ (OriginRequestCompleted s i \/ OriginRequestAbandoned s i).

Theorem settled_open p s i : ProxySettled p s i -> (JointTransactionClosed p s i /\ ~ OriginRequestOpen s i) \/ (~ JointTransactionClosed p s i /\ OriginRequestOpen s i).
Proof. intros P. unfold JointTransactionClosed. destruct (one_end s i) as [H|[H|H]]; tauto. Qed.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Step := (jo_step (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl).
Local Abbreviation later := (ReuseAgree.later cd1 cd2 hostv Cl).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).

Lemma sized_wide s s' : sized_step cd2 s s' -> D.side cd2 s s' \/ exists h b u, D.answer h b u s s'.
Proof. intros [S _|h b m r A _ _ _ _]; eauto 6. Qed.
Theorem ends_stay j j' i : Step j j' -> (OriginRequestCompleted (jo_or j) i -> OriginRequestCompleted (jo_or j') i) /\ (OriginRequestAbandoned (jo_or j) i -> OriginRequestAbandoned (jo_or j') i).
Proof.
  intros S. destruct S; cbn [jo_or]; try tauto. pose proof (NgxRefuse.WBase cd2 (sized_step cd2) _ _ H) as W. split; intros E; [exact (completed_stays _ _ sized_wide _ _ _ W E)|exact (abandoned_stays _ _ sized_wide _ _ _ W E)].
Qed.
Theorem closed_stays j j' i : Step j j' -> JointTransactionClosed (jo_px j) (jo_or j) i -> JointTransactionClosed (jo_px j') (jo_or j') i.
Proof. intros S (P & E). split; [exact (settled_stays _ _ _ _ _ _ _ S P)|]. destruct (ends_stay _ _ i S). tauto. Qed.
Theorem closed_later j j' i : later j j' -> JointTransactionClosed (jo_px j) (jo_or j) i -> JointTransactionClosed (jo_px j') (jo_or j') i.
Proof. induction 1 as [|j1 j2 _ IH S]; [auto|]. intros C. exact (closed_stays _ _ _ S (IH C)). Qed.
Theorem next_closes p s i : ProxySettled p s i -> i < D.now s -> JointTransactionClosed p s i.
Proof. intros P L. split; [exact P|]. left. exact (earlier_completed _ _ L). Qed.
(** Request [m] is on the connection.  Each one before it is settled, and is
    closed once the origin is past it. *)
Theorem reuse_ends j i m : Dom j -> i < m -> m < length (asked (jo_px j)) -> ProxySettled (jo_px j) (jo_or j) i /\ (i < D.now (jo_or j) -> JointTransactionClosed (jo_px j) (jo_or j) i).
Proof. intros Do L Lm. destruct (reuse_settled _ _ _ _ _ Ct1 Ct2 Nh Ex _ _ _ Do L Lm) as (P & _). split; [exact P|]. exact (next_closes _ _ _ P). Qed.
End PAIR.
