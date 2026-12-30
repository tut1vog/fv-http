(** * DELTA39: the two exchanges of [PairTwo], in the words of SD 2.0

    One history: a HEAD, and then a POST with a body, on one connection from
    the client and one to the origin.  The response to the first has no octet
    after its head, though it says a length of 5.

    - [two_told]: both exchanges are there, link by link, with their places on
      the four lines.  The second begins where the first ends, on the request
      line and on both response lines, and the numbers that the exchanges have
      are not the same on the two connections;
    - [two_units]: and which octet of the origin's responses is for which.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia String.
From FvHttp Require Import Bytes.
From FvHttp Require TRCommon TRDesync.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy.
From DMJoint Require RoleRun ReqAgree RespAgree ReuseAgree PassOn.
From DMJoint Require Import PairRun PairTwo PairFacts PairCause PairStop PairSD.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation PX := (NgxProxy.nginx_proxy cdp (ReqLineStep.zs hostb)).
Local Abbreviation ORG := (RP.sized_origin cdr).
Local Abbreviation Dom := (RU.Domain cdp cdr hostb twice []).
Local Abbreviation History := (jo_hist PX ORG twice []).
Local Abbreviation jsays := (jsays cdp cdr hostb).
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation answering := (Line (Up 0) ToClient).
Local Abbreviation to_client := (Line Down ToClient).
Definition u1 : nat := Eval vm_compute in List.length up1.
Definition u2 : nat := Eval vm_compute in List.length up2.

Lemma two_history : exists h M, History h M /\ Dom (h M) /\ Both (h M).
Proof.
  destruct two_fit as (j1 & j2 & j3 & _ & _ & B3 & _ & _ & (_ & _ & D3) & _). destruct (run_hist _ _ _ _ _ (proj1 D3)) as (h & M & H & <-). exists h, M. auto.
Qed.
(** The origin has read both requests whole. *)
Lemma both_read (j : joint PX ORG) m : Both j -> m < 2 -> exists a z, jsays j (Got asking m a z Complete true).
Proof.
  intros A L. assert (E : exists l, nth_error (s_lives (jo_or j)) m = Some l).
  { pose proof (Forall2_length (proj2 (bo_methods _ A))) as Q. cbn in Q. destruct (nth_error (s_lives (jo_or j)) m) as [l|] eqn:E; [eauto|]. apply nth_error_None in E. lia. }
  destruct E as (l & E). do 2 eexists. unfold jsays. cbn [says got]. unfold req_at. rewrite E. reflexivity.
Qed.
Theorem two_told : exists h M, History h M /\ Dom (h M) /\ Both (h M) /\ exists q1 q2,
  Told (Facts_D cdp cdr hostb h M) (Deeds_D cdp cdr hostb h M) 0 0 q1 0 u1 0 n1 0 n1 /\
  Told (Facts_D cdp cdr hostb h M) (Deeds_D cdp cdr hostb h M) 1 1 q2 u1 (u1 + u2) n1 (n1 + n2) n1 (n1 + n2).
Proof.
  destruct two_history as (h & M & H & D & A). exists h, M. do 3 (split; [assumption|]). assert (Nh : hostb <> []) by discriminate.
  pose proof (exchange_told cdp cdr hostb twice [] cdp_contracts cdr_contracts Nh cdr_expecting h M) as T. pose proof (whole_was_written cdp cdr hostb twice [] cdp_contracts cdr_contracts Nh cdr_expecting (h M)) as W.
  pose proof (both_read _ 0 A ltac:(lia)) as (a & z & G1). pose proof (both_read _ 1 A ltac:(lia)) as (a' & z' & G2). pose proof (proj1 (W ToServer _ _ _ _ D G1)) as P1. pose proof (proj1 (W ToServer _ _ _ _ D G2)) as P2.
  unfold jsays in P1, P2. cbn [says put] in P1, P2. unfold on_conn, att_at in P1, P2. rewrite (proj1 (bo_conn _ A)) in P1, P2. vm_compute in P1, P2. injection P1 as <- <-. injection P2 as <- <-.
  assert (T1 : exists n qc, jsays (h M) (Behalf 0 0 n) /\ jsays (h M) (Answer Down 0 n) /\ Told (Facts_D cdp cdr hostb h M) (Deeds_D cdp cdr hostb h M) 0 n qc 0 u1 0 n1 0 n1).
  { apply (T 0 0 0 u1 0 n1 0 n1 D); [vm_compute; lia|vm_compute; lia|vm_compute; lia| |exact G1| | |]; unfold jsays; cbn [says got put wrote]; unfold on_conn, rd_at, resp_at; rewrite ?(proj1 (bo_conn _ A)), ?(bo_src _ A), ?(proj1 (bo_down _ A)), ?(proj2 (bo_down _ A)); [cbn; auto|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; lia]. }
  assert (T2 : exists n qc, jsays (h M) (Behalf 0 1 n) /\ jsays (h M) (Answer Down 1 n) /\ Told (Facts_D cdp cdr hostb h M) (Deeds_D cdp cdr hostb h M) 1 n qc u1 (u1 + u2) n1 (n1 + n2) n1 (n1 + n2)).
  { apply (T 1 1 u1 (u1 + u2) n1 (n1 + n2) n1 (n1 + n2) D); [vm_compute; lia|vm_compute; lia|vm_compute; lia| |exact G2| | |]; unfold jsays; cbn [says got put wrote]; unfold on_conn, rd_at, resp_at; rewrite ?(proj1 (bo_conn _ A)), ?(bo_src _ A), ?(proj1 (bo_down _ A)), ?(proj2 (bo_down _ A)); [cbn; auto|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; lia]. }
  destruct T1 as (x1 & q1 & B1 & _ & T1). destruct T2 as (x2 & q2 & B2 & _ & T2). unfold jsays in B1, B2. cbn [says] in B1, B2. unfold sent_for, on_conn in B1, B2. rewrite (proj1 (bo_conn _ A)) in B1, B2. cbn in B1, B2. injection B1 as <-. injection B2 as <-. exists q1, q2. auto.
Qed.
(** Each octet that the proxy took from the origin is for one exchange. *)
Theorem two_units : exists h M, History h M /\ Both (h M) /\ forall p, (p < n1 -> Units_D cdp cdr hostb h M answering p (xid (Up 0) 0)) /\ (n1 <= p < n1 + n2 -> Units_D cdp cdr hostb h M answering p (xid (Up 0) 1)).
Proof.
  destruct two_history as (h & M & H & D & A). exists h, M. do 2 (split; [assumption|]). intros p. split; intros L; exists M, (Up 0).
  - exists 0, 0, 0, n1, Complete, true. split; [reflexivity|]. split; [|split; [|split; [lia|reflexivity]]]; (split; [apply le_n|]); unfold jsays; cbn [says got took_for]; unfold on_conn, rd_at; rewrite (proj1 (bo_conn _ A)); vm_compute; reflexivity.
  - exists 1, 1, n1, (n1 + n2), Complete, true. split; [reflexivity|]. split; [|split; [|split; [lia|reflexivity]]]; (split; [apply le_n|]); unfold jsays; cbn [says got took_for]; unfold on_conn, rd_at; rewrite (proj1 (bo_conn _ A)); vm_compute; reflexivity.
Qed.
