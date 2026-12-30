(** * IV1210, IV1211 (file PairSafe): nginx before nginx has no desync, up to
      the client's connection

    For each history of the composition ([Compose.jo_run] with
    [NgxProxy.nginx_proxy] and [RespAgree.sized_origin]) that ends in the
    domain ([ReuseAgree.Domain]):

    - [pair_core]: the five clauses of the core hold of what the two nginx
      claim ([PairSD.Facts_D]);
    - [pair_backed]: what they did ([PairSD.Deeds_D]) is among it, all eleven
      points;
    - [pair_safe] (IV1210): there is no desync, in the sense of SD 2.0 and
      with the units taken of nothing ([TRUnits.Desync_u]);
    - [pair_seen]: and no fact is left out of it ([PairCover.Shown]).

    None of these has a premise on where a message ends, on which response is
    for which request, on what is seen, or on the core.  The premises are:
    the contracts of the functions of nginx that are not modelled
    ([ReqAgree.Contracts]), a Host for the proxy to send, that nginx asks for
    100 only when the client expects it ([RespAgree.Expecting]), and the
    domain, which is about what the client asks and how much it sends.

    What it is about: the connections to the origin, in both directions, and
    the books of the proxy, from the request of the client as the proxy read
    it to the response as the proxy wrote it.  What it is not about: that the
    client meant the request that the proxy read, or takes the response for
    the request that the proxy gave it to.  Of the client there is no fact
    here ([client_silent]).

    - [two_safe] (IV1211): the theorem has cases.  In the history of DELTA39
      two exchanges go through, on one connection on each side;
    - [two_sharp]: and it is a condition: had the proxy taken one octet of the
      first response for the second request, with all the rest as it was, it
      would be a desync.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide.
From DMNgxProxy Require NgxProxy.
From DMJoint Require PairRun PairTwo PairSDWit.
From DMJoint Require Import NgxCorr ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVPair Require Import PairLined PairInst PairCover.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (NgxProxy.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Local Abbreviation History := (jo_hist (NgxProxy.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Variables (h : nat -> Jt) (M : nat).
Hypotheses (H : History h M) (Do : Dom (h M)).
Local Abbreviation F := (Upto cd1 cd2 hostv h M).

Theorem pair_core : TRCommon.Core (Facts_D cd1 cd2 hostv h M).
Proof. exact (core_lined _ (pair_lined _ _ _ _ _ Ct1 Ct2 Nh Ex h M H Do)). Qed.
Theorem pair_backed : TRTwice.Backed (Facts_D cd1 cd2 hostv h M) (Deeds_D cd1 cd2 hostv h M).
Proof. exact (backed_lined _ (pair_lined _ _ _ _ _ Ct1 Ct2 Nh Ex h M H Do)). Qed.
(** IV1210 *)
Theorem pair_safe : ~ TRUnits.Desync_u (Deeds_D cd1 cd2 hostv h M) (Took_all F) (Unsent_all F).
Proof. exact (no_desync_lined _ (pair_lined _ _ _ _ _ Ct1 Ct2 Nh Ex h M H Do)). Qed.
(** With the units as DELTA has them, which are fewer. *)
Corollary pair_safe_d : ~ TRUnits.Desync_u (Deeds_D cd1 cd2 hostv h M) (Units_D cd1 cd2 hostv h M) (Loose_D cd1 cd2 hostv h M).
Proof. intros X. apply pair_safe. destruct X as [[X|(l & p & n & T & U)]|X]; [left; left; exact X|left; right; exists l, p, n; split; left; assumption|right; exact X]. Qed.
Corollary pair_no_desync : ~ TRDesync.Desync (Deeds_D cd1 cd2 hostv h M).
Proof. intros X. apply pair_safe. apply TRUnits.desync_u_is. left. exact X. Qed.
Theorem pair_seen k f : F k f -> Shown cd1 cd2 hostv h M k f.
Proof. exact (all_shown _ _ _ _ _ Ct1 Ct2 Nh Ex h M H Do k f). Qed.
(** Of the client: no message that it put, none that it got, and no request
    that it asked for.  Step two is for that. *)
Theorem client_silent : (forall a z e, ~ Deeds_D cd1 cd2 hostv h M (TRDesync.Put (Line Down ToServer) a z e)) /\ (forall a z v, ~ Deeds_D cd1 cd2 hostv h M (TRDesync.Got (Line Down ToClient) a z v)) /\
  (forall a n, ~ Deeds_D cd1 cd2 hostv h M (TRDesync.Asked (Line Down ToServer, a) n)) /\ forall p n, ~ Deeds_D cd1 cd2 hostv h M (TRDesync.Used (Line Down ToClient, p) n).
Proof.
  assert (P : forall k i a z g fin, ~ F k (Put (Line Down ToServer) i a z g fin)) by (intros k i a z g fin (_ & Q); discriminate Q). assert (G : forall k i a z g fin, ~ F k (Got (Line Down ToClient) i a z g fin)) by (intros k i a z g fin (_ & Q); discriminate Q).
  split; [|split; [|split]]; intros; intros D; inversion D; subst; match goal with
    | X : Broke _ _ _ _ _ _ _ _ |- _ => exact (P _ _ _ _ _ _ (proj1 X))
    | X : _ (Put _ _ _ _ _ _) |- _ => exact (P _ _ _ _ _ _ X)
    | X : _ (Got _ _ _ _ _ _) |- _ => exact (G _ _ _ _ _ _ X) end.
Qed.
End PAIR.

(** ** The theorem has cases *)
Import PairRun PairTwo PairSDWit.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation answering := (Line (Up 0) ToClient).
Local Abbreviation History := (jo_hist (NgxProxy.nginx_proxy cdp (zs hostb)) (sized_origin cdr) twice []).
Theorem two_safe : exists h M, History h M /\ Domain cdp cdr hostb twice [] (h M) /\ let S := Facts_D cdp cdr hostb h M in let D := Deeds_D cdp cdr hostb h M in
  (exists q1 q2, Told S D 0 0 q1 0 u1 0 n1 0 n1 /\ Told S D 1 1 q2 u1 (u1 + u2) n1 (n1 + n2) n1 (n1 + n2)) /\
  TRCommon.Core S /\ TRTwice.Backed S D /\ ~ TRUnits.Desync_u D (Took_all (Upto cdp cdr hostb h M)) (Unsent_all (Upto cdp cdr hostb h M)).
Proof.
  destruct two_told as (h & M & H & Do & _ & T). assert (Nh : hostb <> []) by discriminate. exists h, M. split; [exact H|]. split; [exact Do|]. split; [exact T|].
  split; [exact (pair_core _ _ _ _ _ cdp_contracts cdr_contracts Nh cdr_expecting h M H Do)|]. split; [exact (pair_backed _ _ _ _ _ cdp_contracts cdr_contracts Nh cdr_expecting h M H Do)|exact (pair_safe _ _ _ _ _ cdp_contracts cdr_contracts Nh cdr_expecting h M H Do)].
Qed.
Theorem two_sharp : exists h M, History h M /\ Domain cdp cdr hostb twice [] (h M) /\ TRDesync.Desync (fun d => Deeds_D cdp cdr hostb h M d \/ d = TRDesync.Used (answering, 0) (xid (Up 0) 1)).
Proof.
  destruct two_told as (h & M & H & Do & _ & q1 & q2 & T1 & _). exists h, M. split; [exact H|]. split; [exact Do|]. right. left.
  exists answering, 0, n1, TRDesync.Over, 0, (asking, 0), (xid (Up 0) 0), (xid (Up 0) 1). split; [left; exact (proj1 (proj2 (to_put _ _ _ _ _ _ _ _ _ _ _ T1)))|]. split; [vm_compute; lia|].
  split; [left; exact (proj1 (proj2 (to_made _ _ _ _ _ _ _ _ _ _ _ T1)))|]. split; [left; exact (proj1 (to_made _ _ _ _ _ _ _ _ _ _ _ T1))|]. split; [right; reflexivity|]. intros Q. apply xid_one in Q as (_ & Q). discriminate Q.
Qed.
