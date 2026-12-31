(** * DELTA112, DELTA113: nginx + nginx, whatever the client sends

    [NgxReal.nginx_real] and [ChunkPass.body_agree] are about [BodyDomain],
    which asked of the client that a strict sender could have written what is
    passed on.  By [WidePass.wide_domain] nothing is asked of the client's
    octets but that the content of a body in chunks can be counted in an
    [off_t].

    - [same_ends] (DELTA112): each request that the origin took whole is
      the one of the same number that the proxy wrote, from its first octet to
      its last;
    - [any_client_safe] (DELTA113): one upstream connection has no desync of
      SD 2.1, on the records of the two models themselves, and each octet of a
      response that the proxy uses for request [n] is of the response that the
      origin gave to request [n].

    What is asked of the configuration: the Host that the proxy writes is not
    empty and can stand in a field line.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Pair TRCommon.
From FvHttp Require TRDesync TRRelay TRLinkReal.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMNgxProxy Require NgxProxy NgxProxyChunk.
From DMNginx Require NgxSide NgxChunk.
From DMJoint Require Import NgxReadsAs ReqMade ReqAgree RespAgree ChunkPass BodyPair WidePass.
From DMJoint Require PairRun LooseRun.
From DMAttr Require Import ConnBook ConnUnits ConnRun ConnSide ConnSafe ConnReal ConnDuty.
From IVConn Require Import NgxView NgxBook NgxReal.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Module D := DMNginx.NgxSide.
Module X := DMNgxProxy.NgxProxy.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Joined := (jo_run (NgxProxyChunk.nginx_proxy_body cd1 (zs hostv)) (NgxChunk.nginx_body cd2) Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ho : HostOk hostv) (Ex : Expecting cd2).
(** DELTA112 *)
Theorem same_ends j : Joined j -> ChunkSized (jo_px j) -> forall n l, nth_error (D.s_lives (jo_or j)) n = Some l -> D.whole (D.l_end l) ->
  exists a, nth_error (asked (jo_px j)) n = Some a /\ SameRequest cd2 hostv (jo_px j) n l a.
Proof. intros J C. destruct (proj2 (wide_domain cd1 cd2 hostv Cl B Ct1 Ho j) (conj J C)) as (_ & Se). exact (body_agree cd1 cd2 hostv Cl B Ct1 Ct2 Nh j J Se). Qed.
(** DELTA113 *)
Theorem any_client_safe j : Joined j -> ChunkSized (jo_px j) ->
  (exists t g, crun turned made_once t /\ shows t g /\ shown cd1 cd2 hostv j g /\
    TRLinkReal.Same_side (nginx_side cd1 cd2 hostv j g) (conn_side (px t) (sc t)) /\ ~ TRRelay.Desync_on (nginx_side cd1 cd2 hostv j g)) /\
  forall m n, nx_takes cd1 cd2 hostv j tt m n -> exists e, nth_error (D.s_resp (jo_or j)) n = Some e /\ D.e_no e = n.
Proof.
  intros J C. pose proof (proj2 (wide_domain cd1 cd2 hostv Cl B Ct1 Ho j) (conj J C)) as Do. split; [exact (nginx_real cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j Do)|].
  intros m n T. destruct (nginx_source cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j m n Do T) as (e & a & q & r & E & _ & N & _). exists e. auto.
Qed.
End PAIR.

(** Such an execution, with a request that no strict sender writes. *)
Theorem loose_client_safe : exists j, jo_run (NgxProxyChunk.nginx_proxy_body NgxNormal.cdw (zs PairRun.hostb)) (NgxChunk.nginx_body NgxNormal.cdw) LooseRun.lonce [] j /\
  jo_client j = D.zoct LooseRun.creq /\ (forall a c, ~ HFOctets.ReqOctets strict (jo_client j) a c) /\ length (D.s_lives (jo_or j)) = 1 /\
  exists g, ~ TRRelay.Desync_on (nginx_side NgxNormal.cdw NgxNormal.cdw PairRun.hostb j g).
Proof.
  destruct LooseRun.loose_run as (j & R & C & _ & Ej & _ & l & El & _). exists j. split; [exact R|]. split; [exact Ej|]. split; [rewrite Ej; exact (proj1 LooseRun.not_strict)|]. split; [rewrite El; reflexivity|].
  destruct (any_client_safe NgxNormal.cdw NgxNormal.cdw PairRun.hostb LooseRun.lonce [] PairRun.cdw_contracts PairRun.cdw_contracts ltac:(discriminate) ltac:(apply NgxPassed.passed_b_ok; vm_compute; reflexivity) ltac:(intros c []) j R C) as ((t & g & _ & _ & _ & _ & N) & _). exists g. exact N.
Qed.
