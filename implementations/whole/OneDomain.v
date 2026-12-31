(** * DELTA-IV (B4): the executions of the client's proof are among those of
      the connection's

    Two proofs speak of nginx + nginx where both may refuse a request:
    - that of the whole chain ([RefuseTaken.both_registers]), of a history
      with its moments ([FrontRun.front_hist]), a client of RFC 9112, and the
      function models without bodies in chunks;
    - that of the connection between the two ([NgxReal.nginx_real]), of a
      state of [BodyPair.BodyDomain], a client that may send anything, and
      the models with bodies in chunks.

    [BodyAgree.both_is_body] has that a state reached by the first pair is
    reached by the second.  It does not have that the state is in the domain.
    - [last_sent]: it is: what the proxy asked for was read whole, can be
      passed on, and is not in chunks;
    - [body_at]: each moment of such a history is in [BodyDomain];
    - [body_later_at]: and the moments follow one another there.

    Nothing is shown of the other way.  The second domain is defined for more:
    bodies in chunks, and a client that breaks the grammar.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFOctets.
From FvHttp Require Import RRole HFServerRead HFClientRead HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree Refused RefusedReads BothRefuse ChunkPass BodyPair.
From DMJoint Require BodyAgree.
From IVPair Require Import PairLined ClientRun GoodText ClientOwn RefusedFacts RefusedLined RefusedStood JoinLined FrontRun RefusedPassed RefusedWhole PageAfter WideTwin WideLined WidePassed WideWhole.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module X := DMNgxProxy.NgxProxy.
Module W := DMNgxProxy.NgxProxyWide.
Module Y := DMNgxProxy.NgxProxyChunk.
Module NB := DMNginx.NgxChunk.
Local Abbreviation zs := ReqLineStep.zs.

(** ** The proxy, before and after it has refused *)
Lemma rests_asked p p' : W.Rests (X.p_cs p) (X.p_cs p') -> asked p' = asked p.
Proof.
  intros (Ln & Rs). unfold asked. destruct (X.p_cs p) as [|u cs] eqn:E; destruct (X.p_cs p') as [|u' cs'] eqn:E'; try reflexivity; try discriminate Ln.
  destruct (Rs 0 u eq_refl) as (v & Ev & A & _). cbn in Ev. injection Ev as <-. exact A.
Qed.
Lemma after_sent cd hostv p p' : After cd hostv p p' -> Sent hostv p -> Sent hostv p'.
Proof.
  intros Af S a l I E. rewrite (rests_asked _ _ (tw_conns _ _ (af_twin _ _ _ _ Af))) in I. rewrite (tw_lives _ _ (af_twin _ _ _ _ Af)) in E. exact (S a l I E).
Qed.

Section FRONT.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation Ws := (wide_steps cd1 hostv).
Local Abbreviation Os := (refusing_steps cd2).
Local Abbreviation seen := (seen Ws Os).
Local Abbreviation Jb := (joint (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2)).
Variables (h : nat -> seen) (M : nat).
Hypotheses (H : front_hist c Ws Os h M) (Do : BDom cd1 cd2 hostv (h M)).
Local Abbreviation hj := (WidePassed.hj cd1 cd2 hostv h).
Local Abbreviation Hj := (hj_hist c cd1 cd2 hostv h M H).
(** The state at a moment, as one of the wider models. *)
Definition jb (k : nat) : Jb := BodyAgree.both_as cd1 cd2 hostv (hj k).

Lemma last_sent : Sent hostv (jo_px (hj M)).
Proof.
  destruct (beside_dom cd1 cd2 hostv [] hj M Hj (wide_no_nine c cd1 cd2 hostv Ct1 h M H) Do) as (h1 & M1 & at_ & T & D1).
  pose proof (dom1 cd1 cd2 hostv h M h1 M1 at_ T D1 M (le_n M)) as Dm. pose proof (rd_px _ _ _ _ _ _ Dm) as R1. destruct Do as [Rc].
  destruct (bs_px _ _ _ _ _ (be cd1 cd2 hostv [] hj M h1 M1 at_ T M (le_n M))) as [(E & R)|Af].
  - exact (BodyAgree.reach_sent cd1 hostv Ct1 _ R Rc).
  - exact (after_sent _ _ _ _ Af (BodyAgree.reach_sent cd1 hostv Ct1 _ R1 (twin_reach _ _ _ (af_twin _ _ _ _ Af) Rc))).
Qed.
Lemma body_later_at j k : j <= k -> k <= M -> body_later cd1 cd2 hostv Free (jb j) (jb k).
Proof.
  intros L. induction L as [|k L IH]; intros K; [apply BL0|]. eapply BLS; [exact (IH ltac:(lia))|]. exact (BodyAgree.both_step cd1 cd2 hostv Free [] _ _ (hist_run _ _ _ _ _ _ Hj k ltac:(lia)) (hi_step _ _ _ _ Hj k K)).
Qed.
Theorem body_at k : k <= M -> BodyDomain cd1 cd2 hostv Free [] (jb k).
Proof.
  intros K. assert (J : forall n, n <= M -> jo_run (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Free [] (jb n)) by (intros n N; exact (BodyAgree.both_is_body cd1 cd2 hostv Free [] _ (hist_run _ _ _ _ _ _ Hj n N))).
  exact (body_domain_all _ _ _ _ _ _ _ (J k K) (body_later_at k M K (le_n M)) (conj (J M (le_n M)) last_sent)).
Qed.
End FRONT.
