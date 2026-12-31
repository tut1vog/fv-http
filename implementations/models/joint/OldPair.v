(** * DELTA71: the older joint executions are executions of the wider domain

    [ReuseAgree.Domain] is the domain of DELTA-II-B and II-C.  Each of its
    states, steps and histories is one of [BodyPair.BodyDomain]
    ([old_step], [old_hist], and [BodyAgree.old_domain_body]); so what is
    proved there ([BodyFacts], [BodyCause], [BodyStop], [BodyAll], [BodyOctets],
    [BodySD]) holds here.  [PairFacts], [PairCause], [PairStop], [PairAll],
    [PairOctets] and [PairSD] have the statements for the older domain, and are
    proved with [old_by].  No axiom. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import Facts Compose Hist.
From DMJoint Require Import NgxCorr ReqAgree RespAgree ReuseAgree PxReads BodyPair BodyAgree.
From DMJoint Require PartAll.
Local Abbreviation zs := ReqLineStep.zs.
Section OLD.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)).
Local Abbreviation Step := (jo_step (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl).
Local Abbreviation History := (jo_hist (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B).
Local Abbreviation NewP := (NgxProxyChunk.nginx_proxy_body cd1 (zs hostv)).
Local Abbreviation NewO := (NgxChunk.nginx_body cd2).
Lemma old_step (j j' : Jt) : jo_run (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B j -> Step j j' -> jo_step NewP NewO Cl (old_as cd1 cd2 hostv j) (old_as cd1 cd2 hostv j').
Proof. exact (old_step_run cd1 cd2 hostv Cl B j j'). Qed.
Theorem old_hist h M : History h M -> jo_hist NewP NewO Cl B (fun k => old_as cd1 cd2 hostv (h k)) M.
Proof.
  intros H. pose proof (hist_run _ _ _ _ _ _ H) as R. destruct H as [I S]. split.
  - destruct I as (p & o & Ip & Io & Co & ->). exists p, o. auto.
  - intros k K. exact (old_step _ _ (R k ltac:(lia)) (S k K)).
Qed.
Lemma old_same h h' M : Same h h' M -> Same (fun k => old_as cd1 cd2 hostv (h k)) (fun k => old_as cd1 cd2 hostv (h' k)) M.
Proof. intros E k K. rewrite (E k K). reflexivity. Qed.
Lemma hist_later h M : History h M -> forall i k, i <= k -> k <= M -> later cd1 cd2 hostv Cl (h i) (h k).
Proof. intros [_ H] i k L. induction L as [|k L IH]; intros K; [apply L0|]. eapply LS; [apply IH; lia|apply H; lia]. Qed.
Theorem hist_dom h M : History h M -> Domain cd1 cd2 hostv Cl B (h M) -> forall k, k <= M -> Domain cd1 cd2 hostv Cl B (h k).
Proof. intros H Do k K. exact (domain_all _ _ _ _ _ _ _ (hist_run _ _ _ _ _ _ H k K) (hist_later h M H k M K (le_n M)) Do). Qed.
Lemma hist_step h M : History h M -> forall k, k < M -> Step (h k) (h (S k)).
Proof. intros [_ H]. exact H. Qed.
End OLD.
(** A theorem on the wider domain, used for the older one. *)
Ltac old_prem := cbv beta; match goal with
  | X : _ |- _ => exact X
  | |- BodyDomain _ _ _ _ _ _ => eapply old_domain_body; eassumption
  | |- NgxProxyChunk.pbody_run _ _ _ => apply NgxProxyChunk.old_is_body; eassumption
  | |- jo_hist _ _ _ _ _ _ => eapply old_hist; eassumption
  | |- Same _ _ _ => eapply old_same; eassumption
  | Do : Domain _ _ _ _ _ ?j |- jo_step _ _ _ (old_as _ _ _ ?j) _ => eapply old_step; [exact (proj1 Do)|eassumption]
  end.
Ltac old_by H := cbv zeta in H; first [exact H|match type of H with ?A -> _ => let X := fresh in assert (X : A) by old_prem; specialize (H X); clear X; old_by H | forall _, _ => eapply H; old_prem end].
