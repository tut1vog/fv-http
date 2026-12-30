(** * DELTA38 and DELTA39: what a stop leaves, on the older domain

    [BodyStop] for the joint executions of [ReuseAgree.Domain].  Each
    statement comes from the one there, where the meaning and what is outside
    are said.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxCaller.
From IVLife Require Import NgxLife.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxEnds NgxOctets.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets.
From DMJoint Require RespHead PassOn.
From DMJoint Require Import NgxCorr PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead ChunkPass BodyPair BodyAgree OldPair PairFacts PairCause.
From DMJoint Require BodyFacts BodyCause BodyStop.
Module PO := DMJoint.PassOn.
Module NE := DMNginx.NgxEnds.
Module XF := DMNgxProxy.NgxProxyFacts.
Module XL := DMNgxProxy.NgxProxyLife.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation answering := (Line (Up 0) ToClient).
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).
Notation by_writer := BodyStop.by_writer (only parsing).
Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)).
Local Abbreviation Step := (jo_step (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl).
Local Abbreviation Prun := (X.prun cd1 (zs hostv)).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Local Abbreviation History := (jo_hist (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation jsays := (jsays cd1 cd2 hostv).
Lemma same_side cd n n' : (n' = n \/ XL.moves cd n n') -> D.s_shut n = true -> n' = n.
Proof. intros [E|M] H; [exact E|]. rewrite (XL.shut_still _ _ _ M) in H. discriminate H. Qed.
Lemma px_side (j j' : Jt) : Step j j' -> X.p_n (jo_px j') = X.p_n (jo_px j) \/ XL.moves cd1 (X.p_n (jo_px j)) (X.p_n (jo_px j')).
Proof. intros S. destruct S as [c p r s x H|c p r s p' H H1 H2|c p r s x H|c p r s s' H H1]; cbn; auto. exact (XL.pstep_moves _ _ _ _ H). Qed.
Theorem shut_quiet (j j' : Jt) l f : Dom j -> Step j j' -> modelled l -> by_writer l f -> jsays j (Shuts l) -> (jsays j' f <-> jsays j f) /\ jsays j' (Shuts l).
Proof. intros. pose proof (BodyStop.shut_quiet cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) (old_as cd1 cd2 hostv j') l f) as H_. old_by H_. Qed.
Theorem shut_for_ever h M l f k k' : History h M -> Dom (h M) -> modelled l -> by_writer l f -> k <= k' -> k' <= M -> jsays (h k) (Shuts l) -> (jsays (h k') f <-> jsays (h k) f) /\ jsays (h k') (Shuts l).
Proof. intros. pose proof (BodyStop.shut_for_ever cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (fun k0 => old_as cd1 cd2 hostv (h k0)) M l f k k') as H_. old_by H_. Qed.
Definition Broken (j : Jt) (l : line) (i a z : nat) (g : grade) (fin : bool) : Prop := jsays j (Put l i a z g fin) /\ jsays j (Shuts l) /\ ~ jsays j (Written l z).
Theorem broken_stays h M l i a z g fin k k' : History h M -> Dom (h M) -> modelled l -> k <= k' -> k' <= M -> Broken (h k) l i a z g fin -> Broken (h k') l i a z g fin.
Proof. intros. pose proof (BodyStop.broken_stays cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (fun k0 => old_as cd1 cd2 hostv (h k0)) M l i a z g fin k k') as H_. old_by H_. Qed.
Theorem whole_was_written j w i a z fin : Dom j -> let l := Line (Up 0) w in jsays j (Got l i a z Complete fin) -> jsays j (Put l i a z Complete fin) /\ jsays j (Arrived l z) /\ jsays j (Written l z).
Proof. intros. pose proof (BodyStop.whole_was_written cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) w i a z fin) as H_. old_by H_. Qed.
Theorem broken_never_whole h M w i a z g fin k : History h M -> Dom (h M) -> let l := Line (Up 0) w in modelled l -> k <= M -> Broken (h k) l i a z g fin -> forall k' a' z' fin', k' <= M -> ~ jsays (h k') (Got l i a' z' Complete fin').
Proof. intros. pose proof (BodyStop.broken_never_whole cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (fun k0 => old_as cd1 cd2 hostv (h k0)) M w i a z g fin k) as H_. old_by H_. Qed.
Theorem part_never_whole h M l i a z fin k : History h M -> Dom (h M) -> k <= M -> jsays (h k) (Got l i a z GivenUp fin) -> forall k' a' z' fin', k' <= M -> ~ jsays (h k') (Got l i a' z' Complete fin').
Proof. intros. pose proof (BodyStop.part_never_whole cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (fun k0 => old_as cd1 cd2 hostv (h k0)) M l i a z fin k) as H_. old_by H_. Qed.
Theorem given_up_from j i m b y : Dom j -> jsays j (Source i 0 m) -> jsays j (Put to_client i b y GivenUp true) -> exists a z, jsays j (Got answering m a z GivenUp true) /\ jsays j (Shuts asking).
Proof. intros. pose proof (BodyStop.given_up_from cd1 cd2 hostv Cl B (old_as cd1 cd2 hostv j) i m b y) as H_. old_by H_. Qed.
Theorem own_whole j i : Dom j -> jsays j (SelfMade i) -> exists a z, jsays j (Put to_client i a z Complete true) /\ forall k m, ~ jsays j (Source i k m).
Proof. intros. pose proof (BodyStop.own_whole cd1 cd2 hostv Cl B (old_as cd1 cd2 hostv j) i) as H_. old_by H_. Qed.
End PAIR.
