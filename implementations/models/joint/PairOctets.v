(** * DELTA-II-C: the octets that were taken away, on the older domain

    [BodyOctets] for the joint executions of [ReuseAgree.Domain].  Each
    statement comes from the one there.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxCaller.
From IVLife Require Import NgxLife.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxEnds NgxOctets.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets.
From DMJoint Require RespHead PassOn.
From DMJoint Require Import NgxCorr PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead ChunkPass BodyPair BodyAgree OldPair PairFacts.
From DMJoint Require BodyFacts BodyOctets.
Module PO := DMJoint.PassOn.
Module NE := DMNginx.NgxEnds.
Module XF := DMNgxProxy.NgxProxyFacts.
Module XL := DMNgxProxy.NgxProxyLife.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module OC := DMNgxProxy.NgxProxyOctets.
Module SO := DMNginx.NgxOctets.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation answering := (Line (Up 0) ToClient).
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).
Notation lost_is := BodyOctets.lost_is (only parsing).
Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)).
Local Abbreviation Step := (jo_step (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl).
Local Abbreviation Prun := (X.prun cd1 (zs hostv)).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Local Abbreviation History := (jo_hist (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation jsays := (jsays cd1 cd2 hostv).
Lemma consumed_read (j : Jt) k u q : Prun (jo_px j) -> nth_error (X.p_cs (jo_px j)) k = Some u -> (jsays j (Consumed (Line (Up k) ToClient) q) <-> OC.OctetRead u q).
Proof. intros. pose proof (BodyOctets.consumed_read cd1 cd2 hostv (old_as cd1 cd2 hostv j) k u q) as H_. old_by H_. Qed.
Lemma dropped_is (j : Jt) k u q : Prun (jo_px j) -> nth_error (X.p_cs (jo_px j)) k = Some u -> (jsays j (Dropped (Line (Up k) ToClient) q) <-> OC.OctetDropped u q).
Proof. intros. pose proof (BodyOctets.dropped_is cd1 cd2 hostv (old_as cd1 cd2 hostv j) k u q) as H_. old_by H_. Qed.
Theorem side_lost (j : Jt) q : (jsays j (Dropped from_client q) <-> SO.SideDropped (X.p_n (jo_px j)) (Z.of_nat q)) /\ (jsays j (Dropped asking q) <-> SO.SideDropped (jo_or j) (Z.of_nat q)).
Proof. intros. pose proof (BodyOctets.side_lost cd1 cd2 hostv (old_as cd1 cd2 hostv j) q) as H_. old_by H_. Qed.
Lemma no_conn (j : Jt) k q : nth_error (X.p_cs (jo_px j)) k = None -> ~ jsays j (Consumed (Line (Up k) ToClient) q) /\ ~ jsays j (Dropped (Line (Up k) ToClient) q).
Proof. intros. pose proof (BodyOctets.no_conn cd1 cd2 hostv (old_as cd1 cd2 hostv j) k q) as H_. old_by H_. Qed.
Theorem away_stays (j j' : Jt) k q : Dom j -> Step j j' ->
  (jsays j (Consumed (Line (Up k) ToClient) q) -> jsays j' (Consumed (Line (Up k) ToClient) q)) /\ (jsays j (Dropped (Line (Up k) ToClient) q) -> jsays j' (Dropped (Line (Up k) ToClient) q)).
Proof. intros. pose proof (BodyOctets.away_stays cd1 cd2 hostv Cl B (old_as cd1 cd2 hostv j) (old_as cd1 cd2 hostv j') k q) as H_. old_by H_. Qed.
Theorem none_lost (j : Jt) k q : Dom j -> ~ jsays j (Dropped (Line (Up k) ToClient) q).
Proof. intros. pose proof (BodyOctets.none_lost cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) k q) as H_. old_by H_. Qed.
Theorem away_consumed (j : Jt) k q : Dom j -> q < used cd1 cd2 (jo_px j) (jo_or j) (Line (Up k) ToClient) -> jsays j (Consumed (Line (Up k) ToClient) q).
Proof. intros. pose proof (BodyOctets.away_consumed cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (old_as cd1 cd2 hostv j) k q) as H_. old_by H_. Qed.
End PAIR.
