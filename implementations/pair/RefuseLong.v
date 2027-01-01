(** * DELTA-D1-A (file RefuseLong): the request with a long line, read

    Two computations for [RefuseTwo].  The request is that of [RefusedLong]:
    its one long line has 8192 octets when nginx as the proxy reads it, and
    more when it writes it to the origin.

    - [long_read]: the proxy reads the request whole, in the terms of
      [PairTwo.Read1];
    - [long_declined]: the origin, behind a request on the same connection
      that it has answered, refuses it with 400.

    No axiom. *)
From Stdlib Require Import String ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFClientRead HFClientConn HFConn HFXRun.
From NginxFV Require SpecRequestInit SpecRequestLine.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal NgxRefuse.
From DMJoint Require Import PairRun PairTwo.
From DMJoint Require RefusedLong.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module RL_ := DMJoint.RefusedLong.

(** ** The long request, read by the proxy and refused by the origin *)
Local Ltac norm := match goal with |- quiet _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (quiet_norm _ p p'); [vm_compute; reflexivity|] end.
Local Tactic Notation "step" tactic3(t) := norm; eapply Q1; [t|split; [intros ? ?; discriminate|vm_compute; first [exact Logic.I|discriminate]]|vm_compute; reflexivity|].
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [apply HK.HpNone; left; vm_compute; reflexivity|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
Local Ltac shown := do 3 eexists; split; [eapply ST.SpOrigin; vm_compute; [discriminate|reflexivity|reflexivity|reflexivity]|vm_compute; reflexivity].
Definition lreq : list Z := RL_.creq.
Definition lmem : list Z := SW.line "GET / HTTP/1.1" ++ SW.field_nul "Host" " backend" ++ [120; 0]%Z ++ repeat 118%Z RL_.fill ++ [0; 10; 13; 10]%Z.
Lemma long_read : exists m0 s1, Read1 (start_in [] lreq fresh0) lreq (-1) (zlen lreq) (zlen lreq) RL_.gline RL_.XV.get RL_.cls (kept1 lmem) m0 s1.
Proof.
  do 2 eexists. match goal with |- Read1 _ _ _ _ _ ?l _ _ _ _ ?s => assert (Ln : LineShown (c_rq s) l) end; cycle 1.
  { split.
    { unfold start_in. step (eapply SLineOk; vm_compute; reflexivity). step host_ok. step store. step store.
      step (eapply SEmpty; vm_compute; reflexivity). step (apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]). norm. apply Q0. }
    { abstract (do 5 eexists; split; [reflexivity|]; split; [vm_compute; reflexivity|]; cbv zeta; split; [exact Logic.I|]; split; [exact Logic.I|]; norm; apply Q0). }
    { abstract (vm_compute; reflexivity). }
    { abstract (do 2 eexists; split; [reflexivity|]; split; [split; vm_compute; try reflexivity; repeat split; discriminate|]; split; [vm_compute; discriminate|vm_compute; reflexivity]). }
    { abstract (vm_compute; reflexivity). }
    { abstract (eexists; vm_compute; reflexivity). }
    { abstract (split; vm_compute; reflexivity). }
    { eexists. split; [exact Ln|abstract (vm_compute; reflexivity)]. }
    { exact Ln. }
    { abstract (vm_compute; reflexivity). } }
  { abstract shown. }
Qed.
Lemma long_declined : exists h q ls tr s2, let s := St (PHead h) q ls tr in quiet QuickF (more_in um1 (octz RL_.some)) s /\ refuses cdr s s2 400 false false /\ c_ph s2 = PEnd (EEarly (HSC.h_w h) CutCap).
Proof.
  do 5 eexists. cbv zeta. split; [|split].
  - unfold more_in. step (eapply SLineOk; vm_compute; reflexivity). step host_ok. step store. norm. apply Q0.
  - refine (RfBig cdr _ _ _ _ _ _ _ _ _); [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; discriminate].
  - reflexivity.
Qed.
