(** * DELTA-F28 (file SizedBefore): the origin before DELTA-O13-D

    Before O13-D the bound on the length of a response stood beside the role of
    the origin, in a step of its own; now it is a premise of
    [NgxOrigin.OAnswer].  The frozen theorems speak of the origin by the name
    [RespAgree.sized_origin], so what this name means did change.  Here is the
    step as it was (commit 12e2a5e), under a name of its own, with the bound
    written out:
    - [step_same]: a step of then is a step of now, and the other way round;
    - [origin_same], [joint_step_same], [joint_run_same], [joint_hist_same]:
      so for the runs of the origin alone, and for the steps, the states and
      the histories of the composition with any proxy, any client and any
      octets at the beginning;
    - [domain_same]: so for the domain [ReuseAgree.Domain].

    A state of the composition of then and one of now differ only in the origin
    that their type names; [now] and [was] go from one to the other and change
    no field ([now_was], [was_now]).

    This is of [sized_step] only.  The origin that refuses had its bound as a
    condition on the state ([RefusedReads.Paged]) and is not compared here.
    Nothing uses the old step but this comparison and the one of the whole
    system in implementations/pair/WholeBefore.v.  No axiom. *)
From Stdlib Require Import ZArith List.
From FvHttp Require Import Bytes.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist.
From DMNginx Require NgxSide NgxOrigin.
From DMNgxProxy Require NgxProxy.
From DMJoint Require Import NgxCorr ReqAgree RespAgree ReuseAgree.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module D := DMNginx.NgxSide.
Module O := DMNginx.NgxOrigin.
Module X := DMNgxProxy.NgxProxy.

(** ** The step as it was *)
Inductive sized_step_before (cd : D.code) (s s' : D.st) : Prop :=
| ZSide : D.side cd s s' -> sized_step_before cd s s'
| ZAnswer h b m r : D.answer h b false s s' -> O.resp_ok r -> h ++ b = O.resp_text m r -> O.holds s (fun o => D.Meth (D.o_c o) m /\ O.r_keep r = D.o_keep o /\ (D.o_left o = false -> D.whole (D.o_c o))) ->
    (Z.of_nat (length (O.r_body r)) < 2 ^ 63)%Z -> sized_step_before cd s s'.
Definition sized_origin_before (cd : D.code) : origin := Origin D.st (fun s => s = D.s0) (sized_step_before cd) D.down_port.
Theorem step_same cd s s' : sized_step_before cd s s' <-> O.origin_step cd s s'.
Proof.
  split; (intros [S|h b m r S Ok Tx H L]; [|]).
  - exact (O.OSide _ _ _ S).
  - exact (O.OAnswer _ _ _ _ _ _ _ S Ok Tx H L).
  - exact (ZSide _ _ _ S).
  - exact (ZAnswer _ _ _ _ _ _ _ S Ok Tx H L).
Qed.
Inductive sized_run_before (cd : D.code) : D.st -> Prop :=
| ZR0 : sized_run_before cd D.s0
| ZRS s s' : sized_run_before cd s -> sized_step_before cd s s' -> sized_run_before cd s'.
Theorem origin_same cd s : sized_run_before cd s <-> O.origin_run cd s.
Proof. split; induction 1 as [|s s' _ IH S]; [constructor|exact (O.ORS _ _ _ IH (proj1 (step_same _ _ _) S))|constructor|exact (ZRS _ _ _ IH (proj2 (step_same _ _ _) S))]. Qed.

(** ** The composition *)
Section JOINT.
Variables (P : proxy) (cd : D.code).
Local Abbreviation Old := (sized_origin_before cd).
Local Abbreviation New := (sized_origin cd).
Definition now (j : joint P Old) : joint P New := @Joint P New (jo_client j) (jo_px j) (jo_net j) (jo_or j).
Definition was (j : joint P New) : joint P Old := @Joint P Old (jo_client j) (jo_px j) (jo_net j) (jo_or j).
Lemma now_was j : now (was j) = j. Proof. destruct j. reflexivity. Qed.
Lemma was_now j : was (now j) = j. Proof. destruct j. reflexivity. Qed.
Lemma step_was Cl i i' : jo_step P New Cl i i' -> jo_step P Old Cl (was i) (was i').
Proof.
  intros [c p r o x H|c p r o p' H H1 H2|c p r o x H|c p r o o' H H1]; unfold was; cbn [jo_client jo_px jo_net jo_or].
  - exact (JoClient P Old Cl _ _ _ _ _ H).
  - exact (JoProxy P Old Cl _ _ _ _ _ H H1 H2).
  - exact (JoNet P Old Cl _ _ _ _ _ H).
  - exact (JoOrigin P Old Cl _ _ _ _ _ (proj2 (step_same _ _ _) H) H1).
Qed.
Theorem joint_step_same Cl j j' : jo_step P Old Cl j j' <-> jo_step P New Cl (now j) (now j').
Proof.
  split; [|intros S; rewrite <- (was_now j), <- (was_now j'); exact (step_was _ _ _ S)].
  intros [c p r o x H|c p r o p' H H1 H2|c p r o x H|c p r o o' H H1]; unfold now; cbn [jo_client jo_px jo_net jo_or].
  - exact (JoClient P New Cl _ _ _ _ _ H).
  - exact (JoProxy P New Cl _ _ _ _ _ H H1 H2).
  - exact (JoNet P New Cl _ _ _ _ _ H).
  - exact (JoOrigin P New Cl _ _ _ _ _ (proj1 (step_same _ _ _) H) H1).
Qed.
Lemma run_was Cl B i : jo_run P New Cl B i -> jo_run P Old Cl B (was i).
Proof. induction 1 as [p o Ip Io Co|i i' _ IH S]; [exact (JoInit P Old Cl B p o Ip Io Co)|exact (JoStep _ _ _ _ _ _ IH (step_was _ _ _ S))]. Qed.
Theorem joint_run_same Cl B j : jo_run P Old Cl B j <-> jo_run P New Cl B (now j).
Proof.
  split; [|intros R; rewrite <- (was_now j); exact (run_was _ _ _ R)].
  induction 1 as [p o Ip Io Co|j j' _ IH S]; [exact (JoInit P New Cl B p o Ip Io Co)|exact (JoStep _ _ _ _ _ _ IH (proj1 (joint_step_same _ _ _) S))].
Qed.
Theorem joint_start_same B j : jo_start P Old B j <-> jo_start P New B (now j).
Proof.
  split; intros (p & o & Ip & Io & Co & E); exists p, o; repeat (split; [assumption|]).
  - rewrite E. reflexivity.
  - rewrite <- (was_now j), E. reflexivity.
Qed.
Theorem joint_hist_same Cl B h M : jo_hist P Old Cl B h M <-> jo_hist P New Cl B (fun k => now (h k)) M.
Proof.
  split; intros [A S]; (split; [exact (proj1 (joint_start_same _ _) A) || exact (proj2 (joint_start_same _ _) A)|]); intros k K; [exact (proj1 (joint_step_same _ _ _) (S k K))|exact (proj2 (joint_step_same _ _ _) (S k K))].
Qed.
End JOINT.
Arguments now {P cd}. Arguments was {P cd}.

(** ** The domain of nginx and nginx *)
Definition Domain_before (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes) (j : joint (X.nginx_proxy cd1 (ReqLineStep.zs hostv)) (sized_origin_before cd2)) : Prop :=
  jo_run (X.nginx_proxy cd1 (ReqLineStep.zs hostv)) (sized_origin_before cd2) Cl B j /\ Reach hostv (jo_px j).
Theorem domain_same cd1 cd2 hostv Cl B j : Domain_before cd1 cd2 hostv Cl B j <-> Domain cd1 cd2 hostv Cl B (now j).
Proof. split; intros (R & I); (split; [|exact I]); [exact (proj1 (joint_run_same _ _ _ _ _) R)|exact (proj2 (joint_run_same _ _ _ _ _) R)]. Qed.
