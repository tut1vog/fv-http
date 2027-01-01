(** * FS-V-A: with the standard rule there are pledges

    [FSPledge.free_exact] would say nothing if no server that reads by the
    standard rule were ever bound.  Here is one that is:
    - [held_]: the client sends a GET, and the server has read its header
      section and has not yet taken it ([XsHead]);
    - [held_pledged]: every run of any client in which this server has done
      and seen the same takes the request for what it is, and there is one;
    - [held_stands]: so SD 2.2 has a deed here that [FSPledge.free_deeds]
      has not, and the verdict is the same, safe.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFXRun HFXInst HFXOctets HFXPairEx QARead QAKeep QABound TRBook TRSafe TRSettled TRCommon TRHop TRDesync TRPledge TRMade1 HSDBound FSLocal FSCand FSCandSide FSCandState FSPledge FSVerdictH1.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition held_ : list xev := [XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsHead 0 qa].
Definition taken_ : list xev := held_ ++ [XsTake 0 (Took qa) 0 (len ga) Reading false].
Lemma head_a : HeadOf ga qa.
Proof.
  assert (H : head_loop lenient_req 100 ga = Ok ((req_method qa, req_target qa, req_version qa), req_fields qa) []) by (vm_compute; reflexivity).
  exists []. split; [exact (head_loop_sound _ _ _ _ _ _ H)|]. vm_compute. auto.
Qed.
Local Ltac plain := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [apply begins_firstn'; vm_compute; reflexivity|apply fin_same]]|]; cbn [server_ev KOccurs SOccurs xfacts fst snd].
Lemma taken_run : exists b, XRun cl2 origin2 taken_ b.
Proof.
  unfold taken_, held_. cbn [app]. assert (R : XRun cl2 origin2 [] jfresh) by constructor. let j := eval cbv in jfresh in change jfresh with j in R.
  Local Ltac go e := match goal with R : XRun ?c ?d ?t ?b |- _ => let X := fresh "X" in ev X c d b e;
    [..|match type of X with XStep _ _ _ _ ?b' => let R' := fresh "R" in pose proof (XR_step _ _ _ _ _ _ R X) as R'; clear R X; cbn [app] in R' end] end.
  go (XcStart 0 qa ga 0). go (XcWrite ga). go (XsArrive ga).
  match goal with R : XRun ?c ?d ?t ?b |- _ => let b' := eval vm_compute in (xapply (XsHead 0 qa) b) in assert (X : XStep c d b (XsHead 0 qa) b') end.
  { plain; [split; [reflexivity|split; [reflexivity|exact head_a]]|split; reflexivity]. }
  match goal with R : XRun _ _ _ _ |- _ => pose proof (XR_step _ _ _ _ _ _ R X) as R1; clear R X end. cbn [app] in R1.
  match goal with R : XRun ?c ?d ?t ?b |- _ => let b' := eval vm_compute in (xapply (XsTake 0 (Took qa) 0 (len ga) Reading false) b) in assert (X : XStep c d b (XsTake 0 (Took qa) 0 (len ga) Reading false) b') end.
  { assert (Rq : Req lenient_req (ga ++ []) qa [] false) by exact (proj2 (octets_strict lenient_req _ _ _ fine_a) []). rewrite app_nil_r in Rq. assert (Ps : ReqPersists false qa) by (apply persists_iff; split; [reflexivity|left; vm_compute; lia]).
    plain; [split; [reflexivity|]; split; [|]|repeat split; vm_compute; lia].
    - refine (R1_rest _ _ _ qa [] false Reading ga Rq _). right. split; [reflexivity|split; [reflexivity|exact Ps]].
    - apply E_took; [intros N; destruct (N Ps)|discriminate]. }
  pose proof (XR_step _ _ _ _ _ _ R1 X) as R2. eexists. exact R2.
Qed.
Lemma held_run : exists b, QARead.Run (std origin2) cl2 origin2 held_ b.
Proof. destruct taken_run as (b & R). apply (proj2 (run_std _ _ _ _)) in R. exact (whole_front _ _ _ _ _ _ R). Qed.

(** What the first request is, for a server that has [ga]. *)
Lemma first_is c d t b : XRun c d t b -> s_all (snd b) = ga -> exists y, nth_error (begun t) 0 = Some y /\ qi_at y = 0 /\ qi_text y = ga.
Proof.
  intros X A. destruct (run_texts _ _ _ _ X) as (Tx & St). pose proof (xrun_jrun _ _ _ _ X) as J. destruct b as [k s]. cbn [fst snd] in *. destruct (conn_ends _ _ _ _ J) as (_ & _ & (b0 & Bo) & _).
  rewrite A in Bo. rewrite Bo, <- app_assoc in Tx. unfold texts_ in Tx. destruct (begun t) as [|y l] eqn:Eb; [discriminate Tx|]. exists y. split; [reflexivity|].
  assert (Y : nth_error (begun t) 0 = Some y) by (rewrite Eb; reflexivity). destruct (proj2 (begun_place _ _ _ _ _ (proj2 (run_std _ _ _ _) X)) _ _ Y) as (_ & P & _). split; [exact P|].
  destruct (St y) as (cl & _ & Ry); [rewrite Eb; now left|]. cbn [map concat] in Tx. pose proof (Ry (concat (map qi_text l))) as Q1. pose proof (proj2 fine_a (b0 ++ c_left k)) as Q2. fold ga in Q2. rewrite Tx in Q2.
  destruct (req_one_cut _ _ _ _ _ _ _ _ _ Q1 Q2) as (E & _). rewrite <- E in Tx. symmetry. exact (app_inv_tail _ _ _ Tx).
Qed.
Theorem held_pledged : Pledged (std origin2) cl2 origin2 held_ 0 (len ga).
Proof.
  constructor.
  - split; vm_compute; reflexivity.
  - destruct taken_run as (b & R). exists [XsTake 0 (Took qa) 0 (len ga) Reading false], b. split; [exact (proj2 (run_std _ _ _ _) R)|]. unfold Took_whole. vm_compute. now left.
  - intros c0 t0 t' b' n' Sm R I. destruct (whole_front _ _ _ _ _ _ R) as (b0 & R0). pose proof (proj1 (run_std _ _ _ _) R0) as X0.
    assert (A : s_all (snd b0) = ga). { rewrite (xrun_state _ _ _ _ X0), replay_server. unfold sevs. rewrite Sm. vm_compute. reflexivity. }
    destruct (first_is _ _ _ _ X0 A) as (y0 & Y0 & P0 & T0). destruct (run_boundary _ _ _ _ (proj1 (run_std _ _ _ _) R) _ _ _ I) as (y & J & P & _ & E). specialize (E eq_refl). apply In_nth_error in J as (i & Y).
    assert (Y0' : nth_error (begun (t0 ++ t')) 0 = Some y0) by (rewrite begun_app, nth_error_app1 by (apply nth_error_Some; congruence); exact Y0). destruct (proj2 (begun_place _ _ _ _ _ R) _ _ Y) as (_ & _ & L). destruct (proj2 (begun_place _ _ _ _ _ R) _ _ Y0') as (_ & _ & L0).
    assert (i = 0) as -> by (apply (of_one _ _ _ _ _ 0 _ _ R); [exists y|exists y0]; (split; [assumption|lia])). rewrite Y0' in Y. injection Y as <-. congruence.
Qed.

Theorem held_stands : exists c d t, (exists b, RRun (std d) c d t b) /\ Bound_in (std d) c d (conn t) 0 (len ga) /\
  cand_deeds (std d) c d (conn t) (Got true 0 (0 + len ga) true) /\ ~ free_deeds (conn t) (Got true 0 (0 + len ga) true) /\ Safe (std d) c d t.
Proof.
  destruct held_run as (b & R). destruct (lift_run _ _ _ (fun _ => None) _ _ R (none_ready _)) as (R' & E). exists cl2, origin2, (lift (fun _ => None) held_). rewrite E.
  assert (Gt : Untaken held_).
  { intros t1 t2 Q. assert (X : t1 = firstn (len t1) held_) by (rewrite Q, firstn_app, Nat.sub_diag, firstn_all, app_nil_r; reflexivity). rewrite X. pose proof (f_equal (@List.length _) Q) as L. rewrite length_app in L. change (len held_) with 4 in L.
    destruct (len t1) as [|[|[|[|[|n]]]]]; try lia; vm_compute; reflexivity. }
  assert (B : Bound_in (std origin2) cl2 origin2 held_ 0 (len ga)) by (exists held_, []; split; [symmetry; apply app_nil_r|exact held_pledged]).
  split; [eauto|]. split; [exact B|]. split; [|split].
  - apply pledge_all. right. exists true, 0, (0 + len ga). split; [split; [reflexivity|eauto]|reflexivity].
  - intros H. destruct (untaken_none held_ eq_refl Gt _ H) as (_ & _ & X). discriminate X.
  - apply (free_states _ _ _ _ R'). apply untaken_safe; rewrite ?E; [reflexivity|exact Gt|intros p n; apply lift_takes].
Qed.
