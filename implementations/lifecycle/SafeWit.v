(** * IV289: HS's request boundary on executions, computed

    - [two_safe]: the POST with the body [abc] and the GET of [TwoWit].
      nginx has nothing left behind them, so the client is a theorem;
    - [ahead_safe]: the same with five octets of a third request read ahead.
      The client's run has to cover them: it has begun a third request;
    - [obs_can_fail]: an [ngx_obs] that is smuggling.  Its states are
      written down, not reached by a run: the second request begins one
      octet inside the first;
    - [dev_safe]: the execution of [HFWit.dev_exec], where nginx goes on
      behind "close" and HF's server does not.  Its observation has no
      chain smuggling either: the deviation is not a violation of this
      property, for the given division into the two texts (IV-F89).

    Runs of the caller, with the function models as the callees.  No axiom. *)
From Stdlib Require String.
From Stdlib Require Import ZArith List Bool Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HSRel HSKeep HSObs.
From FvHttp Require Import SDGeneric SDTrans SDAudit SDCore.
From FvHttp Require Import HFClientRead HFContext HFOctets HFServerRead HFPersist HFSeq HFServerConn HFClientConn HFConn HSJoint.
From NginxFV Require SpecBodyEnd SpecJoin SpecJoinWit.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit ConnSafe ExitWit NgxTwo NgxTwoHS TwoWit NgxTwoHF HFWit NgxTwoSafe.
From IVLife Require ConnWit.
From IVLife Require Import LifeHS ConnHS.
Import ListNotations.
Local Open Scope Z_scope.

Local Abbreviation Exec w e := (TwoExec Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep w e) (only parsing).
Local Abbreviation Taken d q1 q2 l e h := (TwoTaken Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep d q1 q2 l e h) (only parsing).
Local Abbreviation isnew := (fun i => i = SI.new_request) (only parsing).
Local Ltac short := unfold NgxHF.Short; vm_compute; discriminate.

Lemma abc_ok : ser_ok q_abc = true. Proof. vm_compute. reflexivity. Qed.
Lemma next_ok : ser_ok q_next = true. Proof. vm_compute. reflexivity. Qed.
Lemma abc_persists : ReqPersists false q_abc. Proof. apply (persists_iff_ser q_abc abc_ok). vm_compute. reflexivity. Qed.

Theorem two_safe c d : c_persist c = true -> k_proxy d = false -> exists e h, Exec stream e /\ TwoRepr isnew w_calls JW.w_kept e /\ Continuous e /\ Drained e /\
  Taken d q_abc q_next [] e h /\ JRun c d jfresh (client_two q_abc q_next, h) /\ conn_obs (client_two q_abc q_next) h = ngx_obs [ser q_abc; ser q_next] e /\
  ~ ChainSmuggling (ngx_obs [ser q_abc; ser q_next] e) 0.
Proof.
  intros Cp Px. destruct (two_taken d Px) as (e & h0 & _ & T & R & G & _ & _ & Tk0 & _ & _ & N & _).
  pose proof (taken_drained _ (fun i X => X) w_calls (fun x B => proj1 (w_ok x B)) (fun x B => proj2 (w_ok x B)) _ _ _ _ _ _ NgxHFWitness.calls q_abc q_next []
    abc_ok next_ok ltac:(short) e JW.w_kept T R G d h0 Tk0 N) as D.
  destruct (ngx_two_safe_drained _ (fun i X => X) w_calls (fun x B => proj1 (w_ok x B)) (fun x B => proj2 (w_ok x B)) _ _ _ _ _ _ NgxHFWitness.calls q_abc q_next []
    abc_ok next_ok ltac:(short) e JW.w_kept T R G c d Cp Px abc_persists D) as (h & Tk & _ & J & Eo & Ns).
  exists e, h. auto 10.
Qed.

(** ** Octets read ahead *)
Definition ahead : list Z := Eval vm_compute in enc (xs [ser q_abc; ser q_next; ser q_next]).
Definition more_in : list Z := Eval vm_compute in (skipn 5 (enc (ser q_next)) ++ JW.w_rest)%list.
Definition got2 : list Z := Eval vm_compute in (enc (ser q_next) ++ JW.w_rest)%list.
Local Abbreviation Star := (CStar Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep).
Local Abbreviation fresh0 := ConnWit.NgxC.fresh0.
Local Ltac norm := match goal with |- CStar _ _ _ _ _ _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (phase_norm _ _ _ _ _ _ p p'); [vm_compute; reflexivity|] end.
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].

Lemma ahead_second : exists q ls tr, Star (start_in k2 JW.w_rest fresh0) (St (PEnd (EAcc (k2 ++ got2) (74 + Z.of_nat (length (ser q_next))) [])) q ls tr).
Proof.
  do 3 eexists.
  eapply CS1; [apply SLine; apply CL.LAgain; vm_compute; reflexivity|].
  norm; eapply CS1; [apply SLine; apply (CL.LRead _ more_in)|].
  norm; eapply CS1; [eapply SLineOk; vm_compute; reflexivity|].
  norm; eapply CS1; [host_ok|].
  norm; eapply CS1; [store|].
  norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|].
  norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|].
  norm; eapply CS1; [eapply SClose; reflexivity|]. norm. apply CS0.
Qed.

Lemma ahead_exec : exists e, Exec ahead e /\ TwoRepr isnew w_calls JW.w_kept e /\ Continuous e /\ ~ Drained e /\ arrived e = (ser q_abc ++ ser q_next ++ firstn 5 (ser q_next))%list.
Proof.
  destruct to_end as (s0 & s1 & St & Ex & Bo & E1 & Kp & G). destruct ahead_second as (q & ls & tr & Nx).
  match type of Nx with CStar _ _ _ _ _ _ _ ?s => set (s2 := s) in * end.
  exists (mkExec JW.w_used w_here fresh0 s0 s1 k2 JW.w_rest fresh0 s2). split; [|split; [|split; [exact G|split]]].
  - split; cbn [e_k0 e_w1 e_q1 e_s0 e_s1 e_k e_r e_q2 e_s2].
    + exact St.
    + destruct Ex as (h & k & E & _). exists h, k. exact E.
    + exact Bo.
    + do 3 eexists. exact E1.
    + exact Kp.
    + exact Nx.
    + do 3 eexists. reflexivity.
    + rewrite E1. exists (skipn 53 ahead). vm_compute. reflexivity.
    + intros d E. change (k2 ++ got2 = k2 ++ JW.w_rest ++ d)%list in E. apply app_inv_head, (f_equal (skipn 5)) in E.
      change (skipn 5 (JW.w_rest ++ d)%list) with d in E. exists (skipn 5 (enc (ser q_next))). rewrite <- E, <- G, E1. vm_compute. reflexivity.
  - split; cbn [e_k0 e_w1 e_q1 e_s0 e_s1 e_k e_r e_q2 e_s2].
    + exists SI.new_request. split; [reflexivity|]. repeat split.
    + reflexivity.
    + exact Ex.
    + vm_compute. reflexivity.
    + reflexivity.
    + repeat split.
  - intros D. specialize (D _ _ _ eq_refl). vm_compute in D. discriminate D.
  - unfold arrived. cbn [e_k0 e_s1 e_k e_r e_s2]. rewrite E1. vm_compute. reflexivity.
Qed.

(** The client that has begun a third request and written it. *)
Definition client_three : cconn := mkCconn [] [] EOpen [q_abc; q_next; q_next] [q_abc; q_next; q_next] [] (ser q_abc ++ ser q_next ++ ser q_next) [] MSend.
Lemma client_three_run c : c_persist c = true -> KRun c cfresh client_three.
Proof.
  intros Cp. pose proof (client_two_run c q_abc q_next Cp abc_ok next_ok abc_persists) as Rn. change (client_two q_abc q_next) with (mkCconn [] [] EOpen [q_abc; q_next] [q_abc; q_next] [] (ser q_abc ++ ser q_next) [] MSend) in Rn.
  set (s2 := mkCconn [] [] EOpen [q_abc; q_next] [q_abc; q_next] [] (ser q_abc ++ ser q_next) [] MSend) in *.
  set (s3 := mkCconn [] [] EOpen [q_abc; q_next; q_next] [q_abc; q_next; q_next] [] (ser q_abc ++ ser q_next) (ser q_next) MSend).
  assert (S1 : KStep c s2 s3).
  { refine (K_start c s2 q_next (ser q_next) _ eq_refl eq_refl eq_refl (ser_octets q_next next_ok) _ _); intros E; [congruence|discriminate E]. }
  assert (S2 : KStep c s3 client_three).
  { pose proof (K_write c s3 (ser q_next) [] (or_introl eq_refl) (eq_sym (app_nil_r _))) as S.
    cbn [s3 c_all c_in c_end c_sent c_wait c_got c_out c_mode] in S. rewrite <- app_assoc in S. exact S. }
  exact (KR_step _ _ _ _ (KR_step _ _ _ _ Rn S1) S2).
Qed.

Theorem ahead_safe c d : c_persist c = true -> k_proxy d = false -> exists e h, Exec ahead e /\ TwoRepr isnew w_calls JW.w_kept e /\ Continuous e /\ ~ Drained e /\
  Taken d q_abc q_next [ser q_next] e h /\ s_in h = firstn 5 (ser q_next) /\ JRun c d jfresh (client_three, h) /\
  conn_obs client_three h = ngx_obs [ser q_abc; ser q_next; ser q_next] e /\ ~ ChainSmuggling (ngx_obs [ser q_abc; ser q_next; ser q_next] e) 0.
Proof.
  intros Cp Px. destruct ahead_exec as (e & T & R & G & D & Ar).
  assert (Ck : Client c client_three (arrived e)).
  { split; [exact (client_three_run c Cp)|]. split; [reflexivity|]. split; [|discriminate]. rewrite Ar. exists (skipn 5 (ser q_next)). vm_compute. reflexivity. }
  destruct (ngx_two_safe _ (fun i X => X) w_calls (fun x B => proj1 (w_ok x B)) (fun x B => proj2 (w_ok x B)) _ _ _ _ _ _ NgxHFWitness.calls q_abc q_next [ser q_next]
    abc_ok next_ok ltac:(short) e JW.w_kept T R G c d client_three [ser q_abc; ser q_next; ser q_next] Px abc_persists Ck) as (h & Tk & J & Eo & Ns).
  - repeat constructor; eexists; first [exact (ser_octets q_abc abc_ok)|exact (ser_octets q_next next_ok)].
  - vm_compute. reflexivity.
  - exists e, h. do 5 (split; [assumption|]). split; [|auto].
    pose proof (arrived_same _ (fun i X => X) w_calls (fun x B => proj1 (w_ok x B)) (fun x B => proj2 (w_ok x B)) _ _ _ _ _ _ NgxHFWitness.calls q_abc q_next [ser q_next]
      abc_ok next_ok ltac:(short) e JW.w_kept T R G d h Tk) as E.
    rewrite Ar, (tt_all _ _ _ _ _ _ _ _ _ _ _ _ Tk) in E. exact (app_inv_head _ _ _ (app_inv_head _ _ _ E)).
Qed.

(** ** The observation can fail *)
Definition bad_end (W : list Z) (p : Z) : cst := St (PEnd (EAcc W p [])) fresh0 [] [].
Definition bad : exec := mkExec [] [] fresh0 (bad_end [] 0) (bad_end (enc (ser q_abc)) 48) [] [99] fresh0 (bad_end (99 :: enc (ser q_next)) (Z.of_nat (length (ser q_next)))).
Theorem obs_can_fail : second_at bad = 47%nat /\ ChainSmuggling (ngx_obs [ser q_abc; ser q_next] bad) 0.
Proof.
  assert (S : second_at bad = 47%nat) by (vm_compute; reflexivity). split; [exact S|]. exists 0%nat. split; [lia|]. left. intros H.
  destruct (H (RM 47%nat (iv 47 (47 + (Z.to_nat (Z.of_nat (length (ser q_next))) - 0)))) ltac:(right; left; rewrite <- S; reflexivity)) as (w & I & A & _).
  cbn [r_anchor] in A. cbn [ngx_obs hw writers In] in I. destruct I as [<-|[<-|[]]]; vm_compute in A; discriminate A.
Qed.

(** ** The deviation *)
Theorem dev_safe : ~ ReqPersists false q_dev /\ exists e, Exec dev e /\ TwoRepr isnew dev_calls dev_kept e /\ Continuous e /\
  (forall d h, k_proxy d = false -> SRun d sfresh h -> ~ Taken d q_dev q_next [] e h) /\ ~ ChainSmuggling (ngx_obs [ser q_dev; ser q_next] e) 0.
Proof.
  destruct dev_kept_open as (O & _ & Np & _). split; [exact Np|]. destruct dev_exec as (e & T & R & G). exists e. split; [exact T|]. split; [exact R|]. split; [exact G|]. split.
  - intros d h Px Rn Tk. apply Np. rewrite <- Px. exact (persist_needed d h q_dev [Took q_next] Rn (tt_log _ _ _ _ _ _ _ _ _ _ _ _ Tk) ltac:(discriminate)).
  - exact (ngx_two_safe_direct _ (fun i X => X) dev_calls (fun x B => proj1 (dev_ok x B)) (fun x B => proj2 (dev_ok x B)) _ _ _ _ _ _ NgxHFWitness.calls q_dev q_next []
      O next_ok ltac:(short) e dev_kept T R G []).
Qed.
