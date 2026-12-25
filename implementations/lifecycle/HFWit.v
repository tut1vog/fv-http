(** * IV279, IV280: the connection-level theorem on two executions, computed

    - [two_taken]: the POST with the body [abc] and the GET of [TwoWit]:
      every premise of [NgxTwoHF.ngx_two_taken] holds, and an HF server
      takes the two requests and has nothing left;
    - [dev_exec], [dev_kept_open]: a GET with [Connection:close] and then
      [Connection:keep-alive], and the same GET behind it.  nginx keeps the
      connection and accepts both ([NgxConn.ngx_conn_dev_two_lines] is about
      that decision alone); each is what the client wrote.  But the first
      does not persist, and no HF server takes anything behind it: so
      [ReqPersists] cannot be left out of the theorem, nor taken from what
      nginx decides.

    Runs of the caller, with the function models as the callees.  The C
    record of [dev_exec] is chosen to fit; for that of [TwoWit] there is a
    run of the C functions in CompCert's semantics ([BodyWit.kept_run]).
    No axiom. *)
From Stdlib Require String.
From Stdlib Require Import ZArith List Bool Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HSRel HSKeep HSObs.
From FvHttp Require Import HFClientRead HFContext HFServerRead HFPersist HFSeq HFServerConn.
From FvHttp Require HFDuplex.
From NginxFV Require SpecBodyEnd SpecJoin SpecJoinWit.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit ExitWit NgxTwo NgxTwoHS TwoWit NgxTwoHF.
From IVLife Require ConnWit.
From IVLife Require Import LifeHS ConnHS.
Import ListNotations.
Local Open Scope Z_scope.
Import String.
Local Abbreviation b := String.list_byte_of_string (only parsing).

Local Abbreviation Exec w e := (TwoExec Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep w e) (only parsing).
Local Abbreviation Taken d q1 q2 l e h := (TwoTaken Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep d q1 q2 l e h) (only parsing).
Local Abbreviation isnew := (fun i => i = SI.new_request) (only parsing).

Theorem two_taken d : k_proxy d = false -> exists e h, e_k0 e = JW.w_used /\ Exec stream e /\ TwoRepr isnew w_calls JW.w_kept e /\ Continuous e /\
  TwoJoined false q_abc q_next [] e /\ SRun d sfresh h /\ Taken d q_abc q_next [] e h /\
  s_log h = [Took q_abc; Took q_next] /\ s_all h = (ser q_abc ++ ser q_next)%list /\ s_in h = [] /\ s_mode h = Reading.
Proof.
  intros Px. destruct two_accepted as (O1 & O2 & e & K0 & T & R & G & J).
  destruct (ngx_two_taken _ (fun i X => X) w_calls (fun x B => proj1 (w_ok x B)) (fun x B => proj2 (w_ok x B)) _ _ _ _ _ _ NgxHFWitness.calls q_abc q_next []
    O1 O2 ltac:(unfold NgxHF.Short; vm_compute; discriminate) d Px e JW.w_kept T R G ltac:(apply (persists_iff_ser q_abc O1); vm_compute; reflexivity)) as (h & Rn & Tk).
  exists e, h. do 7 (split; [assumption|]). split; [exact (tt_log _ _ _ _ _ _ _ _ _ _ _ _ Tk)|].
  assert (N : s_in h = []).
  { destruct (tt_stream _ _ _ _ _ _ _ _ _ _ _ _ Tk) as (z & Ez). rewrite (tt_all _ _ _ _ _ _ _ _ _ _ _ _ Tk) in Ez.
    change (xs [ser q_abc; ser q_next]) with (ser q_abc ++ ser q_next ++ [])%list in Ez. rewrite <- !app_assoc in Ez.
    apply app_inv_head, app_inv_head in Ez. symmetry in Ez. exact (proj1 (app_eq_nil _ _ Ez)). }
  split; [rewrite (tt_all _ _ _ _ _ _ _ _ _ _ _ _ Tk), N, app_nil_r; reflexivity|]. split; [exact N|]. rewrite (tt_mode _ _ _ _ _ _ _ _ _ _ _ _ Tk). vm_compute. reflexivity.
Qed.

(** ** Where nginx and HF differ *)
Definition q_dev : request := mkRequest (b "GET") (b "/") (1%nat, 1%nat) [(b "Host", b "a"); (b "Connection", b "close"); (b "Connection", b "keep-alive")] [] [].
Definition dev : list Z := Eval vm_compute in enc (xs [ser q_dev; ser q_next]).
Definition dev_in : list Z := Eval vm_compute in (enc (ser q_dev) ++ JW.w_rest)%list.
Definition dev_len : nat := Eval vm_compute in List.length (ser q_dev).
(** No body; the buffer as it arrived. *)
Definition dev_kept : SE.kept := SE.mkKept dev_in dev_len (-1) (SH.mkHand dev_in dev_len JW.w_rest SI.new_request).
Definition dev_calls (x : SE.kept) : Prop := x = dev_kept.
Lemma dev_ok x : dev_calls x -> SE.kept_ok x /\ SE.kept_in x.
Proof. intros ->. split; [split; [|split]; vm_compute; reflexivity|vm_compute; lia]. Qed.

Local Abbreviation Star := (CStar Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep).
Local Abbreviation fresh0 := ConnWit.NgxC.fresh0.
Local Ltac norm := match goal with |- CStar _ _ _ _ _ _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (phase_norm _ _ _ _ _ _ p p'); [vm_compute; reflexivity|] end.
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].

Lemma dev_first : exists s0 s1, Star (start_in [] dev_in fresh0) s0 /\ ExitAt s0 dev_kept /\ Star s0 s1 /\
  c_ph s1 = PEnd (EAcc dev_in (Z.of_nat dev_len) []) /\ Q.rq_keep (c_rq s1) <> 0 /\ got (c_ph s1) = got (c_ph s0).
Proof.
  do 2 eexists. split.
  { eapply CS1; [eapply SLineOk; vm_compute; reflexivity|].
    norm; eapply CS1; [host_ok|].
    norm; eapply CS1; [store|]. norm; eapply CS1; [store|]. norm; eapply CS1; [store|].
    norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|].
    norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|]. norm. apply CS0. }
  split.
  { do 2 eexists. split; [reflexivity|]. split; [|split; [vm_compute; discriminate|vm_compute; reflexivity]].
    split; [vm_compute; split; discriminate|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; reflexivity]. }
  split.
  { eapply CS1; [eapply SClose; reflexivity|]. norm. apply CS0. }
  split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|vm_compute; reflexivity].
Qed.

Definition dev_k : list Z := Eval vm_compute in firstn dev_len dev_in.
Definition get_rest : list Z := Eval vm_compute in skipn 5 (enc (ser q_next)).
Definition get_all : list Z := Eval vm_compute in enc (ser q_next).
Lemma dev_second : exists q ls tr, Star (start_in dev_k JW.w_rest fresh0) (St (PEnd (EAcc (dev_k ++ get_all) (Z.of_nat dev_len + PL.blen get_all) [])) q ls tr).
Proof.
  do 3 eexists.
  eapply CS1; [apply SLine; apply CL.LAgain; vm_compute; reflexivity|].
  norm; eapply CS1; [apply SLine; apply (CL.LRead _ get_rest)|].
  norm; eapply CS1; [eapply SLineOk; vm_compute; reflexivity|].
  norm; eapply CS1; [host_ok|].
  norm; eapply CS1; [store|].
  norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|].
  norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|].
  norm; eapply CS1; [eapply SClose; reflexivity|]. norm. apply CS0.
Qed.

Theorem dev_exec : exists e, Exec dev e /\ TwoRepr isnew dev_calls dev_kept e /\ Continuous e.
Proof.
  destruct dev_first as (s0 & s1 & St & Ex & Bo & E1 & Kp & G). destruct dev_second as (q & ls & tr & Nx).
  match type of Nx with CStar _ _ _ _ _ _ _ ?s => set (s2 := s) in * end.
  exists (mkExec [] dev_in fresh0 s0 s1 dev_k JW.w_rest fresh0 s2). split; [|split; [|exact G]].
  - split; cbn [e_k0 e_w1 e_q1 e_s0 e_s1 e_k e_r e_q2 e_s2].
    + exact St.
    + destruct Ex as (h & k & E & _). exists h, k. exact E.
    + exact Bo.
    + do 3 eexists. exact E1.
    + exact Kp.
    + exact Nx.
    + do 3 eexists. reflexivity.
    + rewrite E1. exists get_rest. vm_compute. reflexivity.
    + intros d E. change (dev_k ++ get_all = dev_k ++ JW.w_rest ++ d)%list in E. apply app_inv_head, (f_equal (skipn 5)) in E.
      change (skipn 5 (JW.w_rest ++ d)%list) with d in E. exists []. rewrite <- E, <- G, E1. vm_compute. reflexivity.
  - split; cbn [e_k0 e_w1 e_q1 e_s0 e_s1 e_k e_r e_q2 e_s2].
    + exists SI.new_request. split; [reflexivity|]. repeat split.
    + reflexivity.
    + exact Ex.
    + vm_compute. reflexivity.
    + reflexivity.
    + repeat split.
Qed.

(** nginx has two requests.  A run of HF's server to which these octets or
    fewer have arrived, once it has taken the first, takes no other; that it
    takes the first is not said. *)
Theorem dev_kept_open : ser_ok q_dev = true /\ says_close (req_fields q_dev) = true /\ ~ ReqPersists false q_dev /\
  (exists e, Exec dev e /\ TwoRepr isnew dev_calls dev_kept e /\ Continuous e /\ TwoJoined false q_dev q_next [] e) /\
  (forall d h z q' l, SRun d sfresh h -> (s_all h ++ z)%list = (ser q_dev ++ ser q_next)%list -> s_log h = Took q' :: l ->
     req_sim q_dev q' /\ l = [] /\ s_mode h = Halted).
Proof.
  assert (O1 : ser_ok q_dev = true) by (vm_compute; reflexivity). assert (O2 : ser_ok q_next = true) by (vm_compute; reflexivity).
  assert (Cl : says_close (req_fields q_dev) = true) by (vm_compute; reflexivity).
  split; [exact O1|]. split; [exact Cl|]. split; [intros P; apply persists_close in P; congruence|]. split.
  - destruct dev_exec as (e & T & R & G). exists e. split; [exact T|]. split; [exact R|]. split; [exact G|].
    exact (ngx_two_requests_continuous _ (fun i X => X) dev_calls (fun x B => proj1 (dev_ok x B)) (fun x B => proj2 (dev_ok x B)) _ _ _ _ _ _ NgxHFWitness.calls false q_dev q_next []
      O1 O2 ltac:(unfold NgxHF.Short; vm_compute; discriminate) e dev_kept T R G).
  - intros d h z q' l R E L. destruct (taken_only d h q_dev q_next z 0 q' O1 O2 R E ltac:(rewrite L; reflexivity)) as (q & N & X). injection N as <-.
    split; [exact X|]. pose proof (server_log _ _ R) as Q. rewrite L in Q. apply (sequence_last _ _ _ _ [] _ _ _ _ Q).
    intros P. apply persists_close in P. rewrite <- (HFDuplex.says_close_sim _ _ (proj1 (proj2 (proj2 (proj2 X))))) in P. congruence.
Qed.
