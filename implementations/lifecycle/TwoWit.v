(** * IV268: two requests, both read whole and accepted, computed

    The buffer of [SpecJoinWit] again.  The client wrote a POST with the
    body [abc] and a GET.  The POST begins at 26 of the buffer, behind a
    request that is done; five octets of the GET came with it, and the rest
    comes after the first request's end.

    - [two_exec]: an execution of [NgxTwo.TwoExec], and [w_kept] is its C
      record ([NgxTwo.TwoRepr]);
    - [two_accepted]: so all premises of
      [NgxTwoHS.ngx_two_requests_continuous] hold together, and its conclusion.

    Which layer shows what: that C functions make the record [w_kept] is
    [BodyWit.kept_run], a run in CompCert's semantics with a model allocator;
    the two requests' runs here are runs of the caller, with the function
    models as the callees.  There is no single run of the C text over both
    requests.  No axiom. *)
From Stdlib Require String.
From Stdlib Require Import ZArith List Bool Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HSRel HSKeep HSObs.
From NginxFV Require SpecBodyEnd SpecJoin SpecJoinWit.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit ExitWit NgxTwo NgxTwoHS.
From IVLife Require ConnWit.
From IVLife Require Import LifeHS ConnHS.
Import ListNotations.
Local Open Scope Z_scope.
Import String.
Local Abbreviation b := String.list_byte_of_string (only parsing).

Definition q_abc : request := mkRequest (b "POST") (b "/") (1%nat, 1%nat) [(b "Host", b "a"); (b "Content-Length", b "3")] (b "abc") [].
Definition q_next : request := mkRequest (b "GET") (b "/") (1%nat, 1%nat) [(b "Host", b "a")] [] [].
Definition writes : list bytes := [ser q_abc; ser q_next].
Definition stream : list Z := Eval vm_compute in enc (xs writes).

(** What the client wrote are the octets that arrived in the C witness.  Its
    memory [w_mem] is not the same: nginx has overwritten octets of the
    header lines with NUL ([same_tail]). *)
Lemma same_bytes : enc (ser q_abc) = JW.w_head ++ JW.w_body /\ firstn 5 (enc (ser q_next)) = JW.w_rest /\ JW.w_used ++ firstn 53 stream = JW.w_used ++ w_here.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** From the empty line on (69), and so in the body and behind it, the memory
    holds what arrived. *)
Lemma same_tail : List.length JW.w_mem = List.length (JW.w_used ++ w_here)%list /\ skipn 69 JW.w_mem = skipn 69 (JW.w_used ++ w_here)%list /\
  skipn 71 JW.w_mem = (JW.w_body ++ JW.w_rest)%list /\ JW.w_mem <> (JW.w_used ++ w_here)%list.
Proof. repeat split; try (vm_compute; reflexivity). vm_compute. discriminate. Qed.

Local Abbreviation Star := (CStar Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep).
Local Abbreviation fresh0 := ConnWit.NgxC.fresh0.
Local Ltac norm := match goal with |- CStar _ _ _ _ _ _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (phase_norm _ _ _ _ _ _ p p'); [vm_compute; reflexivity|] end.
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].

(** From the entry of the body to the end of the POST. *)
Lemma to_end : exists s0 s1, Star (start_in JW.w_used w_here fresh0) s0 /\ ExitAt s0 JW.w_kept /\ Star s0 s1 /\
  c_ph s1 = PEnd (EAcc (JW.w_used ++ w_here) 74 JW.w_body) /\ Q.rq_keep (c_rq s1) <> 0 /\ got (c_ph s1) = got (c_ph s0).
Proof.
  do 2 eexists. split.
  { eapply CS1; [eapply SLineOk; vm_compute; reflexivity|].
    norm; eapply CS1; [host_ok|].
    norm; eapply CS1; [store|]. norm; eapply CS1; [store|].
    norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|].
    norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|]. norm. apply CS0. }
  split.
  { do 2 eexists. split; [reflexivity|]. split; [|split; [vm_compute; discriminate|vm_compute; reflexivity]].
    split; [vm_compute; split; discriminate|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; reflexivity]. }
  split.
  { eapply CS1; [eapply SClose; reflexivity|].
    norm; eapply CS1; [apply SLen; apply (BSC.LTake _ 3); vm_compute; [split; [reflexivity|discriminate]|discriminate]|].
    norm; eapply CS1; [apply SLenEnd; vm_compute; reflexivity|]. norm. apply CS0. }
  split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|vm_compute; reflexivity].
Qed.

(** The GET behind it: five octets are there, the rest is read. *)
Definition k2 : list Z := Eval vm_compute in firstn 74 JW.w_mem.
Lemma second : exists q ls tr, Star (start_in k2 JW.w_rest fresh0) (St (PEnd (EAcc (k2 ++ skipn 48 stream) (74 + (PL.blen stream - 48)) [])) q ls tr).
Proof.
  do 3 eexists.
  eapply CS1; [apply SLine; apply CL.LAgain; vm_compute; reflexivity|].
  norm; eapply CS1; [apply SLine; apply (CL.LRead _ (skipn 53 stream))|].
  norm; eapply CS1; [eapply SLineOk; vm_compute; reflexivity|].
  norm; eapply CS1; [host_ok|].
  norm; eapply CS1; [store|].
  norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|].
  norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|].
  norm; eapply CS1; [eapply SClose; reflexivity|]. norm. apply CS0.
Qed.

Theorem two_exec : exists e, e_k0 e = JW.w_used /\ e_k e = k2 /\ TwoExec Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep stream e /\
  TwoRepr (fun i => i = SI.new_request) w_calls JW.w_kept e /\ Continuous e.
Proof.
  destruct to_end as (s0 & s1 & St & Ex & Bo & E1 & Kp & G). destruct second as (q & ls & tr & Nx).
  match type of Nx with CStar _ _ _ _ _ _ _ ?s => set (s2 := s) in * end.
  exists (mkExec JW.w_used w_here fresh0 s0 s1 k2 JW.w_rest fresh0 s2). split; [reflexivity|]. split; [reflexivity|]. split; [|split; [|exact G]].
  - split; cbn [e_k0 e_w1 e_q1 e_s0 e_s1 e_k e_r e_q2 e_s2].
    + exact St.
    + destruct Ex as (h & k & E & _). exists h, k. exact E.
    + exact Bo.
    + do 3 eexists. exact E1.
    + exact Kp.
    + exact Nx.
    + do 3 eexists. reflexivity.
    + rewrite E1. exists (skipn 53 stream). vm_compute. reflexivity.
    + intros d E. change (k2 ++ skipn 48 stream = k2 ++ JW.w_rest ++ d) in E. apply app_inv_head, (f_equal (skipn 5)) in E.
      change (skipn 5 (JW.w_rest ++ d)) with d in E. exists []. rewrite <- E, <- G, E1. vm_compute. reflexivity.
  - split; cbn [e_k0 e_w1 e_q1 e_s0 e_s1 e_k e_r e_q2 e_s2].
    + exists SI.new_request. split; [reflexivity|]. repeat split.
    + reflexivity.
    + exact Ex.
    + vm_compute. reflexivity.
    + reflexivity.
    + repeat split.
Qed.

Theorem two_accepted : ser_ok q_abc = true /\ ser_ok q_next = true /\ exists e, e_k0 e = JW.w_used /\
  TwoExec Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep stream e /\ TwoRepr (fun i => i = SI.new_request) w_calls JW.w_kept e /\
  Continuous e /\ TwoJoined false q_abc q_next [] e.
Proof.
  assert (O1 : ser_ok q_abc = true) by (vm_compute; reflexivity). assert (O2 : ser_ok q_next = true) by (vm_compute; reflexivity).
  split; [exact O1|]. split; [exact O2|]. destruct two_exec as (e & K0 & _ & T & R & G). exists e. split; [exact K0|]. split; [exact T|]. split; [exact R|]. split; [exact G|].
  exact (ngx_two_requests_continuous _ (fun i X => X) w_calls (fun x B => proj1 (w_ok x B)) (fun x B => proj2 (w_ok x B)) _ _ _ _ _ _ NgxHFWitness.calls false q_abc q_next []
    O1 O2 ltac:(unfold NgxHF.Short; vm_compute; discriminate) e JW.w_kept T R G).
Qed.
