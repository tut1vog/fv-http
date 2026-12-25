(** * IV259: a request with a body, behind another one in the buffer, computed

    The buffer of [SpecJoinWit]: 27 octets of the request before, then a
    POST with the body [abc], then [GET /] of a third request.

    - [to_empty]: from [start_in w_used ...], which is not the start of the
      buffer, the caller runs to the empty line, and there [w_kept] is a
      record of the buffer in memory ([NgxExit.ExitAt]): the same bytes
      behind the empty line, other ones before it (nginx's NULs);
    - [joined]: so [NgxExit.request_next] applies: the request ends with the
      body [abc]; it is a request on its own octets; and the next one begins
      at 77 of the same buffer on [GET /], with the fields of a new request.

    [w_kept] is also what the C functions do on these bytes:
    [BodyWit.kept_run], [BodyWit.buf_run] in
    proofs/ngx_http_create_request-proof.  The relation [BR] of the two calls
    is therefore taken to be [w_kept] alone.  Octets and runs of models.
    No axiom. *)
From Stdlib Require String.
From Stdlib Require Import ZArith List Bool Lia.
From NginxFV Require SpecBodyEnd SpecJoin SpecJoinWit SpecNextBuf.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit.
From IVLife Require ConnWit.
Import ListNotations.
Local Open Scope Z_scope.
Module JW := NginxFV.SpecJoinWit.

Local Abbreviation Star := (CStar Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep).
Local Abbreviation fresh0 := ConnWit.NgxC.fresh0.
Local Ltac norm := match goal with |- CStar _ _ _ _ _ _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (phase_norm _ _ _ _ _ _ p p'); [vm_compute; reflexivity|] end.
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].

(** What the buffer holds of the request, and of the next one. *)
Definition w_here : list Z := Eval vm_compute in JW.w_head ++ JW.w_body ++ JW.w_rest.

Lemma to_empty : exists s0, Star (start_in JW.w_used w_here fresh0) s0 /\ ExitAt s0 JW.w_kept /\ exists r, gKeep (Q.ka_of (c_rq s0)) r /\ r <> 0.
Proof.
  eexists. split.
  { eapply CS1; [eapply SLineOk; vm_compute; reflexivity|].
    norm; eapply CS1; [host_ok|].
    norm; eapply CS1; [store|]. norm; eapply CS1; [store|].
    norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|].
    norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|]. norm. apply CS0. }
  split.
  - do 2 eexists. split; [reflexivity|]. split; [|split; [vm_compute; discriminate|vm_compute; reflexivity]].
    split; [vm_compute; split; discriminate|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; reflexivity].
  - eexists. split; [reflexivity|vm_compute; discriminate].
Qed.

(** The calls of [w_kept], and no others. *)
Definition w_calls (x : SE.kept) : Prop := x = JW.w_kept.

Lemma w_ok x : w_calls x -> SE.kept_ok x /\ SE.kept_in x.
Proof. intros ->. split; [split; [|split]; vm_compute; reflexivity|vm_compute; lia]. Qed.

Theorem joined :
  exists s0 s1 W pos q1 t, Star (start_in JW.w_used w_here fresh0) s0 /\ ExitAt s0 JW.w_kept /\
    Star (start_in JW.w_used w_here fresh0) s1 /\ c_ph s1 = PEnd (EAcc W pos JW.w_body) /\ skipn (Z.to_nat pos) W = JW.w_rest /\
    Star (start w_here fresh0) t /\ srel JW.w_used s1 t /\ Q.Fresh q1 /\
    ReuseIn (firstn 77 JW.w_mem) s1 (start_in (firstn 77 JW.w_mem) JW.w_rest q1).
Proof.
  destruct to_empty as (s0 & St & Ex & r & Kr & R0).
  assert (F0 : Q.Fresh fresh0) by (constructor; reflexivity).
  destruct (request_next _ _ _ _ _ _ w_calls (fun x B => proj1 (w_ok x B)) (fun x B => proj2 (w_ok x B)) JW.w_used w_here fresh0 s0 JW.w_kept r fresh0 F0 St eq_refl Ex Kr R0) as (s1 & W & pos & t & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  { repeat split. }
  cbv zeta in A7. rewrite A6 in A7. exists s0, s1, W, pos, fresh0, t.
  split; [exact St|]. split; [exact Ex|]. split; [exact A1|]. split; [exact A2|]. split; [exact A6|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|exact A7].
Qed.
