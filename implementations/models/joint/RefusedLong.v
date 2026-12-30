(** * DELTA57: a request that the proxy takes and the origin refuses, side by side

    The client's request is a GET with Host and one more line: "x:", 8188
    octets, CRLF, together 8192 octets ([lengths]).  nginx as a proxy takes it:
    the line and its end fit into one large buffer (8192 octets by default).
    It writes the name, a colon, a space, the value: 8193 octets
    ([ngx_http_proxy_create_request]).  nginx as an origin has the same limit,
    and with 8192 octets of this line and no end of it the buffer is full:
    400 ([RfBig], NGX_HTTP_REQUEST_HEADER_TOO_LARGE).

    - [proxy_reads]: the proxy's client side reads the request whole, and what
      it writes for it is [up];
    - [origin_declines]: the origin, with [some] of [up], refuses.
    Both callers are run by computation; [RefusedRun] joins them.  Nothing
    here is a rule: the rules are those of [NgxRefuse].  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer FwdSer Pair.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecJoin SpecJoinWit SpecChunked.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal NgxRefuse NgxRefuseNormal.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyNormal NgxProxyVersions.
From DMJoint Require RoleRun NgxReadsAs ReqMade ReqAgree RespAgree PairRun Refused RefusedReads.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module X := DMNgxProxy.NgxProxy.
Module XF := DMNgxProxy.NgxProxyFacts.
Module XN := DMNgxProxy.NgxProxyNormal.
Module XV := DMNgxProxy.NgxProxyVersions.
Local Abbreviation Clo := IVNgxCaller.PClose.

Definition fill : nat := 8188.
Definition cline : list Z := [120; 58]%Z ++ repeat 118%Z fill ++ [13; 10]%Z.
Definition creq : list Z := SW.line "GET / HTTP/1.1" ++ SW.field "Host" " backend" ++ cline ++ [13; 10]%Z.
Definition uline : list Z := [120; 58; 32]%Z ++ repeat 118%Z fill ++ [13; 10]%Z.
Definition front : list Z := SW.line "GET / HTTP/1.1" ++ SW.field "Host" " backend".
Definition up : bytes := zoct (front ++ uline ++ [13; 10]%Z).
Definition gline : lobs := mkLobs 2 (RL.str "GET") 1001 (RL.str "/") (RL.str "/").

Lemma lengths : List.length cline = 8192 /\ List.length uline = 8193. Proof. vm_compute. auto. Qed.

Local Ltac norm := match goal with |- quiet _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (quiet_norm _ p p'); [vm_compute; reflexivity|] end.
Local Tactic Notation "step" tactic3(t) := norm; eapply Q1; [t|intros ? ?; discriminate|vm_compute; reflexivity|].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [apply HK.HpNone; left; vm_compute; reflexivity|vm_compute; discriminate].

Local Ltac lined := do 3 eexists; split; [eapply ST.SpOrigin; vm_compute; [discriminate|reflexivity|reflexivity|reflexivity]|vm_compute; reflexivity].
Definition hostb : bytes := PairRun.hostb.
Definition cls : list S.line := [(SW.codes "Host", SW.codes "backend"); ([120], repeat 118 fill)%Z].
Definition cstart : cst := start_in [] creq fresh0.
(** The proxy reads the request whole: its long line has 8192 octets. *)
Lemma proxy_reads : exists m0 s1, let o := Obj s1 true false false [] false true cstart (Some m0) creq in let l := Life cstart m0 s1 creq creq in
  sides cdw s0 (N (Some o) None [] false creq [] false kback [l] [] []) /\ Meth s1 XV.get /\ LineShown (c_rq s1) gline /\ X.up_text (ReqLineStep.zs hostb) o up /\ whole s1 /\ c_ls s1 = cls.
Proof.
  assert (A : exists h k q lh tr, quiet Quick cstart (St (Clo h k) q lh tr) /\ gKeep (Q.ka_of q) 1%Z /\ let s1 := St (body_of q h k) (with_keep q 1) lh (tr ++ [CaClose]) in whole s1 /\ Meth s1 XV.get /\ LineShown (c_rq s1) gline /\ lh = cls /\
    X.up_text (ReqLineStep.zs hostb) (Obj s1 true false false [] false true cstart (Some (St (Clo h k) q lh tr)) creq) up).
  { do 5 eexists. split.
    { unfold cstart, start_in. step (eapply SLineOk; vm_compute; reflexivity). step host_ok. step store. step store. step (eapply SEmpty; vm_compute; reflexivity).
      step (apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]). norm. apply Q0. }
    split; [vm_compute; reflexivity|]. cbv zeta. split; [do 3 eexists; vm_compute; reflexivity|].
    match goal with |- Meth ?s1 _ /\ _ => assert (Ln : LineShown (c_rq s1) gline) by lined end. split; [exists gline; split; [exact Ln|vm_compute; reflexivity]|]. split; [exact Ln|]. split; [vm_compute; reflexivity|]. exists gline. split; [exact Ln|vm_compute; reflexivity]. }
  destruct A as (h & k & q & lh & tr & Q & K & Wh & Me & Ln & Ls & Up). eexists _, _. cbv zeta. split; [exact (XV.to_handler wkept creq _ _ 1 h k q lh tr eq_refl eq_refl Q K Wh)|]. auto 6.
Qed.

(** The origin has 8192 octets of that line, which now has 8193, and no end. *)
Definition some : bytes := firstn (List.length front + 8192) up.
Definition ostart : cst := start_in [] (octz some) fresh0.
Local Tactic Notation "stepf" tactic3(t) := norm; eapply Q1; [t|split; [intros ? ?; discriminate|exact Logic.I]|vm_compute; reflexivity|].
Lemma origin_declines : exists h q ls tr s2, let s := St (PHead h) q ls tr in quiet PairRun.QuickF ostart s /\ refuses cdw s s2 400 false false /\ c_ph s2 = PEnd (EEarly (HSC.h_w h) CutCap).
Proof.
  do 5 eexists. cbv zeta. split; [|split].
  - unfold ostart, start_in. stepf (eapply SLineOk; vm_compute; reflexivity). stepf host_ok. stepf store. norm. apply Q0.
  - refine (RfBig cdw _ _ _ _ _ _ _ _ _); [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; discriminate].
  - reflexivity.
Qed.
