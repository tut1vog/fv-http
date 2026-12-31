(** * DELTA110, DELTA111: a request that no strict sender writes, and both nginx end it at one place

    One execution of the joint system of [ChunkPass].  The client sends

      GET /{a}#(0x80) HTTP/1.1
      Host: a
      X: (HTAB)(0x01)v(HTAB)

    - [not_strict] (DELTA110): neither these octets nor those that the proxy
      writes are a message of a strict sender, so the domain of the theorems
      up to DELTA-III-C has no such execution;
    - [loose_run] (DELTA111): the proxy takes the request and writes its own,
      with the target and the value as they were; the origin takes that whole,
      ends it at its last octet, and the execution is one of [WidePass]: so
      what those theorems say of it is not said of nothing.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer FwdSer Pair HFOctets.
From FvHttp Require NgxPassed Main.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecJoin SpecJoinWit SpecChunked.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxContent NgxChunk NgxBodies NgxNormal NgxChunkNormal.
From DMNgxProxy Require NgxProxy NgxProxyChunk NgxProxyVersions.
From DMJoint Require RoleRun ReqMade ReqAgree ChunkPass BodyPair WidePass PairRun ChunkRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module X := DMNgxProxy.NgxProxy.
Module Y := DMNgxProxy.NgxProxyChunk.
Module XV := DMNgxProxy.NgxProxyVersions.
Module RQ := DMJoint.ReqAgree.
Module PR := DMJoint.PairRun.
Module CX := DMJoint.ChunkRun.
Local Abbreviation Clo := IVNgxCaller.PClose.

(** ** The octets *)
Definition ltarget : list Z := [47; 123; 97; 125; 35; 128]%Z.
Definition lvalue : list Z := [9; 1; 118; 9]%Z.
Definition lreq (host : list Z) : list Z := (SW.codes "GET " ++ ltarget ++ SW.codes " HTTP/1.1" ++ [13; 10] ++ SW.codes "Host: " ++ host ++ [13; 10] ++ SW.codes "X: " ++ lvalue ++ [13; 10] ++ [13; 10])%Z.
Definition creq : list Z := Eval vm_compute in lreq (SW.codes "a").
Definition ureq : list Z := Eval vm_compute in lreq (SW.codes "backend").
Definition lline : lobs := mkLobs 2 (RL.str "GET") 1001 ltarget ltarget.

(** DELTA110 *)
Theorem not_strict : (forall a c, ~ ReqOctets strict (zoct creq) a c) /\ (forall a c, ~ ReqOctets strict (zoct ureq) a c).
Proof.
  split; intros a c (_ & R); specialize (R []); destruct (Main.spec_complete _ _ _ _ _ R) as (r & k & E & _); vm_compute in E; discriminate E.
Qed.

(** ** Each of the two reads its request *)
Local Ltac norm := match goal with |- quiet _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (quiet_norm _ p p'); [vm_compute; reflexivity|] end.
Local Tactic Notation "step" tactic3(t) := norm; eapply Q1; [t|intros ? ?; discriminate|vm_compute; reflexivity|].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [apply HK.HpNone; left; vm_compute; reflexivity|vm_compute; discriminate].
Local Ltac lined := do 3 eexists; split; [eapply ST.SpOrigin; vm_compute; [discriminate|reflexivity|reflexivity|reflexivity]|vm_compute; reflexivity].
Definition lls (host : list Z) : list S.line := [(SW.codes "Host", host); ([88]%Z, lvalue)].
Local Ltac read_all w := do 5 eexists; split;
  [ unfold start_in; step (eapply SLineOk; vm_compute; reflexivity); step host_ok; step store; step store; step (eapply SEmpty; vm_compute; reflexivity);
    step (apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]); norm; apply Q0
  | split; [vm_compute; reflexivity|]; cbv zeta; split; [do 3 eexists; vm_compute; reflexivity|]; split; [lined|]; do 3 (split; [vm_compute; reflexivity|]); split; [exists lline; split; [lined|vm_compute; reflexivity]|vm_compute; reflexivity] ].
Definition ReadAs (w : list Z) (host : list Z) : Prop := exists m0 s1, let b := start_in [] w fresh0 in
  sides cdw s0 (N (Some (Obj s1 true false false [] false true b (Some m0) w)) None [] false w [] false kback [Life b m0 s1 w w] [] []) /\
  whole s1 /\ LineShown (c_rq s1) lline /\ c_ls s1 = lls host /\ got (c_ph s1) = w /\ stands s1 = Z.of_nat (List.length w) /\
  X.up_text (ReqLineStep.zs PR.hostb) (Obj s1 true false false [] false true b (Some m0) w) (zoct ureq) /\ X.body_chunked (Obj s1 true false false [] false true b (Some m0) w) = false.
Lemma client_read : ReadAs creq (SW.codes "a").
Proof.
  assert (A : exists h k q lh tr, quiet Quick (start_in [] creq fresh0) (St (Clo h k) q lh tr) /\ gKeep (Q.ka_of q) 1%Z /\ let s1 := St (body_of q h k) (with_keep q 1) lh (tr ++ [CaClose]) in
    whole s1 /\ LineShown (c_rq s1) lline /\ c_ls s1 = lls (SW.codes "a") /\ got (c_ph s1) = creq /\ stands s1 = Z.of_nat (List.length creq) /\
    let o := Obj s1 true false false [] false true (start_in [] creq fresh0) (Some (St (Clo h k) q lh tr)) creq in X.up_text (ReqLineStep.zs PR.hostb) o (zoct ureq) /\ X.body_chunked o = false) by read_all creq.
  destruct A as (h & k & q & lh & tr & Q & K & Wh & R). eexists _, _. cbv zeta. split; [exact (XV.to_handler wkept creq _ _ 1 h k q lh tr eq_refl eq_refl Q K Wh)|auto].
Qed.
Lemma origin_read : ReadAs ureq (SW.codes "backend").
Proof.
  assert (A : exists h k q lh tr, quiet Quick (start_in [] ureq fresh0) (St (Clo h k) q lh tr) /\ gKeep (Q.ka_of q) 1%Z /\ let s1 := St (body_of q h k) (with_keep q 1) lh (tr ++ [CaClose]) in
    whole s1 /\ LineShown (c_rq s1) lline /\ c_ls s1 = lls (SW.codes "backend") /\ got (c_ph s1) = ureq /\ stands s1 = Z.of_nat (List.length ureq) /\
    let o := Obj s1 true false false [] false true (start_in [] ureq fresh0) (Some (St (Clo h k) q lh tr)) ureq in X.up_text (ReqLineStep.zs PR.hostb) o (zoct ureq) /\ X.body_chunked o = false) by read_all ureq.
  destruct A as (h & k & q & lh & tr & Q & K & Wh & R). eexists _, _. cbv zeta. split; [exact (XV.to_handler wkept ureq _ _ 1 h k q lh tr eq_refl eq_refl Q K Wh)|auto].
Qed.

(** ** The execution *)
Definition lonce (c _ x : bytes) : Prop := c = [] /\ x = zoct creq.
Local Abbreviation PX := (Y.nginx_proxy_body cdw (ReqLineStep.zs PR.hostb)).
Local Abbreviation ORG := (nginx_body cdw).
Local Abbreviation Kw := (fun x => x = wkept).
Local Abbreviation No := (fun _ : SE.copied => False).
Local Abbreviation J := (@Joint PX ORG).
(** DELTA111 *)
Theorem loose_run : exists j : joint PX ORG, jo_run PX ORG lonce [] j /\ WidePass.ChunkSized (jo_px j) /\ BodyPair.BodyDomain cdw cdw PR.hostb lonce [] j /\
  jo_client j = zoct creq /\ X.up_gives (jo_px j) = zoct ureq /\
  exists l, s_lives (jo_or j) = [l] /\ whole (l_end l) /\ LineShown (c_rq (l_end l)) lline /\ c_ls (l_end l) = lls (SW.codes "backend") /\ got (c_ph (l_end l)) = ureq /\ stands (l_end l) = Z.of_nat (List.length ureq).
Proof.
  destruct client_read as (m0 & s1 & R & Wh & Ln & Ls & _ & _ & Ut & Bc). destruct origin_read as (m0' & s1' & R' & Wh' & Ln' & Ls' & Gt' & St' & _).
  set (b := start_in [] creq fresh0) in *. set (o := Obj s1 true false false [] false true b (Some m0) creq) in *. set (n1 := N (Some o) None [] false creq [] false kback [Life b m0 s1 creq creq] [] []) in *.
  set (n2 := N _ _ _ _ _ _ _ _ _ _ _) in R'. set (up := zoct ureq). set (cl := zoct creq).
  assert (C1 : covers_down n1 cl) by (apply PR.cover_flat; vm_compute; reflexivity).
  assert (C2 : covers_down n2 up) by (apply PR.cover_flat; vm_compute; reflexivity).
  assert (Wn : CX.ReadWhole n1) by (exists o; split; [reflexivity|exact Wh]).
  set (px := X.P n1 [X.Uc [] 0 up true [X.Att 0 0 up] []] (Some (X.Tx 0 up (List.length up) (X.THead 0 false))) []).
  assert (G : CX.Moves Kw Kw No No lonce (CX.cstart Kw Kw No No) (J cl px up n2)).
  { eapply CX.moves_app; [eapply CX.MoS; [apply CX.Mo0|exact (JoClient PX ORG lonce [] X.p0 [] s0 cl (conj eq_refl eq_refl))]|].
    eapply CX.moves_app; [exact (CX.mo_sides Kw Kw No No lonce cl _ _ [] None [] [] s0 (sides_c _ _ _ R) C1 Logic.I)|].
    eapply CX.moves_app; [eapply CX.mo_proxy; [eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact Ut]|exact Wn|exact C1|exact Logic.I]|].
    eapply CX.moves_app; [eapply CX.mo_proxy; [eapply X.PConnect|exact Wn|exact C1|split; [exists []; reflexivity|constructor]]|].
    eapply CX.moves_app; [eapply CX.mo_proxy; [eapply (X.PWrite _ _ _ _ _ _ _ _ _ _ _ up); [reflexivity|reflexivity|reflexivity|discriminate|apply starts_refl]|exact Wn|exact C1|split; [exists []; reflexivity|constructor]]|].
    eapply CX.moves_app; [apply (CX.mo_net Kw Kw No No lonce _ _ [] up); exists []; reflexivity|].
    exact (CX.mo_origin Kw Kw No No lonce _ _ _ _ _ (sides_c _ _ _ R') C2). }
  pose proof (CX.moves_run _ _ _ _ _ _ _ (CX.cstart_run Kw Kw No No lonce) G) as Rn.
  assert (Co : WidePass.ChunkSized px).
  { intros a k I E T. destruct I as [<-|[]]. cbn in E. injection E as <-. exfalso. change (X.body_chunked o = true) in T. congruence. }
  exists (J cl px up n2). split; [exact Rn|]. split; [exact Co|]. split; [|split; [reflexivity|split; [reflexivity|]]].
  - apply WidePass.wide_domain; [exact PR.cdw_contracts|apply NgxPassed.passed_b_ok; vm_compute; reflexivity|split; [exact Rn|exact Co]].
  - eexists. split; [reflexivity|]. cbn [l_end]. auto.
Qed.
