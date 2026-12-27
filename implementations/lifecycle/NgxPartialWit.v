(** * IV718: nginx in the middle of a third request

    HAProxy's octets are those of a HEAD and two POSTs.  nginx reads and
    answers the first two on one connection; each time
    [ngx_http_set_keepalive] leaves the first 20 octets of the next request
    in the buffer.  Then a third request object is there, and is observed
    in four states.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HSExec H1Ser RSer RHccI RHop2 RResp5.
From FvHttp Require HCCv1 SNTarget.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness.
From IVLife Require ConnSafe.
From IVLife Require Import HapOutput HapForward HapForwardWit HapBackConn HapBackWit HapLife HapReuse LifeHS HapMany HapServer HapServerWit HapSafe HapOrigin.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS HapToNgx HapToNgxWit.
From IVLife Require Import HapFwdRec HapFwdObs HapReads NgxReads HapFwdHops ReqProj HapReqC HapReqWit HapRelay HapRespSrc HapRelayRules HapRespObs HapRespHop4.
From IVLife Require Import RespText NgxRespGen NgxRespText NgxServed NgxRespGenWit HapRespOut NgxToClient NgxToClientWit HccMap HccView HccConn HccLife HccLifeWit CloseRules NgxClose HapClose HccClose HccCloseWit NgxJoint HapPtr HccJoint HccJointWit.
From IVLife Require NgxPartial.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd.
From IVLife Require HapNgxWit ConnWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.


Module NW := HapNgxWit.

(** ** The octets *)
Definition str4 : list Z := Eval vm_compute in enc (t_head ++ t_post ++ t_post).
Definition np : nat := Eval vm_compute in length t_post.
(** What nginx has when the third object is made. *)
Definition here4 : list Z := Eval vm_compute in firstn (n3 + np + 20) str4.
Local Abbreviation Star := (CStar Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep).
Local Abbreviation fresh0 := ConnWit.NgxC.fresh0.
Local Ltac norm := match goal with |- CStar _ _ _ _ _ _ (IVNgxCaller.St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (phase_norm _ _ _ _ _ _ p p'); [vm_compute; reflexivity|] end.
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1%Z); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1%Z); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
Local Ltac to_body := norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|]; norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|]; norm.
Local Ltac post_end := eapply CS1; [eapply SClose; reflexivity|]; norm; eapply CS1; [apply SLen; apply (BSC.LTake _ 5); vm_compute; [split; [reflexivity|discriminate]|discriminate]|];
  norm; eapply CS1; [apply SLenEnd; vm_compute; reflexivity|]; norm; apply CS0.

(** nginx has written NUL over the colons and the ends of the field lines. *)
Definition mem4 : list Z := Eval vm_compute in NW.nul_at [35; 46; 54; 59; 88; 99; 113; 125; 141; 144]%nat here4.
Definition hand4 : SpecHandoff.handoff := Eval vm_compute in SpecHandoff.mkHand mem4 (n3 + np) (skipn (n3 + np) here4) SpecRequestInit.new_request.
Definition kept4 : SpecBodyEnd.kept := Eval vm_compute in SpecBodyEnd.mkKept mem4 (n3 + np - 5) 5%Z hand4.
Definition calls4 (x : SE.kept) : Prop := x = kept3 \/ x = kept4.
Lemma ok4 x : calls4 x -> SE.kept_ok x /\ SE.kept_in x.
Proof. intros [->| ->]; (split; [split; [|split]; vm_compute; reflexivity|vm_compute; lia]). Qed.
Definition k44 : list Z := Eval vm_compute in firstn (n3 + np) mem4.
Definition r44 : list Z := Eval vm_compute in skipn (n3 + np) here4.

(** ** The second request *)
Lemma second4 : exists m s2, Star (start_in k33 r33 fresh0) m /\ ExitAt m kept4 /\ Star m s2 /\
  c_ph s2 = IVNgxCaller.PEnd (EAcc (k33 ++ skipn n3 here4) (Z.of_nat (n3 + np)) NW.body) /\ Q.rq_keep (c_rq s2) <> 0%Z /\ got (c_ph s2) = got (c_ph m).
Proof.
  do 2 eexists. split.
  { eapply CS1; [apply SLine; apply CL.LAgain; vm_compute; reflexivity|]. norm; eapply CS1; [apply SLine; apply (CL.LRead _ (skipn (n3 + 20) here4))|].
    norm; eapply CS1; [eapply SLineOk; vm_compute; reflexivity|]. norm; eapply CS1; [host_ok|]; norm; eapply CS1; [store|]; norm; eapply CS1; [store|]; norm; eapply CS1; [store|]. to_body. apply CS0. }
  split.
  { do 2 eexists. split; [reflexivity|]. split; [|split; [vm_compute; discriminate|vm_compute; reflexivity]].
    split; [vm_compute; split; discriminate|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; reflexivity]. }
  split; [post_end|]. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|vm_compute; reflexivity].
Qed.

(** ** The third *)
Inductive point := Unread | InHeader | InBody | WholeRead.
Definition gone (v : point) : nat := match v with Unread => 0 | InHeader => 20 | InBody => np - 3 | WholeRead => np end.
Definition is_past (v : point) : bool := match v with InBody | WholeRead => true | _ => false end.
Lemma third4 v : exists m s, Star (start_in k44 r44 fresh0) m /\ Star m s /\
  (if is_past v then (exists h k, c_ph m = IVNgxCaller.PClose h k) /\ m <> s else m = s /\ forall m', Star (start_in k44 r44 fresh0) m' -> Star m' s -> forall h k, c_ph m' <> IVNgxCaller.PClose h k) /\
  scan s = Some (Z.of_nat (n3 + np + gone v)) /\ NgxPartial.Counted s /\ exists d, got (c_ph s) = k44 ++ r44 ++ d /\ exists z, str4 = here4 ++ d ++ z.
Proof.
  assert (Early : forall s, (match c_ph s with IVNgxCaller.PLine _ => True | _ => False end) -> forall m', Star m' s -> forall h k, c_ph m' <> IVNgxCaller.PClose h k).
  { intros s P m' R h k E. destruct R as [s|m1 m2 s X R]; [rewrite E in P; exact P|]. pose proof (in_body_star _ _ _ _ _ _ _ _ _ R (enters _ _ _ _ _ _ _ _ _ _ E X)) as (_ & N). destruct (c_ph s); try contradiction. }
  destruct v; cbn [is_past gone].
  - do 2 eexists. split; [apply CS0|]. split; [apply CS0|]. split; [split; [reflexivity|intros m' _ R; refine (Early _ _ m' R); exact I]|]. split; [vm_compute; reflexivity|]. split; [exact I|]. exists []. split; [vm_compute; reflexivity|]. exists (skipn (n3 + np + 20) str4). vm_compute. reflexivity.
  - eexists. eexists. split; [eapply CS1; [apply SLine; apply CL.LAgain; vm_compute; reflexivity|]; norm; apply CS0|]. split; [apply CS0|]. split; [split; [reflexivity|intros m' _ R; refine (Early _ _ m' R); exact I]|]. split; [vm_compute; reflexivity|]. split; [exact I|]. exists []. split; [vm_compute; reflexivity|]. exists (skipn (n3 + np + 20) str4). vm_compute. reflexivity.
  - do 2 eexists. split.
    { eapply CS1; [apply SLine; apply CL.LAgain; vm_compute; reflexivity|]. norm; eapply CS1; [apply SLine; apply (CL.LRead _ (firstn (np - 23) (skipn (n3 + np + 20) str4)))|].
      norm; eapply CS1; [eapply SLineOk; vm_compute; reflexivity|]. norm; eapply CS1; [host_ok|]; norm; eapply CS1; [store|]; norm; eapply CS1; [store|]; norm; eapply CS1; [store|]. to_body. apply CS0. }
    split; [eapply CS1; [eapply SClose; reflexivity|]; norm; eapply CS1; [apply SLen; apply (BSC.LTake _ 2); vm_compute; [split; [reflexivity|discriminate]|discriminate]|]; norm; apply CS0|].
    split; [split; [do 2 eexists; reflexivity|discriminate]|]. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|]. exists (firstn (np - 23) (skipn (n3 + np + 20) str4)). split; [vm_compute; reflexivity|]. exists (skipn (n3 + 2 * np - 3) str4). vm_compute. reflexivity.
  - do 2 eexists. split.
    { eapply CS1; [apply SLine; apply CL.LAgain; vm_compute; reflexivity|]. norm; eapply CS1; [apply SLine; apply (CL.LRead _ (skipn (n3 + np + 20) str4))|].
      norm; eapply CS1; [eapply SLineOk; vm_compute; reflexivity|]. norm; eapply CS1; [host_ok|]; norm; eapply CS1; [store|]; norm; eapply CS1; [store|]; norm; eapply CS1; [store|]. to_body. apply CS0. }
    split; [post_end|]. split; [split; [do 2 eexists; reflexivity|discriminate]|]. split; [vm_compute; reflexivity|]. split; [exact I|]. exists (skipn (n3 + np + 20) str4). split; [vm_compute; reflexivity|]. exists []. vm_compute. reflexivity.
Qed.

(** ** The object *)
Local Abbreviation jrun4 := (jrun Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (fun i => i = SI.new_request) calls4 []).
(** An object that begins on what the last one left can be taken to any
    state of the caller that is no refusal. *)
Lemma opened (a : nat) x g w ls s d m s1 : jrun4 (J None (Some x) [] false g w ls) -> Begins (fun i => i = SI.new_request) [] (Some x) s d -> Star s m -> Star m s1 -> scan s1 <> None ->
  ((exists h k, c_ph m = IVNgxCaller.PClose h k) /\ m <> s1 \/ m = s1 /\ forall m', Star s m' -> Star m' s1 -> forall h k, c_ph m' <> IVNgxCaller.PClose h k) ->
  exists o e, got (c_ph s1) = got (c_ph s) ++ e /\ o_req o = s1 /\ o_beg o = s /\ o_left o = true /\ jrun4 (J (Some o) (Some x) [] false (g ++ d ++ e) w ls).
Proof.
  intros J B R0 R1 Sc Cs. pose proof (JRS _ _ _ _ _ _ _ _ _ _ _ J (JNew _ _ _ _ _ _ _ _ _ _ _ _ _ _ a s d B)) as J1.
  destruct Cs as [((h & k & E0) & Ne)|(Em & Np)].
  - assert (N1 : forall m', Star s m' -> Star m' m -> m' = m \/ forall h k, c_ph m' <> IVNgxCaller.PClose h k).
    { intros m' _ R. destruct (head_only _ _ _ _ _ _ _ _ _ _ R E0) as [Q|(? & _ & _ & N)]; auto. }
    destruct (lets _ _ _ _ _ _ _ _ _ s m R0 (Obj a s false true false [] false s None ([] ++ g ++ d)) _ _ (g ++ d) w ls eq_refl N1 J1) as (e0 & G0 & J2).
    destruct R1 as [m|m s' s1 X R1]; [contradiction Ne; reflexivity|]. pose proof (enters _ _ _ _ _ _ _ _ _ _ E0 X) as Ib. destruct m as [ph q lh tr]. cbn [c_ph] in E0. subst ph.
    assert (Es : exists r, gKeep (Q.ka_of q) r /\ s' = IVNgxCaller.St (IVNgxCaller.body_of q h k) (with_keep q r) lh (tr ++ [CaClose])).
    { inversion X; subst; [eexists; split; [eassumption|reflexivity]|]. exfalso. inversion R1 as [z E1 E2|z z' z3 X2 _]; subst; [exact (Sc eq_refl)|exact (end_stuck _ _ _ _ _ _ _ _ _ _ _ X2)]. }
    destruct Es as (r & Kr & Es).
    cbn [with_req o_adr o_hand o_left o_sent o_rest o_keep o_beg o_at o_tb] in J2. unfold with_req in J2. cbn [o_adr o_hand o_left o_sent o_rest o_keep o_beg o_at o_tb] in J2.
    pose proof (JRS _ _ _ _ _ _ _ _ _ _ _ J2 (JHand _ _ _ _ _ _ _ _ _ a h k q lh tr true false [] false s None _ _ _ _ _ _ r Kr)) as J3. rewrite <- Es in J3.
    assert (Gs : got (c_ph s') = HSC.h_w h) by (rewrite Es; cbn [c_ph]; unfold IVNgxCaller.body_of; destruct (_ =? 1)%Z; [reflexivity|]; destruct (_ <? 0)%Z; reflexivity).
    assert (N2 : forall m', Star s' m' -> Star m' s1 -> m' = s1 \/ forall h k, c_ph m' <> IVNgxCaller.PClose h k).
    { intros m' R _. right. intros h1 k1 Q. destruct (in_body_star _ _ _ _ _ _ _ _ _ R Ib) as (_ & N). rewrite Q in N. exact N. }
    destruct (lets _ _ _ _ _ _ _ _ _ s' s1 R1 (Obj a s' true true false [] (negb (r =? 0)%Z) s (Some (IVNgxCaller.St (IVNgxCaller.PClose h k) q lh tr)) ([] ++ g ++ d)) _ _ ((g ++ d) ++ e0) w ls eq_refl N2 J3) as (e1 & G1 & J4).
    exists (with_req (Obj a s' true true false [] (negb (r =? 0)%Z) s (Some (IVNgxCaller.St (IVNgxCaller.PClose h k) q lh tr)) ([] ++ g ++ d)) s1), (e0 ++ e1).
    split; [rewrite G1, Gs; cbn [c_ph got] in G0; rewrite G0, app_assoc; reflexivity|]. repeat (split; [reflexivity|]). rewrite !app_assoc in *. exact J4.
  - subst m. assert (N1 : forall m', Star s m' -> Star m' s1 -> m' = s1 \/ forall h k, c_ph m' <> IVNgxCaller.PClose h k) by (intros m' A1 A2; right; exact (Np m' A1 A2)).
    destruct (lets _ _ _ _ _ _ _ _ _ s s1 R0 (Obj a s false true false [] false s None ([] ++ g ++ d)) _ _ (g ++ d) w ls eq_refl N1 J1) as (e0 & G0 & J2).
    exists (with_req (Obj a s false true false [] false s None ([] ++ g ++ d)) s1), e0. split; [exact G0|]. repeat (split; [reflexivity|]). rewrite (app_assoc g d e0). exact J2.
Qed.

(** ** The run *)
Definition ngx_at (v : point) : option (nat * nat) := match v with Unread => None | _ => Some (n3 + np, n3 + np + gone v) end.
Theorem ngx_third : exists e, TwoExec Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep str4 e /\ TwoRepr (fun i => i = SI.new_request) calls4 kept3 e /\ Continuous e /\
  forall d1 d2, Held (e_s1 e) d1 -> Held (e_s2 e) d2 -> req_method d1 = m_head -> req_method d2 = m_post -> forall v, exists j, jrun4 j /\ length (j_lives j) = 2 /\
    j_wire j = nhd ++ nt true /\ (exists z, str4 = j_got j ++ z) /\ n3 + np + 20 <= length (j_got j) /\ NgxPartial.Going j /\ NgxPartial.ngx_ip j = ngx_at v.
Proof.
  destruct first3 as (s0 & s1 & S0 & Ex & Bo & E1 & Kp & G). destruct second4 as (m & s2 & N1 & Ex2 & N2 & E2 & K2 & G2).
  exists (mkExec [] here3 fresh0 s0 s1 k33 r33 fresh0 s2). split; [|split; [|split; [exact G|]]].
  - split; cbn [e_k0 e_w1 e_q1 e_s0 e_s1 e_k e_r e_q2 e_s2].
    + exact S0.
    + destruct Ex as (h1 & k1 & E & _). exists h1, k1. exact E.
    + exact Bo.
    + do 3 eexists. exact E1.
    + exact Kp.
    + exact (cstar_trans _ _ _ _ _ _ _ _ _ N1 N2).
    + do 3 eexists. exact E2.
    + rewrite E1. exists (skipn (n3 + 20) str4). vm_compute. reflexivity.
    + intros d E. rewrite E2 in E. change (k33 ++ skipn n3 here4 = k33 ++ r33 ++ d) in E. apply app_inv_head, (f_equal (skipn 20)) in E.
      change (skipn 20 (r33 ++ d)) with d in E. exists (skipn (n3 + np + 20) str4). rewrite <- E, <- G, E1. vm_compute. reflexivity.
  - split; cbn [e_k0 e_w1 e_q1 e_s0 e_s1 e_k e_r e_q2 e_s2].
    + exists SI.new_request. split; [reflexivity|]. repeat split.
    + left. reflexivity.
    + exact Ex.
    + vm_compute. reflexivity.
    + reflexivity.
    + repeat split.
  - cbn [e_s1 e_s2]. intros d1 d2 H1 H2 M1 M2 v.
    destruct (one_life Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (fun i => i = SI.new_request) calls4 [] 7 None [] [] [] [] (start_in [] here3 fresh0) here3 s0 s1 (JR0 _ _ _ _ _ _ _ _ _)) as (e1 & Q1 & J1);
      [apply (BFirst _ _ SI.new_request); [reflexivity|repeat split]|exact S0|destruct Ex as (h1 & k1 & E & _); eauto|exact Bo|do 3 eexists; exact E1|]. cbn [app] in J1.
    replace (negb (Q.rq_keep (c_rq s1) =? 0)%Z) with true in J1 by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Kp).
    pose proof (JRS _ _ _ _ _ _ _ _ _ _ _ (answered _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rep true) J1 H1 (rep_ok true) eq_refl) (JKeep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ kept3 (or_introl eq_refl) Ex G)) as J2. cbn [app] in J2.
    destruct (one_life _ _ _ _ _ _ _ _ _ 7 _ _ _ _ _ (start_in k33 r33 fresh0) [] m s2 J2) as (e2 & Q2 & J3);
      [apply (BLater _ _ kept3); repeat split|exact N1|destruct Ex2 as (h1 & k1 & E & _); eauto|exact N2|do 3 eexists; exact E2|]. cbn [app] in J3.
    replace (negb (Q.rq_keep (c_rq s2) =? 0)%Z) with true in J3 by (symmetry; apply negb_true_iff, Z.eqb_neq; exact K2).
    pose proof (JRS _ _ _ _ _ _ _ _ _ _ _ (answered _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rep true) J3 H2 (rep_ok true) eq_refl) (JKeep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ kept4 (or_intror eq_refl) Ex2 G2)) as J4. cbn [app] in J4.
    assert (T1 : here3 ++ e1 = here3). { rewrite E1 in Q1. cbn in Q1. change (here3 = here3 ++ e1) in Q1. symmetry. exact Q1. }
    assert (T2 : r33 ++ e2 = skipn n3 here4). { rewrite E2 in Q2. change (k33 ++ skipn n3 here4 = (k33 ++ r33) ++ e2) in Q2. rewrite <- app_assoc in Q2. apply app_inv_head in Q2. symmetry. exact Q2. }
    assert (T3 : (here3 ++ e1) ++ e2 = here4). { rewrite T1. change here3 with (firstn n3 here4 ++ r33). rewrite <- app_assoc, T2. apply firstn_skipn. }
    rewrite M1, M2 in J4. fold nhd in J4. fold (nt true) in J4.
    destruct (third4 v) as (m3 & s3 & R0 & R1 & Cs & Sc & Ct & d & Gd & z & Ez).
    assert (B4 : Begins (fun i => i = SI.new_request) [] (Some kept4) (start_in k44 r44 fresh0) []) by (apply (BLater _ _ kept4); repeat split).
    destruct (opened 7 kept4 _ _ _ _ _ m3 s3 J4 B4 R0 R1) as (o & e & Q3 & Oq & Ob & Ol & J5).
    { rewrite Sc. discriminate. } { destruct (is_past v); [left; exact Cs|right; exact Cs]. }
    assert (Td : e = d). { rewrite Gd in Q3. change (k44 ++ r44 ++ d = (k44 ++ r44) ++ e) in Q3. rewrite app_assoc in Q3. apply app_inv_head in Q3. symmetry. exact Q3. } subst e.
    cbn [app] in J5. rewrite T3 in J5.
    eexists. split; [exact J5|]. cbn [j_lives j_wire j_got length]. split; [reflexivity|]. split; [reflexivity|]. split; [exists z; rewrite <- app_assoc; exact Ez|].
    split; [rewrite length_app; change (length here4) with (n3 + np + 20); lia|].
    split; [intros o' Eo _; injection Eo as <-; rewrite Oq, Sc; split; [discriminate|exact Ct]|].
    unfold NgxPartial.ngx_ip. cbn [j_cur j_got]. rewrite Ol.
    assert (Tk : NgxPartial.taken o = gone v). { unfold NgxPartial.taken. rewrite Ob, Oq, Sc. change (scan (start_in k44 r44 fresh0)) with (Some (Z.of_nat (n3 + np))). cbv beta iota. rewrite (Nat2Z.inj_add (n3 + np)). generalize (Z.of_nat (n3 + np)) (gone v). clear. intros x y. lia. }
    assert (Gv : length (here4 ++ d) - NgxPartial.given o = n3 + np).
    { unfold NgxPartial.given. rewrite Ob, Oq, Gd. change (scan (start_in k44 r44 fresh0)) with (Some (Z.of_nat (n3 + np))). rewrite !length_app. change (length here4) with (n3 + np + 20). change (length k44) with (n3 + np). change (length r44) with 20. rewrite Nat2Z.id. generalize (n3 + np) (length d). clear. intros x y. lia. }
    rewrite Tk, Gv. destruct v; reflexivity.
Qed.
