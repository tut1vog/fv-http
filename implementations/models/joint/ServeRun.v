(** * DELTA-D2-C1 (file ServeRun): one origin that answers early, reads on, and
      answers again (for [pair/ServeTwo])

    Each step here is one of [NgxServe.serves] for the configuration
    "return 200": the handler calls the discarder and no reader, and its
    response has the code 200.

    - [part_answered]: of a POST with a body of two octets the head and one
      octet of the body have come.  The discarder takes that octet and waits;
      the handler gives its response, and it is sent.  The request is open and
      its body was read in part;
    - [reads_late]: then the other octet comes, the discarder ends the body,
      and the connection is kept.  A HEAD that stands behind it is read whole
      and is answered;
    - [head_answered]: a HEAD on a new connection is read whole and answered.

    The octets are chosen, the steps are those of the model; no program was
    run.  No axiom. *)
From Stdlib Require Import String ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes RSer.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecChunked SpecBodyCaller.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal NgxRefuse NgxBodies NgxChunkNormal NgxServe.
From DMNginx Require NgxChunk.
From DMNgxProxy Require NgxProxy.
From DMJoint Require Import PairRun PairTwo.
From DMJoint Require ReqAgree.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The octets, and the code *)
Definition upart : list Z := Eval vm_compute in removelast ur2.
Definition ulast : list Z := Eval vm_compute in skipn (len upart) ur2.
Definition pm : list Z := Eval vm_compute in removelast umem.
Definition phand : SH.handoff := SH.mkHand pm (len pm) [] SI.new_request.
Definition kpart : SE.kept := SE.mkKept pm (len uhead) 2 phand.
Definition cpart_ : SE.copied := SE.mkCopied [] [] phand.
Definition khead : SE.kept := Eval vm_compute in SE.mkKept (pm ++ um1) (len (pm ++ um1)) (-1) (SH.mkHand (pm ++ um1) (len (pm ++ um1)) [] SI.new_request).
Definition cds : code := Code Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (fun i => i = SI.new_request) (fun x => x = uk1) (fun x => x = cpart_) (fun _ => False) [].
Lemma cds_contracts : RQ.Contracts cds.
Proof.
  apply (RQ.Ct no_mod gHost (gCall 1001) (gDisp gT) gPrh gKeep _ _ (fun x => x = cpart_) [] (fun _ => False)); [exact (g_calls no_mod gT (S.run_table_exists no_mod))|auto|intros x ->|intros x ->|intros x ->|auto]; vm_compute; first [lia|repeat split].
Qed.

(** ** Steps in the configuration "return 200" *)
Local Abbreviation good := (fun c => In c (codes_of Returns)).
Definition gs (a b : st) : Prop := serves cds good a b /\ forall c, covers_down b c -> covers_down a c.
Inductive gos (a : st) : st -> Prop := G0 : gos a a | GS b c : gos a b -> gs b c -> gos a c.
Lemma gos_app a b c : gos a b -> gos b c -> gos a c. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma gos_one a b : gs a b -> gos a b. Proof. intros S. exact (GS _ _ _ (G0 _) S). Qed.
Lemma gs_side a b : side cds a b -> s_resp b = s_resp a -> (k_call (s_ctl a) = NotCalled -> k_call (s_ctl b) <> Inside Processed) -> gs a b.
Proof.
  intros S R K. split; [|intros c; exact (covers_less _ _ _ _ S)]. split; [exact (side_body _ _ _ S)|]. split.
  - intros h N I. destruct h; [destruct (K N I)|reflexivity].
  - intros o x _ _ E. rewrite R in E. destruct (no_add _ _ E).
  - intros x E. rewrite R in E. destruct (no_add _ _ E).
Qed.
Lemma gs_answer h m w s lf kp bg at0 tb nx out g wi t k ls E F : h <> [] -> h = resp_text m w -> resp_ok w -> In (r_code w) (codes_of Returns) -> Meth s m -> r_keep w = kp -> (lf = false -> whole s) -> (Z.of_nat (len (r_body w)) < 2 ^ 63)%Z ->
  (forall e, c_ph s <> PEnd e \/ whole s) -> k_call k = Back Discarded ->
  let a := N (Some (Obj s true lf false [] false kp bg at0 tb)) nx out false g wi t k ls E F in
  gs a (N (Some (Obj s true lf true [] false kp bg at0 tb)) nx (out ++ h) false g wi t k ls (E ++ [OutEv (now a) true h Whole]) F).
Proof.
  intros Ne Th Ok Co Mt Kp Wh Sm Ph Kc a. pose proof (NAnswer h [] false s lf kp bg at0 tb nx out g wi t k ls E F Ne) as A. cbv zeta in A. rewrite app_nil_r in A. fold a in A. split; [split|].
  - refine (NgxChunk.BOld _ _ _ (WBase _ _ _ _ (OAnswer cds _ _ h [] m w A Ok ltac:(rewrite app_nil_r; exact Th) _ Sm)) _).
    + eexists. split; [reflexivity|]. cbn [o_c o_keep o_left]. auto.
    + intros x e y Ex _ Pe _ _. cbn in Ex. injection Ex as <-. cbn [o_c] in Pe. destruct (Ph e) as [Q|(w0 & p & ou & Q)]; [contradiction|]. rewrite Pe in Q. injection Q as ->. exact Logic.I.
  - split.
    + cbn [s_ctl a]. intros h0 N I. congruence.
    + intros o x _ _ E0 _. cbn [s_resp a] in E0. apply app_inv_head in E0. injection E0 as <-. split; [exact Kc|]. exists m, w. auto.
    + intros x E0 Fi. cbn [s_resp a] in E0. apply app_inv_head in E0. injection E0 as <-. discriminate Fi.
  - intros c C. exact C.
Qed.

(** ** Reading *)
Local Ltac plain := [> assumption | reflexivity | cbn; congruence ].
Lemma gos_read a b lf sn rs mo kp bg at0 tb nx out g w t ls E F : quiet QuickF a b ->
  gos (N (Some (Obj a false lf sn rs mo kp bg at0 tb)) nx out false g w t c0 ls E F) (N (Some (Obj b false lf sn rs mo kp bg at0 tb)) nx out false g w t c0 ls E F).
Proof.
  intros R. induction R as [s|s s' s'' S P G R IH]; [apply G0|]. destruct P as (P & _). refine (gos_app _ _ _ (gos_one _ _ _) IH).
  pose proof (NRead cds s s' lf sn rs mo kp bg at0 tb nx out g w t c0 ls E F [] S P ltac:(rewrite app_nil_r; exact G) eq_refl) as Y. rewrite app_nil_r in Y. apply gs_side; [exact Y|reflexivity|discriminate].
Qed.
Lemma gos_body a b sn rs mo kp bg at0 tb nx out g w t k ls E F : quiet BodyF a b -> at_work k -> k_call k <> NotCalled -> exists F',
  lost F' = lost F /\ gos (N (Some (Obj a true true sn rs mo kp bg at0 tb)) nx out false g w t k ls E F) (N (Some (Obj b true true sn rs mo kp bg at0 tb)) nx out false g w t k ls E F').
Proof.
  intros R W Kc. revert F. induction R as [s|s s' s'' S P G R IH]; intros F; [exists F; split; [reflexivity|apply G0]|]. destruct P as ((B1 & B2 & P) & _).
  pose proof (NBody cds s s' sn rs mo kp bg at0 tb nx out g w t k ls E F [] S P ltac:(rewrite app_nil_r; exact G) B1 B2 W) as Y. rewrite app_nil_r in Y.
  match type of Y with side _ _ (N _ _ _ _ _ _ _ _ _ _ ?f) => destruct (IH f) as (F' & L & Z0) end. exists F'. split; [|refine (gos_app _ _ _ (gos_one _ _ _) Z0); apply gs_side; [exact Y|reflexivity|cbn; congruence]].
  rewrite L, !lost_app. unfold came, took. destruct (_ <? _)%Z, (_ <? _)%Z; cbn; lia.
Qed.
Definition kin : ctl := with_call c1 (Inside Discarded).
Definition kdone : ctl := ended kin.
Lemma kin_work : at_work kin. Proof. split; [split; reflexivity|left; eexists; reflexivity]. Qed.
Lemma gs_call o nx g w ls E F : o_hand o = true -> gs (N (Some o) nx [] false g w false c1 ls E F) (N (Some o) nx [] false g w false kin ls E F).
Proof. intros H. exact (gs_side _ _ (NCall cds o nx [] g w false c1 ls E F Discarded H eq_refl eq_refl) eq_refl ltac:(discriminate)). Qed.
(** From the first step on a request whose octets are all there, to the
    handler, whose discarder has read its body. *)
Theorem serves_whole a W cl p0 p l mt lh0 x m0 s1 bg tb nx g w ls E F : Read1 a W cl p0 p l mt lh0 x m0 s1 -> exists F',
  lost F' = lost F /\ gos (N (Some (Obj a false true false [] false false bg None tb)) nx [] false g w false c0 ls E F) (N (Some (Obj s1 true false false [] false true bg (Some m0) tb)) nx [] false g w false kdone (ls ++ [Life bg m0 s1 tb g]) E F').
Proof.
  intros [R1 (h & k & q & lh & tr & Em & Kr & B1 & Fc & R2) _ _ _ (ou & En) _ _ _ _]. cbv zeta in *. subst m0.
  destruct (gos_body _ _ false [] false true bg (Some (St (PClose h k) q lh tr)) tb nx [] g w false kin ls E F R2 kin_work ltac:(discriminate)) as (F' & L & Y).
  pose proof (NHandler cds h k q lh tr true false [] false false bg None tb nx [] g w false c0 ls E F 1 Kr B1 eq_refl) as Z0. cbv zeta in Z0.
  exists F'. split; [exact L|]. refine (gos_app _ _ _ (gos_read _ _ true false [] false false bg None tb nx [] g w false ls E F R1) _). refine (gos_app _ _ _ (gos_one _ _ (gs_side _ _ Z0 eq_refl ltac:(discriminate))) _).
  eapply gos_app; [apply gos_one, gs_call; reflexivity|]. refine (gos_app _ _ _ Y _).
  apply gos_one, gs_side; [|reflexivity|discriminate].
  exact (NBodyEnd cds s1 false [] false true bg (St (PClose h k) q lh tr) tb nx [] g w false kin ls E F' ltac:(do 3 eexists; exact En) kin_work).
Qed.
(** The response, and its octets on the connection. *)
Lemma whole_not_end s : (exists w p ou, c_ph s = PEnd (EAcc w p ou)) -> forall e, c_ph s <> PEnd e \/ whole s. Proof. intros W e. right. exact W. Qed.
Lemma replies h m w s lf bg at0 tb nx g wi k ls E F : h <> [] -> h = resp_text m w -> resp_ok w -> In (r_code w) (codes_of Returns) -> Meth s m -> r_keep w = true -> (lf = false -> whole s) -> (Z.of_nat (len (r_body w)) < 2 ^ 63)%Z ->
  (forall e, c_ph s <> PEnd e \/ whole s) -> k_call k = Back Discarded ->
  let a := N (Some (Obj s true lf false [] false true bg at0 tb)) nx [] false g wi false k ls E F in
  gos a (N (Some (Obj s true lf true [] false true bg at0 tb)) nx [] false g (wi ++ h) false k ls (E ++ [OutEv (now a) true h Whole]) F).
Proof.
  intros Ne Th Ok Co Mt Kp Wh Sm Ph Kc a. refine (gos_app _ _ _ (gos_one _ _ (gs_answer h m w s lf true bg at0 tb nx [] g wi false k ls E F Ne Th Ok Co Mt Kp Wh Sm Ph Kc)) _). cbn [app].
  apply gos_one, gs_side; [|reflexivity|cbn [s_ctl]; congruence]. pose proof (NSend cds (Obj s true lf true [] false true bg at0 tb) nx h [] g wi false k ls (E ++ [OutEv (now a) true h Whole]) F Ne) as Y. rewrite app_nil_r in Y. exact Y.
Qed.

(** ** A POST of which the head and one octet of the body have come *)
Local Ltac norm := match goal with |- quiet _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (quiet_norm _ p p'); [vm_compute; reflexivity|] end.
Local Tactic Notation "step" tactic3(t) := norm; eapply Q1; [t|split; [intros ? ?; discriminate|vm_compute; first [exact Logic.I|discriminate]]|vm_compute; reflexivity|].
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
Local Ltac shown := do 3 eexists; split; [eapply ST.SpOrigin; vm_compute; [discriminate|reflexivity|reflexivity|reflexivity]|vm_compute; reflexivity].
Local Ltac fin_read := [> vm_compute; reflexivity
  | do 2 eexists; split; [reflexivity|]; split; [split; vm_compute; try reflexivity; repeat split; discriminate|]; split; [vm_compute; discriminate|vm_compute; reflexivity]
  | vm_compute; reflexivity | eexists; vm_compute; reflexivity | split; vm_compute; reflexivity | eexists; split; [shown|vm_compute; reflexivity] | shown | vm_compute; reflexivity ].
Local Ltac prh := step (eapply SEmpty; vm_compute; reflexivity); step (apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]); norm; apply Q0.
Local Ltac whole_head := do 5 eexists; split; [reflexivity|]; split; [vm_compute; reflexivity|]; cbv zeta; split; [exact Logic.I|]; split; [exact Logic.I|]; norm; apply Q0.
Local Ltac body_ok := split; [split; [exact Logic.I|split; [exact Logic.I|intros ? ?; discriminate]]|vm_compute; first [exact Logic.I|discriminate]].

(** The places in the body: nothing read, one octet, and one with the other
    there. *)
Definition l_new : BSC.lcfg := BSC.LC upart 0 (zlen uhead) 2 [].
Definition l_mid : BSC.lcfg := BSC.LC upart 0 (zlen uhead + 1) 1 [104]%Z.
Definition l_more : BSC.lcfg := BSC.LC (upart ++ ulast) 0 (zlen uhead + 1) 1 [104]%Z.
Lemma part_head : exists h k q lh tr, quiet QuickF (start_in [] upart fresh0) (St (PClose h k) q lh tr) /\ got (PClose h k) = upart /\ gKeep (Q.ka_of q) 1%Z /\ Left (St (PClose h k) q lh tr) kpart /\
  body_of q h k = PLen l_new /\ (forall p r t, Meth (St p (with_keep q r) lh t) wpost).
Proof.
  do 5 eexists. split.
  { unfold start_in. step (eapply SLineOk; vm_compute; reflexivity). step host_ok. step store. step store. prh. }
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split.
  { do 2 eexists. split; [reflexivity|]. split; [split; vm_compute; try reflexivity; repeat split; discriminate|]. split; [vm_compute; discriminate|vm_compute; reflexivity]. }
  split; [vm_compute; reflexivity|]. intros p r t. eexists. split; [shown|vm_compute; reflexivity].
Qed.
Lemma to_mid : BSC.LStep l_new l_mid.
Proof. refine (BSC.LTake l_new 1 _ _); vm_compute; [split; [reflexivity|discriminate]|discriminate]. Qed.
(** The octet was taken by the discarder. *)
Definition Fpart : list oct_ev := Eval vm_compute in came (zlen upart) (zlen upart) ++ took 0 Discarded (zlen uhead) (zlen uhead + 1).
Lemma to_whole q lh tr : quiet BodyF (St (PLen l_more) q lh tr) (St (PEnd (EAcc ur2 (zlen ur2) [104; 105]%Z)) q lh tr).
Proof.
  eapply Q1; [apply SLen; apply (BSC.LTake _ 1); vm_compute; [split; [reflexivity|discriminate]|discriminate]|body_ok|vm_compute; reflexivity|].
  norm. eapply Q1; [apply SLenEnd; vm_compute; reflexivity|body_ok|vm_compute; reflexivity|]. norm. apply Q0.
Qed.
Lemma u_behind_part : exists m0 s1, Read1 (more_in pm ur1) (pm ++ ur1) (-1) (zlen pm + zlen ur1) (zlen pm + zlen ur1) lhead mhead uhosts khead m0 s1.
Proof.
  do 2 eexists. split.
  { unfold more_in. step (eapply SLineOk; vm_compute; reflexivity). step host_ok. step store. prh. }
  { whole_head. }
  all: fin_read.
Qed.

(** The discarder waits for more, and the handler goes on. *)
Definition kwait : ctl := again kin Discarded.
Definition ev0 : out_ev := OutEv 0 true wtext Whole.
Definition part_state (m0 : cst) (q : Q.req) (lh : list S.line) (tr : list call) (sn : bool) (w : bytes) (E : list out_ev) (F : list oct_ev) : st :=
  N (Some (Obj (St (PLen l_mid) q lh tr) true true sn [] false true (start_in [] upart fresh0) (Some m0) upart)) None [] false upart w false kwait [] E F.
Theorem part_answered : exists m0 q lh tr, Left m0 kpart /\ got (c_ph m0) = upart /\ (forall p t, Meth (St p q lh t) wpost) /\
  gos s0 (part_state m0 q lh tr false [] [] Fpart) /\ gos (part_state m0 q lh tr false [] [] Fpart) (part_state m0 q lh tr true wtext [ev0] Fpart).
Proof.
  destruct part_head as (h & k & q & lh & tr & R & G & Kr & Lf & Bo & Mt). set (m0 := St (PClose h k) q lh tr) in *. set (b0 := start_in [] upart fresh0) in *.
  pose proof (NBody cds (St (PLen l_new) (with_keep q 1) lh (tr ++ [CaClose])) (St (PLen l_mid) (with_keep q 1) lh (tr ++ [CaClose])) false [] false true b0 (Some m0) upart None [] upart [] false kin [] [] [] [] (SLen _ _ _ _ _ _ _ _ _ _ _ to_mid) ltac:(intros ? ?; discriminate) ltac:(rewrite app_nil_r; reflexivity) Logic.I Logic.I kin_work) as Y.
  pose proof (NHandler cds h k q lh tr true false [] false false b0 None upart None [] upart [] false c0 [] [] [] 1 Kr) as Z0. cbv zeta in Z0. rewrite Bo in Z0. specialize (Z0 Logic.I eq_refl).
  exists m0, (with_keep q 1), lh, (tr ++ [CaClose]). split; [exact Lf|]. split; [exact G|]. split; [intros p t; apply Mt|]. split.
  - eapply gos_app; [apply gos_one, gs_side; [exact (NNew cds None [] [] [] false c0 [] [] [] (start_in [] upart fresh0) upart (StFirst cds SI.new_request fresh0 upart eq_refl ltac:(repeat split)) eq_refl)|reflexivity|discriminate]|].
    refine (gos_app _ _ _ (gos_read _ _ true false [] false false b0 None upart None [] upart [] false [] [] [] R) _). refine (gos_app _ _ _ (gos_one _ _ (gs_side _ _ Z0 eq_refl ltac:(discriminate))) _).
    eapply gos_app; [apply gos_one, gs_call; reflexivity|]. refine (gos_app _ _ _ (gos_one _ _ (gs_side _ _ Y eq_refl ltac:(discriminate))) _).
    apply gos_one, gs_side; [|reflexivity|discriminate]. apply (NAgain cds); [vm_compute; reflexivity|reflexivity].
  - exact (replies wtext wpost wresp (St (PLen l_mid) (with_keep q 1) lh (tr ++ [CaClose])) true b0 (Some m0) upart None upart [] kwait [] [] Fpart ltac:(discriminate) ltac:(vm_compute; reflexivity) wresp_ok ltac:(cbn; auto) (Mt _ _ _) eq_refl ltac:(discriminate) ltac:(vm_compute; reflexivity) ltac:(intros e; left; discriminate) eq_refl).
Qed.

(** ** The rest of it, and the HEAD behind *)
(** The discarder reads the other octet, and leaves nothing behind it. *)
Lemma part_later : Later (fun x => x = cpart_) kpart ulast.
Proof.
  exists cpart_, (Rst [] true [] 0 [104; 105]%Z [105]%Z). split; [reflexivity|]. split; [|vm_compute; repeat split].
  change (skipn (SE.kp_head kpart) (SE.kp_parsed kpart)) with [104]%Z. change (SE.kp_body kpart) with 2%Z.
  eapply RRS; [eapply RRS; [eapply RRS; [apply RR0|]|]|].
  - exact (RIn [104]%Z [] 2 [] []).
  - exact (RRecv [] [] 1 [104]%Z [] [105]%Z eq_refl ltac:(discriminate)).
  - exact (RTake [] [105]%Z 1 [104]%Z [105]%Z).
Qed.
Definition late_state (w : cst) (v : cst) (l0 l1 : life) (F : list oct_ev) : st :=
  N (Some (Obj w true false true [] false true (anew pm) (Some v) ur2)) (Some kpart) [] false (ur2 ++ ur1) (wtext ++ wdown) false kdone [l0; l1] [ev0; OutEv 1 true wdown Whole] F.
Theorem reads_late m0 q lh tr F : Left m0 kpart -> got (c_ph m0) = upart -> lost F = 0%Z -> exists v w l0 l1 F', lost F' = 0%Z /\ whole (l_end l0) /\ whole (l_end l1) /\ Meth (l_end l1) mhead /\
  gos (part_state m0 q lh tr true wtext [ev0] F) (late_state w v l0 l1 F').
Proof.
  intros Lf G L0. destruct u_behind_part as (v & w & U). set (b0 := start_in [] upart fresh0). set (s1 := St (PLen l_mid) q lh tr). set (s2 := St (PLen l_more) q lh tr). set (s3 := St (PEnd (EAcc ur2 (zlen ur2) [104; 105]%Z)) q lh tr).
  set (kf := final kwait false (k_open kwait)). assert (Wk : at_work kf) by (split; [split; reflexivity|right; left; reflexivity]).
  pose proof (NBody cds s1 s2 true [] false true b0 (Some m0) upart None [] upart wtext false kf [] [ev0] F ulast ltac:(apply SLen; exact (BSC.LRead l_mid ulast)) ltac:(intros ? ?; discriminate) eq_refl Logic.I Logic.I Wk) as Y1.
  match type of Y1 with side _ _ (N _ _ _ _ _ _ _ _ _ _ ?f) => set (F1 := f) in * end. assert (L1 : lost F1 = 0%Z) by (unfold F1; rewrite !lost_app, L0; vm_compute; reflexivity).
  destruct (gos_body _ _ true [] false true b0 (Some m0) upart None [] (upart ++ ulast) wtext false kf [] [ev0] F1 (to_whole q lh tr) Wk ltac:(discriminate)) as (F2 & L2 & Y2). set (l0 := Life b0 m0 s3 upart ur2).
  destruct (serves_whole _ _ _ _ _ _ _ _ _ _ _ (anew pm) ur2 (Some kpart) (ur2 ++ ur1) wtext [l0] [ev0] (F2 ++ [Kept 0]) U) as (F3 & L3 & Y3).
  destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ U) as (ou & En). set (l1 := Life (anew pm) v w ur2 (ur2 ++ ur1)) in *.
  exists v, w, l0, l1, F3. split; [rewrite L3, lost_app, L2, L1; reflexivity|]. split; [do 3 eexists; reflexivity|]. split; [do 3 eexists; exact En|]. split; [exact (r1_meth _ _ _ _ _ _ _ _ _ _ _ U)|].
  eapply gos_app; [apply gos_one, gs_side; [apply (NFinResp cds); [reflexivity|discriminate|discriminate]|reflexivity|discriminate]|]. fold kf b0 s1.
  eapply gos_app; [exact (gos_one _ _ (gs_side _ _ Y1 eq_refl ltac:(discriminate)))|]. eapply gos_app; [exact Y2|].
  eapply gos_app; [apply gos_one, gs_side; [refine (NBodyEnd cds s3 true [] false true b0 m0 upart None [] (upart ++ ulast) wtext false kf [] [ev0] F2 _ Wk); do 3 eexists; reflexivity|reflexivity|discriminate]|].
  eapply gos_app; [apply gos_one, gs_side; [apply (NFinDrop cds); reflexivity|reflexivity|discriminate]|].
  eapply gos_app; [apply gos_one, gs_side; [refine (NKeepLate cds s3 b0 m0 upart None (upart ++ ulast) wtext false (final (ended kf) (k_resp (ended kf)) false) [l0] [ev0] F2 kpart ulast Lf _ _ eq_refl eq_refl eq_refl eq_refl)|reflexivity|discriminate]|].
  - rewrite G. reflexivity.
  - exact part_later.
  - change (ur2 ++ ur1) with ((upart ++ ulast) ++ ur1) in Y3. change (upart ++ ulast) with ur2 in *.
    eapply gos_app; [apply gos_one, gs_side; [refine (NNew cds (Some kpart) [] ur2 wtext false c0 [l0] [ev0] (F2 ++ [Kept 0]) (anew pm) [] (StNext cds kpart fresh0 ltac:(repeat split)) eq_refl)|reflexivity|discriminate]|].
    eapply gos_app; [apply gos_one, gs_side; [refine (NRead cds (anew pm) (more_in pm ur1) true false [] false false _ None _ (Some kpart) [] _ wtext false c0 [l0] [ev0] (F2 ++ [Kept 0]) ur1 _ _ _ eq_refl)|reflexivity|discriminate]|].
    + apply SLine. exact (CL.LRead (CL.Cfg (pm ++ []) 0 (zlen pm) RL.PNull (zlen pm) RL.fresh) ur1).
    + intros ? ?. discriminate.
    + reflexivity.
    + eapply gos_app; [exact Y3|].
      refine (replies wdown mhead wresp w false (anew pm) (Some v) ur2 (Some kpart) (ur2 ++ ur1) wtext kdone [l0; l1] [ev0] F3 ltac:(discriminate) ltac:(vm_compute; reflexivity) wresp_ok ltac:(cbn; auto) (r1_meth _ _ _ _ _ _ _ _ _ _ _ U) eq_refl _ ltac:(vm_compute; reflexivity) _ eq_refl); [intros _; do 3 eexists; exact En|apply whole_not_end; do 3 eexists; exact En].
Qed.

(** ** A HEAD on a new connection *)
Definition head_state (w v : cst) (l : life) (F : list oct_ev) : st := N (Some (Obj w true false true [] false true (start_in [] ur1 fresh0) (Some v) ur1)) None [] false ur1 wdown false kdone [l] [OutEv 0 true wdown Whole] F.
Theorem head_answered : exists v w l F, lost F = 0%Z /\ whole (l_end l) /\ Meth (l_end l) mhead /\ gos s0 (head_state w v l F).
Proof.
  destruct u_first as (v & w & U). destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ U) as (ou & En). set (b := start_in [] ur1 fresh0) in *.
  destruct (serves_whole _ _ _ _ _ _ _ _ _ _ _ b ur1 None ur1 [] [] [] [] U) as (F & L & Y). set (l := Life b v w ur1 ur1) in *.
  exists v, w, l, F. split; [exact L|]. split; [do 3 eexists; exact En|]. split; [exact (r1_meth _ _ _ _ _ _ _ _ _ _ _ U)|].
  eapply gos_app; [apply gos_one, gs_side; [exact (NNew cds None [] [] [] false c0 [] [] [] (start_in [] ur1 fresh0) ur1 (StFirst cds SI.new_request fresh0 ur1 eq_refl ltac:(repeat split)) eq_refl)|reflexivity|discriminate]|]. eapply gos_app; [exact Y|].
  refine (replies wdown mhead wresp w false b (Some v) ur1 None ur1 [] kdone [l] [] F ltac:(discriminate) ltac:(vm_compute; reflexivity) wresp_ok ltac:(cbn; auto) (r1_meth _ _ _ _ _ _ _ _ _ _ _ U) eq_refl _ ltac:(vm_compute; reflexivity) _ eq_refl); [intros _; do 3 eexists; exact En|apply whole_not_end; do 3 eexists; exact En].
Qed.
