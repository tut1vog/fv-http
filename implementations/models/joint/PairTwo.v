(** * DELTA22, DELTA23: two exchanges on one connection to the origin

    One execution of the joint system of [PairRun], with the same two roles.
    The client sends a HEAD, has its response, and then sends a POST with a
    body of two octets on the same connection.  The proxy uses the one
    connection to the origin for both: a new one for the HEAD, and the kept
    one for the POST ([NgxProxy.PReuse]).  The two differ in the method, in
    whether the request has a body, and in whether the response has one: the
    response to the HEAD says a length of 5 and has no octet after its head.

    - [two_exchanges]: the execution, with the state between the two
      ([Between]), the state right after the reuse ([Again]) and the last one
      ([Both]);
    - [two_fit]: each of these states is in the domain of the general
      theorems, and what they say here.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia String.
From FvHttp Require NgxPassed.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer FwdSer Pair.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecJoin SpecJoinWit SpecChunked.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal.
From DMNginx Require NgxChunkNormal.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyNormal.
From DMJoint Require RoleRun NgxReadsAs ReqMade ReqAgree RespAgree ReuseAgree PassOn.
From DMJoint Require Import PairRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module RU := DMJoint.ReuseAgree.
Module PO := DMJoint.PassOn.

(** ** The octets *)
Definition shead : list Z := Eval vm_compute in SW.codes "HEAD".
Definition mhead : bytes := Eval vm_compute in zoct shead.
(** The client's requests, and the buffer of the proxy after each.  The
    parsers leave NULs in the lines that they are done with. *)
Definition cr1 : list Z := Eval vm_compute in SW.line "HEAD / HTTP/1.1" ++ SW.field "Host" "a" ++ [13; 10]%Z.
Definition cr2 : list Z := Eval vm_compute in wreq.
Definition cm1 : list Z := Eval vm_compute in SW.line "HEAD / HTTP/1.1" ++ SW.field_nul "Host" "a" ++ [13; 10]%Z.
Definition cm2 : list Z := Eval vm_compute in cm1 ++ wmem.
(** The proxy's requests, and the buffer of the origin. *)
Definition ur1 : list Z := Eval vm_compute in SW.line "HEAD / HTTP/1.1" ++ SW.field "Host" " backend" ++ [13; 10]%Z.
Definition ur2 : list Z := Eval vm_compute in wupz.
Definition um1 : list Z := Eval vm_compute in SW.line "HEAD / HTTP/1.1" ++ SW.field_nul "Host" " backend" ++ [13; 10]%Z.
Definition um2 : list Z := Eval vm_compute in um1 ++ umem.
Definition kept1 (m : list Z) : SE.kept := SE.mkKept m (List.length m) (-1) (SH.mkHand m (List.length m) [] SI.new_request).
Definition kept2 (m : list Z) (n : nat) : SE.kept := SE.mkKept m n 2 (SH.mkHand m (List.length m) [] SI.new_request).
Definition ck1 := kept1 cm1. Definition ck2 := kept2 cm2 (List.length cm1 + List.length whead).
Definition uk1 := kept1 um1. Definition uk2 := kept2 um2 (List.length um1 + List.length uhead).
Definition cdb (a b : SE.kept) : code := Code Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (fun i => i = SI.new_request) (fun x => x = a \/ x = b) (fun _ => False) (fun _ => False) [].
Definition cdp := cdb ck1 ck2. Definition cdr := cdb uk1 uk2.
Lemma cdb_contracts a b : SE.kept_ok a -> SE.kept_ok b -> SE.kept_in a -> SE.kept_in b -> RQ.Contracts (cdb a b).
Proof.
  intros A B C D. apply (RQ.Ct no_mod gHost (gCall 1001) (gDisp gT) gPrh gKeep _ _ (fun _ => False) [] (fun _ => False)); [exact (g_calls no_mod gT (S.run_table_exists no_mod))|auto|intros x [->| ->]; assumption|intros x [->| ->]; assumption|contradiction|auto].
Qed.
Lemma cdp_contracts : RQ.Contracts cdp. Proof. apply cdb_contracts; vm_compute; first [lia|repeat split]. Qed.
Lemma cdr_contracts : RQ.Contracts cdr. Proof. apply cdb_contracts; vm_compute; first [lia|repeat split]. Qed.

(** ** Reading one request, by the caller of the parsers *)
Definition lhead : lobs := mkLobs 4 (RL.str "HEAD") 1001 (RL.str "/") (RL.str "/").
Record Read1 (a : cst) (W : list Z) (cl pos0 pos : Z) (l : lobs) (mt : bytes) (ls : list S.line) (x : SE.kept) (m0 s1 : cst) : Prop := {
  r1_head : quiet QuickF a m0;
  r1_body : exists h k q lh tr, m0 = St (PClose h k) q lh tr /\ gKeep (Q.ka_of q) 1%Z /\ let b := St (body_of q h k) (with_keep q 1) lh (tr ++ [CaClose]) in by_length b /\ Fine b /\ quiet BodyF b s1;
  r1_got : got (c_ph m0) = W; r1_left : Left m0 x; r1_at : stands m0 = pos0; r1_end : exists ou, c_ph s1 = PEnd (EAcc W pos ou);
  r1_cl : Q.rq_cl (c_rq s1) = cl /\ Q.rq_ch (c_rq s1) = 0%Z; r1_meth : Meth s1 mt; r1_line : LineShown (c_rq s1) l; r1_ls : c_ls s1 = ls }.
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
Local Ltac two_octets := do 5 eexists; split; [reflexivity|]; split; [vm_compute; reflexivity|]; cbv zeta; split; [exact Logic.I|]; split; [vm_compute; discriminate|]; norm;
  (eapply Q1; [apply SLen; apply (BSC.LTake _ 2); vm_compute; [split; [reflexivity|discriminate]|discriminate]|split; [split; [exact Logic.I|split; [exact Logic.I|intros ? ?; discriminate]]|vm_compute; discriminate]|vm_compute; reflexivity|]);
  norm; (eapply Q1; [apply SLenEnd; vm_compute; reflexivity|split; [split; [exact Logic.I|split; [exact Logic.I|intros ? ?; discriminate]]|exact Logic.I]|vm_compute; reflexivity|]); norm; apply Q0.
Definition zlen (x : list Z) : Z := Z.of_nat (List.length x).
(** The second request begins behind the first, where nothing is yet; then its
    octets come. *)
Definition anew (m : list Z) : cst := start_in m [] fresh0.
Definition more_in (m y : list Z) : cst := St (PLine (CL.Cfg ((m ++ []) ++ y) 0 (zlen m) RL.PNull (zlen m) RL.fresh)) fresh0 [] [].
Definition chosts : list S.line := Eval vm_compute in [(SW.codes "Host", SW.codes "a")].
Definition uhosts : list S.line := Eval vm_compute in [(SW.codes "Host", SW.codes "backend")].
Lemma c_first : exists m0 s1, Read1 (start_in [] cr1 fresh0) cr1 (-1) (zlen cr1) (zlen cr1) lhead mhead chosts ck1 m0 s1.
Proof.
  do 2 eexists. split.
  { unfold start_in. step (eapply SLineOk; vm_compute; reflexivity). step host_ok. step store. prh. }
  { whole_head. }
  all: fin_read.
Qed.
Lemma u_first : exists m0 s1, Read1 (start_in [] ur1 fresh0) ur1 (-1) (zlen ur1) (zlen ur1) lhead mhead uhosts uk1 m0 s1.
Proof.
  do 2 eexists. split.
  { unfold start_in. step (eapply SLineOk; vm_compute; reflexivity). step host_ok. step store. prh. }
  { whole_head. }
  all: fin_read.
Qed.
Lemma c_second : exists m0 s1, Read1 (more_in cm1 cr2) (cm1 ++ cr2) 2 (zlen cm1 + zlen whead) (zlen cm1 + zlen cr2) wline wpost wls ck2 m0 s1.
Proof.
  do 2 eexists. split.
  { unfold more_in. step (eapply SLineOk; vm_compute; reflexivity). step host_ok. step store. step store. prh. }
  { two_octets. }
  all: fin_read.
Qed.
Lemma u_second : exists m0 s1, Read1 (more_in um1 ur2) (um1 ++ ur2) 2 (zlen um1 + zlen uhead) (zlen um1 + zlen ur2) wline wpost uls uk2 m0 s1.
Proof.
  do 2 eexists. split.
  { unfold more_in. step (eapply SLineOk; vm_compute; reflexivity). step host_ok. step store. step store. prh. }
  { two_octets. }
  all: fin_read.
Qed.
(** The same POST behind another first request, for [MixedRun]: behind the one
    in chunks at the proxy, and behind the POST that it made of that at the
    origin. *)
Definition cmc : list Z := Eval vm_compute in NgxChunkNormal.cmem ++ wmem.
Definition umc : list Z := Eval vm_compute in umem ++ umem.
Definition ckc := kept2 cmc (List.length NgxChunkNormal.cmem + List.length whead).
Definition ukc := kept2 umc (List.length umem + List.length uhead).
Lemma c_behind : exists m0 s1, Read1 (more_in NgxChunkNormal.cmem cr2) (NgxChunkNormal.cmem ++ cr2) 2 (zlen NgxChunkNormal.cmem + zlen whead) (zlen NgxChunkNormal.cmem + zlen cr2) wline wpost wls ckc m0 s1 /\ Q.rq_ch (c_rq m0) = 0%Z.
Proof.
  do 2 eexists. split; [split|].
  { unfold more_in. step (eapply SLineOk; vm_compute; reflexivity). step host_ok. step store. step store. prh. }
  { two_octets. }
  9: vm_compute; reflexivity.
  all: fin_read.
Qed.
Lemma u_behind : exists m0 s1, Read1 (more_in umem ur2) (umem ++ ur2) 2 (zlen umem + zlen uhead) (zlen umem + zlen ur2) wline wpost uls ukc m0 s1.
Proof.
  do 2 eexists. split.
  { unfold more_in. step (eapply SLineOk; vm_compute; reflexivity). step host_ok. step store. step store. prh. }
  { two_octets. }
  all: fin_read.
Qed.

(** ** The same in the model, for either code *)
Section CODE.
Variables ka kb : SE.kept.
Local Abbreviation cd := (cdb ka kb).
Inductive zs2 (a : st) : st -> Prop := Zt0 : zs2 a a | ZtS b c : zs2 a b -> side cd b c -> zs2 a c.
Lemma zs2_app a b c : zs2 a b -> zs2 b c -> zs2 a c. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma zs2_one a b : side cd a b -> (forall o, s_cur b = Some o -> Fine (o_c o)) -> zs2 a b. Proof. intros S _. exact (ZtS _ _ _ (Zt0 _) S). Qed.
Lemma zs2_sides a b : zs2 a b -> sides cd a b. Proof. induction 1; [apply Sd0|econstructor; eassumption]. Qed.
Lemma zs2_read a b lf sn rs mo kp bg at0 tb nx out g w t ls E F : quiet QuickF a b ->
  zs2 (N (Some (Obj a false lf sn rs mo kp bg at0 tb)) nx out false g w t c0 ls E F) (N (Some (Obj b false lf sn rs mo kp bg at0 tb)) nx out false g w t c0 ls E F).
Proof.
  intros R. induction R as [s|s s' s'' S P G R IH]; [apply Zt0|]. destruct P as (P & Fi). refine (zs2_app _ _ _ (zs2_one _ _ _ _) IH); [|intros o [= <-]; exact Fi].
  pose proof (NRead cd s s' lf sn rs mo kp bg at0 tb nx out g w t c0 ls E F [] S P ltac:(rewrite app_nil_r; exact G) eq_refl) as Y. rewrite app_nil_r in Y. exact Y.
Qed.
Lemma zs2_body a b sn rs mo kp bg at0 tb nx out g w t k ls E F : quiet BodyF a b -> at_work k -> exists F',
  zs2 (N (Some (Obj a true true sn rs mo kp bg at0 tb)) nx out false g w t k ls E F) (N (Some (Obj b true true sn rs mo kp bg at0 tb)) nx out false g w t k ls E F').
Proof.
  intros R W. revert F. induction R as [s|s s' s'' S P G R IH]; intros F; [exists F; apply Zt0|]. destruct P as ((B1 & B2 & P) & Fi).
  pose proof (NBody cd s s' sn rs mo kp bg at0 tb nx out g w t k ls E F [] S P ltac:(rewrite app_nil_r; exact G) B1 B2 W) as Y. rewrite app_nil_r in Y.
  match type of Y with side _ _ (N _ _ _ _ _ _ _ _ _ _ ?f) => destruct (IH f) as (F' & Z0) end. exists F'. refine (zs2_app _ _ _ (zs2_one _ _ Y _) Z0). intros o [= <-]. exact Fi.
Qed.
(** From the first step on a request, whose octets are all there, to the
    handler that has its body. *)
Theorem serve a W cl p0 p l mt lh0 x m0 s1 bg tb nx g w ls E F : Read1 a W cl p0 p l mt lh0 x m0 s1 -> exists F',
  zs2 (N (Some (Obj a false true false [] false false bg None tb)) nx [] false g w false c0 ls E F) (N (Some (Obj s1 true false false [] false true bg (Some m0) tb)) nx [] false g w false kback (ls ++ [Life bg m0 s1 tb g]) E F').
Proof.
  intros [R1 (h & k & q & lh & tr & Em & Kr & B1 & Fc & R2) _ _ _ (ou & En) _ _ _ _]. cbv zeta in *. subst m0.
  destruct (zs2_body _ _ false [] false true bg (Some (St (PClose h k) q lh tr)) tb nx [] g w false (with_call c1 (Inside Processed)) ls E F R2 ltac:(split; [split; reflexivity|left; eexists; reflexivity])) as (F' & Y).
  pose proof (NHandler cd h k q lh tr true false [] false false bg None tb nx [] g w false c0 ls E F 1 Kr B1 eq_refl) as Z0. cbv zeta in Z0.
  exists F'. refine (zs2_app _ _ _ (zs2_read _ _ true false [] false false bg None tb nx [] g w false ls E F R1) _). refine (zs2_app _ _ _ (zs2_one _ _ Z0 _) _); [intros o [= <-]; exact Fc|].
  eapply zs2_app; [eapply zs2_one; [eapply (NCall _ _ _ _ _ _ _ _ _ _ _ Processed); reflexivity|intros o [= <-]; exact Fc]|]. refine (zs2_app _ _ _ Y _).
  apply zs2_one; [|intros o [= <-]; unfold Fine; cbn [o_c]; rewrite En; exact Logic.I].
  exact (NBodyEnd cd s1 false [] false true bg (St (PClose h k) q lh tr) tb nx [] g w false (with_call c1 (Inside Processed)) ls E F' ltac:(do 3 eexists; exact En) ltac:(split; [split; reflexivity|left; eexists; reflexivity])).
Qed.
(** The end of a request whose response is all in the output, and the kept
    connection. *)
Lemma finish s1 m0 x bg tb nx g w y ls E F W cl p0 p l mt lh0 a : Read1 a W cl p0 p l mt lh0 x m0 s1 -> x = ka \/ x = kb -> y <> [] ->
  zs2 (N (Some (Obj s1 true false true [] false true bg (Some m0) tb)) nx y false g w false kback ls E F) (N None (Some x) [] false g (w ++ y) false c0 ls E (F ++ [Kept (pred (List.length ls))])).
Proof.
  intros [_ _ G Lf _ (ou & En) _ _ _ _] X Ne. assert (Fi : forall t kp w', Fine (o_c (Obj s1 t false true [] false kp bg (Some m0) w'))) by (intros; unfold Fine; cbn [o_c]; rewrite En; exact Logic.I).
  pose proof (NSend cd (Obj s1 true false true [] false true bg (Some m0) tb) nx y [] g w false kback ls E F Ne) as A1. rewrite app_nil_r in A1.
  refine (zs2_app _ _ _ (zs2_one _ _ A1 _) _); [intros ? [= <-]; apply Fi|].
  eapply zs2_app; [eapply zs2_one; [eapply NFinResp; [reflexivity|discriminate|discriminate]|intros ? [= <-]; apply Fi]|].
  apply zs2_one; [|discriminate]. apply (NKeep cd s1 bg m0 tb nx g _ false _ ls E F x X Lf); try reflexivity. rewrite G, En. reflexivity.
Qed.
(** The next request on a kept connection: it begins with nothing, and its
    octets [y] come. *)
Lemma begin_next m y g w x ls E F : SH.hd_init (SE.kp_hand x) = SI.new_request -> SH.hd_before (SE.kp_hand x) = m -> SH.hd_used (SE.kp_hand x) = List.length m -> SH.hd_next (SE.kp_hand x) = [] ->
  zs2 (N None (Some x) [] false g w false c0 ls E F) (N (Some (Obj (more_in m y) false true false [] false false (anew m) None g)) (Some x) [] false (g ++ y) w false c0 ls E F).
Proof.
  intros I B U Nx. pose proof (StNext cd x fresh0 ltac:(rewrite I; repeat split)) as St. rewrite B, U, Nx, firstn_all in St. pose proof (NNew cd (Some x) [] g w false c0 ls E F _ [] St eq_refl) as A1. cbn [cd_mem cdb] in A1. rewrite app_nil_r in A1. cbn [app] in A1.
  refine (zs2_app _ _ _ (zs2_one _ _ A1 _) _); [intros ? [= <-]; exact Logic.I|]. apply zs2_one; [|intros ? [= <-]; exact Logic.I].
  apply (NRead cd (anew m) (more_in m y)); [apply SLine; exact (CL.LRead (CL.Cfg (m ++ []) 0 (zlen m) RL.PNull (zlen m) RL.fresh) y)|intros ? ?; discriminate|reflexivity|reflexivity].
Qed.
Lemma begin_first y : zs2 s0 (N (Some (Obj (start_in [] y fresh0) false true false [] false false (start_in [] y fresh0) None y)) None [] false y [] false c0 [] [] []).
Proof. apply zs2_one; [|intros ? [= <-]; exact Logic.I]. refine (NNew cd None [] [] [] false c0 [] [] [] _ y _ eq_refl). apply (StFirst cd SI.new_request); [reflexivity|]. repeat split. Qed.
End CODE.
(** No octet is read by a lingering close where none has begun. *)
Lemma lost_side cd b c : side cd b c -> k_ling (s_ctl c) = false -> k_ling (s_ctl b) = false /\ lost (s_octs c) = lost (s_octs b).
Proof.
  assert (L1 : forall k h, k_ling (again k h) = k_ling k) by (intros k [|]; reflexivity). assert (L2 : forall k x y, k_ling (final k x y) = k_ling k) by (intros k x y; unfold final; destruct (_ =? 1); reflexivity).
  intros St. destruct St; cbn [s_ctl s_octs] in *; intros Hl; subst; rewrite ?L1, ?L2 in Hl; rewrite ?lost_app; try (split; [first [reflexivity|assumption]|first [reflexivity|cbn; lia]]); try discriminate Hl; try congruence.
  split; [assumption|]. unfold came, took. destruct (_ <? _)%Z, (_ <? _)%Z; cbn; lia.
Qed.
Lemma lost_same a b k l b0 : zs2 k l b0 a -> k_ling (s_ctl a) = false -> lost (s_octs a) = lost (s_octs b) -> b = a -> k_ling (s_ctl b0) = false /\ lost (s_octs a) = lost (s_octs b0).
Proof. intros Z L _ _. induction Z as [|x y Z IH S]; [auto|]. destruct (lost_side _ _ _ S L) as (L1 & E). destruct (IH L1) as (L2 & E2). split; [exact L2|congruence]. Qed.
Lemma zs2_lost k l a b : zs2 k l a b -> k_ling (s_ctl b) = false -> lost (s_octs b) = lost (s_octs a).
Proof. intros Z L. exact (proj2 (lost_same b b k l a Z L eq_refl eq_refl)). Qed.

(** ** The joint system *)
Definition cl1 : bytes := Eval vm_compute in zoct cr1. Definition cl2 : bytes := Eval vm_compute in zoct cr2.
Definition up1 : bytes := Eval vm_compute in zoct ur1. Definition up2 : bytes := Eval vm_compute in zoct ur2.
(** The client sends its second request when it has the response to the first. *)
Definition twice (c g x : bytes) : Prop := (c = [] /\ x = cl1) \/ (c = cl1 /\ g = wdown /\ x = cl2).
Local Abbreviation zsb := (ReqLineStep.zs hostb).
Local Abbreviation PX := (X.nginx_proxy cdp zsb).
Local Abbreviation ORG := (RP.sized_origin cdr).
Local Abbreviation J := (@Joint PX ORG).
Inductive Run2 (j : joint PX ORG) : joint PX ORG -> Prop := R20 : Run2 j j | R2S k l : Run2 j k -> jo_step PX ORG twice k l -> Run2 j l.
Lemma run2_app a b c : Run2 a b -> Run2 b c -> Run2 a c. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma run2_later a b : Run2 a b -> RU.later cdp cdr hostb twice a b. Proof. induction 1; [constructor|econstructor; eassumption]. Qed.
Lemma tw_org c p r a b : zs2 uk1 uk2 a b -> covers_down b r -> Run2 (J c p r a) (J c p r b).
Proof. induction 1 as [|b d _ IH S]; intros C; [apply R20|]. eapply R2S; [exact (IH (covers_less _ _ _ _ S C))|]. exact (JoOrigin PX ORG twice c p r b d (NgxOrigin.OSide _ _ _ S) C). Qed.
Lemma tw_sides c a b cs t sr r o : zs2 ck1 ck2 a b -> covers_down b c -> X.up_covers (X.P a cs t sr) (s_wire o) -> Run2 (J c (X.P a cs t sr) r o) (J c (X.P b cs t sr) r o).
Proof. intros S C U. induction S as [|b d _ IH S]; [apply R20|]. eapply R2S; [exact (IH (covers_less _ _ _ _ S C))|]. exact (JoProxy PX ORG twice c _ r o _ (X.PSide _ _ _ _ _ _ _ S) C U). Qed.
Lemma tw_px c p p' r o : X.pstep cdp zsb p p' -> covers_down (X.p_n p') c -> X.up_covers p' (s_wire o) -> Run2 (J c p r o) (J c p' r o).
Proof. intros S C U. eapply R2S; [apply R20|]. exact (JoProxy PX ORG twice c p r o p' S C U). Qed.
Lemma tw_net c p r x o : starts (r ++ x) (X.up_gives p) -> Run2 (J c p r o) (J c p (r ++ x) o).
Proof. intros S. eapply R2S; [apply R20|]. exact (JoNet PX ORG twice c p r o x S). Qed.
Lemma tw_client c p r x o : twice c (s_wire (X.p_n p)) x -> Run2 (J c p r o) (J (c ++ x) p r o).
Proof. intros S. eapply R2S; [apply R20|]. exact (JoClient PX ORG twice c p r o x S). Qed.
Lemma tw_answer c p r a b h t m w : answer h t false a b -> resp_ok w -> h ++ t = resp_text m w -> holds a (fun o => Meth (o_c o) m /\ r_keep w = o_keep o /\ (o_left o = false -> whole (o_c o))) ->
  (Z.of_nat (List.length (r_body w)) < 2 ^ 63)%Z -> covers_down b r -> Run2 (J c p r a) (J c p r b).
Proof. intros A Ok T H L C. eapply R2S; [apply R20|]. exact (JoOrigin PX ORG twice c p r a b (NgxOrigin.OAnswer _ _ _ _ _ _ _ A Ok T H L) C). Qed.

Definition n1 : nat := Eval vm_compute in List.length wdown.
Definition n2 : nat := Eval vm_compute in List.length wtext.
Definition a1 : X.att := X.Att 0 0 up1. Definition a2 : X.att := X.Att 1 (List.length up1) up2.
Definition rd1 : X.rd := X.Rd 0 (Some n1) true 0. Definition rd2 : X.rd := X.Rd n1 (Some (n1 + n2)) true 1.
Definition methods (s : st) (ms : list bytes) : Prop := Forall2 (fun l m => Meth (l_end l) m) (s_lives s) ms.
Definition idle (s : st) : Prop := s_cur s = None /\ s_shut s = false /\ s_next s <> None.
(** The first exchange is over, and nothing of the second is there. *)
Record Between (j : joint PX ORG) : Prop := {
  bw_client : jo_client j = cl1;
  bw_conn : X.p_cs (jo_px j) = [X.Uc (octz wdown) n1 up1 true [a1] [rd1]] /\ X.p_tx (jo_px j) = None;
  bw_idle : idle (X.p_n (jo_px j)) /\ idle (jo_or j);
  bw_head : methods (X.p_n (jo_px j)) [mhead] /\ methods (jo_or j) [mhead];
  bw_down : s_wire (X.p_n (jo_px j)) = wdown /\ s_wire (jo_or j) = wdown;
  (* the whole state of the origin: its connection is kept, with the buffer behind the first request *)
  bw_kept : exists l G, jo_or j = N None (Some uk1) [] false ur1 wdown false c0 [l] [OutEv 0 true wdown Whole] G /\ lost G = 0%Z }.
(** The second request is on the same connection, and not yet written. *)
Record Again (j : joint PX ORG) : Prop := {
  ag_client : jo_client j = cl1 ++ cl2;
  ag_conn : X.p_cs (jo_px j) = [X.Uc (octz wdown) n1 up1 true [a1; a2] [rd1]] /\ X.p_tx (jo_px j) = Some (X.Tx 1 up2 0 (X.THead 0 true));
  ag_origin : idle (jo_or j) /\ jo_net j = up1 }.
Record Both (j : joint PX ORG) : Prop := {
  bo_client : jo_client j = cl1 ++ cl2;
  bo_conn : X.p_cs (jo_px j) = [X.Uc (octz (wdown ++ wtext)) (n1 + n2) (up1 ++ up2) true [a1; a2] [rd1; rd2]] /\ X.p_tx (jo_px j) = None;
  bo_src : X.p_src (jo_px j) = [(0, Some (0, 0)); (1, Some (0, 1))];
  bo_idle : idle (X.p_n (jo_px j)) /\ idle (jo_or j);
  bo_methods : methods (X.p_n (jo_px j)) [mhead; wpost] /\ methods (jo_or j) [mhead; wpost];
  bo_net : jo_net j = up1 ++ up2 /\ s_got (jo_or j) = octz (up1 ++ up2);
  bo_origin : s_resp (jo_or j) = [OutEv 0 true wdown Whole; OutEv 1 true wtext Whole] /\ s_wire (jo_or j) = wdown ++ wtext;
  bo_down : s_resp (X.p_n (jo_px j)) = [OutEv 0 true wdown Whole; OutEv 1 true wtext Whole] /\ s_wire (X.p_n (jo_px j)) = wdown ++ wtext }.
Definition start2 : joint PX ORG := J [] X.p0 [] s0.

(** DELTA-F07: the response to the HEAD is one to a real HEAD.  It has a
    length of 5 in its head and ends with the head. *)
Lemma head_response : mhead = s_HEAD /\ wdown = resp_text mhead wresp /\ resp_body mhead wresp = [] /\ List.length (r_body wresp) = 5 /\ wtext = resp_text wpost wresp /\ wtext = wdown ++ whello /\
  X.read_head (octz wdown) = Some whead_read /\ X.uh_len whead_read = n1 /\ X.decide_head whead_read = Some (X.Deci (Some 5%Z) false false) /\ X.up_frame true 200 (X.Deci (Some 5%Z) false false) = X.FLen 0.
Proof. vm_compute. auto 12. Qed.
Lemma down1 : X.down_head whead_read [] [(n_length, [x35])] [] [] true = wdown. Proof. vm_compute. reflexivity. Qed.
Local Ltac ucov := split; [first [exists []; vm_compute; reflexivity|eexists; vm_compute; reflexivity]|constructor].
Theorem two_exchanges : exists j1 j2 j3, Run2 start2 j1 /\ Run2 j1 j2 /\ Run2 j2 j3 /\ Between j1 /\ Again j2 /\ Both j3 /\ RQ.Reach hostb (jo_px j3).
Proof.
  destruct c_first as (m1 & s1 & C1). destruct c_second as (m2 & s2 & C2). destruct u_first as (v1 & w1 & U1). destruct u_second as (v2 & w2 & U2).
  destruct head_response as (_ & Hw & _ & _ & Hw2 & Hw3 & Hr & Hn & Hd & _).
  set (b1 := start_in [] cr1 fresh0) in *. set (b2 := anew cm1). set (d1 := start_in [] ur1 fresh0) in *. set (d2 := anew um1).
  (* the proxy, first request *)
  destruct (serve ck1 ck2 _ _ _ _ _ _ _ _ _ _ _ b1 cr1 None cr1 [] [] [] [] C1) as (F1 & P1). pose proof (zs2_app _ _ _ _ _ (begin_first ck1 ck2 cr1) P1) as P1'. clear P1. cbn [app] in P1'. set (l1 := Life b1 m1 s1 cr1 cr1) in *. set (o1 := Obj s1 true false false [] false true b1 (Some m1) cr1) in *.
  assert (L1 : lost F1 = 0%Z) by exact (zs2_lost _ _ _ _ P1' eq_refl).
  assert (T1 : X.up_text zsb o1 up1).
  { exists lhead. split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C1)|]. unfold X.up_head, X.up_len, X.body_octs, X.body_chunked. cbn [o1 o_c o_at]. rewrite (proj2 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1)), (proj1 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1)), (r1_ls _ _ _ _ _ _ _ _ _ _ _ C1), (r1_at _ _ _ _ _ _ _ _ _ _ _ C1). destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ C1) as (ou & En). unfold stands. rewrite En. vm_compute. reflexivity. }
  (* the origin, first request *)
  destruct (serve uk1 uk2 _ _ _ _ _ _ _ _ _ _ _ d1 ur1 None ur1 [] [] [] [] U1) as (G1 & O1). pose proof (zs2_app _ _ _ _ _ (begin_first uk1 uk2 ur1) O1) as O1'. clear O1. cbn [app] in O1'. set (k1 := Life d1 v1 w1 ur1 ur1) in *.
  assert (M1 : lost G1 = 0%Z) by exact (zs2_lost _ _ _ _ O1' eq_refl).
  (* the second *)
  set (e1 := OutEv 0 true wdown Whole).
  destruct (serve ck1 ck2 _ _ _ _ _ _ _ _ _ _ _ b2 cr1 (Some ck1) (cr1 ++ cr2) wdown [l1] [e1] (F1 ++ [Kept 0]) C2) as (F2 & P2). pose proof (zs2_app _ _ _ _ _ (begin_next ck1 ck2 cm1 cr2 cr1 wdown ck1 [l1] [e1] (F1 ++ [Kept 0]) eq_refl eq_refl eq_refl eq_refl) P2) as P2'. clear P2. cbn [app] in P2'. fold b2 in P2'. set (l2 := Life b2 m2 s2 cr1 _) in *. set (o2 := Obj s2 true false false [] false true b2 (Some m2) cr1) in *.
  assert (L2 : lost F2 = 0%Z) by (refine (eq_trans (zs2_lost _ _ _ _ P2' eq_refl : lost F2 = lost (F1 ++ [Kept 0])) _); rewrite lost_app, L1; reflexivity).
  destruct (serve uk1 uk2 _ _ _ _ _ _ _ _ _ _ _ d2 ur1 (Some uk1) (ur1 ++ ur2) wdown [k1] [e1] (G1 ++ [Kept 0]) U2) as (G2 & O2). pose proof (zs2_app _ _ _ _ _ (begin_next uk1 uk2 um1 ur2 ur1 wdown uk1 [k1] [e1] (G1 ++ [Kept 0]) eq_refl eq_refl eq_refl eq_refl) O2) as O2'. clear O2. cbn [app] in O2'. fold d2 in O2'. set (k2 := Life d2 v2 w2 ur1 _) in *.
  assert (M2 : lost G2 = 0%Z) by (refine (eq_trans (zs2_lost _ _ _ _ O2' eq_refl : lost G2 = lost (G1 ++ [Kept 0])) _); rewrite lost_app, M1; reflexivity).
  assert (T2 : X.up_text zsb o2 up2).
  { exists wline. split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C2)|]. unfold X.up_head, X.up_len, X.body_octs, X.body_chunked. cbn [o2 o_c o_at]. rewrite (proj2 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C2)), (proj1 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C2)), (r1_ls _ _ _ _ _ _ _ _ _ _ _ C2), (r1_at _ _ _ _ _ _ _ _ _ _ _ C2). destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ C2) as (ou & En). unfold stands. rewrite En. vm_compute. reflexivity. }
  match type of P1' with zs2 _ _ _ ?n => set (na := n) in * end. match type of O1' with zs2 _ _ _ ?n => set (oa := n) in * end. match type of P2' with zs2 _ _ ?m ?n => set (nb := m) in *; set (nc := n) in * end. match type of O2' with zs2 _ _ ?m ?n => set (ob := m) in *; set (oc := n) in * end.
  assert (Lk : forall F n, lost F = 0%Z -> lost (F ++ [Kept n]) = 0%Z) by (intros F n E; rewrite lost_app, E; reflexivity).
  assert (cna : covers_down na cl1) by (apply cover_flat; [vm_compute; reflexivity|exact L1]). assert (coa : covers_down oa up1) by (apply cover_flat; [vm_compute; reflexivity|exact M1]).
  assert (cnb : covers_down nb cl1) by (apply cover_flat; [vm_compute; reflexivity|exact (Lk _ _ L1)]). assert (cob : covers_down ob up1) by (apply cover_flat; [vm_compute; reflexivity|exact (Lk _ _ M1)]).
  assert (cnc : covers_down nc (cl1 ++ cl2)) by (apply cover_flat; [vm_compute; reflexivity|exact L2]). assert (coc : covers_down oc (up1 ++ up2)) by (apply cover_flat; [vm_compute; reflexivity|exact M2]).
  set (nd := N None (Some ck2) [] false (cr1 ++ cr2) (wdown ++ wtext) false c0 [l1; l2] [e1; OutEv 1 true wtext Whole] (F2 ++ [Kept 1])).
  set (od := N None (Some uk2) [] false (ur1 ++ ur2) (wdown ++ wtext) false c0 [k1; k2] [e1; OutEv 1 true wtext Whole] (G2 ++ [Kept 1])).
  assert (cnd : covers_down nd (cl1 ++ cl2)) by (apply cover_flat; [vm_compute; reflexivity|exact (Lk _ _ L2)]). assert (cod : covers_down od (up1 ++ up2)) by (apply cover_flat; [vm_compute; reflexivity|exact (Lk _ _ M2)]).
  set (sr1 := [(0, Some (0, 0))] : list (nat * option (nat * nat))).
  set (ja := J cl1 (X.P nb [X.Uc (octz wdown) n1 up1 true [a1] [rd1]] None sr1) up1 ob).
  assert (H1 : Run2 start2 ja).
  { eapply run2_app; [exact (tw_client [] X.p0 [] cl1 s0 (or_introl (conj eq_refl eq_refl)))|]. cbn [app].
    eapply run2_app; [exact (tw_sides cl1 _ _ [] None [] [] s0 P1' cna Logic.I)|].
    eapply run2_app; [eapply tw_px; [eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact T1]|exact cna|exact Logic.I]|].
    eapply run2_app; [eapply tw_px; [eapply X.PConnect|exact cna|ucov]|].
    eapply run2_app; [eapply tw_px; [eapply (X.PWrite _ _ _ _ _ _ _ _ _ _ _ up1); [reflexivity|reflexivity|reflexivity|discriminate|apply starts_refl]|exact cna|ucov]|].
    eapply run2_app; [apply (tw_net _ _ [] up1); exists []; vm_compute; reflexivity|]. cbn [app].
    eapply run2_app; [exact (tw_org _ _ _ _ _ O1' coa)|].
    eapply run2_app; [eapply (tw_answer _ _ _ _ (N (Some (Obj w1 true false true [] false true d1 (Some v1) ur1)) None wdown false ur1 [] false kback [k1] [e1] G1) wdown [] mhead wresp);
      [exact (NAnswer wdown [] false w1 false true d1 (Some v1) ur1 None [] ur1 [] false kback [k1] [] G1 ltac:(discriminate))|exact wresp_ok|exact Hw| |vm_compute; reflexivity|apply cover_flat; [vm_compute; reflexivity|exact M1]]|].
    { eexists. split; [reflexivity|]. split; [exact (r1_meth _ _ _ _ _ _ _ _ _ _ _ U1)|]. split; [reflexivity|]. intros _. destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ U1) as (ou & En). do 3 eexists. exact En. }
    eapply run2_app; [exact (tw_org _ _ _ _ _ (finish uk1 uk2 w1 v1 uk1 d1 ur1 None ur1 [] wdown [k1] [e1] G1 _ _ _ _ _ _ _ _ U1 (or_introl eq_refl) ltac:(discriminate)) cob)|]. cbn [app List.length Nat.pred]. fold ob.
    eapply run2_app; [apply tw_px; [exact (X.PRecv cdp _ na [X.Uc [] 0 up1 true [a1] []] [] (Some (X.Tx 0 up1 (List.length up1) (X.THead 0 false))) 0 _ (octz wdown) eq_refl eq_refl eq_refl ltac:(discriminate))|exact cna|ucov]|].
    set (nw := N (Some (Obj s1 true false true [] false true b1 (Some m1) cr1)) None wdown false cr1 [] false kback [l1] [e1] F1).
    assert (cnw : covers_down nw cl1) by (apply cover_flat; [vm_compute; reflexivity|exact L1]).
    eapply run2_app; [apply (tw_px _ _ (X.P nw [X.Uc (octz wdown) n1 up1 true [a1] [rd1]] (Some (X.Tx 0 up1 (List.length up1) (X.TDone 0 false))) sr1)); [|exact cnw|ucov]|].
    { refine (eq_rect _ (X.pstep cdp zsb _) (X.PHead cdp zsb na nw [X.Uc (octz wdown) 0 up1 true [a1] []] [] 0 up1 (List.length up1) 0 false _ whead_read (X.Deci (Some 5%Z) false false) mhead o1 lhead X.Plain [(n_length, [x35])] false [] [] [] eq_refl Hr _ _ Hd eq_refl (r1_meth _ _ _ _ _ _ _ _ _ _ _ C1) (r1_line _ _ _ _ _ _ _ _ _ _ _ C1) eq_refl _ (Forall_nil _) _) _ _); [vm_compute; discriminate|vm_compute; discriminate|discriminate| |reflexivity].
      cbv zeta. rewrite (down1 : X.down_head whead_read [] [(n_length, [x35])] [] [] (o_keep o1) = wdown). exact (NAnswer wdown [] false s1 false true b1 (Some m1) cr1 None [] cr1 [] false kback [l1] [] F1 ltac:(discriminate)). }
    eapply run2_app; [apply (tw_px _ _ _ _ _ (X.PKeep cdp zsb nw [X.Uc (octz wdown) n1 up1 true [a1] [rd1]] sr1 0 up1 0 _ eq_refl eq_refl)); [exact cnw|ucov]|].
    refine (tw_sides _ _ _ _ _ _ _ _ (finish ck1 ck2 s1 m1 ck1 b1 cr1 None cr1 [] wdown [l1] [e1] F1 _ _ _ _ _ _ _ _ C1 (or_introl eq_refl) ltac:(discriminate)) cnb _). ucov. }
  set (jb := J (cl1 ++ cl2) (X.P nc [X.Uc (octz wdown) n1 up1 true [a1; a2] [rd1]] (Some (X.Tx 1 up2 0 (X.THead 0 true))) sr1) up1 ob).
  assert (H2 : Run2 ja jb).
  { eapply run2_app; [apply (tw_client cl1 _ up1 cl2 ob); right; repeat split|].
    eapply run2_app; [refine (tw_sides _ _ _ _ _ _ _ _ P2' cnc _); ucov|].
    eapply run2_app; [eapply tw_px; [eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact T2]|exact cnc|ucov]|].
    apply tw_px; [|exact cnc|ucov]. exact (X.PReuse cdp zsb nc [X.Uc (octz wdown) n1 up1 true [a1] [rd1]] sr1 1 up2 0 _ eq_refl eq_refl eq_refl). }
  set (jc := J (cl1 ++ cl2) (X.P nd [X.Uc (octz (wdown ++ wtext)) (n1 + n2) (up1 ++ up2) true [a1; a2] [rd1; rd2]] None [(0, Some (0, 0)); (1, Some (0, 1))]) (up1 ++ up2) od).
  assert (H3 : Run2 jb jc).
  { eapply run2_app; [eapply tw_px; [eapply (X.PWrite _ _ _ _ _ _ _ _ _ _ _ up2); [reflexivity|reflexivity|reflexivity|discriminate|apply starts_refl]|exact cnc|ucov]|].
    eapply run2_app; [apply (tw_net _ _ up1 up2); exists []; vm_compute; reflexivity|].
    eapply run2_app; [exact (tw_org _ _ _ _ _ O2' coc)|]. set (e2 := OutEv 1 true wtext Whole) in *.
    eapply run2_app; [eapply (tw_answer _ _ _ _ (N (Some (Obj w2 true false true [] false true d2 (Some v2) ur1)) (Some uk1) wtext false (ur1 ++ ur2) wdown false kback [k1; k2] [e1; e2] G2) wtext [] wpost wresp);
      [exact (NAnswer wtext [] false w2 false true d2 (Some v2) ur1 (Some uk1) [] (ur1 ++ ur2) wdown false kback [k1; k2] [e1] G2 ltac:(discriminate))|exact wresp_ok|exact Hw2| |vm_compute; reflexivity|apply cover_flat; [vm_compute; reflexivity|exact M2]]|].
    { eexists. split; [reflexivity|]. split; [exact (r1_meth _ _ _ _ _ _ _ _ _ _ _ U2)|]. split; [reflexivity|]. intros _. destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ U2) as (ou & En). do 3 eexists. exact En. }
    eapply run2_app; [exact (tw_org _ _ _ _ _ (finish uk1 uk2 w2 v2 uk2 d2 ur1 (Some uk1) (ur1 ++ ur2) wdown wtext [k1; k2] [e1; e2] G2 _ _ _ _ _ _ _ _ U2 (or_intror eq_refl) ltac:(discriminate)) cod)|]. cbn [List.length Nat.pred]. fold od.
    eapply run2_app; [apply tw_px; [exact (X.PRecv cdp _ nc [X.Uc (octz wdown) n1 (up1 ++ up2) true [a1; a2] [rd1]] sr1 (Some (X.Tx 1 up2 (List.length up2) (X.THead 0 true))) 0 _ (octz wtext) eq_refl eq_refl eq_refl ltac:(discriminate))|exact cnc|ucov]|].
    set (nw := N (Some (Obj s2 true false true [] true true b2 (Some m2) cr1)) (Some ck1) wdown false (cr1 ++ cr2) wdown false kback [l1; l2] [e1; OutEv 1 true wdown Open] F2).
    set (nx := N (Some (Obj s2 true false true whello false true b2 (Some m2) cr1)) (Some ck1) wdown false (cr1 ++ cr2) wdown false kback [l1; l2] [e1; e2] F2).
    set (ny := N (Some (Obj s2 true false true [] false true b2 (Some m2) cr1)) (Some ck1) wtext false (cr1 ++ cr2) wdown false kback [l1; l2] [e1; e2] F2).
    assert (cnw : covers_down nw (cl1 ++ cl2)) by (apply cover_flat; [vm_compute; reflexivity|exact L2]). assert (cnx : covers_down nx (cl1 ++ cl2)) by (apply cover_flat; [vm_compute; reflexivity|exact L2]). assert (cny : covers_down ny (cl1 ++ cl2)) by (apply cover_flat; [vm_compute; reflexivity|exact L2]).
    set (sr2 := [(0, Some (0, 0)); (1, Some (0, 1))]). set (ug := octz (wdown ++ wtext)). set (uh := X.Uc ug (n1 + n1) (up1 ++ up2) true [a1; a2] [rd1; X.Rd n1 None true 1]).
    eapply run2_app; [apply (tw_px _ _ (X.P nw [uh] (Some (X.Tx 1 up2 (List.length up2) (X.TBody 0 (X.FLen 5) X.Plain false))) sr2)); [|exact cnw|ucov]|].
    { refine (eq_rect _ (X.pstep cdp zsb _) (X.PHead cdp zsb nc nw [X.Uc (octz wdown ++ octz wtext) n1 (up1 ++ up2) true [a1; a2] [rd1]] sr1 1 up2 (List.length up2) 0 true _ whead_read (X.Deci (Some 5%Z) false false) wpost o2 wline X.Plain [(n_length, [x35])] false [] [] [] eq_refl _ _ _ Hd eq_refl (r1_meth _ _ _ _ _ _ _ _ _ _ _ C2) (r1_line _ _ _ _ _ _ _ _ _ _ _ C2) eq_refl _ (Forall_nil _) _) _ _); [vm_compute; reflexivity|vm_compute; discriminate|vm_compute; discriminate|discriminate| |vm_compute; reflexivity].
      cbv zeta. rewrite (down1 : X.down_head whead_read [] [(n_length, [x35])] [] [] (o_keep o2) = wdown). exact (NAnswer wdown [] true s2 false true b2 (Some m2) cr1 (Some ck1) [] (cr1 ++ cr2) wdown false kback [l1; l2] [e1] F2 ltac:(discriminate)). }
    eapply run2_app; [apply (tw_px _ _ (X.P nx [X.Uc ug (n1 + n2) (up1 ++ up2) true [a1; a2] [rd1; rd2]] (Some (X.Tx 1 up2 (List.length up2) (X.TDone 0 false))) sr2)); [|exact cnx|ucov]|].
    { refine (X.PData cdp zsb nw nx [uh] sr2 1 up2 (List.length up2) 0 (X.FLen 5) X.Plain false uh 5 whello (X.FLen 0) eq_refl (X.EatLen 5 (SW.codes "hello") [] ltac:(discriminate) ltac:(vm_compute; discriminate)) _).
      cbv zeta. change (X.piece whello Whole nw nx). apply (X.NPiece whello Whole s2 false [] true b2 (Some m2) cr1 (Some ck1) wdown (cr1 ++ cr2) wdown false kback [l1; l2] [e1] F2 1 wdown). left. discriminate. }
    eapply run2_app; [apply (tw_px _ _ _ _ _ (X.PKeep cdp zsb nx [X.Uc ug (n1 + n2) (up1 ++ up2) true [a1; a2] [rd1; rd2]] sr2 1 up2 0 _ eq_refl eq_refl)); [exact cnx|ucov]|].
    refine (tw_sides _ _ _ _ _ _ _ _ (zs2_app _ _ _ ny _ (zs2_one _ _ _ _ _ _) (finish ck1 ck2 s2 m2 ck2 b2 cr1 (Some ck1) (cr1 ++ cr2) wdown wtext [l1; l2] [e1; e2] F2 _ _ _ _ _ _ _ _ C2 (or_intror eq_refl) ltac:(discriminate))) cnd _); [| |ucov].
    - exact (NPass (cdb ck1 ck2) s2 true false true whello [] false true _ (Some m2) cr1 (Some ck1) wdown (cr1 ++ cr2) wdown false kback [l1; l2] _ F2 ltac:(discriminate)).
    - intros ? [= <-]. destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ C2) as (ou & En). unfold Fine. cbn [o_c]. rewrite En. exact Logic.I. }
  pose proof (r1_meth _ _ _ _ _ _ _ _ _ _ _ C1) as Mc1. pose proof (r1_meth _ _ _ _ _ _ _ _ _ _ _ C2) as Mc2. pose proof (r1_meth _ _ _ _ _ _ _ _ _ _ _ U1) as Mu1. pose proof (r1_meth _ _ _ _ _ _ _ _ _ _ _ U2) as Mu2.
  exists ja, jb, jc. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [|split; [|split]].
  - split; [reflexivity|split; reflexivity|repeat split; discriminate|split; repeat constructor; assumption|split; reflexivity|exists k1, (G1 ++ [Kept 0]); split; [reflexivity|exact (Lk _ _ M1)]].
  - split; [reflexivity|split; reflexivity|repeat split; discriminate].
  - split; [reflexivity|split; reflexivity|reflexivity|repeat split; discriminate|split; repeat constructor; assumption|split; [reflexivity|vm_compute; reflexivity]|split; reflexivity|split; reflexivity].
  - constructor; [|constructor; [|constructor]]; cbn [l1 l2 l_end].
    + exists mhead, [x2f], [([x48; x6f; x73; x74], [x61])]. split; [exists lhead; split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C1)|split; reflexivity]|]. split; [rewrite (r1_ls _ _ _ _ _ _ _ _ _ _ _ C1); reflexivity|split; [apply FvHttp.NgxPassed.passed_b_ok|apply FvHttp.NgxPassed.passable_b_ok]; vm_compute; reflexivity].
    + exists wpost, [x2f], [([x48; x6f; x73; x74], [x61]); (n_length, [x32])]. split; [exists wline; split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C2)|split; reflexivity]|]. split; [rewrite (r1_ls _ _ _ _ _ _ _ _ _ _ _ C2); reflexivity|split; [apply FvHttp.NgxPassed.passed_b_ok|apply FvHttp.NgxPassed.passable_b_ok]; vm_compute; reflexivity].
Qed.

(** ** What the general theorems say of these states *)
Lemma cdr_expecting : RP.Expecting cdr. Proof. intros c []. Qed.
Local Abbreviation Dom := (RU.Domain cdp cdr hostb twice []).
Local Abbreviation Settled j := (RU.Settled (jo_px j) (jo_or j)).
Local Abbreviation Chain j := (PO.Chain cdr hostb (jo_px j) (jo_or j)).
Lemma start2_run : jo_run PX ORG twice [] start2.
Proof. apply JoInit; [reflexivity|reflexivity|]. split; [exists []; reflexivity|vm_compute; discriminate]. Qed.
(** DELTA-II-A's two theorems, of one state. *)
Definition Agree2 (j : joint PX ORG) : Prop :=
  (forall n l, nth_error (s_lives (jo_or j)) n = Some l -> exists a, nth_error (RQ.asked (jo_px j)) n = Some a /\ RQ.SameRequest cdr hostb (jo_px j) n l a) /\
  (forall n r, nth_error (RP.answered (jo_px j)) n = Some r -> exists e, nth_error (s_resp (jo_or j)) n = Some e /\ RP.SameResponse hostb (jo_px j) (jo_or j) n r e).
Theorem agree2 j : Dom j -> Agree2 j.
Proof.
  intros (Ru & Rc). assert (Nh : hostb <> []) by discriminate. split.
  - exact (proj2 (RQ.request_agree cdp cdr hostb twice [] cdp_contracts cdr_contracts Nh _ (RP.sized_joined _ _ _ _ _ _ Ru) Rc)).
  - exact (proj2 (RP.response_agree cdp cdr hostb twice [] cdp_contracts cdr_contracts Nh cdr_expecting _ Ru Rc)).
Qed.
Theorem two_fit : exists j1 j2 j3, Between j1 /\ Again j2 /\ Both j3 /\ RU.later cdp cdr hostb twice j1 j2 /\ RU.later cdp cdr hostb twice j2 j3 /\ (Dom j1 /\ Dom j2 /\ Dom j3) /\ (Agree2 j1 /\ Agree2 j2 /\ Agree2 j3) /\
  (* right after the reuse, and at the end, the first exchange is settled and the second is apart from it *)
  (Settled j2 0 /\ RU.Separated (jo_px j2) (jo_or j2) 0 1) /\ (Settled j3 0 /\ RU.Separated (jo_px j3) (jo_or j3) 0 1) /\
  (* each response to the client has its chain, back to its own request *)
  (exists l a q g r x e r', Chain j3 0 0 l a q g r x e r' /\ Meth (l_end l) mhead) /\ (exists l a q g r x e r', Chain j3 1 1 l a q g r x e r' /\ Meth (l_end l) wpost).
Proof.
  destruct two_exchanges as (j1 & j2 & j3 & G1 & G2 & G3 & A1 & A2 & A3 & Rc). assert (Nh : hostb <> []) by discriminate.
  pose proof (run2_later _ _ G1) as L1. pose proof (run2_later _ _ G2) as L2. pose proof (run2_later _ _ G3) as L3.
  pose proof (RU.later_run _ _ _ _ _ _ _ start2_run L1) as R1. pose proof (RU.later_run _ _ _ _ _ _ _ R1 L2) as R2. pose proof (RU.later_run _ _ _ _ _ _ _ R2 L3) as R3.
  assert (D3 : Dom j3) by (split; assumption). pose proof (RU.domain_all _ _ _ _ _ _ _ R2 L3 D3) as D2. pose proof (RU.domain_all _ _ _ _ _ _ _ R1 L2 D2) as D1.
  exists j1, j2, j3. do 5 (split; [assumption|]). split; [auto|]. split; [auto using agree2|].
  assert (N2 : List.length (RQ.asked (jo_px j2)) = 2) by (unfold RQ.asked; rewrite (proj1 (ag_conn _ A2)); reflexivity). assert (N3 : List.length (RQ.asked (jo_px j3)) = 2) by (unfold RQ.asked; rewrite (proj1 (bo_conn _ A3)); reflexivity).
  split; [apply (RU.reuse_settled cdp cdr hostb twice [] cdp_contracts cdr_contracts Nh cdr_expecting j2 0 1 D2); lia|]. split; [apply (RU.reuse_settled cdp cdr hostb twice [] cdp_contracts cdr_contracts Nh cdr_expecting j3 0 1 D3); lia|].
  pose proof (proj1 (bo_methods _ A3)) as Ms. pose proof (proj1 (bo_down _ A3)) as Rs. unfold methods in Ms.
  assert (Ch : forall i m, In (i, Some (0, m)) (X.p_src (jo_px j3)) -> (exists e, nth_error (s_resp (X.p_n (jo_px j3))) i = Some e /\ e_no e = i) -> forall mt, nth_error [mhead; wpost] i = Some mt ->
    exists l a q g r x e r', Chain j3 i m l a q g r x e r' /\ Meth (l_end l) mt).
  { intros i m I (e0 & Ee & Eo) mt Em. destruct (PO.passed_on cdp cdr hostb twice [] cdp_contracts cdr_contracts Nh cdr_expecting j3 i 0 m D3 I) as (_ & l & a & q & g & r & x & e & r' & Ck). exists l, a, q, g, r, x, e, r'. split; [exact Ck|].
    destruct Ck as [(C1 & _) C2 _ _ _ _ _ _ _]. assert (e0 = e) as -> by congruence. rewrite Eo in C2. clear - Ms C2 Em. revert i C2 Em. induction Ms as [|l0 m0 ls ms H _ IH]; intros [|i] C2 Em; try discriminate C2; cbn in *; [injection C2 as <-; injection Em as <-; exact H|exact (IH _ C2 Em)]. }
  rewrite (bo_src _ A3) in Ch. split; (eapply Ch; [cbn; auto|rewrite Rs; eexists; split; reflexivity|reflexivity]).
Qed.
