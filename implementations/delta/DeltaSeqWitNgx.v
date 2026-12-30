(** * IV1071, nginx's half (file DeltaSeqWitNgx): two requests of HAProxy on
      one connection, the first in chunks

    A run of [DeltaSeqNgx.sq_step] on the octets that [DeltaSeqWitHap] has
    HAProxy send:

    - [part_read]: nginx has 76 octets, its handler reads the body, and the
      reader has taken the five octets of the chunk;
    - [one_served]: the other seven come; the body is over, the request is
      answered, and the connection is kept;
    - [two_served]: the second request, by length, begins where the first one
      ended; it is read whole and answered.

    Runs of function models: no octet was sent to a real program.  No
    axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecJoin SpecJoinWit SpecChunked SpecBodyCaller.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxContent NgxChunk NgxBodies NgxNormal NgxChunkNormal.
From DMJoint Require NgxReadsAs PairRun PairTwo.
From IVDelta Require Import DeltaSeqNgx.
From IVDelta Require DeltaSeqWitHap.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module HW := DeltaSeqWitHap.
Local Abbreviation zs := ReqLineStep.zs.

(** ** The octets, and the buffer as the parsers leave it *)
Definition z_way : list Z := Eval vm_compute in zs HW.on_way.
Definition z_rest : list Z := Eval vm_compute in zs (skipn 76 HW.u_one).
Definition z_one : list Z := Eval vm_compute in z_way ++ z_rest.
Definition z_two : list Z := Eval vm_compute in zs HW.u_two.
Definition m_one : list Z := Eval vm_compute in SW.line "POST /form HTTP/1.1" ++ SW.field_nul "host" " a.example" ++ SW.field_nul "transfer-encoding" " chunked" ++ [13; 10]%Z ++ skipn 68 z_one.
Definition s_cop : SE.copied := SE.mkCopied [] [] (SH.mkHand m_one (List.length m_one) [] SI.new_request).
Lemma s_cop_ok : SE.copied_ok s_cop. Proof. split; [reflexivity|]. split; reflexivity. Qed.
Definition m_two : list Z := Eval vm_compute in m_one ++ SW.line "GET / HTTP/1.1" ++ SW.field_nul "host" " a.example" ++ [13; 10]%Z.
Definition s_kept : SE.kept := SE.mkKept m_two (List.length m_two) (-1) (SH.mkHand m_two (List.length m_two) [] SI.new_request).
Definition IRs (i : SI.req_init) : Prop := i = SI.new_request.
Definition BRs (x : SE.kept) : Prop := x = s_kept.
Definition CRs (x : SE.copied) : Prop := x = s_cop.
Definition Exs (_ : cst) : Prop := False.
Lemma s_kept_ok x : BRs x -> SE.kept_ok x /\ SE.kept_in x. Proof. intros ->. split; vm_compute; [repeat split|lia]. Qed.
Definition cds : code := DMJoint.NgxReadsAs.ocd gHost (gCall 1001) (gDisp gT) gPrh gKeep IRs BRs CRs [] Exs.
Local Abbreviation Step := (sq_step cds).
Inductive NGoes (a : st) : st -> Prop := Ng0 : NGoes a a | NgS b c : NGoes a b -> Step b c -> NGoes a c.
Lemma ngoes_app a b c : NGoes a b -> NGoes b c -> NGoes a c. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma ng_side a b : side cds a b -> NGoes a b. Proof. intros S. eapply NgS; [apply Ng0|apply SqSide; exact S]. Qed.
Lemma ng_chunk a b : chunk cds a b -> NGoes a b. Proof. intros S. eapply NgS; [apply Ng0|apply SqChunk; exact S]. Qed.

Local Ltac norm := match goal with |- quiet _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (quiet_norm _ p p'); [vm_compute; reflexivity|] end.
Local Tactic Notation "step" tactic3(t) := norm; eapply Q1; [t|intros ? ?; discriminate|vm_compute; reflexivity|].
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
Local Ltac prh := step (eapply SEmpty; vm_compute; reflexivity); step (apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]); norm; apply Q0.
Lemma lift a b lf sn rs mo kp bg at0 tb nx out g w t ls E F : quiet Quick a b ->
  NGoes (N (Some (Obj a false lf sn rs mo kp bg at0 tb)) nx out false g w t c0 ls E F) (N (Some (Obj b false lf sn rs mo kp bg at0 tb)) nx out false g w t c0 ls E F).
Proof.
  intros R. induction R as [s|s s' s'' S P G R IH]; [apply Ng0|]. refine (ngoes_app _ _ _ (ng_side _ _ _) IH).
  pose proof (NRead cds s s' lf sn rs mo kp bg at0 tb nx out g w t c0 ls E F [] S P ltac:(rewrite app_nil_r; exact G) eq_refl) as X. rewrite app_nil_r in X. exact X.
Qed.

(** ** The first head *)
Definition kc0 (w : list Z) : BSC.kcfg := BSC.KC w 0 68 CK.CStart 0 [].
Lemma head_one : exists h k q lh tr, quiet Quick (start_in [] z_way fresh0) (St (PClose h k) q lh tr) /\ got (PClose h k) = z_way /\ gKeep (Q.ka_of q) 1%Z /\ Q.rq_ch q = 1%Z /\
  body_of q h k = PChunk (kc0 z_way) /\ stands (St (PClose h k) q lh tr) = 68%Z /\ (forall p r t, Meth (St p (with_keep q r) lh t) wpost).
Proof.
  do 5 eexists; split.
  { unfold start_in. step (eapply SLineOk; vm_compute; reflexivity). step host_ok. step store. step store. prh. }
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  intros ? ? ?. eexists. split; [do 3 eexists; split; [eapply ST.SpOrigin; vm_compute; [discriminate|reflexivity|reflexivity|reflexivity]|reflexivity]|vm_compute; reflexivity].
Qed.

(** ** Its body *)
Definition five : list Z := Eval vm_compute in SW.codes "hello".
Definition kc1 : BSC.kcfg := BSC.KC z_way 0 71 CK.CData 5 [].
Definition kc2 : BSC.kcfg := BSC.KC z_way 0 76 CK.CData 0 five.
Definition kc3 : BSC.kcfg := BSC.KC z_one 0 76 CK.CData 0 five.
Lemma to_1 : BSC.KStep (kc0 z_way) kc1. Proof. refine (BSC.KData (kc0 _) 71 CK.CData 5 _). vm_compute. reflexivity. Qed.
Lemma to_2 : BSC.KStep kc1 kc2. Proof. refine (BSC.KTake kc1 5 _ _ _); vm_compute; [reflexivity|split; [reflexivity|discriminate]|discriminate]. Qed.
Lemma to_3 : BSC.KStep kc2 kc3. Proof. refine (BSC.KRead kc2 z_rest _). vm_compute. repeat constructor; discriminate. Qed.
Definition reads_ : ctl := with_call c1 (Inside Processed).
Definition done_ : ctl := with_call c1 (Back Processed).
Lemma reads_work : at_work reads_. Proof. split; [split; reflexivity|left; eexists; reflexivity]. Qed.
Definition beg_one : cst := start_in [] z_way fresh0.
Definition o_one (m0 : cst) (p : phase) (q : Q.req) (lh : list S.line) (tr : list call) (lf : bool) : obj := Obj (St p q lh tr) true lf false [] false true beg_one (Some m0) z_way.
Definition n_one (o : obj) (g : list Z) (k : ctl) (ls : list life) (F : list oct_ev) : st := N (Some o) None [] false g [] false k ls [] F.
Lemma new_one : NGoes s0 (N (Some (Obj beg_one false true false [] false false beg_one None z_way)) None [] false z_way [] false c0 [] [] []).
Proof. apply ng_side. refine (NNew cds None [] [] [] false c0 [] [] [] beg_one z_way _ eq_refl). apply (StFirst cds SI.new_request); [reflexivity|]. repeat split. Qed.
Theorem part_read : exists m0 q lh tr F, let n := n_one (o_one m0 (PChunk kc2) q lh tr true) z_way reads_ [] F in NGoes s0 n /\ lost F = 0%Z /\
  Q.rq_ch (c_rq m0) = 1%Z /\ stands m0 = 68%Z /\ forall p, Meth (St p q lh tr) wpost.
Proof.
  destruct head_one as (h & k & q & lh & tr & R & G & Kr & Ch & Bo & Sm & Mt). exists (St (PClose h k) q lh tr), (with_keep q 1), lh, (tr ++ [CaClose]). eexists. cbv zeta. split.
  - eapply ngoes_app; [exact new_one|].
    eapply ngoes_app; [exact (lift _ _ true false [] false false beg_one None z_way None [] z_way [] false [] [] [] R)|].
    eapply ngoes_app; [apply ng_chunk; pose proof (CHandler cds h k q lh tr true false [] false false beg_one None z_way None [] z_way [] false c0 [] [] [] 1 Kr Ch eq_refl) as X; cbv zeta in X; rewrite Bo in X; exact X|].
    eapply ngoes_app; [apply ng_side; eapply (NCall _ _ _ _ _ _ _ _ _ _ _ Processed); reflexivity|].
    eapply ngoes_app.
    { apply ng_chunk. pose proof (CBody cds (St (PChunk (kc0 z_way)) (with_keep q 1) lh (tr ++ [CaClose])) (St (PChunk kc1) (with_keep q 1) lh (tr ++ [CaClose])) false [] false true beg_one (St (PClose h k) q lh tr) z_way None [] z_way [] false reads_ [] [] [] []) as X.
      refine (X (SChunk _ _ _ _ _ _ _ _ _ _ _ to_1) eq_refl _ _ _ reads_work); [eexists; reflexivity|left; eexists; reflexivity|intros _; left; reflexivity]. }
    { apply ng_chunk. pose proof (CBody cds (St (PChunk kc1) (with_keep q 1) lh (tr ++ [CaClose])) (St (PChunk kc2) (with_keep q 1) lh (tr ++ [CaClose])) false [] false true beg_one (St (PClose h k) q lh tr) z_way None [] z_way [] false reads_ [] []) as X.
      refine (X _ [] (SChunk _ _ _ _ _ _ _ _ _ _ _ to_2) eq_refl _ _ _ reads_work); [eexists; reflexivity|left; eexists; reflexivity|intros _; right; vm_compute; discriminate]. }
  - split; [vm_compute; reflexivity|]. split; [exact Ch|]. split; [exact Sm|]. intros p. apply Mt.
Qed.

(** ** The end of the first, and its answer *)
Definition first_kept : SE.kept := SE.mkKept z_one 68 0 (SE.cp_hand s_cop).
Definition out1 : out_ev := OutEv 0 true wtext Whole.
Definition one_over (l : life) (F : list oct_ev) : st := N None (Some first_kept) [] false z_one wtext false c0 [l] [out1] F.
Lemma answers_ s bg m0 tb nx g w ls E F m : whole s -> Meth s m -> resp_text m wresp = wtext ->
  NGoes (N (Some (Obj s true false false [] false true bg (Some m0) tb)) nx [] false g w false done_ ls E F)
        (N (Some (Obj s true false true [] false true bg (Some m0) tb)) nx [] false g (w ++ wtext) false (final done_ false (k_open done_)) ls (E ++ [OutEv (pred (List.length ls)) true wtext Whole]) F).
Proof.
  intros (w0 & p & x & Ew) Mt Tx. eapply ngoes_app; [eapply ngoes_app|].
  - eapply NgS; [apply Ng0|]. refine (SqAnswer cds _ _ wtext [] m wresp _ (NAnswer wtext [] false s false true bg (Some m0) tb nx [] g w false done_ ls E F ltac:(discriminate)) wresp_ok _ _ eq_refl Mt eq_refl _ _).
    + unfold counted. vm_compute. reflexivity.
    + rewrite app_nil_r. symmetry. exact Tx.
    + intros _. do 3 eexists. exact Ew.
    + intros e Pe. cbn [o_c] in Pe. rewrite Ew in Pe. injection Pe as <-. exact Logic.I.
  - apply ng_side. pose proof (NSend cds (Obj s true false true [] false true bg (Some m0) tb) nx wtext [] g w false done_ ls (E ++ [OutEv (pred (List.length ls)) true wtext Whole]) F ltac:(discriminate)) as X. rewrite app_nil_r in X. rewrite app_nil_l, app_nil_r. exact X.
  - apply ng_side. apply (NFinResp cds); [reflexivity|discriminate|discriminate].
Qed.
Theorem one_served m0 q lh tr F : lost F = 0%Z -> Q.rq_ch (c_rq m0) = 1%Z -> stands m0 = 68%Z -> (forall p, Meth (St p q lh tr) wpost) -> exists l F1,
  NGoes (n_one (o_one m0 (PChunk kc2) q lh tr true) z_way reads_ [] F) (one_over l F1) /\ lost F1 = 0%Z /\ c_ph (l_end l) = PEnd (EAcc z_one 83 five) /\ l_beg l = beg_one.
Proof.
  intros Lo Ch Sm Mt. set (s1 := St (PEnd (EAcc z_one 83 five)) q lh tr). exists (Life beg_one m0 s1 z_way z_one). eexists. split; [|split; [|split; reflexivity]].
  - eapply ngoes_app; [apply ng_chunk|].
    { pose proof (CBody cds (St (PChunk kc2) q lh tr) (St (PChunk kc3) q lh tr) false [] false true beg_one m0 z_way None [] z_way [] false reads_ [] [] F z_rest) as X.
      refine (X (SChunk _ _ _ _ _ _ _ _ _ _ _ to_3) eq_refl _ _ _ reads_work); [eexists; reflexivity|left; eexists; reflexivity|intros _; left; reflexivity]. }
    eapply ngoes_app; [apply ng_chunk|].
    { match goal with |- chunk _ (N _ _ _ _ _ _ _ _ _ _ ?f) _ => pose proof (CBody cds (St (PChunk kc3) q lh tr) s1 false [] false true beg_one m0 z_way None [] z_one [] false reads_ [] [] f []) as X end.
      refine (X _ eq_refl _ _ _ reads_work); [refine (SChunkEnd _ _ _ _ _ _ kc3 82 0 q lh tr _); vm_compute; reflexivity|eexists; reflexivity|right; do 3 eexists; reflexivity|].
      intros _. unfold s1; cbn [c_ph]. rewrite Sm. vm_compute. discriminate. }
    eapply ngoes_app; [apply ng_side|].
    { match goal with |- side _ (N _ _ _ _ _ _ _ _ _ _ ?f) _ => exact (NBodyEnd cds s1 false [] false true beg_one m0 z_way None [] z_one [] false reads_ [] [] f ltac:(do 3 eexists; reflexivity) reads_work) end. }
    eapply ngoes_app; [exact (answers_ s1 beg_one m0 z_way None z_one [] _ [] _ wpost ltac:(do 3 eexists; reflexivity) (Mt _) ltac:(vm_compute; reflexivity))|].
    apply ng_chunk. eapply (CKeep cds s1 beg_one m0 z_way None z_one wtext false _ _ _ _ first_kept); try reflexivity; [exact Ch|]. exists s_cop. split; [reflexivity|]. split; [reflexivity|]. vm_compute. reflexivity.
  - rewrite !DMJoint.PairRun.lost_app, Lo. vm_compute. reflexivity.
Qed.

(** ** The second *)
Definition z_both : list Z := Eval vm_compute in z_one ++ z_two.
Definition s_get : bytes := [x47; x45; x54].
Local Abbreviation more_in := DMJoint.PairTwo.more_in.
Local Abbreviation anew := DMJoint.PairTwo.anew.
Lemma head_two : exists h k q lh tr, quiet Quick (more_in m_one z_two) (St (PClose h k) q lh tr) /\ got (PClose h k) = m_one ++ z_two /\ gKeep (Q.ka_of q) 1%Z /\
  body_of q h k = PEnd (EAcc (m_one ++ z_two) 118 []) /\ Left (St (PClose h k) q lh tr) s_kept /\ (forall p r t, Meth (St p (with_keep q r) lh t) s_get).
Proof.
  do 5 eexists; split.
  { unfold DMJoint.PairTwo.more_in. step (eapply SLineOk; vm_compute; reflexivity). step host_ok. step store. prh. }
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split.
  { do 2 eexists; split; [reflexivity|]; split; [split; vm_compute; try reflexivity; repeat split; discriminate|]; split; [vm_compute; discriminate|vm_compute; reflexivity]. }
  intros ? ? ?. eexists. split; [do 3 eexists; split; [eapply ST.SpOrigin; vm_compute; [discriminate|reflexivity|reflexivity|reflexivity]|reflexivity]|vm_compute; reflexivity].
Qed.
Definition two_over (l l2 : life) (F : list oct_ev) : st := N None (Some s_kept) [] false z_both (wtext ++ wtext) false c0 [l; l2] [out1; OutEv 1 true wtext Whole] F.
Theorem two_served l F : lost F = 0%Z -> exists l2 F2, NGoes (one_over l F) (two_over l l2 F2) /\ lost F2 = 0%Z /\ c_ph (l_end l2) = PEnd (EAcc (m_one ++ z_two) 118 []).
Proof.
  intros Lo. destruct head_two as (h & k & q & lh & tr & R & G & Kr & Bo & Lf & Mt). set (m0 := St (PClose h k) q lh tr) in *. set (s1 := St (PEnd (EAcc (m_one ++ z_two) 118 [])) (with_keep q 1) lh (tr ++ [CaClose])).
  assert (W1 : whole s1) by (do 3 eexists; reflexivity).
  exists (Life (anew m_one) m0 s1 z_one z_both). eexists. split; [|split; [|reflexivity]].
  - eapply ngoes_app; [apply ng_side|].
    { pose proof (StNext cds first_kept fresh0 ltac:(repeat split)) as Sn. exact (NNew cds (Some first_kept) [] z_one wtext false c0 [l] [out1] F _ [] Sn eq_refl). }
    eapply ngoes_app; [apply ng_side|].
    { exact (NRead cds (anew m_one) (more_in m_one z_two) true false [] false false (anew m_one) None z_one (Some first_kept) [] z_one wtext false c0 [l] [out1] F z_two (SLine _ _ _ _ _ _ _ _ _ _ _ (CL.LRead (CL.Cfg (m_one ++ []) 0 (DMJoint.PairTwo.zlen m_one) RL.PNull (DMJoint.PairTwo.zlen m_one) RL.fresh) z_two)) ltac:(intros ? ?; discriminate) eq_refl eq_refl). }
    eapply ngoes_app; [exact (lift _ _ true false [] false false (anew m_one) None z_one (Some first_kept) [] z_both wtext false [l] [out1] F R)|].
    eapply ngoes_app; [apply ng_side|].
    { pose proof (NHandler cds h k q lh tr true false [] false false (anew m_one) None z_one (Some first_kept) [] z_both wtext false c0 [l] [out1] F 1 Kr) as X. cbv zeta in X. rewrite Bo in X. exact (X Logic.I eq_refl). }
    eapply ngoes_app; [apply ng_side; eapply (NCall _ _ _ _ _ _ _ _ _ _ _ Processed); reflexivity|].
    eapply ngoes_app; [apply ng_side|].
    { exact (NBodyEnd cds s1 false [] false true (anew m_one) m0 z_one (Some first_kept) [] z_both wtext false reads_ [l] [out1] F W1 reads_work). }
    eapply ngoes_app; [exact (answers_ s1 (anew m_one) m0 z_one (Some first_kept) z_both wtext _ [out1] F s_get W1 (Mt _ _ _) ltac:(vm_compute; reflexivity))|].
    apply ng_side. apply (NKeep cds s1 (anew m_one) m0 z_one (Some first_kept) z_both _ false _ _ _ F s_kept); try reflexivity; [exact Lf|]. exact (eq_sym G).
  - rewrite DMJoint.PairRun.lost_app, Lo. vm_compute. reflexivity.
Qed.
