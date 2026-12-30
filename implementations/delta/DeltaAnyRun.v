(** * IV1041 (file DeltaAnyRun): one request forwarded and answered, before a
      client that writes what it wants

    - [lifted]: each run of [HccEarlyRun] is one with the parser
      [DeltaAnyStage.CM] and with the policy [Eager], in which the client may
      write any octets at any time.  HAProxy reads the same: no part of the
      octets of those runs has a mark that [CM] sets and [CF] does not
      ([all_free]).
    - [one_round]: such a run after its first request.  nginx answered it
      ahead of its body, HAProxy passed on both responses, and nginx read the
      body and dropped it.  HAProxy and nginx are between two requests.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HSExec H1Ser RSer RResp5 RField5.
From FvHttp Require SNTarget.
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
From IVLife Require HapPartial NgxPartial HapStops.
From IVLife Require Import HccPartial RespCut RespEvents HccExpand HccMerge HapInterim NgxInterim HccInterim HccInterimWit HapFeed HapFeedOut HapFeedSrc HccFeed HccFeedWit NgxLate NgxLateRun NgxLateNext HccLate HccLateWit.
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccLess HccEarly HccEarlyWit HccEarlyTwo NgxOctets HapNums NgxPlace HapWire HccWhose.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecHash.
From IVLife Require HapNgxWit ConnWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
From IVLife Require Import HccEarlyRun HccOctets HccXLess HccXSeen.
From FvHttp Require Import HFOctets XOne XOneDec XOneH1B XOneH1Ex.
From FvHttp Require XOneH1Hist XOneView HFUri HFConnEx Exec.
From Stdlib Require String.
Import String.StringSyntax.
Local Open Scope nat_scope.

From IVLife Require Import HccXRun HccXLook HccXSafe HccPlainRun.
From IVLife Require Import HccXSafeWit HccConn HccTwoLook HapTaken HapReason HccClient HccTwoSeen HccTwoFirst HccTwoSafe.
From FvHttp Require Import XTwo.

From IVLife Require Import HccTwoWit.
From FvHttp Require Import HFContext HFServerRead HFConn HFClientConn HFServerConn HFXRun HFXInst QAFrame QAPace.
From IVLife Require Import NgxShut RplyLook RplyPlus.
From IVDelta Require DeltaTexts DeltaUp DeltaDown DeltaBoth DeltaReply.
From IVLife Require Import RplyPart RplyCli RplyStream.
From FvHttp Require TRCommon TRDesync TRUnits.
From IVLife Require Import RplyPart RplyStream.
From IVDelta Require Import DeltaTable DeltaAnyRead DeltaAnyText DeltaAnyState DeltaAnyTab DeltaAnyRefuse DeltaAnySafe DeltaAnyAll DeltaAnyOld DeltaAnyStage.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation IRw := (fun i : SI.req_init => i = SI.new_request).
Local Abbreviation QF := (quiet_stages unit top CF).
Local Abbreviation QM := (quiet_stages unit top CM).
Local Abbreviation QS := [q_exp; q_exp].
Local Abbreviation Sst := (Sst unit).
Local Abbreviation Est := (Est unit).
Local Abbreviation had := (had unit hd2).
Local Abbreviation fresh0 := ConnWit.NgxC.fresh0.
Local Abbreviation Xs := (xstep Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 true).
Local Abbreviation SCENE := (Scene unit 1024 hd2 QS []).

(** ** From the parser of the earlier runs to [CM], and to a client that
      writes what it wants *)
Local Abbreviation ErunM := (egrun unit top CM kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Eager hd2 []).
Local Abbreviation EsM := (egstep unit top CM kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Eager hd2 []).
Definition parts_free (x : bytes) : bool := forallb (fun n => forallb (fun m => (mark_bits (firstn m (skipn n x)) =? 0)%N) (seq 0 (S (length x)))) (seq 0 (S (length x))).
Lemma parts_are x : parts_free x = true -> forall p y z, x = p ++ y ++ z -> no_marks y.
Proof.
  intros F p y z ->. unfold parts_free in F. pose proof (proj1 (forallb_forall _ _) F (length p) ltac:(apply in_seq; rewrite !length_app; lia)) as G. clear F. pose proof (proj1 (forallb_forall _ _) G (length y) ltac:(apply in_seq; rewrite !length_app; lia)) as F. clear G. cbv beta in F.
  rewrite List.skipn_app, List.skipn_all, Nat.sub_diag in F. cbn [app skipn] in F. rewrite List.firstn_app, List.firstn_all, Nat.sub_diag in F. cbn [firstn] in F. rewrite app_nil_r in F. apply N.eqb_eq in F. exact F.
Qed.
Lemma all_free : parts_free all_c = true. Proof. vm_compute. reflexivity. Qed.
Lemma sends_only e : Erun2 e -> starts (h_c unit e) all_c.
Proof. induction 1 as [|e e' _ IH S]; [exists (bd ++ hd2 ++ bd); reflexivity|]. destruct S; cbn [h_c] in *; try exact IH. assumption. Qed.
Theorem lifted e : Erun2 e -> ErunM e.
Proof.
  induction 1 as [|e e' R IH S]; [exact (EG0 unit top CM kf 1024 _ _ _ _ _ _ _ _ _ _ hd2 [])|]. eapply EGS; [exact IH|].
  destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e R) as ([O1 _ O3 _ _ _] & _). pose proof (sends_only e R) as (z2 & Z2).
  destruct S as [c s l r n x H|c s l r n s' l' H1 H2 H3|c s l r n x H|c s l r n n' H1 H2 H3].
  - apply EClient. exact Logic.I.
  - apply EHap; [|exact H2|exact H3]. cbn [gof h_c h_s h_l h_r h_n g_s g_l g_c] in *. refine (sstep_same 1024 hd2 s l s' l' ltac:(apply Nat.leb_le; vm_compute; reflexivity) O1 _ H1).
    intros P x E. destruct O3 as (z1 & Z1). refine (parts_are _ all_free P x (z1 ++ z2) _). rewrite Z2, Z1, E, <- !app_assoc. reflexivity.
  - apply ENet. exact H.
  - apply ENgx; assumption.
Qed.

(** ** One request, forwarded, answered, and relayed *)
Lemma one_round : exists wC ftr nc, Erun2 (Est (hd2 ++ bd) (Sst (Fr unit (begin unit QF false hd2) [] (begin unit QF false hd2) ftr (LOut, wC)) (fst V5)) (snd V5) (th ++ bd) nc) /\
  (forall q, had (Sst (Fr unit (begin unit QF false hd2) [] (begin unit QF false hd2) ftr (LOut, wC)) q) = hd2 ++ bd) /\ HapServerWit.Done wC [] bd /\ so_far unit wC = Some h_exp /\
  j_cur (x_j nc) = None /\ length (j_lives (x_j nc)) = 1 /\ x_e nc = EA /\ i_wire (x_i nc) = i2 /\ j_got (x_j nc) = ReqLineStep.zs t_exp /\
  SCENE (gof unit (Est (hd2 ++ bd) (Sst (Fr unit (begin unit QF false hd2) [] (begin unit QF false hd2) ftr (LOut, wC)) (fst V5)) (snd V5) (th ++ bd) nc)).
Proof.
  destruct run_v as (R0 & R1 & R2 & R3). destruct puts_v as (P1 & P2 & P3). destruct ends_v as ((I2 & W2 & T2) & I3 & (I4 & W4 & T4) & (I5 & W5' & T5)). destruct at_v as (D0 & DB & D1). destruct head_v as (H1 & H2 & H3 & (_ & _ & H4)).
  set (b0 := begin unit QF false hd2) in *.
  assert (H0 : forall q, had (Sst (front0 unit b0) q) = hd2) by (intros q; vm_compute; reflexivity).
  destruct (round1 [] hd2 (front0 unit b0) (q0, l0) [] None false [] [] [] [] [] Y1 Y2 Y3 V2 V3 V4 life_a (BFirst IRw [] SI.new_request fresh0 [] eq_refl ltac:(repeat split)) eq_refl eq_refl H0 D0 ltac:(exists []; reflexivity) H1 eq_v H2 R0 R1 R2 H3 puts_w P1 P2 H4 T4 I2 I3 DB ltac:(exists (hd2 ++ bd); unfold all_c; rewrite <- !app_assoc; reflexivity) eq_refl)
    as (m0 & s0 & s1 & f & f3 & f7 & wC & G1 & G2 & G3 & (Bw & Xt & _ & Gm & _ & _ & _ & Gs & _) & _ & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  match type of G1 with go _ ?g => set (a := g) in * end. match type of G3 with go _ ?g => set (b := g) in * end.
  pose proof (goes_on m0 s1 f (Xt eq_refl) Gm Gs) as S9. match type of S9 with Xs _ ?n => set (nc := n) in * end.
  assert (Gz : exists z, ReqLineStep.zs (([] ++ th) ++ bd) = j_got (x_j nc) ++ z) by (exists []; symmetry; apply app_nil_r).
  assert (Lc : lost (f ++ [FKept 0]) = 0%Z) by (rewrite lost_app, (way_lost _ _ Bw); reflexivity).
  assert (Hc7 : starts (had (Sst f7 q0)) (hd2 ++ bd)) by (rewrite F5; apply starts_refl).
  set (c := Est (hd2 ++ bd) (Sst f7 (fst V5)) (snd V5) (([] ++ th) ++ bd) nc).
  assert (G4 : go b c) by exact (go_app _ _ _ (go_ngx _ _ _ _ _ _ (XgS _ _ _ _ (Xg0 _ _) S9) Gz (reads_all _ nc Gz Lc)) (go_chain _ _ _ _ _ _ nc (hgo_pair (hd2 ++ bd) f7 i2 V4 cG V5 R3 P3 Hc7))).
  assert (Rc : Erun2 c) by (refine (go_run _ _ (go_run _ _ (go_run _ _ (go_run _ _ _ G1) G2) G3) G4); apply EG0).
  destruct f7 as [ff fk fn ftr fat]. cbn [f_from f_kept f_now f_at front0] in F1, F2, F3, F4. subst ff fk fn fat.
  exists wC, ftr, nc. split; [exact Rc|]. split; [exact F5|]. split; [exact F6|]. split; [exact F7|]. do 5 (split; [vm_compute; reflexivity|]).
  destruct whole_logs as (_ & _ & Lg5 & _). pose proof F6 as (_ & _ & Dn & Bk & _ & _ & _).
  refine (scene_at (hd2 ++ bd) (Fr unit b0 [] b0 ftr (LOut, wC)) (fst V5) _ _ nc [t_exp] ltac:(exists (hd2 ++ bd); unfold all_c; rewrite <- !app_assoc; reflexivity) (or_introl eq_refl) F8 (or_intror Bk) (or_introl Dn) Lg5 short1 _). intros o1 Eo. discriminate Eo.
Qed.
