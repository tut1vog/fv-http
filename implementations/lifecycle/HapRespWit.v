(** * IV579, IV586: the whole history is not empty

    - [answered_twice]: two equal requests, both read by HAProxy and by
      nginx, and two equal responses, both relayed.  Every premise of
      [HapRespObs.history] holds at once, and with no begun read SD-II's
      [HCC2] holds of requests and responses together, and so do [WF4] and
      [Cons4] of R-IV.  Two responses are
      written, two are taken by the client, two are relayed;
    - [undone_seen]: in the run [HapRelayRules.undone], where the rule
      [r_done] is off, the relay still lies in the forwarding record, but
      [LRespI] fails on the server connection.  So the clause that sees the
      wrong attribution is the one of the hop, not the one of the relay.

    Runs of function models; no octet of them was sent to a real program.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec H1Ser RHccI RHop2.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness.
From IVLife Require ConnSafe.
From IVLife Require Import HapOutput HapForward HapForwardWit HapBackConn HapBackWit HapLife HapReuse LifeHS HapMany HapServer HapServerWit HapSafe HapOrigin.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS HapToNgx HapToNgxWit.
From IVLife Require Import HapFwdRec HapFwdObs HapReads NgxReads HapFwdHops ReqProj HapReqC HapRelay HapRespSrc HapRelayRules HapRespObs HapRespHop4.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation qs := [q_post; q_post].
Local Abbreviation served := [(0, T1); (1, T1)].

Lemma answered : exists B t y, Hops unit top CF kf 1024 (fun i => i = SI.new_request) calls2 gHost (gCall 1001) (gDisp gT) gPrh gKeep qs [] B t /\
  yrun code unit (t_front unit t) y /\ y_x y = t_mid unit t /\ Served y served /\ length (b_log (x_back (t_mid unit t))) = 2 /\ length (y_wr y) = 2 /\ rel y = [((0, 0), 0); ((0, 1), 1)].
Proof.
  destruct front_post as (f & F). destruct run2 as (e & T & Rp & G). destruct (ygo code ys0 run_equal) as [y|] eqn:E; [|vm_compute in E; discriminate E].
  assert (R : yrun code unit f y) by (apply (ygo_run code unit f run_equal ys0 y (YR0 _ _ _) E); split; [exact (fr_one _ _ _ F)|split; [exact (fr_two _ _ _ F)|exact I]]).
  pose proof (run_x code unit f y R) as X. pose proof F as [F1 F2 F3 F4 F5 F6 _ _].
  exists (ser q_post ++ firstn 9 (ser q_post)), (mkHops unit f (y_x y) (t_post ++ t_post) e kept2), y. cbn [t_front t_mid].
  assert (P : b_sent (x_back (y_x y)) = t_post ++ t_post /\ b_log (x_back (y_x y)) = [(phi0, h_post); (phi0, h_post)] /\ (y_in y = T1 ++ T1) /\ length (y_wr y) = 2 /\ rel y = [((0, 0), 0); ((0, 1), 1)]) by (vm_compute in E; injection E as <-; repeat split; vm_compute; reflexivity).
  destruct P as (Es & El & Ei & Ew & Er). split; [|split; [exact R|split; [reflexivity|split; [|split; [rewrite El; reflexivity|auto]]]]].
  - split; cbn [t_front t_mid t_rcv t_ngx t_kept]; try assumption.
    + repeat constructor; try discriminate; vm_compute; reflexivity.
    + rewrite F2. reflexivity.
    + le_c.
    + exists []. rewrite app_nil_r. exact Es.
    + unfold sent_texts. cbn [t_mid]. rewrite El. unfold NgxHF.Short. vm_compute. discriminate.
  - apply served2; [exact El|exists []; rewrite Ei, app_nil_r; reflexivity|exact t1_ok|exact t1_ok].
Qed.

Theorem answered_twice : exists B t y ds o e2, Hops unit top CF kf 1024 (fun i => i = SI.new_request) calls2 gHost (gCall 1001) (gDisp gT) gPrh gKeep qs [] B t /\
  yrun code unit (t_front unit t) y /\ y_x y = t_mid unit t /\ Served y served /\ Sees unit qs [] t 2 [] ds o e2 /\ SeesResp y served o e2 2 /\
  HCC2 Held NgxHF.Corresponds FwdCorr e2 /\ R4.WF4 (hop4_of y o e2) /\ R4.Cons4 Held NgxHF.Corresponds FwdCorr (hop4_of y o e2) /\ length (ig o) = 2 /\ length (ic o) = 2 /\ length (ig (up e2)) = 2 /\ length (ic (up e2)) = 2 /\ fr e2 = [((0, 0), 0); ((0, 1), 1)].
Proof.
  destruct answered as (B & t & y & W & R & Ey & Sv & Ll & Lw & Er). pose proof (fun x X => proj1 (ok2 x X)) as K1. pose proof (fun x X => proj2 (ok2 x X)) as K2.
  destruct (sees_any unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads ltac:(lia) _ calls2 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs [] B t W 2 [] (IObs None [] None (cl_ig y) (cl_ic 2 y)) (IObs None [] None (up_ig served) (up_ic y)) (rel y) ltac:(constructor))
    as (ds & o & e2 & Se & Fr & I1 & G1 & C1 & I2 & G2 & C2). cbn [ip ig ic] in *.
  assert (Tw : length (ir (up e2)) = 2) by exact (two_read unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads ltac:(lia) _ calls2 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs [] B t W 2 [] ds o e2 Se).
  assert (Sr : SeesResp y served o e2 2) by (split; try assumption; rewrite Tw; exact (le_n 2)).
  assert (Lr : length (y_rd y) = 2) by (assert (Q : length (rel y) = 2) by (rewrite Er; reflexivity); destruct (relay_ends code unit _ y R 1 1 (proj2 (proj1 (rel_relayed unit _ y R (0, 1) 1) ltac:(rewrite Er; right; left; reflexivity)))) as (_ & _ & _ & z & _ & _ & _ & _ & Ez & _);
    assert (1 < length (y_rd y)) by (apply nth_error_Some; congruence); pose proof (read_made unit t y served R Sv) as L; cbn in L; lia).
  exists B, t, y, ds, o, e2. repeat (split; [assumption|]). split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
  - apply (history unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads ltac:(lia) _ calls2 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs [] B t W y served R Ey Sv 2 [] ds o e2 2 Se (le_n 2) ltac:(rewrite Ll; exact (le_n 2)) Sr).
    rewrite I1, I2. split; apply fits_none.
  - exact (wf4 unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads ltac:(lia) _ calls2 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs [] B t W y served R Ey Sv 2 [] ds o e2 2 Se (le_n 2) ltac:(rewrite Ll; exact (le_n 2)) Sr).
  - apply (cons4 unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads ltac:(lia) _ calls2 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs [] B t W y served R Ey Sv 2 [] ds o e2 2 Se (le_n 2) ltac:(rewrite Ll; exact (le_n 2)) Sr).
    rewrite I1, I2. split; apply fits_none.
  - rewrite G1. unfold cl_ig. rewrite length_map. exact Lw.
  - rewrite C1. unfold cl_ic, taken_as. rewrite length_combine, length_seq, length_firstn, length_map, Lw. reflexivity.
  - rewrite G2. reflexivity.
  - rewrite C2. unfold up_ic. rewrite length_map. exact Lr.
  - rewrite Fr. exact Er.
Qed.

Theorem undone_seen : exists f s, yrun (Rules false true true) unit f s /\ Served s [(0, T1); (1, T2)] /\ (forall a k, In (a, k) (rel s) -> In (a, k) (fwds 0 (y_x s))) /\
  forall (o : @iobs request) w, ig o = up_ig [(0, T1); (1, T2)] -> ic o = up_ic s -> 1 < length w -> ~ LRespI o w.
Proof.
  destruct front_post as (f & F). destruct (ygo (Rules false true true) ys0 run_undone) as [s|] eqn:E; [|vm_compute in E; discriminate E].
  assert (R : yrun (Rules false true true) unit f s) by (apply (ygo_run _ unit f run_undone ys0 s (YR0 _ _ _) E); split; [exact (fr_one _ _ _ F)|split; [exact (fr_two _ _ _ F)|exact I]]).
  exists f, s. split; [exact R|]. vm_compute in E. injection E as <-. split; [apply served2; [reflexivity|exists T2; vm_compute; reflexivity|exact t1_ok|exact t2_ok]|]. split.
  - intros a k I. vm_compute in I. destruct I as [I|[]]. injection I as <- <-. right. left. reflexivity.
  - intros o w G C L Q. destruct (Q 1 L) as (P & _). rewrite G, C in P. vm_compute in P. discriminate P.
Qed.
