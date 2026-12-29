(** * IV999 (file DeltaFactWit): the facts of the two ways of [DeltaFlowWit]

    The histories are those of [DeltaFlowWit.two_histories], and nothing is
    said here of SD 2.0.

    - Half way HAProxy passes on a response that nginx has not sent whole:
      it is under way, HAProxy has decided that two octets of content belong
      to it, and one was passed on.
    - Normal completion: at the moment 9 it is generated to its end, and one
      octet is not sent; at the moment 10 all is sent; the client has not
      read it whole.
    - Early close: at the moment 9 it is still under way with the octets it
      had, and is given up, because nginx ended the connection; HAProxy has
      closed, and the client has seen that.  It is never generated to its
      end.

    Runs of function models: no octet was sent to a real program.  No
    axiom. *)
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
From IVDelta Require Import DeltaBothWit DeltaReplyWit.
From IVDelta Require DeltaStream.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation cgot t := (HccClient.c_got (t_k unit t)).
Local Abbreviation QS := [q_exp; q_exp].
Local Abbreviation IRw := (fun i : SI.req_init => i = SI.new_request).
Local Abbreviation ENV2 := (Env2 unit 1024 hd2 QS [] cxh).
Local Abbreviation WAIT := (DeltaTexts.wait_on unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] QS [] cxh rstrict).
Local Abbreviation PAIR := (DeltaBoth.Pair unit hd2 QS).
Local Abbreviation wrote t := (l_W (h_l unit (t_e unit t))).

Local Abbreviation SCENE := (Scene unit 1024 hd2 QS []).
Local Abbreviation Xs := (xstep Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] Asks100 true).
Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation fresh0 := ConnWit.NgxC.fresh0.
Local Abbreviation Sst := (Sst unit).
Local Abbreviation Est := (Est unit).
Local Abbreviation had := (had unit hd2).
Local Abbreviation TSTEP := (tstep unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation St2 f x n := (Est hd2 (Sst f (fst x)) (snd x) th n).
Local Abbreviation PSTEP := (pstep unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation PLRUN := (plrun unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation FSTEP := (fstep unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation FSTEPS := (fsteps unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
Local Abbreviation FRUN := (frun unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] rstrict QS).
From FvHttp Require Import HXGrow HXGrowFact HXGrowFrame.
From IVDelta Require DeltaDuo DeltaSent DeltaJoint DeltaJointWit.
From IVDelta Require Import DeltaStreamWit DeltaFlow DeltaFlowOn DeltaFlowJoint.
Local Ltac facts := first [eassumption|exact cf_ok|exact cf_quiet|exact cf_init|exact cf_reads|exact cap_ok|exact ok1|exact asks_same|exact NgxHFWitness.calls|exact HapStops.cf_stops|exact (fun i X => X)|exact (fun x X => False_ind _ X)].
Local Abbreviation cp k := (Cur m_post hh true 3 k).
Local Abbreviation Str := (Str unit).
Local Abbreviation the := (text unit).
Local Abbreviation at_t s := (pl_t unit (st_p unit s)).
Local Abbreviation SFOL := (DeltaFlowOn.SFol unit hd2 QS).
Local Abbreviation UFOL := (DeltaSent.UFol unit QS).
Local Abbreviation SDOM := (SDom unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] QS cxh rstrict).
From FvHttp Require Import HXPledge HXReply HXWrite HFXOctets.
From IVDelta Require Import DeltaJoint DeltaFlowWit DeltaFact.
From IVDelta Require DeltaFirm.
Local Abbreviation FA := (FactAt unit QS).
Local Abbreviation W1 := (evs (l_W (snd (N 4)))).
Local Abbreviation WP := (evs (l_W (snd NP))).
Local Abbreviation O1 := (p_out (at_ (N 4))).
Local Abbreviation OP := (p_out (at_ NP)).
Lemma n1_nums : length (finals W1) = 0 /\ DeltaSent.started W1 T1 = 1 /\ now_up (at_ (N 4)) = 0 /\ length O1 = 25 /\ p_pos (at_ (N 4)) = 25.
Proof. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity. Qed.
(** What is generated to the end, half way and at the end. *)
Definition tw : bytes := skipn 25 OP.
Lemma np_gave : nth_error (gave_ (map (ev_tx OP) WP ++ []) (DeltaSent.started WP 119 + 0)) 1 = Some (0, 25, tw, true) /\ length tw = 95. Proof. split; vm_compute; reflexivity. Qed.
Lemma n4_part : firstn 94 tw = part true hh f1 1 /\ length (part true hh f1 1) = 94. Proof. split; vm_compute; reflexivity. Qed.
Section Facts.
Variables (ck cd : ccfg) (sd su : scfg) (hr : hrule).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist su = true) (Lv : k_lv su = Must) (Q1c : c_persist ck = true) (Q2 : k_persist sd = true) (Lw : k_lv sd = Must).
Local Abbreviation SJREL := (SJRel unit hd2 QS ck cd sd su hr).
Lemma way1 s p f n f0 sh ce : s = Str p (Some (cp 1)) T1 T1 f0 sh ce -> t_e unit (pl_t unit p) = St2 f (N 4) n -> f0 <> Lost ->
  going_state unit s = Some (Going_ 1 0 25 (firstn 94 tw) true (match f0 with RplyStream.Runs => false | _ => true end)).
Proof.
  intros -> Tp Fl. destruct n1_nums as (Z1 & Z2 & _ & Z4 & _). destruct hh_at as (_ & _ & _ & O4 & _). destruct n_in as (I0 & _ & I4 & _).
  assert (Ew : waits (p_of unit (h_s unit (t_e unit (pl_t unit p)))) = f1) by (rewrite (waits_at _ _ _ _ Tp (or_introl eq_refl)), I0; exact I4).
  unfold going_state, dropped, begun, DeltaFlow.made, no_of. cbn [st_c st_p st_out st_fate]. rewrite (prog_at _ _ _ _ Tp), Z4. unfold the_part. cbn [cu_ka cu_h cu_k]. rewrite Ew. rewrite !Tp. cbn [h_l]. rewrite Z1, Z2, (proj1 n4_part).
  assert (Le : (25 <=? T1) = true) by (apply Nat.leb_le; unfold T1; lia). rewrite Le. unfold whole_now. cbn [cu_h cu_k]. rewrite O4. cbn [Nat.leb andb negb]. reflexivity.
Qed.
Theorem facts_two_ways : exists hw hc Jw Jc, SDOM hw 10 /\ SDOM hc 9 /\ SJREL hw 10 Jw /\ SJREL hc 9 Jc /\ length tw = 95 /\
  (* half way, in both *)
  (forall h J, h = hw /\ J = Jw \/ h = hc /\ J = Jc ->
    FA h J 4 (FGoing (Going_ 1 0 25 (firstn 94 tw) true false)) /\ FA h J 4 (FFramed 1 0 25 117 (BLen 2) 1) /\ (exists rd md, md <= 4 /\ FA h J 4 (FFrom 1 1 rd md)) /\ ~ exists w, FA h J 4 (FStop w)) /\
  (* normal completion: generated, then sent, and not read whole *)
  (FA hw Jw 9 (FGave Front 1 0 25 tw true) /\ (exists z, FA hw Jw 9 (FSent Front ToClient z) /\ length z = 119) /\ (exists z, FA hw Jw 10 (FSent Front ToClient z) /\ length z = 120) /\
    (~ exists g, FA hw Jw 9 (FGoing g)) /\ (~ exists p i a e fin, FA hw Jw 9 (FRead Front p i a e fin)) /\ ~ exists w, FA hw Jw 9 (FStop w)) /\
  (* early close: given up *)
  (FA hc Jc 9 (FGoing (Going_ 1 0 25 (firstn 94 tw) true true)) /\ FA hc Jc 9 (FStop By_server) /\ FA hc Jc 9 (FShut Front) /\ FA hc Jc 9 (FSaw Front) /\ (exists z, FA hc Jc 9 (FSent Front ToClient z) /\ length z = 119) /\
    ~ exists k r i a t fin, 1 <= r /\ k <= 9 /\ FA hc Jc k (FGave Front r i a t fin)).
Proof.
  destruct two_histories as (hw & hc & Dw & Dc & Sm & (p & f & m0 & s0 & W4 & _ & _ & Tp) & Bg4 & _ & _ & N9 & O9 & O10 & L9 & _ & Bc & G9 & C9 & F9 & Sh9 & Ce9 & (pw & fw & nw & Ew & Tw & Ow & Kw & Shw & Cew) & (pc & fc & nc & Ec & Tc)).
  assert (H4 : hc 4 = hw 4) by (apply Sm; lia).
  assert (X : exists J, SJREL hw 10 J) by (eapply sjoint_there; [..|exact Dw]; facts). destruct X as (Jw & Aw). assert (X : exists J, SJREL hc 9 J) by (eapply sjoint_there; [..|exact Dc]; facts). destruct X as (Jc & Ac).
  exists hw, hc, Jw, Jc. do 4 (split; [assumption|]). split; [exact (proj2 np_gave)|]. pose proof t1_is as Tn. destruct n1_nums as (Z1 & Z2 & Z3 & Z4 & Z5). destruct hh_at as (_ & _ & O3 & O4 & _).
  assert (Dv : forall k, k <= 10 -> down_view Jw k = down_state unit hd2 QS (hw k)) by (intros k Lk; eapply down_view_is; [..|exact Dw|exact Aw|exact Lk]; facts).
  assert (Dvc : forall k, k <= 9 -> down_view Jc k = down_state unit hd2 QS (hc k)) by (intros k Lk; eapply down_view_is; [..|exact Dc|exact Ac|exact Lk]; facts).
  assert (Gv : forall k, k <= 10 -> going_view Jw k = going_state unit (hw k)) by (intros k Lk; eapply going_view_is; [..|exact Dw|exact Aw|exact Lk]; facts).
  assert (Gvc : forall k, k <= 9 -> going_view Jc k = going_state unit (hc k)) by (intros k Lk; eapply going_view_is; [..|exact Dc|exact Ac|exact Lk]; facts).
  assert (Half : forall h J M, SDOM h M -> SJREL h M J -> 4 <= M -> h 4 = hw 4 -> going_view J 4 = going_state unit (h 4) ->
    FA h J 4 (FGoing (Going_ 1 0 25 (firstn 94 tw) true false)) /\ FA h J 4 (FFramed 1 0 25 117 (BLen 2) 1) /\ (exists rd md, md <= 4 /\ FA h J 4 (FFrom 1 1 rd md)) /\ ~ exists w, FA h J 4 (FStop w)).
  { intros h J M D A L Eh Gh. assert (Eh4 : h 4 = Str p (Some (cp 1)) T1 T1 RplyStream.Runs false false) by (rewrite Eh; exact W4). assert (Ch : st_c unit (h 4) = Some (cp 1)) by (rewrite Eh4; reflexivity). split; [|split; [|split]].
    - apply FA_going. rewrite Gh. exact (way1 _ _ _ _ _ _ _ Eh4 Tp ltac:(discriminate)).
    - pose proof (FA_framed unit QS h J 4 _ Ch) as Q. rewrite Eh4 in Q. cbn [st_p cu_h cu_k] in Q. rewrite (prog_at _ _ _ _ Tp), Z3, Z5, O3, O4 in Q. rewrite Tp in Q. cbn [h_l] in Q. rewrite (proj2 n_logs) in Q. exact Q.
    - assert (Y : exists ca c0, nth_error (sj_causes J) (length (l_W (h_l unit (t_e unit (at_t (h 4)))))) = Some ca /\ ca_src ca = length (l_R (h_l unit (t_e unit (at_t (h 4))))) /\ ca_made ca <= 4 /\ st_c unit (h (ca_made ca)) = Some c0).
      { assert (Z : exists ca c0, nth_error (sj_causes J) (length (l_W (h_l unit (t_e unit (at_t (h 4)))))) = Some ca /\ ca_src ca = length (l_R (h_l unit (t_e unit (at_t (h 4))))) /\ ca_made ca <= 4 /\ st_c unit (h (ca_made ca)) = Some c0 /\ cu_m c0 = cu_m (cp 1) /\ cu_h c0 = cu_h (cp 1) /\
          opens (cu_m (cp 1)) (waits (p_of unit (h_s unit (t_e unit (at_t (h (ca_made ca))))))) = Some (cu_h (cp 1)) /\ oh_len (cu_h (cp 1)) <= pl_up unit (st_p unit (h (ca_made ca))) /\ p_pos (p_of unit (h_s unit (t_e unit (at_t (h (ca_made ca)))))) = p_pos (p_of unit (h_s unit (t_e unit (at_t (h 4))))))
          by (eapply DeltaFirm.framed_when; [..|exact D|exact A|exact L|exact Ch]; facts).
        destruct Z as (ca & c0 & Y1 & Y2 & Y3 & Y4 & _). exists ca, c0. auto. }
      destruct Y as (ca & _ & Y1 & Y2 & Y3 & _). rewrite Eh4 in Y1, Y2. cbn [st_p] in Y1, Y2. rewrite Tp in Y1, Y2. cbn [h_l] in Y1, Y2. rewrite (proj1 n_logs) in Y1. rewrite (proj2 n_logs) in Y2. exists (ca_read ca), (ca_made ca). split; [exact Y3|]. pose proof (FA_from unit QS h J 4 1 ca Y1 Y3) as Q; rewrite Y2 in Q; exact Q.
    - intros (w & Q). inversion Q as [c0 g Vf| | | | |w0 E]; subst; [inversion Vf|]. rewrite Eh4 in E. discriminate E. }
  split.
  { intros h J [(-> & ->)|(-> & ->)]; [apply (Half hw Jw 10 Dw Aw ltac:(lia) eq_refl (Gv 4 ltac:(lia)))|apply (Half hc Jc 9 Dc Ac ltac:(lia) H4 (Gvc 4 ltac:(lia)))]. }
  split.
  { assert (S9 : down_state unit hd2 QS (hw 9) = down_state unit hd2 QS (hw 9)) by reflexivity. split; [|split; [|split; [|split; [|split]]]].
    - apply (FA_view _ _ _ _ _ Front). cbn iota. rewrite (Dv 9) by lia. apply VF_gave. unfold down_state. cbn [v_gave]. unfold last_item, dropped, DeltaFlow.made, out_items. rewrite N9, O9, Ew. cbn [Whole st_p]. rewrite (prog_at _ _ _ _ Tw), Tw. cbn [h_l]. exact (proj1 np_gave).
    - eexists. split; [apply (FA_view _ _ _ _ _ Front); apply VF_rsp|]. cbn iota. rewrite (Dv 9) by lia. unfold down_state. cbn [v_rsp]. rewrite length_firstn, O9, L9. reflexivity.
    - eexists. split; [apply (FA_view _ _ _ _ _ Front); apply VF_rsp|]. cbn iota. rewrite (Dv 10) by lia. unfold down_state. cbn [v_rsp].
      assert (R10 : FRUN (hw 10)) by (eapply sdom_run; [exact Dw|lia]). assert (Z : length (cgot (at_t (hw 10))) <= st_got unit (hw 10) <= st_out unit (hw 10) /\ st_out unit (hw 10) <= length (the (hw 10)) /\ (st_shut unit (hw 10) = true -> st_c unit (hw 10) <> None -> st_fate unit (hw 10) <> RplyStream.Runs) /\ (st_ceof unit (hw 10) = true -> st_shut unit (hw 10) = true /\ st_got unit (hw 10) = st_out unit (hw 10))) by (eapply outs_s; [..|exact R10]; facts).
      rewrite length_firstn, O10 in *. lia.
    - intros (g & Q). inversion Q as [c0 g0 Vf|g0 G| | | |]; subst; [inversion Vf|]. rewrite (Gv 9) in G by lia. unfold going_state in G. rewrite N9 in G. discriminate G.
    - intros (q & i & a & e & fin & Q). inversion Q as [c0 g0 Vf| | | | |]; subst. inversion Vf as [| | | | | | |p0 i0 a0 e0 f0 Nn| | |]; subst. rewrite (Dv 9) in Nn by lia. unfold down_state in Nn. cbn [v_read] in Nn. rewrite Ew in Nn. cbn [Whole st_p] in Nn. rewrite Kw in Nn. cbn in Nn. destruct q; discriminate Nn.
    - intros (w & Q). inversion Q as [c0 g Vf| | | | |w0 E]; subst; [inversion Vf|]. rewrite Ew in E. discriminate E. }
  assert (Gu : FA hc Jc 9 (FGoing (Going_ 1 0 25 (firstn 94 tw) true true))) by (apply FA_going; rewrite (Gvc 9) by lia; exact (way1 _ _ _ _ _ _ _ Ec Tc ltac:(discriminate))).
  split; [exact Gu|]. split; [apply FA_stop; rewrite F9; reflexivity|].
  split; [apply (FA_view _ _ _ _ _ Front); apply VF_shut; cbn iota; rewrite (Dvc 9) by lia; exact Sh9|]. split; [apply (FA_view _ _ _ _ _ Front); apply VF_saw; cbn iota; rewrite (Dvc 9) by lia; exact Ce9|].
  assert (Lc : length (the (hc 9)) = 119).
  { rewrite Ec. unfold text. cbn [st_p st_c]. unfold the_part. cbn [cu_ka cu_h cu_k]. destruct n_in as (I0 & _ & I4 & _). rewrite length_app, (waits_at _ _ _ _ Tc (or_introl eq_refl)), I0, I4, (prog_at _ _ _ _ Tc), Z4, (proj2 n4_part). reflexivity. }
  split.
  { eexists. split; [apply (FA_view _ _ _ _ _ Front); apply VF_rsp|]. cbn iota. rewrite (Dvc 9) by lia. unfold down_state. cbn [v_rsp]. rewrite length_firstn, Lc, Ec. cbn [st_out]. rewrite Tn. reflexivity. }
  intros (k & r & i & a & t & fin & Lr & Lk & Q).
  assert (V : FA hc Jc 9 (FGave Front r i a t fin)) by (eapply (done_stays unit 1024); [exact Lk|exact Logic.I|exact Q]).
  assert (Lt : r < go_nth (Going_ 1 0 25 (firstn 94 tw) true true)) by (eapply going_last; [..|exact Dc|exact Ac|apply le_n|exact Gu|exact V]; facts). cbn in Lt. lia.
Qed.
End Facts.
(** [DeltaFirm.firm_response] is not about nothing: in the history that goes
    on, the response of which HAProxy decided the end at the moment 1 is read
    whole by the moment 9, and it ends where the decision says. *)
Theorem firm_reached : exists h c e, SDOM h 10 /\ st_c unit (h 1) = Some c /\ oh_bound (cu_h c) = BLen 2 /\ nth_error (l_R (h_l unit (t_e unit (at_t (h 9))))) 1 = Some e /\ ev_fin e = true /\ ev_at e = (25, 25 + (117 + 2)).
Proof.
  destruct two_histories as (hw & hc & Dw & _ & _ & (p & f & m0 & s0 & _ & _ & W1' & Tp) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (pw & fw & nw & Ew & Tw & _) & _).
  destruct hh_at as (_ & _ & O3 & O4 & _). destruct r_read as ((e & Re & _) & _). pose proof (n_at NF (or_intror eq_refl)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ln).
  assert (C1 : st_c unit (hw 1) = Some (cp 0)) by (rewrite W1'; reflexivity). assert (N1 : nth_error (l_R (h_l unit (t_e unit (at_t (hw 9))))) 1 = Some e) by (rewrite Ew; cbn [Whole st_p]; rewrite Tw; cbn [h_l]; rewrite Re, nth_error_app2 by (rewrite Ln; lia); rewrite Ln; reflexivity).
  assert (Nr : length (l_R (h_l unit (t_e unit (at_t (hw 1))))) = 1) by (rewrite W1'; cbn [st_p]; rewrite Tp; exact (proj2 n_logs)). assert (Ps : p_pos (p_of unit (h_s unit (t_e unit (at_t (hw 1))))) = 25) by (rewrite W1'; cbn [st_p]; rewrite (prog_at _ _ _ _ Tp); vm_compute; reflexivity).
  assert (F : ev_fin e = true /\ ev_at e = (p_pos (p_of unit (h_s unit (t_e unit (at_t (hw 1))))), p_pos (p_of unit (h_s unit (t_e unit (at_t (hw 1))))) + (oh_len (cu_h (cp 0)) + 2))).
  { eapply DeltaFirm.firm_response with (h1 := hw) (h2 := hw) (k1 := 1) (k2 := 1) (j := 9) (M1 := 10) (M2 := 10) (c := cp 0) (c2 := cp 0); try exact Dw; try exact C1; try lia; try exact O4; try (rewrite Nr; exact N1); try (split; [reflexivity|split; reflexivity]); facts. }
  rewrite Ps in F. cbn [cu_h] in F. rewrite O3 in F. destruct F as (F1 & F2). exists hw, (cp 0), e. auto 10.
Qed.
