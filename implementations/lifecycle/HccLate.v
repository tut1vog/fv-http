(** * IV794, IV795: client, HAProxy and nginx in time, with bodies that come
      late to nginx and a connection that is used again

    [kgstep] is [HccFeed.gstep] with the steps [NgxLateRun.kstep] for nginx:
    a request whose body came later than its header section may be followed
    by another one.  The order in time is that of [HccFeed]: a component
    gets only octets that are there at that time.

    - [old_grun]: each run of [HccFeed] is one here;
    - [late_order]: what the receivers have is, at each moment, a front part
      of what the senders gave.  This is about the run itself;
    - [late_causal]: with the run of nginx that [NgxLateRun.brought] puts
      beside it, the state satisfies [HccFeed.Causal].  That other run is
      not in time with the client: it has read a finished request's body
      before the 100 for it.  Only the state at the moment is used;
    - [order_causal], [order_observed]: the same from the premise [Order]
      alone, for states that other runs reach ([HccEarly]);
    - [late_ngx], [late_partial], [late_interim], [late_observed]: the
      results of [HccFeed] for these runs.  The verdict is that of HCC v1 on
      the same record ([HccExpand.merge]); its definitions are unchanged.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Relation_Operators Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HSExec H1Ser HFOctets RSer RHccI RHop2 RResp5 RField5.
From FvHttp Require HCCv1 SNTarget HFTargetUri.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct.
From FvHapBridge Require Import HapHtx.
From FvHapBridge Require HeadSpec HeadStop HapNext HapEmit HapBack.
From IVHF Require NgxHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import LifeHS.
From IVLife Require ConnSafe HapForward HapMany HapSafe HapOutput HapOptions.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapFwdC HapReads NgxReads ReqProj HapReqC HapRelay HapRespSrc HapRespObs HapRespHop4.
From IVLife Require Import HapLength RespText NgxRespGen NgxRespText NgxServed HapRespOut NgxToClient HccMap HccView HccConn HccLife CloseRules NgxClose HapClose HccClose NgxJoint HapPtr HccJoint.
From IVLife Require HapPartial NgxPartial.
From IVLife Require Import HccPartial RespCut RespEvents HccExpand HccMerge HapInterim NgxInterim HccInterim HapFeed HapFeedOut HapFeedSrc HccFeed NgxLate NgxLateRun NgxLateNext.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section LATE.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Local Abbreviation Qs := (HapDemuxSem.quiet_stages K Kq C).
Local Abbreviation Hstep := (sstep K Qs kf cap).
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Local Abbreviation Kstep := (kstep Q.conf_default V Call Disp PCall KR IR BR CR K0).
Local Abbreviation Klog := (klog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Causal := (Causal K Kq C kf cap IR ok_in V Call Disp PCall KR Expects B K0).

Inductive kgstep : gst K -> gst K -> Prop :=
| KClient c s l r n e x : Cl c (out_of K s) x -> kgstep (Gst K c s l r n e) (Gst K (c ++ x) s l r n e)
| KHap c s l r n e s' l' : Hstep s l s' l' -> starts (had K B s') c -> starts (p_in (p_of K s')) (i_wire n) -> kgstep (Gst K c s l r n e) (Gst K c s' l' r n e)
| KNet c s l r n e x : starts (r ++ x) (sent_of K s) -> kgstep (Gst K c s l r n e) (Gst K c s l (r ++ x) n e)
| KNgx c s l r e j j' t w x : Kstep j j' -> j_wire j' = j_wire j ++ x -> (exists z, enc r = j_got j' ++ z) ->
    kgstep (Gst K c s l r (I j t w) e) (Gst K c s l r (I j' (match j_cur j with None => false | Some _ => t end) (w ++ x)) (e ++ head_of j j'))
| K100 c s l r e j w o : j_cur j = Some o -> j_over j = false -> o_hand o = true -> o_sent o = false -> Expects (o_req o) ->
    kgstep (Gst K c s l r (I j false w) e) (Gst K c s l r (I j true (w ++ s100)) (e ++ [Tev (now j) false s100])).
Inductive kgrun : gst K -> Prop :=
| KG0 : kgrun (g0 K Kq C B)
| KGS g g' : kgrun g -> kgstep g g' -> kgrun g'.
Theorem old_grun g : grun K Kq C kf cap IR BR V Call Disp PCall KR Expects Cl B K0 g -> kgrun g.
Proof. induction 1 as [|g g' _ IH S]; [constructor|]. apply (KGS _ _ IH). destruct S; econstructor; eauto using kstep. Qed.

Record Order (g : gst K) : Prop := mkOrder {
  od_hap : slog K Qs kf cap (HapMany.begin K Qs false B) (g_s K g) (g_l K g);
  od_ngx : Klog (g_n K g) (g_e K g);
  od_client : starts (had K B (g_s K g)) (g_c K g);
  od_net : starts (g_r K g) (sent_of K (g_s K g));
  od_read : exists z, enc (g_r K g) = j_got (i_j (g_n K g)) ++ z;
  od_wire : starts (p_in (p_of K (g_s K g))) (i_wire (g_n K g)) }.
Theorem late_order g : kgrun g -> Order g.
Proof.
  induction 1 as [|g g' R [H1 H2 H3 H4 H5 H6] S].
  - split; cbn [g0 g_c g_s g_l g_r g_n g_e]; [constructor|constructor| |exists []; reflexivity|exists []; reflexivity|exists []; reflexivity].
    unfold had, HS1.later_got. cbn. rewrite app_nil_r. apply starts_refl.
  - destruct S; cbn [g_c g_s g_l g_r g_n g_e i_j i_wire] in *.
    + split; cbn [g_c g_s g_l g_r g_n g_e i_j i_wire]; auto. apply starts_app. exact H3.
    + split; cbn [g_c g_s g_l g_r g_n g_e i_j i_wire]; auto; [eapply SLS; eassumption|]. destruct (put_grows _ _ _ _ _ _ _ _ H) as (_ & o & _ & E). unfold sent_of in *. rewrite E. apply starts_app. exact H4.
    + split; cbn [g_c g_s g_l g_r g_n g_e i_j i_wire]; auto. destruct H5 as (z & E). exists (z ++ enc x). unfold ReqLineStep.zs in *. rewrite map_app, E, <- app_assoc. reflexivity.
    + split; cbn [g_c g_s g_l g_r g_n g_e i_j i_wire]; auto; [eapply KLBase; eassumption|apply starts_app; exact H6].
    + split; cbn [g_c g_s g_l g_r g_n g_e i_j i_wire]; auto; [eapply KL100; eassumption|apply starts_app; exact H6].
Qed.

(** ** The state with the other run of nginx *)
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Definition with_ngx (g : gst K) (j : jst) : gst K := Gst K (g_c K g) (g_s K g) (g_l K g) (g_r K g) (I j (i_test (g_n K g)) (i_wire (g_n K g))) (g_e K g).
Theorem order_causal g : Order g -> exists j, Same (i_j (g_n K g)) j /\ Causal (with_ngx g j).
Proof.
  intros [H1 H2 H3 H4 (z & H5) H6]. destruct (brought _ _ _ _ _ _ IR BR CR K0 Expects BRm BRi CRm Xf _ _ H2) as (j & L & Sm). exists j. split; [exact Sm|].
  split; cbn [with_ngx g_c g_s g_l g_r g_n g_e i_j i_wire]; auto. exists z. rewrite (sm_got _ _ Sm). exact H5.
Qed.

Theorem late_causal g : kgrun g -> exists j, Same (i_j (g_n K g)) j /\ Causal (with_ngx g j).
Proof. intros R. exact (order_causal g (late_order g R)). Qed.

Variables (qs : list request) (us : list bytes).
Local Abbreviation Done := (HccFeed.Done K cap B qs us).
Local Abbreviation Arriving := (HccFeed.Arriving K cap B qs us).
Lemma same_done g j : Same (i_j (g_n K g)) j -> Done g -> Done (with_ngx g j).
Proof. intros S [D1 D2 D3 D4 D5 D6 D7 D8]. split; auto. cbn [with_ngx g_n i_j]. rewrite (same_len _ _ S). exact D8. Qed.
Lemma same_arriving g j h st : Arriving g h st -> Arriving (with_ngx g j) h st.
Proof. intros []. split; assumption. Qed.
Theorem late_ngx g h st : kgrun g -> Arriving g h st -> exists q a o done,
  nth_error qs (nreq K (s_f K (g_s K g))) = Some q /\ HapForward.FwdCorr q a /\ (exists c, ReqOctets strict o a c) /\
  HB.b_log (p_back (p_of K (g_s K g))) = done ++ [(HB.s_p st, h)] /\ Earlier K (s_f K (g_s K g)) done /\ Forall (fun m => exists a c, ReqOctets strict (HC.text m) a c) done /\
  (* HAProxy put less than the message; nginx has got a front part of what was put *)
  (exists r, o = HB.s_put st ++ r /\ r <> []) /\ starts (g_r K g) (concat (map HC.text done) ++ HB.s_put st) /\
  exists z, enc (concat (map HC.text done) ++ o) = j_got (i_j (g_n K g)) ++ z.
Proof.
  intros R Ar. destruct (late_causal g R) as (j & Sm & Ca). destruct (ngx_of K Kok Kq C kf cap OK QOK IO HR Hcap IR ok_in V Call Disp PCall KR Expects B K0 qs us _ h st Ca (same_arriving g j h st Ar)) as (q & a & o & done & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & z & P9).
  exists q, a, o, done. repeat (split; [assumption|]). exists z. cbn [with_ngx g_n i_j] in P9. rewrite <- (sm_got _ _ Sm). exact P9.
Qed.
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Theorem late_partial g h st l1 l2 sp : kgrun g -> Arriving g h st -> j_lives (i_j (g_n K g)) = [l1; l2] -> length (HB.b_log (p_back (p_of K (g_s K g)))) = 3 -> NgxPartial.Going (i_j (g_n K g)) ->
  NgxPartial.ngx_ip (i_j (g_n K g)) = Some sp -> exists q a o done,
    nth_error qs (nreq K (s_f K (g_s K g))) = Some q /\ HapForward.FwdCorr q a /\ (exists c, ReqOctets strict o a c) /\ HB.b_log (p_back (p_of K (g_s K g))) = done ++ [(HB.s_p st, h)] /\
    (exists r, o = HB.s_put st ++ r /\ r <> []) /\
    (NgxHF.Short (concat (map HC.text done) ++ o) -> fst sp = length (concat (map HC.text done)) /\ fst sp < snd sp /\ snd sp <= fst sp + length (HB.s_put st)).
Proof.
  intros R Ar L2 L3 Go Ip. destruct (late_causal g R) as (j & Sm & Ca). destruct (same_ip _ _ Sm) as (Ei & Gi). destruct (two_lives _ _ _ _ Sm L2) as (l1' & l2' & L2'). rewrite <- Ei in Ip.
  exact (partial_of K Kok Kq C kf cap OK QOK IO HR Hcap IR ok_in on V Call Disp PCall KR Expects B K0 qs us IRm (fun y H => proj1 H) (fun y H => proj2 H) CS _ h st l1' l2' sp Ca (same_arriving g j h st Ar) L2' L3 (Gi Go) Ip).
Qed.
(** The run of nginx in [IJoint] is the other one. *)
Theorem late_interim g : kgrun g -> Done g -> exists q l j, Same (i_j (g_n K g)) j /\
  IJoint K Kq C kf cap IR ok_in V Call Disp PCall KR Expects qs us B (exec_of K g) q l K0 (I j (i_test (g_n K g)) (i_wire (g_n K g))) (g_e K g) (g_r K g) /\
  Alike (p_of K (g_s K g)) (q_p q) /\ (forall a, q_ic q a = q_ic (s_q K (g_s K g)) a) /\ LRel (g_l K g) l.
Proof.
  intros R D. destruct (late_causal g R) as (j & Sm & Ca). destruct (interim_of K Kok Kq C kf cap OK QOK IO HR Hcap IR ok_in V Call Disp PCall KR Expects B K0 qs us _ Ca (same_done g j Sm D)) as (q & l & X). exists q, l, j. split; [exact Sm|exact X].
Qed.
Hypothesis HS : HeadStop.HeadStops K C Kq.                                      (* IV-O411 *)
Theorem order_observed g vs r nw cx w cd : Order g -> Done g -> Reading K Kq C kf cap qs us vs (exec_of K g) r nw (i_j (g_n K g)) -> Forall (HccView.Dom cx) qs ->
  (forall x s, In (x, s) (l_W (g_l K g)) -> s <> None) -> (exists more, out_of K (g_s K g) = w ++ more) -> cd <= length (l_W (g_l K g)) -> (forall p x, p < cd -> nth_error (evs (l_W (g_l K g))) p = Some x -> snd (ev_at x) <= length w) ->
  exists o u fqs Wc Rc Wu Ru b1 b2 mc mu, let e := merge o u fqs Wc Rc Wu Ru b1 b2 (put 0 (g_e K g)) (length (l_R (g_l K g))) (l_W (g_l K g)) cd mc mu in
    HCCv1.WF e /\ HCCv1.Consistent e /\ (All_ident vs cx -> HCCv1.Safe e) /\
    ip o = HapPartial.hap_ip K (exec_of K g) nw /\ ip u = NgxPartial.ngx_ip (i_j (g_n K g)) /\ (forall rp eof, cl_events rp eof w cd (map req_method qs) 0 0 = firstn cd (evs (l_W (g_l K g)))) /\
    (let ts := map HC.text (HB.b_log (p_back (p_of K (g_s K g)))) in map fst (ir u) = [place ts 0; place ts 1]).
Proof.
  intros R D Re Dq Al Ew Lc Ar. destruct (order_causal g R) as (j & Sm & Ca). destruct (same_ip _ _ Sm) as (Ei & Gi).
  assert (Re' : Reading K Kq C kf cap qs us vs (exec_of K g) r nw j) by (destruct Re as [E1 E2 E3 E4 E5]; split; auto).
  rewrite <- Ei. exact (observed_at K Kok Kq C kf cap OK QOK IO HR Hcap IR ok_in on V Call Disp PCall KR Expects B K0 qs us IRm (fun y H => proj1 H) (fun y H => proj2 H) CS HS _ vs r nw cx w cd Ca (same_done g j Sm D) Re' Dq Al Ew Lc Ar).
Qed.
Theorem late_observed g vs r nw cx w cd : kgrun g -> Done g -> Reading K Kq C kf cap qs us vs (exec_of K g) r nw (i_j (g_n K g)) -> Forall (HccView.Dom cx) qs ->
  (forall x s, In (x, s) (l_W (g_l K g)) -> s <> None) -> (exists more, out_of K (g_s K g) = w ++ more) -> cd <= length (l_W (g_l K g)) -> (forall p x, p < cd -> nth_error (evs (l_W (g_l K g))) p = Some x -> snd (ev_at x) <= length w) ->
  exists o u fqs Wc Rc Wu Ru b1 b2 mc mu, let e := merge o u fqs Wc Rc Wu Ru b1 b2 (put 0 (g_e K g)) (length (l_R (g_l K g))) (l_W (g_l K g)) cd mc mu in
    HCCv1.WF e /\ HCCv1.Consistent e /\ (All_ident vs cx -> HCCv1.Safe e) /\
    ip o = HapPartial.hap_ip K (exec_of K g) nw /\ ip u = NgxPartial.ngx_ip (i_j (g_n K g)) /\ (forall rp eof, cl_events rp eof w cd (map req_method qs) 0 0 = firstn cd (evs (l_W (g_l K g)))).
Proof.
  intros R D Re Dq Al Ew Lc Ar. destruct (order_observed g vs r nw cx w cd (late_order g R) D Re Dq Al Ew Lc Ar) as (o & u & fqs & Wc & Rc & Wu & Ru & b1 & b2 & mc & mu & V1 & V2 & V3 & V4 & V5 & V6 & _).
  exists o, u, fqs, Wc, Rc, Wu, Ru, b1, b2, mc, mu. cbv zeta. auto 10.
Qed.
End LATE.
