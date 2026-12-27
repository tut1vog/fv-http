(** * IV761 to IV766: HAProxy that forwards while it reads, between a client
      and nginx, in time

    One state holds all three at the same moment: what the client has sent,
    HAProxy's two sides ([HapFeed.sst]), what has reached nginx, and nginx
    with its 100s ([NgxInterim.ist]).  Each step ([gstep]) is one step of one
    of them, and a component gets only octets that are there at that time:

    - [GClient]: the client sends more.  When, is up to a policy [Cl] of what
      it has sent and of what HAProxy has put out; [Eager] allows all.  How
      much of that has reached the client is not modelled (IV-O417);
    - [GHap]: a step of [HapFeed]; the octets received are octets sent, on
      both connections;
    - [GNet]: more of what the kernel accepted reaches nginx;
    - [GNgx], [G100]: a step of nginx, or a "100 Continue" of
      [ngx_http_test_expect]; nginx has read what has reached it.

    So a 100 may come back, and be relayed, at a time when the client has not
    yet sent the body, and the body may depend on it.

    - [causal]: at each moment the receivers have front parts of what the
      senders gave;
    - [feed_ngx] (IV761 to IV763): at a time when the body is still arriving
      at HAProxy, all that nginx has read is a front part of the messages of
      earlier requests and then of the octets of the request [a] that
      corresponds to the client's request at hand;
    - [feed_partial] (IV764, IV765): the interval that nginx reports for its
      reading in progress ([NgxPartial.ngx_ip]) lies in these octets, also
      when HAProxy has not received the whole request;
    - [observed_at]: [observed_of] with the places of nginx's two requests;
    - [to_interim] (IV766): with the requests complete, the run satisfies
      [HccInterim.IJoint], with the same events and octets, so all of
      [HccInterim] holds of it; [feed_observed] is the verdict of HCC v1;
    - [ngx_of], [partial_of], [interim_of], [observed_of]: the same from
      [Causal] only, for other runs that have it (HccLate.v).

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
From IVLife Require Import HccPartial RespCut RespEvents HccExpand HccMerge HapInterim NgxInterim HccInterim HapFeed HapFeedOut HapFeedSrc.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** What the client has sent, what HAProxy has put out for it, and what it
    sends now. *)
Definition policy := bytes -> bytes -> bytes -> Prop.
Definition Eager : policy := fun _ _ _ => True.

Section FEED.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Local Abbreviation Qs := (HapDemuxSem.quiet_stages K Kq C).
Local Abbreviation Ij := (IJoint K Kq C kf cap IR BR V Call Disp PCall KR Expects).
Local Abbreviation Hstep := (sstep K Qs kf cap).

Record gst := Gst { g_c : bytes; g_s : sst K; g_l : lst; g_r : bytes; g_n : ist; g_e : list tev }.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Local Abbreviation Jstep := (jstep Q.conf_default V Call Disp PCall KR IR BR K0).
Definition starts (a b : bytes) : Prop := exists z, b = a ++ z.
Definition out_of (s : sst K) : bytes := p_out (p_of K s).
Definition sent_of (s : sst K) : bytes := HB.b_sent (p_back (p_of K s)).

Inductive gstep : gst -> gst -> Prop :=
| GClient c s l r n e x : Cl c (out_of s) x -> gstep (Gst c s l r n e) (Gst (c ++ x) s l r n e)
| GHap c s l r n e s' l' : Hstep s l s' l' -> starts (had K B s') c -> starts (p_in (p_of K s')) (i_wire n) -> gstep (Gst c s l r n e) (Gst c s' l' r n e)
| GNet c s l r n e x : starts (r ++ x) (sent_of s) -> gstep (Gst c s l r n e) (Gst c s l (r ++ x) n e)
| GNgx c s l r e j j' t w x : Jstep j j' -> j_wire j' = j_wire j ++ x -> (exists z, enc r = j_got j' ++ z) ->
    gstep (Gst c s l r (I j t w) e) (Gst c s l r (I j' (match j_cur j with None => false | Some _ => t end) (w ++ x)) (e ++ head_of j j'))
| G100 c s l r e j w o : j_cur j = Some o -> j_over j = false -> o_hand o = true -> o_sent o = false -> Expects (o_req o) ->
    gstep (Gst c s l r (I j false w) e) (Gst c s l r (I j true (w ++ s100)) (e ++ [Tev (now j) false s100])).
Definition g0 : gst := Gst B (Sst K (front0 K (HapMany.begin K Qs false B)) q0) l0 [] i0 [].
Inductive grun : gst -> Prop :=
| GR0 : grun g0
| GRS g g' : grun g -> gstep g g' -> grun g'.

Lemma starts_refl a : starts a a. Proof. exists []. symmetry. apply app_nil_r. Qed.
Lemma starts_app a b x : starts a b -> starts a (b ++ x). Proof. intros (z & ->). exists (z ++ x). symmetry. apply app_assoc. Qed.
Lemma starts_trans a b c : starts a b -> starts b c -> starts a c. Proof. intros (x & ->) (y & ->). exists (x ++ y). symmetry. apply app_assoc. Qed.
Lemma starts_enc a b : starts a b -> exists z, enc b = enc a ++ z. Proof. intros (z & ->). exists (enc z). unfold ReqLineStep.zs. apply map_app. Qed.

Record Causal (g : gst) : Prop := mkCausal {
  ca_hap : slog K Qs kf cap (HapMany.begin K Qs false B) (g_s g) (g_l g);
  ca_ngx : ilog Q.conf_default V Call Disp PCall KR IR BR K0 Expects (g_n g) (g_e g);
  ca_client : starts (had K B (g_s g)) (g_c g);
  ca_net : starts (g_r g) (sent_of (g_s g));
  ca_read : exists z, enc (g_r g) = j_got (i_j (g_n g)) ++ z;
  ca_wire : starts (p_in (p_of K (g_s g))) (i_wire (g_n g)) }.
Theorem causal g : grun g -> Causal g.
Proof.
  induction 1 as [|g g' R [H1 H2 H3 H4 H5 H6] S].
  - split; cbn [g0 g_c g_s g_l g_r g_n g_e]; [constructor|constructor| |exists []; reflexivity|exists []; reflexivity|exists []; reflexivity].
    unfold had, HS1.later_got. cbn. rewrite app_nil_r. apply starts_refl.
  - destruct S; cbn [g_c g_s g_l g_r g_n g_e i_j i_wire] in *.
    + split; cbn [g_c g_s g_l g_r g_n g_e i_j i_wire]; auto. apply starts_app. exact H3.
    + split; cbn [g_c g_s g_l g_r g_n g_e i_j i_wire]; auto; [eapply SLS; eassumption|]. destruct (put_grows _ _ _ _ _ _ _ _ H) as (_ & o & _ & E). unfold sent_of in *. rewrite E. apply starts_app. exact H4.
    + split; cbn [g_c g_s g_l g_r g_n g_e i_j i_wire]; auto. destruct H5 as (z & E). exists (z ++ enc x). unfold ReqLineStep.zs in *. rewrite map_app, E, <- app_assoc. reflexivity.
    + split; cbn [g_c g_s g_l g_r g_n g_e i_j i_wire]; auto; [eapply ILBase; eassumption|apply starts_app; exact H6].
    + split; cbn [g_c g_s g_l g_r g_n g_e i_j i_wire]; auto; [eapply ILHundred; eassumption|apply starts_app; exact H6].
Qed.

(** ** IV766: with the requests complete *)
Variables (qs : list request) (us : list bytes).
(** The client writes the requests [qs], and [us] behind them. *)
Definition Writes (c : bytes) : Prop := starts c (xs (map H1Ser.ser qs ++ us)).
Definition exec_of (g : gst) : HS1.exec K := to_exec K (s_f K (g_s g)).
Record Done (g : gst) : Prop := mkDone {
  dn_plain : Forall HapMany.Plain qs; dn_fit : length B <= cap; dn_writes : Writes (g_c g);
  dn_count : length qs = S (nreq K (s_f K (g_s g)));
  dn_last : HapDemux.d_stat K (cur K (s_f K (g_s g))) = HapDemux.DBlk;
  dn_flags : HO.FlagsRead K qs (exec_of g);                                     (* IV-O380 *)
  dn_short : NgxHF.Short (concat (map HC.text (HB.b_log (p_back (p_of K (g_s g))))) ++ probe ++ probe);
  dn_two : length (j_lives (i_j (g_n g))) = 2 }.
Theorem interim_of g : Causal g -> Done g -> exists q l, Ij qs us B (exec_of g) q l K0 (g_n g) (g_e g) (g_r g) /\
  Alike (p_of K (g_s g)) (q_p q) /\ (forall a, q_ic q a = q_ic (s_q K (g_s g)) a) /\ LRel (g_l g) l.
Proof.
  intros [H1 H2 H3 H4 H5 H6] [D1 D2 D3 D4 D5 D6 D7 D8]. destruct (front_exe _ _ _ _ _ _ _ H1) as (Ef & X).
  assert (Rc : HapHtx.rec_of K (cur K (s_f K (g_s g))) <> None).
  { unfold cur in *. unfold HS1.Exe in X. cbn [to_exec HS1.x_start HS1.x_kept HS1.x_steps HS1.x_end] in X. rewrite Ef in X. destruct (f_at K (s_f K (g_s g))) as [o w] eqn:Ea. cbn [snd] in *.
    assert (Wx : exists z, had K B (g_s g) ++ z = xs (map H1Ser.ser qs) ++ xs us) by (destruct (starts_trans _ _ _ H3 D3) as (z & E); exists z; rewrite xs_app in E; symmetry; exact E).
    destruct Wx as (z & Wx). destruct (front_reads K Kok Kq C kf OK QOK IO HR cap Hcap _ _ _ _ _ X false B qs (xs us) z eq_refl D2 ltac:(unfold nreq in D4; lia) D1 Wx) as (_ & B1 & q & v1 & tr1 & _ & Rn & _).
    destruct (HapForward.record_held K Kok Kq C cap OK QOK _ _ _ _ Rn D5) as (r & _ & _ & Rc & _). rewrite Rc. discriminate. }
  destruct (projection _ _ _ _ _ _ _ H1 (or_intror Rc)) as (q & l & Q1 & Al & Ic & Lr). exists q, l. split; [|auto]. destruct Al as [Sm _ (B1 & B2 & B3 & B4 & B5 & B6 & B7) _]. destruct Sm as (_ & _ & _ & _ & _ & _ & _ & Si & _).
  split; auto.
  - destruct (starts_trans _ _ _ H3 D3) as (z & E). exists z. unfold HS1.arrived, exec_of. cbn [to_exec HS1.x_start HS1.x_kept HS1.x_steps]. rewrite Ef, HS1.begin_buf. exact E.
  - rewrite B5. exact H4.
  - rewrite B7. exact D7.
  - rewrite Si. exact H6.
Qed.
Theorem to_interim g : grun g -> Done g -> exists q l, Ij qs us B (exec_of g) q l K0 (g_n g) (g_e g) (g_r g) /\
  Alike (p_of K (g_s g)) (q_p q) /\ (forall a, q_ic q a = q_ic (s_q K (g_s g)) a) /\ LRel (g_l g) l.
Proof. intros R. exact (interim_of g (causal g R)). Qed.

(** ** IV761 to IV765: while the body is still arriving *)

(** HAProxy has read the header section of request number [nreq], its stream
    has the server connection, and some of the body is still to come. *)
Record Arriving (g : gst) (h : htx) (st : HB.strm) : Prop := mkArriving {
  ar_plain : Forall HapMany.Plain qs; ar_fit : length B <= cap; ar_writes : Writes (g_c g); ar_here : nreq K (s_f K (g_s g)) < length qs;
  ar_flags : FlagsSeen K qs (g_s g);                                            (* IV-O380, also for the one at hand *)
  ar_live : HapDemux.d_stat K (cur K (s_f K (g_s g))) = HapDemux.DGo \/ HapDemux.d_stat K (cur K (s_f K (g_s g))) = HapDemux.DBlk;
  ar_got : p_got (p_of K (g_s g)) = S (nreq K (s_f K (g_s g)));
  ar_both : exists a, p_fcur (p_of K (g_s g)) = Some a /\ p_bcur (p_of K (g_s g)) = Some a;
  ar_cur : HB.b_cur (p_back (p_of K (g_s g))) = Some st;
  ar_msg : so_far K (cur K (s_f K (g_s g))) = Some h;
  ar_body : HapDemux.d_st K (cur K (s_f K (g_s g))) = HapState.MData; ar_rest : HapDemux.d_curr K (cur K (s_f K (g_s g))) <> 0%N }.

Theorem ngx_of g h st : Causal g -> Arriving g h st -> exists q a o done,
  nth_error qs (nreq K (s_f K (g_s g))) = Some q /\ HapForward.FwdCorr q a /\ (exists c, ReqOctets strict o a c) /\
  HB.b_log (p_back (p_of K (g_s g))) = done ++ [(HB.s_p st, h)] /\ Earlier K (s_f K (g_s g)) done /\ Forall (fun m => exists a c, ReqOctets strict (HC.text m) a c) done /\
  (* HAProxy put less than the message; nginx has got a front part of what was put *)
  (exists r, o = HB.s_put st ++ r /\ r <> []) /\ starts (g_r g) (concat (map HC.text done) ++ HB.s_put st) /\
  exists z, enc (concat (map HC.text done) ++ o) = j_got (i_j (g_n g)) ++ z.
Proof.
  intros [H1 H2 H3 H4 (z1 & H5) H6] [A1 A2 A3 A4 A5 A6 A7 (a0 & A8 & A9) A10 A11 A12 A13]. destruct (starts_trans _ _ _ H3 A3) as (z & E). rewrite xs_app in E. symmetry in E.
  destruct (feed_source K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z (xs us) A1 A2 H1 E A4 A5 A6 st a0 A7 A8 A9 A10 h A11 A12 A13) as (q & lin & done & rest & t & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & _ & o & r & Q10 & Q11 & Q12).
  destruct (sent_order _ _ _ _ _ _ _ H1) as (Ord & _). assert (S1 : starts (g_r g) (concat (map HC.text done) ++ HB.s_put st)) by (rewrite <- Q8; eapply starts_trans; [exact H4|eexists; exact Ord]).
  exists q, (HapOutput.fwd_request (HB.s_p st) (HRec lin (HapDemux.d_hdrs K (cur K (s_f K (g_s g)))) (HapDemux.d_flags K (cur K (s_f K (g_s g)))) (HapDemux.d_body K (cur K (s_f K (g_s g)))) (req_body q))), o, done.
  split; [exact Q1|]. split; [exact Q9|]. split; [eauto|]. split; [exact Q6|]. split; [exact Q7|]. split; [exact (earlier_octets K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z (xs us) A1 A2 H1 E A4 A5 done Q7)|]. split; [eauto|]. split; [exact S1|].
  destruct S1 as (y & Ey). destruct (starts_enc (g_r g) (concat (map HC.text done) ++ o)) as (z2 & Ez); [exists (y ++ r); rewrite Q11, app_assoc, Ey, <- app_assoc; reflexivity|].
  exists (z1 ++ z2). rewrite Ez, H5, <- app_assoc. reflexivity.
Qed.
Theorem feed_ngx g h st : grun g -> Arriving g h st -> exists q a o done,
  nth_error qs (nreq K (s_f K (g_s g))) = Some q /\ HapForward.FwdCorr q a /\ (exists c, ReqOctets strict o a c) /\
  HB.b_log (p_back (p_of K (g_s g))) = done ++ [(HB.s_p st, h)] /\ Earlier K (s_f K (g_s g)) done /\ Forall (fun m => exists a c, ReqOctets strict (HC.text m) a c) done /\
  (* HAProxy put less than the message; nginx has got a front part of what was put *)
  (exists r, o = HB.s_put st ++ r /\ r <> []) /\ starts (g_r g) (concat (map HC.text done) ++ HB.s_put st) /\
  exists z, enc (concat (map HC.text done) ++ o) = j_got (i_j (g_n g)) ++ z.
Proof. intros R. exact (ngx_of g h st (causal g R)). Qed.

(** IV765: two programs read in part at the same time.  The third request is
    still arriving at HAProxy, and nginx reads it already. *)
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Theorem partial_of g h st l1 l2 sp : Causal g -> Arriving g h st -> j_lives (i_j (g_n g)) = [l1; l2] -> length (HB.b_log (p_back (p_of K (g_s g)))) = 3 -> NgxPartial.Going (i_j (g_n g)) ->
  NgxPartial.ngx_ip (i_j (g_n g)) = Some sp -> exists q a o done,
    nth_error qs (nreq K (s_f K (g_s g))) = Some q /\ HapForward.FwdCorr q a /\ (exists c, ReqOctets strict o a c) /\ HB.b_log (p_back (p_of K (g_s g))) = done ++ [(HB.s_p st, h)] /\
    (exists r, o = HB.s_put st ++ r /\ r <> []) /\
    (NgxHF.Short (concat (map HC.text done) ++ o) -> fst sp = length (concat (map HC.text done)) /\ fst sp < snd sp /\ snd sp <= fst sp + length (HB.s_put st)).
Proof.
  intros R Ar L2 L3 Go Ip. destruct (ngx_of g h st R Ar) as (q & a & o & done & Q1 & Q2 & (c & Q3) & Q4 & _ & Q6 & Q7 & Q8 & z & Q9). destruct R as [_ N _ _ (z1 & H5) _].
  exists q, a, o, done. do 5 (split; [eauto|]). intros Sh. rewrite Q4, length_app in L3. cbn [length] in L3. destruct done as [|x1 [|x2 [|? ?]]]; try (cbn in L3; lia). apply Forall_cons_iff in Q6 as ((a1 & c1 & U1) & Q6). apply Forall_cons_iff in Q6 as ((a2 & c2 & U2) & _).
  cbn [map concat] in *. rewrite app_nil_r in *. rewrite <- app_assoc in Sh, Q9.
  destruct (NgxPartial.ngx_ip_in on V Call Disp PCall KR CS IR BR K0 IRm BRm BRi _ _ _ _ _ _ _ _ _ [o] z (projects _ _ _ _ _ _ _ _ _ _ _ _ N) L2 Go U1 U2 ltac:(constructor; [eauto|constructor]) ltac:(cbn [concat]; rewrite app_nil_r; exact Sh) ltac:(cbn [concat]; rewrite app_nil_r; exact Q9) sp Ip) as (u & Eu & P1 & P2 & P3 & P4 & _).
  injection Eu as <-. rewrite length_app. split; [exact P1|]. split; [exact P2|].
  destruct Q8 as (y & Ey). apply (f_equal (@length _)) in Ey, H5. unfold ReqLineStep.zs in H5. rewrite length_map in H5. rewrite !length_app in Ey. rewrite length_app in H5. lia.
Qed.
Theorem feed_partial g h st l1 l2 sp : grun g -> Arriving g h st -> j_lives (i_j (g_n g)) = [l1; l2] -> length (HB.b_log (p_back (p_of K (g_s g)))) = 3 -> NgxPartial.Going (i_j (g_n g)) ->
  NgxPartial.ngx_ip (i_j (g_n g)) = Some sp -> exists q a o done,
    nth_error qs (nreq K (s_f K (g_s g))) = Some q /\ HapForward.FwdCorr q a /\ (exists c, ReqOctets strict o a c) /\ HB.b_log (p_back (p_of K (g_s g))) = done ++ [(HB.s_p st, h)] /\
    (exists r, o = HB.s_put st ++ r /\ r <> []) /\
    (NgxHF.Short (concat (map HC.text done) ++ o) -> fst sp = length (concat (map HC.text done)) /\ fst sp < snd sp /\ snd sp <= fst sp + length (HB.s_put st)).
Proof. intros R. exact (partial_of g h st l1 l2 sp (causal g R)). Qed.

(** ** The verdict, for a run in which bodies were streamed *)
Hypothesis HS : HeadStop.HeadStops K C Kq.                                      (* IV-O411 *)
Theorem observed_at g vs r nw cx w cd : Causal g -> Done g -> Reading K Kq C kf cap qs us vs (exec_of g) r nw (i_j (g_n g)) -> Forall (HccView.Dom cx) qs ->
  (forall x s, In (x, s) (l_W (g_l g)) -> s <> None) -> (exists more, out_of (g_s g) = w ++ more) -> cd <= length (l_W (g_l g)) -> (forall p x, p < cd -> nth_error (evs (l_W (g_l g))) p = Some x -> snd (ev_at x) <= length w) ->
  exists o u fqs Wc Rc Wu Ru b1 b2 mc mu, let e := merge o u fqs Wc Rc Wu Ru b1 b2 (put 0 (g_e g)) (length (l_R (g_l g))) (l_W (g_l g)) cd mc mu in
    HCCv1.WF e /\ HCCv1.Consistent e /\ (All_ident vs cx -> HCCv1.Safe e) /\
    ip o = HapPartial.hap_ip K (exec_of g) nw /\ ip u = NgxPartial.ngx_ip (i_j (g_n g)) /\ (forall rp eof, cl_events rp eof w cd (map req_method qs) 0 0 = firstn cd (evs (l_W (g_l g)))) /\
    (let ts := map HC.text (HB.b_log (p_back (p_of K (g_s g)))) in map fst (ir u) = [place ts 0; place ts 1]).
Proof.
  intros R D Re Dq Al Ew Lc Ar. destruct (interim_of g R D) as (q & l & J & [Sm _ (_ & _ & _ & _ & _ & _ & Bl) _] & _ & [_ _ LR0 LW]). destruct Sm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & So). rewrite <- LR0, <- LW, <- Bl in *.
  eapply (interim_observed_at K Kok Kq C kf cap OK QOK IO HR HS Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS); eauto. split; [|split; assumption]. rewrite So. exact Ew.
Qed.
Theorem observed_of g vs r nw cx w cd : Causal g -> Done g -> Reading K Kq C kf cap qs us vs (exec_of g) r nw (i_j (g_n g)) -> Forall (HccView.Dom cx) qs ->
  (forall x s, In (x, s) (l_W (g_l g)) -> s <> None) -> (exists more, out_of (g_s g) = w ++ more) -> cd <= length (l_W (g_l g)) -> (forall p x, p < cd -> nth_error (evs (l_W (g_l g))) p = Some x -> snd (ev_at x) <= length w) ->
  exists o u fqs Wc Rc Wu Ru b1 b2 mc mu, let e := merge o u fqs Wc Rc Wu Ru b1 b2 (put 0 (g_e g)) (length (l_R (g_l g))) (l_W (g_l g)) cd mc mu in
    HCCv1.WF e /\ HCCv1.Consistent e /\ (All_ident vs cx -> HCCv1.Safe e) /\
    ip o = HapPartial.hap_ip K (exec_of g) nw /\ ip u = NgxPartial.ngx_ip (i_j (g_n g)) /\ (forall rp eof, cl_events rp eof w cd (map req_method qs) 0 0 = firstn cd (evs (l_W (g_l g)))).
Proof.
  intros R D Re Dq Al Ew Lc Ar. destruct (observed_at g vs r nw cx w cd R D Re Dq Al Ew Lc Ar) as (o & u & fqs & Wc & Rc & Wu & Ru & b1 & b2 & mc & mu & V1 & V2 & V3 & V4 & V5 & V6 & _).
  exists o, u, fqs, Wc, Rc, Wu, Ru, b1, b2, mc, mu. cbv zeta. auto 10.
Qed.
Theorem feed_observed g vs r nw cx w cd : grun g -> Done g -> Reading K Kq C kf cap qs us vs (exec_of g) r nw (i_j (g_n g)) -> Forall (HccView.Dom cx) qs ->
  (forall x s, In (x, s) (l_W (g_l g)) -> s <> None) -> (exists more, out_of (g_s g) = w ++ more) -> cd <= length (l_W (g_l g)) -> (forall p x, p < cd -> nth_error (evs (l_W (g_l g))) p = Some x -> snd (ev_at x) <= length w) ->
  exists o u fqs Wc Rc Wu Ru b1 b2 mc mu, let e := merge o u fqs Wc Rc Wu Ru b1 b2 (put 0 (g_e g)) (length (l_R (g_l g))) (l_W (g_l g)) cd mc mu in
    HCCv1.WF e /\ HCCv1.Consistent e /\ (All_ident vs cx -> HCCv1.Safe e) /\
    ip o = HapPartial.hap_ip K (exec_of g) nw /\ ip u = NgxPartial.ngx_ip (i_j (g_n g)) /\ (forall rp eof, cl_events rp eof w cd (map req_method qs) 0 0 = firstn cd (evs (l_W (g_l g)))).
Proof. intros R. exact (observed_of g vs r nw cx w cd (causal g R)). Qed.
End FEED.
