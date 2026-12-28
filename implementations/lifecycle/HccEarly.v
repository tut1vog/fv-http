(** * IV806, IV827: client, HAProxy and nginx in time, with responses ahead of
      the body, and the verdict of HCC v1

    [egstep] is [HccLate.kgstep] with [NgxFate.xstep] for nginx.  HAProxy's
    steps are those of [HapFeed]: they already let a response through while
    the request is written on.  HAProxy makes no response of its own.

    - [ENgx]: what nginx has read, for a request or by the lingering close, is
      within what arrived at it;
    - [early_order]: at each moment, what a receiver has is a front part of
      what its sender gave.  This is about the run itself;
    - [settled_order]: a state without [NgxEarly.early] satisfies
      [HccLate.Order], so that the results there hold;
    - [messages]: what HAProxy has sent is a front part of its messages;
    - [early_observed]: nginx has finished one request, the second is with a
      handler, its body is not at its end, and its response may be out.
      HAProxy has sent both messages.  The record of HCC v1 with nginx's
      second read only begun is well-formed, consistent, and safe where the
      targets are identified.  It says nothing of the octets behind the place
      at which nginx stands.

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
From IVLife Require Import HccPartial RespCut RespEvents HccExpand HccMerge HapInterim NgxInterim HccInterim HapFeed HapFeedOut HapFeedSrc HccFeed NgxLate NgxLateRun NgxLateNext HccLate.
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccLess.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section EARLY.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Local Abbreviation Qs := (HapDemuxSem.quiet_stages K Kq C).
Local Abbreviation Hstep := (sstep K Qs kf cap).
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Local Abbreviation Elog := (elog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Klog := (klog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Xstep := (xstep Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects true).
Local Abbreviation Xrun := (xrun Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects true).
Local Abbreviation Order := (Order K Kq C kf cap IR BR CR V Call Disp PCall KR Expects B K0).

(** ** The three programs in time *)
Record est := Est { h_c : bytes; h_s : sst K; h_l : lst; h_r : bytes; h_n : xst }.
Definition gof (e : est) : gst K := Gst K (h_c e) (h_s e) (h_l e) (h_r e) (x_i (h_n e)) (x_e (h_n e)).
Inductive egstep : est -> est -> Prop :=
| EClient c s l r n x : Cl c (out_of K s) x -> egstep (Est c s l r n) (Est (c ++ x) s l r n)
| EHap c s l r n s' l' : Hstep s l s' l' -> starts (had K B s') c -> starts (p_in (p_of K s')) (i_wire (x_i n)) -> egstep (Est c s l r n) (Est c s' l' r n)
| ENet c s l r n x : starts (r ++ x) (sent_of K s) -> egstep (Est c s l r n) (Est c s l (r ++ x) n)
| ENgx c s l r n n' : Xstep n n' -> (exists z, enc r = j_got (x_j n') ++ z) -> (read_to n' <= Z.of_nat (length r))%Z -> egstep (Est c s l r n) (Est c s l r n').
Definition e0 : est := Est B (Sst K (front0 K (HapMany.begin K Qs false B)) q0) l0 [] x0.
Inductive egrun : est -> Prop :=
| EG0 : egrun e0
| EGS e e' : egrun e -> egstep e e' -> egrun e'.

(** What the receivers have is a front part of what the senders gave, at
    each moment of the run itself. *)
Record EOrder (g : gst K) : Prop := mkEOrder {
  eo_hap : slog K Qs kf cap (HapMany.begin K Qs false B) (g_s K g) (g_l K g);
  eo_ngx : Elog (g_n K g) (g_e K g);
  eo_client : starts (had K B (g_s K g)) (g_c K g);
  eo_net : starts (g_r K g) (sent_of K (g_s K g));
  eo_read : exists z, enc (g_r K g) = j_got (i_j (g_n K g)) ++ z;
  eo_wire : starts (p_in (p_of K (g_s K g))) (i_wire (g_n K g)) }.
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Lemma xstep_wire x x' : Xstep x x' -> starts (i_wire (x_i x)) (i_wire (x_i x')).
Proof.
  intros S. destruct S; cbn [x_i i_wire]; try apply starts_refl;
    match goal with H : i1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct H; cbn [i_wire]; eexists; reflexivity end.
Qed.
Theorem early_order e : egrun e -> EOrder (gof e) /\ Xrun (h_n e).
Proof.
  induction 1 as [|e e' R ([H1 H2 H3 H4 H5 H6] & X) S].
  - split; [|constructor]. split; cbn; [constructor|constructor| |exists []; reflexivity|exists []; reflexivity|exists []; reflexivity]. unfold had, HS1.later_got. cbn. rewrite app_nil_r. apply starts_refl.
  - unfold gof in *. destruct S; cbn [h_c h_s h_l h_r h_n g_c g_s g_l g_r g_n g_e] in *.
    + split; [|exact X]. split; cbn [g_c g_s g_l g_r g_n g_e]; auto. apply starts_app. exact H3.
    + split; [|exact X]. split; cbn [g_c g_s g_l g_r g_n g_e]; auto; [eapply SLS; eassumption|]. destruct (put_grows _ _ _ _ _ _ _ _ H) as (_ & o & _ & E). unfold sent_of in *. rewrite E. apply starts_app. exact H4.
    + split; [|exact X]. split; cbn [g_c g_s g_l g_r g_n g_e]; auto. destruct H5 as (z & E). exists (z ++ enc x). unfold ReqLineStep.zs in *. rewrite map_app, E, <- app_assoc. reflexivity.
    + pose proof (XRS _ _ _ _ _ _ _ _ _ _ _ _ _ _ X H) as X'. split; [|exact X']. split; cbn [g_c g_s g_l g_r g_n g_e]; auto; [exact (fields_run _ _ _ _ _ _ _ _ _ _ _ _ X')|].
      eapply starts_trans; [exact H6|]. exact (xstep_wire _ _ H).
Qed.
(** With no response ahead of a body the state is one of [HccLate], and all
    that is proved there holds. *)
Theorem settled_order g : EOrder g -> early (i_j (g_n K g)) = false -> Order g.
Proof. intros [H1 H2 H3 H4 H5 H6] Ea. split; auto. exact (settled _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ H2 Ea). Qed.

(** ** The messages that HAProxy has made *)
Variables (qs : list request) (us : list bytes).
Local Abbreviation Done := (HccFeed.Done K cap B qs us).
Local Abbreviation logm g := (HB.b_log (p_back (p_of K (g_s K g)))).
(** [HccFeed.Done] without what it says of nginx: the client wrote the
    requests [qs] whole, and HAProxy has read them. *)
Record Whole (g : gst K) : Prop := mkWhole {
  wh_plain : Forall HapMany.Plain qs; wh_fit : length B <= cap; wh_writes : Writes qs us (g_c K g);
  wh_count : length qs = S (nreq K (s_f K (g_s K g)));
  wh_last : HapDemux.d_stat K (cur K (s_f K (g_s K g))) = HapDemux.DBlk;
  wh_flags : HO.FlagsRead K qs (exec_of K g);
  wh_short : NgxHF.Short (concat (map HC.text (logm g)) ++ probe ++ probe) }.
Lemma whole_done g : Whole g -> length (j_lives (i_j (g_n K g))) = 2 -> Done g.
Proof. intros [] L. split; assumption. Qed.
Theorem messages g : EOrder g -> Whole g -> Forall (fun m => exists a c, ReqOctets strict (HC.text m) a c) (logm g) /\ exists y, concat (map HC.text (logm g)) = sent_of K (g_s K g) ++ y.
Proof.
  intros [H1 _ H3 _ _ _] [D1 D2 D3 D4 D5 D6 _]. destruct (front_exe _ _ _ _ _ _ _ H1) as (Ef & X).
  assert (Rc : HapHtx.rec_of K (cur K (s_f K (g_s K g))) <> None).
  { unfold cur in *. unfold HS1.Exe in X. cbn [to_exec HS1.x_start HS1.x_kept HS1.x_steps HS1.x_end] in X. rewrite Ef in X. destruct (f_at K (s_f K (g_s K g))) as [o w] eqn:Ea. cbn [snd] in *.
    assert (Wx : exists z, had K B (g_s K g) ++ z = xs (map H1Ser.ser qs) ++ xs us) by (destruct (starts_trans _ _ _ H3 D3) as (z & E); exists z; rewrite xs_app in E; symmetry; exact E).
    destruct Wx as (z & Wx). destruct (front_reads K Kok Kq C kf OK QOK IO HR cap Hcap _ _ _ _ _ X false B qs (xs us) z eq_refl D2 ltac:(unfold nreq in D4; lia) D1 Wx) as (_ & B1 & q & v1 & tr1 & _ & Rn & _).
    destruct (HapForward.record_held K Kok Kq C cap OK QOK _ _ _ _ Rn D5) as (r & _ & _ & Rc & _). rewrite Rc. discriminate. }
  destruct (projection _ _ _ _ _ _ _ H1 (or_intror Rc)) as (q & l & Q1 & [_ _ (_ & _ & _ & _ & Bs & _ & Bl) _] & _).
  destruct (inv K _ q l Q1) as (ph & lg & y & av & nm & ((_ & k & (Hr & _) & [_ _ _ _ _ _ _ _ (_ & _ & _ & Bk & _)]) & Sa & _)).
  assert (Ry : yrun code K (exec_of K g) y) by (eapply z_run, hrun_z; exact Hr). pose proof (run_x code K _ y Ry) as Rx.
  assert (Eb : HB.b_log (x_back (y_x y)) = logm g /\ HB.b_sent (x_back (y_x y)) = sent_of K (g_s K g)) by (rewrite Bk, (sa_back _ _ Sa); auto).
  destruct Eb as (Eb & Es). pose proof (run_bound K _ _ Rx) as Bo.
  assert (Wr : HS1.Wrote K qs (exec_of K g) us).
  { destruct (starts_trans _ _ _ H3 D3) as (z & E). exists z. unfold HS1.arrived, exec_of. cbn [to_exec HS1.x_start HS1.x_kept HS1.x_steps]. rewrite Ef, HS1.begin_buf. exact E. }
  split.
  - rewrite <- Eb. apply Forall_forall. intros m I. apply In_nth_error in I as (n & En).
    destruct (entry K Kok Kq C kf OK QOK IO HR cap Hcap qs B (exec_of K g) us D1 D4 D2 Ef D5 X Wr D6 _ Bo n ltac:(apply nth_error_Some; congruence)) as (n0 & x & q1 & a & [E1 _ _ _ Sr]).
    rewrite En in E1. injection E1 as <-. destruct (source_octets K Kok Kq C cap OK QOK HR Hcap _ _ _ Sr) as (U & _). eauto.
  - rewrite <- Eb, <- Es. exact (sent_front K Kok Kq C kf OK QOK IO HR cap Hcap qs B (exec_of K g) us D1 D4 D2 Ef D5 X Wr D6 _ Bo).
Qed.

(** ** The verdict of HCC v1, with the response ahead of the body *)
Hypothesis HS : HeadStop.HeadStops K C Kq.                                      (* IV-O411 *)
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Lemma no_conn (l : list ev) : forall s, ~ In (s, None) (ig_ev l).
Proof. intros s I. unfold ig_ev in I. apply in_map_iff in I as (x & E & _). discriminate E. Qed.

(** nginx has finished one request.  The second one is at a handler, its
    body is not at its end, and its response may be out.  HAProxy has sent
    both messages.

    [u'] is what is recorded of nginx: one request read, and the second read
    in part, with the place at which nginx stands now.  The events are those
    of the run.  Nothing is said of the octets behind that place. *)
Theorem early_observed g l1 o vs r nw cx w cd : EOrder g -> Whole g ->
  j_lives (i_j (g_n K g)) = [l1] -> j_cur (i_j (g_n K g)) = Some o -> j_over (i_j (g_n K g)) = false -> o_hand o = true -> o_left o = true -> by_length (o_req o) ->
  (exists m1 m2 l y, logm g = m1 :: m2 :: l /\ sent_of K (g_s K g) = HC.text m1 ++ HC.text m2 ++ y) ->
  Reading K Kq C kf cap qs us vs (exec_of K g) r nw (i_j (g_n K g)) -> Forall (HccView.Dom cx) qs ->
  (forall x s, In (x, s) (l_W (g_l K g)) -> s <> None) -> (exists more, out_of K (g_s K g) = w ++ more) -> cd <= length (l_W (g_l K g)) -> (forall p x, p < cd -> nth_error (evs (l_W (g_l K g))) p = Some x -> snd (ev_at x) <= length w) ->
  exists o1 u' fqs Wc Rc Wu Ru b1 b2 mc mu, let e := merge o1 u' fqs Wc Rc Wu Ru b1 b2 (put 0 (g_e K g)) (length (l_R (g_l K g))) (l_W (g_l K g)) cd mc mu in
    HCCv1.WF e /\ HCCv1.Consistent e /\ (All_ident vs cx -> HCCv1.Safe e) /\
    ip o1 = HapPartial.hap_ip K (exec_of K g) nw /\ ip u' = NgxPartial.ngx_ip (i_j (g_n K g)) /\ ip u' <> None /\ length (ir u') = 1 /\ (forall rp eof, cl_events rp eof w cd (map req_method qs) 0 0 = firstn cd (evs (l_W (g_l K g)))) /\
    (exists m1 m2 n, nth_error (logm g) 0 = Some m1 /\ nth_error (logm g) 1 = Some m2 /\ ip u' = Some (length (HC.text m1), length (HC.text m1) + n) /\ 0 < n /\ (Z.of_nat n + to_come (o_req o) = Z.of_nat (length (HC.text m2)))%Z).
Proof.
  intros Od Wh Ls Eo Ov Oh Lo By (m1 & m2 & lg & y & Lg & Sn) Re Dq Al Ew Lc Ar. destruct (messages g Od Wh) as (Tx & y0 & Sy). rewrite Lg in Tx. inversion Tx as [|? ? (a1 & c1 & U1) Tx']; subst. inversion Tx' as [|? ? (a2 & c2 & U2) _]; subst. clear Tx Tx'.
  set (u1 := HC.text m1) in *. set (u2 := HC.text m2) in *. pose proof Od as [H1 H2 H3 (z1 & H4) (z & H5) H6].
  destruct (starts_enc (g_r K g) (sent_of K (g_s K g)) (ex_intro _ z1 H4)) as (z2 & Ez). rewrite H5, Sn, <- app_assoc in Ez.
  assert (Sh : NgxHF.Short (u1 ++ u2 ++ y)).
  { pose proof (wh_short _ Wh) as Sh. rewrite Sy, Sn in Sh. clear - Sh. unfold NgxHF.Short in *. rewrite !length_app in *. set (T := (SpecChunked.MAXOFF - 9)%Z) in *. clearbody T. lia. }
  destruct (second_ip on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf _ _ l1 o u1 a1 c1 u2 a2 c2 y (z ++ z2) H2 Ls Eo Oh Lo By (re_going _ _ _ _ _ _ _ _ _ _ _ _ Re) U1 U2 Sh Ez) as (n & Ip & Pn & Rest & Lj).
  pose proof (taken_arrived V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf _ _ o H2 Eo Lo By) as Ta.
  assert (Tc : (0 <= to_come (o_req o))%Z).
  { pose proof (reader_in V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf _ _ o H2 Eo Lo) as X. unfold to_come. destruct (c_ph (o_req o)); lia. }
  (* the octets still to come *)
  set (k := Z.to_nat (stands (o_req o) + to_come (o_req o) - Z.of_nat (length (got (c_ph (o_req o)))))). set (more := firstn k (z ++ z2)).
  assert (Lz : (Z.of_nat k <= Z.of_nat (length (z ++ z2)))%Z).
  { apply (f_equal (@length _)) in Ez. unfold ReqLineStep.zs in Ez. rewrite length_map, !length_app in Ez. rewrite length_app. unfold k. lia. }
  assert (Lm : length more = k) by (unfold more; rewrite length_firstn; lia).
  destruct (finish V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf _ _ o more H2 Eo Ov Oh Lo By) as (i' & l2 & L2 & Wi & _ & Ea & Ls' & _ & _ & Gt & _ & o' & Eo' & Lo' & _).
  { rewrite length_app, Lm. unfold k. lia. }
  { destruct k as [|k0] eqn:Ek; [left; unfold more; reflexivity|right]. unfold by_length, stands, to_come in *. destruct (c_ph (o_req o)) as [| | | | |c| |[| | | | | | |W pos o0|]]; try contradiction; [eauto|]. cbn [got] in *. lia. }
  set (g' := Gst K (g_c K g) (g_s K g) (g_l K g) (sent_of K (g_s K g)) i' (g_e K g)).
  assert (Od' : Order g').
  { apply settled_order; [|exact Ea]. split; cbn [g' g_c g_s g_l g_r g_n g_e]; auto; [apply starts_refl| |rewrite Wi; exact H6]. exists (skipn k (z ++ z2)). rewrite Gt, <- app_assoc. unfold more. rewrite firstn_skipn, Sn. exact Ez. }
  assert (Dn : Done g') by (destruct Wh; split; try assumption; cbn [g' g_n]; rewrite Ls', Ls; reflexivity).
  assert (Re' : Reading K Kq C kf cap qs us vs (exec_of K g') r nw (i_j (g_n K g'))) by (destruct Re as [E1 E2 E3 E4 _]; split; auto; cbn [g' g_n]; intros o2 E L; rewrite Eo' in E; injection E as <-; congruence).
  destruct (order_observed K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR on V Call Disp PCall KR Expects B K0 IRm BRm BRi CRm Xf qs us CS HS g' vs r nw cx w cd Od' Dn Re' Dq Al Ew Lc Ar)
    as (o1 & u & fqs & Wc & Rc & Wu & Ru & b1 & b2 & mc & mu & V1 & V2 & V3 & V4 & V5 & V6 & V7).
  cbv zeta in *. cbn [g' g_c g_s g_l g_r g_n g_e] in *. rewrite Lg in V7. cbn [map] in V7. fold u1 u2 in V7.
  destruct (ir u) as [|(p0, d0) [|(p1, d1) [|? ?]]] eqn:Ir; try discriminate V7. cbn [map fst] in V7. injection V7 as P0 P1.
  assert (Nip : ip u = None) by (rewrite V5; unfold NgxPartial.ngx_ip; rewrite Eo', Lo'; reflexivity).
  set (u' := IObs (iw u) [(p0, d0)] (Some (length u1, length u1 + n)) (ig u) (ic u) : @iobs RField5.qview).
  assert (Le : forall l c, Less (obs_ev u l c) (obs_ev u' l c)).
  { intros l c. split; try reflexivity; [left; reflexivity|]. right. split; [exact Nip|]. exists [(p0, d0)], p1, d1, (length u1, length u1 + n). cbn [obs_ev ir ip u' fst snd]. split; [exact Ir|]. split; [reflexivity|]. split; [reflexivity|].
    rewrite P1. unfold place, xlen. cbn. rewrite ?app_nil_r, ?length_app. lia. }
  assert (Lx : forall (x : @iobs RField5.qview) l c, Less (obs_ev x l c) (obs_ev x l c)) by (intros x l c; split; try reflexivity; left; auto).
  exists o1, u', fqs, Wc, Rc, Wu, Ru, b1, b2, mc, mu.
  split; [refine (less_WF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Lx _ _ _) (Le _ _) V1)|].
  split; [refine (less_Consistent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Lx _ _ _) (Le _ _) (no_conn _) (no_conn _) V2)|].
  split; [|split; [exact V4|split; [cbn [u' ip]; symmetry; exact Ip|split; [discriminate|split; [reflexivity|split; [exact V6|]]]]]].
  2:{ exists m1, m2, n. rewrite Lg. do 3 (split; [reflexivity|]). split; [exact Pn|exact Rest]. }
  intros Id. specialize (V3 Id). pose proof V3 as (_ & (((K4 & _) & _) & _) & _). destruct K4 as (K1 & (w2 & K2) & _). destruct (K1 0 _ _ eq_refl) as ((w1 & K1') & _).
  refine (less_Safe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Lx _ _ _) (Le _ _) (no_conn _) (no_conn _) _ _ V3); [change (iw o1 <> None); intros Q; change (iw o1 = Some w1) in K1'; congruence|change (iw u <> None); intros Q; change (iw u = Some w2) in K2; congruence].
Qed.
End EARLY.
