(** * IV681 to IV686: both hops from one run of each program

    [HccClose.closed_observed] starts from numbered records: that the [i]-th
    response of nginx answers the [i]-th request held (in [Ans], IV-O401b),
    that a request's number stays with its stream (IV-O390), and that a
    response's stream is known (IV-O393).  Here none of the three is a
    premise.  [Joint] has one run of nginx ([NgxJoint.jrun]), in which both
    a request and its response are of the object at hand, one run of HAProxy
    ([HapPtr.prun]), in which streams have addresses and nothing else, and
    the octets between them.

    - [joined]: from these follow all the premises of [HccClose], for some
      numbers;
    - [joint_observed]: well-formed, consistent, and [Safe] or [Gap] by the
      same condition as before.  No condition is added or lost.

    [Joint] keeps: the client connection as in [HapToNgx.Hops], the network,
    and that nginx has accepted two requests in this run.  No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser SpRun HSExec.
From FvHttp Require Import RHccI RHop2 RHop5 RResp5 RCore5 RField5.
From FvHttp Require RHop3 RHop4 HCCv1 SNTarget HFTargetUri Client.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct.
From FvHapBridge Require Import HapHtx.
From FvHapBridge Require HeadSpec HapNext HapEmit HapBack.
From IVHF Require NgxHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import LifeHS.
From IVLife Require ConnSafe HapForward HapMany HapSafe HapOutput HapOptions.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapFwdC HapReads NgxReads ReqProj HapReqC HapRelay HapRespSrc HapRespObs HapRespHop4.
From IVLife Require Import HapLength RespText NgxRespGen NgxRespText NgxServed HapRespOut NgxToClient HccMap HccView HccConn HccLife CloseRules NgxClose HapClose HccClose NgxJoint HapPtr.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section MAIN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Local Abbreviation Qs := (HapDemuxSem.quiet_stages K Kq C).

(** [K0]: what nginx's buffer had before; [rcv]: what arrived there. *)
Record Joint (qs : list request) (us : list bytes) (B : HapOct.octs) (F : HS1.exec K) (p : pst) (K0 : list Z) (j : jst) (rcv : bytes) (lg : list ((nat * nat) * bool)) : Prop := mkJoint {
  jo_plain : Forall HapMany.Plain qs;
  jo_count : length qs = Datatypes.S (length (HS1.x_kept F));
  jo_fit : length B <= cap;
  jo_start : HS1.x_start F = HapMany.begin K Qs false B;
  jo_exe : HS1.Exe K Qs (HapDemuxSem.no_undo K) kf cap cap F;
  jo_last : HapDemux.d_stat K (snd (HS1.x_end F)) = HapDemux.DBlk;
  jo_wrote : HS1.Wrote K qs F us;
  jo_flags : HO.FlagsRead K qs F;                                             (* IV-O380 *)
  jo_hap : HapPtr.plog true K F p lg;                                        (* IV-O408, IV-O409 *)
  jo_net : exists y, HB.b_sent (p_back p) = rcv ++ y;                         (* IV-O389 *)
  jo_short : NgxHF.Short (concat (map HC.text (HB.b_log (p_back p))) ++ probe ++ probe);
  jo_ngx : jrun Q.conf_default V Call Disp PCall KR IR BR K0 j;               (* IV-O410 *)
  jo_two : length (j_lives j) = 2;
  jo_read : exists z, enc rcv = j_got j ++ z;
  jo_wire : exists z, j_wire j = p_in p ++ z }.

(** The same without [jo_wire], for a numbered run that is given; the wire
    comes last.  [HccInterim] uses it before it knows what HAProxy has read. *)
Record Unwired (qs : list request) (us : list bytes) (B : HapOct.octs) (F : HS1.exec K) (p : pst) (K0 : list Z) (j : jst) (rcv : bytes) (lg : list ((nat * nat) * bool)) : Prop := mkUnwired {
  uw_plain : Forall HapMany.Plain qs; uw_count : length qs = Datatypes.S (length (HS1.x_kept F)); uw_fit : length B <= cap; uw_start : HS1.x_start F = HapMany.begin K Qs false B;
  uw_exe : HS1.Exe K Qs (HapDemuxSem.no_undo K) kf cap cap F; uw_last : HapDemux.d_stat K (snd (HS1.x_end F)) = HapDemux.DBlk; uw_wrote : HS1.Wrote K qs F us; uw_flags : HO.FlagsRead K qs F;
  uw_hap : HapPtr.plog true K F p lg; uw_net : exists y, HB.b_sent (p_back p) = rcv ++ y; uw_short : NgxHF.Short (concat (map HC.text (HB.b_log (p_back p))) ++ probe ++ probe);
  uw_ngx : jrun Q.conf_default V Call Disp PCall KR IR BR K0 j; uw_two : length (j_lives j) = 2; uw_read : exists z, enc rcv = j_got j ++ z }.
Lemma joint_unwired qs us B F p K0 j rcv lg : Joint qs us B F p K0 j rcv lg <-> Unwired qs us B F p K0 j rcv lg /\ exists z, j_wire j = p_in p ++ z.
Proof. split; [intros []; split; [split|]; assumption|intros ([] & ?); split; assumption]. Qed.
Theorem joined_at qs us B F p K0 j rcv lg y k a nm : Unwired qs us B F p K0 j rcv lg -> hrun as_read K F y (p_out p) k a -> Rel p y k nm ->
  exists t n kn an ds, Hops K Kq C kf cap IR BR V Call Disp PCall KR qs us B t /\ t_front K t = F /\ t_rcv K t = rcv /\ y_x y = t_mid K t /\
    NgxReads.Holds K t ds /\ crun as_read (length ds) (Ans ds) n kn an /\ shown j n /\ length ds = 2 /\ (forall i b u, AnsL (j_lives j) i b u -> Ans ds i b u) /\ (forall z, j_wire j = p_in p ++ z -> Wire n y).
Proof.
  intros [J1 J2 J3 J4 J5 J6 J7 J8 Jp (y0 & Jn) Js Jj Jt (z0 & Jr)] Hr Re. pose proof Re as [_ _ _ _ _ _ _ _ (_ & _ & _ & Eb & _ & Ei & _)].
  destruct (control _ _ _ _ _ _ _ _ _ j Jj) as (n & an & Hn & Sh). pose proof (requests _ _ _ _ _ _ _ _ _ j Jj) as Cn.
  destruct (j_lives j) as [|l1 [|l2 [|l3 ls]]] eqn:Q; try discriminate Jt. destruct (read_so_far _ _ _ _ _ _ _ _ _ j [l1] l2 Jj Q) as (z & Ez).
  destruct (two_exec _ _ _ _ _ _ _ _ _ l1 l2 (enc rcv) (z ++ z0) Cn ltac:(rewrite Jr, app_assoc, Ez, <- app_assoc; reflexivity)) as (x & ne & T & Rp & Cc & K0e & S1 & S2).
  set (t := mkHops K F (y_x y) rcv ne x).
  assert (Yr : yrun code K F y) by exact (z_run _ _ _ _ _ (hrun_z _ _ _ _ _ _ _ Hr)).
  assert (Hp : Hops K Kq C kf cap IR BR V Call Disp PCall KR qs us B t).
  { split; cbn [t t_front t_mid t_rcv t_ngx t_kept]; auto; [exact (run_x _ _ _ _ Yr)|rewrite Eb; eauto|unfold sent_texts; cbn [t t_mid]; rewrite Eb; exact Js]. }
  destruct (ngx_values K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t Hp) as (ds & Hd & _).
  destruct (ngx_texts K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t Hp) as (Pl & _).
  assert (L : length ds = 2) by (rewrite (proj1 Hd), Pl; reflexivity).
  assert (Lv : forall i b u, AnsL [l1; l2] i b u -> Ans ds i b u).
  { intros i b u (l & d & r & El & (w & r0 & o0 & z2 & Ag & ->) & Ok & -> & Kp).
    assert (Li : i < length ds) by (rewrite L; change 2 with (length [l1; l2]); apply nth_error_Some; congruence). destruct (nth_error ds i) as [c|] eqn:Ec; [|apply nth_error_None in Ec; lia].
    exists c, r. split; [exact Ec|]. split; [exact Ok|]. split; [|exact Kp]. do 2 f_equal. pose proof (proj2 Hd i c Ec) as Tk.
    destruct i as [|[|i]]; cbn [Takes] in Tk; [| |destruct Tk]; injection El as <-; cbn [t t_ngx] in Tk.
    + destruct Tk as (r' & o' & z' & A' & ->). rewrite S1 in A'. destruct (agrees_one _ _ _ _ _ _ _ _ _ Ag A') as (-> & ->). reflexivity.
    + destruct Tk as (r' & o' & r1 & o1 & z' & z'' & _ & A' & ->). rewrite S2 in A'. destruct (agrees_one _ _ _ _ _ _ _ _ _ Ag A') as (-> & ->). reflexivity. }
  exists t, n, (kept_bit j), an, ds. repeat (split; [first [exact Hp|reflexivity|exact Hd]|]). split; [|split; [exact Sh|split; [exact L|split; [exact Lv|]]]].
  - rewrite L. refine (crun_more _ _ _ _ _ _ _ _ _ _ Hn); [cbn; lia|exact Lv].
  - intros z1 Jw. exists z1. destruct Sh as (_ & _ & -> & _). rewrite Ei. exact Jw.
Qed.
Theorem joined qs us B F p K0 j rcv lg : Joint qs us B F p K0 j rcv lg ->
  exists t y k a nm n kn an ds, Hops K Kq C kf cap IR BR V Call Disp PCall KR qs us B t /\ t_front K t = F /\ t_rcv K t = rcv /\
    hrun as_read K (t_front K t) y (p_out p) k a /\ y_x y = t_mid K t /\ Rel p y k nm /\
    NgxReads.Holds K t ds /\ crun as_read (length ds) (Ans ds) n kn an /\ shown j n /\ Wire n y /\ length ds = 2 /\ map wr_is (y_wr y) = lg.
Proof.
  intros J. apply joint_unwired in J as (U & z & Jw). destruct (simulated_log K F p lg (uw_hap _ _ _ _ _ _ _ _ _ U)) as (y & k & a & nm & (Hr & Hl) & Re).
  destruct (joined_at _ _ _ _ _ _ _ _ _ y k a nm U Hr Re) as (t & n & kn & an & ds & Hp & Ef & Er & Ey & Hd & Hn & Sh & L & _ & W).
  exists t, y, k, a, nm, n, kn, an, ds. rewrite Ef. repeat (split; [first [assumption|reflexivity]|]). split; [exact (W z Jw)|]. auto.
Qed.

(** Read off the program's log: the places, and which were relayed. *)
Lemma log_places y lg : map wr_is (y_wr y) = lg -> map wr_at (y_wr y) = map fst lg.
Proof. intros <-. rewrite map_map. reflexivity. Qed.
Definition Full (lg : list ((nat * nat) * bool)) : Prop := Forall (fun x => snd x = true) lg.
Lemma log_full y lg : map wr_is (y_wr y) = lg -> (All_relayed y <-> Full lg).
Proof.
  intros <-. unfold All_relayed, Full. rewrite Forall_map. split; intros A; (eapply Forall_impl; [|exact A]); intros x; unfold wr_is; cbn [snd]; destruct (wr_from x); congruence.
Qed.

(** The verdicts of [HccClose.closed_observed], for a run of [Joint].  The
    conditions are on the program's log; [y], [n], [ds] carry the numbers. *)
Definition Observed (qs : list request) (us : list bytes) (t : hops K) (y : yst) (z : bytes) (n : nst) (ds : list request) (lg : list ((nat * nat) * bool)) (m : nat) (vs : list request) (o : @iobs request) (e2 : @hop2 request)
  (c : nat) (cx : HFTargetUri.inbound) (w more : bytes) (Wu Wc Rc : list rview) : Prop :=
  Sees K qs us t m vs ds o e2 /\ SeesNgx y n o e2 c /\ Forall (Dom cx) qs /\ z = w ++ more /\ (forall i q, nth_error (firstn c (map fst lg)) i = Some q -> snd q <= length w) /\
  Seen (NgxView ds) (map snd (made n)) Wu /\ Seen (fun _ => PutView y z (ir o)) (y_wr y) Wc /\ Seen (CliView qs w) (firstn c (map wr_at (y_wr y))) Rc /\
  Begun_client K qs us t o /\ Begun_server K t m e2.
Theorem joint_observed qs us B F p K0 j rcv lg : Joint qs us B F p K0 j rcv lg ->
  exists t y ay n an ds, Hops K Kq C kf cap IR BR V Call Disp PCall KR qs us B t /\ t_front K t = F /\ t_rcv K t = rcv /\ x_back (y_x y) = p_back p /\ y_in y = p_in p /\ n_wire n = j_wire j /\ zrun code K F y (p_out p) /\ y_x y = t_mid K t /\ map wr_is (y_wr y) = lg /\
  (forall m vs o e2 c cx w more Wu Wc Rc, 2 <= m -> m <= length (HB.b_log (p_back p)) -> Observed qs us t y (p_out p) n ds lg m vs o e2 c cx w more Wu Wc Rc ->
    let e := hcc_ctl y ay n an o e2 c cx Wu Wc Rc in
    HCCv1.WF e /\ HCCv1.Consistent e /\ (Full lg /\ All_ident vs cx -> HCCv1.Safe e) /\ (~ (Full lg /\ All_ident vs cx) -> HCCv1.Gap e)) /\
  (* there are such observations, and a client that stops where it is told to reads those places *)
  (forall vs c cx w more, ConnSafe.TextsOf us vs -> Forall (Dom cx) qs -> p_out p = w ++ more -> c <= length lg -> Full (firstn c lg) -> (forall i q, nth_error (firstn c (map fst lg)) i = Some q -> snd q <= length w) ->
    exists o e2 Wu Wc Rc, Observed qs us t y (p_out p) n ds lg 2 vs o e2 c cx w more Wu Wc Rc /\ 2 <= length (HB.b_log (p_back p)) /\ forall eof, cl_run eof w (map req_method (firstn c qs)) 0 = firstn c (map fst lg)).
Proof.
  intros J. destruct (joined _ _ _ _ _ _ _ _ _ J) as (t & y & k & a & nm & n & kn & an & ds & Hp & Ef & Er & Hr & Ey & Re & Hd & Hn & Sh & Wi & L & Hl).
  pose proof Re as [_ _ _ _ _ _ _ _ (_ & _ & _ & Eb & _ & Ei & _)]. pose proof (log_places _ _ Hl) as Pl. pose proof (hrun_z _ _ _ _ _ _ _ Hr) as Rz. pose proof (crun_answers _ _ _ _ _ Hn) as Rn.
  exists t, y, a, n, an, ds. split; [exact Hp|]. split; [exact Ef|]. split; [exact Er|]. split; [exact Eb|]. split; [exact Ei|]. split; [apply Sh|]. split; [rewrite <- Ef; exact Rz|]. split; [exact Ey|]. split; [exact Hl|]. split.
  - intros m vs o e2 c cx w more Wu Wc Rc L2 Lm (Se & Sn & Dq & Ew & Ar & Vu & Vc & Vr & B1 & B2). rewrite <- Pl in Ar. pose proof (log_full _ _ Hl) as Lf.
    assert (X : let e := hcc_ctl y a n an o e2 c cx Wu Wc Rc in HCCv1.WF e /\ HCCv1.Consistent e /\ (All_relayed y /\ All_ident vs cx -> HCCv1.Safe e) /\ (~ (All_relayed y /\ All_ident vs cx) -> HCCv1.Gap e)) by (eapply closed_observed; try eassumption; rewrite <- Ey, Eb; exact Lm).
    cbv zeta in X |- *. destruct X as (X1 & X2 & X3 & X4). split; [exact X1|]. split; [exact X2|]. split; [intros (Y1 & Y2); apply X3; split; [apply Lf; exact Y1|exact Y2]|intros N0; apply X4; intros (Y1 & Y2); apply N0; split; [apply Lf; exact Y1|exact Y2]].
  - intros vs c cx w more Tx Dq Ew Lc Fc Ar. rewrite <- Pl in Ar.
    destruct (ngx_texts K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t Hp) as (_ & L2). unfold texts in L2. rewrite length_map in L2.
    destruct (sees_any K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t Hp 2 vs (IObs None [] None (cl_ig y) (cl_ic c y)) (IObs None [] None (up_ig (made n)) (up_ic y)) (rel y) Tx) as (ds' & o & e2 & Se & Fr & I1 & G1 & C1 & I2 & G2 & C2).
    assert (Eds : ds' = ds).
    { pose proof (se_holds _ _ _ _ _ _ _ _ _ Se) as (Ld & Td). apply nth_error_ext. intros i. destruct (nth_error ds' i) as [d|] eqn:E1; destruct (nth_error ds i) as [d'|] eqn:E2; auto.
      - f_equal. exact (takes_one K _ _ _ _ (Td i d E1) (proj2 Hd i d' E2)).
      - exfalso. apply nth_error_None in E2. rewrite (proj1 Hd), <- Ld in E2. apply nth_error_None in E2. congruence.
      - exfalso. apply nth_error_None in E1. rewrite Ld, <- (proj1 Hd) in E1. apply nth_error_None in E1. congruence. }
    subst ds'. cbn [ip ig ic] in *.
    assert (Al : forall i x, i < c -> nth_error (y_wr y) i = Some x -> wr_from x <> None).
    { intros i x Li Ex Q. unfold Full in Fc. rewrite Forall_forall in Fc. pose proof (map_nth_error wr_is _ _ Ex) as El. rewrite Hl in El. rewrite <- (firstn_skipn c lg), nth_error_app1 in El by (rewrite length_firstn; lia).
      specialize (Fc _ (nth_error_In _ _ El)). unfold wr_is in Fc. cbn [snd] in Fc. rewrite Q in Fc. discriminate Fc. }
    destruct (views_exist K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t Hp y (p_out p) n ds Rz Ey Hd Rn Wi o c w more Ew Ar Al) as (Wu & Wc & Rc & Vu & Vc & Vr).
    assert (Sn : SeesNgx y n o e2 c) by (split; assumption).
    exists o, e2, Wu, Wc, Rc. split; [|split; [rewrite <- Eb, Ey; exact L2|]].
    + repeat (split; [first [assumption|rewrite <- Pl; assumption]|]). split; left; assumption.
    + intros eof. rewrite <- Pl. eapply (client_reads K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t Hp y (p_out p) k a n kn an ds Hr Ey Hd Hn Wi 2 vs o e2 c Se (le_n 2) L2 w more Wc Ew Ar Vc eof); [|exact Al]. rewrite <- (length_map wr_is), Hl. exact Lc.
Qed.
(** Two requests through both programs, all relayed.  The verdict is of
    an observation of this run: [t], [y], [n] are what [joined] makes of [F],
    [p], [j], and stay tied to them. *)
Theorem joint_safe_bound qs us B F p K0 j rcv lg vs c cx w more : Joint qs us B F p K0 j rcv lg -> Full lg -> ConnSafe.TextsOf us vs -> All_ident vs cx -> Forall (Dom cx) qs ->
  p_out p = w ++ more -> c <= length lg -> (forall i q, nth_error (firstn c (map fst lg)) i = Some q -> snd q <= length w) ->
  exists t y ay n an ds o e2 Wu Wc Rc, (Hops K Kq C kf cap IR BR V Call Disp PCall KR qs us B t /\ t_front K t = F /\ t_rcv K t = rcv /\ x_back (y_x y) = p_back p /\ y_in y = p_in p /\ n_wire n = j_wire j /\ zrun code K F y (p_out p) /\ y_x y = t_mid K t /\ map wr_is (y_wr y) = lg) /\
    Observed qs us t y (p_out p) n ds lg 2 vs o e2 c cx w more Wu Wc Rc /\ HCCv1.Safe (hcc_ctl y ay n an o e2 c cx Wu Wc Rc) /\
    forall eof, cl_run eof w (map req_method (firstn c qs)) 0 = firstn c (map fst lg).
Proof.
  intros J Fl Tx Id Dq Ew Lc Ar. destruct (joint_observed _ _ _ _ _ _ _ _ _ J) as (t & y & ay & n & an & ds & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & V1 & V2).
  assert (Fc : Full (firstn c lg)) by (unfold Full in *; rewrite <- (firstn_skipn c lg) in Fl; apply Forall_app in Fl; exact (proj1 Fl)).
  destruct (V2 vs c cx w more Tx Dq Ew Lc Fc Ar) as (o & e2 & Wu & Wc & Rc & Ob & L2 & Cl). exists t, y, ay, n, an, ds, o, e2, Wu, Wc, Rc. split; [auto 12|]. split; [exact Ob|]. split; [|exact Cl].
  destruct (V1 2 vs o e2 c cx w more Wu Wc Rc (le_n 2) L2 Ob) as (_ & _ & Sf & _). exact (Sf (conj Fl Id)).
Qed.
(** The same without the ties: that some such observation is safe. *)
Corollary joint_safe qs us B F p K0 j rcv lg vs c cx w more : Joint qs us B F p K0 j rcv lg -> Full lg -> ConnSafe.TextsOf us vs -> All_ident vs cx -> Forall (Dom cx) qs ->
  p_out p = w ++ more -> c <= length lg -> (forall i q, nth_error (firstn c (map fst lg)) i = Some q -> snd q <= length w) ->
  exists t y ay n an ds o e2 Wu Wc Rc, Observed qs us t y (p_out p) n ds lg 2 vs o e2 c cx w more Wu Wc Rc /\ HCCv1.Safe (hcc_ctl y ay n an o e2 c cx Wu Wc Rc) /\
    forall eof, cl_run eof w (map req_method (firstn c qs)) 0 = firstn c (map fst lg).
Proof.
  intros J Fl Tx Id Dq Ew Lc Ar. destruct (joint_safe_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ J Fl Tx Id Dq Ew Lc Ar) as (t & y & ay & n & an & ds & o & e2 & Wu & Wc & Rc & _ & R). exists t, y, ay, n, an, ds, o, e2, Wu, Wc, Rc. exact R.
Qed.
End MAIN.
