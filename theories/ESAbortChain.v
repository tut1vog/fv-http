(** * ES28 (file ESAbortChain): boundary safety under partial writes, aborts and closing

    [x_front], [x_back]: the front steps of an extended run are a front run
    ([xfhist]), its hop-2 steps an execution of hop 2 ([xbhist]) -- the
    abort included, which [CompTrace.Step] has as [EAbort].

    [es_x_seg]: at every extended state, closed or not, the segment
    hop 1 -> hop 2 has [TransSource], [TransInj], [HopSI], [Exclusive],
    [MidSafe] and [SemFull] ([ESSeg.SegConcl]): the written prefix of the
    commits is [map fwd W] ([ESAbort.es_xinv]), and the aborted bytes are
    no write of hop 2 ([hw] of [h1hop] is built from [s_fwd] only).

    [es_h2_xboundary], [es_h3_xboundary]: on the H2/H3 chains, at every
    extended state, with the front history and hop 2's record taken from
    the run ([xfhist], [xbhist]), every record of hop 1 gives
    [ChainBoundary] and [~ ChainSmuggling].

    Premises, beyond those of ES-II: none new in the statements.  Two are
    in the model: the aborted write is of the class ([P3 (fwd r)], from
    [SAbort]), and the connection is not reused after an abort ([SWrite]
    needs [s_fclosed = false]).  The second is necessary:
    [CompTrace.abort_reuse_breaks] is a faithful, stable reader that takes a
    request never written when a front end keeps writing after an abort.

    [es_h2_xintegrity], [es_h3_xintegrity] (ES29 on the chains): the
    lifecycle integrity [ESAbortTrace.XIntegrity] holds on every extended
    run of the H2/H3 chains, with the front's own commit label. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SpFull
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDMsg SDH1 SDGeneric SDGenericH1 SDGenericH2 SDGenericH2T
  SDGenericH3 SDObsJoint SDObsInst SDObsH23 SDTrans SDTransChain SDTransH23 SDTransRun SDTransMulti SDTransStrong
  SDTransJoint SDTransJointH SDSemPolicy SDSemJoint SDAudit SDConsolidate SDChainInt SDCore SDCoreJoint H2Run H3Run
  ESAsync ESSim ESSeg ESCore ESTrace ESChainAsync ESAbort ESAbortTrace.
From FvHttp Require ReqFwdSp H2State Hpack H3Msg Qpack QpackH3 H2Msg SDSpec.
Import ListNotations.

Section XGen.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variables (wb1 : qwrite -> bytes) (view1 : qwrite -> request) (R1 : request -> request -> Prop) (P1 : qwrite -> Prop).
  Variable mr1 : mreader request byte.
  Hypotheses (Hf1 : faithful_tr wb1 view1 R1 P1 mr1) (Hs1 : accept_stable mr1).
  Variable me1 : list byte -> nat.
  Hypothesis Hmf1 : MsgFaithful byte qwrite request wb1 P1 mr1 me1.
  Hypothesis Hne1 : forall w, P1 w -> wb1 w <> [].
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Variable me3 : list byte -> nat.
  Hypothesis Hmf3 : MsgFaithful byte qwrite request wb3 P3 mr3 me3.
  Hypothesis Hne3 : forall w, P3 w -> wb3 w <> [].
  Variables (cv1 cv3 : qwrite -> request).

  Local Abbreviation XRunH := (XRunH X x0 StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).

  Definition xfhist (hs : list (xst X * list (obs X))) : list X := map (fun p => xx X (fst p)) (filter (fun p => isF X (snd p)) hs).
  Definition xbhist (hs : list (xst X * list (obs X))) : list (CompTrace.st byte qwrite request) :=
    map (fun p => xb X (fst p)) (filter (fun p => isH X (snd p)) hs).

  Theorem x_front a hs : XRunH a hs -> ReachH X x0 StpX (xx X a) (xfhist hs).
  Proof.
    induction 1 as [|a a' hs l H IH St]; [constructor|]. unfold xfhist in *. rewrite filter_app, map_app.
    destruct St as [x x' q n s ab c Sx G|x x' q n s ab c r Sx G|x q n s ab c r Er|x r q n s s' ab c Wr|x q n s s' ab c e Bv Wr
                   |x r q n s s' k c Ab|x r q n s ab c Fk]; cbn in *; rewrite ?app_nil_r; try exact IH; econstructor; eassumption.
  Qed.

  Theorem x_back a hs : XRunH a hs -> Exec byte qwrite request wb3 P3 mr3 (xb X a :: rev (xbhist hs)).
  Proof.
    induction 1 as [|a a' hs l H IH St]; [constructor|]. unfold xbhist in *. rewrite filter_app, map_app.
    destruct St as [x x' q n s ab c Sx G|x x' q n s ab c r Sx G|x q n s ab c r Er|x r q n s s' ab c Wr|x q n s s' ab c e Bv Wr
                   |x r q n s s' k c Ab|x r q n s ab c Fk]; cbn in *; rewrite ?app_nil_r; try exact IH;
      rewrite rev_app_distr; cbn; econstructor; eassumption.
  Qed.

  Theorem es_x_seg a hs t1 t3 : XRunH a hs ->
    Exec byte qwrite request wb1 P1 mr1 (s1 (xx X a) :: t1) -> Exec byte qwrite request wb3 P3 mr3 (xb X a :: t3) ->
    SegConcl X s1 wb1 view1 R1 P1 me1 fwd wb3 me3 cv1 cv3 (xx X a) (xb X a) t1 t3.
  Proof.
    intros H X1 X3. destruct (es_xinv _ _ _ _ _ _ _ _ _ _ H) as (_ & (W & E & F) & Ln & _).
    apply (seg_prefix X s1 wb1 view1 R1 P1 mr1 Hf1 Hs1 me1 Hmf1 Hne1 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 cv1 cv3
             _ _ t1 t3 (length W)); [|exact X1|exact X3].
    rewrite F. f_equal.
    assert (L : length W <= xn X a) by (pose proof (f_equal (@length _) E) as E'; rewrite length_firstn, !length_app in E'; lia).
    apply (f_equal (firstn (length W))) in E. rewrite firstn_firstn, Nat.min_l in E by exact L.
    rewrite E, firstn_app, Nat.sub_diag, firstn_O, app_nil_r. symmetry. apply firstn_all.
  Qed.

  Lemma xrunh_fin a hs : XRunH a hs -> forall Y, In Y (map fst hs ++ [a]) -> In (xx X Y) (xfhist hs ++ [xx X a]).
  Proof.
    induction 1 as [|a a' hs l H IH St]; intros Y I.
    - destruct I as [<-|[]]. left. reflexivity.
    - rewrite map_app in I. cbn in I. rewrite <- app_assoc in I. cbn in I.
      assert (Ih : In Y (map fst hs ++ [a]) \/ Y = a').
      { apply in_app_or in I as [I|[<-|[<-|[]]]];
          [left; apply in_or_app; left; exact I|left; apply in_or_app; right; left; reflexivity|right; reflexivity]. }
      unfold xfhist in *. rewrite filter_app, map_app.
      destruct Ih as [Ih| ->]; [pose proof (IH Y Ih) as J; clear IH I|];
        destruct St as [x x' q n s ab c Sx G|x x' q n s ab c r Sx G|x q n s ab c r Er|x r q n s s' ab c Wr|x q n s s' ab c e Bv Wr
                       |x r q n s s' k c Ab|x r q n s ab c Fk]; cbn in *;
        first [apply in_or_app; left; exact J | apply in_or_app; right; left; reflexivity | rewrite app_nil_r; exact J].
  Qed.
End XGen.

Section H2X.
  Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat) (early : bool).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes) (hp : Hpack.hprofile) (ch : nat -> bool).
  Hypothesis Hhost : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.
  Hypothesis Hpart : forall b, concat (part b) = b.
  Variables (wb : qwrite -> bytes) (mr2 : mreader request byte).
  Hypotheses (Hf2 : faithful_tr wb qw_full_ws req_sim qw_ok_ws_rt mr2) (Hs2 : accept_stable mr2).
  Variable me : list byte -> nat.
  Hypothesis Hmf : MsgFaithful byte qwrite request wb qw_ok_ws_rt mr2 me.
  Hypothesis Hne : forall w, qw_ok_ws_rt w -> wb w <> [].
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Variable me3 : list byte -> nat.
  Hypothesis Hmf3 : MsgFaithful byte qwrite request wb3 P3 mr3 me3.
  Hypothesis Hne3 : forall w, P3 w -> wb3 w <> [].

  Local Abbreviation Stp := (HStep p r limit early hostv buffering part hp ch wb mr2).
  Local Abbreviation XRunH := (XRunH hj (hinit hp) Stp h_s2 fwd wb3 P3 mr3).

  Theorem es_h2_xboundary a hs : XRunH a hs -> rt_ok (h_ws (xx hj a)) ->
    let S := xx hj a in let hx := xfhist hj hs in let t3 := rev (xbhist hj hs) in
    ReachH _ (hinit hp) Stp S hx /\ Exec byte qwrite request wb3 P3 mr3 (xb hj a :: t3) /\
    (exists t1, Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 S :: t1)) /\
    forall t1, Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 S :: t1) ->
      let A := h2A hp S (ghost _ (hinit hp) hl _ hk hx S) in let B1 := h2B wb me S t1 in let B2 := hop2 wb3 me3 (xb hj a) t3 in
      ChainBoundary (H3f A B1 B2) 2 /\ ~ ChainSmuggling (H3f A B1 B2) 2.
  Proof.
    intros H Rt S hx t3. pose proof (x_front _ _ _ _ _ _ _ _ _ _ H) as Hx. pose proof (x_back _ _ _ _ _ _ _ _ _ _ H) as X3.
    split; [exact Hx|]. split; [exact X3|].
    split; [exact (h2_exec_of_run _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 _ hx Hx Rt)|].
    intros t1 X1 A B1 B2.
    destruct (h2_h1_translation _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne S hx t1 Hx Rt X1) as (SA & _).
    destruct (h2_writer_exclusive _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne S hx t1 Hx Rt X1) as (XA & _).
    destruct (h1_bridge wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ _ X1) as ((SI1 & XB1 & _) & _).
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as ((SI2 & XB2 & _) & _).
    assert (CB : ChainBoundary (H3f A B1 B2) 2).
    { intros k Lk. destruct k as [|[|[|k]]]; [| | |lia]; cbn [H3f]; split; assumption. }
    split; [exact CB|exact (boundary_no_smuggling _ _ 2 CB)].
  Qed.

  Lemma h2_xbd a hs : XRunH a hs -> rt_ok (h_ws (xx hj a)) -> XBd hj h_s2 ncm2 hs a.
  Proof.
    intros H Rt Y IY. pose proof (xrunh_fin _ _ _ _ _ _ _ _ a hs H Y IY) as IF. pose proof (x_front _ _ _ _ _ _ _ _ _ _ H) as Rf.
    destruct (hist_prefix (hinit hp) Stp h_ws (h2_ws p r limit early hostv buffering part hp ch wb mr2) (xx hj a) (xfhist hj hs) Rf (xx hj Y) IF)
      as (RZ & d & Ed).
    apply reachh_iff in RZ as (hz & HZ).
    assert (HRZ : HReach p r limit early hostv buffering part hp ch wb mr2 (xx hj Y)) by (apply h2_joint_iff; eauto).
    assert (RtZ : rt_ok (h_ws (xx hj Y))) by (unfold rt_ok in *; rewrite Ed in Rt; apply Forall_app in Rt; tauto).
    destruct (h2_chain_safe _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 Hf2 Hs2 _ HRZ RtZ) as (_ & P & L).
    pose proof (prefix_by_length _ _ _ P) as Lg. rewrite length_map in Lg. unfold ncm2. lia.
  Qed.

  (** ES29 on H2: the lifecycle integrity of every extended run, with the commit label of its own front. *)
  Corollary es_h2_xintegrity a hs : XRunH a hs -> rt_ok (h_ws (xx hj a)) ->
    XIntegrity hj h_s2 ncm2 (fun c => nth c (h_cm (xx hj a)) 0) hs a.
  Proof.
    intros H Rt. exact (es_x_integrity _ _ _ _ fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 (h2_x0 hp) ncm2 (h2_finit hp)
                          (h2_nmono p r limit early hostv buffering part hp ch wb mr2) _ a hs H (h2_xbd a hs H Rt)).
  Qed.
End H2X.

Section H3X.
  Variables (lim : nat) (early : bool) (reject : nat -> bool) (mp : H2Msg.mprofile).
  Variables (qpf : Qpack.qprofile) (sget : nat -> option field) (promised : nat).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Hypothesis Hhost : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.
  Hypothesis Hpart : forall b, concat (part b) = b.
  Variables (wb : qwrite -> bytes) (mr2 : mreader request byte) (t0 : Qpack.dqtable).
  Hypotheses (Hf2 : faithful_tr wb qw_full_ws req_sim qw_ok_ws_rt mr2) (Hs2 : accept_stable mr2).
  Variable me : list byte -> nat.
  Hypothesis Hmf : MsgFaithful byte qwrite request wb qw_ok_ws_rt mr2 me.
  Hypothesis Hne : forall w, qw_ok_ws_rt w -> wb w <> [].
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Variable me3 : list byte -> nat.
  Hypothesis Hmf3 : MsgFaithful byte qwrite request wb3 P3 mr3 me3.
  Hypothesis Hne3 : forall w, P3 w -> wb3 w <> [].

  Local Abbreviation Stp3 := (J3TS lim early reject mp qpf sget promised hostv buffering part wb mr2).
  Local Abbreviation XRunH := (XRunH g3 (g3init t0) Stp3 gs2 fwd wb3 P3 mr3).

  Theorem es_h3_xboundary a hs : XRunH a hs -> rt_ok (gw (xx g3 a)) ->
    let X := xx g3 a in let hx := xfhist g3 hs in let t3 := rev (xbhist g3 hs) in
    ReachH _ (g3init t0) Stp3 X hx /\ Exec byte qwrite request wb3 P3 mr3 (xb g3 a :: t3) /\
    (exists t1, Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 X :: t1)) /\
    forall t1, Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 X :: t1) ->
      let A := h3A X in let B1 := h3B wb me X t1 in let B2 := hop2 wb3 me3 (xb g3 a) t3 in
      ChainBoundary (H3f A B1 B2) 2 /\ ~ ChainSmuggling (H3f A B1 B2) 2.
  Proof.
    intros H Rt X hx t3. pose proof (x_front _ _ _ _ _ _ _ _ _ _ H) as Hx. pose proof (x_back _ _ _ _ _ _ _ _ _ _ H) as X3.
    split; [exact Hx|]. split; [exact X3|].
    split; [exact (h3_exec_of_run _ _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 t0 _ hx Hx Rt)|].
    intros t1 X1 A B1 B2.
    destruct (h3_h1_translation lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne
                X hx t1 Hx Rt X1) as (SA & _).
    destruct (h3_writer_exclusive lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne
                X hx t1 Hx Rt X1) as (XA & _).
    destruct (h1_bridge wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ _ X1) as ((SI1 & XB1 & _) & _).
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as ((SI2 & XB2 & _) & _).
    assert (CB : ChainBoundary (H3f A B1 B2) 2).
    { intros k Lk. destruct k as [|[|[|k]]]; [| | |lia]; cbn [H3f]; split; assumption. }
    split; [exact CB|exact (boundary_no_smuggling _ _ 2 CB)].
  Qed.

  Lemma h3_xbd a hs : XRunH a hs -> rt_ok (gw (xx g3 a)) -> XBd g3 gs2 ncm3 hs a.
  Proof.
    intros H Rt Y IY. pose proof (xrunh_fin _ _ _ _ _ _ _ _ a hs H Y IY) as IF. pose proof (x_front _ _ _ _ _ _ _ _ _ _ H) as Rf.
    destruct (hist_prefix (g3init t0) Stp3 gw (h3_ws lim early reject mp qpf sget promised hostv buffering part wb mr2)
                (xx g3 a) (xfhist g3 hs) Rf (xx g3 Y) IF) as (RZ & d & Ed).
    apply reachh_iff in RZ as (hz & HZ).
    pose proof (h3_front _ _ _ _ _ _ _ _ _ _ _ _ t0 _ _ HZ) as HRZ.
    assert (RtZ : rt_ok (gw (xx g3 Y))) by (unfold rt_ok in *; rewrite Ed in Rt; apply Forall_app in Rt; tauto).
    destruct (h3_chain_safe _ _ _ _ _ _ _ _ _ _ _ _ t0 Hhost Hpart Hf2 Hs2 _ HRZ RtZ) as (_ & P).
    destruct (g3_front_facts _ _ _ _ _ _ _ _ _ _ _ _ _ (xx g3 Y) HRZ) as (_ & EmZ & FlZ).
    pose proof (prefix_by_length _ _ _ P) as Lg. rewrite length_map in Lg.
    pose proof (Forall2_length FlZ) as L1. apply (f_equal (@length _)) in EmZ. rewrite length_map in EmZ.
    unfold ncm3, gs2. unfold gw, glog in *. lia.
  Qed.

  Corollary es_h3_xintegrity a hs : XRunH a hs -> rt_ok (gw (xx g3 a)) ->
    XIntegrity g3 gs2 ncm3 (fun c => nth c (t_cm (j_h3 (g_s (xx g3 a)))) 0) hs a.
  Proof.
    intros H Rt. exact (es_x_integrity _ _ _ _ fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 (g3_x0 t0) ncm3 eq_refl
                          (h3_nmono lim early reject mp qpf sget promised hostv buffering part wb mr2) _ a hs H (h3_xbd a hs H Rt)).
  Qed.
End H3X.
