(** * ES36-ES38 on the chains (file ESCloseChain): closed executions of the H2/H3 chains

    [YGen]: the front steps of a run with clean close ([ESClose.YStep]) are
    a front run, its hop-2 steps an execution of hop 2, and the segment
    hop 1 -> hop 2 has [SegConcl] at every state ([es_y_seg]): ES28 with
    clean close.

    [es_h2_yboundary], [es_h3_yboundary]: [ChainBoundary] and
    [~ ChainSmuggling] at every state of such a run, closed or not.

    [es_h2_yfull], [es_h3_yfull] (ES36-ES38): with the front history and
    hop 2's record taken from the run, for every record [t1] of hop 1:
    - ES38: [ChainIntegrityFull] -- the original definition, the original
      hops and the original source map [srcw (s_fwd)] -- over the write
      projection [ywtrace] (the trace without abort and cancel events,
      [ESCloseTrace.es_wtrace_filter]);
    - ES36: [CommitCover] over the full trace [ytrace];
    - ES37: [GlobalCoherence] over the full trace with the source map
      extended by the aborted request ([srcx]); and the original
      [GlobalCoherence] over the full trace holds iff no request was
      aborted.
    Nothing of [ChainIntegrityFull] is weakened: where the original does
    not hold (an aborted start in the full trace), the theorem says so. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SpFull
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDMsg SDH1 SDGeneric SDGenericH1 SDGenericH2 SDGenericH2T
  SDGenericH3 SDObsJoint SDObsInst SDObsH23 SDTrans SDTransChain SDTransH23 SDTransRun SDTransMulti SDTransStrong
  SDTransJoint SDTransJointH SDSemPolicy SDSemJoint SDAudit SDConsolidate SDChainInt SDCore SDCoreJoint H2Run H3Run
  ESAsync ESSim ESSeg ESCore ESTrace ESChainAsync ESAbort ESAbortTrace ESAbortChain ESClose ESCloseTrace.
From FvHttp Require ReqFwdSp H2State Hpack H3Msg Qpack QpackH3 H2Msg SDSpec.
Import ListNotations.

Section YGen.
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

  Local Abbreviation YRunH := (YRunH X x0 StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).

  Theorem y_front y hs : YRunH y hs -> ReachH X x0 StpX (xx X (ya X y)) (xfhist X (ymap X hs)).
  Proof.
    induction 1 as [|y y' hs l H IH St]; [constructor|]. unfold xfhist, ymap in *. rewrite map_app, filter_app, map_app.
    destruct St as [a l a' Sx|a l a' Sx Nw|a Eq Ea Fc|x r q n s ab c]; cbn [ya fst snd] in *;
      [| |cbn; rewrite app_nil_r; exact IH|cbn; rewrite app_nil_r; exact IH];
      destruct Sx as [x x' q n s ab c Sx G|x x' q n s ab c r Sx G|x q n s ab c r Er|x r q n s s' ab c Wr|x q n s s' ab c e Bv Wr
                     |x r q n s s' k c Ab|x r q n s ab c Fk]; cbn in *; rewrite ?app_nil_r; try exact IH; econstructor; eassumption.
  Qed.

  Theorem y_back y hs : YRunH y hs -> Exec byte qwrite request wb3 P3 mr3 (xb X (ya X y) :: rev (xbhist X (ymap X hs))).
  Proof.
    induction 1 as [|y y' hs l H IH St]; [constructor|]. unfold xbhist, ymap in *. rewrite map_app, filter_app, map_app.
    destruct St as [a l a' Sx|a l a' Sx Nw|a Eq Ea Fc|x r q n s ab c]; cbn [ya fst snd] in *;
      [| |cbn; rewrite app_nil_r; exact IH|cbn; rewrite app_nil_r; exact IH];
      destruct Sx as [x x' q n s ab c Sx G|x x' q n s ab c r Sx G|x q n s ab c r Er|x r q n s s' ab c Wr|x q n s s' ab c e Bv Wr
                     |x r q n s s' k c Ab|x r q n s ab c Fk]; cbn in *; rewrite ?app_nil_r; try exact IH;
      rewrite rev_app_distr; cbn; econstructor; eassumption.
  Qed.

  Theorem es_y_seg y hs t1 t3 : YRunH y hs ->
    Exec byte qwrite request wb1 P1 mr1 (s1 (xx X (ya X y)) :: t1) -> Exec byte qwrite request wb3 P3 mr3 (xb X (ya X y) :: t3) ->
    SegConcl X s1 wb1 view1 R1 P1 me1 fwd wb3 me3 cv1 cv3 (xx X (ya X y)) (xb X (ya X y)) t1 t3.
  Proof.
    intros H X1 X3. destruct (es_yinv _ _ _ _ _ _ _ _ _ _ H) as (_ & (W & E & F) & Ln & _).
    apply (seg_prefix X s1 wb1 view1 R1 P1 mr1 Hf1 Hs1 me1 Hmf1 Hne1 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 cv1 cv3
             _ _ t1 t3 (length W)); [|exact X1|exact X3].
    rewrite F. f_equal.
    assert (L : length W <= xn X (ya X y)) by (pose proof (f_equal (@length _) E) as E'; rewrite length_firstn, !length_app in E'; lia).
    apply (f_equal (firstn (length W))) in E. rewrite firstn_firstn, Nat.min_l in E by exact L.
    rewrite E, firstn_app, Nat.sub_diag, firstn_O, app_nil_r. symmetry. apply firstn_all.
  Qed.

  Lemma yrunh_fin y hs : YRunH y hs -> forall Y, In Y (map fst (ymap X hs) ++ [ya X y]) ->
    In (xx X Y) (xfhist X (ymap X hs) ++ [xx X (ya X y)]).
  Proof.
    induction 1 as [|y y' hs l H IH St]; intros Y I.
    - destruct I as [<-|[]]. left. reflexivity.
    - unfold ymap in I. rewrite !map_app in I. cbn in I. rewrite <- app_assoc in I. cbn in I.
      assert (Ih : In Y (map fst (ymap X hs) ++ [ya X y]) \/ Y = ya X y').
      { apply in_app_or in I as [I|[<-|[<-|[]]]];
          [left; apply in_or_app; left; exact I|left; apply in_or_app; right; left; reflexivity|right; reflexivity]. }
      unfold xfhist, ymap in *. rewrite map_app, filter_app, map_app.
      destruct Ih as [Ih| ->]; [pose proof (IH Y Ih) as J; clear IH I|];
        (destruct St as [a l a' Sx|a l a' Sx Nw|a Eq Ea Fc|x r q n s ab c]; cbn [ya fst snd] in *;
         [destruct Sx as [x x' q n s ab c Sx G|x x' q n s ab c r Sx G|x q n s ab c r Er|x r q n s s' ab c Wr|x q n s s' ab c e Bv Wr
                         |x r q n s s' k c Ab|x r q n s ab c Fk]
         |destruct Sx as [x x' q n s ab c Sx G|x x' q n s ab c r Sx G|x q n s ab c r Er|x r q n s s' ab c Wr|x q n s s' ab c e Bv Wr
                         |x r q n s s' k c Ab|x r q n s ab c Fk]| |]); cbn in *;
        first [apply in_or_app; left; exact J | apply in_or_app; right; left; reflexivity | rewrite app_nil_r; exact J
              | rewrite app_nil_r; apply in_or_app; right; left; reflexivity].
  Qed.
End YGen.

Section H2Y.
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
  Variable cv3 : qwrite -> request.
  Variables (P2 P3s : HopSpec).
  Hypothesis HF : forall q, Conforms P2 q (cv3 (fwd q)).
  Hypothesis HR3 : forall c w, P3 w -> R3 c (view3 w) -> Conforms P3s (cv3 w) c.

  Local Abbreviation Stp := (HStep p r limit early hostv buffering part hp ch wb mr2).
  Local Abbreviation YRunH := (YRunH hj (hinit hp) Stp h_s2 fwd wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).

  Lemma h2_ybd y hs : YRunH y hs -> rt_ok (h_ws (xx hj (ya hj y))) -> YBd hj h_s2 ncm2 hs y.
  Proof.
    intros H Rt Y IY. pose proof (yrunh_fin _ _ _ _ _ _ _ _ y hs H Y IY) as IF. pose proof (y_front _ _ _ _ _ _ _ _ _ _ H) as Rf.
    destruct (hist_prefix (hinit hp) Stp h_ws (h2_ws p r limit early hostv buffering part hp ch wb mr2) (xx hj (ya hj y))
                (xfhist hj (ymap hj hs)) Rf (xx hj Y) IF) as (RZ & d & Ed).
    apply reachh_iff in RZ as (hz & HZ).
    assert (HRZ : HReach p r limit early hostv buffering part hp ch wb mr2 (xx hj Y)) by (apply h2_joint_iff; eauto).
    assert (RtZ : rt_ok (h_ws (xx hj Y))) by (unfold rt_ok in *; rewrite Ed in Rt; apply Forall_app in Rt; tauto).
    destruct (h2_chain_safe _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 Hf2 Hs2 _ HRZ RtZ) as (_ & P & L).
    pose proof (prefix_by_length _ _ _ P) as Lg. rewrite length_map in Lg. unfold ncm2. lia.
  Qed.

  (** ES28 with clean close. *)
  Theorem es_h2_yboundary y hs : YRunH y hs -> rt_ok (h_ws (xx hj (ya hj y))) ->
    let S := xx hj (ya hj y) in let hx := xfhist hj (ymap hj hs) in let t3 := rev (xbhist hj (ymap hj hs)) in
    ReachH _ (hinit hp) Stp S hx /\ Exec byte qwrite request wb3 P3 mr3 (xb hj (ya hj y) :: t3) /\
    (exists t1, Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 S :: t1)) /\
    forall t1, Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 S :: t1) ->
      let A := h2A hp S (ghost _ (hinit hp) hl _ hk hx S) in let B1 := h2B wb me S t1 in let B2 := hop2 wb3 me3 (xb hj (ya hj y)) t3 in
      ChainBoundary (H3f A B1 B2) 2 /\ ~ ChainSmuggling (H3f A B1 B2) 2.
  Proof.
    intros H Rt S hx t3. pose proof (y_front _ _ _ _ _ _ _ _ _ _ H) as Hx. pose proof (y_back _ _ _ _ _ _ _ _ _ _ H) as X3.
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

  (** ES36-ES38 on H2. *)
  Theorem es_h2_yfull y hs : YRunH y hs -> rt_ok (h_ws (xx hj (ya hj y))) ->
    let a := ya hj y in let S := xx hj a in let hx := xfhist hj (ymap hj hs) in let t3 := rev (xbhist hj (ymap hj hs)) in
    let o := fun c => nth c (h_cm S) 0 in
    let tr := ytrace hj h_s2 ncm2 o hs y in let wtr := ywtrace hj h_s2 ncm2 o hs y in
    XIntegrity hj h_s2 ncm2 o (ymap hj hs) a /\ wtr = filter (keepW (length (s_fwd _ _ _ (xb hj a)))) tr /\
    forall t1, Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 S :: t1) ->
      let A := h2A hp S (ghost _ (hinit hp) hl _ hk hx S) in let B1 := h2B wb me S t1 in let B2 := hop2 wb3 me3 (xb hj a) t3 in
      let s0 := srcw (h_ws S) in let s1 := srcw (s_fwd _ _ _ (xb hj a)) in let own := idown (length (got (h_s2 S))) in
      ChainIntegrityFull A B1 B2 s0 s1 own (ca2 S) (nth_error (got (xb hj a))) (EConf Dec2 (chain_spec hostv P2 P3s)) wtr /\
      ~ ChainSmuggling (H3f A B1 B2) 2 /\
      CommitCover (H3f A B1 B2) tr 1 /\
      GlobalCoherence (H3f A B1 B2) (src3 s0 (srcx hj fwd a)) tr /\
      (GlobalCoherence (H3f A B1 B2) (src3 s0 s1) tr <-> xa hj a = None).
  Proof.
    intros H Rt a S hx t3 o tr wtr.
    pose proof (y_front _ _ _ _ _ _ _ _ _ _ H) as Hx. pose proof (y_back _ _ _ _ _ _ _ _ _ _ H) as X3.
    pose proof (h2_ybd y hs H Rt) as Bda.
    pose proof (ylrun hj (hinit hp) Stp h_s2 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 (h2_x0 hp) ncm2 (h2_finit hp)
                  (h2_nmono p r limit early hostv buffering part hp ch wb mr2) y hs H Bda) as LR.
    pose proof (ygf hj (hinit hp) Stp h_s2 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 y hs H) as GF.
    assert (HR : HReach p r limit early hostv buffering part hp ch wb mr2 S) by (apply h2_joint_iff; eauto).
    split; [exact (es_xintegrity_gen hj (hinit hp) Stp h_s2 ncm2 (h2_finit hp) o _ _ LR GF)|].
    split; [exact (es_wtrace_filter hj (hinit hp) h_s2 ncm2 (h2_finit hp) o _ _ LR)|].
    intros t1 X1 A B1 B2 s0 s1 own.
    destruct (h2_h1_translation _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne S hx t1 Hx Rt X1)
      as (SA & _ & TS0 & TI0 & _ & _ & _ & _ & SF0 & _).
    fold A in SA, TS0, TI0. fold B1 in TS0, TI0, SF0.
    destruct (h2_writer_exclusive _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne S hx t1 Hx Rt X1) as (XA & _).
    destruct (es_y_seg _ _ _ _ wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3
                qw_full cv3 y hs t1 t3 H X1 X3) as (TS1 & TI1 & SI2 & XB2 & MS & SF1).
    destruct (h1_bridge wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ _ X1) as (BS & OwnI & LR1 & _).
    pose proof (h1_owner wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ _ X1) as OF.
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as ((_ & _ & WA) & OwnI3 & LR3 & _).
    destruct (hreach_h2f _ _ _ _ _ _ _ _ _ _ _ S HR) as (_ & Ef & _).
    destruct (h2_chain_safe _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 Hf2 Hs2 S HR Rt) as (_ & _ & Lwc).
    assert (MS' : forall p j b, Own B1 p j -> cb2 S j = Some b -> exists b', cr1 hj h_s2 S p = Some b' /\ MidR qw_full_ws req_sim qw_ok_ws_rt qw_full b b').
    { intros p0 j b O E. apply (MS p0 j b O). unfold cw1a. fold a S. rewrite Ef. exact E. }
    destruct (wlife hj (hinit hp) Stp h_s2 ncm2 (h2_finit hp) o _ _ LR GF) as (L0 & L1 & _ & O). fold wtr in L0, L1, O.
    set (ks := ghost _ (hinit hp) hl _ hk hx S) in A.
    destruct (h2_joint p r limit early hostv buffering part hp ch wb mr2 S hx Hx) as (KT & _). fold ks in KT.
    destruct (hreach_timed _ _ _ _ _ _ _ _ _ _ _ S ks KT) as (Lk & _).
    destruct (hreach_inputs _ _ _ _ _ _ _ _ _ _ _ S HR) as (_ & Em & _).
    assert (Lk' : length ks = length (h_cm S)) by (rewrite Lk, <- Em, length_map; reflexivity).
    assert (LA : length (hr A) = length (h_cm S)) by (unfold A, h2A, h2_r; cbn [hr]; rewrite length_map, length_combine; lia).
    (** ownership of every commit, for any trace with the shapes of [xtrace] *)
    assert (Own3 : forall k p0 j, (k = 0 /\ p0 < length (h_cm S) /\ j = o p0) \/ (k = 1 /\ p0 < length (got (h_s2 S)) /\ j = p0) \/
                                  (k = 2 /\ p0 < length (got (xb hj a)) /\ j = p0) -> Own (H3f A B1 B2 k) p0 j).
    { intros k p0 j [(-> & Lp & ->)|[(-> & Lp & ->)|(-> & Lp & ->)]]; cbn [H3f].
      - destruct (nth_error_combine_l (h_cm S) ks p0 0 Lk' Lp) as (y0 & Ey). exact (h2A_own hp S ks p0 _ y0 SA Ey).
      - apply OwnI. auto.
      - apply OwnI3. auto. }
    assert (S0 : forall j, j < ESAbortTrace.lvx hj h_s2 ncm2 0 a -> s0 j = Some j).
    { intros j Lj. cbn [ESAbortTrace.lvx] in Lj. unfold ncm2 in Lj. fold a S in Lj. unfold s0, srcw. destruct (Nat.ltb_spec j (length (h_ws S))); [reflexivity|lia]. }
    assert (GCw : GlobalCoherence (H3f A B1 B2) (src3 s0 s1) wtr).
    { split.
      - intros t k p0 j E. pose proof (wshapes hj (hinit hp) h_s2 ncm2 (h2_finit hp) o _ _ LR t _ E) as Sh.
        cbn [ESAbortTrace.lvx] in Sh. unfold ncm2 in Sh. apply Own3.
        destruct k as [|[|[|k]]]; [left; tauto|right; left; tauto|right; right; tauto|destruct Sh].
      - intros t k j i E. pose proof (wshapes hj (hinit hp) h_s2 ncm2 (h2_finit hp) o _ _ LR t _ E) as Sh.
        destruct k as [|[|k]]; cbn [src3].
        + destruct Sh as (-> & Lj). exact (S0 j Lj).
        + destruct Sh as (-> & Lj). fold a in Lj. unfold s1, srcw. destruct (Nat.ltb_spec j (length (s_fwd _ _ _ (xb hj a)))); [reflexivity|lia].
        + destruct k; destruct Sh. }
    destruct (wcover hj (hinit hp) h_s2 ncm2 (h2_finit hp) o _ _ LR GF) as (Cw0 & Cw1 & Cw2).
    destruct (gcover hj (hinit hp) h_s2 ncm2 (h2_finit hp) o _ _ LR GF) as (Cv0 & Cv1 & Cv2).
    cbn [ESAbortTrace.lvx] in Cw0, Cw1, Cw2, Cv0, Cv1, Cv2. unfold ncm2 in Cw0, Cv0.
    assert (CC : forall tr', (forall p0, p0 < length (h_cm S) -> exists t, nth_error tr' t = Some (GCommit 0 p0 (o p0))) ->
                             (forall p0, p0 < length (got (h_s2 S)) -> exists t, nth_error tr' t = Some (GCommit 1 p0 p0)) ->
                             (forall p0, p0 < length (got (xb hj a)) -> exists t, nth_error tr' t = Some (GCommit 2 p0 p0)) ->
                             CommitCover (H3f A B1 B2) tr' 1).
    { intros tr' C0 C1 C2 k p0 Lk2 Lp. destruct k as [|[|[|k]]]; [| | |lia].
      - change (p0 < length (hr A)) in Lp. rewrite LA in Lp. destruct (C0 p0 Lp) as (t & E). eauto.
      - change (p0 < length (hr (h1hop byte qwrite request wb me (h_s2 S :: t1) (h_s2 S)))) in Lp. rewrite LR1 in Lp.
        destruct (C1 p0 Lp) as (t & E). eauto.
      - change (p0 < length (hr (h1hop byte qwrite request wb3 me3 (xb hj a :: t3) (xb hj a)))) in Lp. fold a t3 in LR3. rewrite LR3 in Lp.
        destruct (C2 p0 Lp) as (t & E). eauto. }
    assert (OwnF : CommitOwned (H3f A B1 B2) tr).
    { intros t k p0 j E. pose proof (gshapes hj (hinit hp) h_s2 ncm2 (h2_finit hp) o _ _ LR GF t _ E) as Sh.
      cbn [ESAbortTrace.lvx] in Sh. unfold ncm2 in Sh. apply Own3.
      destruct k as [|[|[|k]]]; [left; tauto|right; left; tauto|right; right; tauto|destruct Sh]. }
    destruct (es_x_sourced hj (hinit hp) h_s2 fwd ncm2 (h2_finit hp) o _ _ LR GF s0 S0) as (SX & SI).
    pose proof (three_hop A B1 B2 s0 s1 own (ca2 S) (cr1 hj h_s2 S) (cb2 S) (cw2 cv3 (xb hj a)) (Rel2 hostv) (RelF fwd cv3)
                  (MidR qw_full_ws req_sim qw_ok_ws_rt qw_full) wtr TS0 TI0 TS1 TI1 BS OF SA SI2 XB2 SF0 SF1 MS' L0 L1 GCw O
                  (CC wtr Cw0 Cw1 Cw2)) as E.
    set (s := srcN (src3 s0 s1) (fun _ => own) 1). unfold E2E3 in E. cbv zeta in E. destruct E as (EO & EX & SF & CM & FC).
    destruct BS as (SI1 & XB1 & _).
    assert (CI : ChainIntegrity3 A B1 B2 s (ca2 S) (nth_error (got (xb hj a))) (EConf Dec2 (chain_spec hostv P2 P3s)) wtr).
    2:{ split; [split; [exact CI|]; split; [exact GCw|]; split; [exact L0|]; split; [exact L1|]; split; [exact CM|exact FC]|].
        split; [exact (proj2 (ci3_no_smuggling _ _ _ _ _ _ _ _ CI))|].
        split; [exact (CC tr Cv0 Cv1 Cv2)|]. split; [split; [exact OwnF|exact SX]|].
        split; [intros (_ & SS); apply SI; exact SS|intros Ea; split; [exact OwnF|apply SI; exact Ea]]. }
    split; [|split; [|split; [exact O|exact (CC wtr Cw0 Cw1 Cw2)]]].
    - intros k Lk2. destruct k as [|[|[|k]]]; [| | |lia]; cbn [H3f]; split; assumption.
    - split; [exact SI2|]. split; [exact XB2|]. split; [exact EX|].
      apply (commit_integrity _ _ _ _ A B2 s (ca2 S) (cw2 cv3 (xb hj a)) _ _ (fun c b => exists w, b = cv3 w /\ P3 w /\ R3 c (view3 w))
               _ EO WA SF).
      + intros p0 j b Ow Eb. unfold cw2 in Eb. destruct (nth_error (s_fwd _ _ _ (xb hj a)) j) as [w|] eqn:Ew; [|discriminate Eb].
        injection Eb as <-. destruct (h1_read_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3 p0 j w Ow Ew) as (c & Ec & Rc & Pw).
        exists c. split; [exact Ec|]. exists w. auto.
      + exact (chain_conforms Dec2 hostv fwd cv3 view3 R3 P3 P2 P3s HF HR3).
  Qed.
End H2Y.

Section H3Y.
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
  Variable cv3 : qwrite -> request.
  Variables (P2 P3s : HopSpec).
  Hypothesis HF : forall q, Conforms P2 q (cv3 (fwd q)).
  Hypothesis HR3 : forall c w, P3 w -> R3 c (view3 w) -> Conforms P3s (cv3 w) c.

  Local Abbreviation Stp3 := (J3TS lim early reject mp qpf sget promised hostv buffering part wb mr2).
  Local Abbreviation YRunH := (YRunH g3 (g3init t0) Stp3 gs2 fwd wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation cm X := (t_cm (j_h3 (g_s X))).

  Lemma h3_ybd y hs : YRunH y hs -> rt_ok (gw (xx g3 (ya g3 y))) -> YBd g3 gs2 ncm3 hs y.
  Proof.
    intros H Rt Y IY. pose proof (yrunh_fin _ _ _ _ _ _ _ _ y hs H Y IY) as IF. pose proof (y_front _ _ _ _ _ _ _ _ _ _ H) as Rf.
    destruct (hist_prefix (g3init t0) Stp3 gw (h3_ws lim early reject mp qpf sget promised hostv buffering part wb mr2)
                (xx g3 (ya g3 y)) (xfhist g3 (ymap g3 hs)) Rf (xx g3 Y) IF) as (RZ & d & Ed).
    apply reachh_iff in RZ as (hz & HZ).
    pose proof (h3_front _ _ _ _ _ _ _ _ _ _ _ _ t0 _ _ HZ) as HRZ.
    assert (RtZ : rt_ok (gw (xx g3 Y))) by (unfold rt_ok in *; rewrite Ed in Rt; apply Forall_app in Rt; tauto).
    destruct (h3_chain_safe _ _ _ _ _ _ _ _ _ _ _ _ t0 Hhost Hpart Hf2 Hs2 _ HRZ RtZ) as (_ & P).
    destruct (g3_front_facts _ _ _ _ _ _ _ _ _ _ _ _ _ (xx g3 Y) HRZ) as (_ & EmZ & FlZ).
    pose proof (prefix_by_length _ _ _ P) as Lg. rewrite length_map in Lg.
    pose proof (Forall2_length FlZ) as L1. apply (f_equal (@length _)) in EmZ. rewrite length_map in EmZ.
    unfold ncm3, gs2. unfold gw, glog in *. lia.
  Qed.

  (** ES28 with clean close. *)
  Theorem es_h3_yboundary y hs : YRunH y hs -> rt_ok (gw (xx g3 (ya g3 y))) ->
    let X := xx g3 (ya g3 y) in let hx := xfhist g3 (ymap g3 hs) in let t3 := rev (xbhist g3 (ymap g3 hs)) in
    ReachH _ (g3init t0) Stp3 X hx /\ Exec byte qwrite request wb3 P3 mr3 (xb g3 (ya g3 y) :: t3) /\
    (exists t1, Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 X :: t1)) /\
    forall t1, Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 X :: t1) ->
      let A := h3A X in let B1 := h3B wb me X t1 in let B2 := hop2 wb3 me3 (xb g3 (ya g3 y)) t3 in
      ChainBoundary (H3f A B1 B2) 2 /\ ~ ChainSmuggling (H3f A B1 B2) 2.
  Proof.
    intros H Rt X hx t3. pose proof (y_front _ _ _ _ _ _ _ _ _ _ H) as Hx. pose proof (y_back _ _ _ _ _ _ _ _ _ _ H) as X3.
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

  (** ES36-ES38 on H3. *)
  Theorem es_h3_yfull y hs : YRunH y hs -> rt_ok (gw (xx g3 (ya g3 y))) ->
    let a := ya g3 y in let X := xx g3 a in let hx := xfhist g3 (ymap g3 hs) in let t3 := rev (xbhist g3 (ymap g3 hs)) in
    let o := fun c => nth c (cm X) 0 in
    let tr := ytrace g3 gs2 ncm3 o hs y in let wtr := ywtrace g3 gs2 ncm3 o hs y in
    XIntegrity g3 gs2 ncm3 o (ymap g3 hs) a /\ wtr = filter (keepW (length (s_fwd _ _ _ (xb g3 a)))) tr /\
    forall t1, Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 X :: t1) ->
      let A := h3A X in let B1 := h3B wb me X t1 in let B2 := hop2 wb3 me3 (xb g3 a) t3 in
      let s0 := srcw (gw X) in let s1 := srcw (s_fwd _ _ _ (xb g3 a)) in let own := idown (length (got (gs2 X))) in
      ChainIntegrityFull A B1 B2 s0 s1 own (ca3 X) (nth_error (got (xb g3 a))) (EConf (Dec3 reject) (chain_spec hostv P2 P3s)) wtr /\
      ~ ChainSmuggling (H3f A B1 B2) 2 /\
      CommitCover (H3f A B1 B2) tr 1 /\
      GlobalCoherence (H3f A B1 B2) (src3 s0 (srcx g3 fwd a)) tr /\
      (GlobalCoherence (H3f A B1 B2) (src3 s0 s1) tr <-> xa g3 a = None).
  Proof.
    intros H Rt a X hx t3 o tr wtr.
    pose proof (y_front _ _ _ _ _ _ _ _ _ _ H) as Hx. pose proof (y_back _ _ _ _ _ _ _ _ _ _ H) as X3.
    pose proof (h3_ybd y hs H Rt) as Bda.
    pose proof (ylrun g3 (g3init t0) Stp3 gs2 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 (g3_x0 t0) ncm3 eq_refl
                  (h3_nmono lim early reject mp qpf sget promised hostv buffering part wb mr2) y hs H Bda) as LR.
    pose proof (ygf g3 (g3init t0) Stp3 gs2 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 y hs H) as GF.
    pose proof (h3_front _ _ _ _ _ _ _ _ _ _ _ _ t0 _ _ Hx) as HR.
    split; [exact (es_xintegrity_gen g3 (g3init t0) Stp3 gs2 ncm3 eq_refl o _ _ LR GF)|].
    split; [exact (es_wtrace_filter g3 (g3init t0) gs2 ncm3 eq_refl o _ _ LR)|].
    intros t1 X1 A B1 B2 s0 s1 own.
    destruct (h3_h1_translation _ _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne X hx t1 Hx Rt X1)
      as (SA & _ & TS0 & TI0 & _ & _ & _ & _ & SF0 & _).
    fold A in SA, TS0, TI0. fold B1 in TS0, TI0, SF0.
    destruct (h3_writer_exclusive lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne X hx t1 Hx Rt X1) as (XA & _).
    destruct (es_y_seg _ _ _ _ wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3
                qw_full cv3 y hs t1 t3 H X1 X3) as (TS1 & TI1 & SI2 & XB2 & MS & SF1).
    destruct (h1_bridge wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ _ X1) as (BS & OwnI & LR1 & _).
    pose proof (h1_owner wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ _ X1) as OF.
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as ((_ & _ & WA) & OwnI3 & LR3 & _).
    destruct (g3_front_facts _ _ _ _ _ _ _ _ _ _ _ _ _ X HR) as (Ef & Em & Fl).
    assert (Lwc : length (gw X) = length (cm X)).
    { pose proof (Forall2_length Fl) as Lf. apply (f_equal (@length _)) in Em. rewrite length_map in Em. unfold glog in *. lia. }
    assert (MS' : forall p j b, Own B1 p j -> cb3 X j = Some b -> exists b', cr1 g3 gs2 X p = Some b' /\ MidR qw_full_ws req_sim qw_ok_ws_rt qw_full b b').
    { intros p0 j b O E. apply (MS p0 j b O). unfold cw1a. fold a X. rewrite Ef. exact E. }
    destruct (wlife g3 (g3init t0) Stp3 gs2 ncm3 eq_refl o _ _ LR GF) as (L0 & L1 & _ & O). fold wtr in L0, L1, O.
    destruct (h3_joint _ _ _ _ _ _ _ _ _ _ _ _ t0 X hx Hx) as (KT & _).
    destruct (j3t_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KT) as (_ & _ & Ll & _).
    assert (Ll' : length (g_lt X) = length (cm X)).
    { rewrite Ll. apply (f_equal (@length _)) in Em. rewrite length_map in Em. unfold glog in Em. exact Em. }
    assert (LA : length (hr A) = length (cm X)) by (unfold A, h3A, h3_r; cbn [hr]; rewrite length_map, length_combine; lia).
    (** ownership of every commit, for any trace with the shapes of [xtrace] *)
    assert (Own3 : forall k p0 j, (k = 0 /\ p0 < length (cm X) /\ j = o p0) \/ (k = 1 /\ p0 < length (got (gs2 X)) /\ j = p0) \/
                                  (k = 2 /\ p0 < length (got (xb g3 a)) /\ j = p0) -> Own (H3f A B1 B2 k) p0 j).
    { intros k p0 j [(-> & Lp & ->)|[(-> & Lp & ->)|(-> & Lp & ->)]]; cbn [H3f].
      - destruct (nth_error_combine_l (cm X) (g_lt X) p0 0 Ll' Lp) as (y0 & Ey). exact (h3A_own X p0 _ y0 SA Ey).
      - apply OwnI. auto.
      - apply OwnI3. auto. }
    assert (S0 : forall j, j < ESAbortTrace.lvx g3 gs2 ncm3 0 a -> s0 j = Some j).
    { intros j Lj. cbn [ESAbortTrace.lvx] in Lj. unfold ncm3 in Lj. fold a X in Lj. unfold s0, srcw. destruct (Nat.ltb_spec j (length (gw X))); [reflexivity|lia]. }
    assert (GCw : GlobalCoherence (H3f A B1 B2) (src3 s0 s1) wtr).
    { split.
      - intros t k p0 j E. pose proof (wshapes g3 (g3init t0) gs2 ncm3 eq_refl o _ _ LR t _ E) as Sh.
        cbn [ESAbortTrace.lvx] in Sh. unfold ncm3 in Sh. apply Own3.
        destruct k as [|[|[|k]]]; [left; tauto|right; left; tauto|right; right; tauto|destruct Sh].
      - intros t k j i E. pose proof (wshapes g3 (g3init t0) gs2 ncm3 eq_refl o _ _ LR t _ E) as Sh.
        destruct k as [|[|k]]; cbn [src3].
        + destruct Sh as (-> & Lj). exact (S0 j Lj).
        + destruct Sh as (-> & Lj). fold a in Lj. unfold s1, srcw. destruct (Nat.ltb_spec j (length (s_fwd _ _ _ (xb g3 a)))); [reflexivity|lia].
        + destruct k; destruct Sh. }
    destruct (wcover g3 (g3init t0) gs2 ncm3 eq_refl o _ _ LR GF) as (Cw0 & Cw1 & Cw2).
    destruct (gcover g3 (g3init t0) gs2 ncm3 eq_refl o _ _ LR GF) as (Cv0 & Cv1 & Cv2).
    cbn [ESAbortTrace.lvx] in Cw0, Cw1, Cw2, Cv0, Cv1, Cv2. unfold ncm3 in Cw0, Cv0.
    assert (CC : forall tr', (forall p0, p0 < length (cm X) -> exists t, nth_error tr' t = Some (GCommit 0 p0 (o p0))) ->
                             (forall p0, p0 < length (got (gs2 X)) -> exists t, nth_error tr' t = Some (GCommit 1 p0 p0)) ->
                             (forall p0, p0 < length (got (xb g3 a)) -> exists t, nth_error tr' t = Some (GCommit 2 p0 p0)) ->
                             CommitCover (H3f A B1 B2) tr' 1).
    { intros tr' C0 C1 C2 k p0 Lk2 Lp. destruct k as [|[|[|k]]]; [| | |lia].
      - change (p0 < length (hr A)) in Lp. rewrite LA in Lp. destruct (C0 p0 Lp) as (t & E). eauto.
      - change (p0 < length (hr (h1hop byte qwrite request wb me (gs2 X :: t1) (gs2 X)))) in Lp. rewrite LR1 in Lp.
        destruct (C1 p0 Lp) as (t & E). eauto.
      - change (p0 < length (hr (h1hop byte qwrite request wb3 me3 (xb g3 a :: t3) (xb g3 a)))) in Lp. fold a t3 in LR3. rewrite LR3 in Lp.
        destruct (C2 p0 Lp) as (t & E). eauto. }
    assert (OwnF : CommitOwned (H3f A B1 B2) tr).
    { intros t k p0 j E. pose proof (gshapes g3 (g3init t0) gs2 ncm3 eq_refl o _ _ LR GF t _ E) as Sh.
      cbn [ESAbortTrace.lvx] in Sh. unfold ncm3 in Sh. apply Own3.
      destruct k as [|[|[|k]]]; [left; tauto|right; left; tauto|right; right; tauto|destruct Sh]. }
    destruct (es_x_sourced g3 (g3init t0) gs2 fwd ncm3 eq_refl o _ _ LR GF s0 S0) as (SX & SI).
    pose proof (three_hop A B1 B2 s0 s1 own (ca3 X) (cr1 g3 gs2 X) (cb3 X) (cw2 cv3 (xb g3 a)) (Rel3 reject hostv) (RelF fwd cv3)
                  (MidR qw_full_ws req_sim qw_ok_ws_rt qw_full) wtr TS0 TI0 TS1 TI1 BS OF SA SI2 XB2 SF0 SF1 MS' L0 L1 GCw O
                  (CC wtr Cw0 Cw1 Cw2)) as E.
    set (s := srcN (src3 s0 s1) (fun _ => own) 1). unfold E2E3 in E. cbv zeta in E. destruct E as (EO & EX & SF & CM & FC).
    destruct BS as (SI1 & XB1 & _).
    assert (CI : ChainIntegrity3 A B1 B2 s (ca3 X) (nth_error (got (xb g3 a))) (EConf (Dec3 reject) (chain_spec hostv P2 P3s)) wtr).
    2:{ split; [split; [exact CI|]; split; [exact GCw|]; split; [exact L0|]; split; [exact L1|]; split; [exact CM|exact FC]|].
        split; [exact (proj2 (ci3_no_smuggling _ _ _ _ _ _ _ _ CI))|].
        split; [exact (CC tr Cv0 Cv1 Cv2)|]. split; [split; [exact OwnF|exact SX]|].
        split; [intros (_ & SS); apply SI; exact SS|intros Ea; split; [exact OwnF|apply SI; exact Ea]]. }
    split; [|split; [|split; [exact O|exact (CC wtr Cw0 Cw1 Cw2)]]].
    - intros k Lk2. destruct k as [|[|[|k]]]; [| | |lia]; cbn [H3f]; split; assumption.
    - split; [exact SI2|]. split; [exact XB2|]. split; [exact EX|].
      apply (commit_integrity _ _ _ _ A B2 s (ca3 X) (cw2 cv3 (xb g3 a)) _ _ (fun c b => exists w, b = cv3 w /\ P3 w /\ R3 c (view3 w))
               _ EO WA SF).
      + intros p0 j b Ow Eb. unfold cw2 in Eb. destruct (nth_error (s_fwd _ _ _ (xb g3 a)) j) as [w|] eqn:Ew; [|discriminate Eb].
        injection Eb as <-. destruct (h1_read_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3 p0 j w Ow Ew) as (c & Ec & Rc & Pw).
        exists c. split; [exact Ec|]. exists w. auto.
      + exact (chain_conforms (Dec3 reject) hostv fwd cv3 view3 R3 P3 P2 P3s HF HR3).
  Qed.
End H3Y.
