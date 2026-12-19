(** * ES18 (file ESChainAsync): the chain theorems on the histories of one asynchronous run

    ES08 ([ESCore.es_h2_boundary], [es_h3_boundary]) gave [ChainBoundary]
    at every asynchronous state, but with the front history [hx] and the
    hop-2 record [t3] chosen existentially, and [ChainIntegrityFull] only at
    drained states ([es_h2_drained_full]), over the trace [ktrace] of some
    synchronous run reaching the state.  Here both are bound to the run
    itself, drained or not.

    [es_h2_async], [es_h3_async]: for every asynchronous run with history
    [hs] ([ESTrace.ARunH]) and the configuration premise [rt_ok]:
    - the front history is [hx := fhist hs], the front steps of [hs]
      ([ESTrace.es_front_proj]); hop 2's record is [t3 := rev (bhist hs)],
      the hop-2 steps of [hs] ([ESTrace.es_back_proj]);
    - the trace is [tr := gtrace hs a], the asynchronous global trace of
      the same run; its two local projections are the chain trace of [hx]
      and the block trace of hop 2's execution;
    - [AsyncIntegrity hs a] holds (ES17), its bound [Bd] being derived
      from the front chain ([h2_chain_safe]) at every state of [hs];
    - for every record [t1] of hop 1 (one exists), [ChainIntegrityFull]
      of the three hops built from [hx], [t1], [t3], with its lifecycle
      part over [tr], and so [~ ChainSmuggling].
    Nothing is chosen apart from the run: [hx], [t3] and [tr] are
    functions of [hs]; [t1] is universally quantified. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SpFull
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDMsg SDH1 SDGeneric SDGenericH1 SDGenericH2 SDGenericH2T
  SDGenericH3 SDObsJoint SDObsInst SDObsH23 SDTrans SDTransChain SDTransH23 SDTransRun SDTransMulti SDTransStrong
  SDTransJoint SDTransJointH SDSemPolicy SDSemJoint SDAudit SDConsolidate SDChainInt SDCore SDCoreJoint H2Run H3Run
  ESAsync ESSim ESSeg ESCore ESBlocks ESTrace.
From FvHttp Require ReqFwdSp H2State Hpack H3Msg Qpack QpackH3 H2Msg SDSpec.
Import ListNotations.

(** Every state of a history has its front state among the front history and the last front state. *)
Section Gen.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variables (fwd : request -> qwrite) (wb3 : qwrite -> bytes) (P3 : qwrite -> Prop) (mr3 : mreader request byte).

  Lemma arunh_fin a hs : ARunH X x0 StpX s1 fwd wb3 P3 mr3 a hs ->
    forall Y, In Y (map fst hs ++ [a]) -> In (ax X Y) (fhist X hs ++ [ax X a]).
  Proof.
    induction 1 as [|a a' hs l H IH St]; intros Y I.
    - destruct I as [<-|[]]. left. reflexivity.
    - rewrite map_app in I. cbn in I. rewrite <- app_assoc in I. cbn in I.
      assert (Ih : In Y (map fst hs ++ [a]) \/ Y = a').
      { apply in_app_or in I as [I|[<-|[<-|[]]]];
          [left; apply in_or_app; left; exact I|left; apply in_or_app; right; left; reflexivity|right; reflexivity]. }
      unfold fhist in *. rewrite filter_app, map_app.
      destruct Ih as [Ih| ->]; [pose proof (IH Y Ih) as J; clear IH I|];
        destruct St as [x x' q n s Sx G|x x' q n s r Sx G|x q n s r Er|x r q n s s' W|x q n s s' e Bv W]; cbn in *;
        first [apply in_or_app; left; exact J | apply in_or_app; right; left; reflexivity | rewrite app_nil_r; exact J].
  Qed.
End Gen.

Section H2A.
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
  Local Abbreviation ARunH := (ARunH hj (hinit hp) Stp h_s2 fwd wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).

  Lemma h2_ws x x' : Stp x x' -> exists d, h_ws x' = h_ws x ++ d.
  Proof.
    intros St. destruct St as [Y f res c' hst' I' nw _ _ _ _ _|Y e s2' _ S2]; cbn;
      eexists; first [reflexivity|rewrite app_nil_r; reflexivity].
  Qed.

  Lemma h2_nmono x x' : Stp x x' -> ncm2 x <= ncm2 x'.
  Proof. intros St. destruct (h2_fstep p r limit early hostv buffering part hp ch wb mr2 x x' St) as [(_ & L)|(E & _)]; lia. Qed.

  (** The bound [Bd] at every state of the history, from the front chain. *)
  Lemma h2_bd a hs : ARunH a hs -> rt_ok (h_ws (ax hj a)) -> Bd hj h_s2 ncm2 hs a.
  Proof.
    intros H Rt Y IY. pose proof (arunh_fin _ _ _ _ _ _ _ _ a hs H Y IY) as IF.
    destruct (es_front_proj _ _ _ _ _ _ _ _ ncm2 (fun _ => 0) a hs H) as (Rf & _).
    destruct (hist_prefix (hinit hp) Stp h_ws h2_ws (ax hj a) (fhist hj hs) Rf (ax hj Y) IF) as (RZ & d & Ed).
    apply reachh_iff in RZ as (hz & HZ).
    assert (HRZ : HReach p r limit early hostv buffering part hp ch wb mr2 (ax hj Y)) by (apply h2_joint_iff; eauto).
    assert (RtZ : rt_ok (h_ws (ax hj Y))) by (unfold rt_ok in *; rewrite Ed in Rt; apply Forall_app in Rt; tauto).
    destruct (h2_chain_safe _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 Hf2 Hs2 _ HRZ RtZ) as (_ & P & L).
    pose proof (prefix_by_length _ _ _ P) as Lg. rewrite length_map in Lg. unfold ncm2. lia.
  Qed.

  (** ES18 for HTTP/2 -> HTTP/1.1 -> HTTP/1.1. *)
  Theorem es_h2_async a hs : ARunH a hs -> rt_ok (h_ws (ax hj a)) ->
    let S := ax hj a in let hx := fhist hj hs in let t3 := rev (bhist hj hs) in
    let o := fun c => nth c (h_cm S) 0 in
    let tr := gtrace hj h_s2 ncm2 o hs a in
    ReachH _ (hinit hp) Stp S hx /\ local 0 tr = ctrace hj ncm2 (ngot hj h_s2) hx S /\
    Exec byte qwrite request wb3 P3 mr3 (ab hj a :: t3) /\ filter isB (local 1 tr) = h2trace (bhist hj hs) (ab hj a) /\
    AsyncIntegrity hj h_s2 fwd ncm2 o hs a /\
    (exists t1, Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 S :: t1)) /\
    forall t1, Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 S :: t1) ->
      let A := h2A hp S (ghost _ (hinit hp) hl _ hk hx S) in let B1 := h2B wb me S t1 in let B2 := hop2 wb3 me3 (ab hj a) t3 in
      let s0 := srcw (h_ws S) in let s1 := srcw (s_fwd _ _ _ (ab hj a)) in let own := idown (length (got (h_s2 S))) in
      ChainIntegrityFull A B1 B2 s0 s1 own (ca2 S) (nth_error (got (ab hj a))) (EConf Dec2 (chain_spec hostv P2 P3s)) tr /\
      ~ ChainSmuggling (H3f A B1 B2) 2.
  Proof.
    intros H Rt S hx t3 o tr.
    pose proof (arunh_arun _ _ _ _ _ _ _ _ _ _ H) as Hr.
    destruct (es_front_proj _ _ _ _ _ _ _ _ ncm2 o a hs H) as (Hx & E0).
    destruct (es_back_proj _ _ _ _ _ _ _ _ ncm2 o a hs H) as (X3 & E1).
    pose proof (h2_bd a hs H Rt) as Bda.
    pose proof (es_async_integrity _ _ _ _ fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 (h2_x0 hp) ncm2 (h2_finit hp) h2_nmono o a hs H Bda) as AI.
    assert (HR : HReach p r limit early hostv buffering part hp ch wb mr2 S) by (apply h2_joint_iff; eauto).
    split; [exact Hx|]. split; [exact E0|]. split; [exact X3|]. split; [exact E1|]. split; [exact AI|].
    split; [exact (h2_exec_of_run _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 _ hx Hx Rt)|].
    intros t1 X1 A B1 B2 s0 s1 own.
    destruct (h2_h1_translation _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne S hx t1 Hx Rt X1)
      as (SA & _ & TS0 & TI0 & _ & _ & _ & _ & SF0 & _).
    fold A in SA, TS0, TI0. fold B1 in TS0, TI0, SF0.
    destruct (h2_writer_exclusive _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne S hx t1 Hx Rt X1) as (XA & _).
    destruct (es_seg _ _ _ _ wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3
                qw_full cv3 a _ t1 t3 Hr X1 X3) as (TS1 & TI1 & SI2 & XB2 & MS & SF1).
    destruct (h1_bridge wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ _ X1) as (BS & OwnI & LR1 & _).
    pose proof (h1_owner wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ _ X1) as OF.
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as ((_ & _ & WA) & OwnI3 & LR3 & _).
    destruct (hreach_h2f _ _ _ _ _ _ _ _ _ _ _ S HR) as (_ & Ef & _).
    destruct (h2_chain_safe _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 Hf2 Hs2 S HR Rt) as (_ & _ & Lwc).
    assert (MS' : forall p j b, Own B1 p j -> cb2 S j = Some b -> exists b', cr1 hj h_s2 S p = Some b' /\ MidR qw_full_ws req_sim qw_ok_ws_rt qw_full b b').
    { intros p0 j b O E. apply (MS p0 j b O). unfold cw1a. fold S. rewrite Ef. exact E. }
    pose proof (es_life0 _ _ _ _ fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 (h2_x0 hp) ncm2 (h2_finit hp) h2_nmono o a hs H Bda) as L0.
    pose proof (es_life1 _ _ _ _ fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 (h2_x0 hp) ncm2 (h2_finit hp) h2_nmono o a hs H Bda) as L1.
    pose proof (es_commit_once _ _ _ _ fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 (h2_x0 hp) ncm2 (h2_finit hp) h2_nmono o a hs H Bda) as O.
    destruct (es_shapes _ _ _ _ fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 (h2_x0 hp) ncm2 (h2_finit hp) h2_nmono o a hs H Bda)
      as (C0 & C1 & C2 & Ck & Sg).
    destruct (es_cover _ _ _ _ fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 (h2_x0 hp) ncm2 (h2_finit hp) h2_nmono o a hs H Bda)
      as (Cv0 & Cv1 & _ & Cv2).
    fold tr in L0, L1, O, C0, C1, C2, Ck, Sg, Cv0, Cv1, Cv2. cbn [lv] in C0, C1, C2, Sg, Cv0, Cv1, Cv2. fold S in C0, C1, Sg, Cv0, Cv1.
    set (ks := ghost _ (hinit hp) hl _ hk hx S) in A.
    destruct (h2_joint p r limit early hostv buffering part hp ch wb mr2 S hx Hx) as (KT & _). fold ks in KT.
    destruct (hreach_timed _ _ _ _ _ _ _ _ _ _ _ S ks KT) as (Lk & _).
    destruct (hreach_inputs _ _ _ _ _ _ _ _ _ _ _ S HR) as (_ & Em & _).
    assert (Lk' : length ks = length (h_cm S)) by (rewrite Lk, <- Em, length_map; reflexivity).
    assert (LA : length (hr A) = length (h_cm S)) by (unfold A, h2A, h2_r; cbn [hr]; rewrite length_map, length_combine; lia).
    unfold ncm2 in *.
    assert (GC : GlobalCoherence (H3f A B1 B2) (src3 s0 s1) tr).
    { split.
      - intros t k p0 j E. pose proof (Ck t k p0 j E) as Lk2. destruct k as [|[|[|k]]]; [| | |lia]; cbn [H3f].
        + destruct (C0 t p0 j E) as (Lp & ->). destruct (nth_error_combine_l (h_cm S) ks p0 0 Lk' Lp) as (y & Ey).
          exact (h2A_own hp S ks p0 _ y SA Ey).
        + destruct (C1 t p0 j E) as (Lp & ->). apply OwnI. auto.
        + destruct (C2 t p0 j E) as (Lp & ->). apply OwnI3. auto.
      - intros t k j i E. destruct (Sg t k j i E) as (-> & [(-> & Lj)|(-> & Lj)]); cbn [src3]; unfold s0, s1, srcw.
        + destruct (Nat.ltb_spec j (length (h_ws S))); [reflexivity|lia].
        + destruct (Nat.ltb_spec j (length (s_fwd _ _ _ (ab hj a)))); [reflexivity|lia]. }
    assert (CC : CommitCover (H3f A B1 B2) tr 1).
    { intros k p0 Lk2 Lp. destruct k as [|[|[|k]]]; [| | |lia].
      - change (p0 < length (hr A)) in Lp. rewrite LA in Lp. destruct (Cv0 p0 Lp) as (t & E). eauto.
      - change (p0 < length (hr (h1hop byte qwrite request wb me (h_s2 S :: t1) (h_s2 S)))) in Lp. rewrite LR1 in Lp.
        destruct (Cv1 p0 Lp) as (t & E). eauto.
      - change (p0 < length (hr (h1hop byte qwrite request wb3 me3 (ab hj a :: rev (bhist hj hs)) (ab hj a)))) in Lp. rewrite LR3 in Lp.
        destruct (Cv2 p0 Lp) as (t & E). eauto. }
    pose proof (three_hop A B1 B2 s0 s1 own (ca2 S) (cr1 hj h_s2 S) (cb2 S) (cw2 cv3 (ab hj a)) (Rel2 hostv) (RelF fwd cv3)
                  (MidR qw_full_ws req_sim qw_ok_ws_rt qw_full) tr TS0 TI0 TS1 TI1 BS OF SA SI2 XB2 SF0 SF1 MS' L0 L1 GC O CC) as E.
    set (s := srcN (src3 s0 s1) (fun _ => own) 1). unfold E2E3 in E. cbv zeta in E. destruct E as (EO & EX & SF & CM & FC).
    destruct BS as (SI1 & XB1 & _).
    assert (CI : ChainIntegrity3 A B1 B2 s (ca2 S) (nth_error (got (ab hj a))) (EConf Dec2 (chain_spec hostv P2 P3s)) tr).
    2:{ split; [split; [exact CI|]|exact (proj2 (ci3_no_smuggling _ _ _ _ _ _ _ _ CI))].
        split; [exact GC|]. split; [exact L0|]. split; [exact L1|]. split; [exact CM|exact FC]. }
    split; [|split; [|split; [exact O|exact CC]]].
    - intros k Lk2. destruct k as [|[|[|k]]]; [| | |lia]; cbn [H3f]; split; assumption.
    - split; [exact SI2|]. split; [exact XB2|]. split; [exact EX|].
      apply (commit_integrity _ _ _ _ A B2 s (ca2 S) (cw2 cv3 (ab hj a)) _ _ (fun c b => exists w, b = cv3 w /\ P3 w /\ R3 c (view3 w))
               _ EO WA SF).
      + intros p0 j b Ow Eb. unfold cw2 in Eb. destruct (nth_error (s_fwd _ _ _ (ab hj a)) j) as [w|] eqn:Ew; [|discriminate Eb].
        injection Eb as <-. destruct (h1_read_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3 p0 j w Ow Ew) as (c & Ec & Rc & Pw).
        exists c. split; [exact Ec|]. exists w. auto.
      + exact (chain_conforms Dec2 hostv fwd cv3 view3 R3 P3 P2 P3s HF HR3).
  Qed.
End H2A.

Section H3A.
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
  Local Abbreviation ARunH := (ARunH g3 (g3init t0) Stp3 gs2 fwd wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation cm X := (t_cm (j_h3 (g_s X))).

  Lemma h3_ws x x' : Stp3 x x' -> exists d, gw x' = gw x ++ d.
  Proof.
    intros St. unfold gw. destruct St as [Z t' nw ev L _|Z e s2' _ _]; cbn; [|exists []; rewrite app_nil_r; reflexivity].
    destruct L as [|t1 t' nw Hs _]; cbn; [exists []; rewrite app_nil_r; reflexivity|].
    destruct Hs; cbn; first [exists []; rewrite app_nil_r; reflexivity|eexists; reflexivity].
  Qed.

  Lemma h3_nmono x x' : Stp3 x x' -> ncm3 x <= ncm3 x'.
  Proof.
    intros St. destruct (h3_fstep lim early reject mp qpf sget promised hostv buffering part wb mr2 x x' St) as [(_ & L)|(E & _)]; lia.
  Qed.

  Lemma h3_bd a hs : ARunH a hs -> rt_ok (gw (ax g3 a)) -> Bd g3 gs2 ncm3 hs a.
  Proof.
    intros H Rt Y IY. pose proof (arunh_fin _ _ _ _ _ _ _ _ a hs H Y IY) as IF.
    destruct (es_front_proj _ _ _ _ _ _ _ _ ncm3 (fun _ => 0) a hs H) as (Rf & _).
    destruct (hist_prefix (g3init t0) Stp3 gw h3_ws (ax g3 a) (fhist g3 hs) Rf (ax g3 Y) IF) as (RZ & d & Ed).
    apply reachh_iff in RZ as (hz & HZ).
    pose proof (h3_front _ _ _ _ _ _ _ _ _ _ _ _ t0 _ _ HZ) as HRZ.
    assert (RtZ : rt_ok (gw (ax g3 Y))) by (unfold rt_ok in *; rewrite Ed in Rt; apply Forall_app in Rt; tauto).
    destruct (h3_chain_safe _ _ _ _ _ _ _ _ _ _ _ _ t0 Hhost Hpart Hf2 Hs2 _ HRZ RtZ) as (_ & P).
    destruct (g3_front_facts _ _ _ _ _ _ _ _ _ _ _ _ _ (ax g3 Y) HRZ) as (_ & EmZ & FlZ).
    pose proof (prefix_by_length _ _ _ P) as Lg. rewrite length_map in Lg.
    pose proof (Forall2_length FlZ) as L1. apply (f_equal (@length _)) in EmZ. rewrite length_map in EmZ.
    unfold ncm3, gs2. unfold gw, glog in *. lia.
  Qed.

  (** ES18 for HTTP/3 -> HTTP/1.1 -> HTTP/1.1. *)
  Theorem es_h3_async a hs : ARunH a hs -> rt_ok (gw (ax g3 a)) ->
    let X := ax g3 a in let hx := fhist g3 hs in let t3 := rev (bhist g3 hs) in
    let o := fun c => nth c (cm X) 0 in
    let tr := gtrace g3 gs2 ncm3 o hs a in
    ReachH _ (g3init t0) Stp3 X hx /\ local 0 tr = ctrace g3 ncm3 (ngot g3 gs2) hx X /\
    Exec byte qwrite request wb3 P3 mr3 (ab g3 a :: t3) /\ filter isB (local 1 tr) = h2trace (bhist g3 hs) (ab g3 a) /\
    AsyncIntegrity g3 gs2 fwd ncm3 o hs a /\
    (exists t1, Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 X :: t1)) /\
    forall t1, Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 X :: t1) ->
      let A := h3A X in let B1 := h3B wb me X t1 in let B2 := hop2 wb3 me3 (ab g3 a) t3 in
      let s0 := srcw (gw X) in let s1 := srcw (s_fwd _ _ _ (ab g3 a)) in let own := idown (length (got (gs2 X))) in
      ChainIntegrityFull A B1 B2 s0 s1 own (ca3 X) (nth_error (got (ab g3 a))) (EConf (Dec3 reject) (chain_spec hostv P2 P3s)) tr /\
      ~ ChainSmuggling (H3f A B1 B2) 2.
  Proof.
    intros H Rt X hx t3 o tr.
    pose proof (arunh_arun _ _ _ _ _ _ _ _ _ _ H) as Hr.
    destruct (es_front_proj _ _ _ _ _ _ _ _ ncm3 o a hs H) as (Hx & E0).
    destruct (es_back_proj _ _ _ _ _ _ _ _ ncm3 o a hs H) as (X3 & E1).
    pose proof (h3_bd a hs H Rt) as Bda.
    pose proof (es_async_integrity _ _ _ _ fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 (g3_x0 t0) ncm3 eq_refl h3_nmono o a hs H Bda) as AI.
    pose proof (h3_front _ _ _ _ _ _ _ _ _ _ _ _ t0 _ _ Hx) as HR.
    split; [exact Hx|]. split; [exact E0|]. split; [exact X3|]. split; [exact E1|]. split; [exact AI|].
    split; [exact (h3_exec_of_run _ _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 t0 _ hx Hx Rt)|].
    intros t1 X1 A B1 B2 s0 s1 own.
    destruct (h3_h1_translation _ _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne X hx t1 Hx Rt X1)
      as (SA & _ & TS0 & TI0 & _ & _ & _ & _ & SF0 & _).
    destruct (h3_writer_exclusive lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne
                X hx t1 Hx Rt X1) as (XA & _).
    destruct (es_seg _ _ _ _ wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3
                qw_full cv3 a _ t1 t3 Hr X1 X3) as (TS1 & TI1 & SI2 & XB2 & MS & SF1).
    destruct (h1_bridge wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ _ X1) as (BS & OwnI & LR1 & _).
    pose proof (h1_owner wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ _ X1) as OF.
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as ((_ & _ & WA) & OwnI3 & LR3 & _).
    destruct (g3_front_facts _ _ _ _ _ _ _ _ _ _ _ _ _ X HR) as (Ef & Em & Fl).
    assert (MS' : forall p j b, Own B1 p j -> cb3 X j = Some b -> exists b', cr1 g3 gs2 X p = Some b' /\ MidR qw_full_ws req_sim qw_ok_ws_rt qw_full b b').
    { intros p0 j b O E. apply (MS p0 j b O). unfold cw1a. fold X. rewrite Ef. exact E. }
    pose proof (es_life0 _ _ _ _ fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 (g3_x0 t0) ncm3 eq_refl h3_nmono o a hs H Bda) as L0.
    pose proof (es_life1 _ _ _ _ fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 (g3_x0 t0) ncm3 eq_refl h3_nmono o a hs H Bda) as L1.
    pose proof (es_commit_once _ _ _ _ fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 (g3_x0 t0) ncm3 eq_refl h3_nmono o a hs H Bda) as O.
    destruct (es_shapes _ _ _ _ fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 (g3_x0 t0) ncm3 eq_refl h3_nmono o a hs H Bda)
      as (C0 & C1 & C2 & Ck & Sg).
    destruct (es_cover _ _ _ _ fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 (g3_x0 t0) ncm3 eq_refl h3_nmono o a hs H Bda)
      as (Cv0 & Cv1 & _ & Cv2).
    fold tr in L0, L1, O, C0, C1, C2, Ck, Sg, Cv0, Cv1, Cv2. cbn [lv] in C0, C1, C2, Sg, Cv0, Cv1, Cv2. fold X in C0, C1, Sg, Cv0, Cv1.
    assert (Lwc : length (gw X) = length (cm X)).
    { pose proof (Forall2_length Fl) as Lf. apply (f_equal (@length _)) in Em. rewrite length_map in Em. unfold glog in *. lia. }
    destruct (h3_joint _ _ _ _ _ _ _ _ _ _ _ _ t0 X hx Hx) as (KT & _).
    destruct (j3t_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KT) as (_ & _ & Ll & _).
    assert (Ll' : length (g_lt X) = length (cm X)).
    { rewrite Ll. apply (f_equal (@length _)) in Em. rewrite length_map in Em. unfold glog in Em. exact Em. }
    assert (LA : length (hr A) = length (cm X)) by (unfold A, h3A, h3_r; cbn [hr]; rewrite length_map, length_combine; lia).
    unfold ncm3 in *.
    assert (GC : GlobalCoherence (H3f A B1 B2) (src3 s0 s1) tr).
    { split.
      - intros t k p0 j E. pose proof (Ck t k p0 j E) as Lk2. destruct k as [|[|[|k]]]; [| | |lia]; cbn [H3f].
        + destruct (C0 t p0 j E) as (Lp & ->). destruct (nth_error_combine_l (cm X) (g_lt X) p0 0 Ll' Lp) as (y & Ey).
          exact (h3A_own X p0 _ y SA Ey).
        + destruct (C1 t p0 j E) as (Lp & ->). apply OwnI. auto.
        + destruct (C2 t p0 j E) as (Lp & ->). apply OwnI3. auto.
      - intros t k j i E. destruct (Sg t k j i E) as (-> & [(-> & Lj)|(-> & Lj)]); cbn [src3]; unfold s0, s1, srcw.
        + destruct (Nat.ltb_spec j (length (gw X))); [reflexivity|lia].
        + destruct (Nat.ltb_spec j (length (s_fwd _ _ _ (ab g3 a)))); [reflexivity|lia]. }
    assert (CC : CommitCover (H3f A B1 B2) tr 1).
    { intros k p0 Lk2 Lp. destruct k as [|[|[|k]]]; [| | |lia].
      - change (p0 < length (hr A)) in Lp. rewrite LA in Lp. destruct (Cv0 p0 Lp) as (t & E). eauto.
      - change (p0 < length (hr (h1hop byte qwrite request wb me (gs2 X :: t1) (gs2 X)))) in Lp. rewrite LR1 in Lp.
        destruct (Cv1 p0 Lp) as (t & E). eauto.
      - change (p0 < length (hr (h1hop byte qwrite request wb3 me3 (ab g3 a :: rev (bhist g3 hs)) (ab g3 a)))) in Lp. rewrite LR3 in Lp.
        destruct (Cv2 p0 Lp) as (t & E). eauto. }
    pose proof (three_hop A B1 B2 s0 s1 own (ca3 X) (cr1 g3 gs2 X) (cb3 X) (cw2 cv3 (ab g3 a)) (Rel3 reject hostv) (RelF fwd cv3)
                  (MidR qw_full_ws req_sim qw_ok_ws_rt qw_full) tr TS0 TI0 TS1 TI1 BS OF SA SI2 XB2 SF0 SF1 MS' L0 L1 GC O CC) as E.
    set (s := srcN (src3 s0 s1) (fun _ => own) 1). unfold E2E3 in E. cbv zeta in E. destruct E as (EO & EX & SF & CM & FC).
    destruct BS as (SI1 & XB1 & _).
    assert (CI : ChainIntegrity3 A B1 B2 s (ca3 X) (nth_error (got (ab g3 a))) (EConf (Dec3 reject) (chain_spec hostv P2 P3s)) tr).
    2:{ split; [split; [exact CI|]|exact (proj2 (ci3_no_smuggling _ _ _ _ _ _ _ _ CI))].
        split; [exact GC|]. split; [exact L0|]. split; [exact L1|]. split; [exact CM|exact FC]. }
    split; [|split; [|split; [exact O|exact CC]]].
    - intros k Lk2. destruct k as [|[|[|k]]]; [| | |lia]; cbn [H3f]; split; assumption.
    - split; [exact SI2|]. split; [exact XB2|]. split; [exact EX|].
      apply (commit_integrity _ _ _ _ A B2 s (ca3 X) (cw2 cv3 (ab g3 a)) _ _ (fun c b => exists w, b = cv3 w /\ P3 w /\ R3 c (view3 w))
               _ EO WA SF).
      + intros p0 j b Ow Eb. unfold cw2 in Eb. destruct (nth_error (s_fwd _ _ _ (ab g3 a)) j) as [w|] eqn:Ew; [|discriminate Eb].
        injection Eb as <-. destruct (h1_read_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3 p0 j w Ow Ew) as (c & Ec & Rc & Pw).
        exists c. split; [exact Ec|]. exists w. auto.
      + exact (chain_conforms (Dec3 reject) hostv fwd cv3 view3 R3 P3 P2 P3s HF HR3).
  Qed.
End H3A.
