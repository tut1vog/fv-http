(** * ES30 (file ESWitness3): nonvacuous instances of the extended model

    [es_witness3]: one extended run ([ESAbort.XRunH]) on the counter front
    of [ESWitness] ([s1w], nginx's forwarding [fww], the RFC back end on
    hop 2), with three committed requests [r1; r2; r1]. Request 0 is
    written whole, request 1 is aborted after one byte (a partial write,
    not "no write": the wire holds that byte and it is delivered), then
    the back end stops reading with nothing consumed. At that point
    ([a_ab]) request 2 is still in the queue: unprocessed, with no
    terminal event. One cancel step later ([a]) it is cancelled, and each
    of the three requests has exactly the terminal event of its kind:
    [GFin], [GAbort], [GCancel]. The trace at [a_ab] is a prefix of the
    trace at [a].

    [es_h2_xnonvacuous], [es_h3_xnonvacuous]: the premises of
    [ESAbortChain.es_h2_xboundary] / [es_h3_xboundary] hold on an
    extended run over the real nginx H2 / H3 front of SD140 (the run of
    [ESPrefix.es_h2_interleaved] / [es_h3_interleaved]), extended by an
    abort of the queued request after one byte: the boundary theorem of
    ES28 holds on a closed state with a partial write, and so does the
    lifecycle integrity of ES29.
    Model witnesses only; nothing is run against an implementation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SpFull
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDMsg SDH1 SDGeneric SDGenericH1 SDGenericH2 SDGenericH2T
  SDGenericH3 SDObsJoint SDObsInst SDObsH23 SDTrans SDTransChain SDTransH23 SDTransRun SDTransMulti SDTransStrong
  SDTransJoint SDTransJointH SDSemPolicy SDSemJoint SDAudit SDConsolidate SDChainInt SDCore SDCoreJoint H2Run H3Run
  JointRun ESAsync ESSim ESWitness ESSeg ESCore ESTrace ESChainAsync ESPrefix ESAbort ESAbortTrace ESAbortChain.
From FvHttp Require ReqFwdSp H2State Hpack H3Msg Qpack QpackH3 H2Msg SDSpec.
Import ListNotations.

Local Abbreviation wbs := ReqFwdSp.qw_bytes_sp.
Local Abbreviation mrs := (spec_full_mr strict).
Local Abbreviation ini := (CompTrace.init byte qwrite request).
Local Abbreviation XRunW G := (XRunH nat 0 stpw (s1w G) fww wbs qw_ok mrs).
Local Abbreviation XRHSw G := (XRHS nat 0 stpw (s1w G) fww wbs qw_ok mrs).
Local Abbreviation ncmw := (fun n : nat => n).
Local Abbreviation ow := (fun c : nat => c).
Local Abbreviation HasW G := (HasX nat (s1w G) ncmw ow).
Local Abbreviation StepS := (CompTrace.Step byte qwrite request wbs qw_ok mrs).

(** Every write of the model has at least two bytes (the two SPs of the request line). *)
Lemma wbs_len2 w : 2 <= length (wbs w).
Proof.
  unfold ReqFwdSp.qw_bytes_sp, ReqFwdSp.qser_sp. rewrite length_app. cbn [length]. rewrite length_app. cbn [length]. lia.
Qed.

Lemma first1_ne w : firstn 1 (wbs w) <> [].
Proof. pose proof (wbs_len2 w) as L. destruct (wbs w); cbn in *; [lia|discriminate]. Qed.

Lemma xbd_w G hs a : XBd nat (s1w G) ncmw hs a.
Proof. intros Y _. cbn. rewrite length_firstn. lia. Qed.

Lemma nmono_w3 x x' : stpw x x' -> x <= x'.
Proof. unfold stpw. lia. Qed.

Local Abbreviation XIw G hs a H :=
  (es_x_integrity nat 0 stpw (s1w G) fww wbs _ _ qw_ok mrs (spec_full_tr_sp strict) (spec_full_stable strict)
     eq_refl ncmw eq_refl nmono_w3 ow a hs H (xbd_w G hs a)).

Theorem es_witness3 : exists r1 r2 sc (hs_ab hs : list (xst nat * list (obs nat))),
  let G := [r1; r2; r1] in
  let a_ab := XS nat 3 [r1] 3 sc (Some r2) [] in let a := XS nat 3 [] 3 sc (Some r2) [r1] in
  (* closed: one whole write, one partial write, one request still queued *)
  XRunW G a_ab hs_ab /\
  wire _ _ _ wbs sc = wbs (fww r1) ++ firstn 1 (wbs (fww r2)) /\ firstn 1 (wbs (fww r2)) <> [] /\
  1 < length (wbs (fww r2)) /\
  s_fclosed _ _ _ sc = true /\ s_bclosed _ _ _ sc = true /\
  s_dlv _ _ _ sc = length (wire _ _ _ wbs sc) /\ s_got _ _ _ sc = [] /\
  XIntegrity nat (s1w G) ncmw ow hs_ab a_ab /\
  HasW G a_ab hs_ab (GFin 2 0) /\ HasW G a_ab hs_ab (GAbort 2 1) /\
  HasW G a_ab hs_ab (GCommit 1 2 2) /\ (forall g, Terminal 2 g -> ~ HasW G a_ab hs_ab g) /\
  (* one cancel step later: every request has its terminal event *)
  XRunW G a hs /\ (exists ext, hs = hs_ab ++ ext) /\ XIntegrity nat (s1w G) ncmw ow hs a /\
  HasW G a hs (GFin 2 0) /\ HasW G a hs (GAbort 2 1) /\ HasW G a hs (GCancel 1 2) /\
  ~ HasW G a hs (GFin 2 1) /\ ~ HasW G a hs (GCancel 1 1) /\ ~ HasW G a hs (GAbort 2 0) /\
  (exists R, xtrace nat (s1w G) ncmw ow hs a = xtrace nat (s1w G) ncmw ow hs_ab a_ab ++ R).
Proof.
  destruct h2_joint_run as (S & s3 & _ & _ & Ok & _ & L1 & _ & _).
  pose proof (part_ok part_h2 (fun _ => eq_refl)) as Hp.
  destruct (s_got _ _ _ (h_s2 S)) as [|r1 [|r2 [|r3 l]]] eqn:EG; cbn in L1; try discriminate L1. clear L1.
  cbn [forallb] in Ok. apply andb_true_iff in Ok as [O1 Ok]. apply andb_true_iff in Ok as [O2 _].
  pose proof (ChainTrace.fwd_of_ok _ true _ _ Hp O1) as Q1. pose proof (ChainTrace.fwd_of_ok _ true _ _ Hp O2) as Q2.
  fold fww in Q1, Q2. set (G := [r1; r2; r1]).
  set (sa := CompTrace.St byte qwrite request [fww r1] [] false 0 [] 0 false).
  set (sb := CompTrace.St byte qwrite request [fww r1] (firstn 1 (wbs (fww r2))) true 0 [] 0 false).
  set (dW := length (wire _ _ _ wbs sb)).
  set (sd := CompTrace.St byte qwrite request [fww r1] (firstn 1 (wbs (fww r2))) true dW [] 0 false).
  set (sc := CompTrace.St byte qwrite request [fww r1] (firstn 1 (wbs (fww r2))) true dW [] 0 true).
  assert (L2 : 1 < length (wbs (fww r2))) by (pose proof (wbs_len2 (fww r2)); lia).
  assert (Wa : StepS ini (EWrite qwrite (fww r1)) sa) by (apply (SWrite _ _ _ _ _ _ ini); [exact Q1|reflexivity]).
  assert (Ab : StepS sa (EAbort qwrite (fww r2) 1) sb) by (apply (SAbort _ _ _ _ _ _ sa); [exact Q2|reflexivity|exact L2]).
  assert (Dd : StepS sb (EDeliver qwrite dW) sd) by (apply (SDeliver _ _ _ _ _ _ sb); [apply Nat.le_0_l|apply le_n]).
  assert (Bc : StepS sd (EBClose qwrite) sc) by (apply (SBClose _ _ _ _ _ _ sd)).
  pose proof (XRHSw G _ _ _ _ (XRH0 _ _ _ _ _ _ _ _) (XC nat stpw (s1w G) fww wbs qw_ok mrs 0 1 [] 0 ini None [] r1 eq_refl eq_refl)) as C1.
  pose proof (XRHSw G _ _ _ _ C1 (XC nat stpw (s1w G) fww wbs qw_ok mrs 1 2 [] 0 ini None [] r2 eq_refl eq_refl)) as C2.
  pose proof (XRHSw G _ _ _ _ C2 (XC nat stpw (s1w G) fww wbs qw_ok mrs 2 3 [] 0 ini None [] r1 eq_refl eq_refl)) as C3.
  pose proof (XRHSw G _ _ _ _ C3 (XE nat stpw (s1w G) fww wbs qw_ok mrs 3 [] 0 ini None [] r1 eq_refl)) as E1.
  pose proof (XRHSw G _ _ _ _ E1 (XE nat stpw (s1w G) fww wbs qw_ok mrs 3 [r1] 1 ini None [] r2 eq_refl)) as E2.
  pose proof (XRHSw G _ _ _ _ E2 (XE nat stpw (s1w G) fww wbs qw_ok mrs 3 [r1; r2] 2 ini None [] r1 eq_refl)) as E3.
  cbn [app] in E3.
  pose proof (XRHSw G _ _ _ _ E3 (XD nat stpw (s1w G) fww wbs qw_ok mrs 3 r1 [r2; r1] 3 ini sa None [] Wa)) as D1.
  pose proof (XRHSw G _ _ _ _ D1 (XA nat stpw (s1w G) fww wbs qw_ok mrs 3 r2 [r1] 3 sa sb 1 [] Ab)) as A1.
  pose proof (XRHSw G _ _ _ _ A1 (XB nat stpw (s1w G) fww wbs qw_ok mrs 3 [r1] 3 sb sd (Some r2) [] (EDeliver qwrite dW) I Dd)) as B1.
  pose proof (XRHSw G _ _ _ _ B1 (XB nat stpw (s1w G) fww wbs qw_ok mrs 3 [r1] 3 sd sc (Some r2) [] (EBClose qwrite) I Bc)) as B2.
  match type of B2 with XRunH _ _ _ _ _ _ _ _ _ ?h => set (hs_ab := h) in B2 end.
  pose proof (XRHSw G _ _ _ _ B2 (XK nat stpw (s1w G) fww wbs qw_ok mrs 3 r1 [] 3 sc (Some r2) [] eq_refl)) as K1.
  cbn [app] in K1.
  match type of K1 with XRunH _ _ _ _ _ _ _ _ _ ?h => set (hs := h) in K1 end.
  pose proof (XIw G _ _ B2) as I0. pose proof (XIw G _ _ K1) as I1.
  destruct I0 as (_ & _ & _ & _ & T0 & _ & P0). destruct I1 as (_ & _ & _ & _ & T1 & _ & _).
  exists r1, r2, sc, hs_ab, hs. cbn zeta.
  split; [exact B2|].
  split; [unfold wire, CompRefine.carrier, sc; cbn [s_fwd s_tail flat_map]; rewrite ?app_nil_r; reflexivity|].
  split; [apply first1_ne|]. split; [exact L2|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [exact (XIw G _ _ B2)|].
  split; [apply (proj1 (T0 0)); cbn; lia|].
  split; [apply (proj1 (proj2 (T0 1))); cbn; split; [discriminate|reflexivity]|].
  split; [apply (proj1 (P0 2 ltac:(cbn; lia)))|]. split; [exact (proj2 (P0 2 ltac:(cbn; lia)))|].
  split; [exact K1|]. split; [eexists; reflexivity|]. split; [exact (XIw G _ _ K1)|].
  split; [apply (proj1 (T1 0)); cbn; lia|].
  split; [apply (proj1 (proj2 (T1 1))); cbn; split; [discriminate|reflexivity]|].
  split; [apply (proj2 (proj2 (T1 2))); cbn; lia|].
  split; [intros Hx; apply (proj1 (T1 1)) in Hx; cbn in Hx; lia|].
  split; [intros Hx; apply (proj2 (proj2 (T1 1))) in Hx; cbn in Hx; lia|].
  split; [intros Hx; apply (proj1 (proj2 (T1 0))) in Hx; cbn in Hx; lia|].
  exact (proj2 (es_xtrace_prefix nat 0 stpw (s1w G) fww wbs _ _ qw_ok mrs (spec_full_tr_sp strict) (spec_full_stable strict)
                  eq_refl ncmw eq_refl nmono_w3 ow _ hs_ab _ [] [] K1 (xbd_w G _ _))).
Qed.

(** The premises of [ESAbortChain.es_h2_xboundary] on the H2 front of SD140, after an abort after one byte. *)
Theorem es_h2_xnonvacuous :
  let fw := ChainTrace.fwd_of hostv_h2 true part_h2 in
  let Stp := HStep H2State.p_lenient H2State.RServer 100 false hostv_h2 true part_h2 Hpack.p_std ch_ex wbs mrs in
  exists a hs r, XRunH hj (hinit Hpack.p_std) Stp h_s2 fw wbs qw_ok mrs a hs /\ rt_ok (h_ws (xx hj a)) /\
    xa hj a = Some r /\ s_fclosed _ _ _ (xb hj a) = true /\ length (s_fwd _ _ _ (xb hj a)) = 1 /\
    s_tail _ _ _ (xb hj a) = firstn 1 (wbs (fw r)) /\ firstn 1 (wbs (fw r)) <> [] /\
    XIntegrity hj h_s2 ncm2 (fun c => nth c (h_cm (xx hj a)) 0) hs a /\
    HasX hj h_s2 ncm2 (fun c => nth c (h_cm (xx hj a)) 0) a hs (GFin 2 0) /\
    HasX hj h_s2 ncm2 (fun c => nth c (h_cm (xx hj a)) 0) a hs (GAbort 2 1) /\
    let S := xx hj a in let hx := xfhist hj hs in let t3 := rev (xbhist hj hs) in
    exists t1, Exec byte qwrite request wbs qw_ok_ws_rt mrs (h_s2 S :: t1) /\
      let A := h2A Hpack.p_std S (ghost _ (hinit Hpack.p_std) hl _ hk hx S) in
      let B1 := h2B wbs me_sp S t1 in let B2 := hop2 wbs me_sp (xb hj a) t3 in
      ChainBoundary (H3f A B1 B2) 2 /\ ~ ChainSmuggling (H3f A B1 B2) 2.
Proof.
  intros fw Stp. destruct h2_joint_run as (S & s3 & HS & Rt & Ok & _ & L1 & _ & _).
  pose proof (part_ok part_h2 (fun _ => eq_refl)) as Hp.
  pose proof (run_d_reach S HS) as HR. apply h2_joint_iff in HR as (hx0 & Hx0).
  destruct (front_arunh hj (hinit Hpack.p_std) Stp h_s2 fw wbs qw_ok mrs
              (h2_fgot _ _ _ _ _ _ _ _ _ wbs mrs) S hx0 Hx0) as (hs & H0).
  destruct (s_got _ _ _ (h_s2 S)) as [|r1 [|r2 [|r3 l]]] eqn:EG; cbn in L1; try discriminate L1.
  cbn [forallb] in Ok. apply andb_true_iff in Ok as [O1 Ok]. apply andb_true_iff in Ok as [O2 _].
  pose proof (ChainTrace.fwd_of_ok _ true _ _ Hp O1) as Q1. pose proof (ChainTrace.fwd_of_ok _ true _ _ Hp O2) as Q2.
  fold fw in Q1, Q2.
  set (sa := CompTrace.St byte qwrite request [fw r1] [] false 0 [] 0 false).
  set (sb := CompTrace.St byte qwrite request [fw r1] (firstn 1 (wbs (fw r2))) true 0 [] 0 false).
  assert (L2 : 1 < length (wbs (fw r2))) by (pose proof (wbs_len2 (fw r2)); lia).
  assert (Wa : StepS ini (EWrite qwrite (fw r1)) sa) by (apply (SWrite _ _ _ _ _ _ ini); [exact Q1|reflexivity]).
  assert (Ab : StepS sa (EAbort qwrite (fw r2) 1) sb) by (apply (SAbort _ _ _ _ _ _ sa); [exact Q2|reflexivity|exact L2]).
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H0 (AE hj Stp h_s2 fw _ _ _ S [] 0 ini r1 ltac:(rewrite EG; reflexivity))) as H1.
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H1 (AE hj Stp h_s2 fw _ _ _ S [r1] 1 ini r2 ltac:(rewrite EG; reflexivity))) as H2.
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H2 (AD hj Stp h_s2 fw _ _ _ S r1 [r2] 2 ini sa Wa)) as H3.
  pose proof (es_x_embed hj (hinit Hpack.p_std) Stp h_s2 fw wbs qw_ok mrs _ _ H3) as X3.
  pose proof (XRHS _ _ _ _ _ _ _ _ _ (XS hj S [] 2 sb (Some r2) []) _ _ X3 (XA hj Stp h_s2 fw wbs qw_ok mrs S r2 [] 2 sa sb 1 [] Ab)) as X4.
  match type of X4 with XRunH _ _ _ _ _ _ _ _ _ ?h => set (hx := h) in X4 end.
  pose proof (es_h2_xintegrity _ _ _ _ _ _ _ _ _ hostv_h2_ok Hp _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict)
                fw _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) _ _ X4 Rt) as XI.
  destruct (es_h2_xboundary _ _ _ _ _ _ _ _ _ hostv_h2_ok Hp _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp
              me_sp_faithful qw_bytes_sp_ne fw _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok
              qw_bytes_sp_ne_ok _ _ X4 Rt) as (_ & _ & (t1 & E1) & All).
  exists (XS hj S [] 2 sb (Some r2) []), hx, r2. cbn [xx xa xb].
  split; [exact X4|]. split; [exact Rt|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [apply first1_ne|]. split; [exact XI|].
  destruct XI as (_ & _ & _ & _ & T & _).
  split; [apply (proj1 (T 0)); cbn; lia|].
  split; [apply (proj1 (proj2 (T 1))); cbn; split; [discriminate|reflexivity]|].
  exists t1. split; [exact E1|]. exact (All t1 E1).
Qed.

(** The same on the H3 front of SD140. *)
Theorem es_h3_xnonvacuous :
  let fw := ChainTrace.fwd_of hostv3 true part3 in
  let Stp3 := J3TS 100 false reject3 H3Msg.p_h3 Qpack.q_impatient sget3 1 hostv3 true part3 wbs mrs in
  exists a hs r, XRunH g3 (g3init QpackH3.ex_t0) Stp3 gs2 fw wbs qw_ok mrs a hs /\ rt_ok (gw (xx g3 a)) /\
    xa g3 a = Some r /\ s_fclosed _ _ _ (xb g3 a) = true /\ length (s_fwd _ _ _ (xb g3 a)) = 1 /\
    s_tail _ _ _ (xb g3 a) = firstn 1 (wbs (fw r)) /\ firstn 1 (wbs (fw r)) <> [] /\
    XIntegrity g3 gs2 ncm3 (fun c => nth c (t_cm (j_h3 (g_s (xx g3 a)))) 0) hs a /\
    HasX g3 gs2 ncm3 (fun c => nth c (t_cm (j_h3 (g_s (xx g3 a)))) 0) a hs (GFin 2 0) /\
    HasX g3 gs2 ncm3 (fun c => nth c (t_cm (j_h3 (g_s (xx g3 a)))) 0) a hs (GAbort 2 1) /\
    let X := xx g3 a in let t3 := rev (xbhist g3 hs) in
    exists t1, Exec byte qwrite request wbs qw_ok_ws_rt mrs (gs2 X :: t1) /\
      let A := h3A X in let B1 := h3B wbs me_sp X t1 in let B2 := hop2 wbs me_sp (xb g3 a) t3 in
      ChainBoundary (H3f A B1 B2) 2 /\ ~ ChainSmuggling (H3f A B1 B2) 2.
Proof.
  intros fw Stp3. destruct h3_joint_run as (S & s3 & HS & Rt & Ok & _ & L1 & _ & _).
  pose proof (part_ok part3 (fun _ => eq_refl)) as Hp.
  pose proof (run3_reach S HS) as HR. apply h3_joint_iff in HR as (Y & hx0 & <- & Hx0).
  destruct (front_arunh g3 (g3init QpackH3.ex_t0) Stp3 gs2 fw wbs qw_ok mrs
              (h3_fgot _ _ _ _ _ _ _ _ _ _ wbs mrs) Y hx0 Hx0) as (hs & H0).
  change (j_s2 (g_s Y)) with (gs2 Y) in *.
  destruct (s_got _ _ _ (gs2 Y)) as [|r1 [|r2 [|r3 l]]] eqn:EG; cbn in L1; try discriminate L1.
  cbn [forallb] in Ok. apply andb_true_iff in Ok as [O1 Ok]. apply andb_true_iff in Ok as [O2 _].
  pose proof (ChainTrace.fwd_of_ok _ true _ _ Hp O1) as Q1. pose proof (ChainTrace.fwd_of_ok _ true _ _ Hp O2) as Q2.
  fold fw in Q1, Q2.
  set (sa := CompTrace.St byte qwrite request [fw r1] [] false 0 [] 0 false).
  set (sb := CompTrace.St byte qwrite request [fw r1] (firstn 1 (wbs (fw r2))) true 0 [] 0 false).
  assert (L2 : 1 < length (wbs (fw r2))) by (pose proof (wbs_len2 (fw r2)); lia).
  assert (Wa : StepS ini (EWrite qwrite (fw r1)) sa) by (apply (SWrite _ _ _ _ _ _ ini); [exact Q1|reflexivity]).
  assert (Ab : StepS sa (EAbort qwrite (fw r2) 1) sb) by (apply (SAbort _ _ _ _ _ _ sa); [exact Q2|reflexivity|exact L2]).
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H0 (AE g3 Stp3 gs2 fw _ _ _ Y [] 0 ini r1 ltac:(rewrite EG; reflexivity))) as H1.
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H1 (AE g3 Stp3 gs2 fw _ _ _ Y [r1] 1 ini r2 ltac:(rewrite EG; reflexivity))) as H2.
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H2 (AD g3 Stp3 gs2 fw _ _ _ Y r1 [r2] 2 ini sa Wa)) as H3.
  pose proof (es_x_embed g3 (g3init QpackH3.ex_t0) Stp3 gs2 fw wbs qw_ok mrs _ _ H3) as X3.
  pose proof (XRHS _ _ _ _ _ _ _ _ _ (XS g3 Y [] 2 sb (Some r2) []) _ _ X3 (XA g3 Stp3 gs2 fw wbs qw_ok mrs Y r2 [] 2 sa sb 1 [] Ab)) as X4.
  match type of X4 with XRunH _ _ _ _ _ _ _ _ _ ?h => set (hx := h) in X4 end.
  pose proof (es_h3_xintegrity _ _ _ _ _ _ _ _ _ _ hostv3_ok Hp _ _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict)
                fw _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) _ _ X4 Rt) as XI.
  destruct (es_h3_xboundary _ _ _ _ _ _ _ _ _ _ hostv3_ok Hp _ _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp
              me_sp_faithful qw_bytes_sp_ne fw _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok
              qw_bytes_sp_ne_ok _ _ X4 Rt) as (_ & _ & (t1 & E1) & All).
  exists (XS g3 Y [] 2 sb (Some r2) []), hx, r2. cbn [xx xa xb].
  split; [exact X4|]. split; [exact Rt|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [apply first1_ne|]. split; [exact XI|].
  destruct XI as (_ & _ & _ & _ & T & _).
  split; [apply (proj1 (T 0)); cbn; lia|].
  split; [apply (proj1 (proj2 (T 1))); cbn; split; [discriminate|reflexivity]|].
  exists t1. split; [exact E1|]. exact (All t1 E1).
Qed.
