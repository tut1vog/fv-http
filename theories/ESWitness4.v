(** * ES40 (file ESWitness4): nonvacuous instances of closed executions

    [es_witness4]: one run with clean close ([ESClose.YRunH]) on the
    counter front of [ESWitness] ([s1w], nginx's forwarding [fww], the
    RFC back end on hop 2), with three committed requests [r1; r2; r1].
    - [y_w]: both first requests written, only the first delivered:
      request 0 is [SDelivered], request 1 [SWritten] (written, not
      delivered), request 2 [SUnenq];
    - [y_r]: everything delivered, the back end has read one request:
      request 0 is [SCommitted], request 1 [SDelivered] (delivered, not
      consumed);
    - [y_end]: the back end closes its read side ([EBClose]) with
      request 1 still unconsumed, then the front closes its write side
      cleanly with an empty queue ([YZ]), then the third request is
      enqueued and cancelled ([YK]).  At the end: request 0
      [SCommitted], request 1 [SDelivered], request 2 [SCancelled]; no
      request is aborted (none invented by the close); the connection
      trace is exactly [CRClose; CWClean].
    Each intermediate run is a prefix of the final one.

    [es_witness4_abort]: the run of [ESWitness3] (a partial write then
    abort, read close, cancel) embedded into [YRunH]: request 0
    [SDelivered], request 1 [SAborted 1] (one byte on the wire),
    request 2 [SCancelled]; the connection trace is
    [CWAbort 1; CRClose].

    [es_h2_ynonvacuous], [es_h3_ynonvacuous]: the premises of
    [ESCloseChain.es_h2_yfull] / [es_h3_yfull] ([YRunH] and [rt_ok]) on
    two closed states of the real nginx H2 / H3 front of SD140: a clean
    close after both requests were written, and an abort after one byte;
    and ES28 ([ChainBoundary], [~ ChainSmuggling]) on both.
    Model witnesses only; nothing is run against an implementation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SpFull
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDMsg SDH1 SDGeneric SDGenericH1 SDGenericH2 SDGenericH2T
  SDGenericH3 SDObsJoint SDObsInst SDObsH23 SDTrans SDTransChain SDTransH23 SDTransRun SDTransMulti SDTransStrong
  SDTransJoint SDTransJointH SDSemPolicy SDSemJoint SDAudit SDConsolidate SDChainInt SDCore SDCoreJoint H2Run H3Run
  JointRun ESAsync ESSim ESWitness ESSeg ESCore ESTrace ESChainAsync ESPrefix ESAbort ESAbortTrace ESAbortChain
  ESWitness3 ESClose ESCloseTrace ESCloseChain.
From FvHttp Require ReqFwdSp H2State Hpack H3Msg Qpack QpackH3 H2Msg SDSpec.
Import ListNotations.

Local Abbreviation wbs := ReqFwdSp.qw_bytes_sp.
Local Abbreviation mrs := (spec_full_mr strict).
Local Abbreviation ini := (CompTrace.init byte qwrite request).
Local Abbreviation YRunW G := (YRunH nat 0 stpw (s1w G) fww wbs qw_ok mrs).
Local Abbreviation YRHSw G := (YRHS nat 0 stpw (s1w G) fww wbs qw_ok mrs).
Local Abbreviation YNw G := (YN nat stpw (s1w G) fww wbs qw_ok mrs).
Local Abbreviation StepS := (CompTrace.Step byte qwrite request wbs qw_ok mrs).
Local Abbreviation rsw := (rst nat wbs).

Lemma carrier1 w : CompRefine.carrier wbs [w] = wbs w.
Proof. unfold CompRefine.carrier. cbn. apply app_nil_r. Qed.

Lemma carrier2 w1 w2 : length (CompRefine.carrier wbs [w1; w2]) = length (wbs w1) + length (wbs w2).
Proof. unfold CompRefine.carrier. cbn. rewrite app_nil_r, length_app. reflexivity. Qed.

Ltac rs_tac Hd1 Hd2 :=
  unfold rst, rstx, rstp, nres, wcl, bcl;
  cbn [ya xb xa xn xc xq yz s_got s_fwd s_dlv s_tail s_fclosed s_bclosed olist length firstn obool andb orb];
  rewrite ?carrier1, ?carrier2, ?Hd1, ?Hd2; unfold rrest;
  repeat match goal with |- context [?a <? ?b] => destruct (Nat.ltb_spec a b); try lia end;
  repeat match goal with |- context [?a <=? ?b] => destruct (Nat.leb_spec a b); try lia end;
  try discriminate; try reflexivity.

Theorem es_witness4 : exists r1 r2 (y_w y_r y_end : yst nat) hs_w hs_r hs,
  let G := [r1; r2; r1] in
  YRunW G y_w hs_w /\ YRunW G y_r hs_r /\ YRunW G y_end hs /\
  (exists e1, hs_r = hs_w ++ e1) /\ (exists e2, hs = hs_r ++ e2) /\
  (* written, not delivered *)
  rsw y_w 0 = SDelivered /\ rsw y_w 1 = SWritten /\ rsw y_w 2 = SUnenq /\ wcl nat y_w = false /\
  (* delivered, not consumed *)
  rsw y_r 0 = SCommitted /\ rsw y_r 1 = SDelivered /\ rsw y_r 2 = SUnenq /\
  (* read close with a request unconsumed, then clean close, then cancel *)
  rsw y_end 0 = SCommitted /\ rsw y_end 1 = SDelivered /\ rsw y_end 2 = SCancelled /\
  (forall j k, rsw y_end j <> SAborted k) /\ xa nat (ya nat y_end) = None /\
  yz nat y_end = true /\ wcl nat y_end = true /\ bcl nat y_end = true /\
  s_fclosed _ _ _ (xb nat (ya nat y_end)) = false /\
  ctrace nat hs y_end = [CRClose; CWClean].
Proof.
  destruct h2_joint_run as (S & s3 & _ & _ & Ok & _ & L1 & F & _).
  pose proof (part_ok part_h2 (fun _ => eq_refl)) as Hp.
  destruct (s_got _ _ _ (h_s2 S)) as [|r1 [|r2 [|r3 l]]] eqn:EG; cbn in L1; try discriminate L1. clear L1.
  cbn [forallb] in Ok. apply andb_true_iff in Ok as [O1 Ok]. apply andb_true_iff in Ok as [O2 _].
  pose proof (ChainTrace.fwd_of_ok _ true _ _ Hp O1) as Q1. pose proof (ChainTrace.fwd_of_ok _ true _ _ Hp O2) as Q2.
  fold fww in Q1, Q2. fold fww in F. set (G := [r1; r2; r1]).
  set (sa := CompTrace.St byte qwrite request [fww r1] [] false 0 [] 0 false).
  set (d1 := length (wire _ _ _ wbs sa)).
  set (sb := CompTrace.St byte qwrite request [fww r1] [] false d1 [] 0 false).
  set (sc := CompTrace.St byte qwrite request [fww r1; fww r2] [] false d1 [] 0 false).
  set (d2 := length (wire _ _ _ wbs sc)).
  unfold hop2_fin in F. destruct (rd3 (hop2_s1 [r1; r2] fww)) as [s2|] eqn:E1; [|discriminate F].
  assert (Es2 : exists q1 p1, s2 = CompTrace.St byte qwrite request [fww r1; fww r2] [] false d2 [q1] p1 false).
  { unfold rd3 in E1. cbn [hop2_s1 s_bclosed] in E1.
    match type of E1 with context [spec_full_mr strict ?x] => destruct (spec_full_mr strict x) as [q1 rr1 c1| |] end;
      try discriminate E1.
    injection E1 as <-. destruct c1; [discriminate F|]. exists q1. eexists. reflexivity. }
  clear F. destruct Es2 as (q1 & p1 & ->). set (s2 := CompTrace.St byte qwrite request [fww r1; fww r2] [] false d2 [q1] p1 false) in E1.
  set (s2c := CompTrace.St byte qwrite request [fww r1; fww r2] [] false d2 [q1] p1 true).
  assert (L2 : 2 <= length (wbs (fww r2))) by apply wbs_len2.
  assert (Wa : StepS ini (EWrite qwrite (fww r1)) sa) by (apply (SWrite _ _ _ _ _ _ ini); [exact Q1|reflexivity]).
  assert (Db : StepS sa (EDeliver qwrite d1) sb) by (apply (SDeliver _ _ _ _ _ _ sa); [apply Nat.le_0_l|apply le_n]).
  assert (Wc : StepS sb (EWrite qwrite (fww r2)) sc) by (apply (SWrite _ _ _ _ _ _ sb); [exact Q2|reflexivity]).
  assert (Le : d1 <= d2).
  { unfold d1, d2, sa, sc, wire, CompRefine.carrier. cbn [s_fwd s_tail flat_map]. rewrite !app_nil_r, length_app. lia. }
  assert (Dd : StepS sc (EDeliver qwrite d2) (hop2_s1 [r1; r2] fww)) by (apply (SDeliver _ _ _ _ _ _ sc); [exact Le|apply le_n]).
  assert (Rd : StepS (hop2_s1 [r1; r2] fww) (ERead qwrite) s2) by exact (rd3_step _ _ E1).
  assert (Bc : StepS s2 (EBClose qwrite) s2c) by exact (SBClose _ _ _ _ _ _ s2).
  pose proof (YRHSw G _ _ _ _ (YRH0 _ _ _ _ _ _ _ _) (YNw G _ _ _ (XC nat stpw (s1w G) fww wbs qw_ok mrs 0 1 [] 0 ini None [] r1 eq_refl eq_refl))) as C1.
  pose proof (YRHSw G _ _ _ _ C1 (YNw G _ _ _ (XC nat stpw (s1w G) fww wbs qw_ok mrs 1 2 [] 0 ini None [] r2 eq_refl eq_refl))) as C2.
  pose proof (YRHSw G _ _ _ _ C2 (YNw G _ _ _ (XC nat stpw (s1w G) fww wbs qw_ok mrs 2 3 [] 0 ini None [] r1 eq_refl eq_refl))) as C3.
  pose proof (YRHSw G _ _ _ _ C3 (YNw G _ _ _ (XE nat stpw (s1w G) fww wbs qw_ok mrs 3 [] 0 ini None [] r1 eq_refl))) as E1'.
  pose proof (YRHSw G _ _ _ _ E1' (YNw G _ _ _ (XE nat stpw (s1w G) fww wbs qw_ok mrs 3 [r1] 1 ini None [] r2 eq_refl))) as E2.
  cbn [app] in E2.
  pose proof (YRHSw G _ _ _ _ E2 (YNw G _ _ _ (XD nat stpw (s1w G) fww wbs qw_ok mrs 3 r1 [r2] 2 ini sa None [] Wa))) as D1.
  pose proof (YRHSw G _ _ _ _ D1 (YNw G _ _ _ (XB nat stpw (s1w G) fww wbs qw_ok mrs 3 [r2] 2 sa sb None [] (EDeliver qwrite d1) I Db))) as B1.
  pose proof (YRHSw G _ _ _ _ B1 (YNw G _ _ _ (XD nat stpw (s1w G) fww wbs qw_ok mrs 3 r2 [] 2 sb sc None [] Wc))) as D2.
  match type of D2 with YRunH _ _ _ _ _ _ _ _ _ ?h => set (hs_w := h) in D2 end.
  pose proof (YRHSw G _ _ _ _ D2 (YNw G _ _ _ (XB nat stpw (s1w G) fww wbs qw_ok mrs 3 [] 2 sc _ None [] (EDeliver qwrite d2) I Dd))) as B2.
  pose proof (YRHSw G _ _ _ _ B2 (YNw G _ _ _ (XB nat stpw (s1w G) fww wbs qw_ok mrs 3 [] 2 _ s2 None [] (ERead qwrite) I Rd))) as R1.
  match type of R1 with YRunH _ _ _ _ _ _ _ _ _ ?h => set (hs_r := h) in R1 end.
  pose proof (YRHSw G _ _ _ _ R1 (YNw G _ _ _ (XB nat stpw (s1w G) fww wbs qw_ok mrs 3 [] 2 s2 s2c None [] (EBClose qwrite) I Bc))) as B3.
  pose proof (YRHSw G _ _ _ _ B3 (YZ nat stpw (s1w G) fww wbs qw_ok mrs (XS nat 3 [] 2 s2c None []) eq_refl eq_refl eq_refl)) as Z.
  pose proof (YRHSw G _ _ _ _ Z (YC nat stpw (s1w G) fww wbs qw_ok mrs _ _ _ (XE nat stpw (s1w G) fww wbs qw_ok mrs 3 [] 2 s2c None [] r1 eq_refl)
                                    ltac:(intros e [])) ) as E3.
  cbn [app] in E3.
  pose proof (YRHSw G _ _ _ _ E3 (YK nat stpw (s1w G) fww wbs qw_ok mrs 3 r1 [] 3 s2c None [])) as K.
  cbn [app] in K.
  match type of K with YRunH _ _ _ _ _ _ _ _ _ ?h => set (hs := h) in K end.
  exists r1, r2, (YS nat (XS nat 3 [] 2 sc None []) false), (YS nat (XS nat 3 [] 2 s2 None []) false),
    (YS nat (XS nat 3 [] 3 s2c None [r1]) true), hs_w, hs_r, hs. cbn zeta.
  split; [exact D2|]. split; [exact R1|]. split; [exact K|].
  split; [eexists; unfold hs_r; rewrite <- !app_assoc; reflexivity|].
  split; [eexists; unfold hs; rewrite <- !app_assoc; reflexivity|].
  assert (Hd1 : d1 = length (wbs (fww r1))) by (unfold d1, sa, wire; cbn [s_fwd s_tail]; rewrite app_nil_r, carrier1; reflexivity).
  assert (Hd2 : d2 = length (wbs (fww r1)) + length (wbs (fww r2)))
    by (unfold d2, sc, wire; cbn [s_fwd s_tail]; rewrite app_nil_r, carrier2; reflexivity).
  assert (Ct : ctrace nat hs (YS nat (XS nat 3 [] 3 s2c None [r1]) true) = [CRClose; CWClean]) by (unfold hs; cbn; reflexivity).
  unfold sc, s2, s2c. do 10 (split; [rs_tac Hd1 Hd2|]). split; [intros j k; rs_tac Hd1 Hd2|].
  do 5 (split; [reflexivity|]). exact Ct.
Qed.

Theorem es_witness4_abort : exists r1 r2 (y : yst nat) hs,
  let G := [r1; r2; r1] in
  YRunW G y hs /\
  rsw y 0 = SDelivered /\ rsw y 1 = SAborted 1 /\ rsw y 2 = SCancelled /\
  s_got _ _ _ (xb nat (ya nat y)) = [] /\ firstn 1 (wbs (fww r2)) <> [] /\
  s_tail _ _ _ (xb nat (ya nat y)) = firstn 1 (wbs (fww r2)) /\
  yz nat y = false /\ wcl nat y = true /\ bcl nat y = true /\ wev nat y = CWAbort 1 /\
  ctrace nat hs y = [CWAbort 1; CRClose].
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
  pose proof (YRHSw G _ _ _ _ (YRH0 _ _ _ _ _ _ _ _) (YNw G _ _ _ (XC nat stpw (s1w G) fww wbs qw_ok mrs 0 1 [] 0 ini None [] r1 eq_refl eq_refl))) as C1.
  pose proof (YRHSw G _ _ _ _ C1 (YNw G _ _ _ (XC nat stpw (s1w G) fww wbs qw_ok mrs 1 2 [] 0 ini None [] r2 eq_refl eq_refl))) as C2.
  pose proof (YRHSw G _ _ _ _ C2 (YNw G _ _ _ (XC nat stpw (s1w G) fww wbs qw_ok mrs 2 3 [] 0 ini None [] r1 eq_refl eq_refl))) as C3.
  pose proof (YRHSw G _ _ _ _ C3 (YNw G _ _ _ (XE nat stpw (s1w G) fww wbs qw_ok mrs 3 [] 0 ini None [] r1 eq_refl))) as E1.
  pose proof (YRHSw G _ _ _ _ E1 (YNw G _ _ _ (XE nat stpw (s1w G) fww wbs qw_ok mrs 3 [r1] 1 ini None [] r2 eq_refl))) as E2.
  pose proof (YRHSw G _ _ _ _ E2 (YNw G _ _ _ (XE nat stpw (s1w G) fww wbs qw_ok mrs 3 [r1; r2] 2 ini None [] r1 eq_refl))) as E3.
  cbn [app] in E3.
  pose proof (YRHSw G _ _ _ _ E3 (YNw G _ _ _ (XD nat stpw (s1w G) fww wbs qw_ok mrs 3 r1 [r2; r1] 3 ini sa None [] Wa))) as D1.
  pose proof (YRHSw G _ _ _ _ D1 (YNw G _ _ _ (XA nat stpw (s1w G) fww wbs qw_ok mrs 3 r2 [r1] 3 sa sb 1 [] Ab))) as A1.
  pose proof (YRHSw G _ _ _ _ A1 (YNw G _ _ _ (XB nat stpw (s1w G) fww wbs qw_ok mrs 3 [r1] 3 sb sd (Some r2) [] (EDeliver qwrite dW) I Dd))) as B1.
  pose proof (YRHSw G _ _ _ _ B1 (YNw G _ _ _ (XB nat stpw (s1w G) fww wbs qw_ok mrs 3 [r1] 3 sd sc (Some r2) [] (EBClose qwrite) I Bc))) as B2.
  pose proof (YRHSw G _ _ _ _ B2 (YNw G _ _ _ (XK nat stpw (s1w G) fww wbs qw_ok mrs 3 r1 [] 3 sc (Some r2) [] eq_refl))) as K1.
  cbn [app] in K1.
  match type of K1 with YRunH _ _ _ _ _ _ _ _ _ ?h => set (hs := h) in K1 end.
  assert (HdW : dW = length (wbs (fww r1)) + 1).
  { unfold dW, sb, wire. cbn [s_fwd s_tail]. rewrite length_app, carrier1, length_firstn. lia. }
  assert (Ct : ctrace nat hs (YS nat (XS nat 3 [] 3 sc (Some r2) [r1]) false) = [CWAbort 1; CRClose]) by (unfold hs; cbn; reflexivity).
  exists r1, r2, (YS nat (XS nat 3 [] 3 sc (Some r2) [r1]) false), hs. cbn zeta.
  split; [exact K1|]. unfold sc.
  do 3 (split; [rs_tac HdW HdW; try (cbn [Nat.eqb]; destruct (wbs (fww r2)) as [|b0 bs]; cbn in L2 |- *; [lia|reflexivity])|]).
  split; [reflexivity|]. split; [apply first1_ne|]. do 5 (split; [reflexivity|]). exact Ct.
Qed.

(** The premises of [ESCloseChain.es_h2_yfull] on two closed states of the H2 front of SD140. *)
Theorem es_h2_ynonvacuous :
  let fw := ChainTrace.fwd_of hostv_h2 true part_h2 in
  let Stp := HStep H2State.p_lenient H2State.RServer 100 false hostv_h2 true part_h2 Hpack.p_std ch_ex wbs mrs in
  let YR := YRunH hj (hinit Hpack.p_std) Stp h_s2 fw wbs qw_ok mrs in
  exists yc hc yb hb r,
    (* clean close after both requests were written *)
    YR yc hc /\ rt_ok (h_ws (xx hj (ya hj yc))) /\ yz hj yc = true /\ xa hj (ya hj yc) = None /\ xq hj (ya hj yc) = [] /\
    s_fclosed _ _ _ (xb hj (ya hj yc)) = false /\ length (s_fwd _ _ _ (xb hj (ya hj yc))) = 2 /\ wev hj yc = CWClean /\
    (* abort after one byte *)
    YR yb hb /\ rt_ok (h_ws (xx hj (ya hj yb))) /\ yz hj yb = false /\ xa hj (ya hj yb) = Some r /\
    s_tail _ _ _ (xb hj (ya hj yb)) = firstn 1 (wbs (fw r)) /\ firstn 1 (wbs (fw r)) <> [] /\ wev hj yb = CWAbort 1 /\
    (* ES28 on both *)
    forall y hs, (y = yc /\ hs = hc) \/ (y = yb /\ hs = hb) ->
      let S := xx hj (ya hj y) in let hx := xfhist hj (ymap hj hs) in let t3 := rev (xbhist hj (ymap hj hs)) in
      exists t1, Exec byte qwrite request wbs qw_ok_ws_rt mrs (h_s2 S :: t1) /\
        let A := h2A Hpack.p_std S (ghost _ (hinit Hpack.p_std) hl _ hk hx S) in
        let B1 := h2B wbs me_sp S t1 in let B2 := hop2 wbs me_sp (xb hj (ya hj y)) t3 in
        ChainBoundary (H3f A B1 B2) 2 /\ ~ ChainSmuggling (H3f A B1 B2) 2.
Proof.
  intros fw Stp YR. destruct h2_joint_run as (S & s3 & HS & Rt & Ok & _ & L1 & _ & _).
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
  set (sa2 := CompTrace.St byte qwrite request [fw r1; fw r2] [] false 0 [] 0 false).
  assert (L2 : 1 < length (wbs (fw r2))) by (pose proof (wbs_len2 (fw r2)); lia).
  assert (Wa : StepS ini (EWrite qwrite (fw r1)) sa) by (apply (SWrite _ _ _ _ _ _ ini); [exact Q1|reflexivity]).
  assert (Wb : StepS sa (EWrite qwrite (fw r2)) sa2) by (apply (SWrite _ _ _ _ _ _ sa); [exact Q2|reflexivity]).
  assert (Ab : StepS sa (EAbort qwrite (fw r2) 1) sb) by (apply (SAbort _ _ _ _ _ _ sa); [exact Q2|reflexivity|exact L2]).
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H0 (AE hj Stp h_s2 fw _ _ _ S [] 0 ini r1 ltac:(rewrite EG; reflexivity))) as H1.
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H1 (AE hj Stp h_s2 fw _ _ _ S [r1] 1 ini r2 ltac:(rewrite EG; reflexivity))) as H2.
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H2 (AD hj Stp h_s2 fw _ _ _ S r1 [r2] 2 ini sa Wa)) as H3.
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H3 (AD hj Stp h_s2 fw _ _ _ S r2 [] 2 sa sa2 Wb)) as H4.
  (* clean close *)
  pose proof (es_y_embed hj _ _ _ _ _ _ _ _ _ (es_x_embed hj (hinit Hpack.p_std) Stp h_s2 fw wbs qw_ok mrs _ _ H4)) as Y4.
  pose proof (YRHS _ _ _ _ _ _ _ _ _ _ _ _ Y4 (YZ hj Stp h_s2 fw wbs qw_ok mrs (XS hj S [] 2 sa2 None []) eq_refl eq_refl eq_refl)) as Yc.
  match type of Yc with YRunH _ _ _ _ _ _ _ _ _ ?h => set (hc := h) in Yc end.
  (* abort after one byte *)
  pose proof (es_x_embed hj (hinit Hpack.p_std) Stp h_s2 fw wbs qw_ok mrs _ _ H3) as X3.
  pose proof (XRHS _ _ _ _ _ _ _ _ _ (XS hj S [] 2 sb (Some r2) []) _ _ X3 (XA hj Stp h_s2 fw wbs qw_ok mrs S r2 [] 2 sa sb 1 [] Ab)) as X4.
  pose proof (es_y_embed hj _ _ _ _ _ _ _ _ _ X4) as Yb.
  match type of Yb with YRunH _ _ _ _ _ _ _ _ _ ?h => set (hb := h) in Yb end.
  assert (B : forall y hs, YR y hs -> xx hj (ya hj y) = S ->
      let S := xx hj (ya hj y) in let hx := xfhist hj (ymap hj hs) in let t3 := rev (xbhist hj (ymap hj hs)) in
      exists t1, Exec byte qwrite request wbs qw_ok_ws_rt mrs (h_s2 S :: t1) /\
        let A := h2A Hpack.p_std S (ghost _ (hinit Hpack.p_std) hl _ hk hx S) in
        let B1 := h2B wbs me_sp S t1 in let B2 := hop2 wbs me_sp (xb hj (ya hj y)) t3 in
        ChainBoundary (H3f A B1 B2) 2 /\ ~ ChainSmuggling (H3f A B1 B2) 2).
  { intros y hs' Y Ex. assert (Rt' : rt_ok (h_ws (xx hj (ya hj y)))) by (rewrite Ex; exact Rt).
    destruct (es_h2_yboundary _ _ _ _ _ _ _ _ _ hostv_h2_ok Hp _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp
                me_sp_faithful qw_bytes_sp_ne fw _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok
                qw_bytes_sp_ne_ok _ _ Y Rt') as (_ & _ & (t1 & E1) & All).
    exists t1. split; [exact E1|]. exact (All t1 E1). }
  exists (YS hj (XS hj S [] 2 sa2 None []) true), hc, (yl hj (XS hj S [] 2 sb (Some r2) [])), hb, r2. cbn [ya yz xa xq xb xx yl].
  split; [exact Yc|]. split; [exact Rt|]. do 5 (split; [reflexivity|]). split; [reflexivity|].
  split; [exact Yb|]. split; [exact Rt|]. do 3 (split; [reflexivity|]). split; [apply first1_ne|]. split; [reflexivity|].
  intros y hs' [(-> & ->)|(-> & ->)]; apply B; first [exact Yc|exact Yb|reflexivity].
Qed.

(** The premises of [ESCloseChain.es_h3_yfull] on two closed states of the H3 front of SD140. *)
Theorem es_h3_ynonvacuous :
  let fw := ChainTrace.fwd_of hostv3 true part3 in
  let Stp := J3TS 100 false reject3 H3Msg.p_h3 Qpack.q_impatient sget3 1 hostv3 true part3 wbs mrs in
  let YR := YRunH g3 (g3init QpackH3.ex_t0) Stp gs2 fw wbs qw_ok mrs in
  exists yc hc yb hb r,
    (* clean close after both requests were written *)
    YR yc hc /\ rt_ok (gw (xx g3 (ya g3 yc))) /\ yz g3 yc = true /\ xa g3 (ya g3 yc) = None /\ xq g3 (ya g3 yc) = [] /\
    s_fclosed _ _ _ (xb g3 (ya g3 yc)) = false /\ length (s_fwd _ _ _ (xb g3 (ya g3 yc))) = 2 /\ wev g3 yc = CWClean /\
    (* abort after one byte *)
    YR yb hb /\ rt_ok (gw (xx g3 (ya g3 yb))) /\ yz g3 yb = false /\ xa g3 (ya g3 yb) = Some r /\
    s_tail _ _ _ (xb g3 (ya g3 yb)) = firstn 1 (wbs (fw r)) /\ firstn 1 (wbs (fw r)) <> [] /\ wev g3 yb = CWAbort 1 /\
    (* ES28 on both *)
    forall y hs, (y = yc /\ hs = hc) \/ (y = yb /\ hs = hb) ->
      let S := xx g3 (ya g3 y) in let hx := xfhist g3 (ymap g3 hs) in let t3 := rev (xbhist g3 (ymap g3 hs)) in
      exists t1, Exec byte qwrite request wbs qw_ok_ws_rt mrs (gs2 S :: t1) /\
        let A := h3A S in
        let B1 := h3B wbs me_sp S t1 in let B2 := hop2 wbs me_sp (xb g3 (ya g3 y)) t3 in
        ChainBoundary (H3f A B1 B2) 2 /\ ~ ChainSmuggling (H3f A B1 B2) 2.
Proof.
  intros fw Stp YR. destruct h3_joint_run as (S0 & s3 & HS & Rt & Ok & _ & L1 & _ & _).
  pose proof (part_ok part3 (fun _ => eq_refl)) as Hp.
  pose proof (run3_reach S0 HS) as HR. apply h3_joint_iff in HR as (S & hx0 & <- & Hx0).
  destruct (front_arunh g3 (g3init QpackH3.ex_t0) Stp gs2 fw wbs qw_ok mrs
              (h3_fgot _ _ _ _ _ _ _ _ _ _ wbs mrs) S hx0 Hx0) as (hs & H0).
  change (j_s2 (g_s S)) with (gs2 S) in *.
  destruct (s_got _ _ _ (gs2 S)) as [|r1 [|r2 [|r3 l]]] eqn:EG; cbn in L1; try discriminate L1.
  cbn [forallb] in Ok. apply andb_true_iff in Ok as [O1 Ok]. apply andb_true_iff in Ok as [O2 _].
  pose proof (ChainTrace.fwd_of_ok _ true _ _ Hp O1) as Q1. pose proof (ChainTrace.fwd_of_ok _ true _ _ Hp O2) as Q2.
  fold fw in Q1, Q2.
  set (sa := CompTrace.St byte qwrite request [fw r1] [] false 0 [] 0 false).
  set (sb := CompTrace.St byte qwrite request [fw r1] (firstn 1 (wbs (fw r2))) true 0 [] 0 false).
  set (sa2 := CompTrace.St byte qwrite request [fw r1; fw r2] [] false 0 [] 0 false).
  assert (L2 : 1 < length (wbs (fw r2))) by (pose proof (wbs_len2 (fw r2)); lia).
  assert (Wa : StepS ini (EWrite qwrite (fw r1)) sa) by (apply (SWrite _ _ _ _ _ _ ini); [exact Q1|reflexivity]).
  assert (Wb : StepS sa (EWrite qwrite (fw r2)) sa2) by (apply (SWrite _ _ _ _ _ _ sa); [exact Q2|reflexivity]).
  assert (Ab : StepS sa (EAbort qwrite (fw r2) 1) sb) by (apply (SAbort _ _ _ _ _ _ sa); [exact Q2|reflexivity|exact L2]).
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H0 (AE g3 Stp gs2 fw _ _ _ S [] 0 ini r1 ltac:(rewrite EG; reflexivity))) as H1.
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H1 (AE g3 Stp gs2 fw _ _ _ S [r1] 1 ini r2 ltac:(rewrite EG; reflexivity))) as H2.
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H2 (AD g3 Stp gs2 fw _ _ _ S r1 [r2] 2 ini sa Wa)) as H3.
  pose proof (ARHS _ _ _ _ _ _ _ _ _ _ _ _ H3 (AD g3 Stp gs2 fw _ _ _ S r2 [] 2 sa sa2 Wb)) as H4.
  (* clean close *)
  pose proof (es_y_embed g3 _ _ _ _ _ _ _ _ _ (es_x_embed g3 (g3init QpackH3.ex_t0) Stp gs2 fw wbs qw_ok mrs _ _ H4)) as Y4.
  pose proof (YRHS _ _ _ _ _ _ _ _ _ _ _ _ Y4 (YZ g3 Stp gs2 fw wbs qw_ok mrs (XS g3 S [] 2 sa2 None []) eq_refl eq_refl eq_refl)) as Yc.
  match type of Yc with YRunH _ _ _ _ _ _ _ _ _ ?h => set (hc := h) in Yc end.
  (* abort after one byte *)
  pose proof (es_x_embed g3 (g3init QpackH3.ex_t0) Stp gs2 fw wbs qw_ok mrs _ _ H3) as X3.
  pose proof (XRHS _ _ _ _ _ _ _ _ _ (XS g3 S [] 2 sb (Some r2) []) _ _ X3 (XA g3 Stp gs2 fw wbs qw_ok mrs S r2 [] 2 sa sb 1 [] Ab)) as X4.
  pose proof (es_y_embed g3 _ _ _ _ _ _ _ _ _ X4) as Yb.
  match type of Yb with YRunH _ _ _ _ _ _ _ _ _ ?h => set (hb := h) in Yb end.
  assert (B : forall y hs, YR y hs -> xx g3 (ya g3 y) = S ->
      let S := xx g3 (ya g3 y) in let hx := xfhist g3 (ymap g3 hs) in let t3 := rev (xbhist g3 (ymap g3 hs)) in
      exists t1, Exec byte qwrite request wbs qw_ok_ws_rt mrs (gs2 S :: t1) /\
        let A := h3A S in
        let B1 := h3B wbs me_sp S t1 in let B2 := hop2 wbs me_sp (xb g3 (ya g3 y)) t3 in
        ChainBoundary (H3f A B1 B2) 2 /\ ~ ChainSmuggling (H3f A B1 B2) 2).
  { intros y hs' Y Ex. assert (Rt' : rt_ok (gw (xx g3 (ya g3 y)))) by (rewrite Ex; exact Rt).
    destruct (es_h3_yboundary _ _ _ _ _ _ _ _ _ _ hostv3_ok Hp _ _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp
                me_sp_faithful qw_bytes_sp_ne fw _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok
                qw_bytes_sp_ne_ok _ _ Y Rt') as (_ & _ & (t1 & E1) & All).
    exists t1. split; [exact E1|]. exact (All t1 E1). }
  exists (YS g3 (XS g3 S [] 2 sa2 None []) true), hc, (yl g3 (XS g3 S [] 2 sb (Some r2) [])), hb, r2. cbn [ya yz xa xq xb xx yl].
  split; [exact Yc|]. split; [exact Rt|]. do 5 (split; [reflexivity|]). split; [reflexivity|].
  split; [exact Yb|]. split; [exact Rt|]. do 3 (split; [reflexivity|]). split; [apply first1_ne|]. split; [reflexivity|].
  intros y hs' [(-> & ->)|(-> & ->)]; apply B; first [exact Yc|exact Yb|reflexivity].
Qed.
