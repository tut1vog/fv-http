(** * DELTA-V-C (file PoolWideWit): the premise that is gone was one that
      could fail

    [PoolWide] asks nothing of the texts that go to the origin.

    - [asks_host] (V-C06): each request that nginx makes has the name of
      [proxy_pass] as its Host field.  If a request on a connection to the
      origin is of the strict grammar, that name is one that RFC 9112 allows
      there;
    - [odd_strict] (V-C07): so the premise does not follow from what the
      clients do.  There is an execution of [PoolWorld], in the domain, whose
      only client writes a strict request, and nginx sends the origin one that
      is not strict: the name in the configuration of the model is [hostw].
      [PoolSeen.Fit] fails there, whatever the configurations of SD 2.1, and
      [PoolWide.wide_whole] applies.  It is a configuration of the model; no
      claim is made that nginx takes such a name;
    - [two_wide] (V-C08): the two clients of [PoolTwo] under the new theorem.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TRCommon TROrigin TRDesync TRRelay TRLink TRLinks TRMany TRMade1 TRPart1 TRHop QARead QABound HFXInst HFXOctets HFXRun.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFPersist HFServerConn HFClientConn HFConn.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose CommFacts.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead PairFacts PairSD.
From IVDelta Require Import DeltaPath DeltaSerial.
From IVPair Require Import PairLined ClientTexts ClientRun GoodText PageAfter ConnSide ConnDrawn PartRun PartSeen PartFull PartText PartHeld PartConn PartLink PartWhole WideLined.
From IVPair Require Import PoolView PoolMade PoolLoans PoolNgx PoolJoin PoolGive PoolLinked OneLine OneEnd OneRead PoolDown PoolUp.
From IVPair Require PoolWorld PoolRight.
From FvHttp Require TRCommon TROrigin TRDesync TRRelay TRLink TRMany TRPart1 TRLinkReal QARead QABound.
From FvHttp Require Import Bytes HFServerConn HFClientConn.
From DMCommon Require Import Facts Compose.
From DMCommon Require CommFacts.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets.
From IVPair Require Import ConnDrawn TakenFrom PoolView PoolDraw PoolLoans PoolNgx PoolJoin PoolMade PoolLinked OneEnd PoolUp PoolDown PoolSeen.
From IVPair Require PartWhole PoolWorld.
From DMNginx Require NgxChunk.
From DMNgxProxy Require NgxProxyChunk.
From DMJoint Require WidePass.
From FvNgxBridge Require IVNgxTarget.
From NginxFV Require SpecTarget.
From DMSource Require EarlyConn.
From DMAttr Require ConnRun ConnSide ConnBook ConnReal ConnEngine.
From IVPair Require Import PoolSeen PoolTaken.
From IVWhole Require OneConnUp PoolBook.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
From FvHttp Require NgxPassed NgxReq HFConn.
From FvHttp Require Import HFClientRead HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require IVNgxSemObs.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require CommFacts.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal.
From DMJoint Require Import RoleRun PairRun PairTwo.
From IVPair Require Import WholeWit OverText OverWit PoolTwo PoolSeenWit.
From IVWhole Require Import PoolWide.
Set Default Goal Selector "!".
Module CR := IVPair.ClientRun.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.

(** ** The Host field *)
Theorem asks_host hostv h M c q w qu : Up_asks hostv h M c ((q, w) :: qu) -> matchb host_value (snd (NgxReq.tp (Pair.host_hdr hostv))) = true.
Proof.
  intros (F & Wr). inversion F as [|a ? ? ? (_ & [Fr _]) _]; subst. cbn [fst] in Fr. destruct (Wr 0 q w eq_refl) as (cl & U). destruct Fr as (lf & m & t & fs & lo & _ & _ & _ & _ & _ & E). cbv zeta in E.
  pose proof (proj2 U []) as R0. cbv beta in R0. rewrite E in R0. unfold made in R0. inversion R0 as [x0 mq tq maj1 minor fsq x1q body trq x' forced close Hh Hm Ht Ho Hn Hb Hc]; subst.
  unfold host_ok in Ho. apply andb_true_iff in Ho as (_ & Ho). apply (proj1 (forallb_forall _ _) Ho). left. reflexivity.
Qed.

(** ** One request, under another name *)
Definition hostw : bytes := [x61; x40; x62].                                   (* a@b *)
Lemma hostw_ok : ReqMade.HostOk hostw. Proof. apply FvHttp.NgxPassed.passed_b_ok. vm_compute. reflexivity. Qed.
Lemma hostw_not : matchb host_value (snd (NgxReq.tp (Pair.host_hdr hostw))) = false. Proof. vm_compute. reflexivity. Qed.
Section ODD.
Variables (ro : rrole) (lv : level).
Local Abbreviation cc := (fun _ : nat => cw ro lv).
Local Abbreviation Step := (W.pstep_w cc cdp cdr hostw).
Definition start_w : W.world := W.World (fun _ => []) (fun _ => cfresh) m0 (fun _ => D.s0).
Definition upw : bytes := Eval vm_compute in zoct (X.PR.request (X.PR.proxy_vf 0 1 (-1) false) X.PR.default_hidden (IVNgxSemObs.lo_method lhead) (X.up_uri (IVNgxSemObs.lo_uri lhead)) (zs hostw) (X.PR.default_entries 0 1) (map (fun f => X.PR.Hdr (fst f) (snd f) (X.HI.key f)) chosts)).
(** The client is at [t], and the proxy at [p]. *)
Record AtW (w : W.world) (t : list xev) (p : X.pst) : Prop := mkAtW {
  aw_ev : W.w_ev w 0 = t; aw_cl : W.w_cl w 0 = kof t; aw_px : as_one (W.w_px w) 0 = p; aw_or : forall c, W.w_or w c = D.s0;
  aw_rest : forall k, k <> 0 -> W.w_ev w k = [] /\ W.w_cl w k = cfresh /\ m_cl (W.w_px w) k = Cl D.s0 None [] }.
Lemma w_client w t p e : AtW w t p -> CR.Kstep (cw ro lv) e (kof t) -> HFConn.Begins (c_all (kof (t ++ [e]))) (D.s_wire (X.p_n p)) -> c_end (kof (t ++ [e])) = EOpen -> exists w', Step w w' /\ AtW w' (t ++ [e]) p.
Proof.
  intros [N1 N2 N3 N4 N5] K B Op. rewrite kof_snoc in *. eexists. split.
  - apply (W.PwClient cc cdp cdr hostw w 0 e); rewrite ?N2; [exact K| |intros _ Q; congruence]. change (q_n (m_cl (W.w_px w) 0)) with (X.p_n (as_one (W.w_px w) 0)). rewrite N3. exact B.
  - split; cbn [W.w_ev W.w_cl W.w_px W.w_or]; auto; [now rewrite W.put_at, N1|rewrite W.put_at, N2, kof_snoc; reflexivity|]. intros k L. rewrite !W.put_off by exact L. exact (N5 k L).
Qed.
Lemma w_px w t p p' : AtW w t p -> X.pstep cdp (zs hostw) p p' -> D.covers_down (X.p_n p') (c_out (kof t)) -> Forall (fun u => X.u_got u = []) (X.p_cs p') -> exists w', Step w w' /\ AtW w' t p'.
Proof.
  intros [N1 N2 N3 N4 N5] S C U. eexists. split.
  - apply (W.PwPool cc cdp cdr hostw w 0 p').
    + rewrite N3. exact S.
    + intros k c Ne T. rewrite (proj2 (proj2 (N5 k Ne))) in T. discriminate T.
    + rewrite N2. exact C.
    + intros c u Q. rewrite (proj1 (Forall_forall _ _) U _ (nth_error_In _ _ Q)), N4. eexists; reflexivity.
  - split; cbn [W.w_ev W.w_cl W.w_px W.w_or]; auto; [now destruct p'|]. intros k L. destruct (N5 k L) as (Y1 & Y2 & Y3). split; [exact Y1|]. split; [exact Y2|]. cbn [after m_cl]. destruct (Nat.eqb_spec k 0); [contradiction|exact Y3].
Qed.
Local Abbreviation star := (Relation_Operators.clos_refl_trans_n1 W.world Step).
Lemma w_sides a b : zs2 ck1 ck2 a b -> forall w t, AtW w t (X.P a [] None []) -> D.covers_down b (c_out (kof t)) -> exists w', star w w' /\ AtW w' t (X.P b [] None []).
Proof.
  induction 1 as [|b d _ IH S]; intros w t A C; [exists w; split; [constructor|exact A]|]. destruct (IH w t A (covers_less _ _ _ _ S C)) as (v & S1 & A1).
  destruct (w_px _ _ _ _ A1 (X.PSide _ _ _ _ [] None [] S) C (Forall_nil _)) as (v' & S2 & A2). exists v'. split; [econstructor; eassumption|exact A2].
Qed.
(** The client wrote its request, and nginx wrote its own. *)
Record Odd (w : W.world) : Prop := mkOdd {
  od_ev : W.w_ev w 0 = t1;
  od_conn : m_cs (W.w_px w) = [X.Uc [] 0 upw true [X.Att 0 0 upw] []];
  od_rest : forall k, k <> 0 -> W.w_ev w k = [] }.
Theorem odd_there : exists h M, W.phist_w cc cdp cdr hostw h M /\ Odd (h M).
Proof.
  enough (Q : exists w, star start_w w /\ Odd w).
  { destruct Q as (w & S & O_). destruct (W.star_on Step (fun _ => start_w) 0 w ltac:(intros n Q; lia) S) as (g & N & _ & A0 & G & E). exists g, N. rewrite E. split; [|exact O_]. split; [rewrite A0 by lia; split; reflexivity|exact G]. }
  destruct c_first as (m1 & s1 & C1). set (b1 := start_in [] cr1 fresh0) in *.
  destruct (serve ck1 ck2 _ _ _ _ _ _ _ _ _ _ _ b1 cr1 None cr1 [] [] [] [] C1) as (F1 & P1). pose proof (zs2_app _ _ _ _ _ (begin_first ck1 ck2 cr1) P1) as P1'. clear P1. cbn [app] in P1'. set (l1 := D.Life b1 m1 s1 cr1 cr1) in *. set (o1 := D.Obj s1 true false false [] false true b1 (Some m1) cr1) in *.
  assert (L1 : D.lost F1 = 0%Z) by exact (zs2_lost _ _ _ _ P1' eq_refl).
  assert (T1 : X.up_text (zs hostw) o1 upw).
  { exists lhead. split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C1)|]. unfold X.up_head, X.up_len, X.body_octs, X.body_chunked. cbn [o1 D.o_c D.o_at]. rewrite (proj2 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1)), (proj1 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C1)), (r1_ls _ _ _ _ _ _ _ _ _ _ _ C1), (r1_at _ _ _ _ _ _ _ _ _ _ _ C1). destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ C1) as (ou & En). unfold D.stands. rewrite En. vm_compute. reflexivity. }
  match type of P1' with zs2 _ _ _ ?n => set (na := n) in * end.
  assert (cna : D.covers_down na (c_out (kof t1))) by (apply cover_flat; [vm_compute; reflexivity|exact L1]).
  assert (A0 : AtW start_w [] X.p0) by (split; try reflexivity; auto).
  destruct (w_client _ _ _ (XcStart 0 rq1 cl1 0) A0) as (w1 & S1 & A1); [apply ks; [reflexivity|cbn; repeat split; auto using always; exact text1|cbn; repeat split; exact text1]|eexists; reflexivity|reflexivity|].
  destruct (w_client _ _ _ (XcWrite cl1) A1) as (w2 & S2 & A2); [apply ks; [reflexivity|cbn; split; [left; reflexivity|exists []; reflexivity]|exists []; reflexivity]|eexists; reflexivity|reflexivity|].
  destruct (w_sides _ _ P1' _ _ A2 cna) as (w3 & S3 & A3).
  destruct (w_px _ _ _ (X.P na [] (Some (X.Tx 0 upw 0 X.TWait)) []) A3) as (w4 & S4 & A4); [eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact T1]|exact cna|constructor|].
  destruct (w_px _ _ _ _ A4 (X.PConnect cdp (zs hostw) na [] [] 0 upw) cna ltac:(repeat constructor)) as (w5 & S5 & A5).
  destruct (w_px _ _ _ _ A5 (X.PWrite cdp (zs hostw) na [X.Uc [] 0 [] true [X.Att 0 0 upw] []] [] 0 upw 0 (X.THead 0 false) 0 _ upw eq_refl eq_refl eq_refl ltac:(discriminate) (starts_refl _)) cna ltac:(repeat constructor)) as (w6 & S6 & A6).
  exists w6. split; [refine (W.star_app _ _ _ _ (W.star_app _ _ _ _ (W.star_app _ _ _ _ (W.star_one _ _ _ S1) (W.star_one _ _ _ S2)) S3) (W.star_app _ _ _ _ (W.star_one _ _ _ S4) (W.star_app _ _ _ _ (W.star_one _ _ _ S5) (W.star_one _ _ _ S6))))|].
  split; [exact (aw_ev _ _ _ A6)|exact (f_equal X.p_cs (aw_px _ _ _ A6))|intros k N; exact (proj1 (aw_rest _ _ _ A6 k N))].
Qed.
(** V-C07 *)
Theorem odd_strict : exists h M, W.phist_w cc cdp cdr hostw h M /\ Odd (h M) /\ ReqMade.HostOk hostw /\
  (forall qu, ~ Up_asks hostw h M 0 qu) /\ (forall ck cu sc su, ~ Fit hostw ck cu sc su h M) /\
  forall ck sc, c_persist ck = true /\ k_persist sc = true /\ k_lv sc = Must -> Fit_any hostw ck sc h M /\
    exists g N Ls w1 w2 Ws K t, Joint_wide cc cdp cdr hostw ck sc h M g N Ls w1 w2 Ws K t /\
      R.Registers _ _ t (real_wide cdp cdr ck sc h M t) /\ ~ R.Real_desync _ _ (real_wide cdp cdr ck sc h M t).
Proof.
  destruct odd_there as (h & M & H & O_). exists h, M. split; [exact H|]. split; [exact O_|]. split; [exact hostw_ok|]. assert (Nw : hostw <> []) by discriminate.
  assert (No : forall qu, ~ Up_asks hostw h M 0 qu).
  { intros [|(q, w) qu] As.
    - pose proof (Forall2_length (proj1 As)) as Q. rewrite (twin_asked _ _ _ (f_equal (fun l => nth_error l 0) (od_conn _ O_))) in Q. unfold renum in Q. rewrite length_map, length_combine, length_seq in Q. discriminate Q.
    - pose proof (asks_host _ _ _ _ _ _ _ As) as Q. rewrite hostw_not in Q. discriminate Q. }
  split; [exact No|]. split.
  { intros ck cu sc su Fi. destruct (fi_up _ _ _ _ _ _ _ Fi 0 _ (f_equal (fun l => nth_error l 0) (od_conn _ O_))) as (qu & As & _). exact (No qu As). }
  intros ck sc Pc. pose proof (pool_domain cc cdp cdr hostw h M cdp_contracts hostw_ok H) as Do.
  assert (Fi : Fit_any hostw ck sc h M).
  { split; [exact Pc|exact Do|]. intros k. apply (down_once cc cdp cdr hostw cdp_contracts cdr_contracts Nw cdr_expecting h M H Do).
    destruct k as [|k]; [rewrite (od_ev _ O_); apply Nat.leb_le; vm_compute; reflexivity|rewrite (od_rest _ O_ (S k) ltac:(discriminate)); cbn; lia]. }
  split; [exact Fi|]. exact (wide_whole cc cdp cdr hostw cdp_contracts cdr_contracts Nw cdr_expecting ck sc h M H Fi).
Qed.
(** Each of the two clients uses its response for its own request 0. *)
Lemma wide_uses ck sc h M (H : W.phist_w cc cdp cdr hostb h M) (Tw : Twice_used (h M) tB) g N Ls w1 w2 Ws K t (J : Joint_wide cc cdp cdr hostb ck sc h M g N Ls w1 w2 Ws K t) k n p : (k = 0 /\ n = n1) \/ (k = 1 /\ n = n2) -> p < n ->
  TRRelay.s_takes (L.g_side (V.engine_part (QARead.std sc) ck sc) (Y.at_c k (L.dn _ _ t))) tt p 0.
Proof.
  intros Ok Lp. pose proof (two_took ro lv h M Tw k n Ok) as T. pose proof (two_dom h M Tw) as Do.
  destruct (down_reading cc cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H Do k) as (pa & Rg). destruct (rd_of _ _ _ _ _ Rg M 0 0 n CommFacts.Complete true (le_n M) T) as (e & E & _).
  assert (Lk : k < K). { destruct (Nat.lt_ge_cases k K) as [Lt|Ge]; [exact Lt|]. rewrite (proj1 (jw_rest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J k Ge)) in E. discriminate E. }
  rewrite (jw_dn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J k Lk). destruct (jw_down _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J k) as [C|(_ & _ & Z)]; [|rewrite Z in E; discriminate E].
  apply (cu_takes _ _ _ _ _ _ _ _ C). exists M, 0, 0, n, CommFacts.Complete, true, e. split; [apply le_n|]. split; [exact T|]. split; [lia|]. split; [exact E|exact (one_number ro lv h M H Tw _ _ _ _ _ _ _ T E)].
Qed.
(** V-C08 *)
Theorem two_wide ck sc : c_persist ck = true /\ k_persist sc = true /\ k_lv sc = Must -> exists h M g N Ls w1 w2 Ws K t, W.phist_w cc cdp cdr hostb h M /\ Twice_used (h M) tB /\ Fit_any hostb ck sc h M /\
  Joint_wide cc cdp cdr hostb ck sc h M g N Ls w1 w2 Ws K t /\ let r := real_wide cdp cdr ck sc h M t in R.Registers _ _ t r /\ ~ R.Real_desync _ _ r /\
  (forall j, j = 0 \/ j = 1 -> R.r_sent r 0 j (TROrigin.ClientRequest (Y.code j 0))) /\
  forall k, k = 0 \/ k = 1 -> TRRelay.s_takes (L.g_side _ (Y.at_c k (L.dn _ _ t))) tt 9 0.
Proof.
  intros Pc. destruct (two_clients ro lv) as (h & M & m & L0 & H & Tw & _). pose proof (fit_less _ _ _ _ _ _ _ (two_fit ro lv ck ck sc sc Pc Pc h M H Tw)) as Fi.
  destruct (wide_whole cc cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting ck sc h M H Fi) as (g & N & Ls & w1 & w2 & Ws & K & t & J & Rg & Rq). exists h, M, g, N, Ls, w1, w2, Ws, K, t.
  split; [exact H|]. split; [exact Tw|]. split; [exact Fi|]. split; [exact J|]. cbv zeta. split; [exact Rg|]. split; [exact Rq|]. split.
  2:{ intros k Ok. apply (wide_uses ck sc h M H Tw g N Ls w1 w2 Ws K t J k (if k =? 0 then n1 else n2)); destruct Ok as [->| ->]; [left; auto|right; auto|vm_compute; lia|vm_compute; lia]. }
  intros j Oj. cbn [R.r_sent real_wide]. pose proof (tu_conn _ _ Tw) as Ec. assert (E0 : nth_error (m_cs (W.w_px (h M))) 0 = Some (both a2')) by (rewrite Ec; reflexivity).
  split.
  - exists j, (both a2'), (if j =? 0 then a1 else a2'). rewrite (tu_who _ _ Tw). destruct Oj as [->| ->]; repeat split; exact E0.
  - exists (X.a_beg (if j =? 0 then a1 else a2')), (both a2'), (if j =? 0 then a1 else a2'). split; [exact E0|]. destruct Oj as [->| ->]; (split; [reflexivity|]; split; [reflexivity|]; apply Nat.ltb_lt; vm_compute; reflexivity).
Qed.
End ODD.
