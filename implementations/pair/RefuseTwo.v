(** * DELTA-D1-A (file RefuseTwo): two executions with many clients in which a
      request is refused

    Both begin with the first exchange of [PoolTwo]: client 0 has its response
    to a HEAD, nginx has closed its side, and the connection to the origin is
    open and free.  Both are executions of [RefuseWorld.phist_r], from a first
    state, step by step.

    - [beside_a_refusal] (D1-02): client 2 writes "get / HTTP/1.1", and nginx
      as the proxy refuses it with a page of its own.  Then client 1 comes,
      gets the connection that client 0 had, and is answered by the origin.
    - [refused_by_origin] (D1-03): client 1 writes a header line that nginx
      takes as a proxy and not as an origin ([RefusedLong]).  It is sent on
      the connection that client 0 had; the origin refuses it with 400 and
      closes; the proxy gives client 1 an answer made from that page, and
      closes the connection.

    In each the facts are said of four moments: before the refusal, right
    behind it, while the answer is under way, and at the end (D1-07).  The two
    pages have the same status.  Who made them is read from the steps.
    No axiom. *)
From Stdlib Require Import String ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From NginxFV Require SpecRequestInit SpecRequestLine.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal NgxRefuse.
From DMNginx Require NgxEnds NgxRefuseNormal.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyVersions.
From DMJoint Require Import PairRun PairTwo.
From DMJoint Require RoleRun ReqAgree RespAgree RefusedLong RefusedRun.
From IVPair Require Import Near PoolView PoolLoans PoolWorld WholeWit PoolTwo PoolRefuse RefuseWorld RefuseLong.
From IVPair Require ClientRun WideFrontWit RefusedFrontWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zsb := (ReqLineStep.zs hostb).
Local Abbreviation len := List.length.
Module X := DMNgxProxy.NgxProxy.
Module PW := DMNgxProxy.NgxProxyWide.
Module CR := IVPair.ClientRun.
Module WF := IVPair.WideFrontWit.
Module RL_ := DMJoint.RefusedLong.
Module RR := DMJoint.RefusedRun.
Module OF := IVPair.RefusedFrontWit.
Module RN := DMNginx.NgxRefuseNormal.

Section WIT.
Variables (ro : rrole) (lv : level).
Local Abbreviation cc := (fun _ : nat => cw ro lv).
Local Abbreviation Old := (pstep_w cc cdp cdr hostb).
Local Abbreviation Step := (pstep_r cc cdp cdr hostb).
Local Abbreviation hist := (phist_r cc cdp cdr hostb).
Local Abbreviation made := made_by.
Local Abbreviation side_ w k := (q_n (m_cl (w_px w) k)).

(** ** Going on *)
Lemma hist_on h M w : hist h M -> star Step (h M) w -> exists h' M', hist h' M' /\ M <= M' /\ (forall n, n <= M -> h' n = h n) /\ h' M' = w.
Proof. intros [I G] S. destruct (star_on _ _ _ _ G S) as (g & N & L & A & G' & E). exists g, N. split; [split; [rewrite A by lia; exact I|exact G']|auto]. Qed.
Lemma old_steps a b : (forall k, PW.Versioned (side_ a k)) -> star Old a b -> star Step a b /\ forall k, PW.Versioned (side_ b k).
Proof.
  intros V S. induction S as [|b c S _ (IH & Vb)]; [split; [constructor|exact V]|]. split.
  - refine (rtn1_trans _ _ _ _ _ _ IH). destruct S as [k e k' K B F|k p' S Al Cv Cu|c u o' E S Cv].
    + exact (RwClient _ _ _ _ b k e K B F).
    + refine (RwPool _ _ _ _ b k p' (PW.WBase _ _ _ _ S _) Al Cv Cu). intros (o & v & E & Ha & P) _. exact (Vb k o v E Ha P).
    + exact (RwOrigin _ _ _ _ b c u o' E (WBase _ _ _ _ S) Cv).
  - destruct S as [k e k' K B F|k p' S Al Cv Cu|c u o' E S Cv]; try exact Vb. intros j. cbn [w_px]. destruct (Nat.eq_dec j k) as [->|N]; [rewrite after_at; cbn [q_n]|rewrite after_off by exact N; apply Vb].
    destruct (NgxProxyLife.pstep_moves _ _ _ _ S) as [->|M]; [exact (Vb k)|exact (PW.versioned_moves _ _ _ M (Vb k))].
Qed.

(** ** One client at work, and the others at rest *)
Section ONE.
Variables (K : nat) (E0 : nat -> list xev) (C0 : nat -> cconn) (Q0 : nat -> cl) (W0 : list nat).
Hypothesis T0 : forall k, k <> K -> q_tx (Q0 k) = None.
Record At (w : world) (t : list xev) (p : X.pst) (o : st) : Prop := mkAt {
  at_ev : w_ev w K = t; at_cl : w_cl w K = kof t; at_px : as_one (w_px w) K = p; at_or : w_or w 0 = o;
  at_rest : forall k, k <> K -> w_ev w k = E0 k /\ w_cl w k = C0 k /\ m_cl (w_px w) k = Q0 k;
  at_who : exists l, m_who (w_px w) 0 = W0 ++ repeat K l }.
Definition Gets (w : world) (t : list xev) (p : X.pst) (o : st) : Prop := exists w', star Step w w' /\ At w' t p o.
Lemma gets_on w t p o t' p' o' : Gets w t p o -> (forall v, At v t p o -> Gets v t' p' o') -> Gets w t' p' o'.
Proof. intros (v & S & Nv) H. destruct (H v Nv) as (v' & S' & N'). exists v'. split; [exact (star_app _ _ _ _ S S')|exact N']. Qed.
Lemma client_r w t p o e : At w t p o -> CR.Kstep (cw ro lv) e (kof t) -> HFConn.Begins (c_all (kof (t ++ [e]))) (s_wire (X.p_n p)) -> c_end (kof (t ++ [e])) = EOpen -> Gets w (t ++ [e]) p o.
Proof.
  intros [N1 N2 N3 N4 N5 N6] S B Op. rewrite kof_snoc in *. eexists. split.
  - apply star_one. apply (RwClient cc cdp cdr hostb w K e); rewrite ?N2; [exact S| |intros _ Q; congruence]. change (q_n (m_cl (w_px w) K)) with (X.p_n (as_one (w_px w) K)). rewrite N3. exact B.
  - split; cbn [w_ev w_cl w_px w_or]; auto; [now rewrite put_at, N1|rewrite put_at, N2, kof_snoc; reflexivity|]. intros k L. rewrite !put_off by exact L. exact (N5 k L).
Qed.
Lemma px_r w t p o p' u : At w t p o -> PW.pwide cdp zsb p p' -> covers_down (X.p_n p') (c_out (kof t)) -> X.p_cs p' = [u] -> (exists z, octz (s_wire o) = X.u_got u ++ z) ->
  exists w', Step w w' /\ At w' t p' o /\ w_px w' = after (w_px w) K p' /\ w_or w' = w_or w.
Proof.
  intros [N1 N2 N3 N4 N5 N6] S C Ec U. eexists. split; [|split; [|split]].
  - apply (RwPool cc cdp cdr hostb w K p').
    + rewrite N3. exact S.
    + intros k c Ne T. rewrite (proj2 (proj2 (N5 k Ne))), T0 in T by exact Ne. discriminate T.
    + rewrite N2. exact C.
    + rewrite Ec. intros [|[|c]] v Q; try discriminate Q. injection Q as <-. rewrite N4. exact U.
  - split; cbn [w_ev w_cl w_px w_or]; auto.
    + unfold as_one. rewrite after_at. now destruct p'.
    + intros k L. destruct (N5 k L) as (X1 & X2 & X3). split; [exact X1|]. split; [exact X2|]. rewrite after_off by exact L. exact X3.
    + destruct N6 as (l & E). cbn [after m_who]. rewrite E, <- app_assoc, <- repeat_app. eauto.
  - reflexivity.
  - reflexivity.
Qed.
Lemma px_goes_r w t p o p' u : At w t p o -> PW.pwide cdp zsb p p' -> covers_down (X.p_n p') (c_out (kof t)) -> X.p_cs p' = [u] -> (exists z, octz (s_wire o) = X.u_got u ++ z) -> Gets w t p' o.
Proof. intros A S C E U. destruct (px_r _ _ _ _ _ _ A S C E U) as (w' & S' & A' & _). exists w'. split; [exact (star_one _ _ _ S')|exact A']. Qed.
Lemma side_r w t a b u tx sr o : At w t (X.P a [u] tx sr) o -> side cdp a b -> covers_down b (c_out (kof t)) -> (exists z, octz (s_wire o) = X.u_got u ++ z) -> Gets w t (X.P b [u] tx sr) o.
Proof.
  intros A S C U. refine (px_goes_r _ _ _ _ _ u A (PW.WBase _ _ _ _ (X.PSide _ _ _ _ _ _ _ S) _) C eq_refl U). intros _. exact (NgxProxyVersions.side_unheaded _ _ _ S).
Qed.
Lemma sides_r w t a b u tx sr o : At w t (X.P a [u] tx sr) o -> zs2 ck1 ck2 a b -> covers_down b (c_out (kof t)) -> (exists z, octz (s_wire o) = X.u_got u ++ z) -> Gets w t (X.P b [u] tx sr) o.
Proof.
  intros Nw Z C U. induction Z as [|b d _ IH S]; [exists w; split; [apply star_refl|exact Nw]|]. refine (gets_on _ _ _ _ _ _ _ (IH (covers_less _ _ _ _ S C)) _). intros v Nv. exact (side_r _ _ _ _ _ _ _ _ Nv S C U).
Qed.
Lemma or_r w t p u o o' : At w t p o -> X.p_cs p = [u] -> NR.wide cdr (RP.sized_step cdr) o o' -> covers_down o' (X.u_wire u) ->
  exists w', Step w w' /\ At w' t p o' /\ w_px w' = w_px w.
Proof.
  intros [N1 N2 N3 N4 N5 N6] Ec S C. eexists. split; [|split].
  - apply (RwOrigin cc cdp cdr hostb w 0 u o').
    + change (nth_error (X.p_cs (as_one (w_px w) K)) 0 = Some u). rewrite N3, Ec. reflexivity.
    + rewrite N4. exact S.
    + exists (X.u_wire u). split; [apply starts_refl|exact C].
  - split; cbn [w_ev w_cl w_px w_or]; auto.
  - reflexivity.
Qed.
Lemma or_goes_r w t p u o o' : At w t p o -> X.p_cs p = [u] -> NR.wide cdr (RP.sized_step cdr) o o' -> covers_down o' (X.u_wire u) -> Gets w t p o'.
Proof. intros A E S C. destruct (or_r _ _ _ _ _ _ A E S C) as (w' & S' & A' & _). exists w'. split; [exact (star_one _ _ _ S')|exact A']. Qed.
Lemma or_sides_r w t p u a b : At w t p a -> X.p_cs p = [u] -> zs2 uk1 uk2 a b -> covers_down b (X.u_wire u) -> Gets w t p b.
Proof.
  intros A E Z C. induction Z as [|b d _ IH S]; [exists w; split; [apply star_refl|exact A]|]. refine (gets_on _ _ _ _ _ _ _ (IH (covers_less _ _ _ _ S C)) _). intros v Nv.
  exact (or_goes_r _ _ _ _ _ _ Nv E (NR.WBase _ _ _ _ (NgxOrigin.OSide _ _ _ S)) C).
Qed.
End ONE.
Lemma at_self w K W0 : w_cl w K = kof (w_ev w K) -> (exists l, m_who (w_px w) 0 = W0 ++ repeat K l) -> At K (w_ev w) (w_cl w) (m_cl (w_px w)) W0 w (w_ev w K) (as_one (w_px w) K) (w_or w 0).
Proof. intros E W. split; auto. Qed.

(** ** Client 0 is done *)
Record First (w : world) (A : cl) (o : st) : Prop := mkFirst {
  fi_ev : w_ev w 0 = tA; fi_cl : w_cl w 0 = kof tA; fi_px : m_cl (w_px w) 0 = A;
  fi_side : s_shut (q_n A) = true /\ s_wire (q_n A) = wdown /\ q_tx A = None /\ In (0, Some (0, 0)) (q_src A);
  fi_cs : m_cs (w_px w) = [first_]; fi_who : m_who (w_px w) 0 = [0];
  fi_or : w_or w 0 = o /\ exists l G, o = N None (Some uk1) [] false ur1 wdown false c0 [l] [OutEv 0 true wdown Whole] G /\ lost G = 0%Z;
  fi_next : exists ob, star (or_goes (up1 ++ up2)) o ob /\ s_wire ob = wdown ++ wtext /\ s_resp ob = both_given /\ Near ob;
  fi_rest : forall k, k <> 0 -> w_ev w k = [] /\ w_cl w k = cfresh /\ m_cl (w_px w) k = Cl s0 None [];
  fi_ver : forall k, PW.Versioned (side_ w k);
  fi_near : Near (q_n A) }.
Lemma first_done : exists h M A o, hist h M /\ First (h M) A o.
Proof.
  destruct (part_one ro lv) as (g & K & o & p & Hg & Ec & Et & (Es & Ne0) & Cv & Wd & Wo & Re & Sr0 & Ob & Kp & E1 & E2 & E3 & E4 & (l0 & E5) & E6).
  destruct p as [n cs tx sr]. cbn [X.p_cs X.p_tx X.p_n X.p_src] in *. subst cs tx. destruct n as [cur nx out sh g0 wi t k ls E F]. cbn [s_shut] in Es. subst sh.
  set (n' := N cur nx out true g0 wi t k ls E (F ++ [Closed])). set (p' := X.P n' [first_] None sr).
  assert (Hm : m_cs (w_px (g K)) = [first_]) by exact (f_equal X.p_cs E3).
  set (w1 := World (w_ev (g K)) (w_cl (g K)) (after (w_px (g K)) 0 p') (w_or (g K))).
  assert (S1 : Old (g K) w1).
  { apply (PwPool cc cdp cdr hostb (g K) 0 p').
    - rewrite E3. apply X.PSide. apply NShut.
    - intros j c Ne T. rewrite (proj2 (proj2 (E6 j Ne))) in T. discriminate T.
    - rewrite E2. exact (shut_covers _ _ _ _ _ _ _ _ _ _ _ Cv).
    - intros [|[|c]] u Q; try discriminate Q. injection Q as <-. rewrite E4, Wo. exists []. now rewrite app_nil_r. }
  assert (Bk := ba_px _ _ _ _ (basic_all _ _ _ _ g K K Hg (le_n K))).
  assert (L1 : m_who (w_px (g K)) 0 = [0]).
  { pose proof (po_who _ _ (pool_all _ _ _ Bk) 0) as Q. rewrite E5, repeat_length in Q. unfold asked_on in Q. rewrite Hm in Q. change (l0 = 1) in Q. rewrite E5, Q. reflexivity. }
  destruct (old_steps (g K) w1 (all_versioned _ _ _ Bk) (star_one _ _ _ S1)) as (S2 & V2).
  assert (Ne1 : Near (q_n (Cl n' None sr))) by exact Ne0.
  destruct (hist_on _ _ _ (phist_wide _ _ _ _ _ _ Hg) S2) as (h & M & H & _ & _ & E'). exists h, M, (Cl n' None sr), o. split; [exact H|]. rewrite E'.
  split; cbn [w1 w_ev w_cl w_px w_or]; auto.
  - cbn [after m_who]. rewrite L1. unfold asked_on. rewrite Hm. reflexivity.
  - intros j Nj. destruct (E6 j Nj) as (Y1 & Y2 & Y3). split; [exact Y1|]. split; [exact Y2|]. rewrite after_off by exact Nj. exact Y3.
Qed.

(** ** A client beside one that is refused by the proxy (D1-02) *)
Definition page_ (a b : bytes) (sh : bool) (k : ctl) (F : list oct_ev) : X.pst := X.P (WF.gave a b sh k F) [first_] None [(0, None)].
Lemma before_ A w o : First w A o -> exists a b c, star Step w a /\ Step a b /\ star Step b c /\
  (w_ev a 2 = WF.u1 /\ m_cl (w_px a) 2 = Cl (N (Some (Obj WF.line0 false true false [] false false WF.line0 None WF.cz)) None [] false WF.cz [] false c0 [] [] []) None [] /\ m_cs (w_px a) = [first_]) /\
  Refuses cdp (w_px a) 2 (w_px b) /\ w_or b = w_or a /\ m_cs (w_px b) = [first_] /\
  At 2 (w_ev w) (w_cl w) (m_cl (w_px w)) [0] c WF.u2 (page_ [] WF.ptext true WF.kz [Closed]) o.
Proof.
  intros F. destruct (fi_rest _ _ _ F 2 ltac:(discriminate)) as (R1 & R2 & R3). destruct F as [F1 F2 F3 (F4 & F5 & F6 & F7) F8 F9 (F10 & (l & G & Eo & LG)) _ F11 F12].
  assert (T0 : forall k, k <> 2 -> q_tx (m_cl (w_px w) k) = None) by (intros [|k] _; [rewrite F3; exact F6|rewrite (proj2 (proj2 (F11 (Datatypes.S k) ltac:(discriminate)))); reflexivity]).
  pose proof (at_self w 2 [0] ltac:(rewrite R1, R2; reflexivity) ltac:(exists 0; exact F9)) as A0. rewrite R1, F10 in A0. replace (as_one (w_px w) 2) with (X.P s0 [first_] None []) in A0 by (unfold as_one; rewrite R3, F8; reflexivity).
  assert (Ga : exists z, octz (s_wire o) = X.u_got first_ ++ z) by (exists []; rewrite Eo, app_nil_r; reflexivity).
  assert (Nx : WF.ptext <> []) by discriminate.
  assert (Cq : c_out (kof WF.u1) = WF.cbytes) by reflexivity.
  assert (Cov : forall n, s_got n = WF.cz -> lost (s_octs n) = 0%Z -> covers_down n (c_out (kof WF.u1))) by (intros n En El; rewrite Cq; exact (WF.cover n En El)).
  set (rest := At 2 (w_ev w) (w_cl w) (m_cl (w_px w)) [0]) in *. set (n1 := N (Some (Obj WF.line0 false true false [] false false WF.line0 None WF.cz)) None [] false WF.cz [] false c0 [] [] []).
  assert (Ga1 : Gets 2 (w_ev w) (w_cl w) (m_cl (w_px w)) [0] w WF.u1 (X.P n1 [first_] None []) o).
  { eapply gets_on; [apply (client_r 2 _ _ _ _ _ _ _ _ (XcStart 0 WF.rqc WF.cbytes 0) A0); [|eexists; reflexivity|reflexivity]|].
    { apply ks; [reflexivity|cbn; repeat split; auto using always; exact WF.textc|cbn; repeat split; exact WF.textc]. }
    intros v1 Nv1. eapply gets_on; [apply (client_r 2 _ _ _ _ _ _ _ _ (XcWrite WF.cbytes) Nv1); [|eexists; reflexivity|reflexivity]|].
    { apply ks; [reflexivity|split; [left; reflexivity|exists []; vm_compute; reflexivity]|exists []; vm_compute; reflexivity]. }
    intros v2 Nv2. change (([] ++ [XcStart 0 WF.rqc WF.cbytes 0]) ++ [XcWrite WF.cbytes]) with WF.u1 in Nv2.
    refine (side_r 2 _ _ _ _ T0 _ _ _ n1 _ _ _ _ Nv2 _ (Cov n1 eq_refl eq_refl) Ga). refine (NNew cdp None [] [] [] false c0 [] [] [] _ WF.cz _ eq_refl). apply (StFirst cdp SpecRequestInit.new_request); [reflexivity|]. repeat split. }
  destruct Ga1 as (a & Sa & Aa).
  assert (Rf : refuses cdp WF.line0 WF.line1 400 false false) by (refine (RfLine cdp (CL.Cfg WF.cz 0 0 RL.PNull 0 RL.fresh) fresh0 [] [] _ _); vm_compute; discriminate).
  assert (La : last cdp n1 (WF.gave WF.ptext [] false kr [])).
  { pose proof (LRefuse cdp WF.line0 WF.line1 400 false false false WF.line0 None WF.cz None [] WF.cz [] false [] [] [] WF.ptext [] (RN.refuser 400) Rf (RN.refuser_ok 400 ltac:(lia)) eq_refl ltac:(cbn; lia) eq_refl ltac:(vm_compute; reflexivity) Nx ltac:(vm_compute; reflexivity)) as L. rewrite !app_nil_r in L. exact L. }
  assert (N9 : ~ NgxEnds.Nine n1) by (intros (x & v & E & _ & P); injection E as <-; vm_compute in P; discriminate P).
  destruct (px_r 2 _ _ _ _ T0 _ _ _ _ (page_ WF.ptext [] false kr []) first_ Aa (PW.WRefuse cdp zsb _ _ [first_] [] La N9) (Cov (WF.gave WF.ptext [] false kr []) eq_refl eq_refl) eq_refl Ga) as (b & Sb & Ab & Eb & Ob).
  assert (Gc : Gets 2 (w_ev w) (w_cl w) (m_cl (w_px w)) [0] b WF.u2 (page_ [] WF.ptext true WF.kz [Closed]) o).
  { eapply gets_on; [refine (side_r 2 _ _ _ _ T0 _ _ _ (WF.gave [] WF.ptext false kr []) _ _ _ _ Ab _ (Cov (WF.gave [] WF.ptext false kr []) eq_refl eq_refl) Ga)|].
    { pose proof (NSend cdp (Obj WF.line1 false true true [] false false WF.line0 None WF.cz) None WF.ptext [] WF.cz [] false kr [] [OutEv 0 true WF.ptext Whole] [] Nx) as Y. rewrite app_nil_r in Y. exact Y. }
    intros v1 Nv1. eapply gets_on; [refine (side_r 2 _ _ _ _ T0 _ _ _ (WF.gave [] WF.ptext false (final kr false (k_open kr)) []) _ _ _ _ Nv1 _ ltac:(apply Cov; reflexivity) Ga)|].
    { apply NFinResp; [reflexivity|discriminate|discriminate]. }
    intros v2 Nv2. eapply gets_on; [refine (side_r 2 _ _ _ _ T0 _ _ _ (WF.gave [] WF.ptext false WF.kz []) _ _ _ _ Nv2 _ (Cov (WF.gave [] WF.ptext false WF.kz []) eq_refl eq_refl) Ga); apply NLinger; reflexivity|].
    intros v3 Nv3. eapply gets_on; [refine (side_r 2 _ _ _ _ T0 _ _ _ (WF.gave [] WF.ptext true WF.kz [Closed]) _ _ _ _ Nv3 _ (Cov (WF.gave [] WF.ptext true WF.kz [Closed]) eq_refl eq_refl) Ga); apply NShut|].
    intros v4 Nv4. assert (B : HFConn.Begins WF.ptext (s_wire (X.p_n (page_ [] WF.ptext true WF.kz [Closed])))) by (exists []; rewrite app_nil_r; reflexivity).
    eapply gets_on; [apply (client_r 2 _ _ _ _ _ _ _ _ (XcArrive WF.ptext) Nv4); [|exact B|reflexivity]|].
    { apply ks; [reflexivity|split; [reflexivity|discriminate]|exact Logic.I]. }
    intros v5 Nv5. unfold WF.u2. change [XcArrive WF.ptext; XcRead 0 WF.rsc 0 (len WF.ptext) true MClosed] with ([XcArrive WF.ptext] ++ [XcRead 0 WF.rsc 0 (len WF.ptext) true MClosed]). rewrite app_assoc.
    apply (client_r 2 _ _ _ _ _ _ _ _ (XcRead 0 WF.rsc 0 (len WF.ptext) true MClosed) Nv5); [|exact B|reflexivity].
    apply ks; [reflexivity| |].
    - split; [left; reflexivity|]. exists WF.rqc, [], CClose. split; [reflexivity|]. split; [exact (WF.readsc ro)|]. split; vm_compute; reflexivity.
    - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists WF.rqc, []. split; [reflexivity|vm_compute; reflexivity]. }
  destruct Gc as (c & Sc & Ac). pose proof (at_px _ _ _ _ _ _ _ _ _ Aa) as Pa.
  assert (Qa : m_cl (w_px a) 2 = Cl n1 None []) by (destruct (m_cl (w_px a) 2) as [x y z] eqn:Q; unfold as_one in Pa; rewrite Q in Pa; cbn [q_n q_tx q_src] in Pa; congruence).
  exists a, b, c. split; [exact Sa|]. split; [exact Sb|]. split; [exact Sc|]. split; [split; [exact (at_ev _ _ _ _ _ _ _ _ _ Aa)|split; [exact Qa|exact (f_equal X.p_cs Pa)]]|].
  split; [|split; [exact Ob|split; [rewrite Eb; reflexivity|exact Ac]]].
  exists (WF.gave WF.ptext [] false kr []). rewrite Qa. cbn [q_n q_tx q_src]. split; [exact La|]. split; [exact N9|]. split; [reflexivity|]. rewrite Eb. rewrite (f_equal X.p_cs Pa : m_cs (w_px a) = [first_]). reflexivity.
Qed.
Lemma versioned_at K w E0 C0 Q0 W0 v t p o : (forall k, PW.Versioned (side_ w k)) -> Q0 = m_cl (w_px w) -> PW.Versioned (X.p_n p) -> At K E0 C0 Q0 W0 v t p o -> forall k, PW.Versioned (side_ v k).
Proof.
  intros V -> Vp A k. destruct (Nat.eq_dec k K) as [->|N]; [|rewrite (proj2 (proj2 (at_rest _ _ _ _ _ _ _ _ _ A k N))); apply V].
  change (q_n (m_cl (w_px v) K)) with (X.p_n (as_one (w_px v) K)). rewrite (at_px _ _ _ _ _ _ _ _ _ A). exact Vp.
Qed.
Theorem beside_a_refusal_near : exists h n0 n1 n2 M, hist h M /\ n0 <= n1 /\ n1 < n2 /\ n2 <= M /\
  (* client 0 has its response; its connection to the origin is open and free *)
  (w_ev (h n0) 0 = tA /\ m_cs (w_px (h n0)) = [first_] /\ made (h n0) 0 0 (Passed 0 0 0)) /\
  (* before the refusal: the request of client 2 has come, and no answer is there *)
  (w_ev (h n1) 2 = WF.u1 /\ (forall i x, ~ made (h n1) 2 i x)) /\
  (* the refusal: a page of the proxy, no connection used, the origin as it was *)
  (Refuses cdp (w_px (h n1)) 2 (w_px (h (Datatypes.S n1))) /\ made (h (Datatypes.S n1)) 2 0 Self /\ m_cs (w_px (h (Datatypes.S n1))) = [first_] /\ w_or (h (Datatypes.S n1)) = w_or (h n1)) /\
  (* client 2 has read the page and its side is closed; client 1 has done nothing so far *)
  (w_ev (h n2) 2 = WF.u2 /\ s_shut (side_ (h n2) 2) = true /\ w_ev (h n2) 1 = [] /\ m_cs (w_px (h n2)) = [first_]) /\
  (* client 1 has used the connection, and each answer has its own maker *)
  (w_ev (h M) 1 = tB /\ m_cs (w_px (h M)) = [both a2'] /\ m_who (w_px (h M)) 0 = [0; 1] /\ s_resp (w_or (h M) 0) = both_given /\
   made (h M) 0 0 (Passed 0 0 0) /\ made (h M) 1 0 (Passed 0 1 1) /\ made (h M) 2 0 Self /\ w_ev (h M) 2 = WF.u2) /\
  (* for the latest model ([OldTwo]) *)
  (forall k, Near (side_ (h M) k)) /\ Near (w_or (h M) 0) /\ forall k, In (w_ev (h M) k) [[]; tA; tB; WF.u2].
Proof.
  destruct first_done as (h0 & n0 & A & o & H0 & F0). destruct (before_ A _ o F0) as (a & b & c & Sa & Sb & Sc & (A1 & A2 & A3) & Rf & Ob & Cb & Ac).
  destruct (hist_on _ _ _ H0 Sa) as (h1 & n1 & H1 & L1 & E1 & E1'). rewrite <- E1' in Sb. destruct (hist_on _ _ _ H1 (star_one _ _ _ Sb)) as (h2 & m2 & H2 & L2 & E2 & E2').
  (* the step of the refusal is one step *)
  set (g := fun n => if n <=? n1 then h1 n else b). assert (Hg : hist g (Datatypes.S n1)).
  { destruct H1 as [I G]. split; [unfold g; cbn; destruct (Nat.leb_spec 0 n1); [exact I|lia]|]. intros n Ln. unfold g. destruct (Nat.leb_spec n n1); [|lia]. destruct (Nat.leb_spec (Datatypes.S n) n1); [exact (G n ltac:(lia))|]. assert (n = n1) as -> by lia. exact Sb. }
  assert (Gb : g (Datatypes.S n1) = b) by (unfold g; destruct (Nat.leb_spec (Datatypes.S n1) n1); [lia|reflexivity]). assert (Gl : forall n, n <= n1 -> g n = h1 n) by (intros n Ln; unfold g; destruct (Nat.leb_spec n n1); [reflexivity|lia]).
  clear h2 m2 H2 L2 E2 E2'. rewrite <- Gb in Sc. destruct (hist_on _ _ _ Hg Sc) as (h3 & n2 & H3 & L3 & E3 & E3').
  (* client 1 *)
  destruct (fi_rest _ _ _ F0 1 ltac:(discriminate)) as (R1 & R2 & R3). pose proof (at_rest _ _ _ _ _ _ _ _ _ Ac) as Rest.
  assert (Bc : Basic_r cdp cdr hostb c) by (rewrite <- E3'; exact (basic_wide _ _ _ _ _ _ n2 H3 (le_n _))).
  assert (Mc : m_cs (w_px c) = [first_]) by exact (f_equal X.p_cs (at_px _ _ _ _ _ _ _ _ _ Ac)).
  assert (Wc : m_who (w_px c) 0 = [0]).
  { destruct (at_who _ _ _ _ _ _ _ _ _ Ac) as (l & El). pose proof (po_who _ _ (wide_all _ _ _ (br_px _ _ _ _ Bc)) 0) as Q. rewrite El, length_app, repeat_length in Q. unfold asked_on in Q. rewrite Mc in Q. change (1 + l = 1) in Q. assert (l = 0) as -> by lia. exact El. }
  destruct (fi_or _ _ _ F0) as (F10 & (l & G & Eo & _)). destruct (fi_next _ _ _ F0) as (ob & Oz & Ow & Or & Neo). destruct (fi_side _ _ _ F0) as (_ & _ & Ta & Ia).
  assert (Nw : Now A (w_ev c) (w_cl c) (m_cl (w_px c)) c [] (X.P s0 [first_] None []) o).
  { destruct (Rest 0 ltac:(discriminate)) as (X1 & X2 & X3). destruct (Rest 1 ltac:(discriminate)) as (Y1 & Y2 & Y3). split; auto.
    - rewrite X1. exact (fi_ev _ _ _ F0).
    - rewrite X2. exact (fi_cl _ _ _ F0).
    - rewrite X3. exact (fi_px _ _ _ F0).
    - congruence.
    - rewrite Y2, R2. reflexivity.
    - unfold as_one. rewrite Y3, R3, Mc. reflexivity.
    - exact (at_or _ _ _ _ _ _ _ _ _ Ac).
    - exists 0. exact Wc. }
  assert (Tr : forall k, q_tx (m_cl (w_px c) k) = None).
  { intros k. destruct (Nat.eq_dec k 2) as [->|N2]; [exact (f_equal X.p_tx (at_px _ _ _ _ _ _ _ _ _ Ac))|]. rewrite (proj2 (proj2 (Rest k N2))). destruct k as [|k]; [rewrite (fi_px _ _ _ F0); exact Ta|]. rewrite (proj2 (proj2 (fi_rest _ _ _ F0 (Datatypes.S k) ltac:(discriminate)))). reflexivity. }
  destruct (second_exchange ro lv A _ _ _ Ta Tr c o ob Nw ltac:(rewrite Eo; reflexivity) Oz Ow) as (n' & (w3 & S3 & N3) & _ & W3 & _ & Ne1).
  assert (Vc : forall k, PW.Versioned (side_ c k)) by (refine (versioned_at 2 (h0 n0) _ _ _ _ _ _ _ _ (fi_ver _ _ _ F0) eq_refl _ Ac); intros x v E Ha; injection E as <-; discriminate Ha).
  destruct (old_steps c w3 Vc S3) as (S4 & _). rewrite <- E3' in S4. destruct (hist_on _ _ _ H3 S4) as (h & M & H & L4 & E4 & E4').
  exists h, n0, n1, n2, M. split; [exact H|]. do 2 (split; [lia|]). split; [exact L4|].
  rewrite (E4 n0) by lia. rewrite (E4 n1) by lia. rewrite (E4 (Datatypes.S n1)) by lia. rewrite (E4 n2) by lia. rewrite (E3 n0), (E3 n1), (E3 (Datatypes.S n1)) by lia. rewrite Gb, (Gl n0), (Gl n1), (E1 n0) by lia. rewrite E1', E3', E4'.
  assert (Md : forall v, In (0, Some (0, 0)) (q_src (m_cl (w_px v) 0)) -> (exists u, nth_error (m_cs (w_px v)) 0 = Some u /\ nth_error (X.u_rd u) 0 = Some rd1) -> made v 0 0 (Passed 0 0 0)) by (intros v I (u & U & D); split; [exact I|]; exists u, rd1; auto).
  assert (Sb2 : q_src (m_cl (w_px b) 2) = [(0, None)]) by (destruct Rf as (x & _ & _ & _ & ->); rewrite after_at, A2; reflexivity).
  assert (Mw : m_cs (w_px w3) = [both a2']) by exact (f_equal X.p_cs (nw_px _ _ _ _ _ _ _ _ N3)).
  assert (S1 : q_src (m_cl (w_px w3) 1) = [(0, Some (0, 1))]) by exact (f_equal X.p_src (nw_px _ _ _ _ _ _ _ _ N3)).
  destruct (nw_rest _ _ _ _ _ _ _ _ N3 2 ltac:(lia)) as (Z1 & _ & Z3).
  split; [split; [exact (fi_ev _ _ _ F0)|split; [exact (fi_cs _ _ _ F0)|apply Md; [rewrite (fi_px _ _ _ F0); exact Ia|rewrite (fi_cs _ _ _ F0); exists first_; auto]]]|].
  split; [split; [exact A1|intros i [|x1 x2 x3]; cbn [made_by]; rewrite A2; [intros []|intros ([] & _)]]|].
  split; [split; [exact Rf|split; [cbn [made_by]; rewrite Sb2; left; reflexivity|split; [exact Cb|exact Ob]]]|].
  split; [split; [exact (at_ev _ _ _ _ _ _ _ _ _ Ac)|split; [exact (f_equal (fun p => s_shut (X.p_n p)) (at_px _ _ _ _ _ _ _ _ _ Ac))|split; [rewrite (proj1 (Rest 1 ltac:(discriminate))); exact R1|exact Mc]]]|].
  assert (Nr : (forall k, Near (side_ w3 k)) /\ Near (w_or w3 0) /\ forall k, In (w_ev w3 k) [[]; tA; tB; WF.u2]).
  { split; [|split; [rewrite (nw_or _ _ _ _ _ _ _ _ N3); exact Neo|]].
  2: { intros [|[|k]]; [rewrite (nw_ev0 _ _ _ _ _ _ _ _ N3); cbn; auto|rewrite (nw_ev _ _ _ _ _ _ _ _ N3); cbn; auto|]. rewrite (proj1 (nw_rest _ _ _ _ _ _ _ _ N3 (Datatypes.S (Datatypes.S k)) ltac:(lia))). destruct k as [|k]; [rewrite (at_ev _ _ _ _ _ _ _ _ _ Ac); cbn; auto|].
       rewrite (proj1 (Rest (Datatypes.S (Datatypes.S (Datatypes.S k))) ltac:(lia))), (proj1 (fi_rest _ _ _ F0 (Datatypes.S (Datatypes.S (Datatypes.S k))) ltac:(lia))). left. reflexivity. }
  intros [|[|k]]; unfold side_.
  - rewrite (nw_px0 _ _ _ _ _ _ _ _ N3). exact (fi_near _ _ _ F0).
  - change (Near (X.p_n (as_one (w_px w3) 1))). rewrite (nw_px _ _ _ _ _ _ _ _ N3). exact Ne1.
  - rewrite (proj2 (proj2 (nw_rest _ _ _ _ _ _ _ _ N3 (Datatypes.S (Datatypes.S k)) ltac:(lia)))). destruct k as [|k].
    + change (Near (X.p_n (as_one (w_px c) 2))). rewrite (at_px _ _ _ _ _ _ _ _ _ Ac). near.
    + rewrite (proj2 (proj2 (Rest (Datatypes.S (Datatypes.S (Datatypes.S k))) ltac:(lia)))), (proj2 (proj2 (fi_rest _ _ _ F0 (Datatypes.S (Datatypes.S (Datatypes.S k))) ltac:(lia)))). exact near0. }
  split; [|exact Nr].
  split; [exact (nw_ev _ _ _ _ _ _ _ _ N3)|]. split; [exact Mw|]. split.
  { assert (Bw : Basic_r cdp cdr hostb w3) by (rewrite <- E4'; exact (basic_wide _ _ _ _ _ _ M H (le_n _))). destruct (nw_who _ _ _ _ _ _ _ _ N3) as (l1 & El). pose proof (po_who _ _ (wide_all _ _ _ (br_px _ _ _ _ Bw)) 0) as Q. rewrite El in Q. cbn [len] in Q. rewrite repeat_length in Q. unfold asked_on in Q. rewrite Mw in Q. change (Datatypes.S l1 = 2) in Q. injection Q as ->. exact El. }
  split; [rewrite (nw_or _ _ _ _ _ _ _ _ N3); exact Or|].
  split; [apply Md; [rewrite (nw_px0 _ _ _ _ _ _ _ _ N3); exact Ia|rewrite Mw; eexists; split; reflexivity]|].
  split; [cbn [made_by]; rewrite S1, Mw; split; [left; reflexivity|eexists _, rd2; repeat split]|].
  split; [cbn [made_by]; rewrite Z3; rewrite (f_equal X.p_src (at_px _ _ _ _ _ _ _ _ _ Ac) : q_src (m_cl (w_px c) 2) = [(0, None)]); left; reflexivity|].
  rewrite Z1. exact (at_ev _ _ _ _ _ _ _ _ _ Ac).
Qed.
Theorem beside_a_refusal : exists h n0 n1 n2 M, hist h M /\ n0 <= n1 /\ n1 < n2 /\ n2 <= M /\
  (* client 0 has its response; its connection to the origin is open and free *)
  (w_ev (h n0) 0 = tA /\ m_cs (w_px (h n0)) = [first_] /\ made (h n0) 0 0 (Passed 0 0 0)) /\
  (* before the refusal: the request of client 2 has come, and no answer is there *)
  (w_ev (h n1) 2 = WF.u1 /\ (forall i x, ~ made (h n1) 2 i x)) /\
  (* the refusal: a page of the proxy, no connection used, the origin as it was *)
  (Refuses cdp (w_px (h n1)) 2 (w_px (h (Datatypes.S n1))) /\ made (h (Datatypes.S n1)) 2 0 Self /\ m_cs (w_px (h (Datatypes.S n1))) = [first_] /\ w_or (h (Datatypes.S n1)) = w_or (h n1)) /\
  (* client 2 has read the page and its side is closed; client 1 has done nothing so far *)
  (w_ev (h n2) 2 = WF.u2 /\ s_shut (side_ (h n2) 2) = true /\ w_ev (h n2) 1 = [] /\ m_cs (w_px (h n2)) = [first_]) /\
  (* client 1 has used the connection, and each answer has its own maker *)
  (w_ev (h M) 1 = tB /\ m_cs (w_px (h M)) = [both a2'] /\ m_who (w_px (h M)) 0 = [0; 1] /\ s_resp (w_or (h M) 0) = both_given /\
   made (h M) 0 0 (Passed 0 0 0) /\ made (h M) 1 0 (Passed 0 1 1) /\ made (h M) 2 0 Self /\ w_ev (h M) 2 = WF.u2).
Proof.
  destruct beside_a_refusal_near as (h & n0 & n1 & n2 & M & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & _). exists h, n0, n1, n2, M. auto 12.
Qed.

(** ** A client whose request the origin refuses (D1-03) *)
Definition up : bytes := RL_.up. Definition some : bytes := RL_.some.
Definition eb : bytes := RR.epage.
Definition a2L : X.att := X.Att 0 (len up1) up.
Definition wireL : bytes := up1 ++ up.
Definition rdL (e : option nat) : X.rd := X.Rd n1 e true 1.
Definition ucL (g : list Z) (used : nat) (rds : list X.rd) (op : bool) : X.uconn := X.Uc g used wireL op [a1; a2L] rds.
Definition shutL : X.uconn := ucL (octz (wdown ++ eb)) (n1 + len eb) [rd1; rdL (Some (n1 + len eb))] false.
Definition e1 : out_ev := OutEv 0 true wdown Whole.
Definition eO : out_ev := OutEv 1 true eb Whole.
Lemma some_up : some ++ RR.rest = up. Proof. apply RR.some_rest. Qed.
Lemma some_short : len some < len up. Proof. apply Nat.ltb_lt. vm_compute. reflexivity. Qed.
Lemma octz_len x : len (octz x) = len x. Proof. apply length_map. Qed.
Lemma octz_up : ur1 ++ octz some = octz (up1 ++ some). Proof. unfold octz. rewrite map_app. f_equal. Qed.
Lemma coverL (n : st) : s_got n = ur1 ++ octz some -> (lost (s_octs n) <= Z.of_nat (len RR.rest))%Z -> covers_down n wireL.
Proof.
  intros G L. unfold wireL. split; [exists (octz RR.rest); rewrite G, octz_up, <- some_up; unfold octz; rewrite <- map_app, <- app_assoc; reflexivity|].
  unfold read_to. rewrite G, octz_up, octz_len, <- some_up, !length_app. lia.
Qed.
(** The body of the page is under way, for client 1 alone; its length is known. *)
Definition At_page (w : world) : Prop := (exists x cl, q_tx (m_cl (w_px w) 1) = Some x /\ X.t_ph x = X.TBody 0 (X.FLen 2) X.Plain cl) /\ forall j, j <> 1 -> q_tx (m_cl (w_px w) j) = None.
Lemma refused_second A w o : First w A o -> exists a b c d, star Step w a /\ Step a b /\ star Step b c /\ star Step c d /\
  (* before *)
  (w_ev a 1 = OF.u1 /\ q_src (m_cl (w_px a) 1) = [] /\ q_tx (m_cl (w_px a) 1) = Some (X.Tx 0 up (len up) (X.THead 0 true)) /\ m_cs (w_px a) = [ucL (octz wdown) n1 [rd1] true] /\ s_resp (w_or a 0) = [e1]) /\
  (* the refusal *)
  (last cdr (w_or a 0) (w_or b 0) /\ w_px b = w_px a /\ s_resp (w_or b 0) = [e1; eO]) /\
  (* the head of the answer *)
  (w_ev c 1 = OF.u1 /\ q_src (m_cl (w_px c) 1) = [(0, Some (0, 1))] /\ m_cs (w_px c) = [ucL (octz (wdown ++ eb)) (n1 + X.uh_len RR.ehead) [rd1; rdL None] true] /\ s_resp (side_ c 1) = [OutEv 0 true RR.pdown Open] /\ s_shut (w_or c 0) = true) /\
  At_page c /\
  (* the end *)
  (w_ev d 1 = OF.u2 /\ q_src (m_cl (w_px d) 1) = [(0, Some (0, 1))] /\ q_tx (m_cl (w_px d) 1) = None /\ m_cs (w_px d) = [shutL] /\ s_resp (side_ d 1) = [OutEv 0 true RR.ptext Whole] /\ s_wire (side_ d 1) = RR.ptext /\
   s_resp (w_or d 0) = [e1; eO] /\ s_shut (w_or d 0) = true /\ (exists l, m_who (w_px d) 0 = 0 :: repeat 1 l) /\ m_cl (w_px d) 0 = A /\ w_ev d 0 = tA /\
   Near (side_ d 1) /\ Near (w_or d 0) /\ forall k, 1 < k -> w_ev d k = [] /\ m_cl (w_px d) k = Cl s0 None []) /\
  (* or else the origin lingers, and closes after nginx has closed *)
  (exists y z, star Step b y /\ star Step y z /\ At_page y /\ m_cs (w_px y) = [ucL (octz (wdown ++ eb)) (n1 + X.uh_len RR.ehead) [rd1; rdL None] true] /\
   w_ev z 1 = OF.u2 /\ q_src (m_cl (w_px z) 1) = [(0, Some (0, 1))] /\ m_cs (w_px z) = [shutL] /\ s_resp (side_ z 1) = [OutEv 0 true RR.ptext Whole] /\
   s_resp (w_or z 0) = [e1; eO] /\ s_shut (w_or z 0) = false /\ k_ling (s_ctl (w_or z 0)) = true /\ s_out (w_or z 0) = [] /\ (exists l, m_who (w_px z) 0 = 0 :: repeat 1 l) /\ m_cl (w_px z) 0 = A /\ w_ev z 0 = tA /\
   Near (side_ z 1) /\ Near (w_or z 0) /\ forall k, 1 < k -> w_ev z k = [] /\ m_cl (w_px z) k = Cl s0 None []).
Proof.
  intros F. destruct (fi_rest _ _ _ F 1 ltac:(discriminate)) as (R1 & R2 & R3). destruct F as [F1 F2 F3 (F4 & F5 & F6 & F7) F8 F9 (F10 & (lo & G & Eo & LG)) _ F11 F12].
  assert (T0 : forall k, k <> 1 -> q_tx (m_cl (w_px w) k) = None) by (intros [|k] _; [rewrite F3; exact F6|rewrite (proj2 (proj2 (F11 (Datatypes.S k) ltac:(discriminate)))); reflexivity]).
  pose proof (at_self w 1 [0] ltac:(rewrite R1, R2; reflexivity) ltac:(exists 0; exact F9)) as A0. rewrite R1, F10 in A0. replace (as_one (w_px w) 1) with (X.P s0 [first_] None []) in A0 by (unfold as_one; rewrite R3, F8; reflexivity).
  destruct long_read as (m2 & s2 & C2). set (b2 := start_in [] lreq fresh0) in *.
  destruct (serve ck1 ck2 _ _ _ _ _ _ _ _ _ _ _ b2 lreq None lreq [] [] [] [] C2) as (F2' & P2). pose proof (zs2_app _ _ _ _ _ (begin_first ck1 ck2 lreq) P2) as P2'. clear P2. cbn [app] in P2'. set (l2 := Life b2 m2 s2 lreq lreq) in *. set (o2 := Obj s2 true false false [] false true b2 (Some m2) lreq) in *.
  assert (L2 : lost F2' = 0%Z) by exact (zs2_lost _ _ _ _ P2' eq_refl).
  destruct (r1_end _ _ _ _ _ _ _ _ _ _ _ C2) as (ou & En).
  assert (T2 : X.up_text zsb o2 up).
  { exists RL_.gline. split; [exact (r1_line _ _ _ _ _ _ _ _ _ _ _ C2)|]. unfold X.up_head, X.up_len, X.body_octs, X.body_chunked. cbn [o2 o_c o_at]. rewrite (proj2 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C2)), (proj1 (r1_cl _ _ _ _ _ _ _ _ _ _ _ C2)), (r1_ls _ _ _ _ _ _ _ _ _ _ _ C2), (r1_at _ _ _ _ _ _ _ _ _ _ _ C2). unfold stands. rewrite En. vm_compute. reflexivity. }
  match type of P2' with zs2 _ _ _ ?n => set (nc := n) in * end.
  assert (Cq : lreq = octz (c_out (kof OF.u1))) by (change (c_out (kof OF.u1)) with OF.cbytes; rewrite <- OF.cbytes_is; vm_compute; reflexivity).
  assert (Cn : forall n, s_got n = lreq -> lost (s_octs n) = 0%Z -> covers_down n (c_out (kof OF.u1))) by (intros [c1 x1 y1 z1 g1 v1 t1 k1 l1 E1' F1'] Eg El; cbn in Eg, El; subst g1; apply cover_flat; [exact Cq|exact El]).
  assert (Vs : forall n ob_, s_cur n = Some ob_ -> o_c ob_ = s2 -> ~ PW.ServesNine n) by (intros n x E1' E2' (y & v & Y1 & _ & Y2); rewrite E1' in Y1; injection Y1 as <-; rewrite E2', En in Y2; discriminate Y2).
  set (us := ucL).
  assert (Gw : exists z, octz wdown = octz wdown ++ z) by (exists []; now rewrite app_nil_r).
  assert (Ga : exists z, octz (s_wire o) = octz wdown ++ z) by (rewrite Eo; exact Gw).
  assert (Nu : up <> []) by (intros Eu; apply (f_equal (@len byte)) in Eu; revert Eu; pose proof some_short as Q; cbn [len]; lia).
  set (pa := X.P nc [us (octz wdown) n1 [rd1] true] (Some (X.Tx 0 up (len up) (X.THead 0 true))) []).
  destruct long_declined as (hh & qh & lh & trh & sh & Q & Rf & E2). cbv zeta in Q, Rf. set (sr := St (PHead hh) qh lh trh) in *.
  set (og := ur1 ++ octz some).
  set (oa := N (Some (Obj sr false true false [] false false (anew um1) None ur1)) (Some uk1) [] false og wdown false c0 [lo] [e1] G).
  assert (G0 : (lost G <= Z.of_nat (len RR.rest))%Z) by (rewrite LG; lia).
  (* the request, up to the refusal *)
  assert (Gt : Gets 1 (w_ev w) (w_cl w) (m_cl (w_px w)) [0] w OF.u1 pa oa).
  { eapply gets_on; [apply (client_r 1 _ _ _ _ _ _ _ _ (XcStart 0 OF.rqc OF.cbytes 0) A0); [|eexists; reflexivity|reflexivity]|].
    { apply ks; [reflexivity|cbn; repeat split; auto using always; exact OF.textc|cbn; repeat split; exact OF.textc]. }
    intros v1 Nv1. eapply gets_on; [apply (client_r 1 _ _ _ _ _ _ _ _ (XcWrite OF.cbytes) Nv1); [|eexists; reflexivity|reflexivity]|].
    { apply ks; [reflexivity|split; [left; reflexivity|exists []; vm_compute; reflexivity]|exists []; vm_compute; reflexivity]. }
    intros v2 Nv2. change (([] ++ [XcStart 0 OF.rqc OF.cbytes 0]) ++ [XcWrite OF.cbytes]) with OF.u1 in Nv2.
    eapply gets_on; [exact (sides_r 1 _ _ _ _ T0 _ _ _ _ _ _ _ _ Nv2 P2' ltac:(apply Cn; [reflexivity|exact L2]) Ga)|]. intros v3 Nv3.
    eapply gets_on; [eapply (px_goes_r 1 _ _ _ _ T0 _ _ _ _ _ first_ Nv3); [apply PW.WBase; [eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact T2]|intros _; apply unmoved]|exact ltac:(apply Cn; [reflexivity|exact L2])|reflexivity|exact Ga]|]. intros v4 Nv4.
    eapply gets_on; [apply (px_goes_r 1 _ _ _ _ T0 _ _ _ _ _ (X.Uc (octz wdown) n1 up1 true [a1; a2L] [rd1]) Nv4 (PW.WBase _ _ _ _ (X.PReuse cdp zsb nc [first_] [] 0 up 0 first_ eq_refl eq_refl eq_refl) (fun _ => unmoved _))); [exact ltac:(apply Cn; [reflexivity|exact L2])|reflexivity|exact Ga]|]. intros v5 Nv5.
    eapply gets_on; [apply (px_goes_r 1 _ _ _ _ T0 _ _ _ _ _ (us (octz wdown) n1 [rd1] true) Nv5 (PW.WBase _ _ _ _ (X.PWrite cdp zsb nc [X.Uc (octz wdown) n1 up1 true [a1; a2L] [rd1]] [] 0 up 0 (X.THead 0 true) 0 _ up eq_refl eq_refl eq_refl Nu (starts_refl _)) (fun _ => unmoved _))); [exact ltac:(apply Cn; [reflexivity|exact L2])|reflexivity|exact Ga]|]. intros v6 Nv6.
    change (At 1 (w_ev w) (w_cl w) (m_cl (w_px w)) [0] v6 OF.u1 pa o) in Nv6. rewrite Eo in Nv6.
    refine (or_sides_r 1 _ _ _ _ _ _ pa _ _ oa Nv6 eq_refl _ (coverL oa eq_refl G0)).
    exact (zs2_app _ _ _ _ _ (begin_next uk1 uk2 um1 (octz some) ur1 wdown uk1 [lo] [e1] G eq_refl eq_refl eq_refl eq_refl) (zs2_read uk1 uk2 _ _ true false [] false false (anew um1) None ur1 (Some uk1) [] og wdown false [lo] [e1] G Q)). }
  destruct Gt as (a & Sa & Aa).
  (* the refusal *)
  set (ob := Obj sh false true true [] false false (anew um1) None ur1). assert (Ne : eb <> []) by discriminate.
  set (om := fun ou wr k (b : bool) Fo => N (Some ob) (Some uk1) ou b og wr false k [lo] [e1; eO] Fo).
  assert (La : last cdr oa (om eb wdown kr false G)).
  { exact (LRefuse cdr sr sh 400 false false false (anew um1) None ur1 (Some uk1) [] og wdown false [lo] [e1] G eb [] (RN.refuser 400) Rf (RN.refuser_ok 400 ltac:(lia)) eq_refl ltac:(cbn; lia) eq_refl eq_refl Ne ltac:(vm_compute; reflexivity)). }
  destruct (or_r 1 _ _ _ _ _ _ pa _ _ _ Aa eq_refl (NR.WLast _ _ _ _ La) (coverL (om eb wdown kr false G) eq_refl G0)) as (b & Sb & Ab & Eb).
  (* the origin closes *)
  set (k2 := lingers (final kr false (k_open kr))). set (fr := (Z.of_nat (len og) + lost G)%Z). set (Fz := (G ++ [Lost fr (Z.of_nat (len wireL))]) ++ [Closed]). set (oz := om [] (wdown ++ eb) k2 true Fz).
  assert (Lr : Z.of_nat (len wireL) = (fr + Z.of_nat (len RR.rest))%Z) by (unfold fr, og, wireL; rewrite LG, octz_up, octz_len, <- some_up, !length_app; lia).
  assert (Rp : (0 < Z.of_nat (len RR.rest))%Z) by (pose proof some_short as Q1; rewrite <- some_up, length_app in Q1; lia).
  assert (Ll : lost (G ++ [Lost fr (Z.of_nat (len wireL))]) = Z.of_nat (len RR.rest)) by (rewrite lost_app, LG, Lr; generalize fr (Z.of_nat (len RR.rest)); intros x y; unfold lost; cbn [fold_right]; lia).
  destruct RR.ehead_ok as (H1 & H2 & H3 & H4). destruct RR.pdown_ok as (D1 & D2 & D3). set (hl := X.uh_len RR.ehead) in *.
  assert (Ge : exists z, octz (s_wire oz) = octz (wdown ++ eb) ++ z) by (exists []; now rewrite app_nil_r).
  set (n2 := N (Some (Obj s2 true false true [] true true b2 (Some m2) lreq)) None RR.pdown false lreq [] false kback [l2] [OutEv 0 true RR.pdown Open] F2').
  set (n3 := N (Some (Obj s2 true false true RN.page false true b2 (Some m2) lreq)) None RR.pdown false lreq [] false kback [l2] [OutEv 0 true (RR.pdown ++ RN.page) Whole] F2').
  set (n4 := N (Some (Obj s2 true false true [] false true b2 (Some m2) lreq)) None (RR.pdown ++ RN.page) false lreq [] false kback [l2] [OutEv 0 true (RR.pdown ++ RN.page) Whole] F2').
  set (n5 := N (Some (Obj s2 true false true [] false true b2 (Some m2) lreq)) None [] false lreq (RR.pdown ++ RN.page) false kback [l2] [OutEv 0 true (RR.pdown ++ RN.page) Whole] F2').
  set (sr2 := [(0, Some (0, 1))]). set (ug := octz (wdown ++ eb)).
  set (pc := X.P n2 [us ug (n1 + hl) [rd1; rdL None] true] (Some (X.Tx 0 up (len up) (X.TBody 0 (X.FLen 2) X.Plain true))) sr2).
  set (oy := om [] (wdown ++ eb) k2 false (G ++ [Lost fr (Z.of_nat (len wireL))])).
  assert (Gy : exists z, octz (s_wire oy) = octz (wdown ++ eb) ++ z) by (exists []; now rewrite app_nil_r).
  assert (Gl : Gets 1 (w_ev w) (w_cl w) (m_cl (w_px w)) [0] b OF.u1 pa oy).
  { refine (or_sides_r 1 _ _ _ _ _ _ pa _ _ oy Ab eq_refl _ _).
    { refine (ZtS _ _ _ (om [] (wdown ++ eb) k2 false G) _ (ZtS _ _ _ (om [] (wdown ++ eb) (final kr false (k_open kr)) false G) _ (ZtS _ _ _ (om [] (wdown ++ eb) kr false G) _ (ZtS _ _ _ (om eb wdown kr false G) _ (Zt0 _ _ _) _) _) _) _).
      { pose proof (NSend cdr ob (Some uk1) eb [] og wdown false kr [lo] [e1; eO] G Ne) as Y. rewrite app_nil_r in Y. exact Y. }
      { exact (NFinResp cdr sh false true false (anew um1) None ur1 (Some uk1) og (wdown ++ eb) false kr [lo] [e1; eO] G eq_refl ltac:(discriminate) ltac:(discriminate)). }
      { exact (NLinger cdr ob (Some uk1) [] og (wdown ++ eb) false (final kr false (k_open kr)) [lo] [e1; eO] G eq_refl). }
      { exact (NLost cdr ob (Some uk1) [] og (wdown ++ eb) false k2 [lo] [e1; eO] G fr (Z.of_nat (len wireL)) eq_refl ltac:(lia) eq_refl eq_refl). } }
    { apply coverL; [reflexivity|]. unfold oy. cbn [om s_octs]. rewrite Ll. lia. } }
  assert (Page : forall oe v2, At 1 (w_ev w) (w_cl w) (m_cl (w_px w)) [0] v2 OF.u1 pa oe -> (exists z, octz (s_wire oe) = octz (wdown ++ eb) ++ z) -> Gets 1 (w_ev w) (w_cl w) (m_cl (w_px w)) [0] v2 OF.u1 pc oe).
  { clear Ge. intros oe v2 Nv2 Ge.
    (* the proxy reads the page *)
    set (pb := X.P nc [us ug n1 [rd1] true] (Some (X.Tx 0 up (len up) (X.THead 0 true))) []).
    eapply gets_on; [refine (px_goes_r 1 _ _ _ _ T0 _ _ _ _ pb (us ug n1 [rd1] true) Nv2 (PW.WBase _ _ pa pb _ (fun _ => unmoved _)) ltac:(apply Cn; [reflexivity|exact L2]) eq_refl Ge)|].
    { refine (eq_rect _ (X.pstep cdp zsb pa) (X.PRecv cdp _ nc [us (octz wdown) n1 [rd1] true] [] (Some (X.Tx 0 up (len up) (X.THead 0 true))) 0 _ (octz eb) eq_refl eq_refl eq_refl ltac:(discriminate)) _ _). unfold pb. replace ug with (octz wdown ++ octz eb) by (unfold ug, octz; rewrite map_app; reflexivity). reflexivity. }
    intros v3 Nv3. refine (px_goes_r 1 _ _ _ _ T0 _ _ _ _ pc (us ug (n1 + hl) [rd1; rdL None] true) Nv3 (PW.WBase _ _ _ _ _ _) ltac:(apply Cn; [reflexivity|exact L2]) eq_refl Ge).
    - refine (eq_rect _ (X.pstep cdp zsb _) (X.PHead cdp zsb nc n2 [us ug n1 [rd1] true] [] 0 up (len up) 0 true (us ug n1 [rd1] true) RR.ehead (X.Deci (Some 2%Z) false true) RL_.XV.get o2 RL_.gline X.Plain [(n_length, [x32])] false [] [] [] eq_refl _ _ _ H3 eq_refl (r1_meth _ _ _ _ _ _ _ _ _ _ _ C2) (r1_line _ _ _ _ _ _ _ _ _ _ _ C2) eq_refl _ (Forall_nil _) _) _ _); [vm_compute; reflexivity|rewrite H2; discriminate|rewrite H2; discriminate|discriminate| |reflexivity].
      cbv zeta. rewrite (D1 : X.down_head RR.ehead [] [(n_length, [x32])] [] [] (o_keep o2) = RR.pdown). exact (NAnswer RR.pdown [] true s2 false true b2 (Some m2) lreq None [] lreq [] false kback [l2] [] F2' ltac:(discriminate)).
    - intros V. destruct (Vs nc o2 eq_refl eq_refl V). }
  assert (Gc : Gets 1 (w_ev w) (w_cl w) (m_cl (w_px w)) [0] b OF.u1 pc oz).
  { eapply gets_on; [exact Gl|].
    intros v1 Nv1. eapply gets_on; [refine (or_sides_r 1 _ _ _ _ _ _ pa _ _ oz Nv1 eq_refl (ZtS _ _ _ _ _ (Zt0 _ _ _) (NShut cdr _ _ _ _ _ _ _ _ _ _)) (coverL oz eq_refl _))|].
    { cbn [oz om s_octs]. unfold Fz. rewrite lost_app, Ll. cbn. lia. }
    intros v2 Nv2. exact (Page _ _ Nv2 Ge). }
  destruct Gc as (c & Sc & Ac).
  (* the body of the page, and the end *)
  assert (Tail : forall oe c_, At 1 (w_ev w) (w_cl w) (m_cl (w_px w)) [0] c_ OF.u1 pc oe -> (exists z, octz (s_wire oe) = octz (wdown ++ eb) ++ z) -> Gets 1 (w_ev w) (w_cl w) (m_cl (w_px w)) [0] c_ OF.u2 (X.P n5 [shutL] None sr2) oe).
  { clear Ge Ac Sc. intros oe c_ Ac_ Ge. eapply gets_on; [refine (px_goes_r 1 _ _ _ _ T0 _ _ _ _ (X.P n3 [us ug (n1 + len eb) [rd1; rdL (Some (n1 + len eb))] true] (Some (X.Tx 0 up (len up) (X.TDone 0 true))) sr2) (us ug (n1 + len eb) [rd1; rdL (Some (n1 + len eb))] true) Ac_ (PW.WBase _ _ _ _ _ _) ltac:(apply Cn; [reflexivity|exact L2]) eq_refl Ge)|].
    { refine (eq_rect _ (X.pstep cdp zsb pc) (X.PData cdp zsb n2 n3 [us ug (n1 + hl) [rd1; rdL None] true] sr2 0 up (len up) 0 (X.FLen 2) X.Plain true (us ug (n1 + hl) [rd1; rdL None] true) 2 RN.page (X.FLen 0) eq_refl _ _) _ _); [| |vm_compute; reflexivity].
      - replace (X.there (us ug (n1 + hl) [rd1; rdL None] true)) with (octz RN.page) by (vm_compute; reflexivity). exact (X.EatLen 2 (octz RN.page) [] ltac:(discriminate) ltac:(vm_compute; discriminate)).
      - cbv zeta. change (X.piece RN.page Whole n2 n3). apply (X.NPiece RN.page Whole s2 false [] true b2 (Some m2) lreq None RR.pdown lreq [] false kback [l2] [] F2' 0 RR.pdown). left. discriminate. }
    { intros V. destruct (Vs n2 _ eq_refl eq_refl V). }
    intros v1 Nv1. eapply gets_on; [refine (px_goes_r 1 _ _ _ _ T0 _ _ _ _ (X.P n3 [shutL] None sr2) shutL Nv1 (PW.WBase _ _ _ _ (X.PClose cdp zsb n3 [us ug (n1 + len eb) [rd1; rdL (Some (n1 + len eb))] true] sr2 0 up (len up) 0 _ true eq_refl) (fun _ => unmoved _)) ltac:(apply Cn; [reflexivity|exact L2]) eq_refl Ge)|].
    intros v2 Nv2. eapply gets_on; [refine (sides_r 1 _ _ _ _ T0 _ _ _ n5 shutL _ _ _ Nv2 (ZtS _ _ _ n4 _ (ZtS _ _ _ n3 _ (Zt0 _ _ _) _) _) ltac:(apply Cn; [reflexivity|exact L2]) Ge)|].
    { exact (NPass cdp s2 true false true RN.page [] false true b2 (Some m2) lreq None RR.pdown lreq [] false kback [l2] _ F2' ltac:(discriminate)). }
    { exact (NSend cdp (Obj s2 true false true [] false true b2 (Some m2) lreq) None (RR.pdown ++ RN.page) [] lreq [] false kback [l2] _ F2' ltac:(discriminate)). }
    intros v3 Nv3. assert (B : HFConn.Begins RR.ptext (s_wire n5)) by (exists []; rewrite app_nil_r; exact D2).
    eapply gets_on; [apply (client_r 1 _ _ _ _ _ _ _ _ (XcArrive RR.ptext) Nv3); [|exact B|reflexivity]|].
    { apply ks; [reflexivity|split; [reflexivity|discriminate]|exact Logic.I]. }
    intros v4 Nv4. unfold OF.u2. change [XcArrive RR.ptext; XcRead 0 OF.rsc 0 (len RR.ptext) true MSend] with ([XcArrive RR.ptext] ++ [XcRead 0 OF.rsc 0 (len RR.ptext) true MSend]). rewrite app_assoc.
    apply (client_r 1 _ _ _ _ _ _ _ _ (XcRead 0 OF.rsc 0 (len RR.ptext) true MSend) Nv4); [|exact B|reflexivity].
    apply ks; [reflexivity| |].
    - split; [left; reflexivity|]. exists OF.rqc, [], CKeep. split; [reflexivity|]. split; [exact (OF.readsc ro)|]. split; vm_compute; reflexivity.
    - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists OF.rqc, []. split; [reflexivity|vm_compute; reflexivity]. }
  destruct (Tail _ _ Ac Ge) as (d & Sd & Ad). destruct Gl as (x & Sx & Ax). destruct (Page _ _ Ax Gy) as (y & Sy & Ay). destruct (Tail _ _ Ay Gy) as (z & Sz & Az). exists a, b, c, d. do 4 (split; [assumption|]).
  pose proof (at_px _ _ _ _ _ _ _ _ _ Aa) as Pa. pose proof (at_px _ _ _ _ _ _ _ _ _ Ac) as Pc. pose proof (at_px _ _ _ _ _ _ _ _ _ Ad) as Pd.
  pose proof (at_or _ _ _ _ _ _ _ _ _ Aa) as Oa. pose proof (at_or _ _ _ _ _ _ _ _ _ Ab) as Ob. pose proof (at_or _ _ _ _ _ _ _ _ _ Ac) as Oc. pose proof (at_or _ _ _ _ _ _ _ _ _ Ad) as Od.
  split; [split; [exact (at_ev _ _ _ _ _ _ _ _ _ Aa)|split; [exact (f_equal X.p_src Pa)|split; [exact (f_equal X.p_tx Pa)|split; [exact (f_equal X.p_cs Pa)|rewrite Oa; reflexivity]]]]|].
  split; [split; [rewrite Oa, Ob; exact La|split; [exact Eb|rewrite Ob; reflexivity]]|].
  split; [split; [exact (at_ev _ _ _ _ _ _ _ _ _ Ac)|split; [exact (f_equal X.p_src Pc)|split; [exact (f_equal X.p_cs Pc)|split; [exact (f_equal (fun p => s_resp (X.p_n p)) Pc)|rewrite Oc; reflexivity]]]]|]. split; [split; [do 2 eexists; split; [exact (f_equal X.p_tx Pc)|reflexivity]|intros j Nj; rewrite (proj2 (proj2 (at_rest _ _ _ _ _ _ _ _ _ Ac j Nj))); exact (T0 j Nj)]|].
  split.
  2: { pose proof (at_px _ _ _ _ _ _ _ _ _ Ay) as Py. pose proof (at_px _ _ _ _ _ _ _ _ _ Az) as Pz. pose proof (at_or _ _ _ _ _ _ _ _ _ Az) as Oz_. exists y, z. split; [exact (star_app _ _ _ _ Sx Sy)|]. split; [exact Sz|].
    split; [split; [do 2 eexists; split; [exact (f_equal X.p_tx Py)|reflexivity]|intros j Nj; rewrite (proj2 (proj2 (at_rest _ _ _ _ _ _ _ _ _ Ay j Nj))); exact (T0 j Nj)]|]. split; [exact (f_equal X.p_cs Py)|].
    split; [exact (at_ev _ _ _ _ _ _ _ _ _ Az)|]. split; [exact (f_equal X.p_src Pz)|]. split; [exact (f_equal X.p_cs Pz)|]. split; [rewrite <- D2; exact (f_equal (fun p => s_resp (X.p_n p)) Pz)|]. rewrite Oz_. do 4 (split; [reflexivity|]). split; [exact (at_who _ _ _ _ _ _ _ _ _ Az)|].
    split; [rewrite (proj2 (proj2 (at_rest _ _ _ _ _ _ _ _ _ Az 0 ltac:(discriminate)))); exact F3|]. split; [rewrite (proj1 (at_rest _ _ _ _ _ _ _ _ _ Az 0 ltac:(discriminate))); exact F1|].
    split; [change (Near (X.p_n (as_one (w_px z) 1))); rewrite Pz; near|]. split; [near|]. intros k Lk. destruct (at_rest _ _ _ _ _ _ _ _ _ Az k ltac:(lia)) as (Y1 & _ & Y3), (F11 k ltac:(lia)) as (Z1 & _ & Z3). split; congruence. }
  split; [exact (at_ev _ _ _ _ _ _ _ _ _ Ad)|]. split; [exact (f_equal X.p_src Pd)|]. split; [exact (f_equal X.p_tx Pd)|]. split; [exact (f_equal X.p_cs Pd)|]. split; [rewrite <- D2; exact (f_equal (fun p => s_resp (X.p_n p)) Pd)|]. split; [rewrite <- D2; exact (f_equal (fun p => s_wire (X.p_n p)) Pd)|].
  split; [rewrite Od; reflexivity|]. split; [rewrite Od; reflexivity|]. split; [exact (at_who _ _ _ _ _ _ _ _ _ Ad)|]. split; [rewrite (proj2 (proj2 (at_rest _ _ _ _ _ _ _ _ _ Ad 0 ltac:(discriminate)))); exact F3|]. split; [rewrite (proj1 (at_rest _ _ _ _ _ _ _ _ _ Ad 0 ltac:(discriminate))); exact F1|].
  split; [change (Near (X.p_n (as_one (w_px d) 1))); rewrite Pd; near|]. split; [rewrite Od; near|]. intros k Lk. destruct (at_rest _ _ _ _ _ _ _ _ _ Ad k ltac:(lia)) as (Y1 & _ & Y3), (F11 k ltac:(lia)) as (Z1 & _ & Z3). split; congruence.
Qed.
Theorem refused_by_origin_near : exists h n0 n1 n2 M L, hist h M /\ n0 <= n1 /\ n1 < n2 /\ n2 <= M /\
  (* client 0 has its response; its connection to the origin is open and free *)
  (w_ev (h n0) 0 = tA /\ m_cs (w_px (h n0)) = [first_] /\ made (h n0) 0 0 (Passed 0 0 0)) /\
  (* before the refusal: client 1's request is written on that connection, and nobody has made an answer *)
  (w_ev (h n1) 1 = OF.u1 /\ m_cs (w_px (h n1)) = [ucL (octz wdown) PairTwo.n1 [rd1] true] /\ (forall i x, ~ made (h n1) 1 i x)) /\
  (* the refusal: a response of the origin; the proxy knows nothing of it *)
  (NR.last cdr (w_or (h n1) 0) (w_or (h (Datatypes.S n1)) 0) /\ w_px (h (Datatypes.S n1)) = w_px (h n1) /\ s_resp (w_or (h (Datatypes.S n1)) 0) = [e1; eO] /\ (forall i x, ~ made (h (Datatypes.S n1)) 1 i x)) /\
  (* the answer is under way: its head is there and its maker is known *)
  (made (h n2) 1 0 (Passed 0 1 1) /\ s_resp (side_ (h n2) 1) = [OutEv 0 true RR.pdown Open] /\ s_shut (w_or (h n2) 0) = true /\ w_ev (h n2) 1 = OF.u1) /\
  (* the end: client 1 has the answer, and the connection is closed with two requests and two responses *)
  (w_ev (h M) 1 = OF.u2 /\ made (h M) 1 0 (Passed 0 1 1) /\ made (h M) 0 0 (Passed 0 0 0) /\ s_resp (side_ (h M) 1) = [OutEv 0 true RR.ptext Whole] /\ m_cs (w_px (h M)) = [shutL] /\ X.u_open shutL = false /\
   m_who (w_px (h M)) 0 = [0; 1] /\ s_resp (w_or (h M) 0) = [e1; eO] /\ s_shut (w_or (h M) 0) = true) /\
  (* whose each request was: each is request 0 of its client *)
  wlrun cdp zsb (w_px (h M)) L /\ loans 0 L = [(0, 0); (1, 0)] /\
  (* for the latest model ([OldTwo]): at [n2] the connection is open, and client 1 reads a page of two octets from it *)
  (m_cs (w_px (h n2)) = [ucL (octz (wdown ++ eb)) (PairTwo.n1 + X.uh_len RR.ehead) [rd1; rdL None] true] /\ At_page (h n2)) /\
  (forall k, Near (side_ (h M) k)) /\ Near (w_or (h M) 0) /\ forall k, In (w_ev (h M) k) [[]; tA; OF.u2].
Proof.
  destruct first_done as (h0 & n0 & A & o & H0 & F0). destruct (refused_second A _ o F0) as (a & b & c & d & Sa & Sb & Sc & Sd & (A1 & A2 & A3 & A4 & A5) & (B1 & B2 & B3) & (C1 & C2 & C3 & C4 & C5) & C6 & (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & (l & D9) & D10 & D10e & D11 & D12 & D13) & _).
  destruct (hist_on _ _ _ H0 Sa) as (h1 & n1 & H1 & L1 & E1 & E1'). rewrite <- E1' in Sb.
  set (g := fun n => if n <=? n1 then h1 n else b). assert (Hg : hist g (Datatypes.S n1)).
  { destruct H1 as [I G]. split; [unfold g; cbn; destruct (Nat.leb_spec 0 n1); [exact I|lia]|]. intros n Ln. unfold g. destruct (Nat.leb_spec n n1); [|lia]. destruct (Nat.leb_spec (Datatypes.S n) n1); [exact (G n ltac:(lia))|]. assert (n = n1) as -> by lia. exact Sb. }
  assert (Gb : g (Datatypes.S n1) = b) by (unfold g; destruct (Nat.leb_spec (Datatypes.S n1) n1); [lia|reflexivity]). assert (Gl : forall n, n <= n1 -> g n = h1 n) by (intros n Ln; unfold g; destruct (Nat.leb_spec n n1); [reflexivity|lia]).
  rewrite <- Gb in Sc. destruct (hist_on _ _ _ Hg Sc) as (h3 & n2 & H3 & L3 & E3 & E3'). rewrite <- E3' in Sd. destruct (hist_on _ _ _ H3 Sd) as (h & M & H & L4 & E4 & E4').
  destruct (run_wlrun _ _ _ (br_px _ _ _ _ (basic_wide _ _ _ _ h M M H (le_n M)))) as (L & RL). exists h, n0, n1, n2, M, L. split; [exact H|]. do 2 (split; [lia|]). split; [exact L4|].
  rewrite (E4 n0) by lia. rewrite (E4 n1) by lia. rewrite (E4 (Datatypes.S n1)) by lia. rewrite (E4 n2) by lia. rewrite (E3 n0), (E3 n1), (E3 (Datatypes.S n1)) by lia. rewrite Gb, (Gl n0), (Gl n1), (E1 n0) by lia. rewrite E1', E3', E4' in *.
  destruct (fi_side _ _ _ F0) as (_ & _ & _ & Ia).
  assert (Md : forall v, In (0, Some (0, 0)) (q_src (m_cl (w_px v) 0)) -> (exists u, nth_error (m_cs (w_px v)) 0 = Some u /\ nth_error (X.u_rd u) 0 = Some rd1) -> made v 0 0 (Passed 0 0 0)) by (intros v I (u & U & D); split; [exact I|]; exists u, rd1; auto).
  assert (No : forall i x, ~ made a 1 i x) by (intros i [|x1 x2 x3]; cbn [made_by]; rewrite A2; [intros []|intros ([] & _)]).
  assert (Wd : m_who (w_px d) 0 = [0; 1]).
  { pose proof (po_who _ _ (wide_all _ _ _ (wlrun_run _ _ _ _ RL)) 0) as Q. rewrite D9 in Q. cbn [len] in Q. rewrite repeat_length in Q. unfold asked_on in Q. rewrite D4 in Q. change (Datatypes.S l = 2) in Q. injection Q as ->. exact D9. }
  split; [split; [exact (fi_ev _ _ _ F0)|split; [exact (fi_cs _ _ _ F0)|apply Md; [rewrite (fi_px _ _ _ F0); exact Ia|rewrite (fi_cs _ _ _ F0); exists first_; auto]]]|].
  split; [split; [exact A1|split; [exact A4|exact No]]|].
  split; [split; [exact B1|split; [exact B2|split; [exact B3|intros i x I; apply (No i x); destruct x; cbn [made_by] in *; rewrite B2 in I; exact I]]]|].
  split; [split; [cbn [made_by]; rewrite C2, C3; split; [left; reflexivity|eexists _, (rdL None); repeat split]|split; [exact C4|split; [exact C5|exact C1]]]|].
  split.
  { split; [exact D1|]. split; [cbn [made_by]; rewrite D2, D4; split; [left; reflexivity|eexists _, _; repeat split]|]. split; [apply Md; [rewrite D10; exact Ia|rewrite D4; eexists; split; reflexivity]|]. split; [exact D5|]. split; [exact D4|]. split; [reflexivity|]. split; [exact Wd|]. split; [exact D7|exact D8]. }
  split; [exact RL|]. split; [rewrite (wide_loans _ _ _ _ _ RL); unfold nos; rewrite D4, Wd; reflexivity|]. split; [split; [exact C3|exact C6]|].
  split; [|split; [exact D12|intros [|[|k]]; [rewrite D10e; cbn; auto|rewrite D1; cbn; auto|rewrite (proj1 (D13 (Datatypes.S (Datatypes.S k)) ltac:(lia))); left; reflexivity]]]. intros [|[|k]]; [unfold side_; rewrite D10; exact (fi_near _ _ _ F0)|exact D11|unfold side_; rewrite (proj2 (D13 (Datatypes.S (Datatypes.S k)) ltac:(lia))); exact near0].
Qed.

(** The same, but the origin does not close first.  It lingers, nginx has read
    the page and closes the connection, and client 1 has its answer.  Whoever
    wants a reason for the close of the origin finds it here: nginx has closed
    ([OldTwo.refused_closed_kept]). *)
Theorem refused_then_closed : exists h n0 n1 n2 M L, hist h M /\ n0 <= n1 /\ n1 < n2 /\ n2 <= M /\
  (w_ev (h n0) 0 = tA /\ m_cs (w_px (h n0)) = [first_] /\ made (h n0) 0 0 (Passed 0 0 0)) /\
  (w_ev (h n1) 1 = OF.u1 /\ m_cs (w_px (h n1)) = [ucL (octz wdown) PairTwo.n1 [rd1] true] /\ (forall i x, ~ made (h n1) 1 i x)) /\
  (NR.last cdr (w_or (h n1) 0) (w_or (h (Datatypes.S n1)) 0) /\ w_px (h (Datatypes.S n1)) = w_px (h n1) /\ s_resp (w_or (h (Datatypes.S n1)) 0) = [e1; eO]) /\
  (* client 1 reads the page *)
  (m_cs (w_px (h n2)) = [ucL (octz (wdown ++ eb)) (PairTwo.n1 + X.uh_len RR.ehead) [rd1; rdL None] true] /\ At_page (h n2)) /\
  (* nginx has closed, and the origin lingers *)
  (w_ev (h M) 1 = OF.u2 /\ made (h M) 1 0 (Passed 0 1 1) /\ made (h M) 0 0 (Passed 0 0 0) /\ s_resp (side_ (h M) 1) = [OutEv 0 true RR.ptext Whole] /\ m_cs (w_px (h M)) = [shutL] /\ m_who (w_px (h M)) 0 = [0; 1] /\
   s_resp (w_or (h M) 0) = [e1; eO] /\ s_shut (w_or (h M) 0) = false /\ k_ling (s_ctl (w_or (h M) 0)) = true /\ s_out (w_or (h M) 0) = []) /\
  wlrun cdp zsb (w_px (h M)) L /\ loans 0 L = [(0, 0); (1, 0)] /\
  (forall k, Near (side_ (h M) k)) /\ Near (w_or (h M) 0) /\ forall k, In (w_ev (h M) k) [[]; tA; OF.u2].
Proof.
  destruct first_done as (h0 & n0 & A & o & H0 & F0). destruct (refused_second A _ o F0) as (a & b & _ & _ & Sa & Sb & _ & _ & (A1 & A2 & A3 & A4 & A5) & (B1 & B2 & B3) & _ & _ & _ & (c & d & Sc & Sd & C6 & C3 & D1 & D2 & D4 & D5 & D7 & D8 & Dg & Dou & (l & D9) & D10 & D10e & D11 & D12 & D13)).
  destruct (hist_on _ _ _ H0 Sa) as (h1 & n1 & H1 & L1 & E1 & E1'). rewrite <- E1' in Sb.
  set (g := fun n => if n <=? n1 then h1 n else b). assert (Hg : hist g (Datatypes.S n1)).
  { destruct H1 as [I G]. split; [unfold g; cbn; destruct (Nat.leb_spec 0 n1); [exact I|lia]|]. intros n Ln. unfold g. destruct (Nat.leb_spec n n1); [|lia]. destruct (Nat.leb_spec (Datatypes.S n) n1); [exact (G n ltac:(lia))|]. assert (n = n1) as -> by lia. exact Sb. }
  assert (Gb : g (Datatypes.S n1) = b) by (unfold g; destruct (Nat.leb_spec (Datatypes.S n1) n1); [lia|reflexivity]). assert (Gl : forall n, n <= n1 -> g n = h1 n) by (intros n Ln; unfold g; destruct (Nat.leb_spec n n1); [reflexivity|lia]).
  rewrite <- Gb in Sc. destruct (hist_on _ _ _ Hg Sc) as (h3 & n2 & H3 & L3 & E3 & E3'). rewrite <- E3' in Sd. destruct (hist_on _ _ _ H3 Sd) as (h & M & H & L4 & E4 & E4').
  destruct (run_wlrun _ _ _ (br_px _ _ _ _ (basic_wide _ _ _ _ h M M H (le_n M)))) as (L & RL). exists h, n0, n1, n2, M, L. split; [exact H|]. do 2 (split; [lia|]). split; [exact L4|].
  rewrite (E4 n0) by lia. rewrite (E4 n1) by lia. rewrite (E4 (Datatypes.S n1)) by lia. rewrite (E4 n2) by lia. rewrite (E3 n0), (E3 n1), (E3 (Datatypes.S n1)) by lia. rewrite Gb, (Gl n0), (Gl n1), (E1 n0) by lia. rewrite E1', E3', E4' in *.
  destruct (fi_side _ _ _ F0) as (_ & _ & _ & Ia).
  assert (Md : forall v, In (0, Some (0, 0)) (q_src (m_cl (w_px v) 0)) -> (exists u, nth_error (m_cs (w_px v)) 0 = Some u /\ nth_error (X.u_rd u) 0 = Some rd1) -> made v 0 0 (Passed 0 0 0)) by (intros v I (u & U & D); split; [exact I|]; exists u, rd1; auto).
  assert (No : forall i x, ~ made a 1 i x) by (intros i [|x1 x2 x3]; cbn [made_by]; rewrite A2; [intros []|intros ([] & _)]).
  assert (Wd : m_who (w_px d) 0 = [0; 1]).
  { pose proof (po_who _ _ (wide_all _ _ _ (wlrun_run _ _ _ _ RL)) 0) as Q. rewrite D9 in Q. cbn [len] in Q. rewrite repeat_length in Q. unfold asked_on in Q. rewrite D4 in Q. change (Datatypes.S l = 2) in Q. injection Q as ->. exact D9. }
  split; [split; [exact (fi_ev _ _ _ F0)|split; [exact (fi_cs _ _ _ F0)|apply Md; [rewrite (fi_px _ _ _ F0); exact Ia|rewrite (fi_cs _ _ _ F0); exists first_; auto]]]|].
  split; [split; [exact A1|split; [exact A4|exact No]]|].
  split; [split; [exact B1|split; [exact B2|exact B3]]|]. split; [split; [exact C3|exact C6]|].
  split.
  { split; [exact D1|]. split; [cbn [made_by]; rewrite D2, D4; split; [left; reflexivity|eexists _, _; repeat split]|]. split; [apply Md; [rewrite D10; exact Ia|rewrite D4; eexists; split; reflexivity]|]. split; [exact D5|]. split; [exact D4|]. split; [exact Wd|]. split; [exact D7|]. split; [exact D8|]. split; [exact Dg|exact Dou]. }
  split; [exact RL|]. split; [rewrite (wide_loans _ _ _ _ _ RL); unfold nos; rewrite D4, Wd; reflexivity|].
  split; [|split; [exact D12|intros [|[|k]]; [rewrite D10e; cbn; auto|rewrite D1; cbn; auto|rewrite (proj1 (D13 (Datatypes.S (Datatypes.S k)) ltac:(lia))); left; reflexivity]]]. intros [|[|k]]; [unfold side_; rewrite D10; exact (fi_near _ _ _ F0)|exact D11|unfold side_; rewrite (proj2 (D13 (Datatypes.S (Datatypes.S k)) ltac:(lia))); exact near0].
Qed.
Theorem refused_by_origin : exists h n0 n1 n2 M L, hist h M /\ n0 <= n1 /\ n1 < n2 /\ n2 <= M /\
  (* client 0 has its response; its connection to the origin is open and free *)
  (w_ev (h n0) 0 = tA /\ m_cs (w_px (h n0)) = [first_] /\ made (h n0) 0 0 (Passed 0 0 0)) /\
  (* before the refusal: client 1's request is written on that connection, and nobody has made an answer *)
  (w_ev (h n1) 1 = OF.u1 /\ m_cs (w_px (h n1)) = [ucL (octz wdown) PairTwo.n1 [rd1] true] /\ (forall i x, ~ made (h n1) 1 i x)) /\
  (* the refusal: a response of the origin; the proxy knows nothing of it *)
  (NR.last cdr (w_or (h n1) 0) (w_or (h (Datatypes.S n1)) 0) /\ w_px (h (Datatypes.S n1)) = w_px (h n1) /\ s_resp (w_or (h (Datatypes.S n1)) 0) = [e1; eO] /\ (forall i x, ~ made (h (Datatypes.S n1)) 1 i x)) /\
  (* the answer is under way: its head is there and its maker is known *)
  (made (h n2) 1 0 (Passed 0 1 1) /\ s_resp (side_ (h n2) 1) = [OutEv 0 true RR.pdown Open] /\ s_shut (w_or (h n2) 0) = true /\ w_ev (h n2) 1 = OF.u1) /\
  (* the end: client 1 has the answer, and the connection is closed with two requests and two responses *)
  (w_ev (h M) 1 = OF.u2 /\ made (h M) 1 0 (Passed 0 1 1) /\ made (h M) 0 0 (Passed 0 0 0) /\ s_resp (side_ (h M) 1) = [OutEv 0 true RR.ptext Whole] /\ m_cs (w_px (h M)) = [shutL] /\ X.u_open shutL = false /\
   m_who (w_px (h M)) 0 = [0; 1] /\ s_resp (w_or (h M) 0) = [e1; eO] /\ s_shut (w_or (h M) 0) = true) /\
  (* whose each request was: each is request 0 of its client *)
  wlrun cdp zsb (w_px (h M)) L /\ loans 0 L = [(0, 0); (1, 0)].
Proof.
  destruct refused_by_origin_near as (h & n0 & n1 & n2 & M & L & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & _). exists h, n0, n1, n2, M, L. auto 12.
Qed.
End WIT.
