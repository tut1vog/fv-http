(** * DELTA-V-C (file PoolWide): many clients, with nothing asked of the texts
      that go to the origin

    [PoolSeen.Fit] asks that each request to the origin is of the strict
    grammar ([OverNgx.Writes]) and that the texts keep its connection open
    ([Keeps_part]).  Both are there for one reason: [PoolSeen] puts what is on
    a connection to the origin into an execution of [TRPart1], whose client
    writes strict texts only.  They are not needed for what nginx does.  Here
    that connection is one of [OneConnUp.up_engine], whose histories say where
    messages begin and end and nothing of their grammar ([PoolBook]).  SD 2.1 is
    the same, and so are [TRLinkReal.Registers] and [Link_desync].

    - [Fit_any]: what is left: the configuration of SD 2.1 for the connections
      of the clients, that nginx can pass on what it read, and the texts on
      the connections of the clients.  [fit_less]: [Fit] is a case of it;
    - [pool_domain]: that nginx can pass on what it read is so in every
      execution of [PoolWorld], if the name in [proxy_pass] can stand in a
      field line ([ReqMade.HostOk]);
    - [server_wide] (V-C01), [wide_sd21] (V-C02): the execution of SD 2.1 with
      all clients and all connections, all on record and no desync;
    - [wide_registers] (V-C03): the five clauses of [Registers];
    - [wide_real] (V-C04): whatever the value of an octet that a client uses
      for its request was taken from, an origin made it for a request that was
      sent for that very request of that very client;
    - [wide_whole] (V-C05): all in one.

    Of a connection to an origin the program's side is what the state shows
    ([ConnReal.snap_side]).  A request counts as sent there when an octet of it
    was written ([sent_on]); one that was only noted is nothing on a wire.
    What is still asked: [PoolWorld] has clients that write strict texts, no
    refusal, no chunks to the origin; and [fa_down].  No axiom. *)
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
Set Default Goal Selector "!".
Module R := FvHttp.TRLinkReal.
Module W := IVPair.PoolWorld.
Module CR := DMAttr.ConnRun.
Module CB := DMAttr.ConnBook.
Module CL := DMAttr.ConnReal.
Module PB := IVWhole.PoolBook.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation B := OneConnUp.up_engine.
Local Abbreviation LB := OneConnUp.up_lawful.

(** ** What nginx read can be passed on *)
Lemma proxy_client cd host p : X.prun cd host p -> NgxChunk.client_run cd (X.p_n p).
Proof.
  induction 1 as [|s s' _ IH S]; [constructor|]. destruct (NgxProxyLife.pstep_moves _ _ _ _ S) as [E|[Sd|h b u A|x u Pc]]; [rewrite E; exact IH| | |]; refine (NgxChunk.KRS _ _ _ IH _).
  - exact (NgxChunk.KSide _ _ _ Sd).
  - exact (NgxChunk.KSame _ _ _ (NgxChunk.answer_same _ _ _ _ _ A)).
  - exact (NgxChunk.KSame _ _ _ (NgxProxyChunk.piece_same _ _ _ _ Pc)).
Qed.
Theorem pool_domain cc cd1 cd2 hostv h M : Contracts cd1 -> ReqMade.HostOk hostv -> W.phist_w cc cd1 cd2 hostv h M -> Domain_p hostv (h M).
Proof.
  intros Ct Ho H k. pose proof (W.basic_all _ _ _ _ _ _ M H (le_n M)) as Ba. apply Forall_forall. intros l I.
  destruct (PoolMade.view_run _ _ _ (W.ba_px _ _ _ _ Ba) k) as (p & Rp & E). cbn [as_one X.p_n] in I |- *. rewrite <- E in I.
  refine (WidePass.run_passed cd1 hostv _ l Ct Ho (proxy_client _ _ _ Rp) _ I). rewrite E.
  destruct (W.ba_up _ _ _ _ Ba k) as (z & G). pose proof (IVNgxTarget.isb_zs (c_out (W.w_cl (h M) k))) as Bc. change (Forall SpecTarget.isb (D.octz (c_out (W.w_cl (h M) k)))) in Bc.
  match type of G with ?u = _ => change u with (D.octz (c_out (W.w_cl (h M) k))) in G end. rewrite G in Bc. apply Forall_app in Bc. apply Bc.
Qed.
Lemma up_quiet0 : ~ FvHttp.TRRelay.Desync_on (L.g_side B []).
Proof.
  assert (Q : CB.cuts_ok CB.snap0) by (apply (CB.same_cuts _ 0 0); reflexivity). exact (proj2 (CB.book_safe [] CB.snap0 (CR.C0 _ _) CB.shows0 Q)).
Qed.

Section WORLD.
Variables (cc : nat -> ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Exp : Expecting cd2).
Variables (ck : ccfg) (sc : scfg).
Local Abbreviation A := (V.engine_part (FvHttp.QARead.std sc) ck sc).
Local Abbreviation LA := (V.part_lawful (FvHttp.QARead.std sc) ck sc (FvHttp.QABound.solid_std sc)).
Record Fit_any (h : nat -> W.world) (M : nat) : Prop := mkFitAny {
  fa_cd : c_persist ck = true /\ k_persist sc = true /\ k_lv sc = Must;
  fa_dom : Domain_p hostv (h M);
  fa_down : forall k, Keeps_part (k_proxy sc) (down_asks h M k) (taken_n (q_n (m_cl (W.w_px (h M)) k))) (D.s_resp (q_n (m_cl (W.w_px (h M)) k))) }.
Lemma fit_less cu su h M : Fit hostv ck cu sc su h M -> Fit_any h M.
Proof. intros [F1 _ F3 F4 _]. split; assumption. Qed.
(** A request of which an octet is on the wire. *)
Definition sent_on (h : nat -> W.world) (M c j : nat) (o : TROrigin.Origin nat) : Prop := sent_by (W.w_px (h M)) c j o /\ exists q, PB.On_wire h c M j q.

Section RUN.
Variables (h : nat -> W.world) (M : nat).
Hypotheses (H : W.phist_w cc cd1 cd2 hostv h M) (Fi : Fit_any h M).
Local Abbreviation Do := (fa_dom _ _ Fi).
Local Abbreviation Ba j K := (W.basic_all cc cd1 cd2 hostv h M j H K).
Local Abbreviation Sn c := (PB.snp cd2 h c M).
Theorem down_wide k : exists w1 w2, Down_cut cc ck sc h M k w1 w2.
Proof.
  destruct (fa_cd _ _ Fi) as (C1 & C2 & C3). destruct (down_reading cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do k) as (pa & Rg).
  exact (conn_cut _ _ _ _ _ _ _ Down _ pa (down_server cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do k) (down_asking cc cd1 cd2 hostv Ct1 h M H k) Rg ck sc C1 C2 C3 (fa_down _ _ Fi k)).
Qed.
(** A history of connection [c] that shows its state. *)
Definition Up_shown (c : nat) (t : list CR.ev) : Prop := CR.crun CB.turned CB.made_once t /\ CB.shows t (Sn c).
Theorem up_wide c : exists t, Up_shown c t.
Proof. exact (PB.pool_book cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do c M (le_n M)). Qed.
Section ONE.
Variables (c : nat) (t : list CR.ev).
Hypothesis U : Up_shown c t.
Lemma up_cuts : CB.cuts_ok (Sn c).
Proof. destruct (PB.same_at cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do c M (le_n M)) as (m & k & X1 & X2). exact (CB.same_cuts _ m k X1 X2). Qed.
Lemma up_same : R.Same_side (CL.snap_side (Sn c)) (L.g_side B t).
Proof. destruct U as (Ru & Sh). exact (CL.shows_side t _ Ru Sh (CB.shows_lines _ _ Sh up_cuts true)). Qed.
Lemma up_still : ~ FvHttp.TRRelay.Desync_on (L.g_side B t).
Proof. destruct U as (Ru & Sh). exact (proj2 (CB.book_safe t _ Ru Sh up_cuts)). Qed.
Lemma up_asked j : L.Is_asked (L.g_side B t) j <-> exists q, PB.On_wire h c M j q.
Proof.
  split.
  - intros (q & X0). apply (R.wi_deeds _ _ (proj2 up_same)) in X0. apply DMAttr.ConnEngine.asked_is in X0 as (a & _ & As). exists a. now apply (PB.begins_at cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do c M j a (le_n M)).
  - intros (a & Wi). exists (true, a). apply (R.wi_deeds _ _ (proj1 up_same)). apply DMAttr.ConnEngine.asked_is. exists a. split; [reflexivity|]. now apply (PB.begins_at cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do c M j a (le_n M)) in Wi.
Qed.
End ONE.
Variables (g : nat -> mst) (N : nat).
Hypotheses (En : g N = W.w_px (h M)) (On : forall n, n <= N -> exists j, j <= M /\ g n = W.w_px (h j)).
(** V-C01 *)
Theorem server_wide (Ws : nat -> list CR.ev) c u : nth_error (m_cs (g N)) c = Some u -> Up_shown c (Ws c) -> Server_seen g N B Ws c u.
Proof.
  intros Eu Uc. rewrite En in Eu. pose proof Uc as (Ru & Sh). split.
  - exact Ru.
  - exact Logic.I.
  - intros j As. apply (up_asked c _ Uc) in As as (q & w & a & Ew & Ea & _). rewrite Eu in Ew. injection Ew as <-. apply nth_error_Some. congruence.
  - intros n v r q y Ln Ev Ir _ Ho. destruct (On n Ln) as (j & J & Ej). rewrite Ej in Ev.
    destruct (PB.taken_at cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do c j v r q J Ev Ir Ho) as (T1 & T2). split; [destruct y; exact (R.wi_takes _ _ (proj1 (up_same c _ Uc)) tt q (r_for r) T1)|]. now apply (up_asked c _ Uc).
  - intros q y Lq. cbn [L.g_came B OneConnUp.up_engine DMAttr.ConnEngine.conn_engine]. rewrite (CB.sh_come _ _ Sh). cbn [PB.snp CB.n_got].
    destruct (PB.used_front cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do c M u (le_n M) Eu) as (F1 & F2). unfold NgxBook.got_of, twin. cbn [X.p_cs]. rewrite Eu. change (q < len (NgxView.used_k u)). rewrite F1, length_firstn, ConnUnits.kinds_len. lia.
Qed.
End RUN.

(** A connection of a client on which nothing was done has no desync. *)
Lemma down_quiet0 : c_persist ck = true /\ k_persist sc = true /\ k_lv sc = Must -> ~ TRRelay.Desync_on (L.g_side A []).
Proof.
  intros C. assert (H : W.phist_w cc cd1 cd2 hostv (fun _ => still) 0) by exact (still_runs cc cd1 cd2 hostv).
  assert (Fi : Fit_any (fun _ => still) 0) by (split; [exact C|intros k; constructor|intros k; exact (keeps_none _)]).
  destruct (down_wide _ 0 H Fi 0) as (w1 & w2 & [Rn _ _ _ Q _ _ _ _ _]). exact (quiet_nil _ _ LA Rn Logic.I Q).
Qed.

(** ** The execution of SD 2.1 *)
Record Joint_wide (h : nat -> W.world) (M : nat) (g : nat -> mst) (N : nat) (Ls : list deal) (w1 w2 : nat -> list V.tev) (Ws : nat -> list CR.ev) (K : nat) (t : list (L.jev (Y.many A) B)) : Prop := mkJointWide {
  jw_pool : History cd1 (zs hostv) g N;
  jw_end : g N = W.w_px (h M);
  jw_all : forall n, n <= N -> exists j, j <= M /\ g n = W.w_px (h j);
  jw_laid : exists f, f M = N /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\ (forall n, n <= M -> g (f n) = W.w_px (h n)) /\ forall n, n < M -> f (Datatypes.S n) <= Datatypes.S (f n);
  jw_loans : lrun cd1 (zs hostv) (W.w_px (h M)) Ls;
  jw_down : forall k, Down_cut cc ck sc h M k (w1 k) (w2 k) \/ (w1 k = [] /\ w2 k = [] /\ m_cl (W.w_px (h M)) k = Cl D.s0 None []);
  jw_up : forall c, c < len (m_cs (W.w_px (h M))) -> Up_shown h M c (Ws c);
  jw_run : L.JRun (Y.many A) B t;
  jw_record : L.On_record (Y.many A) B t;
  jw_goods : L.Goods (Y.many A) B t;
  jw_quiet : ~ L.Link_desync (Y.many A) B t;
  jw_dn : forall k, k < K -> Y.at_c k (L.dn (Y.many A) B t) = w1 k ++ w2 k;
  jw_rest : forall k, K <= k -> m_cl (W.w_px (h M)) k = Cl D.s0 None [] /\ Y.at_c k (L.dn (Y.many A) B t) = [];
  jw_ups : forall c, c < len (m_cs (W.w_px (h M))) -> L.ups (Y.many A) B c t = Ws c;
  jw_ups0 : forall c, len (m_cs (W.w_px (h M))) <= c -> L.ups (Y.many A) B c t = [];
  jw_sent : forall c j k i, Y.Sent_for A B t c j k i <-> c < len (m_cs (W.w_px (h M))) /\ L.Is_asked (L.g_side B (Ws c)) j /\ nth_error (loans c Ls) j = Some (k, i);
  jw_drawn : forall k x p l, L.Rec_of (Y.many A) B t (k, x) p (Some l) -> drawn_for g N (L.g_X B) tt k p = Some l;
  jw_none : forall c j, ~ Y.Sent_own A B t c j;
  jw_ledger : PoolRight.Ledger A B t }.
(** V-C02 *)
Theorem wide_sd21 h M : W.phist_w cc cd1 cd2 hostv h M -> Fit_any h M -> exists g N Ls w1 w2 Ws K t, Joint_wide h M g N Ls w1 w2 Ws K t.
Proof.
  intros H Fi. destruct (handed cc cd1 cd2 hostv h M H) as (g & N & f & Ls & (Hg & Fm & Mo & At & On & Sp) & R & Q).
  assert (E : g N = W.w_px (h M)) by (rewrite <- Fm; apply At; apply le_n).
  destruct (clients_end cd1 (zs hostv) g N Hg N (le_n N)) as (K0 & Kq). rewrite E in Kq.
  destruct (pick_for (fun k (x : list V.tev * list V.tev) => Down_cut cc ck sc h M k (fst x) (snd x)) ([], []) K0) as (F & F1 & F2).
  { intros k _. destruct (down_wide h M H Fi k) as (v1 & v2 & C). exists (v1, v2). exact C. }
  destruct (pick_for (fun c (x : list CR.ev) => Up_shown h M c x) [] (len (m_cs (W.w_px (h M))))) as (Ws & G1 & _).
  { intros c _. exact (up_wide h M H Fi c). }
  set (w1 := fun k => fst (F k)). set (w2 := fun k => snd (F k)).
  assert (Dn : forall k, Down_cut cc ck sc h M k (w1 k) (w2 k) \/ (w1 k = [] /\ w2 k = [] /\ m_cl (W.w_px (h M)) k = Cl D.s0 None [])).
  { intros k. destruct (Nat.lt_ge_cases k K0) as [Lt|Ge]; [left; exact (F1 k Lt)|right]. unfold w1, w2. rewrite (F2 k Ge). split; [reflexivity|]. split; [reflexivity|exact (Kq k Ge)]. }
  assert (Cs : forall k, Client_seen (zs hostv) g N A w1 w2 k).
  { intros k. destruct (Dn k) as [C|(E1 & E2 & E3)]; [exact (client_seen cc cd1 cd2 hostv Ct1 ck sc h M H g N f Hg Fm Mo At w1 w2 k C)|]. apply still_seen; [exact E1|exact E2|]. rewrite E. exact E3. }
  assert (Ss : forall c w, nth_error (m_cs (g N)) c = Some w -> Server_seen g N B Ws c w).
  { intros c u Eu. apply (server_wide h M H Fi g N E On Ws c u Eu). apply G1. rewrite <- E. apply nth_error_Some. congruence. }
  pose proof (down_quiet0 (fa_cd _ _ Fi)) as Ea.
  assert (St : Y.Steady A) by (intros t0 e; exists (V.pconn [e]); apply V.pconn_app).
  destruct (Q A B w1 w2 Ws tt LA St LB Logic.I Logic.I Ea up_quiet0 Cs Ss) as (K & t & J1 & J2 & J3 & J4 & (J5 & J5') & J6 & J7 & J8 & J9 & J11 & J10).
  rewrite E in *. exists g, N, Ls, w1, w2, Ws, K, t. split; eauto.
  apply J10. split.
  - intros k _. destruct (Dn k) as [[_ _ _ _ X _ _ _ _ _]|(-> & -> & _)]; [exact X|exact Ea].
  - intros c Lc. exact (up_still h M H Fi c _ (G1 c Lc)).
Qed.

(** ** The program beside the record *)
Local Abbreviation dn t := (L.dn (Y.many A) B t).
Local Abbreviation ups c t := (L.ups (Y.many A) B c t).
Lemma steady_w : Y.Steady A. Proof. intros t0 e. exists (V.pconn [e]). apply V.pconn_app. Qed.
Local Abbreviation LM := (Y.many_lawful A LA steady_w).
(** What the state of the program shows of connection [c] to an origin;
    nothing, if there is no such connection. *)
Definition up_state (h : nat -> W.world) (M c : nat) : TRRelay.side bool unit :=
  if c <? len (m_cs (W.w_px (h M))) then CL.snap_side (PB.snp cd2 h c M) else L.g_side B [].
Definition real_wide (h : nat -> W.world) (M : nat) (t : list (L.jev (Y.many A) B)) : R.real (Y.many A) B :=
  @R.Real (Y.many A) B (L.g_side (Y.many A) (dn t)) (up_state h M) (sent_on h M) (real_drew cd1 (fun n => W.w_px (h n)) M).
Section REAL.
Variables (h : nat -> W.world) (M : nat).
Hypotheses (H : W.phist_w cc cd1 cd2 hostv h M) (Fi : Fit_any h M).
Local Abbreviation s := (fun n => W.w_px (h n)).
Local Abbreviation wire k := (D.s_wire (q_n (m_cl (s M) k))).
Section SD.
Variables (g : nat -> mst) (N : nat) (Ls : list deal) (w1 w2 : nat -> list V.tev) (Ws : nat -> list CR.ev) (K : nat) (t : list (L.jev (Y.many A) B)).
Hypothesis J : Joint_wide h M g N Ls w1 w2 Ws K t.
Local Abbreviation JF F := (F _ _ _ _ _ _ _ _ _ _ J).
Lemma sent_there k p : p < len (wire k) <-> L.Is_made (L.g_side A (Y.at_c k (dn t))) tt p.
Proof.
  destruct (Nat.lt_ge_cases k K) as [Lk|Ge].
  - rewrite (JF jw_dn k Lk). destruct (JF jw_down k) as [C|(E1 & E2 & Z)]; [split; [apply (cu_writ _ _ _ _ _ _ _ _ C)|apply (cu_all _ _ _ _ _ _ _ _ C)]|].
    rewrite E1, E2, Z. split; [cbn; lia|intros Md; destruct (L.g_unmade_yet _ LA _ _ Md)].
  - destruct (JF jw_rest k Ge) as (Z & ->). rewrite Z. split; [cbn; lia|intros Md; destruct (L.g_unmade_yet _ LA _ _ Md)].
Qed.
(** Whom a request was sent for: the record is exact. *)
Lemma sent_right c j o : sent_on h M c j o <-> L.snt_ (Y.many A) B t c j o.
Proof.
  split.
  - intros ((k & w & a & E1 & E2 & E3 & ->) & Wi). change (Y.Sent_for A B t c j k (X.a_no a)). apply (JF jw_sent). assert (Lc : c < len (m_cs (s M))) by (apply nth_error_Some; congruence). split; [exact Lc|]. split.
    + exact (proj2 (up_asked h M H Fi c _ (JF jw_up c Lc) j) Wi).
    + apply (loan_request _ _ _ _ _ _ _ _ (JF jw_loans)). split; [exact E1|]. eauto.
  - intros S. destruct o as [|n]; [destruct (JF jw_none c j S)|]. rewrite <- (Y.code_who n) in S |- *. apply (JF jw_sent) in S as (Lc & As & Q). split; [|exact (proj1 (up_asked h M H Fi c _ (JF jw_up c Lc) j) As)].
    apply (loan_request _ _ _ _ _ _ _ _ (JF jw_loans)) in Q as (E1 & w & a & E2 & E3 & E4). exists (fst (Y.who n)), w, a. rewrite E4. auto.
Qed.
Lemma ups_same c : R.Same_side (up_state h M c) (L.g_side B (ups c t)).
Proof.
  unfold up_state. destruct (Nat.ltb_spec c (len (m_cs (W.w_px (h M))))) as [L0|L0].
  - rewrite (JF jw_ups c L0). exact (up_same h M H Fi c _ (JF jw_up c L0)).
  - rewrite (JF jw_ups0 c L0). apply R.same_refl.
Qed.
(** V-C03 *)
Theorem wide_registers : R.Registers (Y.many A) B t (real_wide h M t).
Proof.
  constructor; cbn [R.r_dn R.r_up R.r_sent R.r_took real_wide].
  - apply R.same_refl.
  - exact ups_same.
  - exact sent_right.
  - exact (JF jw_record).
  - intros [k []] p c [] q (Lp & n & b & y & e & q' & Ln & T & I & ->). cbn [fst] in Lp, T. destruct (JF jw_laid) as (f & Fm & Mo & At & Sp).
    destruct (taken_drawn cd1 (zs hostv) g N (JF jw_pool) s M f Fm Mo At Sp n k p c b y e q' Ln T I) as (l & D0 & In_).
    assert (Md : L.Is_made (L.g_side (Y.many A) (dn t)) (k, tt) p) by (apply (Y.made_all (fun k => L.g_side A (Y.at_c k (dn t)))); apply sent_there; exact Lp).
    destruct (L.rec_there _ _ LM t _ p (JF jw_run) Md) as ([l'|] & Rc); [|destruct (proj1 (JF jw_record) _ _ Rc)]. exists l'. split; [exact Rc|]. pose proof (JF jw_drawn k tt p l' Rc) as D'. pose proof (eq_trans (eq_sym D') D0) as Q. injection Q as ->. exact In_.
Qed.
Theorem wide_quiet : ~ R.Real_desync (Y.many A) B (real_wide h M t).
Proof. exact (R.registered_safe _ _ _ _ wide_registers (JF jw_quiet)). Qed.
(** V-C04 *)
Theorem wide_real k p i : TRRelay.s_takes (L.g_side A (Y.at_c k (dn t))) tt p i ->
  exists n c b y e, n < M /\ Taken cd1 s n k p c b y e /\ nth_error (NgxFacts.texts (D.s_resp (q_n (m_cl (s M) k)))) p = Some y /\
    forall q, In q (srcs e) -> exists q' j, TRRelay.s_for (up_state h M c) tt (b + q) q' /\ TRRelay.s_deeds (up_state h M c) (TRDesync.Asked q' j) /\ sent_on h M c j (TROrigin.ClientRequest (Y.code k i)).
Proof.
  intros U. assert (Tk : TRRelay.s_takes (R.r_dn (real_wide h M t)) (k, tt) p (Y.code k i)) by (exists i; auto).
  destruct (R.registered_source _ _ LM LB t _ wide_registers (JF jw_run) (JF jw_goods) (k, tt) p _ (JF jw_quiet) Tk) as ((l & Rl) & Hl).
  assert (Lp : p < len (wire k)). { apply sent_there. apply (Y.made_all (fun k => L.g_side A (Y.at_c k (dn t))) (k, tt) p). destruct Rl as (t1 & e & d & t2 & E & (Md & _) & _). pose proof (L.jrun_dn _ _ LM _ (JF jw_run)) as Ra. rewrite E, L.dn_app in *. change (L.dn (Y.many A) B (L.JDn (Y.many A) B e d :: t2)) with ([e] ++ dn t2) in *. rewrite app_assoc in *. exact (L.made_grows _ _ _ _ (L.g_grows _ LM _ _ Ra) Md). }
  destruct (JF jw_laid) as (f & Fm & Mo & At & Sp). destruct (each_taken cd1 (zs hostv) g N (JF jw_pool) s M f (none_first cc cd1 cd2 hostv h M H) Fm Mo At Sp k p (wire_octs cc cd1 cd2 hostv h M H k p Lp)) as (n & c & b & y & e & Ln & T & Y0).
  exists n, c, b, y, e. split; [exact Ln|]. split; [exact T|]. split; [exact Y0|]. intros q I. destruct (Hl c tt (b + q)) as (q' & j & S1 & S2 & S3); [|exists q', j; auto]. split; [exact Lp|]. exists n, b, y, e, q. auto.
Qed.
End SD.
(** V-C05 *)
Theorem wide_whole : exists g N Ls w1 w2 Ws K t, Joint_wide h M g N Ls w1 w2 Ws K t /\
  R.Registers (Y.many A) B t (real_wide h M t) /\ ~ R.Real_desync (Y.many A) B (real_wide h M t).
Proof.
  destruct (wide_sd21 h M H Fi) as (g & N & Ls & w1 & w2 & Ws & K & t & J). exists g, N, Ls, w1, w2, Ws, K, t. split; [exact J|]. split; [eapply wide_registers|eapply wide_quiet]; exact J.
Qed.
End REAL.
End WORLD.
