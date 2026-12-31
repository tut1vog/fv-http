(** * DELTA-V-B (file PoolSeen): the premises of [PoolGive.handed] hold

    [PoolGive.handed] asks for an execution of each connection by itself, on
    which is what nginx has read and written there: [PoolJoin.Client_seen] and
    [PoolJoin.Server_seen].  Here they are made, of every execution of
    [PoolWorld] in the domain and not of one only:

    - [conn_cut]: of one connection with an nginx at its server end, the
      execution of [TRPart1.PRun] that [OneLine.one_part] gives, cut where
      [PoolJoin] cuts it, with what is so of it;
    - [client_seen] (V-B01), [server_seen] (V-B02): the two premises;
    - [pool_sd21] (V-B03): the execution of [TRLink.JRun] with all clients and
      all connections of the pool, with all on record and no desync.

    The premises that are left are [Fit]: what the proxy read can be passed on
    ([Domain_p]), and on each connection the texts keep it open where it is
    used again ([PartText.Keeps_part]).  They speak of texts and not of whom a
    response is for.

    What is on record is what the steps of nginx take from its buffer.  That
    this is all of which a client uses the content is not said here.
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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module V := FvHttp.TRPart1.
Module L := FvHttp.TRLink.
Module Y := FvHttp.TRMany.
Module W := IVPair.PoolWorld.
Module D := DMNginx.NgxSide.
Module X := DMNgxProxy.NgxProxy.
Module XF := DMNgxProxy.NgxProxyFacts.
Module XO := DMNgxProxy.NgxProxyOctets.
Local Abbreviation len := List.length.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation texts := NgxFacts.texts.

(** ** One connection *)
Section CONN.
Variables (cd : D.code) (n : nat -> D.st) (M : nat) (qu : list (request * bytes)) (cnt wr : nat -> nat) (Rd : nat -> nat -> nat -> nat -> grade -> bool -> Prop) (u : conn) (m : nat) (pa : option (nat * bool)).
Hypotheses (Sv : Server_end n M qu) (Ak : Asking_end cd n M qu cnt wr) (Rg : Reading_end n M Rd m pa).
Variables (ck : ccfg) (sc : scfg).
Local Abbreviation std := (FvHttp.QARead.std sc).
Local Abbreviation En := (V.engine_part std ck sc).
Local Abbreviation F := (One cd n M qu cnt wr Rd u).
(** What is so of the execution [w1 ++ w2] of the connection. *)
Record Cut (w1 w2 : list V.tev) : Prop := mkCut {
  cu_run : exists b, V.PRun std ck sc (w1 ++ w2) b;
  cu_writ : forall x p, p < len (D.s_wire (n M)) -> L.Is_made (L.g_side En (w1 ++ w2)) x p;
  cu_made : forall x p, ~ L.Is_made (L.g_side En w1) x p;
  cu_asked : forall i, L.Is_asked (L.g_side En (w1 ++ w2)) i -> L.Is_asked (L.g_side En w1) i;
  cu_quiet : ~ FvHttp.TRRelay.Desync_on (L.g_side En (w1 ++ w2));
  cu_ask : forall i, L.Is_asked (L.g_side En (w1 ++ w2)) i <-> i < len qu;
  cu_all : forall x p, L.Is_made (L.g_side En (w1 ++ w2)) x p -> p < len (D.s_wire (n M));
  cu_came : forall x p, p < len (D.s_wire (n M)) -> L.g_came En (w1 ++ w2) x p;
  cu_for : forall x p q i, FvHttp.TRRelay.s_for (L.g_side En (w1 ++ w2)) x p q -> FvHttp.TRRelay.s_deeds (L.g_side En (w1 ++ w2)) (FvHttp.TRDesync.Asked q i) ->
    exists k j e, k <= M /\ In_resp (n k) j p /\ nth_error (D.s_resp (n k)) j = Some e /\ D.e_no e = i;
  cu_takes : forall x p i, FvHttp.TRRelay.s_takes (L.g_side En (w1 ++ w2)) x p i <-> exists k j a z g fin e, k <= M /\ Rd k j a z g fin /\ a <= p < z /\ nth_error (D.s_resp (n k)) j = Some e /\ D.e_no e = i }.
Lemma put_in k i p : In_put F u k i p -> k <= M /\ In_resp (n k) i p.
Proof.
  intros (a & z & g & fin & P & Lp). apply back_put in P as (K & P). split; [exact K|]. unfold resp_at in P. destruct (nth_error (D.s_resp (n k)) i) as [e|] eqn:E; [|discriminate P]. injection P as <- <- _ _.
  split; [apply nth_error_Some; congruence|exact Lp].
Qed.
Lemma said_no k i j : F k (Answer u i j) -> exists e, nth_error (D.s_resp (n k)) i = Some e /\ D.e_no e = j.
Proof. intros (_ & _ & Q). destruct (nth_error _ i) as [e|]; [|discriminate Q]. injection Q as Q. eauto. Qed.
Theorem conn_cut : c_persist ck = true -> k_persist sc = true -> k_lv sc = Must -> Keeps_part (k_proxy sc) qu (taken_n (n M)) (D.s_resp (n M)) -> exists w1 w2, Cut w1 w2.
Proof.
  intros A B C Ke. destruct (one_part cd n M qu cnt wr Rd u m pa Sv Ak Rg ck sc A B C Ke) as (t1 & t2 & t & b & R0 & R & (ll & v & _ & Sh) & Fs & _ & Nd).
  destruct (full_cut _ _ _ _ _ _ _ _ _ _ Sh) as (w1 & w2 & -> & C1 & C2). destruct (shown_cut _ _ _ _ _ _ _ _ (sf_old _ _ _ _ _ _ _ _ _ _ Sh)) as (_ & _ & A3).
  assert (Li : Lined F) by (eapply one_lined; eassumption). assert (Fi : Firm F u) by (eapply one_firm; eassumption). pose proof (FvHttp.QABound.solid_std sc) as Sd.
  pose proof (fits_part _ _ _ Sd F u Li Fi _ _ R0 (fu_seen _ _ _ _ _ _ _ Fs) _ _ R Fs) as Ft. destruct (fu_same _ _ _ _ _ _ _ Fs) as (Ec & _).
  assert (Wr : forall p, p <= Hp.wrote_ (V.pconn (w1 ++ w2)) <-> p <= len (D.s_wire (n M))).
  { intros p. rewrite <- (ft_wrote _ _ _ _ _ Ft p). split; [|intros Lp; exists M; split; [apply le_n|right; auto]]. intros (k & K & [(Q & _)|(_ & Lp)]); [discriminate Q|]. destruct (sh_wire _ _ (shows_all n M (sv_shows _ _ _ Sv) k M K (le_n M))) as (x & ->). rewrite length_app. lia. }
  exists w1, w2. split.
  - exists b. exact R.
  - intros x p Lp. apply (ft_made _ _ _ _ _ Ft). exact (proj2 (Wr (S p)) Lp).
  - exact (part_unmade _ _ _ _ _ _ R C1).
  - exact (part_unasked _ _ _ w1 w2 C2).
  - exact Nd.
  - intros i. rewrite (asks_f F _ _ _ _ i Ft). split.
    + intros (k & a & z & P). apply up_put in P as (_ & _ & _ & _ & q & w & N & _). apply nth_error_Some. congruence.
    + intros Lq. destruct (nth_error qu i) as [(q, w)|] eqn:N; [|apply nth_error_None in N; lia]. exists M. do 2 eexists. split; [apply le_n|]. left. repeat split; [rewrite (ak_all _ _ _ _ _ _ Ak); exact Lq|]. exists q, w. auto.
  - intros x p Md. apply (ft_made _ _ _ _ _ Ft) in Md. pose proof (proj1 (Wr (S p)) Md). lia.
  - intros x p Lp. cbn [L.g_came V.engine_part]. pose proof (proj2 (Wr (S p)) Lp) as Q. rewrite <- Ec in Q |- *. rewrite A3 in Q. exact Q.
  - intros x p q i Fo As. destruct (made_near F Li _ _ _ _ _ _ _ (fits_near _ _ _ _ _ Ft) Fo As) as (k & j & I & An). destruct (put_in _ _ _ I) as (K & I'). destruct (said_no _ _ _ An) as (e & E & Q). exists k, j, e. auto.
  - intros x p i. change (FvHttp.TRRelay.s_takes (L.g_side En (w1 ++ w2)) x p i) with (V.Ptakes (w1 ++ w2) p i). rewrite (fu_used _ _ _ _ _ _ _ Fs p i). split.
    + intros (k & j & a & z & g & fin & G & Lp & P). apply back_got in G as (K & G). destruct P as (_ & _ & _ & Q). destruct (nth_error (D.s_resp (n k)) j) as [e|] eqn:E; [|discriminate Q]. injection Q as Q. exists k, j, a, z, g, fin, e. auto 8.
    + intros (k & j & a & z & g & fin & e & K & G & Lp & E & Q). exists k, j, a, z, g, fin. split; [split; [exact K|right; auto]|]. split; [exact Lp|]. split; [exact K|]. split; [reflexivity|]. split; [eauto|]. rewrite E. cbn. now rewrite Q.
Qed.
End CONN.

(** What holds of a run without a desync holds of its first moment. *)
Lemma quiet_nil (a : L.engine) t : L.Lawful a -> L.g_run a t -> L.g_good a t -> ~ FvHttp.TRRelay.Desync_on (L.g_side a t) -> ~ FvHttp.TRRelay.Desync_on (L.g_side a []).
Proof.
  intros La R G Q D0. pose proof (L.g_good_front _ La [] _ G) as G0. apply Q.
  exact (L.side_stays _ _ (L.g_grows _ La [] _ R) (L.g_fair _ La _ (L.g_here _ La) G0) (L.g_fair _ La _ R G) (L.g_desync_stays _ La [] _ R G) D0).
Qed.
(** A choice for finitely many. *)
Lemma pick_for {T : Type} (Q : nat -> T -> Prop) (d : T) K : (forall k, k < K -> exists x, Q k x) -> exists f, (forall k, k < K -> Q k (f k)) /\ forall k, K <= k -> f k = d.
Proof.
  induction K as [|K IH]; intros H; [exists (fun _ => d); split; [lia|reflexivity]|]. destruct IH as (f & A & B); [intros k L; apply H; lia|]. destruct (H K (Nat.lt_succ_diag_r K)) as (x & Qx).
  exists (fun k => if k =? K then x else f k). split; intros k L.
  - destruct (Nat.eqb_spec k K) as [->|N]; [exact Qx|apply A; lia].
  - destruct (Nat.eqb_spec k K); [lia|apply B; lia].
Qed.

(** ** The whole *)
Section WORLD.
Variables (cc : nat -> ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Exp : Expecting cd2).
Variables (ck cu : ccfg) (sc su : scfg).
Local Abbreviation A := (V.engine_part (FvHttp.QARead.std sc) ck sc).
Local Abbreviation B := (V.engine_part (FvHttp.QARead.std su) cu su).
Local Abbreviation LA := (V.part_lawful (FvHttp.QARead.std sc) ck sc (FvHttp.QABound.solid_std sc)).
Local Abbreviation LB := (V.part_lawful (FvHttp.QARead.std su) cu su (FvHttp.QABound.solid_std su)).
(** What is asked of an execution: of the configurations for SD 2.1, of what
    the proxy read, and of the texts on each connection. *)
Record Fit (h : nat -> W.world) (M : nat) : Prop := mkFit {
  fi_cd : c_persist ck = true /\ k_persist sc = true /\ k_lv sc = Must;
  fi_cu : c_persist cu = true /\ k_persist su = true /\ k_lv su = Must;
  fi_dom : Domain_p hostv (h M);
  fi_down : forall k, Keeps_part (k_proxy sc) (down_asks h M k) (taken_n (q_n (m_cl (W.w_px (h M)) k))) (D.s_resp (q_n (m_cl (W.w_px (h M)) k)));
  fi_up : forall c u, nth_error (m_cs (W.w_px (h M))) c = Some u -> exists qu, Up_asks hostv h M c qu /\ Keeps_part (k_proxy su) qu (taken_n (W.w_or (h M) c)) (D.s_resp (W.w_or (h M) c)) }.

Section RUN.
Variables (h : nat -> W.world) (M : nat).
Hypotheses (H : W.phist_w cc cd1 cd2 hostv h M) (Fi : Fit h M).
Local Abbreviation Do := (fi_dom _ _ Fi).
Local Abbreviation Ba j K := (W.basic_all cc cd1 cd2 hostv h M j H K).
Local Abbreviation nd k j := (q_n (m_cl (W.w_px (h j)) k)).
Definition Down_cut (k : nat) : list V.tev -> list V.tev -> Prop := Cut (fun j => nd k j) M (down_asks h M k) (fun j => took_msg (cc k) (W.w_ev (h j) k) (W.w_cl (h j) k)) ck sc.
Definition Up_cut (c : nat) (w1 w2 : list V.tev) : Prop := exists qu, Up_asks hostv h M c qu /\ Cut (fun j => W.w_or (h j) c) M qu (Px_got h c) cu su w1 w2.
Theorem down_there k : exists w1 w2, Down_cut k w1 w2.
Proof.
  destruct (fi_cd _ _ Fi) as (C1 & C2 & C3). destruct (down_reading cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do k) as (pa & Rg).
  exact (conn_cut _ _ _ _ _ _ _ Down _ pa (down_server cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do k) (down_asking cc cd1 cd2 hostv Ct1 h M H k) Rg ck sc C1 C2 C3 (fi_down _ _ Fi k)).
Qed.
Theorem up_there c u : nth_error (m_cs (W.w_px (h M))) c = Some u -> exists w1 w2, Up_cut c w1 w2.
Proof.
  intros E. destruct (fi_cu _ _ Fi) as (C1 & C2 & C3). destruct (fi_up _ _ Fi c u E) as (qu & As & Ke).
  pose proof (up_server cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do c qu As) as Sv. destruct (up_reading cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do c (sv_shows _ _ _ Sv)) as (pa & Rg).
  destruct (conn_cut _ _ _ _ _ _ _ (Up c) _ pa Sv (up_asking cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do c qu As) Rg cu su C1 C2 C3 Ke) as (w1 & w2 & Q). exists w1, w2, qu. auto.
Qed.

(** The steps of the proxy, by themselves. *)
Variables (g : nat -> mst) (N : nat) (f : nat -> nat).
Hypotheses (Hg : History cd1 (zs hostv) g N) (Fm : f M = N) (Mo : forall i j, i <= j -> j <= M -> f i <= f j) (At : forall n, n <= M -> g (f n) = W.w_px (h n)) (On : forall n, n <= N -> exists j, j <= M /\ g n = W.w_px (h j)).
Lemma at_end : g N = W.w_px (h M). Proof. rewrite <- Fm. apply At. apply le_n. Qed.
(** V-B01 *)
Theorem client_seen (w1 w2 : nat -> list V.tev) k : Down_cut k (w1 k) (w2 k) -> Client_seen (zs hostv) g N A w1 w2 k.
Proof.
  intros [C1 Cw C2 C3 C4 C5 C6 C7 C8 C9]. split.
  - exact C1.
  - exact Logic.I.
  - exact C2.
  - exact C3.
  - intros i x (l & o & El & _). rewrite at_end in El. apply C5. assert (Q : exists a z, req_end cd1 (nd k M) i = Some (a, z)) by (unfold req_end; rewrite El; eauto). destruct Q as (a & z & Q). destruct (ak_end _ _ _ _ _ _ (down_asking cc cd1 cd2 hostv Ct1 h M H k) M i a z (le_n M) Q) as (q & w & Nq & _). apply nth_error_Some. congruence.
  - intros x p Md. apply C6 in Md. rewrite at_end. destruct (at_wire _ _ (nd_at cc cd1 cd2 hostv h M H k M (le_n M))) as (z & Ez). apply (f_equal (@length byte)) in Ez. rewrite length_app in Ez. lia.
  - intros x p q i Fo As. destruct (C8 _ _ _ _ Fo As) as (k' & j & e & K & I & E & <-). destruct (later cd1 (zs hostv) g N Hg (f k') N (eq_ind _ (fun z => f k' <= z) (Mo k' M K (le_n M)) _ Fm) (le_n N)) as [_ _ LR LI].
    specialize (LR k). specialize (LI k j p). rewrite (At k' K) in LR, LI. destruct (ro_each _ _ LR _ _ E) as (e' & E' & Q & _). exists j, e'. auto.
Qed.
(** V-B02 *)
Theorem server_seen (Ws : nat -> list V.tev) c u w1 w2 : nth_error (m_cs (g N)) c = Some u -> Ws c = w1 ++ w2 -> Up_cut c w1 w2 -> Server_seen g N B Ws c u.
Proof.
  intros Eu Ew (qu & Au & [C1 Cw C2 C3 C4 C5 C6 C7 C8 C9]). rewrite at_end in Eu. assert (Lq : len qu = len (X.u_att u)).
  { rewrite <- (Forall2_length (proj1 Au)), (twin_asked _ _ _ Eu). unfold renum. rewrite length_map, length_combine, length_seq. apply Nat.min_id. }
  split; rewrite ?Ew.
  - exact C1.
  - exact Logic.I.
  - intros j Q. apply C5 in Q. lia.
  - intros n v r q y Ln Ev Ir Fr Ho. destruct (On n Ln) as (j & J & Ej). rewrite Ej in Ev. apply In_nth_error in Ir as (m & Er).
    destruct (row_at cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do c j v m r J Ev Er) as ((_ & _ & _ & Fo & _) & e & Ee & (No & _ & _ & a & q0 & _ & Na & _)). destruct (got_there h c j v m r Ev Er) as (gr & G & _). rewrite Fo. split.
    + apply C9. exists j, m, (X.r_beg r), (XO.rd_to v r), gr, (X.r_fin r), e. auto 8.
    + apply C5. pose proof (more_nth _ _ _ _ (tw_later cc cd1 cd2 hostv h M H c j M J (le_n M)) Na) as Na'. rewrite <- (Forall2_length (proj1 Au)). apply nth_error_Some. congruence.
  - intros q y Lq'. apply C7. pose proof (po_fits _ _ _ (pool_all _ _ _ (W.ba_px _ _ _ _ (Ba M (le_n M)))) _ _ Eu) as Ft. destruct (W.ba_got _ _ _ _ (Ba M (le_n M)) _ _ Eu) as (z & Ez). apply (f_equal (@length Z)) in Ez. unfold D.octz in Ez. rewrite length_map, length_app in Ez. lia.
Qed.
End RUN.

(** Where at most one request is on the connection nothing is asked of the
    texts. *)
Lemma short_keeps px qu n E : len qu <= 1 -> n <= len qu -> (forall e, In e E -> D.e_no e < n) -> Keeps_part px qu n E.
Proof.
  intros Lq Ln Lt. split; [intros j q u _ Q; lia|intros j q u _ Q; lia|]. intros e e' q u I I' _ Q _. pose proof (Lt _ I'). lia.
Qed.
Section FEW.
Variables (h : nat -> W.world) (M : nat).
Hypotheses (H : W.phist_w cc cd1 cd2 hostv h M) (Do : Domain_p hostv (h M)).
Theorem down_most k : taken_n (q_n (m_cl (W.w_px (h M)) k)) <= len (down_asks h M k) /\ forall e, In e (D.s_resp (q_n (m_cl (W.w_px (h M)) k))) -> D.e_no e < taken_n (q_n (m_cl (W.w_px (h M)) k)).
Proof.
  destruct (down_reading cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do k) as (pa & Rg).
  pose proof (one_so _ _ _ _ _ _ _ Down _ pa (down_server cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do k) (down_asking cc cd1 cd2 hostv Ct1 h M H k) Rg) as So. split; [eapply so_most; exact So|eapply so_for; exact So].
Qed.
Theorem up_most c qu : Up_asks hostv h M c qu -> taken_n (W.w_or (h M) c) <= len qu /\ forall e, In e (D.s_resp (W.w_or (h M) c)) -> D.e_no e < taken_n (W.w_or (h M) c).
Proof.
  intros As. pose proof (up_server cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do c qu As) as Sv. destruct (up_reading cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do c (sv_shows _ _ _ Sv)) as (pa & Rg).
  pose proof (one_so _ _ _ _ _ _ _ (Up c) _ pa Sv (up_asking cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do c qu As) Rg) as So. split; [eapply so_most; exact So|eapply so_for; exact So].
Qed.
(** A client that asks once. *)
Theorem down_once k px : len (starts_of (W.w_ev (h M) k)) <= 1 -> Keeps_part px (down_asks h M k) (taken_n (q_n (m_cl (W.w_px (h M)) k))) (D.s_resp (q_n (m_cl (W.w_px (h M)) k))).
Proof. intros Lq. destruct (down_most k) as (A1 & A2). apply short_keeps; [unfold down_asks; rewrite length_map; exact Lq|exact A1|exact A2]. Qed.
End FEW.

(** *** Where nothing is done *)
Definition still : W.world := W.World (fun _ => []) (fun _ => cfresh) m0 (fun _ => D.s0).
Lemma still_runs : W.phist_w cc cd1 cd2 hostv (fun _ => still) 0.
Proof. split; [split; reflexivity|intros n Q; lia]. Qed.
Lemma still_seen k w1 w2 g N : w1 k = [] -> w2 k = [] -> m_cl (g N) k = Cl D.s0 None [] -> Client_seen (zs hostv) g N A w1 w2 k.
Proof.
  intros E1 E2 E. split; rewrite ?E1, ?E2, ?E.
  - exact (L.g_here _ LA).
  - exact Logic.I.
  - exact (L.g_unmade_yet _ LA).
  - auto.
  - intros i x (l & o & El & _). destruct i; discriminate El.
  - intros x p Md. destruct (L.g_unmade_yet _ LA _ _ Md).
  - intros x p q i Fo. destruct (L.g_unmade_yet _ LA x p). left. eauto.
Qed.
Lemma keeps_none px : Keeps_part px [] 0 []. Proof. split; [intros [|j] q u Q; discriminate Q|intros [|j] q u Q; discriminate Q|intros e e' q u []]. Qed.
End WORLD.
(** So a connection on which nothing was done has no desync. *)
Lemma still_quiet (cd : D.code) (hostv : bytes) ck sc : Contracts cd -> hostv <> [] -> Expecting cd -> c_persist ck = true -> k_persist sc = true -> k_lv sc = Must ->
  ~ FvHttp.TRRelay.Desync_on (L.g_side (V.engine_part (FvHttp.QARead.std sc) ck sc) []).
Proof.
  intros Ct Nh Ex C1 C2 C3. set (cc := fun _ : nat => ck). assert (Fi : Fit hostv ck ck sc sc (fun _ => still) 0).
  { split; auto.
    - intros k. constructor.
    - intros k. exact (keeps_none _).
    - intros [|c] u Q; discriminate Q. }
  destruct (down_there cc cd cd hostv Ct Ct Nh Ex ck ck sc sc _ 0 (still_runs cc cd cd hostv) Fi 0) as (w1 & w2 & [R _ _ _ Q _ _ _ _ _]).
  exact (quiet_nil _ _ (V.part_lawful _ ck sc (FvHttp.QABound.solid_std sc)) R Logic.I Q).
Qed.

(** ** The execution of SD 2.1 *)
Section JOINT.
Variables (cc : nat -> ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Exp : Expecting cd2).
Variables (ck cu : ccfg) (sc su : scfg).
Local Abbreviation A := (V.engine_part (FvHttp.QARead.std sc) ck sc).
Local Abbreviation B := (V.engine_part (FvHttp.QARead.std su) cu su).
(** [t] is an execution of SD 2.1 of the execution [h] of the programs, up to
    the moment [M]: [g] is what the proxy does in it, [Ls] its loans, [w1 k]
    and [w2 k] the connection of client [k], [Ws c] connection [c] of the pool. *)
Record Joint_sd (h : nat -> W.world) (M : nat) (g : nat -> mst) (N : nat) (Ls : list deal) (w1 w2 Ws : nat -> list V.tev) (K : nat) (t : list (L.jev (Y.many A) B)) : Prop := mkJointSd {
  js_pool : History cd1 (zs hostv) g N;
  js_end : g N = W.w_px (h M);
  js_all : forall n, n <= N -> exists j, j <= M /\ g n = W.w_px (h j);
  js_laid : exists f, f M = N /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\ (forall n, n <= M -> g (f n) = W.w_px (h n)) /\ forall n, n < M -> f (Datatypes.S n) <= Datatypes.S (f n);
  js_loans : lrun cd1 (zs hostv) (W.w_px (h M)) Ls;
  js_down : forall k, Down_cut cc ck sc h M k (w1 k) (w2 k) \/ (w1 k = [] /\ w2 k = [] /\ m_cl (W.w_px (h M)) k = Cl D.s0 None []);
  js_up : forall c u, nth_error (m_cs (W.w_px (h M))) c = Some u -> exists v1 v2, Ws c = v1 ++ v2 /\ Up_cut hostv cu su h M c v1 v2;
  js_run : L.JRun (Y.many A) B t;
  js_record : L.On_record (Y.many A) B t;
  js_goods : L.Goods (Y.many A) B t;
  js_quiet : ~ L.Link_desync (Y.many A) B t;
  js_dn : forall k, k < K -> Y.at_c k (L.dn (Y.many A) B t) = w1 k ++ w2 k;
  js_rest : forall k, K <= k -> m_cl (W.w_px (h M)) k = Cl D.s0 None [] /\ Y.at_c k (L.dn (Y.many A) B t) = [];
  js_ups : forall c, c < len (m_cs (W.w_px (h M))) -> L.ups (Y.many A) B c t = Ws c;
  js_sent : forall c j k i, Y.Sent_for A B t c j k i <-> c < len (m_cs (W.w_px (h M))) /\ L.Is_asked (L.g_side B (Ws c)) j /\ nth_error (loans c Ls) j = Some (k, i);
  js_drawn : forall k x p l, L.Rec_of (Y.many A) B t (k, x) p (Some l) -> drawn_for g N (L.g_X B) tt k p = Some l;
  js_none : forall c j, ~ Y.Sent_own A B t c j;
  js_ledger : PoolRight.Ledger A B t }.
(** V-B03 *)
Theorem pool_sd21 h M : W.phist_w cc cd1 cd2 hostv h M -> Fit hostv ck cu sc su h M -> exists g N Ls w1 w2 Ws K t, Joint_sd h M g N Ls w1 w2 Ws K t.
Proof.
  intros H Fi. destruct (handed cc cd1 cd2 hostv h M H) as (g & N & f & Ls & (Hg & Fm & Mo & At & On & Sp) & R & Q).
  assert (E : g N = W.w_px (h M)) by (rewrite <- Fm; apply At; apply le_n).
  destruct (clients_end cd1 (zs hostv) g N Hg N (le_n N)) as (K0 & Kq). rewrite E in Kq.
  destruct (pick_for (fun k (x : list V.tev * list V.tev) => Down_cut cc ck sc h M k (fst x) (snd x)) ([], []) K0) as (F & F1 & F2).
  { intros k _. destruct (down_there cc cd1 cd2 hostv Ct1 Ct2 Nh Exp ck cu sc su h M H Fi k) as (v1 & v2 & C). exists (v1, v2). exact C. }
  destruct (pick_for (fun c (x : list V.tev * list V.tev) => Up_cut hostv cu su h M c (fst x) (snd x)) ([], []) (len (m_cs (W.w_px (h M))))) as (G & G1 & _).
  { intros c Lc. destruct (nth_error (m_cs (W.w_px (h M))) c) as [u|] eqn:Eu; [|apply nth_error_None in Eu; lia]. destruct (up_there cc cd1 cd2 hostv Ct1 Ct2 Nh Exp ck cu sc su h M H Fi c u Eu) as (v1 & v2 & C). exists (v1, v2). exact C. }
  set (w1 := fun k => fst (F k)). set (w2 := fun k => snd (F k)). set (Ws := fun c => fst (G c) ++ snd (G c)).
  assert (Dn : forall k, Down_cut cc ck sc h M k (w1 k) (w2 k) \/ (w1 k = [] /\ w2 k = [] /\ m_cl (W.w_px (h M)) k = Cl D.s0 None [])).
  { intros k. destruct (Nat.lt_ge_cases k K0) as [Lt|Ge]; [left; exact (F1 k Lt)|right]. unfold w1, w2. rewrite (F2 k Ge). split; [reflexivity|]. split; [reflexivity|exact (Kq k Ge)]. }
  assert (Upc : forall c u, nth_error (m_cs (W.w_px (h M))) c = Some u -> exists v1 v2, Ws c = v1 ++ v2 /\ Up_cut hostv cu su h M c v1 v2).
  { intros c u Eu. exists (fst (G c)), (snd (G c)). split; [reflexivity|]. apply G1. apply nth_error_Some. congruence. }
  assert (Cs : forall k, Client_seen (zs hostv) g N A w1 w2 k).
  { intros k. destruct (Dn k) as [C|(E1 & E2 & E3)]; [exact (client_seen cc cd1 cd2 hostv Ct1 ck sc h M H g N f Hg Fm Mo At w1 w2 k C)|]. apply still_seen; [exact E1|exact E2|]. rewrite E. exact E3. }
  assert (Ss : forall c w, nth_error (m_cs (g N)) c = Some w -> Server_seen g N B Ws c w).
  { intros c u Eu. destruct (Upc c u ltac:(rewrite <- E; exact Eu)) as (v1 & v2 & Ew & C). exact (server_seen cc cd1 cd2 hostv Ct1 Ct2 Nh Exp ck cu sc su h M H Fi g N f Fm At On Ws c u v1 v2 Eu Ew C). }
  destruct (fi_cd _ _ _ _ _ _ _ Fi) as (C1 & C2 & C3). destruct (fi_cu _ _ _ _ _ _ _ Fi) as (C4 & C5 & C6).
  pose proof (still_quiet cd2 hostv ck sc Ct2 Nh Exp C1 C2 C3) as Ea. pose proof (still_quiet cd2 hostv cu su Ct2 Nh Exp C4 C5 C6) as Eb.
  assert (St : Y.Steady A) by (intros t0 e; exists (V.pconn [e]); apply V.pconn_app).
  destruct (Q A B w1 w2 Ws tt (V.part_lawful _ ck sc (FvHttp.QABound.solid_std sc)) St (V.part_lawful _ cu su (FvHttp.QABound.solid_std su)) Logic.I Logic.I Ea Eb Cs Ss) as (K & t & J1 & J2 & J3 & J4 & (J5 & _) & J6 & J7 & J8 & J9 & J11 & J10).
  rewrite E in *. exists g, N, Ls, w1, w2, Ws, K, t. split; eauto.
  apply J10. split.
  - intros k _. destruct (Dn k) as [[_ _ _ _ X _ _ _ _ _]|(-> & -> & _)]; [exact X|exact Ea].
  - intros c Lc. destruct (nth_error (m_cs (W.w_px (h M))) c) as [u|] eqn:Eu; [|apply nth_error_None in Eu; lia]. destruct (Upc c u Eu) as (v1 & v2 & -> & (qu & _ & [_ _ _ _ X _ _ _ _ _])). exact X.
Qed.
(** An octet that client [k] uses for its request [i]: it is on record
    what it was taken from, which may be nothing, and all of that was made for
    a request that was sent for request [i] of [k]. *)
Theorem used_source h M g N Ls w1 w2 Ws K t k x p i : Joint_sd h M g N Ls w1 w2 Ws K t -> FvHttp.TRRelay.s_takes (L.g_side A (Y.at_c k (L.dn (Y.many A) B t))) x p i ->
  exists l, L.Rec_of (Y.many A) B t (k, x) p (Some l) /\ forall c y q, In (c, (y, q)) l -> exists q' j,
    FvHttp.TRRelay.s_for (L.g_side B (L.ups (Y.many A) B c t)) y q q' /\ FvHttp.TRRelay.s_deeds (L.g_side B (L.ups (Y.many A) B c t)) (FvHttp.TRDesync.Asked q' j) /\ nth_error (loans c Ls) j = Some (k, i).
Proof.
  intros J U. assert (St : Y.Steady A) by (intros t0 e; exists (V.pconn [e]); apply V.pconn_app).
  destruct (Y.many_source A (V.part_lawful _ ck sc (FvHttp.QABound.solid_std sc)) St B (V.part_lawful _ cu su (FvHttp.QABound.solid_std su)) t (js_run _ _ _ _ _ _ _ _ _ _ J) (js_goods _ _ _ _ _ _ _ _ _ _ J) k x p i (js_record _ _ _ _ _ _ _ _ _ _ J) (js_quiet _ _ _ _ _ _ _ _ _ _ J) U) as (l & R & Q).
  exists l. split; [exact R|]. intros c y q I. destruct (Q c y q I) as (q' & j & F1 & F2 & F3). exists q', j. split; [exact F1|]. split; [exact F2|]. exact (proj2 (proj2 (proj1 (js_sent _ _ _ _ _ _ _ _ _ _ J c j k i) F3))).
Qed.
End JOINT.
