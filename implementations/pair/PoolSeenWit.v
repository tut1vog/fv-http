(** * DELTA-V-B (file PoolSeenWit): the two clients of [PoolTwo], judged by
      SD 2.1

    The execution of [PoolTwo.two_clients]: two clients, one connection to the
    origin, and each asks once.  Its texts are fit ([two_fit]), so
    [PoolSeen.pool_sd21] is not empty.

    - [two_joint] (V-B03, V-B04): there is its execution of SD 2.1.  There is
      no desync in it; of the two requests on connection 0 the first was sent
      for request 0 of client 0 and the second for request 0 of client 1, and
      no other; and client 1 uses each octet of its response for its request
      0, with the source on record: octets of connection 0 that the proxy
      took there as the response to the second request.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Exec TROrigin TRDesync TRRelay TRLink TRMany TRPart1 QARead HFDuplex.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFPersist HFServerConn HFClientConn HFConn.
From DMCommon Require Import MsgText Facts Compose CommFacts.
From FvNgxBridge Require ReqLineStep.
From DMNginx Require NgxSide NgxNormal.
From DMNgxProxy Require NgxProxy.
From DMJoint Require PairRun PairTwo.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead PairFacts PairSD.
From IVPair Require Import ClientTexts ClientRun WholeWit OverText OverWit PartText PartHeld OneEnd OneRead OneLine PoolView PoolMade PoolLoans PoolLinked PoolUp PoolDown PoolSeen PoolTwo.
From IVPair Require PoolWorld OverNgx.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Import PairRun PairTwo.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation zsb := (FvNgxBridge.ReqLineStep.zs hostb).
Module W := IVPair.PoolWorld.

Section WIT.
Variables (ro : rrole) (lv : level).
Local Abbreviation cc := (fun _ : nat => cw ro lv).
Variables (ck cu : ccfg) (sc su : scfg).
Hypotheses (Pc : c_persist ck = true /\ k_persist sc = true /\ k_lv sc = Must) (Pu : c_persist cu = true /\ k_persist su = true /\ k_lv su = Must).
Local Abbreviation A := (V.engine_part (QARead.std sc) ck sc).
Local Abbreviation B := (V.engine_part (QARead.std su) cu su).
Section THIS.
Variables (h : nat -> W.world) (M : nat).
Hypotheses (H : W.phist_w cc cdp cdr hostb h M) (Tw : Twice_used (h M) tB).
Lemma two_dom : Domain_p hostb (h M). Proof. exact (tu_reach _ _ Tw). Qed.
Lemma each_once k : len (starts_of (W.w_ev (h M) k)) <= 1.
Proof.
  destruct k as [|[|k]].
  - rewrite (proj2 (proj2 (tu_first _ _ Tw))). apply Nat.leb_le. vm_compute. reflexivity.
  - rewrite (proj2 (proj2 (tu_second _ _ Tw))). apply Nat.leb_le. vm_compute. reflexivity.
  - rewrite (proj1 (tu_rest _ _ Tw (S (S k)) ltac:(lia))). cbn. lia.
Qed.
Lemma two_up px : exists qu, Up_asks hostb h M 0 qu /\ Keeps_part px qu (taken_n (W.w_or (h M) 0)) (NgxSide.s_resp (W.w_or (h M) 0)).
Proof.
  destruct (asks_exist cc cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H two_dom 0) as (qu & Am).
  assert (As : asked (twin (W.w_px (h M)) 0) = renum [a1; a2']) by (rewrite (twin_asked _ _ (both a2')); [reflexivity|rewrite (tu_conn _ _ Tw); reflexivity]).
  pose proof Am as Q. unfold Up_made in Q. rewrite As in Q. inversion Q as [|? [q1 x1] ? l1 [Q1 Q1'] Q2]; subst. inversion Q2 as [|? [q2 x2] ? l2 [Q3 Q3'] Q4]; subst. inversion Q4; subst. cbn [fst snd] in *.
  assert (Wr : IVPair.OverNgx.Writes [(q1, x1); (q2, x2)]).
  { subst x1 x2. intros [|[|[|j]]] q w N; cbn in N; try discriminate N; injection N as <- <-; [destruct (mo_text _ _ _ _ Q1') as (cl & U)|destruct (mo_text _ _ _ _ Q3') as (cl & U)];
      (eapply IVPair.OverNgx.writes_one; [exact U|vm_compute; reflexivity|vm_compute; reflexivity|apply req_text; vm_compute; reflexivity]). }
  pose proof (conj Am Wr) as Au. eexists. split; [exact Au|].
  destruct (up_most cc cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H two_dom 0 _ Au) as (Ln & Lt).
  apply keeps_part; [exact Ln| |intros e I; pose proof (Lt e I); lia]. rewrite (tu_origin _ _ Tw).
  destruct (Wr 0 _ _ eq_refl) as (cl & U). rewrite Q1 in U. change (X.a_text _) with up1 in U. assert (V : ReqOctets strict up1 uq1 false) by (apply req_text; vm_compute; reflexivity).
  destruct (req_one_cut _ _ _ _ _ _ _ _ _ (proj2 U []) (proj2 V [])) as (_ & (E1 & _ & E3 & E4 & _)). apply goes_on_two; [rewrite E1; vm_compute; reflexivity|].
  unfold ReqPersists. rewrite E3. apply P_11; [rewrite (HFDuplex.says_close_sim _ _ E4); vm_compute; reflexivity|vm_compute; lia].
Qed.
Theorem two_fit : Fit hostb ck cu sc su h M.
Proof.
  split; [exact Pc|exact Pu|exact two_dom| |].
  - intros k. exact (down_once cc cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H two_dom k (k_proxy sc) (each_once k)).
  - intros c u Q. rewrite (tu_conn _ _ Tw) in Q. destruct c as [|[|c]]; try discriminate Q. exact (two_up (k_proxy su)).
Qed.
(** What a client has read is of its request 0, the only one. *)
Lemma one_number k i a z g fin e : took_msg (cc k) (W.w_ev (h M) k) (W.w_cl (h M) k) i a z g fin -> nth_error (NgxSide.s_resp (q_n (m_cl (W.w_px (h M)) k))) i = Some e -> NgxSide.e_no e = 0.
Proof.
  intros _ E. destruct (down_most cc cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H two_dom k) as (A1 & A2). pose proof (A2 e (nth_error_In _ _ E)) as Q. unfold down_asks in A1. rewrite length_map in A1. pose proof (each_once k). lia.
Qed.
Lemma two_took k n : (k = 0 /\ n = n1) \/ (k = 1 /\ n = n2) -> took_msg (cc k) (W.w_ev (h M) k) (W.w_cl (h M) k) 0 0 n Complete true.
Proof.
  intros [(-> & ->)|(-> & ->)]; left; (split; [reflexivity|]).
  - rewrite (proj2 (proj2 (tu_first _ _ Tw))). exists 0. vm_compute. reflexivity.
  - rewrite (proj2 (proj2 (tu_second _ _ Tw))). exists 0. vm_compute. reflexivity.
Qed.
Lemma two_loans Ls : lrun cdp zsb (W.w_px (h M)) Ls -> loans 0 Ls = [(0, 0); (1, 0)] /\ forall c, 0 < c -> loans c Ls = [].
Proof.
  intros R. split; [|intros c Lc]; rewrite (loans_requests _ _ _ _ _ R); unfold nos; rewrite (tu_conn _ _ Tw).
  - rewrite (tu_who _ _ Tw). reflexivity.
  - destruct c as [|c]; [lia|]. destruct c; cbn; apply combine_nil.
Qed.
Section SD.
Variables (g : nat -> mst) (N : nat) (Ls : list deal) (w1 w2 Ws : nat -> list V.tev) (K : nat) (t : list (L.jev (Y.many A) B)).
Hypothesis J : Joint_sd cc cdp hostb ck cu sc su h M g N Ls w1 w2 Ws K t.
(** V-B04 *)
Theorem two_sent c j k i : Y.Sent_for A B t c j k i <-> c = 0 /\ i = 0 /\ (j = 0 /\ k = 0 \/ j = 1 /\ k = 1).
Proof.
  destruct (two_loans Ls (js_loans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J)) as (L0 & _). rewrite (js_sent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J), (tu_conn _ _ Tw). cbn [length]. split.
  - intros (Lc & _ & Q). assert (c = 0) as -> by lia. rewrite L0 in Q. destruct j as [|[|j]]; [injection Q as <- <-; auto|injection Q as <- <-; auto|destruct j; discriminate Q].
  - intros (-> & -> & Q). split; [lia|]. destruct (js_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J 0 (both a2') ltac:(rewrite (tu_conn _ _ Tw); reflexivity)) as (v1 & v2 & -> & (qu & Au & C)).
    assert (Lq : len qu = 2) by (rewrite <- (Forall2_length (proj1 Au)), (twin_asked _ _ (both a2')); [reflexivity|rewrite (tu_conn _ _ Tw); reflexivity]).
    split; [apply (cu_ask _ _ _ _ _ _ _ _ C); destruct Q as [(-> & _)|(-> & _)]; lia|]. rewrite L0. destruct Q as [(-> & ->)|(-> & ->)]; reflexivity.
Qed.
(** Each client uses its response for its own request 0. *)
Theorem two_uses k n p : (k = 0 /\ n = n1) \/ (k = 1 /\ n = n2) -> p < n -> TRRelay.s_takes (L.g_side A (Y.at_c k (L.dn (Y.many A) B t))) tt p 0.
Proof.
  intros Ok Lp. pose proof (two_took k n Ok) as T.
  destruct (down_reading cc cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H two_dom k) as (pa & Rg). destruct (rd_of _ _ _ _ _ Rg M 0 0 n Complete true (le_n M) T) as (e & E & _).
  assert (Lk : k < K). { destruct (Nat.lt_ge_cases k K) as [Lt|Ge]; [exact Lt|]. rewrite (proj1 (js_rest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J k Ge)) in E. discriminate E. }
  rewrite (js_dn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J k Lk). destruct (js_down _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J k) as [C|(_ & _ & Z)]; [|rewrite Z in E; discriminate E].
  apply (cu_takes _ _ _ _ _ _ _ _ C). exists M, 0, 0, n, Complete, true, e. split; [apply le_n|]. split; [exact T|]. split; [lia|]. split; [exact E|exact (one_number _ _ _ _ _ _ _ T E)].
Qed.
End SD.
End THIS.
(** V-B03, V-B04 *)
Theorem two_joint : exists h M g N Ls w1 w2 Ws K t, W.phist_w cc cdp cdr hostb h M /\ Twice_used (h M) tB /\ Joint_sd cc cdp hostb ck cu sc su h M g N Ls w1 w2 Ws K t /\
  loans 0 Ls = [(0, 0); (1, 0)] /\ (forall c j k i, Y.Sent_for A B t c j k i <-> c = 0 /\ i = 0 /\ (j = 0 /\ k = 0 \/ j = 1 /\ k = 1)) /\
  forall k n p, (k = 0 /\ n = n1) \/ (k = 1 /\ n = n2) -> p < n -> TRRelay.s_takes (L.g_side A (Y.at_c k (L.dn (Y.many A) B t))) tt p 0 /\
    exists l, L.Rec_of (Y.many A) B t (k, tt) p (Some l) /\ forall c y q, In (c, (y, q)) l -> c = 0 /\ exists q',
      TRRelay.s_for (L.g_side B (L.ups (Y.many A) B 0 t)) y q q' /\ TRRelay.s_deeds (L.g_side B (L.ups (Y.many A) B 0 t)) (TRDesync.Asked q' k).
Proof.
  destruct (two_clients ro lv) as (h & M & m & L0 & H & Tw & _). exists h, M.
  destruct (pool_sd21 cc cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting ck cu sc su h M H (two_fit h M H Tw)) as (g & N & Ls & w1 & w2 & Ws & K & t & J). exists g, N, Ls, w1, w2, Ws, K, t.
  destruct (two_loans h M Tw Ls (js_loans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J)) as (Q0 & Q1). split; [exact H|]. split; [exact Tw|]. split; [exact J|]. split; [exact Q0|]. split; [exact (two_sent h M Tw g N Ls w1 w2 Ws K t J)|].
  intros k n p Ok Lp. pose proof (two_uses h M H Tw g N Ls w1 w2 Ws K t J k n p Ok Lp) as U. split; [exact U|]. destruct (used_source cc cdp hostb ck cu sc su h M g N Ls w1 w2 Ws K t k tt p 0 J U) as (l & R & S). exists l. split; [exact R|].
  intros c y q I. destruct (S c y q I) as (q' & j & F1 & F2 & F3). destruct c as [|c]; [|rewrite (Q1 (Datatypes.S c) ltac:(lia)) in F3; destruct j; discriminate F3]. split; [reflexivity|]. exists q'. split; [exact F1|].
  rewrite Q0 in F3. destruct j as [|[|j]]; [injection F3 as <-; exact F2|injection F3 as <-; exact F2|destruct j; discriminate F3].
Qed.
End WIT.
