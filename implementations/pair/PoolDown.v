(** * IV1408 (file PoolDown): the connection of each client, when the proxy
      takes its responses from a shared pool

    Of [PoolWorld]: any number of clients, one proxy with its pool, and an
    origin at the end of each connection of the pool.

    - [down_server], [down_asking], [down_reading]: the connection of client
      [k] is one that [OneLine] speaks of.  What is said of its responses is
      [ClientOwn.Reads], which [linked_all] has proved for each client;
    - [down_part] (IV1408): so at every moment that connection is an execution
      of the interface of SD 2.1, and SD 2.1 finds no desync in it.

    [Keeps_part] is a premise, as in [PartNgx]: the texts say that the
    connection is kept where it was used again.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TRRelay TRLinks TRMade1 TRPart1 QARead.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFPersist HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqAgree RespAgree ReuseAgree PartRead PairFacts PairSD.
From IVDelta Require Import DeltaSerial.
From IVPair Require Import PairLined ClientTexts ClientRun GoodText ClientOwn PageAfter PartRun PartSeen PartFull PartText PartHeld PoolView PoolAlone PoolPick PoolMade PoolSides PoolWorld PoolLinked OneLine OneEnd OneRead.
From IVPair Require ClientOwn.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.

Section WORLD.
Variables (cc : nat -> ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Exp : Expecting cd2).
Variables (h : nat -> world) (M : nat).
Hypotheses (H : phist_w cc cd1 cd2 hostv h M) (Do : Domain_p hostv (h M)).
Local Abbreviation Ba j K := (basic_all cc cd1 cd2 hostv h M j H K).
Local Abbreviation Ln j K := (linked_all cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do j K).
Local Abbreviation Step j K := (Hist.hi_step _ _ _ _ H j K).
Variable k : nat.
Local Abbreviation nd j := (q_n (m_cl (w_px (h j)) k)).
Local Abbreviation ev j := (w_ev (h j) k).
Local Abbreviation kc j := (w_cl (h j) k).
Lemma ev_step j : j < M -> exists x, ev (S j) = ev j ++ x.
Proof.
  intros K. destruct (Step j K) as [i e k' _ _ _|i p' _ _ _ _|c u o' _ _ _]; cbn [w_ev]; try (exists []; symmetry; apply app_nil_r).
  destruct (Nat.eq_dec k i) as [->|N]; [rewrite put_at; eauto|rewrite put_off by exact N; exists []; symmetry; apply app_nil_r].
Qed.
Lemma ev_goes j j' : j <= j' -> j' <= M -> exists x, ev j' = ev j ++ x.
Proof. induction 1 as [|j' L IH]; intros K; [exists []; symmetry; apply app_nil_r|]. destruct (IH ltac:(lia)) as (x & E). destruct (ev_step j' ltac:(lia)) as (y & ->). rewrite E, <- app_assoc. eauto. Qed.
Lemma nd_moves j : j < M -> nd (S j) = nd j \/ XL.moves cd1 (nd j) (nd (S j)).
Proof.
  intros K. destruct (Step j K) as [i e k' _ _ _|i p' S _ _ _|c u o' _ _ _]; cbn [w_px]; auto.
  destruct (Nat.eq_dec k i) as [->|N]; [rewrite after_at; exact (XL.pstep_moves _ _ _ _ S)|rewrite after_off by exact N; auto].
Qed.
Lemma nd_at j : j <= M -> Nginx_at cd1 (nd j).
Proof. intros K. destruct (pool_view cd1 hostv _ (ba_px _ _ _ _ (Ba j K)) k) as (vs & vt & vr & pl & _ & R). destruct (alone_run _ _ _ R) as (p & Rp & Ep). exact (At_proxy _ _ _ _ Rp Ep). Qed.
Lemma nd_rows j : j <= M -> Rows (nd j).
Proof. intros K. destruct (pool_view cd1 hostv _ (ba_px _ _ _ _ (Ba j K)) k) as (vs & vt & vr & pl & _ & R). destruct (alone_run _ _ _ R) as (p & Rp & Ep). cbn [X.p_n] in Ep. rewrite <- Ep. exact (rows_proxy _ _ _ Rp). Qed.

Definition down_asks : list (request * bytes) := map (fun x => (asked_at x, text_at x)) (starts_of (ev M)).
Definition down_count (j : nat) : nat := len (starts_of (ev j)).
Lemma count_first j : j <= M -> firstn (down_count j) down_asks = map (fun x => (asked_at x, text_at x)) (starts_of (ev j)) /\ down_count j <= len down_asks.
Proof.
  intros K. destruct (ev_goes j M K (le_n M)) as (x & E). unfold down_asks, down_count. rewrite E. unfold starts_of. rewrite flat_map_app, map_app, firstn_app, length_app, !length_map, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r.
  split; [rewrite <- (length_map (fun x => (asked_at x, text_at x))); apply firstn_all|lia].
Qed.
Lemma count_text j : j <= M -> qtext (firstn (down_count j) down_asks) = c_out (kc j) ++ c_left (kc j).
Proof. intros K. rewrite (proj1 (count_first j K)). unfold qtext. rewrite map_map. exact (ow_line _ _ (ba_own _ _ _ _ (Ba j K) k)). Qed.
Lemma down_texts j q w : nth_error down_asks j = Some (q, w) -> exists cl, ReqOctets strict w q cl.
Proof.
  unfold down_asks. rewrite nth_error_map. destruct (nth_error _ j) as [x|] eqn:E; [|discriminate]. intros [= <- <-]. pose proof (ow_text _ _ (ba_own _ _ _ _ (Ba M (le_n M)) k)) as T. rewrite Forall_forall in T. exact (T _ (nth_error_In _ _ E)).
Qed.
Lemma down_line j : j <= M -> exists z, octz (qtext (firstn (down_count j) down_asks)) = D.s_got (nd j) ++ z.
Proof. intros K. rewrite (count_text j K). destruct (ba_up _ _ _ _ (Ba j K) k) as (z & Ez). unfold octz in *. rewrite map_app, Ez, <- app_assoc. eauto. Qed.
Theorem down_server : Server_end (fun j => nd j) M down_asks.
Proof.
  refine (server_end cd1 (fun j => nd j) M down_asks down_count Ct1 nd_at nd_moves down_texts down_line (nd_rows M (le_n M)) _).
  intros e I. apply In_nth_error in I as (i & N). unfold down_asks. rewrite map_map. pose proof (rr_fine _ _ _ (ln_reads _ _ (Ln M (le_n M)) k) i e N) as Q. rewrite <- (ow_sent _ _ (ba_own _ _ _ _ (Ba M (le_n M)) k)) in Q. exact Q.
Qed.
Theorem down_asking : Asking_end cd1 (fun j => nd j) M down_asks down_count (fun j => len (c_out (kc j))).
Proof.
  refine (asking_end cd1 (fun j => nd j) M down_asks down_count _ Ct1 nd_at down_texts down_line _ _ _ _).
  - unfold down_count, down_asks. now rewrite length_map.
  - intros j K. exact (proj2 (count_first j K)).
  - intros j K. rewrite (count_text j K), length_app. lia.
  - intros j K. destruct (ba_up _ _ _ _ (Ba j K) k) as (z & Ez). apply (f_equal (@length Z)) in Ez. unfold octz in Ez. rewrite length_map, length_app in Ez. lia.
Qed.
Theorem down_reading : exists pa, Reading_end (fun j => nd j) M (fun j => took_msg (cc k) (ev j) (kc j)) (len (taken_of (ev M))) pa.
Proof.
  apply (client_end (cc k) (fun j => ev j) (fun j => kc j) (fun j => nd j) M).
  - intros j K. exact (ln_reads _ _ (Ln j K) k).
  - exact nd_rows.
  - intros j K. exact (at_wire _ _ (nd_at j K)).
  - intros j K. exact (at_full _ _ (nd_at j K)).
  - intros j K. exact (ow_waits _ _ (ba_own _ _ _ _ (Ba j K) k)).
  - exact (sv_shows _ _ _ down_server).
  - intros j K. destruct (ev_goes j M K (le_n M)) as (x & ->). unfold taken_of. rewrite flat_map_app, length_app. lia.
Qed.
Definition Down_on : nat -> cfact -> Prop := One cd1 (fun j => nd j) M down_asks down_count (fun j => len (c_out (kc j))) (fun j => took_msg (cc k) (ev j) (kc j)) Down.
(** IV1408 *)
Theorem down_part ck sc : c_persist ck = true -> k_persist sc = true -> k_lv sc = Must -> Keeps_part (k_proxy sc) down_asks (taken_n (nd M)) (D.s_resp (nd M)) ->
  exists pa t1 t2 t b, let std := QARead.std sc in TRMade1.RRun std ck sc (t1 ++ t2) b /\ TRPart1.PRun std ck sc t b /\ (exists ll v, Partly (k_proxy sc) down_asks (taken_n (nd M)) ll v (len (taken_of (ev M))) /\ Shown_full down_asks (taken_n (nd M)) ll v (len (taken_of (ev M))) (D.s_shut (nd M)) pa t1 t2 t) /\
    Full_seen std ck sc Down_on Down t (t1 ++ t2) /\ ~ TRRelay.Desync_on (TRLinks.pledge1 std ck sc (t1 ++ t2)) /\ ~ TRRelay.Desync_on (TRPart1.part_side std ck sc t).
Proof. intros A B C Ke. destruct down_reading as (pa & Rg). exists pa. exact (one_part _ _ _ _ _ _ _ _ _ _ down_server down_asking Rg ck sc A B C Ke). Qed.
End WORLD.
