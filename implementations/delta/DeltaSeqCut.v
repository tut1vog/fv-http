(** * IV1070 (file DeltaSeqCut): the two streams of the client connection

    For any run of [DeltaSeqHap], any octets from the client and any number
    of requests:
    - [reqs]: the requests that HAProxy read whole, cut out of the octets
      that it received by its own records of where each ends ([c_upto]).
      They lie one behind the other from the first octet on, none is empty,
      number [n] is the one that HAProxy counts as [n], and a step leaves
      them or adds one ([cli_run], [reqs_on]).  Nothing is said of what the
      client meant;
    - what HAProxy wrote to the client lies one behind the other, from the
      first octet to the last, none is empty, and after the end of the
      connection there is no more ([out_run], [out_stop]).
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser RSer.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From IVLife Require Import LifeHS HapMany HapSafe HapFeed HapFwdObs.
From IVLife Require HapTaken HapLife.
From DMCommon Require Import MsgText Facts Compose.
From DMHaproxy Require Import HapProxy.
From DMHaproxy Require HapFacts.
From IVDelta Require Import DeltaAnySpans DeltaTable DeltaDuo DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaRespText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := (map (@length byte)).

(** ** Ends in order, and the texts between them *)
Fixpoint Asc (a : nat) (l : list nat) (z : nat) : Prop := match l with [] => a <= z | e :: l => a < e /\ Asc e l z end.
Fixpoint cuts (a : nat) (l : list nat) (h : bytes) : list bytes := match l with [] => [] | e :: l => at_place h (a, e) :: cuts e l h end.
Lemma asc_le l : forall a z, Asc a l z -> a <= z. Proof. induction l as [|e l IH]; intros a z H; [exact H|]. destruct H as (L & H). specialize (IH _ _ H). lia. Qed.
Lemma asc_up l : forall a z z', Asc a l z -> z <= z' -> Asc a l z'. Proof. induction l as [|e l IH]; intros a z z' H L; cbn in *; [lia|]. destruct H. split; [assumption|eauto]. Qed.
Lemma asc_contig l : forall a z z', Contig a l z -> z <= z' -> Asc a (map snd l) z'.
Proof. induction l as [|(b, c) l IH]; intros a z z' H L; cbn in *; [lia|]. destruct H as (-> & Q & H). split; [exact Q|]. exact (IH _ _ _ H L). Qed.
Lemma cuts_length l : forall a h, length (cuts a l h) = length l. Proof. induction l as [|e l IH]; intros a h; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma cuts_some l : forall a h, Asc a l (length h) -> forall u, In u (cuts a l h) -> 0 < length u.
Proof.
  induction l as [|e l IH]; intros a h H u I; [destruct I|]. destruct H as (L & H). pose proof (asc_le _ _ _ H) as Q. destruct I as [<-|I]; [|exact (IH _ _ H u I)]. rewrite DeltaCover.place_length by (cbn; lia). cbn. lia.
Qed.
Lemma cuts_on l : forall a h h' l', Asc a l (length h) -> length h <= length h' -> exists y, len (cuts a (l ++ l') h') = len (cuts a l h) ++ y.
Proof.
  induction l as [|e l IH]; intros a h h' l' H L; [eexists; reflexivity|]. destruct H as (Q & H). pose proof (asc_le _ _ _ H) as Q'. destruct (IH _ _ h' l' H L) as (y & E). exists y. cbn [app cuts map]. rewrite E, !DeltaCover.place_length by (cbn; lia). reflexivity.
Qed.
Lemma cuts_all l : forall a h, Asc a l (length h) -> concat (cuts a l h) = at_place h (a, last l a).
Proof.
  induction l as [|e l IH]; intros a h H; [unfold at_place; cbn; rewrite Nat.sub_diag; reflexivity|]. destruct H as (L & H). cbn [cuts concat]. rewrite (IH _ _ H). replace (last (e :: l) a) with (last l e) by (destruct l; [reflexivity|]; cbn; clear; revert n; induction l; intros; cbn; auto).
  assert (Le : e <= last l e) by (clear - H; revert e H; induction l as [|x l IH]; intros e H; [cbn; lia|]; destruct H as (Q & H); specialize (IH _ H); replace (last (x :: l) e) with (last l x); [lia|]; destruct l; [reflexivity|]; cbn; clear; revert n; induction l; intros; cbn; auto).
  unfold at_place. cbn [fst snd]. replace (last l e - a) with ((e - a) + (last l e - e)) by lia. rewrite <- (firstn_skipn (e - a) (skipn a h)) at 2. rewrite firstn_app, firstn_firstn, Nat.min_r by lia. f_equal.
  rewrite length_firstn, length_skipn. pose proof (asc_le _ _ _ H). rewrite Nat.min_l by lia. replace (e - a + (last l e - e) - (e - a)) with (last l e - e) by lia. rewrite skipn_skipn. do 2 f_equal. lia.
Qed.

Lemma msg_some c r f b : 0 < length (msg_text c r f b). Proof. unfold msg_text. rewrite length_app. cbn. lia. Qed.

Section ANY.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Local Abbreviation Ds := (DStep K Q (no_undo K) cap).
Variable B : octs.
Hypothesis LB : length B <= cap.
Local Abbreviation x0 := (begin K Q false B).
Local Abbreviation Log := (HapSafe.Log K Q (no_undo K) kf cap (nothing K) cap x0).
Local Abbreviation cur c := (snd (c_at c)).

(** ** The client connection *)
Definition upto_now (c : client K) : list nat := if is_whole K (cur c) then [length (c_had c) - length (left K (c_at c))] else [].
Record Cli (c : client K) : Prop := mkCli {
  cl_log : exists g tr, Log g tr (c_at c) /\ length g = c_n c /\ length (c_had c) = length B + length (later_got K g tr) /\ map snd (c_upto c) = map snd (HapTaken.taken_from K (length B) x0 g) ++ upto_now c;
  cl_no : map fst (c_upto c) = seq 0 (length (c_upto c)) }.
Lemma whole_st w : is_whole K w = true <-> d_st K w = MDone. Proof. unfold is_whole. destruct (d_st K w); split; congruence. Qed.
Lemma upto_len c : Cli c -> length (c_upto c) = c_n c + if is_whole K (cur c) then 1 else 0.
Proof. intros [(g & tr & _ & Lg & _ & E) _]. apply (f_equal (@length _)) in E. rewrite length_app, !length_map, from_len, Lg in E. rewrite E. unfold upto_now. destruct (is_whole K (cur c)); reflexivity. Qed.
Lemma cli_first : Cli (h_c (start K Q B)).
Proof.
  split; [|reflexivity]. exists [], []. split; [apply LLast; constructor|]. split; [reflexivity|]. split; [cbn; lia|]. reflexivity.
Qed.
Lemma cli_feed c v y : Cli c -> Ds (c_at c) v y -> Cli (feed K c v y).
Proof.
  intros I S. pose proof (upto_len c I) as Lu. destruct I as [(g & tr & R & Lg & Lh & Eu) No]. pose proof (log_move K Q kf cap _ _ _ _ S _ _ _ R) as R'.
  assert (Lh' : length (c_had c ++ dev_recv K v) = length B + length (later_got K g (tr ++ [v]))).
  { rewrite length_app, Lh. unfold later_got. rewrite !length_app. unfold d_recvd. rewrite flat_map_app, length_app. cbn [flat_map]. rewrite app_nil_r. lia. }
  destruct (is_whole K (cur c)) eqn:W.
  - apply whole_st in W as Dn. destruct (done_step K Kq C cap _ _ _ S Dn) as (Dn' & Ll). apply whole_st in Dn' as W'. split; cbn [feed c_at c_had c_n c_upto]; rewrite W; cbn [negb andb]; rewrite app_nil_r; [|exact No].
    exists g, (tr ++ [v]). split; [exact R'|]. split; [exact Lg|]. split; [exact Lh'|]. rewrite Eu. unfold upto_now. cbn [feed c_at c_had]. rewrite W, W', Ll, length_app. do 2 f_equal. lia.
  - destruct (is_whole K (snd y)) eqn:W'.
    + destruct (from_contig K Kok Kq C kf OK IO cap _ _ _ _ _ R' false B (length B) eq_refl LB (le_n _)) as (_ & e1 & B1 & tr1 & R1 & _). destruct y as [o w]. pose proof (offs_in K Kok Q (no_undo K) cap (quiet_ok K Kok Kq C OK) ltac:(discriminate) (qk_k0 _ _ _ _ QOK) _ _ _ _ R1) as Lo.
      split; cbn [feed c_at c_had c_n c_upto]; rewrite W, W'; cbn [negb andb].
      * exists g, (tr ++ [v]). split; [exact R'|]. split; [exact Lg|]. split; [exact Lh'|]. rewrite map_app, Eu. unfold upto_now. cbn [feed c_at c_had]. rewrite W, W', app_nil_r. cbn [map snd]. do 2 f_equal. unfold left. cbn [fst snd]. rewrite length_skipn.
        change (used_at o) with (offs o). cbn [snd] in *. pose proof (from_contig K Kok Kq C kf OK IO cap _ _ _ _ _ R' false B (length B) eq_refl LB (le_n _)) as (_ & e2 & B2 & tr2 & R2 & E2 & E3 & _). pose proof (proj1 (whole_st w) W') as Dn. pose proof (done_left K Kok Kq C OK cap _ _ _ R2 Dn) as Dl. unfold left in Dl. cbn [fst snd] in Dl. rewrite length_skipn, length_app, E2 in Dl.
        pose proof (got_from_all K g (tr ++ [v]) (length B)) as Ga.
        destruct (HapLife.run_del K Q (no_undo K) cap _ _ _ R2) as (nd & Rd). pose proof (HapLife.deleted K Kok Q (no_undo K) cap (quiet_ok K Kok Kq C OK) ltac:(discriminate) (qk_k0 _ _ _ _ QOK) _ _ _ _ Rd) as Tl. cbn [snd] in Tl. rewrite length_app, E2 in Tl. lia.
      * rewrite map_app, (length_app (c_upto c)), seq_app, No. cbn. rewrite Lu, Nat.add_0_r. reflexivity.
    + split; cbn [feed c_at c_had c_n c_upto]; rewrite W, W'; cbn [negb andb]; rewrite app_nil_r; [|exact No]. exists g, (tr ++ [v]). split; [exact R'|]. split; [exact Lg|]. split; [exact Lh'|]. rewrite Eu. unfold upto_now. cbn [feed c_at]. rewrite W, W'. reflexivity.
Qed.
Lemma cli_next w had n fr up fr' m d e m' w' : Cli (Client (LOut, w) had n fr up) -> HapNext.At K kf m w -> Next cap m d e m' -> HapNext.At K kf m' w' -> length (d_buf K w ++ d) <= cap -> Cli (Client (LOut, w') (had ++ d) (S n) fr' up).
Proof.
  intros [(g & tr & R & Lg & Lh & Eu) No] A N A' Lc. cbn [c_at c_had c_n c_upto snd] in *. assert (IO' : InitOk K Q kf) by (destruct IO; constructor; assumption).
  destruct (next_start K Q kf IO' cap m w d e m' w' A N A') as (Dn & _ & _ & _ & Ew). split; cbn [c_at c_had c_n c_upto snd]; [|exact No].
  exists (g ++ [Item K tr w [] d w']), []. split; [exact (log_next K Q kf cap w [] m d e m' w' A N A' Lc _ _ _ R)|]. split; [rewrite length_app, Lg; cbn; lia|].
  pose proof (got_from_all K g tr (length B)) as Ga. split.
  - rewrite length_app, Lh. unfold later_got. rewrite flat_map_app. cbn [flat_map i_steps i_idle]. rewrite !length_app. cbn. lia.
  - rewrite Eu, (proj1 (from_app K g _ _ _)), map_app. unfold upto_now. cbn [c_at c_had snd map i_steps i_end]. unfold is_whole at 1. rewrite Dn. replace (is_whole K w') with false by (rewrite Ew; destruct e; reflexivity).
    rewrite app_nil_r. do 2 f_equal. unfold left. cbn [fst snd offs skipn]. lia.
Qed.
Lemma cli_step x x' : hxstep K Q kf cap x x' -> Cli (h_c (hx_b K x)) -> Cli (h_c (hx_b K x')).
Proof.
  assert (Bs : forall s s', hstep K Q kf cap s s' -> Cli (h_c s) -> Cli (h_c s')).
  { intros s s' S I. destruct S; cbn [h_c] in *; try exact I; try (apply cli_feed; assumption). eapply cli_next; eassumption. }
  intros S I. destruct S; cbn [hx_b with_back h_c] in *; try exact I; eapply Bs; eassumption.
Qed.
Theorem cli_run x : seq_run K Kq C kf cap B x -> Cli (h_c (hx_b K x)).
Proof. induction 1 as [|x x' _ IH S _]; [exact cli_first|exact (cli_step _ _ S IH)]. Qed.
Definition ends (x : hx K) : list nat := map snd (c_upto (h_c (hx_b K x))).
Definition reqs (x : hx K) : list bytes := cuts 0 (ends x) (c_had (h_c (hx_b K x))).
Theorem ends_run x : seq_run K Kq C kf cap B x -> Asc 0 (ends x) (length (c_had (h_c (hx_b K x)))).
Proof.
  intros R. destruct (cli_run _ R) as [(g & tr & L & _ & Lh & Eu) _]. unfold ends. rewrite Eu. destruct (from_contig K Kok Kq C kf OK IO cap _ _ _ _ _ L false B (length B) eq_refl LB (le_n _)) as (Ct & e1 & B1 & tr1 & R1 & E1 & E2 & _). rewrite Nat.sub_diag in Ct.
  pose proof (got_from_all K g tr (length B)) as Ga. unfold upto_now. destruct (is_whole K (cur (h_c (hx_b K x)))) eqn:W.
  - apply whole_st in W. pose proof (done_left K Kok Kq C OK cap _ _ _ R1 W) as Dl. rewrite length_app, E1 in Dl. set (z := length (c_had (h_c (hx_b K x))) - length (left K (c_at (h_c (hx_b K x))))).
    change [z] with (map snd [(HapTaken.start_from K (length B) x0 g, z)]). rewrite <- map_app. eapply (asc_contig _ 0 z); [|lia]. apply contig_app. eexists. split; [exact Ct|]. cbn [Contig]. split; [reflexivity|]. split; [lia|reflexivity].
  - rewrite app_nil_r. eapply asc_contig; [exact Ct|]. lia.
Qed.
Lemma reqs_some x u : seq_run K Kq C kf cap B x -> In u (reqs x) -> 0 < length u. Proof. intros R. exact (cuts_some _ _ _ (ends_run x R) u). Qed.
Lemma reqs_on x x' : seq_run K Kq C kf cap B x -> hxstep K Q kf cap x x' -> Same_front (reqs x) (reqs x').
Proof.
  intros R S. assert (M : More (c_upto (h_c (hx_b K x))) (c_upto (h_c (hx_b K x'))) /\ More (c_had (h_c (hx_b K x))) (c_had (h_c (hx_b K x')))).
  { assert (Rf : forall {T : Type} (l : list T), More l l) by (intros T l; exists []; symmetry; apply app_nil_r). destruct S; cbn [hx_b]; try (match goal with X : hstep _ _ _ _ _ _ |- _ => destruct (HapFacts.hstep_onward _ _ _ _ _ _ X); split; assumption end); split; apply Rf. }
  destruct M as ((y & E) & (d & F)). unfold reqs, ends, Same_front. rewrite E, map_app. apply cuts_on; [exact (ends_run x R)|]. rewrite F, length_app. lia.
Qed.

(** ** What is written to the client *)
Record Out (s : HapProxy.st K) : Prop := mkOut {
  ou_at : Contig 0 (map wv_at (g_wr (h_log s))) (length (p_out (h_p s)));
  ou_end : p_fend (h_p s) = true -> p_fcur (h_p s) = None }.
Lemma contig_snoc l a z n : Contig a (map wv_at l) z -> 0 < n -> forall i f m, Contig a (map wv_at (l ++ [WrEv i f (z, z + n) m])) (z + n).
Proof. intros H L i f m. rewrite map_app. apply contig_app. exists z. split; [exact H|]. cbn. split; [reflexivity|]. split; [lia|reflexivity]. Qed.
Lemma out_base s s' : hstep K Q kf cap s s' -> Out s -> Out s'.
Proof.
  intros S [A E]. destruct S; cbn [h_p h_log p_out p_fend p_fcur g_wr open_stream with_heap] in *; try (split; cbn [h_p h_log p_out p_fend p_fcur g_wr open_stream with_heap]; auto; congruence); (split; cbn [h_p h_log p_out p_fend p_fcur g_wr]; [|auto]); rewrite length_app; apply contig_snoc; auto; try apply msg_some.
  match goal with X : _ <> [] |- _ => destruct t; [congruence|cbn; lia] end.
Qed.
Lemma out_step x x' : hxstep K Q kf cap x x' -> Out (hx_b K x) -> Out (hx_b K x').
Proof.
  intros S I. destruct S; cbn [hx_b] in *; try (eapply out_base; eassumption); [split; cbn; [exact (ou_at _ I)|congruence]| | | | |]; destruct I as [A E]; [split; [exact A|exact E]..|].
  split; cbn [h_p h_log p_out p_fend p_fcur g_wr] in *; [|intros F; specialize (E F); discriminate E]. rewrite (length_app z). apply contig_snoc; [exact A|]. rewrite length_app. pose proof (chk_some kp why r). lia.
Qed.
Theorem out_run x : seq_run K Kq C kf cap B x -> Out (hx_b K x).
Proof. induction 1 as [|x x' _ IH S _]; [split; cbn; [reflexivity|discriminate]|exact (out_step _ _ S IH)]. Qed.
Theorem out_stop x x' : seq_run K Kq C kf cap B x -> hxstep K Q kf cap x x' -> p_fend (h_p (hx_b K x)) = true -> p_out (h_p (hx_b K x')) = p_out (h_p (hx_b K x)) /\ p_fend (h_p (hx_b K x')) = true.
Proof.
  intros R S F. pose proof (ou_end _ (out_run _ R) F) as N. destruct S; cbn [hx_b with_back h_p p_out p_fend p_fcur] in *; auto; try congruence; match goal with X : hstep _ _ _ _ _ _ |- _ => destruct X; cbn in *; auto; congruence end.
Qed.
(** The pairing of [HapFacts], here too. *)
Theorem pair_seq x : seq_run K Kq C kf cap B x -> HapFacts.Pair (h_p (hx_b K x)) (h_log (hx_b K x)).
Proof.
  induction 1 as [|x x' _ IH S _]; [split; cbn; try discriminate; try reflexivity; intros w m []|].
  destruct S; cbn [hx_b with_back h_p h_log] in *; try (eapply HapFacts.pair_step; eassumption).
  { destruct IH as [P1 P2 P3 P4 P5]. unfold open_stream. split; cbn [p_heap p_bcur p_fcur p_got p_back]; auto.
    - intros b Eb. destruct (P2 b Eb) as (sb & X1 & X2). exists sb. rewrite HapFacts.upd_off by congruence. auto.
    - intros b [= <-]. rewrite HapFacts.upd_at. eexists. split; reflexivity.
    - intros b sb Eb. destruct (Nat.eq_dec b a) as [->|N]; [rewrite HapFacts.upd_at in Eb; injection Eb as <-; split; [discriminate|constructor]|]. rewrite HapFacts.upd_off in Eb by exact N. exact (P4 b sb Eb). }
  5: { match goal with X : hp _ = Some _ |- _ => rename X into Ea end. destruct (HapFacts.pa_down _ _ IH a eq_refl) as (s1 & E1 & Gn). cbn [h_p h_log p_heap p_got] in *. rewrite Ea in E1. injection E1 as <-. destruct (HapFacts.pa_heap _ _ IH a s Ea) as (S1 & S2). cbn [h_p h_log] in *.
    eapply (HapFacts.pair_put _ _ _ _ a s _ IH); try reflexivity; cbn [h_p h_log p_heap p_bcur p_fcur p_got p_back g_for g_rd g_wr so_fin so_no so_lab]; auto.
    - exists []. symmetry. apply app_nil_r.
    - split; cbn [so_fin so_no so_lab]; [discriminate|exact S2].
    - intros w0 m Iw Sw. apply in_app_or in Iw as [Iw|[<-|[]]]; [auto|]. right. cbn [wv_src wv_no wv_fin] in *. rewrite <- Gn. exact (S1 m Sw). }
  all: eapply (HapFacts.pair_same _ _ _ _ IH); try reflexivity; auto.
Qed.
End ANY.
