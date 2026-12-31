(** * IV1075 (file DeltaClientRow): the client's requests on one connection,
      in either form, as HAProxy reads them

    The client writes the messages [us] of the strict grammar, each by length
    or chunked, one behind the other, and then anything ([Row]).  How the
    octets arrive, and what they are held with in the buffer, is open.

    - [row_ends]: the ends that HAProxy records of the requests that it read
      whole are the ends of the client's messages, in order;
    - [row_says]: a request that is whole says what the client's message of
      the same number says: control data, content, fields and trailers;
    - [row_part] (in the middle of a request): the content taken so far is a
      front part of the content of the client's message with that number, for
      a chunked body too, and the octets used lie in that message.
    Nothing is assumed about what HAProxy finds: that the two agree follows
    from its own run.  [TlrReads] is a premise about the program.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HapHeaders HapReq HFOctets.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapIncObs HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapCap.
From IVLife Require HapLife HapTaken.
From IVLife Require Import LifeHS HapMany HapSafe HapFeed HapFwdObs.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide.
From DMHaproxy Require Import HapProxy.
From IVDelta Require Import DeltaAnySpans DeltaTable DeltaDuo DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqCut DeltaSeqNgx DeltaSeqJoint DeltaClientChunk.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** What the client wrote *)
Definition Cmsg (u : bytes) (q : request) : Prop := (exists cl, ReqOctets strict u q cl) /\ req_method q <> m_connect /\ One_host q.
Record Row (row : bytes) (us : list bytes) (qs : list request) : Prop := mkRow { rw_msgs : Forall2 Cmsg us qs; rw_all : exists v, row = concat us ++ v }.
(** Where the first [n] messages end. *)
Definition bounds (us : list bytes) (n : nat) : list nat := map (fun i => length (concat (firstn (S i) us))) (seq 0 n).
Lemma bounds_S us n : bounds us (S n) = bounds us n ++ [length (concat (firstn (S n) us))].
Proof. unfold bounds. rewrite seq_S, map_app. reflexivity. Qed.
Lemma concat_S (us : list bytes) n (u : bytes) : nth_error us n = Some u -> concat (firstn (S n) us) = concat (firstn n us) ++ u.
Proof.
  revert n. induction us as [|v us IH]; intros [|n] E; cbn [nth_error] in E; try discriminate E; [injection E as <-; cbn; apply app_nil_r|]. cbn [firstn concat]. rewrite <- app_assoc. f_equal. exact (IH n E).
Qed.
Lemma concat_cut (us : list bytes) n (u : bytes) : nth_error us n = Some u -> concat us = concat (firstn n us) ++ u ++ concat (skipn (S n) us).
Proof. intros E. rewrite app_assoc, <- (concat_S _ _ _ E), <- concat_app, firstn_skipn. reflexivity. Qed.

Section ANY.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HT : TlrReads (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Local Abbreviation Ds := (DStep K Q (no_undo K) cap).
Local Abbreviation Run := (DRun K Q (no_undo K) cap).
Variable B : octs.
Hypothesis LB : length B <= cap.
Local Abbreviation cur c := (snd (c_at c)).
Local Abbreviation QCOK := (quiet_ok K Kok Kq C OK).
Definition Live (w : dst K) : Prop := d_stat K w = DGo \/ d_stat K w = DBlk.

(** ** One request, from the run alone *)
Lemma now_used B1 tr o w : Run B1 tr (o, w) -> Live w -> (forall k, d_st K w <> MHdr k) ->
  exists u, B1 ++ d_recvd K tr = u ++ left K (o, w) /\ RqInv (whole0 K C) (d_view K w (offs o)) u.
Proof.
  intros R G N. destruct (demux_sem K Kok Q (no_undo K) cap QCOK ltac:(discriminate) _ _ _ R) as (r & Rs & A).
  assert (A' : exists q, r = RReq _ q /\ q = d_view K w (offs o)).
  { unfold Agrees in A. destruct G as [G|G]; rewrite G in A; destruct r as [b0 s|k' p|q]; try tauto; try (exfalso; eapply N; apply A); eauto; destruct A as (A & _); eauto. }
  destruct A' as (q & -> & ->). clear A. inversion Rs as [| |q Qa]; subst. destruct Qa as [h0 b1 s m n st fl len l hs b' evs P (Hc & Kb) Hr E].
  destruct (quiet_point K Kq C _ _ _ _ P) as (-> & Qu). destruct (quiet_req K Kok C OK Kq QOK (h0 ++ h_recvd evs) evs (d_view K w (offs o))) as (h1 & n1 & l1 & hs1 & E1 & Hr1); [eapply QReq; [exact Qu|exact Hc|exact Hr|reflexivity]|].
  exists (h_used (EvHead (firstn n1 h1) l1 hs1 :: evs)). split; [|exact (hap_run_inv _ (ic_whole _ _ _ OK _ (qk_k0 K Kok C Kq QOK)) _ _ _ Hr1)].
  pose proof (hrun_account _ _ _ _ Hr1) as Ac. unfold left. cbn [q_buf d_view fst snd] in Ac |- *. rewrite <- Ac. rewrite E. exact E1.
Qed.

Definition req_of (w : dst K) (l : hline) : hreq := HReqd l (d_hdrs K w) (d_flags K w) (d_data K w) (d_tlrs K w).
Definition Holds_all (q : request) (w : dst K) : Prop := exists l, d_line K w = Some l /\ Says q (hap_request (req_of w l)).

Theorem one_whole B1 tr o w z u q v : Run B1 tr (o, w) -> Live w -> d_st K w = MDone -> Cmsg u q -> (B1 ++ d_recvd K tr) ++ z = u ++ v ->
  B1 ++ d_recvd K tr = u ++ left K (o, w) /\ Holds_all q w.
Proof.
  intros R G D ((cl & O) & Nc & Oh) E. destruct (now_used _ _ _ _ R G ltac:(intros k; congruence)) as (x & Ex & I). unfold RqInv in I. cbn [q_state d_view q_flags q_hdrs q_line q_data q_tlrs q_curr] in I. rewrite D in I.
  destruct I as (c & st & len & l & Hh & El & I).
  assert (X : exists wb, x = c ++ wb /\ Reads (whole0 K C) c wb (req_of w l)).
  { destruct st; try (destruct I as (I & _); discriminate I).
    - destruct I as (_ & w0 & d & Hw & g & t & y & Hg & -> & Ed & Ht). exists (w0 ++ g ++ t). split; [reflexivity|]. exists MSize, len. split; [exact Hh|]. cbn [req_of r_data r_tlrs r_flags]. rewrite Ed.
      exact (BoChunk _ _ _ _ _ _ _ _ _ _ eq_refl Hw Hg Ht).
    - destruct I as (_ & -> & Hc & Hz & Et). exists (d_data K w). split; [reflexivity|]. exists MData, len. split; [exact Hh|]. cbn [req_of r_data r_tlrs r_flags]. rewrite Et. apply BoCount; [reflexivity|]. rewrite (Hz eq_refl), N.add_0_r in Hc. exact Hc.
    - destruct I as (_ & -> & Ed & Et). exists []. rewrite app_nil_r. split; [reflexivity|]. exists MDone, len. split; [exact Hh|]. cbn [req_of r_data r_tlrs r_flags]. rewrite Ed, Et. apply BoNone. reflexivity. }
  destruct X as (wb & -> & Rd). rewrite <- app_assoc in Ex.
  assert (Lc : length c <= cap) by exact (head_within K Kok Kq C cap OK QOK _ _ _ _ _ _ _ _ _ _ _ R ltac:(intros k; congruence) Ex Hh).
  assert (Zc : (Z.of_nat (length c) <= 2147483647)%Z) by (clear - Lc Hcap; unfold octs, bytes in *; lia).
  destruct O as (_ & O). specialize (O v). rewrite <- E, Ex, <- !app_assoc in O.
  destruct (any_ahead _ _ _ _ _ _ _ _ _ HR HT Zc Rd (eq_refl : bare_cr_chunk strict = false) O Nc Oh) as (S & Ev). split; [|exists l; auto].
  rewrite Ex, <- !app_assoc, Ev, !app_assoc in E. apply app_inv_tail in E. rewrite Ex, app_assoc. exact E.
Qed.

(** ** The step in which a request becomes whole, and those after it *)
Lemma whole_live B1 tr x v y : Run B1 tr x -> Ds x v y -> d_st K (snd x) <> MDone -> d_st K (snd y) = MDone -> Live (snd y).
Proof.
  intros R St N Dn. pose proof (loc_run K Q (no_undo K) cap _ _ _ R) as Lo. unfold LocOk, Live in *.
  destruct St; cbn [fst snd set_buf set_eos set_stat set_body set_tlr set_req set_hdr set_sc d_stat d_st] in *; auto; try tauto; try congruence.
  - match goal with B : BodyCall _ _ _ _ _ _ _ _ |- _ => destruct B as (q' & _ & _ & _ & (d & Ew & _) & _) end. rewrite Ew. cbn [set_body d_stat]. auto.
  - exfalso. match goal with B : BodyCall _ _ _ _ _ _ _ _ |- _ => destruct B as (q' & (Rb & _) & _ & _ & (d & Ew & _) & Er) end. rewrite Ew in Dn. cbn [set_body d_st] in Dn. refine (err_state _ _ _ _ Rb eq_refl _ Dn). congruence.
  - exfalso. match goal with B : BodyCall _ _ _ _ _ _ _ _ |- _ => destruct B as (q' & (Rb & _) & _ & _ & (d & Ew & _) & Er) end. rewrite Ew in Dn. cbn [set_body d_st] in Dn. destruct Er as (_ & _ & _ & _ & Er & _). congruence.
  - destruct (d_st K w); try congruence; cbn [set_sc set_buf d_stat]; tauto.
Qed.
Lemma done_same x v y : Ds x v y -> d_st K (snd x) = MDone -> left K y = left K x ++ dev_recv K v /\
  d_line K (snd y) = d_line K (snd x) /\ d_hdrs K (snd y) = d_hdrs K (snd x) /\ d_flags K (snd y) = d_flags K (snd x) /\ d_data K (snd y) = d_data K (snd x) /\ d_tlrs K (snd y) = d_tlrs K (snd x).
Proof.
  intros S Dn. unfold left. destruct S; cbn [fst snd] in *; try congruence; try (exfalso; unfold inbody in *; destruct H as [H|[H|H]]; congruence);
    cbn [offs dev_recv set_buf set_eos set_stat d_st d_buf skipn d_line d_hdrs d_flags d_data d_tlrs]; rewrite ?app_nil_r; auto 8.
  rewrite Dn. cbn [set_sc set_buf d_st d_buf skipn d_line d_hdrs d_flags d_data d_tlrs]. auto 8.
Qed.
Lemma holds_done q x v y : Ds x v y -> d_st K (snd x) = MDone -> Holds_all q (snd x) -> Holds_all q (snd y).
Proof. intros S Dn (l & El & H). destruct (done_same _ _ _ S Dn) as (_ & E1 & E2 & E3 & E4 & E5). exists l. unfold req_of in *. rewrite E1, E2, E3, E4, E5. auto. Qed.

(** ** The connection *)
Section ROW.
Variables (row : bytes) (us : list bytes) (qs : list request).
Hypothesis RW : Row row us qs.
Record At_row (c : client K) : Prop := mkAtRow {
  ar_run : exists B1 tr1, Run B1 tr1 (c_at c) /\ c_had c = concat (firstn (c_n c) us) ++ B1 ++ d_recvd K tr1;
  ar_ends : map snd (c_upto c) = bounds us (c_n c) ++ upto_now K c;
  ar_whole : forall u q, nth_error us (c_n c) = Some u -> nth_error qs (c_n c) = Some q -> d_st K (cur c) = MDone -> c_had c = concat (firstn (c_n c) us) ++ u ++ left K (c_at c) /\ Holds_all q (cur c) }.
Definition Rowed (c : client K) : Prop := (exists z, c_had c ++ z = row) -> c_n c <= length us -> At_row c.

Lemma msg_at n u q : nth_error us n = Some u -> nth_error qs n = Some q -> Cmsg u q.
Proof. destruct RW as [F _]. clear - F. revert n. induction F as [|a b l m H F IH]; intros [|n] E1 E2; cbn in E1, E2; try discriminate; [congruence|eauto]. Qed.
Lemma row_first : Rowed (h_c (start K Q B)).
Proof.
  intros _ _. split; cbn [start h_c c_at c_had c_n c_upto snd].
  - exists B, []. split; [apply DRun0; exact LB|]. cbn. rewrite app_nil_r. reflexivity.
  - reflexivity.
  - discriminate.
Qed.
Lemma row_feed c v y : Rowed c -> Ds (c_at c) v y -> Rowed (feed K c v y).
Proof.
  intros I S (z & Ez) Ln. cbn [feed c_had c_n] in Ez, Ln. rewrite <- app_assoc in Ez. destruct (I (ex_intro _ _ Ez) Ln) as [(B1 & tr1 & R & Eh) Ee Ew]. clear I.
  pose proof (DRunS _ _ _ _ _ _ _ _ _ R S) as R'.
  assert (Eh' : c_had c ++ dev_recv K v = concat (firstn (c_n c) us) ++ B1 ++ d_recvd K (tr1 ++ [v])).
  { rewrite Eh. unfold d_recvd. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r, <- !app_assoc. reflexivity. }
  split; cbn [feed c_at c_had c_n c_upto].
  - exists B1, (tr1 ++ [v]). auto.
  - unfold upto_now in *. cbn [feed c_at c_had]. destruct (is_whole K (cur c)) eqn:W; cbn [negb andb].
    + apply whole_st in W as Dn. destruct (done_step K Kq C cap _ _ _ S Dn) as (Dn' & Ll). apply whole_st in Dn' as W'. rewrite W', app_nil_r, Ee, Ll, length_app. do 2 f_equal. lia.
    + rewrite app_nil_r in Ee. destruct (is_whole K (snd y)); rewrite ?map_app, Ee; [|cbn [map]; rewrite ?app_nil_r; reflexivity]. cbn [map snd]. do 2 f_equal.
      destruct y as [o w]. pose proof (offs_in K Kok Q (no_undo K) cap QCOK ltac:(discriminate) (qk_k0 _ _ _ _ QOK) _ _ _ _ R') as Lo.
      destruct (HapLife.run_del K Q (no_undo K) cap _ _ _ R') as (nd & Rd). pose proof (HapLife.deleted K Kok Q (no_undo K) cap QCOK ltac:(discriminate) (qk_k0 _ _ _ _ QOK) _ _ _ _ Rd) as Tl.
      apply (f_equal (@length _)) in Eh'. rewrite (length_app (concat _)), Tl in Eh'. unfold left. cbn [fst snd] in *. change (used_at o) with (offs o). rewrite Eh', length_skipn. unfold octs, bytes in *. lia.
  - intros u q Eu Eq Dn'. destruct (is_whole K (cur c)) eqn:W.
    + apply whole_st in W as Dn. destruct (Ew _ _ Eu Eq Dn) as (E1 & E2). split; [|exact (holds_done _ _ _ _ S Dn E2)]. rewrite E1, (proj1 (done_same _ _ _ S Dn)), <- !app_assoc. reflexivity.
    + assert (N : d_st K (cur c) <> MDone) by (intros D; apply whole_st in D; congruence).
      destruct (rw_all _ _ _ RW) as (rest & Er). rewrite app_assoc, Eh', Er, (concat_cut _ _ _ Eu), <- !app_assoc in Ez. apply app_inv_head in Ez. rewrite app_assoc in Ez.
      destruct y as [o w]. destruct (one_whole _ _ _ _ _ _ _ _ R' (whole_live _ _ _ _ _ R S N Dn') Dn' (msg_at _ _ _ Eu Eq) Ez) as (E1 & E2). split; [|exact E2]. rewrite Eh', E1. reflexivity.
Qed.
Lemma row_next w had n fr up fr' m d e m' w' : Rowed (Client (LOut, w) had n fr up) -> HapNext.At K kf m w -> Next cap m d e m' -> HapNext.At K kf m' w' -> length (d_buf K w ++ d) <= cap -> Rowed (Client (LOut, w') (had ++ d) (S n) fr' up).
Proof.
  intros I A N A' Lc (z & Ez) Ln. cbn [c_had c_n] in Ez, Ln. rewrite <- app_assoc in Ez. destruct (I (ex_intro _ _ Ez) ltac:(cbn; lia)) as [_ Ee Ew]. cbn [c_at c_had c_n c_upto snd] in *. clear I.
  assert (IO' : InitOk K Q kf) by (destruct IO; constructor; assumption). destruct (next_start K Q kf IO' cap m w d e m' w' A N A') as (Dn & _ & _ & _ & Ew').
  destruct (nth_error us n) as [u|] eqn:Eu; [|apply nth_error_None in Eu; lia].
  assert (Eq : exists q, nth_error qs n = Some q).
  { destruct (nth_error qs n) as [q|] eqn:Eq; [eauto|]. apply nth_error_None in Eq. pose proof (Forall2_length (rw_msgs _ _ _ RW)). lia. }
  destruct Eq as (q & Eq). destruct (Ew _ _ eq_refl Eq Dn) as (Eh & _). change (left K (LOut, w)) with (d_buf K w) in Eh.
  split; cbn [c_at c_had c_n c_upto snd].
  - destruct (begin_run K Q (no_undo K) cap e (d_buf K w ++ d) [] (LOut, begin K Q e (d_buf K w ++ d)) Lc ltac:(constructor)) as (tr' & R & Er). exists (d_buf K w ++ d), tr'. unfold begin in R. rewrite Ew'. split; [exact R|].
    rewrite Er, Eh, (concat_S _ _ _ Eu). cbn. rewrite app_nil_r, <- !app_assoc. reflexivity.
  - rewrite Ee, bounds_S. unfold upto_now. cbn [c_at c_had snd]. replace (is_whole K w) with true by (symmetry; apply whole_st; exact Dn). replace (is_whole K w') with false by (rewrite Ew'; destruct e; reflexivity).
    rewrite app_nil_r. do 2 f_equal. change (left K (LOut, w)) with (d_buf K w). rewrite Eh, (concat_S _ _ _ Eu), !length_app. unfold octs, bytes in *. lia.
  - intros u' q' _ _ X. exfalso. rewrite Ew' in X. destruct e; discriminate X.
Qed.
Lemma row_step x x' : hxstep K Q kf cap x x' -> Rowed (h_c (hx_b K x)) -> Rowed (h_c (hx_b K x')).
Proof.
  assert (Bs : forall s s', hstep K Q kf cap s s' -> Rowed (h_c s) -> Rowed (h_c s')).
  { intros s s' S I. destruct S; cbn [h_c] in *; try exact I; try (apply row_feed; assumption). eapply row_next; eassumption. }
  intros S I. destruct S; cbn [hx_b with_back h_c] in *; try exact I; eapply Bs; eassumption.
Qed.
Theorem row_run x : seq_run K Kq C kf cap B x -> Rowed (h_c (hx_b K x)).
Proof. induction 1 as [|x x' _ IH S _]; [exact row_first|exact (row_step _ _ S IH)]. Qed.

(** What HAProxy received is the client's, as far as it goes. *)
Definition Row_got (x : hx K) : Prop := exists z, c_had (h_c (hx_b K x)) ++ z = row.

(** *** The ends *)
Theorem row_ends x : seq_run K Kq C kf cap B x -> Row_got x -> let c := h_c (hx_b K x) in c_n c < length us -> ends K x = bounds us (length (ends K x)).
Proof.
  intros R O c Ln. destruct (row_run x R O ltac:(fold c; lia)) as [_ Ee Ew]. fold c in Ee, Ew. unfold ends. fold c. unfold upto_now in Ee. destruct (is_whole K (cur c)) eqn:W.
  - assert (E : map snd (c_upto c) = bounds us (S (c_n c))).
    { rewrite Ee, bounds_S. do 2 f_equal. destruct (nth_error us (c_n c)) as [u|] eqn:Eu; [|apply nth_error_None in Eu; lia]. destruct (nth_error qs (c_n c)) as [q|] eqn:Eq; [|apply nth_error_None in Eq; pose proof (Forall2_length (rw_msgs _ _ _ RW)); lia].
      apply whole_st in W. destruct (Ew _ _ eq_refl eq_refl W) as (Eh & _). rewrite Eh, (concat_S _ _ _ Eu), !length_app. unfold octs, bytes in *. lia. }
    rewrite E. unfold bounds at 3. rewrite length_map, length_seq. reflexivity.
  - rewrite app_nil_r in Ee. rewrite Ee. unfold bounds at 3. rewrite length_map, length_seq. reflexivity.
Qed.

(** *** What a whole request says *)
Theorem row_says x u q : seq_run K Kq C kf cap B x -> Row_got x -> let c := h_c (hx_b K x) in nth_error us (c_n c) = Some u -> nth_error qs (c_n c) = Some q -> d_st K (cur c) = MDone ->
  c_had c = concat (firstn (c_n c) us) ++ u ++ left K (c_at c) /\ Holds_all q (cur c).
Proof. intros R O c Eu Eq D. assert (Ln : c_n c < length us) by (apply nth_error_Some; congruence). exact (ar_whole _ (row_run x R O ltac:(fold c; lia)) _ _ Eu Eq D). Qed.

(** *** In the middle of a request *)
Theorem row_part x u q : seq_run K Kq C kf cap B x -> Row_got x -> let c := h_c (hx_b K x) in nth_error us (c_n c) = Some u -> nth_error qs (c_n c) = Some q ->
  Live (cur c) -> (forall k, d_st K (cur c) <> MHdr k) ->
  exists y, c_had c = concat (firstn (c_n c) us) ++ y ++ left K (c_at c) /\ length y <= length u /\ exists b, req_body q = d_data K (cur c) ++ b.
Proof.
  intros R O c Eu Eq G N. assert (Ln : c_n c < length us) by (apply nth_error_Some; congruence). destruct (row_run x R O ltac:(fold c; lia)) as [(B1 & tr1 & R1 & Eh) _ Ew]. fold c in R1, Eh, Ew.
  destruct O as (z & Ez). fold c in Ez. destruct (is_whole K (cur c)) eqn:W.
  { apply whole_st in W. destruct (Ew _ _ Eu Eq W) as (E1 & (l & _ & Sy)). exists u. split; [exact E1|]. split; [apply le_n|]. exists []. rewrite app_nil_r. symmetry. exact (sa_body _ _ Sy). }
  assert (Nd : d_st K (cur c) <> MDone) by (intros D; apply whole_st in D; congruence). destruct (c_at c) as [o w] eqn:Ec. cbn [snd] in *.
  destruct (now_used _ _ _ _ R1 G N) as (y & Ey & I). exists y. split; [rewrite Eh, Ey; reflexivity|].
  destruct (msg_at _ _ _ Eu Eq) as ((cl & Oc) & Nc & _). destruct (rw_all _ _ _ RW) as (rest & Er). rewrite Eh, Ey, Er, (concat_cut _ _ _ Eu), <- !app_assoc in Ez. apply app_inv_head in Ez.
  assert (By : forall c0 d st fl len l hs, y = c0 ++ d -> HHead (whole0 K C) c0 st fl len l hs -> (Z.of_nat (length c0) <= 2147483647)%Z).
  { intros c0 d st fl len l hs -> Hh. rewrite <- app_assoc in Ey. pose proof (head_within K Kok Kq C cap OK QOK _ _ _ _ _ _ _ _ _ _ _ R1 N Ey Hh). clear - H Hcap. unfold octs, bytes in *. lia. }
  destruct (used_part _ _ _ _ _ _ _ _ HR I N Nd Ez By Oc Nc) as (Eb & Ly). split; [exact Ly|exact Eb].
Qed.
End ROW.
End ANY.

(** ** In the runs of HAProxy and nginx together *)
Section JOINT.
Variables (K : Type) (Kq : K -> Prop) (C : istages K) (kf : K -> N) (cap : nat) (B : octs) (cd : NgxSide.code) (Cl : bytes -> bytes -> bytes -> Prop).
Local Abbreviation Sq := (seq_proxy K Kq C kf cap B).
Local Abbreviation Og := (sq_origin cd).
(** So [row_ends], [row_says] and [row_part] are about each state of the
    joint runs in which the client's octets are a [Row]; the rest of the row
    may be anything, so also what the client writes later. *)
Theorem joint_got (j : joint Sq Og) : jo_run Sq Og Cl B j -> forall v, Row_got K (jo_client j ++ v) (jo_px j).
Proof.
  intros R v. assert (S : starts (c_had (h_c (hx_b K (jo_px j)))) (jo_client j)).
  { induction R as [p o Ep _ Co|j j' _ IH S]; [exact Co|]. destruct S as [c p r o x H|c p r o p' H H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_client jo_px] in *; try exact IH; [|exact H1].
    destruct IH as (y & ->). exists (y ++ x). rewrite <- app_assoc. reflexivity. }
  destruct S as (y & ->). exists (y ++ v). rewrite <- app_assoc. reflexivity.
Qed.
End JOINT.
