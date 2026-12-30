(** * IV1031 (file DeltaAnyLog): the requests to nginx only grow in number

    [DeltaAnyText.texts_any] gives, for one moment, the texts of the messages
    that HAProxy put on the server connection.  Here is what stays of them:
    - [length_any]: the length of a text is that of its head and the length
      of the body as the header section says, however much of the body has
      come;
    - [seen_on], [log_on]: a step of HAProxy keeps of each request it has
      read the start line, the fields and the length, and of each message
      the server connection's own settings; a new one goes behind them;
    - [texts_grow]: so the lengths of the texts go on from one moment to the
      next, and no message changes its place.
    Nothing is assumed of the client.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HFOctets FwdSer HapReqLine HapHeaders HapReq HapFull HapFwd ReqFwd ReqFwdSp HSSend.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapIncObs HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapCap.
From IVLife Require Import ConnSafe HapLife HapReuse LifeHS HapMany HapForward HapSafe HapOrigin HapBackConn HapOutput HapClose HapPtr RespEvents HapInterim HapPartial HapFeed HapFeedOut HapFeedSrc HapNums HapWire.
From IVLife Require HapRelay.
From FvHttp Require HapReq.
From IVDelta Require Import DeltaAnyRead DeltaAnyText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
From FvHttp Require Import HFSeq.
From IVDelta Require Import DeltaTable.

(** What a step of the reader keeps of a request it has read. *)
Definition Kept_r (K : Type) (w w' : dst K) : Prop := d_line K w' = d_line K w /\ d_hdrs K w' = d_hdrs K w /\ d_flags K w' = d_flags K w /\ d_body K w' = d_body K w.
Lemma kept_refl K w : Kept_r K w w. Proof. repeat split. Qed.
Definition room (K : Type) (p : phi) (w : dst K) : nat :=
  match d_line K w with Some lin => length (HapFeedOut.head_text p (HRec lin (d_hdrs K w) (d_flags K w) (d_body K w) [])) + N.to_nat (d_body K w) | None => 0 end.
Lemma room_kept K p w w' : Kept_r K w w' -> room K p w' = room K p w.
Proof. unfold room. intros (-> & -> & -> & ->). reflexivity. Qed.

Section ANY.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Local Abbreviation Past w := (forall k, d_st K w <> MHdr k).
Lemma body_kept w t r ev w' : Past w -> hflag F_CHNK (d_flags K w) = false -> Behind K C cap w -> inbody (d_st K w) -> BodyCall K Q cap w t r ev w' -> Kept_r K w w'.
Proof.
  intros N F Bh Ib (q' & (Br & _) & _ & _ & (d & -> & _) & _). destruct Bh as [(k & S)|(_ & [_ H2])]; [destruct (N k S)|].
  destruct (line_const _ (d_view K w t) _ _ N Br) as (L1 & L2 & _). destruct (by_count _ _ _ _ Br eq_refl F) as (_ & _ & Eb & _); [destruct (H2 F) as [X|X]; [left|right]; exact X|]. repeat split. exact Eb.
Qed.
Lemma step_kept x v y : DStep K Q (no_undo K) cap x v y -> Past (snd x) -> hflag F_CHNK (d_flags K (snd x)) = false -> Behind K C cap (snd x) -> Kept_r K (snd x) (snd y).
Proof.
  intros S N F Bh. destruct S; cbn [snd] in *; try (repeat split; fail); try (exfalso; eapply N; eassumption); try (eapply body_kept; eassumption).
  - match goal with X : BodyCall _ _ _ _ _ _ _ _ |- _ => pose proof (body_kept _ _ _ _ _ N F Bh H X) as Y end. exact Y.
  - match goal with X : BodyCall _ _ _ _ _ _ _ _ |- _ => pose proof (body_kept _ _ _ _ _ N F Bh H X) as Y end. exact Y.
  - destruct (d_st K w); repeat split.
Qed.

Section STATE.
Variables (B : octs) (s : sst K) (l : lst).
Hypotheses (LB : length B <= cap) (R : slog K Q kf cap (begin K Q false B) s l).
Local Abbreviation f := (s_f K s).
Local Abbreviation w := (cur K f).
Local Abbreviation log := (b_log (p_back (p_of K s))).
Hypothesis Sl : Settled K s.

(** A body that is still arriving is that of the last request. *)
Lemma data_last i w0 : nth_error (seen K f) i = Some w0 -> d_st K w0 = MData -> i = nreq K f /\ w0 = w.
Proof.
  intros Ew Sd. pose proof (nth_lt _ _ _ Ew) as Li. rewrite seen_len in Li. destruct (Nat.lt_ge_cases i (nreq K f)) as [L|L].
  - exfalso. destruct (front_exe _ _ _ _ _ _ _ R) as (Ef & X). unfold Exe in X. cbn [to_exec x_start x_kept x_steps x_end] in X. rewrite Ef in X.
    unfold seen in Ew. rewrite nth_error_app1 in Ew by (rewrite length_map; exact L). pose proof (nth_error_In _ _ Ew) as I. apply in_map_iff in I as (i0 & <- & I). destruct (kept_at K Kq C kf cap _ _ _ _ _ X i0 I) as (c & c' & d0 & e0 & w' & A & N & A').
    assert (IO' : InitOk K Q kf) by (destruct IO; constructor; assumption). pose proof (proj1 (next_start K Q kf IO' cap c _ d0 e0 c' w' A N A')). congruence.
  - assert (i = nreq K f) as -> by lia. rewrite seen_last in Ew. injection Ew as <-. auto.
Qed.
Lemma dom_flags r : head_dom r = true -> hflag F_CHNK (hr_flags r) = false.
Proof. unfold head_dom. rewrite !andb_true_iff, !negb_true_iff. tauto. Qed.
Theorem length_any n k g : nlog K Q kf cap (begin K Q false B) s l n -> nth_error log k = Some g ->
  exists i w0, nth_error (n_att n) k = Some i /\ i < p_got (p_of K s) /\ nth_error (seen K f) i = Some w0 /\ Past w0 /\ hflag F_CHNK (d_flags K w0) = false /\ Behind K C cap w0 /\ length (whole_text (pad_now K s) g) = room K (fst g) w0.
Proof.
  intros Nl Eg. destruct (forwarded _ _ _ _ _ _ _ _ Nl) as (_ & _ & Fw). destruct (owned _ _ _ _ _ _ _ _ Nl) as (Pt & _). destruct g as [p h]. destruct (Fw k _ Eg) as (i & Ei & _ & w0 & Ew & So). cbn [snd] in So. exists i, w0.
  assert (Hi : i < p_got (p_of K s)) by (pose proof (pt_low _ _ _ _ _ _ Pt) as X; rewrite Forall_forall in X; exact (X i (nth_error_In _ _ Ei))).
  pose proof (nth_error_In _ _ Ew) as Iw. pose proof (seen_any K Kok Kq C kf OK QOK IO cap B s l LB R w0 Iw) as Bh.
  destruct (so_some K w0 h So) as (lin & El & Cs). split; [exact Ei|]. split; [exact Hi|]. split; [exact Ew|].
  assert (N : Past w0) by (destruct Cs as [(Sd & _)|(Sd & _)]; rewrite Sd; discriminate). split; [exact N|]. pose proof Bh as Bh0. destruct Bh0 as [(k0 & X)|(_ & [_ Sc])]; [destruct (N _ X)|]. unfold room. rewrite El. cbn [fst].
  destruct Cs as [(Sd & Hh & _)|(Sd & Dh)].
  - assert (Hd : head_dom (rec_now K w0 lin) = true) by (unfold so_far in So; rewrite El, Sd in So; destruct (head_dom (rec_now K w0 lin)); [reflexivity|discriminate So]).
    pose proof (dom_flags _ Hd) as Nc. cbn [rec_now hr_flags] in Nc. split; [exact Nc|]. split; [exact Bh|].
    destruct (data_last i w0 Ew Sd) as (-> & ->). destruct (Sc Nc) as [(_ & Ct)|(X & _)]; [|congruence].
    assert (G : p_got (p_of K s) = S (nreq K f)) by (destruct (pt_got _ _ _ _ _ _ Pt) as [G|G]; [lia|exact G]). assert (Nz : d_curr K w <> 0%N) by (apply (Sl G Sd); congruence).
    assert (Cm : Coming K w). { split; [exact Sd|]. split; [|lia]. destruct (hflag F_CLEN (d_flags K w)) eqn:Fc; [reflexivity|]. exfalso.
      pose proof (read_any K C HR HM cap Hcap w lin Bh N El Hd) as Ra. pose proof (no_len K w lin Ra Hd Fc) as Z. congruence. }
    assert (Ln : (N.of_nat (length (pad_now K s)) = d_body K w)%N) by (unfold pad_now; rewrite length_app, repeat_length; lia).
    destruct (pad_whole K w lin h _ So El Cm Ln) as (HD & _). change (D (HRec lin (d_hdrs K w) (d_flags K w) (d_body K w) (pad_now K s)) = DFwd (shape (front_of (rec_now K w lin)) (pad_now K s) true)) in HD.
    pose proof (text_is p _ _ (good_seen K Kok Kq C kf OK QOK IO HR HM cap Hcap B s l LB R w lin _ _ Iw N El HD) HD) as Tx.
    unfold whole_text. cbn [fst snd]. rewrite Hh. cbn [shape hx_eom]. change (Htx (?a ++ BEoh :: dat ?b) false) with (shape a b false). rewrite (front_shape _ _ _ (proj1 (front_headed _))). unfold text. cbn [fst snd]. rewrite Tx. cbn [hr_data]. rewrite length_app. f_equal. lia.
  - pose proof (fwd_dom _ _ Dh) as Hd. pose proof (dom_flags _ Hd) as Nc. cbn [rec_now hr_flags] in Nc. split; [exact Nc|]. split; [exact Bh|].
    pose proof (text_is p _ _ (good_seen K Kok Kq C kf OK QOK IO HR HM cap Hcap B s l LB R w0 lin _ _ Iw N El Dh) Dh) as Tx. destruct (Sc Nc) as [(X & _)|(_ & Ct)]; [congruence|].
    unfold whole_text. cbn [fst snd]. destruct (d_message _ _ Dh) as (_ & _ & -> & _). unfold text. cbn [fst snd]. rewrite Tx. cbn [hr_data rec_now]. rewrite length_app. f_equal. lia.
Qed.
End STATE.

(** ** From one moment to the next *)
Section STEP.
Variables (B : octs) (s : sst K) (l : lst) (s' : sst K) (l' : lst).
Hypotheses (LB : length B <= cap) (R : slog K Q kf cap (begin K Q false B) s l) (S : sstep K Q kf cap s l s' l').
Theorem seen_on i w0 : i < p_got (p_of K s) -> nth_error (seen K (s_f K s)) i = Some w0 -> Past w0 -> hflag F_CHNK (d_flags K w0) = false -> Behind K C cap w0 -> exists w1, nth_error (seen K (s_f K s')) i = Some w1 /\ Kept_r K w0 w1.
Proof.
  intros Gi Ew N F Bh. assert (Mv : forall f v y, DStep K Q (no_undo K) cap (f_at K f) v y -> nth_error (seen K f) i = Some w0 -> exists w1, nth_error (seen K (move K f v y)) i = Some w1 /\ Kept_r K w0 w1).
  { intros f v y St E. unfold seen in *. cbn [move f_kept]. apply nth_snoc in E as [E|(-> & ->)]; [exists w0; split; [exact (nth_old _ _ _ _ E)|apply kept_refl]|]. exists (snd y). split; [apply nth_new|]. exact (step_kept _ _ _ St N F Bh). }
  destruct S; cbn [s_f] in *; try (exists w0; split; [exact Ew|apply kept_refl]); try (eapply Mv; eassumption).
  exists w0. split; [|apply kept_refl]. unfold seen in *. cbn [f_kept cur f_at snd]. rewrite map_app. cbn [map i_end]. exact (nth_old _ _ _ _ Ew).
Qed.
Lemma last_fst h (g : list (phi * htx)) : map fst (last_msg h g) = map fst g.
Proof. unfold last_msg. destruct g as [|a g IH] using rev_ind; [reflexivity|]. rewrite rev_app_distr. cbn [rev app]. destruct a as [p0 h0]. rewrite rev_involutive, !map_app. reflexivity. Qed.
Theorem log_on_any n : (exists t, n_att (note (nreq K (s_f K s)) (p_of K s) (p_of K s') n) = n_att n ++ t) /\ exists y, map fst (b_log (p_back (p_of K s'))) = map fst (b_log (p_back (p_of K s))) ++ y.
Proof.
  split. { unfold note. cbn [n_att]. destruct (_ =? _); [exists []; symmetry; apply app_nil_r|]. destruct (p_wait _); [eauto|exists []; symmetry; apply app_nil_r]. }
  unfold p_of. destruct S; cbn [s_q q_p with_stream with_heap took gave p_back]; try (exists []; rewrite app_nil_r; reflexivity).
  - unfold more_back. cbn [b_log]. exists []. rewrite app_nil_r. apply last_fst.
  - match goal with X : pstep _ _ _ _ _ |- _ => destruct X end; cbn [p_back]; try (exists []; rewrite app_nil_r; reflexivity).
    + match goal with X : bstep _ (EAttach _ _) _ |- _ => inversion X; subst end. cbn [b_log]. rewrite map_app. eauto.
    + match goal with X : bstep _ _ _, Y : ~ attaches _ |- _ => rewrite (proj1 (back_same _ _ _ X Y)) end. exists []. rewrite app_nil_r. reflexivity.
Qed.
Theorem texts_grow n : nlog K Q kf cap (begin K Q false B) s l n -> Settled K s -> Settled K s' ->
  Same_front (map (whole_text (pad_now K s)) (b_log (p_back (p_of K s)))) (map (whole_text (pad_now K s')) (b_log (p_back (p_of K s')))).
Proof.
  intros Nl Sl Sl'. set (n' := note (nreq K (s_f K s)) (p_of K s) (p_of K s') n). assert (Nl' : nlog K Q kf cap (begin K Q false B) s' l' n') by (eapply NLS; eassumption). assert (R' : slog K Q kf cap (begin K Q false B) s' l') by (eapply SLS; eassumption).
  destruct (log_on_any n) as ((t & Et) & (y & Ey)). fold n' in Et. set (la := b_log (p_back (p_of K s))) in *. set (lb := b_log (p_back (p_of K s'))) in *.
  assert (Le : length la <= length lb) by (apply (f_equal (@length _)) in Ey; rewrite length_app, !length_map in Ey; lia).
  unfold Same_front, bytes in *. exists (skipn (length la) (map (@length _) (map (whole_text (pad_now K s')) lb))). rewrite <- (firstn_skipn (length la) (map _ (map _ lb))) at 1. f_equal.
  apply (nth_ext _ _ 0 0); [rewrite length_firstn, !length_map; lia|]. intros k Lk. rewrite length_firstn, !length_map in Lk. assert (Lk' : k < length la) by lia. destruct (nth_some _ _ Lk') as (g & Eg). destruct (nth_some lb k ltac:(lia)) as (g' & Eg').
  assert (Ef : fst g' = fst g). { pose proof (map_nth_error fst _ _ Eg) as Q1. apply (nth_old _ y) in Q1. rewrite <- Ey, (map_nth_error fst _ _ Eg') in Q1. congruence. }
  destruct (length_any B s l LB R Sl n k g Nl Eg) as (i & w0 & Ei & Li & Ew & Pw & Fw & Bw & Ln). destruct (length_any B s' l' LB R' Sl' n' k g' Nl' Eg') as (i' & w1 & Ei' & _ & Ew' & _ & _ & _ & Ln').
  assert (i' = i) as -> by (apply (nth_old _ t) in Ei; rewrite <- Et, Ei' in Ei; congruence). destruct (seen_on i w0 Li Ew Pw Fw Bw) as (w2 & E2 & Kp). rewrite Ew' in E2. injection E2 as <-.
  apply nth_error_nth. rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Lk'), !nth_error_map, Eg'. cbn [option_map]. f_equal.
  symmetry. apply nth_error_nth. rewrite !nth_error_map, Eg. cbn [option_map]. f_equal. rewrite Ln, Ln', Ef. symmetry. exact (room_kept _ _ _ _ Kp).
Qed.
End STEP.
End ANY.
