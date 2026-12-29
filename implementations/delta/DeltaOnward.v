(** * QA-IV (file DeltaOnward): HAProxy goes on in its input

    [HapTaken] says how far HAProxy has read the client connection, by a
    function of one state.  Here is how these numbers of two states of one
    run compare: [ahead_] is kept by every step of the program
    ([steps_ahead]), whatever the state and whatever was sent.  Within one
    request:
    - in the header section the parser's place [h1m->next] never goes back
      ([DeltaLead] reads it as octets examined);
    - after it, nor do the octets that have left the buffer (consumed);
    - no request goes back to its header section.

    The place examined and the place consumed are not compared with each
    other: they are two numbers.  Nothing of the base is used. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Grammar Spec H1Ser HSExec HSRel.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapIncObs HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HeadStop HapNext HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapCap.
From IVLife Require Import ConnSafe HapLife HapReuse LifeHS HapMany HapForward HapSafe HapOrigin HapServer HapPartial HapFeed HapFeedSrc HapTaken.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section ON.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Local Abbreviation Run := (DRun K Q (no_undo K) cap).
Local Abbreviation Step := (DStep K Q (no_undo K) cap).

(** 0 in the header section, 2 when the request is complete. *)
Definition phase (s : hmst) : nat := match s with MHdr _ => 0 | MDone => 2 | _ => 1 end.
Lemma stage_phase T q e q' : HStage T q e q' -> 0 < phase (q_state q) -> phase (q_state q) <= phase (q_state q').
Proof. intros S L. destruct S; cbn [q_state q_eat q_fail] in *; try lia; rewrite H0 in *; cbn [phase] in *; try lia; repeat (match goal with |- context [if ?b then _ else _] => destruct b end); cbn; lia. Qed.
Lemma stages_phase T q evs q' : HapRun T q evs q' -> 0 < phase (q_state q) -> phase (q_state q) <= phase (q_state q').
Proof. induction 1 as [q|q h q1 e q2 R IH S]; intros L; [lia|]. specialize (IH L). pose proof (stage_phase _ _ _ _ S ltac:(lia)). lia. Qed.

Lemma undo_none : forall fl k b, no_undo K fl = Some k -> is_inv K Q (ISave K 0 0 k) b. Proof. discriminate. Qed.
Definition Live (w : dst K) : Prop := d_stat K w = DGo \/ d_stat K w = DBlk.
Theorem step_on B tr x v y : Run B tr x -> Step x v y -> Live (snd y) -> Live (snd x) /\
  length (left K y) <= length (left K x) + length (dev_recv K v) /\ phase (d_st K (snd x)) <= phase (d_st K (snd y)) /\
  (phase (d_st K (snd y)) = 0 -> d_next K (snd x) <= d_next K (snd y)).
Proof.
  intros R S Lv. pose proof (quiet_ok K Kok Kq C OK) as OQ. pose proof (loc_run _ _ _ _ _ _ _ R) as Lo.
  assert (Hd : forall t w k, x = (LLoop t, w) -> d_st K w = MHdr k -> t = 0 /\ is_inv K Q (d_sv K k w) (d_buf K w) /\ d_next K w <= length (d_buf K w)).
  { intros t w k -> E. pose proof Lo as G. unfold LocOk in G. cbn [fst snd] in G. destruct (run_header K Kok Q (no_undo K) cap OQ undo_none _ _ _ _ _ R E (or_introl G)) as (T & m & P).
    split; [exact T|]. split; [exact (proj1 (point_account K Kok Q (no_undo K) OQ undo_none _ _ _ _ P))|]. destruct (run_head K Kok Kq C OK cap _ _ _ _ _ R E G) as (Eb & Qu). pose proof (quiet_next K Kok Kq C kf OK IO cap _ _ Qu) as L. rewrite <- Eb in L. exact L. }
  unfold left, Live in *. destruct S; cbn [fst snd offs dev_recv set_buf set_stat set_eos set_sc set_hdr set_req set_body set_tlr d_buf d_st d_next d_stat length skipn] in *; try (exfalso; destruct Lv as [Lv|Lv]; discriminate Lv); try rewrite !length_app; rewrite ?length_skipn; try (split; [tauto|]; split; [lia|split; [lia|intros _; lia]]; fail).
  - (* octets that go through at once *) match goal with E : d_buf K w ++ d = x ++ y |- _ => apply (f_equal (@length _)) in E; rewrite !length_app in E end. match goal with E : d_st K w = MData |- _ => rewrite E end. cbn [phase].
    split; [tauto|]. split; [lia|]. split; [repeat (match goal with |- context [if ?b then _ else _] => destruct b end); cbn; lia|intros _; lia].
  - (* the parser waits *) match goal with E : d_st K w = MHdr k |- _ => destruct (Hd t w k eq_refl E) as (-> & I & Ln); rewrite E end. match goal with E : is_call K Q _ _ _ |- _ => rename E into Cl end. cbn [skipn firstn app] in *.
    destruct (ic_wait _ _ _ OQ _ _ _ _ I Cl) as (_ & Lb & Nx). split; [tauto|]. split; [lia|]. split; [cbn; lia|]. intros _. lia.
  - (* the header section is read *) match goal with E : d_st K w = MHdr k |- _ => destruct (Hd t w k eq_refl E) as (-> & I & Ln); rewrite E end. match goal with E : is_call K Q _ _ _ |- _ => rename E into Cl end. cbn [skipn firstn app] in *.
    destruct (ic_done _ _ _ OQ _ _ _ _ _ _ _ _ _ I Cl) as (k1 & Ok1 & Ps). destruct (ic_buf _ _ _ OQ _ _ _ _ _ _ _ _ _ Ok1 Ps) as (Lb & _).
    pose proof (head_state _ (ic_whole _ _ _ OQ k1 Ok1) _ _ _ _ _ _ _ (ex_intro _ b Ps)) as Hs. split; [tauto|]. split; [lia|]. split; [cbn; lia|]. destruct st; try destruct Hs; discriminate.
  - match goal with E : no_undo K _ = Some _ |- _ => discriminate E end.
  - (* a call on the body *) match goal with E : BodyCall K Q cap w t _ _ w' |- _ => rename E into Bc end. pose proof (body_stat K Q cap _ _ _ _ _ Bc) as Es. destruct Bc as (q' & (Br & _) & Lb & _ & (d0 & Ew & _) & _).
    pose proof (stages_phase _ _ _ _ Br) as Ph. cbn [d_view q_state] in Ph. assert (Ep : phase (d_st K w) = 1) by (match goal with E : inbody _ |- _ => destruct E as [E|[E|E]]; rewrite E; reflexivity end).
    assert (Eq : d_st K w' = q_state q') by (rewrite Ew; reflexivity). rewrite Es in Lv. split; [exact Lv|]. rewrite Eq, Ep in *. split; [destruct (q_state q'); cbn [offs]; lia|]. split; [lia|intros X; lia].
  - match goal with E : d_st K w = MTlr |- _ => rewrite E end. split; [tauto|]. split; [lia|]. split; [cbn; lia|discriminate].
  - destruct (d_st K w) eqn:E; cbn [set_buf set_sc d_buf d_st d_next d_stat] in *; rewrite ?E, ?length_skipn; (split; [tauto|]); (split; [lia|]); (split; [lia|]); intros _; lia.
Qed.

(** ** The client connection *)
Variable B : octs.
Hypothesis LB : length B <= cap.
Local Abbreviation Log_ := (slog K Q kf cap (begin K Q false B)).
Local Abbreviation Sstep := (sstep K Q kf cap).
Lemma front_run s l : Log_ s l -> f_from K (s_f K s) = begin K Q false B /\ exists B1 tr1, Run B1 tr1 (f_at K (s_f K s)).
Proof.
  induction 1 as [|s l s' l' R IH S]; [split; [reflexivity|]; exists B, []; cbn; apply DRun0; exact LB|].
  destruct S; cbn [s_f f_from f_at move] in *; try exact IH; destruct IH as (E & B1 & tr1 & Rn); (split; [exact E|]); try (exists B1; eexists; eapply DRunS; eassumption).
  match goal with A : HapNext.At K kf ?c _, N : HapNext.Next cap ?c _ _ _, A' : HapNext.At K kf _ _ |- _ => destruct (next_begin K Q kf ltac:(destruct IO; constructor; assumption) _ _ _ _ _ _ _ A N A') as (-> & _ & _) end.
  match goal with L : length (d_buf K (cur K f) ++ ?d) <= cap |- context [begin K Q ?e _] => destruct (begin_run K Q (no_undo K) cap e _ [] _ L (DStar0 _ _ _ _ _)) as (tr' & Rn' & _) end. eexists; eexists; exact Rn'.
Qed.

(** [f'] is as far as [f], or farther. *)
Definition used (f : front K) : nat := n_got K f - length (left K (f_at K f)).
Definition ahead_ (f f' : front K) : Prop := n_got K f <= n_got K f' /\ (nreq K f < nreq K f' \/ nreq K f = nreq K f' /\ here K f = here K f' /\ phase (d_st K (cur K f)) <= phase (d_st K (cur K f')) /\
  (phase (d_st K (cur K f')) = 0 -> d_next K (cur K f) <= d_next K (cur K f')) /\ used f <= used f').
Lemma ahead_refl f : ahead_ f f. Proof. clear. split; [lia|]. right. repeat split; lia. Qed.
Lemma ahead_trans f f1 f2 : ahead_ f f1 -> ahead_ f1 f2 -> ahead_ f f2.
Proof. clear. unfold ahead_. intros (A & [A1|(A1 & A2 & A3 & A4 & A5)]) (D & [D1|(D1 & D2 & D3 & D4 & D5)]); (split; [lia|]); try (left; lia). right. repeat split; lia. Qed.
Lemma got_move f v y : n_got K (move K f v y) = n_got K f + length (dev_recv K v).
Proof. clear. unfold n_got, n_first, later_got, d_recvd. cbn [move f_from f_kept f_tr]. rewrite !flat_map_app, !length_app. cbn [flat_map]. rewrite app_nil_r. lia. Qed.
Theorem front_ahead s l s' l' : Log_ s l -> Sstep s l s' l' -> Live (cur K (s_f K s')) -> Live (cur K (s_f K s)) /\ ahead_ (s_f K s) (s_f K s').
Proof.
  intros R S Lv. destruct (front_run _ _ R) as (_ & B1 & tr1 & Rn).
  assert (Mv : forall f v y, s_f K s = f -> Step (f_at K f) v y -> Live (snd y) -> Live (cur K f) /\ ahead_ f (move K f v y)).
  { intros f v y Ef St Ly. rewrite Ef in Rn. destruct (step_on _ _ _ _ _ Rn St Ly) as (L1 & L2 & L3 & L4). split; [exact L1|]. split; [rewrite got_move; lia|]. right. split; [reflexivity|]. split; [reflexivity|]. split; [exact L3|]. split; [exact L4|]. unfold used. rewrite got_move. cbn [move f_at]. lia. }
  destruct S; cbn [s_f] in *; try (split; [exact Lv|apply ahead_refl]); try (apply (Mv _ _ _ eq_refl); assumption).
  match goal with A : HapNext.At K kf ?c _, N : HapNext.Next cap ?c _ _ _, A' : HapNext.At K kf _ _ |- _ => pose proof A as A0; destruct A as [_ _ _ (s0 & _ & _ & G & _)] end.
  split; [unfold Live; rewrite G; destruct (s_blk _); auto|]. split.
  - unfold n_got, n_first, later_got, d_recvd. cbn [f_from f_kept f_tr]. rewrite !flat_map_app, !length_app. cbn [flat_map i_steps i_idle]. rewrite app_nil_r. unfold d_recvd. rewrite length_app. cbn. lia.
  - left. unfold nreq. cbn [f_kept]. rewrite length_app. cbn. lia.
Qed.

(** Past the header section, all of it is in. *)
Hypotheses (HR : HeadReads (whole0 K C)) (Hcap : (Z.of_nat cap <= 2147483647)%Z).
Lemma head_there qs s l z v : Forall Plain qs -> Log_ s l -> had K B s ++ z = xs (map ser qs) ++ v -> nreq K (s_f K s) < length qs -> Live (cur K (s_f K s)) ->
  forall q, nth_error qs (nreq K (s_f K s)) = Some q -> phase (d_st K (cur K (s_f K s))) = 1 -> here K (s_f K s) + (length (ser q) - length (req_body q)) <= length (had K B s).
Proof.
  intros S1 Lg Wr S4 S6 q Eq P. pose proof (proj2 (kept_places K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 LB Lg Wr S4)) as Hr.
  destruct (front_exe _ _ _ _ _ _ _ Lg) as (Ef & X). unfold Exe in X. cbn [to_exec x_start x_kept x_steps x_end] in X. rewrite Ef in X.
  destruct (front_reads K Kok Kq C kf OK QOK IO HR cap Hcap _ _ _ _ _ X false B qs _ z eq_refl LB S4 S1 Wr) as (_ & B1 & q1 & v1 & tr1 & Eq1 & Rr & E1 & E2). assert (Q1 : Some q = Some q1) by (rewrite <- Eq; exact Eq1). injection Q1 as <-. fold (had K B s) in E2.
  assert (Hh : length (had K B s) = here K (s_f K s) + length (B1 ++ d_recvd K tr1)) by (rewrite E2, length_app, Hr, <- firstn_map; reflexivity). rewrite Hh. apply Nat.add_le_mono_l.
  destruct (proj1 (Forall_forall _ _) S1 q (nth_error_In _ _ Eq)) as (Ok & Nc & NT). unfold Live, cur in *. destruct (f_at K (s_f K s)) as [o w0] eqn:Ea. cbn [snd] in *.
  destruct S6 as [G|G].
  - destruct (HapFeedSrc.at_hand K Kok Kq C OK QOK HR cap Hcap _ _ _ _ _ _ _ Ok Nc Rr ltac:(intros k E; rewrite E in P; discriminate P) G E1) as (lin & c & _ & Es & Eb & _). rewrite Es, Eb, !length_app. lia.
  - destruct (hap_whole _ _ _ _ _ _ _ _ _ _ _ _ OK QOK HR Hcap Ok Nc NT Rr G E1) as (E3 & _). destruct (at_end K Kok Kq C OK QOK HR cap Hcap _ _ _ _ _ _ Ok Nc Rr G E3) as (_ & _ & _ & Sd). rewrite Sd in P. discriminate P.
Qed.
End ON.
