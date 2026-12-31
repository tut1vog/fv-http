(** * IV1108 (file DeltaCarry): what stands in each message that HAProxy
      wrote on, by the request that it is for

    The log of the program says which request of the client a message on the
    server connection is for.  Here the text of that message is tied to what
    HAProxy had read of that request, at any moment, for a body by length and
    for one in chunks, whole or not:

    - [P i h]: HAProxy held the request number [i] as the message [h], with
      the body so far ([HapFeed.so_far]);
    - [Pc i r d t s]: of request [i], with the header section of [r], the
      content [d] and the trailers [t] had been read when the writer of the
      chunks was in the state [s] ([DeltaSeqHap.Given]).
    Both stand for anything that is so when HAProxy reads ([Named_h],
    [Named_c]); the program does not look at them.
    - [Tale i v]: the text [v] is that of request [i], as far as it is
      written;
    - [tale_all]: so it is for each message on the connection.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFOctets HapReq HapFwd.
From HapFV Require Import HapOct HapState HapObs HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapCap.
From IVLife Require Import ConnSafe HapLife HapReuse LifeHS HapMany HapForward HapSafe HapOrigin HapBackConn HapOutput HapFeed HapFeedOut HapFeedSrc HapWire HapFwdObs.
From DMCommon Require Import MsgText Facts Compose.
From DMHaproxy Require Import HapProxy.
From DMHaproxy Require HapFacts.
From IVDelta Require Import DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkHead DeltaChunkRead DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqJoint DeltaMixHap DeltaSeqCut DeltaCliRow DeltaMeth.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section ANY.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variable B : octs.
Hypothesis LB : length B <= cap.
Local Abbreviation Ds := (DStep K Q (no_undo K) cap).
Local Abbreviation Hstep := (hstep K Q kf cap).
Local Abbreviation Step := (hxstep K Q kf cap).
Local Abbreviation seq := (seq_run K Kq C kf cap B).
Local Abbreviation cur c := (snd (c_at c)).
Local Abbreviation far := (HapFeed.so_far K).
Local Abbreviation shape := HapFeed.shape.
Local Abbreviation bk s := (p_back (h_p s)).
Local Abbreviation fo s := (g_for (h_log s)).


(** ** The streams have the numbers of the requests *)
Record Num (s : HapProxy.st K) : Prop := mkNum {
  nu_f : forall a, p_fcur (h_p s) = Some a -> exists sr, p_heap (h_p s) a = Some sr /\ S (so_no sr) = p_got (h_p s);
  nu_b : forall a, p_bcur (h_p s) = Some a -> exists sr, p_heap (h_p s) a = Some sr /\ nth_error (fo s) (pred (length (fo s))) = Some (so_no sr) }.
Lemma upd_no (hp : heap) a s0 s1 (F : stream -> Prop) : hp a = Some s0 -> so_no s1 = so_no s0 -> (forall x y, so_no x = so_no y -> F x -> F y) -> forall b, (exists sr, hp b = Some sr /\ F sr) -> exists sr, HapProxy.upd hp a (Some s1) b = Some sr /\ F sr.
Proof. intros E N Fn b (sr & Es & H). unfold HapProxy.upd. destruct (Nat.eqb_spec b a) as [->|_]; [|eauto]. exists s1. split; [reflexivity|]. apply (Fn sr); [congruence|exact H]. Qed.
Lemma upd_off_ex (hp : heap) a o b (F : stream -> Prop) : b <> a -> (exists sr, hp b = Some sr /\ F sr) -> exists sr, HapProxy.upd hp a o b = Some sr /\ F sr.
Proof. intros N H. rewrite HapFacts.upd_off by exact N. exact H. Qed.
Lemma num_base s s' : Hstep s s' -> Num s -> Num s'.
Proof.
  intros S [N1 N2]. destruct S; (split; cbn [h_c h_p h_log open_stream HapProxy.with_heap p_heap p_fcur p_bcur p_got g_for] in *; intros a0 E0); try discriminate E0; auto;
    try (eapply upd_no; [eassumption|reflexivity|cbn; intros; congruence|eauto]; fail); try (apply upd_off_ex; [congruence|eauto]; fail).
  - injection E0 as <-. rewrite HapFacts.upd_at. eexists. split; reflexivity.
  - destruct (N2 _ E0) as (sr & E1 & E2). rewrite HapFacts.upd_off by (intros ->; congruence). eauto.
  - injection E0 as <-. exists s. split; [exact H|]. rewrite length_app. cbn. rewrite Nat.add_1_r. cbn. rewrite nth_error_app2, Nat.sub_diag by apply le_n. reflexivity.
  - destruct v; try discriminate E0; auto.
Qed.
Lemma num_step x x' : Step x x' -> Num (hx_b K x) -> Num (hx_b K x').
Proof.
  intros S N. destruct S; cbn [hx_b] in *; try (eapply num_base; eassumption); try (destruct N as [N1 N2]; split; [exact N1|exact N2]).
  - destruct N as [N1 N2]. split; cbn [h_c h_p h_log open_stream p_heap p_fcur p_bcur p_got g_for] in *; intros a0 E0.
    + injection E0 as <-. rewrite HapFacts.upd_at. eexists. split; reflexivity.
    + destruct (N2 _ E0) as (sr & E1 & E2). rewrite HapFacts.upd_off by (intros ->; congruence). eauto.
  - destruct N as [N1 N2]. split; cbn [h_c h_p h_log p_heap p_fcur p_bcur p_got g_for] in *; intros a0 E0; (eapply upd_no; [eassumption|reflexivity|cbn; intros; congruence|eauto]).
Qed.
Theorem num_run x : seq x -> Num (hx_b K x).
Proof. induction 1 as [|x x' _ IH S _]; [split; discriminate|exact (num_step _ _ S IH)]. Qed.
(** The request at hand is the one that is being written on. *)
Lemma num_here s a : Num s -> p_bcur (h_p s) = Some a -> p_fcur (h_p s) = Some a -> p_got (h_p s) = S (c_n (h_c s)) -> nth_error (fo s) (pred (length (fo s))) = Some (c_n (h_c s)).
Proof. intros [N1 N2] B1 F1 G. destruct (N1 _ F1) as (sr & E1 & E2). destruct (N2 _ B1) as (sr' & E3 & E4). assert (sr' = sr) as -> by congruence. rewrite E4. f_equal. congruence. Qed.

(** ** The texts *)
Variable P : nat -> htx -> Prop.
Variable Pc : nat -> hrec -> bytes -> list field -> xst -> Prop.
Definition Same_head (r : hrec) (w : dst K) : Prop := d_line K w = Some (hr_line r) /\ d_hdrs K w = hr_hdrs r /\ d_flags K w = hr_flags r.
Definition Named_h (x : hx K) : Prop := forall h, far (cur (h_c (hx_b K x))) = Some h -> P (c_n (h_c (hx_b K x))) h.
Definition Named_c (x : hx K) : Prop := forall r d t s, Chk_at K (cur (h_c (hx_b K x))) -> Same_head r (cur (h_c (hx_b K x))) -> Given K (cur (h_c (hx_b K x))) d t s -> Pc (c_n (h_c (hx_b K x))) r d t s.
Inductive Tale (i : nat) (v : bytes) : Prop :=
| TaNone : v = [] -> Tale i v
| TaLen p pre d N H : P i (shape pre d (N =? 0)) -> HapFeed.Headed pre -> Msg p pre d N H -> (forall z, length z = N -> exists r, H ++ d ++ z = v ++ r) -> Tale i v
| TaChk p r z o d t s : Part_of p r v z o d t s -> Pc i r d t s -> Tale i v.
Definition Whole_t (v : bytes) : Prop := exists m, Okm m v.
Definition Kept_t (b : bst) (t : list bytes) (k i : nat) : Prop := exists v z, skipn (plc t k) (b_put b) = v ++ z /\ Tale i v /\ (Whole_t v \/ z = [] /\ b_cur b = None /\ b_ph b <> CIdle).
Record Told_h (s : HapProxy.st K) (w : option cw) (t : list bytes) : Prop := mkToldH {
  th_heap : forall a sr h, p_heap (h_p s) a = Some sr -> so_req sr = Some h -> is_chk h = false -> P (so_no sr) h;
  th_cur : forall sv i, b_cur (bk s) = Some sv -> is_chk (s_h sv) = false -> nth_error (fo s) (pred (length (fo s))) = Some i -> P i (s_h sv);
  th_chk : forall sv i c, b_cur (bk s) = Some sv -> is_chk (s_h sv) = true -> w = Some c -> nth_error (fo s) (pred (length (fo s))) = Some i ->
    Pc i (cw_r c) (cw_d c) (cw_t c) (cw_s c) /\ Part_of (s_p sv) (cw_r c) (s_put sv) (cw_h c) (cw_o c) (cw_d c) (cw_t c) (cw_s c) /\ (Linked (h_p s) -> Same_head (cw_r c) (cur (h_c s)));
  th_old : forall k i, nth_error (fo s) k = Some i -> S k = length (fo s) /\ b_cur (bk s) <> None \/ Kept_t (bk s) t k i }.

Lemma put_tale L w b c t sv i : Put K L w b c t -> b_cur b = Some sv -> (is_chk (s_h sv) = false -> P i (s_h sv)) ->
  (is_chk (s_h sv) = true -> forall x, c = Some x -> Pc i (cw_r x) (cw_d x) (cw_t x) (cw_s x) /\ Part_of (s_p sv) (cw_r x) (s_put sv) (cw_h x) (cw_o x) (cw_d x) (cw_t x) (cw_s x)) ->
  Tale i (s_put sv) /\ forall r, keeps b sv r = true -> Whole_t (s_put sv).
Proof.
  intros Pt Cu H1 H2. split.
  2: { intros r Kp. destruct (put_front K _ _ _ _ _ _ Pt Cu) as (_ & _ & _). destruct Pt as [sv0 T M H pre d E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|sv0 T E1 E2 E3 E4 E5 E6 E7 E8 E9 E10|sv0 T y E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12|sv0 T k y E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|T E1|T y E1|T part E1]; try congruence; rewrite Cu in E1; injection E1 as <-.
    - set (z := repeat x00 M). assert (Lz : length z = M) by apply repeat_length. destruct (E8 z Lz) as (Tx & Ot). destruct (E9 z Lz) as (cs & W1 & W2). unfold keeps in Kp. rewrite !andb_true_iff in Kp. destruct Kp as [[[[[_ Dn] _] _] _] _]. assert (Pd : w_ph (fst cs) = PDone) by (rewrite <- (cfg_state _ _ _ W2); destruct (w_ph (fst (s_c sv))); try discriminate Dn; reflexivity).
      pose proof (run_done _ _ _ _ W1 Pd) as Bs. destruct cs as [w1 bs]. cbn [snd] in Bs. subst bs. rewrite (written_whole _ _ _ _ _ Tx W1). eexists. exact Ot.
    - unfold keeps in Kp. rewrite E3 in Kp. cbn in Kp. rewrite andb_false_r in Kp. discriminate Kp.
    - unfold keeps in Kp. rewrite E3 in Kp. cbn in Kp. rewrite andb_false_r in Kp. discriminate Kp.
    - eexists. exact E11. }
  destruct Pt as [sv0 T M H pre d E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|sv0 T E1 E2 E3 E4 E5 E6 E7 E8 E9 E10|sv0 T y E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12|sv0 T k y E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|T E1|T y E1|T part E1]; try congruence; rewrite Cu in E1; injection E1 as <-.
  - refine (TaLen _ _ (s_p sv) pre d M H _ E6 E8 _); [rewrite <- E7; exact (H1 E2)|]. intros z Lz. destruct (E8 z Lz) as (Tx & _). destruct (E9 z Lz) as (cs & W1 & _). exact (written_prefix _ _ _ _ _ Tx W1).
  - apply TaNone. exact E4.
  - destruct (H2 E2 _ E4) as (A1 & A2). exact (TaChk _ _ _ _ _ _ _ _ _ A2 A1).
  - destruct (H2 E2 _ E4) as (A1 & A2). exact (TaChk _ _ _ _ _ _ _ _ _ A2 A1).
Qed.
Lemma keep_told b b' t k i : Kept_t b t k i -> (exists o, b_put b' = b_put b ++ o /\ (o = [] \/ b_cur b <> None)) -> (b_cur b = None -> b_ph b <> CIdle -> b_cur b' = None /\ b_ph b' <> CIdle) -> Kept_t b' t k i.
Proof.
  intros (v & z & E & Tl & W) (o & Eo & No) Cl. exists v. rewrite Eo. destruct W as [W|(-> & N1 & N2)].
  - exists (z ++ o). destruct W as (m & O). assert (Wd : Word m (skipn (plc t k) (b_put b))) by (rewrite E; apply word_on, okm_word, O). rewrite (skip_on _ _ _ _ Wd), E, app_assoc. split; [reflexivity|]. split; [exact Tl|left; exists m; exact O].
  - destruct No as [->|No]; [|congruence]. exists []. rewrite (app_nil_r (b_put b)). split; [exact E|]. split; [exact Tl|]. right. split; [reflexivity|exact (Cl N1 N2)].
Qed.
Lemma told_same s s' w t : Told_h s w t -> (forall a sr, p_heap (h_p s') a = Some sr -> exists a0 sr0, p_heap (h_p s) a0 = Some sr0 /\ so_req sr = so_req sr0 /\ so_no sr = so_no sr0) -> bk s' = bk s -> fo s' = fo s ->
  h_c s' = h_c s -> (Linked (h_p s') -> Linked (h_p s)) -> Told_h s' w t.
Proof.
  intros [M1 M2 M3 M4] H Eb Ef Ec Lk. split; rewrite ?Eb, ?Ef, ?Ec; auto.
  - intros a sr h E1 E2. destruct (H _ _ E1) as (a0 & sr0 & A1 & A2 & A3). rewrite A3. apply (M1 a0 sr0); [exact A1|congruence].
  - intros sv i c A1 A2 A3 A4. destruct (M3 _ _ _ A1 A2 A3 A4) as (B1 & B2 & B3). auto.
Qed.
Lemma same_kept w w' r : DeltaSeqMsg.Kept K w w' -> Same_head r w -> Same_head r w'.
Proof. intros [_ A2 A3 A4 _] (B1 & B2 & B3). split; [congruence|]. split; congruence. Qed.
Lemma linked_last s : Num s -> Linked (h_p s) -> p_got (h_p s) = S (c_n (h_c s)) -> nth_error (fo s) (pred (length (fo s))) = Some (c_n (h_c s)).
Proof. intros N (a & A1 & A2) G. exact (num_here _ _ N A1 A2 G). Qed.

Lemma put_wrote L w b c t sv : Put K L w b c t -> b_cur b = Some sv -> is_chk (s_h sv) = true -> forall p e o k, ~ wstep p e (s_c sv) o k.
Proof.
  intros Pt Cu F p e o k Y. destruct Pt as [sv0 T M H pre d E1 E2|sv0 T E1 E2 E3|sv0 T y E1 E2 E3|sv0 T k0 y E1 E2 E3|T E1|T y E1|T part E1]; try congruence; rewrite Cu in E1; injection E1 as <-; try congruence; rewrite E3 in Y; first [exact (chk_stuck _ _ _ _ _ F Y)|inversion Y].
Qed.
Lemma told_base s s' x t : Hstep s s' -> logged K s' = logged K s -> length (fo s) = length (b_log (bk s)) -> Behind K C cap (cur (h_c s)) -> Num s -> Named_h (HX K s x t) -> Named_h (HX K s' x t) -> Inv K Kq C kf cap B (h_c s) (h_p s) x t -> Told_h s x t -> Told_h s' x t.
Proof.
  intros S Lg Pl Bh Nu Nm Nm' I M. unfold logged in Lg. unfold Named_h in Nm, Nm'. cbn [hx_b] in Nm, Nm'.
  destruct S; cbn [h_c h_p h_log] in *; try (match goal with |- Told_h ?z _ _ => refine (told_same _ z _ _ M _ eq_refl eq_refl eq_refl _) end; [cbn; first [apply same_id|apply same_free|eapply same_upd; [eassumption|reflexivity|reflexivity]]|unfold Linked; cbn; intros (q0 & Q1 & Q2); try discriminate; eauto]; fail).
  - (* the client connection *) destruct M as [M1 M2 M3 M4]. split; cbn [h_c h_p h_log] in *; auto. intros sv i cw0 A1 A2 A3 A4. destruct (M3 _ _ _ A1 A2 A3 A4) as (B1 & B2 & B3). split; [exact B1|]. split; [exact B2|]. intros Lk. specialize (B3 Lk). cbn [feed c_at].
    destruct (put_chk K _ _ _ _ _ _ (iv_put _ _ _ _ _ _ _ _ _ _ I) Lk A1 A2) as (Ca & _). exact (same_kept _ _ _ (const_step K Kq C cap _ _ _ H (proj1 Ca) Bh) B3).
  - (* a stream *) destruct M as [M1 M2 M3 M4]. split; cbn [h_c h_p h_log open_stream p_heap p_back] in *; auto.
    + intros b sr h. unfold HapProxy.upd. destruct (Nat.eqb_spec b a) as [->|_]; [|apply M1]. intros [= <-] Eh _. cbn [so_req so_no] in *. rewrite H. exact (Nm h Eh).
    + intros sv i cw0 A1 A2 A3 A4. destruct (M3 _ _ _ A1 A2 A3 A4) as (B1 & B2 & _). split; [exact B1|]. split; [exact B2|]. intros (q0 & Q1 & Q2). cbn in Q1, Q2. injection Q2 as <-. exfalso. exact (iv_bcur _ _ _ _ _ _ _ _ _ _ I _ Q1 ltac:(unfold req_at; rewrite H3; reflexivity)).
  - (* more, for one that waits *) destruct M as [M1 M2 M3 M4]. pose proof (iv_wait _ _ _ _ _ _ _ _ _ _ I _ H5) as (Nb & _). split; cbn [h_c h_p h_log HapProxy.with_heap p_heap p_back] in *; auto.
    + intros b sr hh. unfold HapProxy.upd. destruct (Nat.eqb_spec b a) as [->|_]; [|apply M1]. intros [= <-] [= <-] _. cbn [so_no]. destruct Nu as [Nf _]. destruct (Nf _ H6) as (sr0 & E1 & E2). cbn [h_p] in E1, E2. assert (sr0 = s) as -> by congruence. replace (so_no s) with (c_n c) by lia. exact (Nm' _ H2).
    + intros sv i cw0 A1 A2 A3 A4. destruct (M3 _ _ _ A1 A2 A3 A4) as (B1 & B2 & _). split; [exact B1|]. split; [exact B2|]. intros (q0 & Q1 & Q2). cbn in Q1, Q2. exfalso. apply Nb. congruence.
  - (* and for one that has the connection *) pose proof (linked_last _ Nu (ex_intro _ a (conj H5 H6)) H) as La. destruct M as [M1 M2 M3 M4]. split; cbn [h_c h_p h_log HapProxy.with_heap p_heap p_back] in *; auto.
    + intros sv' i E F Ei. unfold HapProxy.more_back in E. cbn [b_cur] in E. destruct (b_cur (p_back p)) as [sv|] eqn:Cu; [|discriminate E]. injection E as <-. cbn [HapProxy.more s_h] in *. assert (i = c_n c) as -> by congruence. exact (Nm' _ H2).
    + intros sv' i cw0 E F. exfalso. unfold HapProxy.more_back in E. cbn [b_cur] in E. destruct (b_cur (p_back p)) as [sv|] eqn:Cu; [|discriminate E]. injection E as <-. cbn [HapProxy.more s_h] in F. rewrite (far_len K _ _ H2) in F. discriminate F.
    + intros k i E. destruct (M4 _ _ E) as [(Lk & Nc)|O]; [left; split; [exact Lk|]; cbn; destruct (b_cur (p_back p)); [discriminate|congruence]|right].
      refine (keep_told _ _ _ _ _ O _ _); [exists []; rewrite app_nil_r; auto|]. cbn. intros X; congruence.
  - (* the next request *) destruct M as [M1 M2 M3 M4]. split; cbn [h_c h_p h_log] in *; auto. intros sv i cw0 A1 A2 A3 A4. destruct (M3 _ _ _ A1 A2 A3 A4) as (B1 & B2 & _). split; [exact B1|]. split; [exact B2|]. intros (q0 & Q1 & Q2). congruence.
  - (* taken *) exfalso. inversion H1; subst. cbn [p_back b_log] in Lg. rewrite length_app in Lg. cbn in Lg. lia.
  - (* the connection *) destruct M as [M1 M2 M3 M4]. cbn [h_c h_p h_log p_heap p_back g_for] in *. destruct (put_back_on _ _ _ H H0) as (On & Cl).
    assert (Sm : forall sv', b_cur b' = Some sv' -> is_chk (s_h sv') = true -> b_cur bk = Some sv').
    { intros sv' E F. pose proof (iv_put _ _ _ _ _ _ _ _ _ _ I) as Pt. cbn [p_back] in Pt. destruct H; cbn [b_cur] in E; try exact E; try discriminate E; try (exfalso; exact (H0 I0)); try (exfalso; exact (H0 Logic.I)). injection E as <-. cbn [s_h] in F. exfalso.
      match goal with X : b_cur b = Some ?w0, Y : _ |- _ => exact (put_wrote _ _ _ _ _ _ Pt X F _ _ _ _ Y) end. }
    split; cbn [h_c h_p h_log p_heap p_back g_for]; auto.
    + intros sv' i0 E F Ei. destruct (cur_back _ _ _ H H0 _ E) as (sv & Cu & Eh). rewrite <- Eh in *. exact (M2 _ _ Cu F Ei).
    + intros sv' i0 cw0 A1 A2 A3 A4. destruct (M3 _ _ _ (Sm _ A1 A2) A2 A3 A4) as (B1 & B2 & B3). split; [exact B1|]. split; [exact B2|]. intros (q0 & Q1 & Q2). apply B3. exists q0. cbn in *. split; [destruct v; try exact Q1; discriminate Q1|exact Q2].
    + intros k i0 E. destruct (M4 _ _ E) as [(Lk & Nc)|O]; [|right; exact (keep_told _ _ _ _ _ O On Cl)]. destruct (b_cur b') as [sv'|] eqn:Cu'; [left; split; [exact Lk|discriminate]|right].
      destruct (b_cur bk) as [sv|] eqn:Cu; [|congruence]. assert (Ei : nth_error (g_for g) (pred (length (g_for g))) = Some i0) by (rewrite <- Lk; exact E).
      pose proof (iv_put _ _ _ _ _ _ _ _ _ _ I) as Pt. cbn [p_back h_p] in Pt. destruct (put_front K _ _ _ _ _ _ Pt Cu) as (S1 & _). replace (pred (length (b_log bk))) with k in S1 by (rewrite <- Pl, <- Lk; reflexivity).
      destruct (put_tale _ _ _ _ _ _ i0 Pt Cu (fun F => M2 _ _ eq_refl F Ei) (fun F y Ey => let (a, b) := M3 _ _ _ eq_refl F Ey Ei in conj a (proj1 b))) as (T1 & Kp).
      exists (s_put sv), []. rewrite app_nil_r. inversion H; subst; cbn [b_cur b_ph b_put] in *; try congruence. split; [exact S1|]. split; [exact T1|]. match goal with X : b_cur _ = Some ?s0 |- _ => assert (s0 = sv) as -> by congruence end.
      destruct (keeps bk sv r) eqn:Ke; [left; exact (Kp _ Ke)|right; split; [reflexivity|split; [reflexivity|apply closing_not]]].
Qed.
Lemma told_taken s s' x t u : Hstep s s' -> logged K s' = S (logged K s) -> length (fo s) = length (b_log (bk s)) -> Inv K Kq C kf cap B (h_c s) (h_p s) x t -> Told_h s x t -> Told_h s' None (t ++ u).
Proof.
  intros S Lg Pl I M. unfold logged in Lg. destruct S; cbn [h_c h_p h_log] in *; try (exfalso; cbn in Lg; lia).
  - exfalso. cbn [HapProxy.with_heap p_back] in Lg. rewrite (more_logged) in Lg. lia.
  - destruct M as [M1 M2 M3 M4]. pose proof (put_few _ _ _ _ _ _ (iv_put _ _ _ _ _ _ _ _ _ _ I)) as Fw. cbn [h_c h_p h_log p_heap p_back g_for] in *. inversion H1 as [b0 p0 h0 Ph Cu Er| | | | | | | |]; subst. split; cbn [h_c h_p h_log p_heap p_back g_for b_cur]; auto.
    + intros sv i0 [= <-] F E. cbn [s_h] in *. rewrite length_app in E. cbn in E. rewrite Nat.add_1_r in E. cbn in E. rewrite nth_error_app2, Nat.sub_diag in E by lia. injection E as <-. exact (M1 _ _ _ H H0 F).
    + discriminate.
    + intros k i0 E. rewrite length_app. cbn [length]. destruct (Nat.lt_ge_cases k (length (g_for g))) as [Lk|Lk].
      * right. rewrite nth_error_app1 in E by exact Lk. destruct (M4 _ _ E) as [(_ & Nc)|(v & z0 & A & Tl & W)]; [congruence|]. exists v, z0. cbn [b_put b_cur b_ph]. rewrite plc_app by lia. split; [exact A|]. split; [exact Tl|]. left. destruct W as [W|(_ & _ & N)]; [exact W|congruence].
      * left. split; [|discriminate]. assert (k < length (g_for g ++ [so_no s])) by (apply nth_error_Some; congruence). rewrite length_app in *. cbn in *. lia.
  - exfalso. cbn [p_back] in Lg. destruct (HapFacts.back_onward _ _ _ H) as (_ & _ & X). rewrite (X H0) in Lg. lia.
Qed.
Lemma told_write s x sv o k t u c2 : Writes K s sv -> length (fo s) = length (b_log (bk s)) -> length (b_log (bk s)) <= S (length t) -> Num s -> Told_h s x t ->
  Pc (c_n (h_c s)) (cw_r c2) (cw_d c2) (cw_t c2) (cw_s c2) -> Part_of (s_p sv) (cw_r c2) (s_put sv ++ o) (cw_h c2) (cw_o c2) (cw_d c2) (cw_t c2) (cw_s c2) -> Same_head (cw_r c2) (cur (h_c s)) ->
  Told_h (with_back K s (put_in o k sv (bk s))) (Some c2) (t ++ u).
Proof.
  intros [(a & Ha & Fa) Go Cu _ _ Ck _] Pl Fw Nu [M1 M2 M3 M4] A1 A2 A3. pose proof (num_here _ _ Nu Ha Fa Go) as La. split; cbn [with_back h_c h_p h_log p_heap p_back put_in b_cur]; auto.
  - intros sv' i [= <-] F _. cbn [s_h] in F. congruence.
  - intros sv' i c [= <-] _ [= <-] Ei. cbn [s_h s_p s_put]. assert (i = c_n (h_c s)) as -> by congruence. auto.
  - intros n i E. destruct (M4 _ _ E) as [(Lk & Nc)|O]; [left; split; [exact Lk|discriminate]|right].
    assert (Lk : n < length (fo s)) by (apply nth_error_Some; congruence). assert (O' : Kept_t (put_in o k sv (bk s)) t n i) by (refine (keep_told _ _ _ _ _ O _ _); cbn; [exists o; split; [reflexivity|right; congruence]|congruence]).
    unfold Kept_t in *. rewrite plc_app by lia. exact O'.
Qed.
Lemma part_step p r v o0 d0 t0 q0 o d tl q : Part_of p r v [] o0 d0 t0 q0 -> cstep q0 o d tl q -> Part_of p r (v ++ o) [] (o0 ++ o) (d0 ++ d) (t0 ++ tl) q.
Proof.
  intros (A1 & A2 & A3 & _) S. rewrite app_nil_r in A3. split; [exact A1|]. split; [refine (crun_app _ _ _ _ _ A2 _ _ _ _ _); pose proof (CRS _ _ _ _ _ _ _ _ _ S (CR0 q)) as X; rewrite !app_nil_r in X; exact X|]. split; [rewrite app_nil_r, A3, app_assoc; reflexivity|congruence].
Qed.

Theorem told_step x x' : seq x -> Step x x' -> Named_h x -> Named_h x' -> Named_c x -> Told_h (hx_b K x) (hx_w K x) (hx_t K x) -> Told_h (hx_b K x') (hx_w K x') (hx_t K x').
Proof.
  intros R S Nh Nh' Nc M. destruct (seq_inv K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB x R) as (St & I). pose proof (HapFacts.pa_len _ _ (pair_seq K Kq C kf cap B _ R)) as Pl. pose proof (inv_behind K Kok Kq C kf OK QOK IO cap B LB _ _ _ _ I) as Bh. pose proof (put_few _ _ _ _ _ _ (iv_put _ _ _ _ _ _ _ _ _ _ I)) as Fw. pose proof (num_run x R) as Nu.
  destruct S; cbn [hx_b hx_t hx_w] in *.
  - eapply told_base; eassumption.
  - eapply told_taken; eassumption.
  - rewrite <- (app_nil_r t). eapply told_taken; eassumption.
  - (* a stream for a body in chunks *) destruct M as [M1 M2 M3 M4]. split; cbn [h_c h_p h_log open_stream p_heap p_back] in *; auto.
    + intros b sr h. unfold HapProxy.upd. destruct (Nat.eqb_spec b a) as [->|_]; [|apply M1]. intros [= <-] Eh F. cbn [so_req so_no] in *. injection Eh as <-. exfalso. assert (Fc : hflag F_CHNK (hr_flags (rec_now K (cur c) l)) = true) by (match goal with X : chunk_dom _ = true |- _ => unfold chunk_dom in X; rewrite !andb_true_iff in X; tauto end). rewrite (chk_is _ Fc) in F. discriminate F.
    + intros sv i cw0 A1 A2 A3 A4. destruct (M3 _ _ _ A1 A2 A3 A4) as (B1 & B2 & _). split; [exact B1|]. split; [exact B2|]. intros (q0 & Q1 & Q2). cbn in Q1, Q2. injection Q2 as <-. exfalso. exact (iv_bcur _ _ _ _ _ _ _ _ _ _ I _ Q1 ltac:(unfold req_at; match goal with X : p_heap p a = None |- _ => rewrite X end; reflexivity)).
  - (* the header section *) rewrite <- (app_nil_r t). pose proof H as W. destruct W as [Hh Go Cu _ _ Ck Ph]. pose proof (put_chk K _ _ _ _ _ _ (iv_put _ _ _ _ _ _ _ _ _ _ I) Hh Cu Ck) as (Ca & _).
    assert (Sh : Same_head (rec_now K (cur (h_c s)) l) (cur (h_c s))) by (split; [exact H0|split; reflexivity]). pose proof (chunky_at K C HR cap Hcap _ _ Bh St Ca H0) as Ch.
    eapply told_write; try eassumption; cbn [cw_r cw_d cw_t cw_s cw_h cw_o].
    + apply (Nc _ _ _ _ Ca Sh). split; [eexists; reflexivity|]. split; [eexists; reflexivity|]. split; [intros [X|X]; discriminate X|discriminate].
    + assert (Ep : s_put sv = []) by (destruct (iv_put _ _ _ _ _ _ _ _ _ _ I) as [sv0 T N0 H9 pre d E1 E2|sv0 T E1 E2 E3 E4|sv0 T y E1 E2 E3 E4|sv0 T k0 y E1 E2 E3 E4|T E1|T y E1|T part E1]; congruence). rewrite Ep. split; [exact Ch|]. split; [constructor|]. split; [rewrite app_nil_r; symmetry; exact H1|auto].
  - rewrite <- (app_nil_r t). pose proof H as W. destruct W as [Hh Go Cu _ _ Ck Ph]. destruct (th_chk _ _ _ M _ _ _ Cu Ck eq_refl (linked_last _ Nu Hh Go)) as (B1 & (P1 & P2 & P3 & P4) & B3). cbn [cw_r cw_d cw_t cw_s cw_h cw_o] in *.
    eapply told_write; try eassumption; cbn [cw_r cw_d cw_t cw_s cw_h cw_o]; [|exact (B3 Hh)]. split; [exact P1|]. split; [exact P2|]. split; [rewrite <- app_assoc; exact P3|auto].
  - rewrite <- (app_nil_r t). pose proof H as W. destruct W as [Hh Go Cu _ _ Ck Ph]. destruct (th_chk _ _ _ M _ _ _ Cu Ck eq_refl (linked_last _ Nu Hh Go)) as (B1 & B2 & B3). cbn [cw_r cw_d cw_t cw_s cw_h cw_o] in *. pose proof (put_chk K _ _ _ _ _ _ (iv_put _ _ _ _ _ _ _ _ _ _ I) Hh Cu Ck) as (Ca & _).
    eapply told_write; try eassumption; cbn [cw_r cw_d cw_t cw_s cw_h cw_o]; [exact (Nc _ _ _ _ Ca (B3 Hh) H1)|exact (part_step _ _ _ _ _ _ _ _ _ _ _ B2 H0)|exact (B3 Hh)].
  - pose proof H as W. destruct W as [Hh Go Cu _ _ Ck Ph]. destruct (th_chk _ _ _ M _ _ _ Cu Ck eq_refl (linked_last _ Nu Hh Go)) as (B1 & B2 & B3). cbn [cw_r cw_d cw_t cw_s cw_h cw_o] in *. pose proof (put_chk K _ _ _ _ _ _ (iv_put _ _ _ _ _ _ _ _ _ _ I) Hh Cu Ck) as (Ca & _).
    eapply told_write; try eassumption; cbn [cw_r cw_d cw_t cw_s cw_h cw_o]; [exact (Nc _ _ _ _ Ca (B3 Hh) H1)|exact (part_step _ _ _ _ _ _ _ _ _ _ _ B2 H0)|exact (B3 Hh)].
  - match goal with |- Told_h ?z _ _ => refine (told_same _ z _ _ M _ eq_refl eq_refl eq_refl _) end; [cbn; eapply same_upd; [eassumption|reflexivity|reflexivity]|]. intros (q0 & Q1 & Q2). exists q0. auto.
Qed.
(** [Good] is kept backwards, as in [DeltaMeth.meth_run]. *)
Theorem told_run (Good : hx K -> Prop) x : (forall y y', Step y y' -> Good y' -> Good y) -> (forall y, seq y -> Good y -> Named_h y /\ Named_c y) -> seq x -> Good x -> Told_h (hx_b K x) (hx_w K x) (hx_t K x).
Proof.
  intros Bk Nm R. induction R as [|x x' R IH S St]; intros G; [split; cbn; try discriminate; intros [|k] i E; discriminate E|].
  pose proof (Bk _ _ S G) as G0. pose proof (SRS _ _ _ _ _ _ _ _ R S St) as R'. destruct (Nm _ R G0) as (N1 & N2). destruct (Nm _ R' G) as (N3 & _). exact (told_step _ _ R S N1 N3 N2 (IH G0)).
Qed.

(** For each message, whether it is being written or not. *)
Theorem tale_all x k i : seq x -> Told_h (hx_b K x) (hx_w K x) (hx_t K x) -> nth_error (fo (hx_b K x)) k = Some i ->
  exists v z, skipn (plc (hx_t K x) k) (b_put (bk (hx_b K x))) = v ++ z /\ Tale i v /\ (Whole_t v \/ z = [] /\ S k = length (fo (hx_b K x)) \/ z = [] /\ b_cur (bk (hx_b K x)) = None /\ b_ph (bk (hx_b K x)) <> CIdle).
Proof.
  intros R M E. destruct (th_old _ _ _ M _ _ E) as [(Lk & Nc)|(v & z & E1 & T1 & D)]; [|exists v, z; split; [exact E1|]; split; [exact T1|]; destruct D as [D|D]; auto].
  destruct (seq_inv K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB x R) as (_ & [_ _ _ _ _ I]).
  destruct (b_cur (bk (hx_b K x))) as [sv|] eqn:Cu; [|congruence]. assert (E' : nth_error (fo (hx_b K x)) (pred (length (fo (hx_b K x)))) = Some i) by (rewrite <- Lk; exact E).
  destruct (put_front K _ _ _ _ _ _ I Cu) as (S1 & _). pose proof (HapFacts.pa_len _ _ (pair_seq K Kq C kf cap B _ R)) as Pl. replace (pred (length (b_log (bk (hx_b K x))))) with k in S1 by (rewrite <- Pl, <- Lk; reflexivity).
  destruct (put_tale _ _ _ _ _ _ i I Cu (fun F => th_cur _ _ _ M _ _ Cu F E') (fun F y Ey => let (a, b) := th_chk _ _ _ M _ _ _ Cu F Ey E' in conj a (proj1 b))) as (T1 & _).
  exists (s_put sv), []. rewrite app_nil_r. split; [exact S1|]. split; [exact T1|]. right. left. auto.
Qed.
End ANY.
