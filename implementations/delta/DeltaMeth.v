(** * IV1106 (file DeltaMeth): the method that HAProxy read is the one it
      writes on

    [P i m]: the client's request number [i] has the method [m].  What is
    asked is [Named]: past the header section, the method in the request line
    that HAProxy holds is that of the request at hand.  Then on every message
    that HAProxy wrote on, whole or not, for a request that is still being
    read or that was read long ago, the octets begin with the method of the
    request that the log names for it, and a space, as far as they go
    ([meth_run]).  [P] is not looked at by the program: any relation will do.
    Nothing is said here about what the client meant; for a client of the
    strict grammar [Named] is shown in [DeltaMethRow].  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFOctets HapReq HapFwd.
From HapFV Require Import HapOct HapState HapObs HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapCap.
From IVLife Require Import ConnSafe HapLife HapReuse LifeHS HapMany HapForward HapSafe HapOrigin HapBackConn HapOutput HapFeed HapFeedOut HapFeedSrc HapWire HapFwdObs.
From DMCommon Require Import MsgText Facts Compose.
From DMHaproxy Require Import HapProxy.
From DMHaproxy Require HapFacts.
From IVDelta Require Import DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkHead DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqJoint DeltaMixHap DeltaSeqCut DeltaCliRow.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The first word *)
Definition Word (m u : bytes) : Prop := exists w, u = m ++ SP :: w.
Definition Front (m u : bytes) : Prop := starts (firstn (S (length m)) u) (m ++ [SP]).
Lemma front_pre m u r : Word m (u ++ r) -> Front m u.
Proof.
  intros (w & E). apply (f_equal (firstn (S (length m)))) in E. rewrite firstn_app in E. replace (firstn (S (length m)) (m ++ SP :: w)) with (m ++ [SP]) in E; [eexists; symmetry; exact E|].
  rewrite firstn_app, firstn_all2 by lia. replace (S (length m) - length m) with 1 by lia. reflexivity.
Qed.
Lemma word_front m u : Word m u -> Front m u. Proof. intros W. apply (front_pre m u []). rewrite app_nil_r. exact W. Qed.
Lemma word_on m u z : Word m u -> Word m (u ++ z). Proof. intros (w & ->). exists (w ++ z). rewrite <- app_assoc. reflexivity. Qed.
Lemma okm_word m u : Okm m u -> Word m u. Proof. intros O. exact (proj1 (first_word _ _ O)). Qed.
Lemma front_nil m : Front m []. Proof. exists (m ++ [SP]). reflexivity. Qed.

Lemma skip_on (a o : bytes) n m : Word m (skipn n a) -> skipn n (a ++ o) = skipn n a ++ o.
Proof. intros (w & E). rewrite skipn_app. replace (n - length a) with 0; [reflexivity|]. destruct (Nat.le_gt_cases n (length a)) as [L|L]; [lia|]. rewrite skipn_all2 in E by lia. destruct m; discriminate E. Qed.
Section PUT.
Variable K : Type.
Local Abbreviation far := (HapFeed.so_far K).
Local Abbreviation shape := HapFeed.shape.
(** ** The stream on the server connection *)
Definition plc (t : list bytes) (k : nat) : nat := length (concat (firstn k t)).
Lemma len_concat (a b : list bytes) : map (@length byte) a = map (@length byte) b -> length (concat a) = length (concat b).
Proof. revert b. induction a as [|x a IH]; intros [|y b] E; try discriminate E; [reflexivity|]. cbn in *. injection E as E1 E2. rewrite !length_app, (IH _ E2). lia. Qed.
Lemma plc_same T t u k : map (@length byte) t = map (@length byte) (T ++ u) -> k = length T -> plc t k = length (concat T).
Proof. intros E ->. unfold plc. apply len_concat. refine (eq_trans (eq_sym (firstn_map _ _ _)) _). refine (eq_trans (f_equal (firstn (length T)) E) _). rewrite (List.firstn_map (@length byte)), List.firstn_app, List.firstn_all, Nat.sub_diag. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma skip_at (a b : bytes) n : n = length a -> skipn n (a ++ b) = b.
Proof. intros ->. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. Qed.

Lemma skip_plc T t u k v : map (@length byte) t = map (@length byte) (T ++ u) -> k = S (length T) -> skipn (plc t (pred k)) (concat T ++ v) = v.
Proof. intros E ->. apply skip_at. exact (plc_same _ _ _ _ E eq_refl). Qed.

Lemma put_front L w b c t sv : Put K L w b c t -> b_cur b = Some sv ->
  skipn (plc t (pred (length (b_log b)))) (b_put b) = s_put sv /\ Front (HapProxy.meth_of (s_h sv)) (s_put sv) /\ forall r, keeps b sv r = true -> Word (HapProxy.meth_of (s_h sv)) (s_put sv).
Proof.
  intros P Cu. destruct P as [sv0 T M H pre d E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|sv0 T E1 E2 E3 E4 E5 E6 E7 E8 E9 E10|sv0 T y E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12|sv0 T k y E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|T E1|T y E1|T part E1]; try congruence; rewrite Cu in E1; injection E1 as <-.
  - assert (E5' : map (@length byte) t = map (@length byte) (T ++ [repeat x00 (length H + length d + M)])) by (rewrite E5, map_app; cbn; rewrite repeat_length; reflexivity).
    rewrite E4. split; [exact (skip_plc _ _ _ _ _ E5' E11)|].
    set (z := repeat x00 M). assert (Lz : length z = M) by apply repeat_length. destruct (E8 z Lz) as (Tx & Ot). destruct (E9 z Lz) as (cs & W1 & W2).
    assert (Me : HapProxy.meth_of (s_h sv) = HapProxy.meth_of (shape pre [] true)) by (rewrite E7; destruct pre as [|x0 pre0]; [destruct d; reflexivity|reflexivity]). rewrite Me.
    destruct (written_prefix _ _ _ _ _ Tx W1) as (r' & Er). split.
    + apply (front_pre _ _ r'). rewrite <- Er. exact (okm_word _ _ Ot).
    + intros r Kp. unfold keeps in Kp. rewrite !andb_true_iff in Kp. destruct Kp as [[[[[_ Dn] _] _] _] _]. assert (Pd : w_ph (fst cs) = PDone) by (rewrite <- (cfg_state _ _ _ W2); destruct (w_ph (fst (s_c sv))); try discriminate Dn; reflexivity).
      pose proof (run_done _ _ _ _ W1 Pd) as Bs. destruct cs as [w1 bs]. cbn [snd] in Bs. subst bs. rewrite <- (written_whole _ _ _ _ _ Tx W1) in Ot || rewrite (written_whole _ _ _ _ _ Tx W1). exact (okm_word _ _ Ot).
  - assert (E8' := E8). rewrite <- (app_nil_r T) in E8'. rewrite E7, E4. split; [pose proof (skip_plc _ _ _ _ [] E8' E10) as X; rewrite app_nil_r in X; exact X|]. split; [apply front_nil|]. intros r Kp. unfold keeps in Kp. rewrite E3 in Kp. cbn in Kp. rewrite andb_false_r in Kp. discriminate Kp.
  - assert (E9' := E9). rewrite <- (app_nil_r T) in E9'. rewrite E8. split; [exact (skip_plc _ _ _ _ _ E9' E11)|]. split; [|intros r Kp; unfold keeps in Kp; rewrite E3 in Kp; cbn in Kp; rewrite andb_false_r in Kp; discriminate Kp].
    rewrite <- E12. destruct E6 as (_ & _ & A & Z). assert (Wc : forall v, Word (hl_m (hr_line (cw_r y))) (chunk_head (s_p sv) (cw_r y) ++ v)) by (intros v; unfold chunk_head; rewrite <- app_assoc; eexists; reflexivity).
    destruct (cw_h y) as [|a h] eqn:Eh; [rewrite app_nil_r in A; rewrite A; apply word_front, Wc|]. apply (front_pre _ _ (a :: h)). rewrite A. apply Wc.
  - rewrite E7. split; [exact (skip_plc _ _ _ _ _ E8 E10)|]. split; [apply word_front|intros _ _]; apply okm_word; exact E11.
Qed.
Lemma put_few L w b c t : Put K L w b c t -> length (b_log b) <= S (length t).
Proof. intros P. destruct P; repeat match goal with E : map _ _ = _ |- _ => apply (f_equal (@length _)) in E; rewrite ?length_map, ?length_app, ?length_map in E; cbn in E end; unfold bytes in *; lia. Qed.
Lemma put_far (L : Prop) w b c t sv h : Put K L w b c t -> L -> b_cur b = Some sv -> far w = Some h -> s_h sv = h.
Proof.
  intros P l Cu F. destruct P; try congruence; match goal with X : b_cur b = Some ?s |- _ => assert (s = sv) as -> by congruence end; [match goal with X : L -> _ /\ _ |- _ => destruct (X l) end; congruence|..];
    match goal with X : L -> Chk_for _ _ _ |- _ => destruct (X l) as (Ca & _) end; rewrite (chk_far K _ Ca) in F; discriminate F.
Qed.
End PUT.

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

Lemma far_line w h : far w = Some h -> Past K w /\ exists l, d_line K w = Some l /\ hl_m l = HapProxy.meth_of h.
Proof.
  intros E. split; [exact (far_past K w h E)|]. destruct (HapFeed.so_some K w h E) as (l & El & A). exists l. split; [exact El|].
  destruct A as [(_ & -> & _)|(_ & D')]; [reflexivity|]. rewrite (d_shape _ _ D'). reflexivity.
Qed.

(** ** The invariant *)
Variable P : nat -> bytes -> Prop.
Definition Named (x : hx K) : Prop := forall l, Past K (cur (h_c (hx_b K x))) -> d_line K (cur (h_c (hx_b K x))) = Some l -> P (c_n (h_c (hx_b K x))) (hl_m l).
Definition Old (b : bst) (t : list bytes) (k i : nat) : Prop := exists m, P i m /\ Front m (skipn (plc t k) (b_put b)) /\ (Word m (skipn (plc t k) (b_put b)) \/ b_cur b = None /\ b_ph b <> CIdle).
Record Meth (s : HapProxy.st K) (t : list bytes) : Prop := mkMeth {
  me_heap : forall a sr h, p_heap (h_p s) a = Some sr -> so_req sr = Some h -> P (so_no sr) (HapProxy.meth_of h);
  me_cur : forall sv, b_cur (bk s) = Some sv -> exists i, nth_error (fo s) (pred (length (fo s))) = Some i /\ P i (HapProxy.meth_of (s_h sv));
  me_old : forall k i, nth_error (fo s) k = Some i -> S k = length (fo s) /\ b_cur (bk s) <> None \/ Old (bk s) t k i }.


Lemma old_on b b' t k i : Old b t k i -> (exists o, b_put b' = b_put b ++ o /\ (o = [] \/ b_cur b <> None)) -> (b_cur b = None -> b_ph b <> CIdle -> b_cur b' = None /\ b_ph b' <> CIdle) -> Old b' t k i.
Proof.
  intros (m & A & F & W) (o & Eo & No) Cl. exists m. split; [exact A|]. rewrite Eo. destruct W as [W|(N1 & N2)].
  - rewrite (skip_on _ _ _ _ W). split; [apply word_front|left]; apply word_on; exact W.
  - destruct No as [->|No]; [|congruence]. rewrite app_nil_r. auto.
Qed.
Lemma meth_same s s' t : Meth s t -> (forall a sr, p_heap (h_p s') a = Some sr -> exists a0 sr0, p_heap (h_p s) a0 = Some sr0 /\ so_req sr = so_req sr0 /\ so_no sr = so_no sr0) -> bk s' = bk s -> fo s' = fo s -> Meth s' t.
Proof.
  intros [M1 M2 M3] H Eb Ef. split; rewrite ?Eb, ?Ef; auto. intros a sr h E1 E2. destruct (H _ _ E1) as (a0 & sr0 & A1 & A2 & A3). rewrite A3. apply (M1 a0 sr0); [exact A1|congruence].
Qed.
Lemma same_upd hp a s0 s1 : hp a = Some s0 -> so_req s1 = so_req s0 -> so_no s1 = so_no s0 -> forall b sr, HapProxy.upd hp a (Some s1) b = Some sr -> exists a0 sr0, hp a0 = Some sr0 /\ so_req sr = so_req sr0 /\ so_no sr = so_no sr0.
Proof. intros E R N b sr. unfold HapProxy.upd. destruct (Nat.eqb_spec b a) as [->|_]; [intros [= <-]; eauto|eauto]. Qed.
Lemma same_free hp a : forall b sr, HapProxy.upd hp a None b = Some sr -> exists a0 sr0 : _, hp a0 = Some sr0 /\ so_req sr = so_req sr0 /\ so_no sr = so_no sr0.
Proof. intros b sr. unfold HapProxy.upd. destruct (Nat.eqb b a); [discriminate|eauto]. Qed.
Lemma same_id (hp : heap) : forall b sr, hp b = Some sr -> exists a0 sr0, hp a0 = Some sr0 /\ so_req sr = so_req sr0 /\ so_no sr = so_no sr0.
Proof. intros b sr E. exists b, sr. auto. Qed.
Lemma cur_back b v b' : bstep b v b' -> ~ attaches v -> forall sv', b_cur b' = Some sv' -> exists sv, b_cur b = Some sv /\ s_h sv = s_h sv'.
Proof. intros S N sv'. destruct S; cbn [b_cur]; try (intros E; eauto; fail); try (exfalso; exact (N I)); [intros [= <-]; eauto|discriminate]. Qed.
Lemma put_back_on b v b' : bstep b v b' -> ~ attaches v -> (exists o, b_put b' = b_put b ++ o /\ (o = [] \/ b_cur b <> None)) /\ (b_cur b = None -> b_ph b <> CIdle -> b_cur b' = None /\ b_ph b' <> CIdle).
Proof.
  intros S N. destruct S; cbn [b_cur b_ph b_put]; try (exfalso; exact (N I)); (split; [first [exists []; rewrite app_nil_r; auto; fail|eexists; split; [reflexivity|right; congruence]]|]); intros; split; auto; try congruence; try discriminate; apply closing_not.
Qed.

Lemma meth_base s s' x t : Hstep s s' -> logged K s' = logged K s -> length (fo s) = length (b_log (bk s)) -> Behind K C cap (cur (h_c s)) -> Named (HX K s x t) -> Inv K Kq C kf cap B (h_c s) (h_p s) x t -> Meth s t -> Meth s' t.
Proof.
  intros S Lg Pl Bh Nm I M. unfold logged in Lg. unfold Named in Nm. cbn [hx_b] in Nm. destruct S; cbn [h_c h_p h_log] in *; try (match goal with |- Meth ?z _ => refine (meth_same _ z _ M _ eq_refl eq_refl) end; cbn; first [apply same_id|apply same_free|eapply same_upd; [eassumption|reflexivity|reflexivity]]; fail).
  - (* a stream *) destruct M as [M1 M2 M3]. split; cbn [h_c h_p h_log open_stream p_heap p_back] in *; auto. intros b sr h. unfold HapProxy.upd. destruct (Nat.eqb_spec b a) as [->|_]; [|apply M1]. intros [= <-] Eh. cbn [so_req so_no] in *. destruct (far_line _ _ Eh) as (Ps & l & El & <-). rewrite H. exact (Nm l Ps El).
  - (* more, for one that waits *) destruct M as [M1 M2 M3]. split; cbn [h_c h_p h_log HapProxy.with_heap p_heap p_back] in *; auto. intros b sr hh. unfold HapProxy.upd. destruct (Nat.eqb_spec b a) as [->|_]; [|apply M1]. intros [= <-] [= <-]. cbn [so_no].
    destruct (far_line _ _ H1) as (Ps & l & El & Em). destruct (far_line _ _ H2) as (_ & l' & El' & Em'). rewrite (ke_line _ _ _ (const_step K Kq C cap _ _ _ H0 Ps Bh)) in El'. replace (HapProxy.meth_of h') with (HapProxy.meth_of h) by congruence. exact (M1 _ _ _ H7 H8).
  - (* and for one that has the connection *) destruct M as [M1 M2 M3]. split; cbn [h_c h_p h_log HapProxy.with_heap p_heap p_back] in *; auto.
    + intros sv' E. unfold HapFeed.more_back, HapProxy.more_back in E. cbn [b_cur] in E. destruct (b_cur (p_back p)) as [sv|] eqn:Cu; [|discriminate E]. injection E as <-. cbn [HapProxy.more s_h]. destruct (M2 _ eq_refl) as (i & Ei & Pi). exists i. split; [exact Ei|].
      destruct (far_line _ _ H1) as (Ps & l & El & Em). destruct (far_line _ _ H2) as (_ & l' & El' & Em'). rewrite (ke_line _ _ _ (const_step K Kq C cap _ _ _ H0 Ps Bh)) in El'. replace (HapProxy.meth_of h') with (HapProxy.meth_of h) by congruence.
      rewrite <- (put_far _ _ _ _ _ _ _ _ (iv_put _ _ _ _ _ _ _ _ _ _ I) (ex_intro _ a (conj H5 H6)) Cu H1). exact Pi.
    + intros k i E. destruct (M3 _ _ E) as [(Lk & Nc)|O]; [left; split; [exact Lk|]; cbn; destruct (b_cur (p_back p)); [discriminate|congruence]|right].
      refine (old_on _ _ _ _ _ O _ _); [exists []; rewrite app_nil_r; auto|]. cbn. intros X; congruence.
  - (* taken *) exfalso. inversion H1; subst. cbn [p_back b_log] in Lg. rewrite length_app in Lg. cbn in Lg. lia.
  - (* the connection *) destruct M as [M1 M2 M3]. cbn [h_c h_p h_log p_heap p_back g_for] in *. destruct (put_back_on _ _ _ H H0) as (On & Cl). split; cbn [h_c h_p h_log p_heap p_back g_for]; auto.
    + intros sv' E. destruct (cur_back _ _ _ H H0 _ E) as (sv & Cu & <-). exact (M2 _ Cu).
    + intros k i0 E. destruct (M3 _ _ E) as [(Lk & Nc)|O]; [|right; exact (old_on _ _ _ _ _ O On Cl)]. destruct (b_cur b') as [sv'|] eqn:Cu'; [left; split; [exact Lk|discriminate]|right].
      destruct (b_cur bk) as [sv|] eqn:Cu; [|congruence]. destruct (M2 _ eq_refl) as (i' & Ei & Pi). rewrite <- Lk in Ei. cbn [Nat.pred] in Ei. assert (i' = i0) as -> by congruence. exists (HapProxy.meth_of (s_h sv)). split; [exact Pi|].
      destruct (put_front _ _ _ _ _ _ _ (iv_put _ _ _ _ _ _ _ _ _ _ I) Cu) as (S1 & F & Kp). cbn [p_back] in S1. replace (pred (length (b_log bk))) with k in S1 by (rewrite <- Pl, <- Lk; reflexivity).
      inversion H; subst; cbn [b_cur b_ph b_put] in *; try congruence. rewrite S1. split; [exact F|]. match goal with X : b_cur _ = Some ?s0 |- _ => assert (s0 = sv) as -> by congruence end.
      destruct (keeps bk sv r) eqn:Ke; [left; exact (Kp _ Ke)|right; split; [reflexivity|apply closing_not]].
Qed.
Lemma plc_app t u k : k <= length t -> plc (t ++ u) k = plc t k.
Proof. intros L. unfold plc. rewrite List.firstn_app, (proj2 (Nat.sub_0_le _ _) L). cbn [firstn]. rewrite app_nil_r. reflexivity. Qed.
Lemma meth_taken s s' x t u : Hstep s s' -> logged K s' = S (logged K s) -> length (fo s) = length (b_log (bk s)) -> Inv K Kq C kf cap B (h_c s) (h_p s) x t -> Meth s t -> Meth s' (t ++ u).
Proof.
  intros S Lg Pl I M. unfold logged in Lg. destruct S; cbn [h_c h_p h_log] in *; try (exfalso; cbn in Lg; lia).
  - exfalso. cbn [HapProxy.with_heap p_back] in Lg. rewrite (more_logged) in Lg. lia.
  - destruct M as [M1 M2 M3]. pose proof (put_few _ _ _ _ _ _ (iv_put _ _ _ _ _ _ _ _ _ _ I)) as Fw. cbn [h_c h_p h_log p_heap p_back g_for] in *. inversion H1 as [b0 p0 h0 Ph Cu Er| | | | | | | |]; subst. split; cbn [h_c h_p h_log p_heap p_back g_for b_cur]; auto.
    + intros sv [= <-]. cbn [s_h]. exists (so_no s). split; [|exact (M1 _ _ _ H H0)]. rewrite length_app. cbn. rewrite Nat.add_1_r. cbn. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
    + intros k i0 E. rewrite length_app. cbn [length]. destruct (Nat.lt_ge_cases k (length (g_for g))) as [Lk|Lk].
      * right. rewrite nth_error_app1 in E by exact Lk. destruct (M3 _ _ E) as [(_ & Nc)|(m & A & F & W)]; [congruence|]. exists m. cbn [b_put b_cur b_ph]. rewrite plc_app by lia. split; [exact A|]. split; [exact F|]. left. destruct W as [W|(_ & N)]; [exact W|congruence].
      * left. split; [|discriminate]. assert (k < length (g_for g ++ [so_no s])) by (apply nth_error_Some; congruence). rewrite length_app in *. cbn in *. lia.
  - exfalso. cbn [p_back] in Lg. destruct (HapFacts.back_onward _ _ _ H) as (_ & _ & X). rewrite (X H0) in Lg. lia.
Qed.
Lemma meth_write s sv o c t u : Writes K s sv -> length (fo s) = length (b_log (bk s)) -> length (b_log (bk s)) <= S (length t) -> Meth s t -> Meth (with_back K s (put_in o c sv (bk s))) (t ++ u).
Proof.
  intros [_ _ Cu _ _ _ _] Pl Fw [M1 M2 M3]. split; cbn [with_back h_c h_p h_log p_heap p_back put_in b_cur]; auto.
  - intros sv' [= <-]. cbn [s_h]. exact (M2 _ Cu).
  - intros k i E. destruct (M3 _ _ E) as [(Lk & Nc)|O]; [left; split; [exact Lk|discriminate]|right].
    assert (Lk : k < length (fo s)) by (apply nth_error_Some; congruence). assert (O' : Old (put_in o c sv (bk s)) t k i) by (refine (old_on _ _ _ _ _ O _ _); cbn; [exists o; split; [reflexivity|right; congruence]|congruence]).
    unfold Old in *. rewrite plc_app by lia. exact O'.
Qed.

Theorem meth_step x x' : seq x -> Step x x' -> Named x -> Meth (hx_b K x) (hx_t K x) -> Meth (hx_b K x') (hx_t K x').
Proof.
  intros R S Nm M. destruct (seq_inv K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB x R) as (St & I). pose proof (HapFacts.pa_len _ _ (pair_seq K Kq C kf cap B _ R)) as Pl. pose proof (inv_behind K Kok Kq C kf OK QOK IO cap B LB _ _ _ _ I) as Bh. pose proof (put_few _ _ _ _ _ _ (iv_put _ _ _ _ _ _ _ _ _ _ I)) as Fw.
  destruct S; cbn [hx_b hx_t hx_w] in *.
  - eapply meth_base; eassumption.
  - eapply meth_taken; eassumption.
  - rewrite <- (app_nil_r t). eapply meth_taken; eassumption.
  - destruct M as [M1 M2 M3]. split; cbn [h_c h_p h_log open_stream p_heap p_back] in *; auto. intros b sr h. unfold HapProxy.upd. destruct (Nat.eqb_spec b a) as [->|_]; [|apply M1]. intros [= <-] Eh. cbn [so_req so_no] in *. injection Eh as <-. rewrite H. apply (Nm l); assumption.
  - rewrite <- (app_nil_r t). eapply meth_write; eassumption.
  - rewrite <- (app_nil_r t). eapply meth_write; eassumption.
  - rewrite <- (app_nil_r t). eapply meth_write; eassumption.
  - eapply meth_write; eassumption.
  - match goal with |- Meth ?z _ => refine (meth_same _ z _ M _ eq_refl eq_refl) end. cbn. eapply same_upd; [eassumption|reflexivity|reflexivity].
Qed.
(** [Good] stands for what is known of the state; it is kept backwards. *)
Theorem meth_run (Good : hx K -> Prop) x : (forall y y', Step y y' -> Good y' -> Good y) -> (forall y, seq y -> Good y -> Named y) -> seq x -> Good x -> Meth (hx_b K x) (hx_t K x).
Proof.
  intros Bk Nm R. induction R as [|x x' R IH S _]; intros G; [split; cbn; [discriminate|discriminate|intros [|k] i E; discriminate E]|].
  pose proof (Bk _ _ S G) as G0. exact (meth_step _ _ R S (Nm _ R G0) (IH G0)).
Qed.

(** Every message that was written on. *)
Theorem meth_all x k i : seq x -> Meth (hx_b K x) (hx_t K x) -> nth_error (fo (hx_b K x)) k = Some i -> exists m, P i m /\ Front m (skipn (plc (hx_t K x) k) (b_put (bk (hx_b K x)))).
Proof.
  intros R M E. destruct (me_old _ _ M _ _ E) as [(Lk & Nc)|(m & A & F & _)]; [|eauto]. destruct (seq_inv K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB x R) as (_ & [_ _ _ _ _ I]).
  destruct (b_cur (bk (hx_b K x))) as [sv|] eqn:Cu; [|congruence]. destruct (me_cur _ _ M _ Cu) as (i' & E' & A). rewrite <- Lk in E'. cbn [Nat.pred] in E'. assert (i' = i) as -> by congruence. exists (HapProxy.meth_of (s_h sv)). split; [exact A|].
  destruct (put_front _ _ _ _ _ _ _ I Cu) as (S1 & F & _). pose proof (HapFacts.pa_len _ _ (pair_seq K Kq C kf cap B _ R)) as Pl. rewrite <- S1 in F. replace (pred (length (b_log (bk (hx_b K x))))) with k in F by (rewrite <- Pl, <- Lk; reflexivity). exact F.
Qed.
End ANY.
