(** * DELTA-D3-A (file HapPoolLine): one connection to the server, and the pool

    What holds of each connection of [HapPool] and of the pool, whoever the
    clients and the server are and whatever they send.

    - [line_all]: on a connection a request is followed by another one only
      when it was written whole and its final response was read to the end
      ([ln_done]);
    - [Rest]: a connection in the pool has no stream, its requests are all
      over, each octet that came on it was read as part of an answer, and its
      mark "safe" is right.  It is in one place of one line, or of one session
      ([pool_all]);
    - [first_new]: the first request of a client connection is the first on its
      connection to the server: [u_for] has it at the head only.  So a
      connection that served somebody is reached by a later request;
    - [bound_to]: once a connection is private, only the client to whose session
      it belongs sends requests there.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith Permutation.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HapHtx HapEmit HapBack.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMHaproxy Require Import HapProxy HapPool.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** One connection *)
Definition Done (g : log) (i : nat) : Prop := (exists b, In (i, b) (g_whole g)) /\ exists e, In e (g_rd g) /\ rv_no e = i /\ rv_fin e = true.
Record Line (p : prog) (g : log) : Prop := mkLine {
  ln_len : length (g_for g) = length (b_log (p_back p));
  ln_cur : b_cur (p_back p) = None <-> p_bcur p = None;
  ln_busy : p_bcur p <> None -> free (p_back p) = false /\ g_for g <> [];
  ln_res : p_res p = true -> g_for g <> [] /\ exists e, In e (g_rd g) /\ rv_no e = pred (length (g_for g)) /\ rv_fin e = true;
  ln_done : forall i, S i < length (g_for g) \/ (S i = length (g_for g) /\ free (p_back p) = true) -> Done g i }.
Local Ltac flat := cbn [h_c h_p h_log p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out g_for g_put g_whole g_rd g_wr b_ph b_cur b_buf b_err b_put b_sent b_lost b_log more_back with_heap open_stream free] in *.
Lemma last_len h (l : list (phi * htx)) : length (last_msg h l) = length l.
Proof. unfold last_msg. rewrite <- (length_rev l). destruct (rev l) as [|(p, x) t]; [reflexivity|]. rewrite length_app, length_rev. cbn. lia. Qed.
Lemma some_len {T : Type} (l : list T) : l <> [] -> 0 < length l. Proof. destruct l; [contradiction|cbn; lia]. Qed.
Lemma closing_off c : match closing c with CIdle => true | _ => false end = false. Proof. destruct c; reflexivity. Qed.
Lemma done_on g g' i : (forall x, In x (g_whole g) -> In x (g_whole g')) -> (forall x, In x (g_rd g) -> In x (g_rd g')) -> Done g i -> Done g' i.
Proof. intros A B ((b & W) & e & R & X). split; [exists b; auto|exists e; auto]. Qed.
(** The server side is as it was. *)
Lemma line_same p g p' g' : Line p g -> length (b_log (p_back p')) = length (b_log (p_back p)) -> (b_cur (p_back p') = None <-> b_cur (p_back p) = None) -> b_ph (p_back p') = b_ph (p_back p) ->
  p_bcur p' = p_bcur p -> p_res p' = p_res p -> g_for g' = g_for g -> g_whole g' = g_whole g -> g_rd g' = g_rd g -> Line p' g'.
Proof.
  intros [A B C D E] L Cu Ph Bc Rs F W R. split; unfold Done, free in *; rewrite ?L, ?Ph, ?Bc, ?Rs, ?F, ?W, ?R; auto. rewrite Cu. exact B.
Qed.
(** A step of the connection alone. *)
Lemma back_keeps b v b' : bstep b v b' -> ~ attaches v ->
  b_log b' = b_log b /\ (match v with EDetach _ => b_cur b <> None /\ b_cur b' = None | _ => b_cur b' = None <-> b_cur b = None end) /\
  (free b' = true -> free b = true \/ exists r, v = EDetach r /\ b_ph b' = CIdle /\ rs_done r = true /\ rs_kal r = true).
Proof.
  intros S N. destruct S as [b0 p h _ _ _|b0 s o c C _ _ _|b0 x y _ _ _ _|b0|b0 _|b0 s C|b0 s r C|b0 P|b0 P _ _]; cbn [attaches] in N; [destruct (N Logic.I)| | | | | | | | ]; (split; [reflexivity|]); unfold free; flat.
  - split; [rewrite C; split; discriminate|auto].
  - split; [tauto|auto].
  - split; [tauto|auto].
  - split; [tauto|auto].
  - split; [tauto|]. rewrite closing_off. discriminate.
  - split; [rewrite C; split; [discriminate|reflexivity]|]. destruct (keeps b0 s r) eqn:Ke; [|rewrite closing_off; discriminate]. intros _. right. exists r. unfold keeps in Ke. rewrite !andb_true_iff in Ke. tauto.
  - split; [tauto|discriminate].
  - split; [tauto|discriminate].
Qed.
Section ONE.
Context {K : Type} {Sg : istages K} {kf : K -> N} {cap : nat}.
Local Abbreviation Hstep := (hstep K Sg kf cap).
Lemma line_step x y : Hstep x y -> Line (h_p x) (h_log x) -> Line (h_p y) (h_log y).
Proof.
  intros S L. destruct S; try (apply (line_same _ _ _ _ L); reflexivity); flat.
  - (* more of the body *) apply (line_same _ _ _ _ L); flat; try reflexivity; [apply last_len|]. destruct (b_cur (p_back p)); cbn; split; discriminate || auto.
  - (* taken *) destruct L as [A B C D E]. flat. inversion H1 as [b ph0 h0 P Cu Er| | | | | | | |]; subst. flat. assert (F : free bk = true) by (unfold free; now rewrite P). split; flat.
    + rewrite !length_app, A. reflexivity.
    + split; discriminate.
    + intros _. split; [reflexivity|]. intros Q. apply app_eq_nil in Q as (_ & Q). discriminate Q.
    + discriminate.
    + intros n [Li|(_ & Q)]; [|discriminate Q]. rewrite length_app in Li. cbn in Li. destruct (Nat.eq_dec (S n) (length (g_for g))) as [Q|Q]; (apply (done_on g); [auto|auto|apply E]); [right; auto|left; lia].
  - (* the connection itself *) destruct L as [A B C D E]. flat. destruct (back_keeps _ _ _ H H0) as (Lg & Cu & Fr). split; flat; rewrite ?Lg.
    + exact A.
    + destruct v; try (rewrite Cu; exact B). destruct Cu as (_ & ->). tauto.
    + intros Q. assert (Q' : bc <> None /\ forall r, v <> EDetach r) by (destruct v; split; congruence). destruct Q' as (Q1 & Q2). destruct (C Q1) as (C1 & C2). split; [|exact C2].
      destruct (free b') eqn:Fb; [|reflexivity]. destruct (Fr eq_refl) as [Fr'|(r & -> & _)]; [congruence|destruct (Q2 _ eq_refl)].
    + exact D.
    + intros n Hi. assert (G : (S n < length (g_for g) \/ S n = length (g_for g) /\ free bk = true) \/ (S n = length (g_for g) /\ free bk = false /\ exists r, v = EDetach r /\ b_ph b' = CIdle /\ rs_done r = true)).
      { destruct Hi as [Hi|(Hi & F)]; [auto|]. destruct (free bk) eqn:Fk; [auto|]. right. destruct (Fr F) as [X|(r & R1 & R2 & R3 & _)]; [discriminate X|eauto 8]. }
      destruct G as [G|(G1 & _ & r & -> & P & R)].
      * apply (done_on g); flat; [intros ? Z; apply in_or_app; auto|auto|exact (E n G)].
      * destruct H1 as (Hr & _). destruct (D (Hr R)) as (_ & e & I & N & Fi). split.
        -- flat. unfold whole_put. rewrite P. unfold no_msg. exists (length (b_put bk)). apply in_or_app. right. left. f_equal. lia.
        -- exists e. flat. split; [exact I|]. split; [lia|exact Fi].
  - (* a final response *) destruct L as [A B C D E]. flat. destruct (C ltac:(discriminate)) as (C1 & C2). split; flat; auto.
    + intros _. split; [exact C2|]. eexists. split; [apply in_or_app; right; left; reflexivity|]. cbn. unfold no_msg. rewrite A. auto.
    + intros n Hi. apply (done_on g); flat; [auto|intros ? Z; apply in_or_app; auto|exact (E n Hi)].
  - (* a 100 *) destruct L as [A B C D E]. flat. split; flat; auto; [discriminate|].
    intros n Hi. apply (done_on g); flat; [auto|intros ? Z; apply in_or_app; auto|exact (E n Hi)].
Qed.
(** What a step does to a connection without a stream, seen from the pool. *)
Lemma step_rest x y : Hstep x y -> p_bcur (h_p x) = None -> p_bcur (h_p y) = None -> p_pos (h_p y) = p_pos (h_p x) /\ g_for (h_log y) = g_for (h_log x).
Proof. intros S A B. destruct S; flat; auto; try discriminate. Qed.
Lemma step_back x y : Hstep x y -> free (p_back (h_p x)) = false -> free (p_back (h_p y)) = true -> b_cur (p_back (h_p x)) <> None /\ p_bcur (h_p y) = None /\ g_for (h_log y) = g_for (h_log x) /\ length (p_in (h_p y)) = p_pos (h_p y).
Proof.
  intros S A B. destruct S; flat; try congruence.
  - unfold free, more_back in *. flat. congruence.
  - inversion H1; subst; unfold free in *; flat; discriminate.
  - destruct (back_keeps _ _ _ H H0) as (_ & Cu & Fr). destruct (Fr B) as [X|(r & -> & _ & _ & R)]; [congruence|]. destruct H1 as (_ & H1). destruct Cu. auto.
Qed.
Lemma step_take x y a : Hstep x y -> p_bcur (h_p x) = None -> p_bcur (h_p y) = Some a -> p_wait (h_p x) = Some a /\ free (p_back (h_p x)) = true /\ free (p_back (h_p y)) = false /\ b_cur (p_back (h_p x)) = None /\
  exists s, p_heap (h_p x) a = Some s /\ g_for (h_log y) = g_for (h_log x) ++ [so_no s].
Proof.
  intros S A B. destruct S; flat; try congruence; try discriminate.
  - injection B as ->. inversion H1 as [b ph0 h0 P Cu Er| | | | | | | |]; subst. flat. unfold free. rewrite P. eauto 8.
  - destruct v; congruence.
Qed.
Lemma step_for x y : Hstep x y -> g_for (h_log y) = g_for (h_log x) \/ (exists a s, free (p_back (h_p x)) = true /\ p_wait (h_p x) = Some a /\ p_bcur (h_p y) = Some a /\ p_heap (h_p x) a = Some s /\ b_cur (p_back (h_p x)) = None /\ g_for (h_log y) = g_for (h_log x) ++ [so_no s]).
Proof. intros S. destruct S; flat; auto. right. inversion H1 as [b ph0 h0 P Cu Er| | | | | | | |]; subst. flat. unfold free. rewrite P. do 2 eexists. eauto 8. Qed.
End ONE.

(** ** The pool *)
Section POOL.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat) (thr : nat -> nat) (tries : nat).
Local Abbreviation Mstep := (mstep K Sg kf cap thr tries).
Local Abbreviation Mrun := (mrun K Sg kf cap thr tries).
(** The state of a connection without a client. *)
Definition bare (u : uside) : prog := Pr (fun _ => None) None None (option_map snd (u_own u)) false false false (u_back u) (u_res u) (u_in u) (u_pos u) 0 [].
Definition rec_of_up (u : uside) : log := Log (map snd (u_for u)) (u_put u) (u_whole u) (u_rd u) [].
Definition Lined (u : uside) : Prop := Line (bare u) (rec_of_up u).
Lemma mine_is u k : Mine u k -> mine u k = option_map snd (u_own u).
Proof. intros A. unfold mine. destruct (u_own u) as [(j, a)|] eqn:E; [|reflexivity]. rewrite (A _ _ E), Nat.eqb_refl. reflexivity. Qed.
Lemma lined_one m k c : Mine (m_up m c) k -> Lined (m_up m c) -> Line (h_p (as_one K m k c)) (h_log (as_one K m k c)).
Proof. intros A L. apply (line_same _ _ _ _ L); flat; auto; [tauto|]. exact (mine_is _ _ A). Qed.
Lemma for_up m k c y : hstep K Sg kf cap (as_one K m k c) y -> map snd (u_for (up_of K (m_up m c) k y)) = g_for (h_log y).
Proof.
  intros S. cbn [up_of u_for]. rewrite map_app, map_map, map_id. unfold news. destruct (step_for _ _ S) as [E|(a & s & _ & _ & _ & _ & _ & E)]; rewrite E; cbn [as_one pair_of h_log g_for]; rewrite <- (length_map snd (u_for (m_up m c))), ?skipn_app, skipn_all, ?Nat.sub_diag; cbn; [apply app_nil_r|reflexivity].
Qed.
Lemma lined_step m k c y : Mine (m_up m c) k -> Lined (m_up m c) -> hstep K Sg kf cap (as_one K m k c) y -> Lined (up_of K (m_up m c) k y).
Proof.
  intros A L S. pose proof (line_step _ _ S (lined_one _ _ _ A L)) as L'. apply (line_same _ _ _ _ L'); cbn [bare rec_of_up up_of u_own u_back u_res p_back p_bcur p_res]; try reflexivity; [destruct (p_bcur (h_p y)); reflexivity|exact (for_up _ _ _ _ S)].
Qed.

(** *** Each place by itself *)
Definition Rest (m : mst K) (c : nat) : Prop := let u := m_up m c in used u = true /\ u_own u = None /\ free (u_back u) = true /\ length (u_in u) = u_pos u /\ l_gone (m_pool m) c = None.
Record PoolOk (m : mst K) : Prop := mkPoolOk {
  po_off : forall c, used (m_up m c) = false -> m_up m c = us0 /\ l_priv (m_pool m) c = None;
  po_line : forall t c b, In (c, b) (l_line (m_pool m) t) -> Rest m c /\ b = (2 <=? length (u_for (m_up m c))) /\ l_priv (m_pool m) c = None;
  po_sess : forall k c, In c (l_sess (m_pool m) k) -> Rest m c /\ l_priv (m_pool m) c = Some k;
  po_one : forall t, NoDup (map fst (l_line (m_pool m) t));
  po_apart : forall t t' c b b', In (c, b) (l_line (m_pool m) t) -> In (c, b') (l_line (m_pool m) t') -> t = t';
  po_set : forall k, NoDup (l_sess (m_pool m) k);
  po_gone : forall c, l_gone (m_pool m) c <> None -> used (m_up m c) = true /\ u_own (m_up m c) = None;
  po_own : forall c k j a, l_priv (m_pool m) c = Some k -> u_own (m_up m c) = Some (j, a) -> j = k;
  po_first : forall c i k, nth_error (u_for (m_up m c)) i = Some (k, 0) -> i = 0 }.
Lemma in_lacks c l x : In x (lacks c l) -> In x l /\ fst x <> c.
Proof. unfold lacks. rewrite filter_In, negb_true_iff, Nat.eqb_neq. tauto. Qed.
Lemma lacks_one c l : NoDup (map fst l) -> NoDup (map fst (lacks c l)).
Proof.
  induction l as [|(d, b) l IH]; intros N; [exact N|]. inversion N as [|? ? N1 N2]; subst. cbn. destruct (d =? c); cbn; [auto|]. constructor; [|auto]. intros I. apply N1. apply in_map_iff in I as (x & E & I). apply in_lacks in I as (I & _). apply in_map_iff. eauto.
Qed.
Lemma one_end {T : Type} (l : list T) x : NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof. intros N I. apply NoDup_app; [exact N|repeat constructor; intros []|]. intros y Y [<-|[]]. exact (I Y). Qed.
(** A step after which [c] is in no place. *)
Lemma pool_off m m' c : PoolOk m ->
  (forall d, d <> c -> m_up m' d = m_up m d /\ l_priv (m_pool m') d = l_priv (m_pool m) d /\ l_gone (m_pool m') d = l_gone (m_pool m) d) ->
  (forall t x, In x (l_line (m_pool m') t) -> In x (l_line (m_pool m) t) /\ fst x <> c) -> (forall k d, In d (l_sess (m_pool m') k) -> In d (l_sess (m_pool m) k) /\ d <> c) ->
  (forall t, NoDup (map fst (l_line (m_pool m') t))) -> (forall k, NoDup (l_sess (m_pool m') k)) ->
  used (m_up m' c) = true -> (l_gone (m_pool m') c <> None -> u_own (m_up m' c) = None) -> (forall k j a, l_priv (m_pool m') c = Some k -> u_own (m_up m' c) = Some (j, a) -> j = k) ->
  (forall i k, nth_error (u_for (m_up m' c)) i = Some (k, 0) -> i = 0) -> PoolOk m'.
Proof.
  intros [A B C D E F G P Q] O Li Se N1 N2 U Go Pr_ Fi. split.
  - intros d V. destruct (Nat.eq_dec d c) as [->|X]; [congruence|]. destruct (O d X) as (-> & -> & _). apply A. now rewrite <- (proj1 (O d X)).
  - intros t d b I. destruct (Li t _ I) as (I' & X). cbn in X. unfold Rest. destruct (O d X) as (-> & -> & ->). exact (B t d b I').
  - intros k d I. destruct (Se k _ I) as (I' & X). unfold Rest. destruct (O d X) as (-> & -> & ->). exact (C k d I').
  - exact N1.
  - intros t t' d b b' I J. destruct (Li _ _ I) as (I' & _), (Li _ _ J) as (J' & _). exact (E _ _ _ _ _ I' J').
  - exact N2.
  - intros d V. destruct (Nat.eq_dec d c) as [->|X]; [auto|]. destruct (O d X) as (-> & _ & Z). apply G. now rewrite <- Z.
  - intros d k j a. destruct (Nat.eq_dec d c) as [->|X]; [apply Pr_|]. destruct (O d X) as (-> & -> & _). apply P.
  - intros d i k. destruct (Nat.eq_dec d c) as [->|X]; [apply Fi|]. destruct (O d X) as (-> & _). apply Q.
Qed.
(** [c] is not in a place while it has a stream, or was used up. *)
Lemma listed_rest m c : PoolOk m -> Kept (m_pool m) c -> Rest m c.
Proof. intros P [(t & b & I)|(k & I)]; [exact (proj1 (po_line _ P _ _ _ I))|exact (proj1 (po_sess _ P _ _ I))]. Qed.
Definition at_pool (m : mst K) (L : pool) : mst K := M (m_cl m) (m_up m) L (m_src m) (m_try m).
Lemma pool_line m t c : PoolOk m -> ~ Kept (m_pool m) c -> Rest m c -> l_priv (m_pool m) c = None -> PoolOk (at_pool m (join t c (2 <=? length (u_for (m_up m c))) (m_pool m))).
Proof.
  intros [A B C D E F G P Q] N R V. assert (I1 : forall s d b, In (d, b) (l_line (join t c (2 <=? length (u_for (m_up m c))) (m_pool m)) s) -> In (d, b) (l_line (m_pool m) s) \/ (s = t /\ d = c /\ b = (2 <=? length (u_for (m_up m c))))).
  { intros s d b. cbn. unfold put. destruct (Nat.eqb_spec s t) as [->|]; [|auto]. rewrite in_app_iff. cbn. intros [I|[[= <- <-]|[]]]; auto. }
  split; unfold Rest, at_pool; cbn [m_up m_pool l_sess l_priv l_gone join]; auto.
  - intros s d b I. destruct (I1 _ _ _ I) as [J|(-> & -> & ->)]; [exact (B _ _ _ J)|auto].
  - intros s. cbn. unfold put. destruct (Nat.eqb_spec s t) as [->|]; [|auto]. rewrite map_app. apply one_end; [auto|]. cbn. intros I. apply in_map_iff in I as ((d, b) & <- & I). apply N. left. eauto.
  - intros s s' d b b' I J. apply I1 in I, J. destruct I as [I|(X1 & X2 & _)], J as [J|(Y1 & Y2 & _)]; [exact (E _ _ _ _ _ I J)| | |congruence]; exfalso; apply N; left; subst; eauto.
Qed.
Lemma pool_sess m k c : PoolOk m -> ~ Kept (m_pool m) c -> Rest m c -> l_priv (m_pool m) c = Some k -> PoolOk (at_pool m (join_sess k c (m_pool m))).
Proof.
  intros [A B C D E F G P Q] N R V. split; unfold Rest, at_pool; cbn [m_up m_pool l_line l_sess l_priv l_gone join_sess]; auto.
  - intros j d. unfold put. destruct (Nat.eqb_spec j k) as [->|]; [|apply C]. rewrite in_app_iff. cbn. intros [I|[<-|[]]]; [exact (C _ _ I)|auto].
  - intros j. unfold put. destruct (Nat.eqb_spec j k) as [->|]; [|auto]. apply one_end; [auto|]. intros I. apply N. right. eauto.
Qed.
Lemma used_more u k y : used u = true -> used (up_of K u k y) = true.
Proof. unfold used. cbn. destruct (u_for u); [discriminate|reflexivity]. Qed.
Lemma leave_places c L : (forall t x, In x (l_line (leave c L) t) -> In x (l_line L t) /\ fst x <> c) /\ (forall k d, In d (l_sess (leave c L) k) -> In d (l_sess L k) /\ d <> c).
Proof. split; [intros t x; apply in_lacks|intros k d]. cbn. rewrite filter_In, negb_true_iff, Nat.eqb_neq. tauto. Qed.
Lemma kept_for m k c y : hstep K Sg kf cap (as_one K m k c) y -> free (u_back (m_up m c)) = false \/ p_bcur (h_p y) = None -> news K (m_up m c) y = [].
Proof.
  intros S N. unfold news. destruct (step_for _ _ S) as [->|(a & s & F & _ & B & _)].
  - cbn. rewrite <- (length_map snd), skipn_all. reflexivity.
  - cbn in F. destruct N; congruence.
Qed.
Definition Whole (m : mst K) : Prop := (forall c, Lined (m_up m c)) /\ PoolOk m.
Lemma up_here m k c y L : m_up (after K m k c y L) c = up_of K (m_up m c) k y. Proof. apply put_at. Qed.
Lemma up_there m k c y L d : d <> c -> m_up (after K m k c y L) d = m_up m d. Proof. apply put_off. Qed.
Lemma busy_used m c : PoolOk m -> free (u_back (m_up m c)) = false \/ u_own (m_up m c) <> None -> used (m_up m c) = true.
Proof. intros P N. destruct (used (m_up m c)) eqn:U; [reflexivity|]. destruct (po_off _ P _ U) as (E & _). rewrite E in N. destruct N as [N|N]; [discriminate N|destruct N; reflexivity]. Qed.
Lemma own_up u k y : p_bcur (h_p y) = None -> u_own (up_of K u k y) = None. Proof. cbn. now intros ->. Qed.
Lemma for_same u k y : news K u y = [] -> u_for (up_of K u k y) = u_for u. Proof. intros E. cbn. rewrite E. apply app_nil_r. Qed.
Lemma mine_own u k a : mine u k = Some a -> u_own u = Some (k, a).
Proof. unfold mine. destruct (u_own u) as [(j, b)|]; [|discriminate]. destruct (Nat.eqb_spec j k) as [->|]; [|discriminate]. now intros [= ->]. Qed.
Lemma none_own u k : Mine u k -> mine u k = None -> u_own u = None.
Proof. intros A E. rewrite (mine_is _ _ A) in E. destruct (u_own u); [discriminate|reflexivity]. Qed.
(** The pool of a step after which [c] is in no place, and which asks for
    nothing new. *)
Lemma pool_quiet m k c y L : PoolOk m -> news K (m_up m c) y = [] -> used (m_up m c) = true ->
  (forall t x, In x (l_line L t) -> In x (l_line (m_pool m) t) /\ fst x <> c) -> (forall j d, In d (l_sess L j) -> In d (l_sess (m_pool m) j) /\ d <> c) ->
  (forall t, NoDup (map fst (l_line L t))) -> (forall j, NoDup (l_sess L j)) -> (forall d, d <> c -> l_priv L d = l_priv (m_pool m) d /\ l_gone L d = l_gone (m_pool m) d) ->
  (l_gone L c <> None -> p_bcur (h_p y) = None) -> (forall j, l_priv L c = Some j -> p_bcur (h_p y) <> None -> j = k) -> PoolOk (after K m k c y L).
Proof.
  intros P Nw U H1 H2 H3 H4 H5 H6 H7. apply (pool_off _ _ c P); cbn [after m_pool]; rewrite ?up_here; auto.
  - intros d N. rewrite (up_there _ _ _ _ _ _ N). destruct (H5 d N). auto.
  - exact (used_more _ _ _ U).
  - intros G. exact (own_up _ _ _ (H6 G)).
  - intros j i a E. cbn. destruct (p_bcur (h_p y)) eqn:B; [|discriminate]. intros [= <- <-]. symmetry. apply (H7 j E). discriminate.
  - rewrite (for_same _ _ _ Nw). apply (po_first _ P).
Qed.
Lemma unlisted L c : ~ Kept L c -> (forall t x, In x (l_line L t) -> In x (l_line L t) /\ fst x <> c) /\ (forall j d, In d (l_sess L j) -> In d (l_sess L j) /\ d <> c).
Proof. intros N. split; [intros t (d, b) I|intros j d I]; (split; [exact I|]); cbn; intros ->; apply N; [left|right]; eauto. Qed.
Lemma busy_unlisted m c : PoolOk m -> free (u_back (m_up m c)) = false \/ u_own (m_up m c) <> None -> ~ Kept (m_pool m) c.
Proof. intros P N I. destruct (listed_rest _ _ P I) as (_ & O & F & _). destruct N; congruence. Qed.
Lemma busy_here m c : PoolOk m -> u_own (m_up m c) <> None -> l_gone (m_pool m) c = None.
Proof. intros P N. destruct (l_gone (m_pool m) c) eqn:G; [|reflexivity]. destruct N. apply (po_gone _ P). congruence. Qed.

(** One connection goes on, and the pool stays. *)
Definition Near (u u' : uside) : Prop := u' = u \/ (used u = true /\ u_for u' = u_for u /\ (u_own u = None -> u_own u' = None /\ free (u_back u') = free (u_back u) /\ (free (u_back u) = true -> u_in u' = u_in u /\ u_pos u' = u_pos u)) /\
  forall j a, u_own u' = Some (j, a) -> exists a', u_own u = Some (j, a')).
Lemma pool_near m m' : PoolOk m -> m_pool m' = m_pool m -> (forall c, Near (m_up m c) (m_up m' c)) -> PoolOk m'.
Proof.
  intros [A B C D E F G P Q] L N. assert (Re : forall c, Rest m c -> Rest m' c /\ u_for (m_up m' c) = u_for (m_up m c)).
  { intros c (R1 & R2 & R3 & R4 & R5). unfold Rest. rewrite L. destruct (N c) as [->|(_ & X1 & X2 & _)]; [auto 8|]. destruct (X2 R2) as (Y1 & Y2 & Y3). destruct (Y3 R3) as (-> & ->). split; [|exact X1]. unfold used in *. rewrite X1, Y2. auto. }
  split; rewrite ?L; auto.
  - intros c U. destruct (N c) as [X|(X1 & X2 & _)]; [rewrite X in *; auto|]. unfold used in *. rewrite X2 in U. congruence.
  - intros t c b I. destruct (B t c b I) as (R & X). destruct (Re c R) as (R' & ->). auto.
  - intros k c I. destruct (C k c I) as (R & X). destruct (Re c R). auto.
  - intros c V. destruct (G c V) as (G1 & G2). destruct (N c) as [->|(X1 & X2 & X3 & _)]; [auto|]. unfold used in *. rewrite X2. split; [exact G1|]. apply X3, G2.
  - intros c k j a V O. destruct (N c) as [X|(_ & _ & _ & X)]; [rewrite X in O; eauto|]. destruct (X _ _ O) as (a' & O'). eauto.
  - intros c i k. destruct (N c) as [->|(_ & -> & _)]; apply Q.
Qed.
Theorem pool_turn m k c y L : Whole m -> Mine (m_up m c) k -> hstep K Sg kf cap (as_one K m k c) y -> turn K thr m k c y L -> PoolOk (after K m k c y L).
Proof.
  intros (Ln & P) A S T. pose proof (ln_cur _ _ (Ln c)) as Cu. cbn in Cu.
  destruct T as [a s N B H M|L0 F0 F1 G|w U F0 F1 B W|U F B X|a s r why L0 O R0 R1 H R M|PL St].
  - (* taken *) assert (Z := step_take _ _ _ S N B). cbn in Z. destruct Z as (Wt & _ & _ & _ & s' & H' & X). rewrite H in H'. injection H' as <-.
    assert (Nw : news K (m_up m c) y = [so_no s]) by (unfold news; rewrite X, <- (length_map snd), skipn_app, skipn_all, Nat.sub_diag; reflexivity).
    destruct (leave_places c (m_pool m)) as (Q1 & Q2). apply (pool_off _ _ c P); cbn [after m_pool]; rewrite ?up_here; auto.
    + intros d D. rewrite (up_there _ _ _ _ _ _ D). auto.
    + intros t. apply lacks_one, (po_one _ P).
    + intros j. apply NoDup_filter, (po_set _ P).
    + unfold used. cbn. rewrite Nw. destruct (u_for (m_up m c)); reflexivity.
    + intros G. cbn in G. exfalso. destruct (po_gone _ P _ G) as (U & _). destruct M as [M|_ I|l b r0 _ _ E _ _|t b _ _ _ _ I]; [congruence| | |].
      * apply G. apply (listed_rest _ _ P). right. eauto.
      * apply G. apply (listed_rest _ _ P). left. exists (thr k), b. rewrite E. apply in_elt.
      * apply G. apply (listed_rest _ _ P). left. eauto.
    + intros j i a0 E. cbn. rewrite B. intros [= <- <-]. cbn in E. destruct M as [M|_ I|l b r0 _ _ El _ _|t b _ _ _ _ I].
      * rewrite (proj2 (po_off _ P _ M)) in E. discriminate E.
      * rewrite (proj2 (po_sess _ P _ _ I)) in E. congruence.
      * assert (I : In (c, b) (l_line (m_pool m) (thr k))) by (rewrite El; apply in_elt). rewrite (proj2 (proj2 (po_line _ P _ _ _ I))) in E. discriminate E.
      * rewrite (proj2 (proj2 (po_line _ P _ _ _ I))) in E. discriminate E.
    + intros i j E. cbn in E. rewrite Nw in E. cbn in E. destruct (Nat.lt_ge_cases i (length (u_for (m_up m c)))) as [Li|Li].
      * rewrite nth_error_app1 in E by exact Li. exact (po_first _ P _ _ _ E).
      * rewrite nth_error_app2 in E by exact Li. destruct (i - length (u_for (m_up m c))) as [|z] eqn:Z; [|destruct z; discriminate E]. cbn in E. injection E as <- E.
        destruct M as [M|M|? ? ? M|? ? M]; try congruence. unfold used in M. destruct (u_for (m_up m c)); [cbn in Z; lia|discriminate M].
  - (* given back *) assert (Z := step_back _ _ S F0 F1). cbn in Z. destruct Z as (B0 & B & _ & In_). rewrite Cu in B0. assert (B0' : u_own (m_up m c) <> None) by (destruct (u_own (m_up m c)); [discriminate|destruct B0; reflexivity]).
    pose proof (kept_for _ _ _ _ S (or_introl F0)) as Nw. pose proof (busy_used _ _ P (or_introl F0)) as U. pose proof (busy_unlisted _ _ P (or_introl F0)) as NK. destruct (unlisted _ _ NK) as (Q1 & Q2).
    assert (Q : PoolOk (after K m k c y (m_pool m))) by (apply pool_quiet; auto; [apply (po_one _ P)|apply (po_set _ P)|congruence]).
    assert (Re : Rest (after K m k c y (m_pool m)) c) by (unfold Rest; rewrite up_here; repeat split; auto using used_more, own_up; exact (busy_here _ _ P B0')).
    destruct G as [|V|V]; [exact Q| |exact (pool_sess _ _ _ Q NK Re V)].
    pose proof (pool_line _ (thr k) _ Q NK Re V) as Q'. rewrite up_here, (for_same _ _ _ Nw) in Q'. exact Q'.
  - (* closed *) destruct (leave_places c (m_pool m)) as (Q1 & Q2). apply pool_quiet; auto; cbn.
    + exact (kept_for _ _ _ _ S (or_intror B)).
    + intros t. apply lacks_one, (po_one _ P).
    + intros j. apply NoDup_filter, (po_set _ P).
    + intros d D. now rewrite put_off.
    + intros j _ X. destruct (X B).
  - (* octets for nobody *) destruct (leave_places c (m_pool m)) as (Q1 & Q2). apply pool_quiet; auto; cbn.
    + exact (kept_for _ _ _ _ S (or_intror B)).
    + intros t. apply lacks_one, (po_one _ P).
    + intros j. apply NoDup_filter, (po_set _ P).
    + intros d D. now rewrite put_off.
    + intros j _ V. destruct (V B).
  - (* a response *) apply mine_own in O. assert (O' : u_own (m_up m c) <> None) by congruence. pose proof (busy_unlisted _ _ P (or_intror O')) as NK. destruct (unlisted _ _ NK) as (Q1 & Q2).
    assert (F : free (u_back (m_up m c)) = false) by (destruct (ln_busy _ _ (Ln c)) as (F & _); [cbn; rewrite O; discriminate|exact F]).
    pose proof (kept_for _ _ _ _ S (or_introl F)) as Nw. pose proof (busy_used _ _ P (or_intror O')) as U. destruct M as [_|_]; apply pool_quiet; auto; cbn; try apply (po_one _ P); try apply (po_set _ P).
    + intros G. destruct (G (busy_here _ _ P O')).
    + intros j E _. symmetry. exact (po_own _ P _ _ _ _ E O).
    + intros d D. now rewrite put_off.
    + intros G. destruct (G (busy_here _ _ P O')).
    + intros j E _. rewrite put_at in E. congruence.
  - (* nothing for the pool *) destruct PL as [X1 X2 X3 X4]. apply (pool_near m); [exact P|reflexivity|]. intros d. destruct (Nat.eq_dec d c) as [->|D]; [|left; exact (up_there _ _ _ _ _ _ D)]. rewrite up_here.
    destruct (used (m_up m c)) eqn:U.
    + right. assert (Nw : news K (m_up m c) y = []).
      { apply (kept_for _ _ _ _ S). destruct (mine (m_up m c) k) as [a|] eqn:O; [left|right; exact (X1 eq_refl)]. apply mine_own in O. apply (ln_busy _ _ (Ln c)). cbn. rewrite O. discriminate. }
      split; [exact U|]. split; [exact (for_same _ _ _ Nw)|]. split.
      * intros O. assert (O' : mine (m_up m c) k = None) by (unfold mine; now rewrite O). split; [exact (own_up _ _ _ (X1 O'))|]. split; [exact X2|]. intros Fr. split; [exact (X3 Fr)|]. exact (proj1 (step_rest _ _ S O' (X1 O'))).
      * intros j a E. cbn in E. destruct (p_bcur (h_p y)) eqn:B; [|discriminate E]. injection E as <- <-. destruct (mine (m_up m c) k) as [a'|] eqn:O; [exists a'; exact (mine_own _ _ _ O)|]. discriminate (X1 eq_refl).
    + left. destruct (St eq_refl) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8). destruct (po_off _ P _ U) as (E & _).
      unfold up_of. rewrite (kept_for _ _ _ _ S (or_intror Y1)), Y1, Y2, Y3, Y4, Y5, Y6, Y7, Y8, E. reflexivity.
Qed.
Lemma lined_go u b' r : Lined u -> bstep (u_back u) (EDetach r) b' -> free b' = false -> Lined (let_go u b').
Proof.
  intros [A B C D E] S F. destruct (back_keeps _ _ _ S (fun x => x)) as (Lg & (_ & Cu) & _). split; cbn in *; rewrite ?Lg; auto; [rewrite Cu; tauto|].
  intros i [I|(_ & I)]; [apply E; auto|congruence].
Qed.
Theorem whole_step m m' : Mstep m m' -> Whole m -> Whole m'.
Proof.
  intros S W. destruct S as [k c y L A S T _|k c a s sv r b' O _ _ _ _ _ _ B F|t l c b r E].
  - split; [|exact (pool_turn _ _ _ _ _ W A S T)]. intros d. destruct (Nat.eq_dec d c) as [->|D]; [rewrite up_here; exact (lined_step _ _ _ _ A (proj1 W c) S)|rewrite (up_there _ _ _ _ _ _ D); apply W].
  - destruct W as (Ln & P). assert (O' : u_own (m_up m c) <> None) by congruence. split.
    + intros d. cbn. unfold put. destruct (Nat.eqb_spec d c) as [->|]; [exact (lined_go _ _ _ (Ln c) B F)|apply Ln].
    + destruct (unlisted _ _ (busy_unlisted _ _ P (or_intror O'))) as (Q1 & Q2). apply (pool_off m _ c P); cbn [m_up m_pool]; rewrite ?put_at; auto; try apply (po_one _ P); try apply (po_set _ P); try apply (po_first _ P); try exact (busy_used _ _ P (or_intror O')).
      * intros d D. rewrite put_off; auto.
      * intros j i a0 _ X. discriminate X.
  - destruct W as (Ln & P). split; [exact Ln|]. destruct P as [P1 P2 P3 P4 P5 P6 P7 P8 P9].
    assert (I : forall s x, In x (put t (l ++ r ++ [(c, b)]) (l_line (m_pool m)) s) -> In x (l_line (m_pool m) s)).
    { intros s x. unfold put. destruct (Nat.eqb_spec s t) as [->|]; [|auto]. rewrite E, !in_app_iff. cbn. tauto. }
    split; cbn [m_up m_pool l_line l_sess l_priv l_gone]; auto.
    + intros s d b0 J. exact (P2 s d b0 (I _ _ J)).
    + intros s. unfold put. destruct (Nat.eqb_spec s t) as [->|]; [|auto]. specialize (P4 t). rewrite E in P4. revert P4. apply Permutation_NoDup. rewrite !map_app. cbn. apply Permutation_app_head, Permutation_cons_append.
    + intros s s' d b1 b2 J1 J2. exact (P5 _ _ _ _ _ (I _ _ J1) (I _ _ J2)).
Qed.
Theorem whole_run m : Mrun m -> Whole m.
Proof.
  induction 1 as [m (B & ->)|m m' _ IH S]; [|exact (whole_step _ _ S IH)]. split.
  - intros c. split; cbn; try discriminate; try tauto. intros i [I|(I & _)]; [inversion I|discriminate I].
  - split; cbn; try contradiction; try discriminate; auto; try (intros; constructor). intros c [|i] k; discriminate.
Qed.

(** ** What this gives *)
(** Between two requests on a connection. *)
Theorem line_all m c i k n : Mrun m -> nth_error (u_for (m_up m c)) (S i) = Some (k, n) -> Done (rec_of_up (m_up m c)) i.
Proof.
  intros R E. apply (ln_done _ _ (proj1 (whole_run _ R) c)). left. cbn. rewrite length_map. apply nth_error_Some. congruence.
Qed.
Theorem pool_all m : Mrun m -> PoolOk m. Proof. intros R. exact (proj2 (whole_run _ R)). Qed.
Theorem first_new m c i k : Mrun m -> nth_error (u_for (m_up m c)) i = Some (k, 0) -> i = 0.
Proof. intros R. exact (po_first _ (pool_all _ R) c i k). Qed.
(** What a step adds to a connection: one request at most. *)
Theorem bound_to m m' c k : Mrun m -> Mstep m m' -> l_priv (m_pool m) c = Some k ->
  exists l, u_for (m_up m' c) = u_for (m_up m c) ++ l /\ Forall (fun x => fst x = k) l.
Proof.
  intros R S V. pose proof (pool_all _ R) as P. destruct S as [j d y L A S T _|j d a s sv r b' O _ _ _ _ _ _ B F|t l d b r E]; [|exists []; rewrite app_nil_r; split; [|constructor]..].
  - destruct (Nat.eq_dec c d) as [->|D]; [|exists []; rewrite app_nil_r, (up_there _ _ _ _ _ _ D); split; [reflexivity|constructor]].
    rewrite up_here. cbn. eexists. split; [reflexivity|]. destruct (news K (m_up m d) y) as [|n l] eqn:Nw; [constructor|]. enough (j = k) as -> by (apply Forall_map, Forall_forall; reflexivity).
    destruct (p_bcur (h_p y)) as [a|] eqn:By; [|rewrite (kept_for _ _ _ _ S (or_intror By)) in Nw; discriminate Nw].
    pose proof (pool_turn _ _ _ _ _ (whole_run _ R) A S T) as P'. destruct T as [a' s N B H M|L0 F0 F1 G|w U F0 F1 B W|U F B X|a' s r why L0 O R0 R1 H Rs M|PL St].
    + destruct M as [M|_ I|l0 b r0 _ _ El _ _|t b _ _ _ _ I].
      * rewrite (proj2 (po_off _ P _ M)) in V. discriminate V.
      * rewrite (proj2 (po_sess _ P _ _ I)) in V. congruence.
      * assert (I : In (d, b) (l_line (m_pool m) (thr j))) by (rewrite El; apply in_elt). rewrite (proj2 (proj2 (po_line _ P _ _ _ I))) in V. discriminate V.
      * rewrite (proj2 (proj2 (po_line _ P _ _ _ I))) in V. discriminate V.
    + rewrite (kept_for _ _ _ _ S (or_introl F0)) in Nw. discriminate Nw.
    + congruence.
    + congruence.
    + exact (po_own _ P _ _ _ _ V (mine_own _ _ _ O)).
    + apply (po_own _ P' d k j a); [exact V|]. rewrite up_here. cbn. now rewrite By.
  - cbn. unfold put. destruct (Nat.eqb_spec c d) as [->|]; reflexivity.
  - reflexivity.
Qed.
End POOL.
