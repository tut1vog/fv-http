(** * DELTA-O97 (file HapFlowFacts): what holds of a response under way

    What the executions of [HapFlow] keep, for each connection from which a
    response is being read and each client to which one is being written.

    - [RdOk]: nothing of this response is on the record of the pool yet; its
      head is what [opens] gives for the octets that came; not more content was
      read than came; as long as the connection belongs to a stream, this is
      the response to the last request that was sent on it;
    - [WrOk]: the response belongs to the request that is next to be answered
      at this client, and this request was sent on this connection
      ([Settled]: it is not sent again on another one); the head is that of the
      octets where the response stands; what was written is a front of what can
      be made of the octets that were read;
    - [Now] and [Past]: it is the one that is being read, or one that was read
      whole and is on the record.  So a connection can go on to another request
      while a slow client still gets the rest of this response.

    Results: [flow_step], [flow_ok]: [FlowOk] holds in every execution.  The
    lemmas before them say what one step of the pool does to one client and one
    connection ([busy_owned], [step_final], [step_put], [settled_step]).

    Nothing is assumed of the server, and nothing here says that what HAProxy
    writes is a right response.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HapHtx HapEmit HapBack.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMHaproxy Require Import HapProxy HapFacts HapPool HapPoolLine HapPoolFacts HapPart HapFlow.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Ltac flat := cbn [h_c h_p h_log p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out g_for g_put g_whole g_rd g_wr b_ph b_cur b_buf b_err b_put b_sent b_lost b_log more_back with_heap open_stream so_req so_int so_resp so_lab so_fin so_no] in *.

Lemma app_self {T : Type} (l x : list T) : l ++ x = l -> x = [].
Proof. intros E. apply (app_inv_head l). now rewrite app_nil_r. Qed.
Lemma msg_some code why fs b : msg_text code why fs b <> []. Proof. unfold msg_text. discriminate. Qed.

(** ** One step of one client and one connection *)
Section ONE.
Context {K : Type} {Sg : istages K} {kf : K -> N} {cap : nat}.
Local Abbreviation Hstep := (hstep K Sg kf cap).
(** The stream to which the client connection points, in a step that writes
    nothing to the client. *)
Record Alike (s s' : stream) : Prop := mkAlike { al_no : so_no s' = so_no s; al_int : so_int s' = so_int s; al_resp : so_resp s' = so_resp s; al_fin : so_fin s' = so_fin s }.
Lemma alike_refl s : Alike s s. Proof. split; reflexivity. Qed.
Local Hint Resolve alike_refl : core.
Lemma step_hold (x y : st K) a s : Hstep x y -> p_fcur (h_p x) = Some a -> p_heap (h_p x) a = Some s -> p_out (h_p y) = p_out (h_p x) -> p_fsent (h_p x) = false ->
  (p_bcur (h_p x) = Some a -> g_rd (h_log y) = g_rd (h_log x) \/ p_res (h_p x) = true) ->
  p_fsent (h_p y) = false /\ ((p_fcur (h_p y) = Some a /\ exists s', p_heap (h_p y) a = Some s' /\ Alike s s') \/ (p_fcur (h_p y) = None /\ p_fend (h_p y) = true)).
Proof.
  intros S C H O Se R. destruct S; flat; try congruence; try (split; [first [assumption|reflexivity]|]; left; split; [assumption|]; exists s; split; [assumption|apply alike_refl]); try (apply app_self in O; unfold text100, final_text in O; first [destruct (msg_some _ _ _ _ O)|contradiction]).
  - split; [assumption|]. left. split; [assumption|]. destruct (Nat.eq_dec a a0) as [->|N]; [rewrite upd_at; eexists; split; [reflexivity|]; split; flat; congruence|rewrite upd_off by exact N; eauto].
  - split; [assumption|]. left. split; [assumption|]. destruct (Nat.eq_dec a a0) as [->|N]; [|rewrite upd_off by exact N; eauto]. destruct (R eq_refl) as [X|X]; [apply app_self in X; discriminate X|discriminate X].
  - split; [assumption|]. left. split; [assumption|]. destruct (Nat.eq_dec a a0) as [->|N]; [|rewrite upd_off by exact N; eauto]. destruct (R eq_refl) as [X|X]; [apply app_self in X; discriminate X|discriminate X].
  - auto.
  - split; [assumption|]. left. split; [assumption|]. rewrite upd_off by congruence. eauto.
Qed.
(** A client connection that has ended. *)
Lemma step_ended (x y : st K) : Hstep x y -> p_fcur (h_p x) = None -> p_fend (h_p x) = true -> p_fsent (h_p y) = p_fsent (h_p x) /\ p_fcur (h_p y) = None /\ p_fend (h_p y) = true /\ p_out (h_p y) = p_out (h_p x) /\ g_wr (h_log y) = g_wr (h_log x).
Proof. intros S C E. destruct S; flat; auto; congruence. Qed.
(** A connection that is not free, in a step that reads no message there. *)
Lemma step_read (x y : st K) : Hstep x y -> free (p_back (h_p x)) = false -> p_res (h_p x) = false -> g_rd (h_log y) = g_rd (h_log x) ->
  free (p_back (h_p y)) = false /\ p_res (h_p y) = false /\ p_pos (h_p y) = p_pos (h_p x) /\ g_for (h_log y) = g_for (h_log x) /\ (p_bcur (h_p y) = p_bcur (h_p x) \/ p_bcur (h_p y) = None) /\
  (put_now (p_back (h_p x)) <> [] -> p_bcur (h_p y) <> None -> put_now (p_back (h_p y)) <> []).
Proof.
  intros S F Re R. destruct S; flat; auto 8; try (apply app_self in R; discriminate R).
  - repeat split; auto. intros P _. unfold put_now, more_back in *. flat. destruct (b_cur (p_back p)); exact P.
  - exfalso. inversion H1 as [b ph0 h0 P Cu Er| | | | | | | |]; subst. unfold free in F. rewrite P in F. discriminate F.
  - destruct (back_keeps _ _ _ H H0) as (_ & _ & Fr). split; [|split; [exact Re|split; [reflexivity|split; [reflexivity|split; [destruct v; auto|]]]]].
    + destruct (free b') eqn:Fb; [|reflexivity]. destruct (Fr eq_refl) as [X|(r & -> & _ & D & _)]; [congruence|]. destruct H1 as (H1 & _). rewrite (H1 D) in Re. discriminate Re.
    + intros P B. unfold put_now in *. inversion H; subst; flat; auto; try (destruct (H0 Logic.I)); try (destruct (B eq_refl)).
      match goal with C : b_cur bk = Some _ |- _ => rewrite C in P end. intros Z. apply app_eq_nil in Z. tauto.
Qed.
(** The step that reads a final response. *)
Lemma step_final (x y : st K) a i p : Hstep x y -> p_bcur (h_p x) = Some a -> g_rd (h_log y) = g_rd (h_log x) ++ [RdEv i true p] ->
  exists s s', p_heap (h_p x) a = Some s /\ p_heap (h_p y) = upd (p_heap (h_p x)) a (Some s') /\ so_no s' = so_no s /\ so_int s' = so_int s /\ so_fin s' = Some (length (g_rd (h_log x))) /\
  p_wait (h_p y) = p_wait (h_p x) /\ p_fcur (h_p y) = p_fcur (h_p x) /\ p_bcur (h_p y) = Some a /\ p_fsent (h_p y) = p_fsent (h_p x) /\ p_fend (h_p y) = p_fend (h_p x) /\ p_keep (h_p y) = p_keep (h_p x) /\ p_back (h_p y) = p_back (h_p x) /\
  p_in (h_p y) = p_in (h_p x) /\ p_got (h_p y) = p_got (h_p x) /\ p_out (h_p y) = p_out (h_p x) /\ g_for (h_log y) = g_for (h_log x) /\ p_res (h_p y) = true /\ g_wr (h_log y) = g_wr (h_log x).
Proof.
  intros S B E. destruct S; flat; try (symmetry in E; apply app_self in E; discriminate E).
  - injection B as ->. exists s. eexists. split; [assumption|]. split; [reflexivity|]. flat. repeat split.
  - apply app_inj_tail in E as (_ & E). discriminate E.
Qed.
(** The step that writes the response of a stream. *)
Lemma step_put (x y : st K) n p j : Hstep x y -> g_wr (h_log y) = g_wr (h_log x) ++ [WrEv n true p (Some j)] ->
  exists a s r why, p_fcur (h_p x) = Some a /\ p_heap (h_p x) a = Some s /\ so_resp s = Some (r, why) /\ so_fin s = Some j /\ out_ok r /\ p_out (h_p y) = p_out (h_p x) ++ final_text (p_keep (h_p x)) why r /\ g_rd (h_log y) = g_rd (h_log x) /\ h_c y = h_c x.
Proof.
  intros S E. destruct S; flat; try (symmetry in E; apply app_self in E; discriminate E).
  - apply app_inj_tail in E as (_ & E). discriminate E.
  - apply app_inj_tail in E as (_ & E). injection E as _ _ E. exists a, s, r, why. auto 9.
  - apply app_inj_tail in E as (_ & E). discriminate E.
Qed.
Lemma step_fin (x y : st K) a s' j : Hstep x y -> p_heap (h_p y) a = Some s' -> so_fin s' = Some j -> (p_bcur (h_p y) = Some a /\ p_res (h_p y) = true) \/ exists s, p_heap (h_p x) a = Some s /\ so_fin s = Some j.
Proof.
  intros S H F. destruct S; flat; try (right; exists s'; auto; fail);
    (destruct (Nat.eq_dec a a0) as [->|N]; [rewrite upd_at in H; try discriminate H; injection H as <-; flat; first [discriminate F|right; exists s; auto; fail|auto]|rewrite upd_off in H by exact N; right; exists s'; auto]).
Qed.
Lemma step_res (x y : st K) a : Hstep x y -> free (p_back (h_p x)) = false -> p_bcur (h_p y) = Some a -> p_res (h_p x) = true -> p_res (h_p y) = true.
Proof.
  intros S F B R. destruct S; flat; auto. inversion H1 as [b ph0 h0 P Cu Er| | | | | | | |]; subst. unfold free in F. rewrite P in F. discriminate F.
Qed.
End ONE.

(** ** All of them *)
Section ALL.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat) (thr : nat -> nat) (tries : nat).
Local Abbreviation Hstep := (hstep K Sg kf cap).
Local Abbreviation Mstep := (mstep K Sg kf cap thr tries).
Local Abbreviation Mrun := (mrun K Sg kf cap thr tries).
Local Abbreviation as_one := (as_one K).
Local Abbreviation after := (after K).
Implicit Types (m : mst K).
Lemma busy_owned m c k a : Mrun m -> u_own (m_up m c) = Some (k, a) -> free (u_back (m_up m c)) = false.
Proof. intros R O. destruct (ln_busy _ _ (proj1 (whole_run _ _ _ _ _ _ _ R) c)) as (F & _); [cbn; rewrite O; discriminate|exact F]. Qed.
(** One connection has the stream, and it is the one where its request was
    sent. *)
Lemma owned_src m c k a s : Mrun m -> u_own (m_up m c) = Some (k, a) -> cs_heap (m_cl m k) a = Some s -> m_src m k (so_no s) = c /\ nth_error (u_for (m_up m c)) (pred (length (u_for (m_up m c)))) = Some (k, so_no s) /\ (put_now (u_back (m_up m c)) = [] -> so_fin s = None /\ so_lab s = []).
Proof. intros R O H. destruct (gd_own _ _ (good_run _ _ _ _ _ _ _ R) _ _ _ O) as (s1 & H1 & A & B & C). rewrite H in H1. injection H1 as <-. split; [exact A|]. split; [exact B|]. intros Z. destruct (C Z) as (X & Y & _). auto. Qed.
Theorem fin_res m : Mrun m -> forall c k a s j, u_own (m_up m c) = Some (k, a) -> cs_heap (m_cl m k) a = Some s -> so_fin s = Some j -> u_res (m_up m c) = true.
Proof.
  induction 1 as [m (B & ->)|m m' R IH S]; [discriminate|]. intros c k a s j O H F. pose proof (MRS _ _ _ _ _ _ _ _ R S) as R'. pose proof (good_run _ _ _ _ _ _ _ R) as G.
  destruct S as [i d y L A S T Hl|i d b t sv r b' Od Wt Cu Hb Cs Pu Tr B Fr|t l d b r E]; [| |exact (IH _ _ _ _ _ O H F)].
  - destruct (Nat.eq_dec k i) as [->|N].
    + pose proof H as H1. rewrite cl_here in H1. destruct (step_fin _ _ _ _ _ S H1 F) as [(B1 & Re)|(s0 & H0 & F0)].
      * assert (Od : u_own (m_up (after m i d y L) d) = Some (i, a)) by (rewrite up_here; cbn; now rewrite B1). destruct (owned_src _ _ _ _ _ R' O H) as (X & _), (owned_src _ _ _ _ _ R' Od H) as (Y & _). rewrite <- X, Y, up_here. exact Re.
      * cbn in H0. destruct (Nat.eq_dec c d) as [->|D]; [|rewrite (up_there _ _ _ _ _ _ _ D) in *; exact (IH _ _ _ _ _ O H0 F0)].
        rewrite up_here in *. cbn in O. destruct (p_bcur (h_p y)) as [a1|] eqn:B1; [|discriminate O]. injection O as ->. destruct (step_own _ _ _ S B1) as [(X & _ & _)|(X & _)]; cbn in X.
        -- apply mine_own in X. apply (step_res _ _ _ S (busy_owned _ _ _ _ R X) B1). exact (IH _ _ _ _ _ X H0 F0).
        -- destruct (proj2 (gd_wait _ _ G _ _ X) _ H0) as (Z & _). congruence.
    + destruct (Nat.eq_dec c d) as [->|D]; [rewrite up_here in O; cbn in O; destruct (p_bcur (h_p y)); [injection O as X _; congruence|discriminate O]|]. rewrite (up_there _ _ _ _ _ _ _ D) in *. cbn [after m_cl] in H. rewrite put_off in H by exact N. exact (IH _ _ _ _ _ O H F).
  - cbn [m_up m_cl] in *. destruct (Nat.eq_dec c d) as [->|D]; [rewrite put_at in O; discriminate O|]. rewrite (put_off _ _ _ _ D) in *. destruct (Nat.eq_dec k i) as [->|N]; [|rewrite put_off in H by exact N; exact (IH _ _ _ _ _ O H F)].
    rewrite put_at in H. cbn in H. destruct (Nat.eq_dec a b) as [->|N]; [rewrite upd_at in H; injection H as <-; exact (IH _ _ _ _ _ O Hb F)|rewrite upd_off in H by exact N; exact (IH _ _ _ _ _ O H F)].
Qed.

(** ** A request whose answer has begun *)
(** Request [n] of client [k] was sent on [c], and is not sent again: its
    stream does not wait for a server, and has no other connection. *)
Definition Settled (m : mst K) (k n c : nat) : Prop := (n < cs_got (m_cl m k) /\ m_src m k n = c) /\ forall a s, cs_heap (m_cl m k) a = Some s -> so_no s = n -> cs_wait (m_cl m k) <> Some a /\ forall d, u_own (m_up m d) = Some (k, a) -> d = c.
Lemma settled_step m m' k n c : Mrun m -> Mstep m m' -> Settled m k n c -> (forall a s, u_own (m_up m c) = Some (k, a) -> cs_heap (m_cl m k) a = Some s -> so_no s = n -> put_now (u_back (m_up m c)) <> []) -> Settled m' k n c.
Proof.
  intros R S ((Lt & Sr) & Q) P. pose proof (good_run _ _ _ _ _ _ _ R) as G. destruct S as [i d y L A S T Hl|i d b t sv r b' Od Wt Cu Hb Cs Pu Tr B Fr|t l d b r E]; [| |exact (conj (conj Lt Sr) Q)].
  - destruct (Nat.eq_dec k i) as [->|N].
    + pose proof (step_got _ _ S) as Le. cbn in Le. split; [split; [rewrite cl_here; cbn; lia|destruct (src_here _ _ _ _ m i d y L G S n) as [X|(_ & b & s & W & H & E & _)]; [congruence|destruct (Q b s H E) as (X & _); congruence]]|]. intros a s' H E. pose proof H as H1. rewrite cl_here in H1. destruct (step_heap _ _ _ _ S H1) as [(s & H0 & No & _)|(_ & _ & No & _)]; cbn in *; [|lia]. destruct (Q a s H0 ltac:(congruence)) as (Q1 & Q2). split.
      * rewrite put_at. cbn. intros W. destruct (step_wait _ _ _ S W) as [X|(X & _)]; cbn in X; congruence.
      * intros d1 O. cbn [after HapPool.after m_up] in O. destruct (Nat.eq_dec d1 d) as [->|D]; [rewrite put_at in O|rewrite (put_off _ _ _ _ D) in O; exact (Q2 d1 O)]. cbn in O. destruct (p_bcur (h_p y)) as [a1|] eqn:B1; [|discriminate O]. injection O as ->. destruct (step_own _ _ _ S B1) as [(X & _)|(X & _)]; cbn in X; [exact (Q2 _ (mine_own _ _ _ X))|congruence].
    + unfold Settled. cbn. rewrite put_off by exact N. split; [split; [exact Lt|first [exact Sr|unfold src_of; destruct (news K (m_up m d) y); [exact Sr|unfold set2; rewrite put_off by exact N; exact Sr]]]|]. intros a s H E. destruct (Q a s H E) as (Q1 & Q2). split; [exact Q1|]. intros d1 O. cbn [after HapPool.after m_up] in O. destruct (Nat.eq_dec d1 d) as [->|D]; [rewrite put_at in O|rewrite (put_off _ _ _ _ D) in O; exact (Q2 d1 O)]. cbn in O. destruct (p_bcur (h_p y)); [injection O as X _; congruence|discriminate O].
  - destruct (Nat.eq_dec k i) as [->|N].
    + unfold Settled. cbn. rewrite put_at. cbn. split; [exact (conj Lt Sr)|]. intros a s H E.
      assert (H0 : exists s0, cs_heap (m_cl m i) a = Some s0 /\ so_no s0 = n) by (unfold upd in H; destruct (Nat.eqb_spec a b) as [->|]; [injection H as <-; eauto|eauto]). destruct H0 as (s0 & H0 & E0). destruct (Q a s0 H0 E0) as (Q1 & Q2). split.
      * intros [= <-]. pose proof (Q2 _ Od) as ->. apply (P _ _ Od H0 E0). unfold put_now. now rewrite Cs.
      * intros d1 O. cbn [m_up] in O. destruct (Nat.eq_dec d1 d) as [->|D]; [rewrite put_at in O; discriminate O|rewrite (put_off _ _ _ _ D) in O; exact (Q2 d1 O)].
    + unfold Settled. cbn. rewrite put_off by exact N. split; [split; [exact Lt|first [exact Sr|unfold src_of; destruct (news K (m_up m d) y); [exact Sr|unfold set2; rewrite put_off by exact N; exact Sr]]]|]. intros a s H E. destruct (Q a s H E) as (Q1 & Q2). split; [exact Q1|]. intros d1 O. cbn [m_up] in O. destruct (Nat.eq_dec d1 d) as [->|D]; [rewrite put_at in O; discriminate O|rewrite (put_off _ _ _ _ D) in O; exact (Q2 d1 O)].
Qed.
Lemma settled_src m k a s c : Mrun m -> cs_heap (m_cl m k) a = Some s -> m_src m k (so_no s) = c -> cs_wait (m_cl m k) <> Some a -> (forall d, u_own (m_up m d) = Some (k, a) -> d = c) -> Settled m k (so_no s) c.
Proof.
  intros R H Sr W O. pose proof (good_run _ _ _ _ _ _ _ R) as G. split; [exact (conj (gd_no _ _ G _ _ _ H) Sr)|]. intros b t Hb E. assert (b = a) as -> by (exact (gd_one _ _ G k _ _ _ _ Hb H E)). auto.
Qed.
Lemma settled_own m c k a s : Mrun m -> u_own (m_up m c) = Some (k, a) -> cs_heap (m_cl m k) a = Some s -> Settled m k (so_no s) c.
Proof.
  intros R O H. pose proof (good_run _ _ _ _ _ _ _ R) as G. apply (settled_src m k a s c R H (proj1 (owned_src _ _ _ _ _ R O H))).
  - intros W. exact (proj1 (gd_wait _ _ G _ _ W) _ O).
  - intros d Od. destruct (owned_src _ _ _ _ _ R Od H) as (X & _), (owned_src _ _ _ _ _ R O H) as (Y & _). congruence.
Qed.

(** ** A response that is being read *)
Lemma came_more m m' c at_ : More (u_in (m_up m c)) (u_in (m_up m' c)) -> came K m c at_ <> [] -> exists z, came K m' c at_ = came K m c at_ ++ z.
Proof.
  intros (z & E) N. exists z. unfold came in *. rewrite E. apply skipn_less. destruct (Nat.le_gt_cases at_ (length (u_in (m_up m c)))) as [L|L]; [exact L|]. destruct N. apply skipn_all2. lia.
Qed.
Lemma opens_some q x h : opens q x = Some h -> x <> []. Proof. intros E ->. discriminate E. Qed.
Record RdOk (m : mst K) (c : nat) (r : reading) : Prop := mkRdOk {
  ro_open : exists q, opens q (came K m c (u_pos (m_up m c))) = Some (r_head r);
  ro_len : r_k r <= length (content (r_head r) (came K m c (u_pos (m_up m c)))) /\ in_bound (r_head r) (r_k r);
  ro_for : nth_error (u_for (m_up m c)) (pred (length (u_for (m_up m c)))) = Some (r_cl r, r_no r);
  ro_res : u_res (m_up m c) = false;
  ro_free : free (u_back (m_up m c)) = false;
  ro_own : forall k a, u_own (m_up m c) = Some (k, a) -> k = r_cl r /\ put_now (u_back (m_up m c)) <> [] /\ exists s, cs_heap (m_cl m k) a = Some s /\ so_no s = r_no r;
  ro_set : Settled m (r_cl r) (r_no r) c }.
(** What a step that reads no message there does to such a connection. *)
Lemma read_up m m' c r : Mrun m -> Mstep m m' -> u_rd (m_up m' c) = u_rd (m_up m c) -> RdOk m c r ->
  free (u_back (m_up m' c)) = false /\ u_res (m_up m' c) = false /\ u_pos (m_up m' c) = u_pos (m_up m c) /\ u_for (m_up m' c) = u_for (m_up m c) /\ (u_own (m_up m' c) = u_own (m_up m c) \/ u_own (m_up m' c) = None) /\
  (u_own (m_up m' c) <> None -> put_now (u_back (m_up m' c)) <> []).
Proof.
  intros R S E [_ _ _ Re Fr Ow _]. destruct S as [i d y L A S T Hl|i d b t sv r0 b' Od Wt Cu Hb Cs Pu Tr B F0|t l d b r0 E0].
  - destruct (Nat.eq_dec c d) as [->|D].
    2: { rewrite (up_there _ _ _ _ _ _ _ D). repeat split; auto. intros O. destruct (u_own (m_up m c)) as [(k, a)|] eqn:Q; [|contradiction]. exact (proj1 (proj2 (Ow _ _ eq_refl))). }
    rewrite up_here in *. destruct (step_read _ _ S Fr Re E) as (S1 & S2 & S3 & S4 & S5 & S6). cbn in S3, S4, S5, S6. split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [apply for_same; exact (kept_for _ _ _ _ _ _ _ _ S (or_introl Fr))|].
    cbn [up_of u_own u_back]. destruct (p_bcur (h_p y)) as [a|] eqn:B; [|split; [auto|intros X; destruct (X eq_refl)]]. destruct S5 as [S5|S5]; [|discriminate S5]. symmetry in S5. apply mine_own in S5. split; [left; rewrite S5; reflexivity|]. intros _. apply S6; [exact (proj1 (proj2 (Ow _ _ S5)))|discriminate].
  - cbn in E |- *. unfold put in *. destruct (Nat.eqb_spec c d) as [->|D].
    + destruct (proj1 (proj2 (Ow _ _ Od))). unfold put_now. now rewrite Cs.
    + repeat split; auto. intros O. destruct (u_own (m_up m c)) as [(k, a)|] eqn:Q; [|contradiction]. exact (proj1 (proj2 (Ow _ _ eq_refl))).
  - cbn in *. repeat split; auto. intros O. destruct (u_own (m_up m c)) as [(k, a)|] eqn:Q; [|contradiction]. exact (proj1 (proj2 (Ow _ _ eq_refl))).
Qed.
Lemma in_more m m' c : Mstep m m' -> More (u_in (m_up m c)) (u_in (m_up m' c)).
Proof. intros S. exact (lo_in _ _ (proj1 (m_onward _ _ _ _ _ _ _ _ S) c)). Qed.
Lemma rd_step m m' c r : Mrun m -> Mstep m m' -> u_rd (m_up m' c) = u_rd (m_up m c) -> RdOk m c r -> RdOk m' c r.
Proof.
  intros R S E X. destruct (read_up _ _ _ _ R S E X) as (S1 & S2 & S3 & S4 & S5 & S6). destruct X as [(q & Op) (L1 & L2) Fo Re Fr Ow Se]. pose proof (MRS _ _ _ _ _ _ _ _ R S) as R'.
  destruct (came_more _ _ c (u_pos (m_up m c)) (in_more _ _ c S) (opens_some _ _ _ Op)) as (z & Z). destruct (opens_more _ _ _ z Op) as (Op' & _ & Ct). split; rewrite ?S3, ?S4, ?Z; auto.
  - eauto.
  - rewrite Ct, length_app. split; [lia|exact L2].
  - intros k a O. destruct (gd_own _ _ (good_run _ _ _ _ _ _ _ R') _ _ _ O) as (s & H & _ & N & _). rewrite S4, Fo in N. injection N as <- N. split; [reflexivity|]. split; [apply S6; congruence|]. exists s. auto.
  - apply (settled_step _ _ _ _ _ R S Se). intros a s O _ _. exact (proj1 (proj2 (Ow _ _ O))).
Qed.

(** ** A response that is being written *)
(** It is the one that is being read on its connection, or one that was read
    there. *)
Definition Now (m : mst K) (o : option reading) (k : nat) (w : writing) : Prop :=
  exists r, o = Some r /\ w_rd w = length (u_rd (m_up m (w_on w))) /\ w_at w = u_pos (m_up m (w_on w)) /\ r_head r = w_head w /\ r_cl r = k /\ r_no r = w_no w.
Definition Past (m : mst K) (k : nat) (w : writing) : Prop :=
  exists e n, nth_error (u_rd (m_up m (w_on w))) (w_rd w) = Some e /\ rv_fin e = true /\ fst (rv_at e) = w_at w /\ nth_error (u_for (m_up m (w_on w))) (rv_no e) = Some (k, w_no w) /\
    oh_bound (w_head w) = BLen n /\ n <= length (content (w_head w) (came K m (w_on w) (w_at w))).
Definition all_of (m : mst K) (w : writing) : resp := whole (w_head w) (firstn (size_of (w_head w)) (content (w_head w) (came K m (w_on w) (w_at w)))).
Record WrOk (m : mst K) (o : option reading) (k : nat) (w : writing) : Prop := mkWrOk {
  wo_open : exists q, opens q (came K m (w_on w) (w_at w)) = Some (w_head w);
  wo_state : Now m o k w \/ Past m k w;
  wo_n : w_n w <= length (head_out (w_ka w) (w_head w)) + got K m o w;
  wo_ka : oh_bound (w_head w) = BEnd -> w_ka w = false;
  wo_may : may_write (w_head w);
  wo_sent : cs_sent (m_cl m k) = false;
  wo_end : cs_cur (m_cl m k) = None -> cs_end (m_cl m k) = true;
  wo_live : forall a, cs_cur (m_cl m k) = Some a -> exists s, cs_heap (m_cl m k) a = Some s /\ so_no s = w_no w /\ so_int s = [] /\ cs_keep (m_cl m k) = w_ka w /\ Settled m k (w_no w) (w_on w) /\
    (Past m k w -> so_fin s = Some (w_rd w) /\ so_resp s = Some (all_of m w, oh_why (w_head w))) }.
Lemma past_lt m k w : Past m k w -> w_rd w < length (u_rd (m_up m (w_on w))).
Proof. intros (e & n & E & _). apply nth_error_Some. congruence. Qed.
Lemma got_past m o k w : Past m k w -> got K m o w = size_of (w_head w).
Proof. intros P. apply past_lt in P. unfold got. destruct o; [|reflexivity]. destruct (Nat.eqb_spec (w_rd w) (length (u_rd (m_up m (w_on w))))); [lia|reflexivity]. Qed.
Lemma got_now m r w : w_rd w = length (u_rd (m_up m (w_on w))) -> got K m (Some r) w = r_k r.
Proof. intros E. unfold got. now rewrite E, Nat.eqb_refl. Qed.
Lemma past_step m m' k w : Mstep m m' -> Past m k w -> (exists q, opens q (came K m (w_on w) (w_at w)) = Some (w_head w)) -> Past m' k w /\ all_of m' w = all_of m w.
Proof.
  intros S (e & n & E1 & E2 & E3 & E4 & E5 & E6) (q & Op). destruct (m_onward _ _ _ _ _ _ _ _ S) as (U & _). specialize (U (w_on w)). destruct (came_more _ _ _ (w_at w) (lo_in _ _ U) (opens_some _ _ _ Op)) as (z & Z). destruct (opens_more _ _ _ z Op) as (_ & _ & Ct). split.
  - exists e, n. split; [exact (more_nth _ _ _ _ (lo_rd _ _ U) E1)|]. split; [exact E2|]. split; [exact E3|]. split; [exact (more_nth _ _ _ _ (lo_for _ _ U) E4)|]. split; [exact E5|]. rewrite Z, Ct, length_app. lia.
  - unfold all_of, size_of. rewrite Z, Ct, E5, front_less by exact E6. reflexivity.
Qed.
Lemma wr_step m m' o k w : Mrun m -> Mstep m m' -> (forall r, o = Some r -> RdOk m (w_on w) r /\ u_rd (m_up m' (w_on w)) = u_rd (m_up m (w_on w))) ->
  cs_out (m_cl m' k) = cs_out (m_cl m k) -> cs_keep (m_cl m' k) = cs_keep (m_cl m k) -> WrOk m o k w -> WrOk m' o k w.
Proof.
  intros R S Ro Ou Kp [(q & Op) St Le Ka My Se En Li]. pose proof (MRS _ _ _ _ _ _ _ _ R S) as R'. pose proof (good_run _ _ _ _ _ _ _ R) as G.
  destruct (came_more _ _ _ (w_at w) (in_more _ _ (w_on w) S) (opens_some _ _ _ Op)) as (z & Z). destruct (opens_more _ _ _ z Op) as (Op' & _ & Ct).
  assert (Pp : Past m k w -> Past m' k w /\ all_of m' w = all_of m w) by (intros P; apply (past_step _ _ _ _ S P); eauto).
  assert (St' : (Now m o k w /\ Now m' o k w /\ got K m' o w = got K m o w) \/ (Past m k w /\ Past m' k w /\ got K m' o w = got K m o w)).
  { destruct St as [N|P]; [left|right].
    - split; [exact N|]. destruct N as (r & -> & N1 & N2 & N3 & N4 & N5). destruct (Ro r eq_refl) as (Ok & E). destruct (read_up _ _ _ _ R S E Ok) as (_ & _ & S3 & _). split; [exists r; rewrite E, S3; auto 8|]. rewrite !got_now; congruence.
    - destruct (Pp P) as (P' & _). split; [exact P|]. split; [exact P'|]. now rewrite (got_past _ _ _ _ P), (got_past _ _ _ _ P'). }
  (* its connection, if it still has the stream *)
  assert (Ow : forall a s d, cs_cur (m_cl m k) = Some a -> cs_heap (m_cl m k) a = Some s -> u_own (m_up m d) = Some (k, a) -> d = w_on w /\ put_now (u_back (m_up m d)) <> [] /\ (u_rd (m_up m' d) = u_rd (m_up m d) \/ u_res (m_up m d) = true)).
  { intros a s d Cu H O. destruct (Li a Cu) as (s0 & H0 & No & _ & _ & (_ & Q) & Pa). rewrite H in H0. injection H0 as <-. destruct (Q a s H No) as (_ & Q2). pose proof (Q2 _ O) as ->. split; [reflexivity|]. destruct St as [(r & -> & _)|P].
    - destruct (Ro r eq_refl) as (Ok & E). split; [|auto]. exact (proj1 (proj2 (ro_own _ _ _ Ok _ _ O))).
    - destruct (Pa P) as (F & _). split; [|right; exact (fin_res _ R _ _ _ _ _ O H F)]. intros X. destruct (owned_src _ _ _ _ _ R O H) as (_ & _ & Y). destruct (Y X). congruence. }
  assert (Key : cs_sent (m_cl m' k) = false /\ ((exists a s s', cs_cur (m_cl m k) = Some a /\ cs_cur (m_cl m' k) = Some a /\ cs_heap (m_cl m k) a = Some s /\ cs_heap (m_cl m' k) a = Some s' /\ Alike s s') \/ (cs_cur (m_cl m' k) = None /\ cs_end (m_cl m' k) = true))).
  { destruct S as [i d y L A S T Hl|i d b t sv r0 b' Od Wt Cu Hb Cs Pu Tr B F0|t l d b r0 E0].
    - destruct (Nat.eq_dec k i) as [->|N].
      + rewrite cl_here in Ou |- *. cbn [cl_of cs_sent cs_cur cs_end cs_heap cs_out] in *. destruct (cs_cur (m_cl m i)) as [a|] eqn:Cu.
        * destruct (Li a eq_refl) as (s & H & _). assert (Q : p_bcur (h_p (as_one m i d)) = Some a -> g_rd (h_log y) = g_rd (h_log (as_one m i d)) \/ p_res (h_p (as_one m i d)) = true).
          { intros X. cbn in X. apply mine_own in X. destruct (Ow a s d eq_refl H X) as (_ & _ & [V|V]); [left|right; exact V]. rewrite up_here in V. exact V. }
          destruct (step_hold _ _ _ _ S Cu H Ou Se Q) as (S1 & [(S2 & s' & H' & Al)|S2]); split; auto. left. exists a, s, s'. auto.
        * destruct (step_ended _ _ S Cu (En eq_refl)) as (X1 & X2 & X3 & _). cbn in X1. split; [congruence|auto].
      + cbn [after m_cl]. rewrite put_off by exact N. split; [exact Se|]. destruct (cs_cur (m_cl m k)) as [a|] eqn:Cu; [left|right; auto]. destruct (Li a eq_refl) as (s & H & _). exists a, s, s. repeat split; auto.
    - destruct (Nat.eq_dec k i) as [->|N]; [exfalso; destruct (Ow _ _ _ Cu Hb Od) as (_ & X & _); apply X; unfold put_now; now rewrite Cs|]. cbn [m_cl]. rewrite put_off by exact N. split; [exact Se|]. destruct (cs_cur (m_cl m k)) as [a|] eqn:Cu'; [left|right; auto]. destruct (Li a eq_refl) as (s & H & _). exists a, s, s. repeat split; auto.
    - cbn [m_cl]. split; [exact Se|]. destruct (cs_cur (m_cl m k)) as [a|] eqn:Cu'; [left|right; auto]. destruct (Li a eq_refl) as (s & H & _). exists a, s, s. repeat split; auto. }
  destruct Key as (K1 & K2). split.
  - rewrite Z. eauto.
  - destruct St' as [(_ & X & _)|(_ & X & _)]; auto.
  - destruct St' as [(_ & _ & ->)|(_ & _ & ->)]; exact Le.
  - exact Ka.
  - exact My.
  - exact K1.
  - intros X. destruct K2 as [(a & s & s' & _ & Y & _)|(_ & Y)]; [congruence|exact Y].
  - intros a X. destruct K2 as [(a1 & s & s' & C1 & C2 & H & H' & [A1 A2 A3 A4])|(Y & _)]; [|congruence]. rewrite X in C2. injection C2 as <-. destruct (Li a C1) as (s0 & H0 & L1 & L2 & L3 & L4 & L5). rewrite H in H0. injection H0 as <-.
    exists s'. split; [exact H'|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split.
    + apply (settled_step _ _ _ _ _ R S L4). intros a1 s1 O1 H1 N1. assert (a1 = a) as -> by (apply (gd_one _ _ G k _ _ _ _ H1 H); congruence). exact (proj1 (proj2 (Ow _ _ _ C1 H O1))).
    + intros P'. destruct St' as [(_ & (r & _ & E & _) & _)|(P & _)]; [apply past_lt in P'; lia|]. destruct (L5 P) as (F1 & F2). destruct (Pp P) as (_ & ->). split; congruence.
Qed.

(** ** The two steps of the pool that end a reading and a writing *)
Lemma last_is m m' c k a i p : Mstep m m' -> u_own (m_up m c) = Some (k, a) -> Mrun m -> u_rd (m_up m' c) = u_rd (m_up m c) ++ [RdEv i true p] ->
  (forall d, d <> c -> m_up m' d = m_up m d) /\ (forall j, j <> k -> m_cl m' j = m_cl m j) /\
  (u_own (m_up m' c) = Some (k, a) /\ u_back (m_up m' c) = u_back (m_up m c) /\ u_for (m_up m' c) = u_for (m_up m c) /\ u_in (m_up m' c) = u_in (m_up m c) /\ u_res (m_up m' c) = true) /\
  (cs_cur (m_cl m' k) = cs_cur (m_cl m k) /\ cs_sent (m_cl m' k) = cs_sent (m_cl m k) /\ cs_end (m_cl m' k) = cs_end (m_cl m k) /\ cs_keep (m_cl m' k) = cs_keep (m_cl m k) /\ cs_out (m_cl m' k) = cs_out (m_cl m k)) /\
  exists s s', cs_heap (m_cl m k) a = Some s /\ cs_heap (m_cl m' k) = upd (cs_heap (m_cl m k)) a (Some s') /\ so_no s' = so_no s /\ so_int s' = so_int s /\ so_fin s' = Some (length (u_rd (m_up m c))).
Proof.
  intros S O R E. destruct S as [j d y L A S T Hl|j d b t sv r0 b' Od Wt Cu Hb Cs Pu Tr B F0|t l d b r0 E0].
  - destruct (Nat.eq_dec c d) as [->|D]; [|rewrite (up_there _ _ _ _ _ _ _ D) in E; symmetry in E; apply app_self in E; discriminate E]. pose proof (A _ _ O) as Ek. subst k. rewrite up_here in *. cbn [up_of u_rd] in E.
    assert (B : p_bcur (h_p (as_one m j d)) = Some a) by (cbn; unfold mine; now rewrite O, Nat.eqb_refl).
    destruct (step_final _ _ _ _ _ S B E) as (s & s' & H & H' & No & Nt & Fi & _ & Cu & Bc & Se & En & Ke & Bk & In_ & _ & Ou & _ & Re & _).
    split; [intros e D; exact (up_there _ _ _ _ _ _ _ D)|]. split; [intros e D; exact (put_off _ _ _ _ D)|]. split.
    { cbn. rewrite Bc, Bk, In_, Re. split; [reflexivity|]. split; [reflexivity|]. split; [|auto]. apply (for_same _ _ _ _). apply (kept_for _ _ _ _ _ _ _ _ S). left. exact (busy_owned _ _ _ _ R O). }
    rewrite cl_here. split; [cbn; auto|]. exists s, s'. auto.
  - cbn in E. unfold put in E. destruct (Nat.eqb_spec c d) as [->|]; symmetry in E; apply app_self in E; discriminate E.
  - symmetry in E. apply app_self in E. discriminate E.
Qed.
Lemma end_is m m' k n p j : Mstep m m' -> cs_wr (m_cl m' k) = cs_wr (m_cl m k) ++ [WrEv n true p (Some j)] ->
  (forall c, u_rd (m_up m' c) = u_rd (m_up m c)) /\ (forall i, i <> k -> m_cl m' i = m_cl m i) /\
  exists a s r why, cs_cur (m_cl m k) = Some a /\ cs_heap (m_cl m k) a = Some s /\ so_resp s = Some (r, why) /\ so_fin s = Some j /\ out_ok r /\ cs_out (m_cl m' k) = cs_out (m_cl m k) ++ final_text (cs_keep (m_cl m k)) why r.
Proof.
  intros S E. destruct S as [i d y L A S T Hl|i d b t sv r0 b' Od Wt Cu Hb Cs Pu Tr B F0|t l d b r0 E0].
  - destruct (Nat.eq_dec k i) as [->|N]; [|cbn in E; rewrite put_off in E by exact N; symmetry in E; apply app_self in E; discriminate E]. rewrite cl_here in E |- *.
    destruct (step_put _ _ _ _ _ S E) as (a & s & r & why & P1 & P2 & P3 & P4 & P5 & P6 & P7 & _). split; [|split; [intros e D; exact (put_off _ _ _ _ D)|exists a, s, r, why; auto 8]].
    intros c. destruct (Nat.eq_dec c d) as [->|D]; [rewrite up_here; exact P7|now rewrite (up_there _ _ _ _ _ _ _ D)].
  - cbn in E. unfold put in E. destruct (Nat.eqb_spec k i) as [->|]; symmetry in E; apply app_self in E; discriminate E.
  - symmetry in E. apply app_self in E. discriminate E.
Qed.

(** ** What holds of an execution *)
Local Abbreviation Fstep := (fstep K Sg kf cap thr tries).
Local Abbreviation Frun := (frun K Sg kf cap thr tries).
Implicit Types (f : flow K).
Definition FlowOk f : Prop := (forall c r, f_rd f c = Some r -> RdOk (f_m f) c r) /\ forall k w, f_wr f k = Some w -> WrOk (f_m f) (f_rd f (w_on w)) k w.
(** What is being read does not matter to one that was read. *)
Lemma wr_past m o o' k w : Past m k w -> WrOk m o k w -> WrOk m o' k w.
Proof. intros P [A B C D M E F G]. split; auto. rewrite (got_past _ o _ _ P) in C. rewrite (got_past _ o' _ _ P). exact C. Qed.
Lemma wr_closed m k w : WrOk m None k w -> Past m k w.
Proof. intros X. destruct (wo_state _ _ _ _ X) as [(r & E & _)|P]; [discriminate E|exact P]. Qed.
Lemma put_some {T : Type} k (v v' : T) (f : nat -> option T) j : put k (Some v) f j = Some v' -> (j = k /\ v = v') \/ (j <> k /\ f j = Some v').
Proof. unfold put. destruct (Nat.eqb_spec j k); [intros [= ->]; auto|auto]. Qed.
Lemma put_none {T : Type} k (v' : T) (f : nat -> option T) j : put k None f j = Some v' -> j <> k /\ f j = Some v'.
Proof. unfold put. destruct (Nat.eqb_spec j k); [discriminate|auto]. Qed.
Theorem flow_step f f' : Mrun (f_m f) -> FlowOk f -> Fstep f f' -> FlowOk f'.
Proof.
  intros R (Rd & Wr) S. pose proof (good_run _ _ _ _ _ _ _ R) as G.
  destruct S as [m' S [Q1 Q2]|c k a s sv h u N O H Cs Pu Re Op|c r n u E O Lt Le Ib|c r n a s' m' u E Eb Ek O S Er H' Rs|k a s c j p h x N Cu Se H Nt Rdy May Kp|k w n E Cu Lt Le|k w m' z E S En Ew]; split; cbn [f_m f_rd f_wr].
  - intros c r E. exact (rd_step _ _ _ _ R S (Q1 _ _ E) (Rd _ _ E)).
  - intros k w E. destruct (Q2 _ _ E) as (X & Y). apply (wr_step _ _ _ _ _ R S); auto. intros r V. split; [exact (Rd _ _ V)|exact (Q1 _ _ V)].
  - subst u. intros c0 r0 E. destruct (put_some _ _ _ _ _ E) as [(-> & <-)|(_ & E0)]; [|auto]. destruct (owned_src _ _ _ _ _ R O H) as (_ & Fo & _). split; cbn [r_head r_k r_cl r_no]; auto.
    + eauto.
    + split; [lia|]. unfold in_bound. destruct (oh_bound h); [lia|exact I].
    + exact (busy_owned _ _ _ _ R O).
    + intros k0 a0 O0. rewrite O in O0. injection O0 as <- <-. split; [reflexivity|]. split; [unfold put_now; now rewrite Cs|eauto].
    + exact (settled_own _ _ _ _ _ R O H).
  - intros k0 w E. specialize (Wr _ _ E). destruct (Nat.eq_dec (w_on w) c) as [Ec|D]; [|now rewrite put_off]. rewrite Ec in Wr |- *. rewrite N in Wr. exact (wr_past _ _ _ _ _ (wr_closed _ _ _ Wr) Wr).
  - intros c0 r0 E0. destruct (put_some _ _ _ _ _ E0) as [(-> & <-)|(_ & E1)]; [|auto]. destruct (Rd _ _ E) as [A1 A2 A3 A4 A5 A6 A7]. split; auto.
  - intros k0 w E0. specialize (Wr _ _ E0). destruct (Nat.eq_dec (w_on w) c) as [Ec|D]; [|now rewrite put_off]. rewrite Ec in Wr |- *. rewrite put_at. rewrite E in Wr. destruct (wo_state _ _ _ _ Wr) as [(r1 & X1 & X2 & X3 & X4 & X5 & X6)|P]; [|exact (wr_past _ _ _ _ _ P Wr)].
    injection X1 as <-. destruct Wr as [B1 B2 B3 B4 Bm B5 B6 B7]. split; auto.
    + left. eexists. split; [reflexivity|]. cbn. auto 6.
    + rewrite (got_now _ r _ X2) in B3. rewrite (got_now _ _ _ X2). cbn [r_k]. lia.
  - intros c0 r0 E0. apply put_none in E0 as (D & E0). destruct (last_is _ _ _ _ _ _ _ S O R Er) as (U & _). apply (rd_step _ _ _ _ R S); [now rewrite U|auto].
  - intros k0 w E0. specialize (Wr _ _ E0). destruct (last_is _ _ _ _ _ _ _ S O R Er) as (U & Cl & (L1 & L2 & L3 & L4 & L5) & (M1 & M2 & M3 & M4 & M5) & s1 & s2 & H1 & H2 & H3 & H4 & H5).
    assert (Sm : cs_out (m_cl m' k0) = cs_out (m_cl (f_m f) k0) /\ cs_keep (m_cl m' k0) = cs_keep (m_cl (f_m f) k0)) by (destruct (Nat.eq_dec k0 (r_cl r)) as [->|D]; [auto|now rewrite (Cl _ D)]). destruct Sm as (Sm1 & Sm2).
    destruct (Nat.eq_dec (w_on w) c) as [Ec|D]; [|rewrite put_off by exact D; apply (wr_step _ _ _ _ _ R S); auto; intros r1 X; split; [auto|now rewrite (U _ D)]].
    rewrite Ec, put_at in *. rewrite E in Wr. destruct (wo_state _ _ _ _ Wr) as [(r1 & X1 & X2 & X3 & X4 & X5 & X6)|P].
    2: { apply (wr_step _ _ _ _ _ R S); auto; [discriminate|exact (wr_past _ _ _ _ _ P Wr)]. }
    injection X1 as <-. rewrite Ec in X2, X3. destruct (Rd _ _ E) as [A1 (A2 & A2') A3 A4 A5 A6 A7]. pose proof Wr as [B1 B2 B3 B4 Bm B5 B6 B7]. rewrite (got_now _ (r) w) in B3 by (now rewrite Ec).
    assert (Cm : came K m' (w_on w) (w_at w) = came K (f_m f) c (u_pos (m_up (f_m f) c))) by (unfold came; now rewrite Ec, L4, X3).
    assert (Ps : Past m' k0 w).
    { exists (RdEv (no_msg (u_back u)) true (u_pos u, u_pos u + (oh_len (r_head r) + n))), n. rewrite Ec, Er, X2. cbn [rv_fin rv_at rv_no fst]. split; [apply nth_last|]. split; [reflexivity|]. split; [auto|]. rewrite L3, <- X5, <- X6, <- X4. split.
      - unfold no_msg. pose proof (ln_len _ _ (proj1 (whole_run _ _ _ _ _ _ _ R) c)) as Ln. cbn in Ln. rewrite length_map in Ln. unfold u. rewrite <- Ln. exact A3.
      - split; [exact Eb|]. fold (came K m' c (w_at w)). rewrite <- Ec, Cm. lia. }
    split.
    + rewrite Cm, <- X4. exact A1.
    + right. exact Ps.
    + rewrite (got_past _ _ _ _ Ps). unfold size_of. rewrite <- X4 in *. rewrite Eb. lia.
    + exact B4.
    + exact Bm.
    + destruct (Nat.eq_dec k0 (r_cl r)) as [->|D]; congruence.
    + subst k0. rewrite M1, M3. exact B6.
    + intros a0 Cu. subst k0. rewrite M1 in Cu. destruct (B7 _ Cu) as (s & Y1 & Y2 & Y3 & Y4 & Y5 & _). destruct (A6 _ _ O) as (_ & Pn & t & T1 & T2).
      assert (a0 = a) as -> by (apply (gd_one _ _ G (r_cl r) _ _ _ _ Y1 T1); congruence). rewrite Y1 in H1. injection H1 as <-. rewrite H2 in H' |- *. rewrite upd_at in H' |- *. injection H' as <-. exists s2. split; [reflexivity|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split.
      * apply (settled_step _ _ _ _ _ R S Y5). intros a1 s3 O1 _ _. rewrite Ec in O1. rewrite Ec. exact Pn.
      * intros _. rewrite X2. split; [exact H5|]. rewrite Rs. unfold all_of, size_of. rewrite Cm, <- X4, Eb. reflexivity.
  - exact Rd.
  - intros k0 w E. destruct (put_some _ _ _ _ _ E) as [(-> & <-)|(_ & E0)]; [|auto]. cbn [w_on w_rd w_at w_head w_ka w_n w_no]. destruct Rdy as [c r E0 E1 E2|j e h n q c y F Ej Op Eb Le Rs].
    + destruct (Rd _ _ E0) as [A1 (A2 & A2') A3 A4 A5 A6 A7]. rewrite E0. split; cbn [w_on w_rd w_at w_head w_ka w_n w_no]; auto; [left; exists r; cbn; auto 8|lia|unfold x in Cu; congruence|].
      intros a0 Cu0. unfold x in *. rewrite Cu in Cu0. injection Cu0 as <-. exists s. rewrite E1, E2 in A7. do 4 (split; [auto|]). split; [exact A7|]. intros P. apply past_lt in P. cbn in P. lia.
    + destruct (proj1 (gd_heap _ _ G _ _ _ H) _ F) as (e1 & Ee & Fe & Ue). fold c in Ee, Ue. rewrite Ej in Ee. injection Ee as <-.
      assert (P : Past (f_m f) k (Wrg (so_no s) c j (fst (rv_at e)) h (cs_keep x) 0)) by (exists e, n; cbn [w_on w_rd w_at w_head w_ka w_n w_no]; auto 8).
      split; cbn [w_on w_rd w_at w_head w_ka w_n w_no]; auto; [eauto|lia|unfold x in Cu; congruence|]. intros a0 Cu0. unfold x in *. rewrite Cu in Cu0. injection Cu0 as <-. exists s. do 4 (split; [auto|]). split.
      * apply (settled_src _ _ _ _ _ R H eq_refl); [intros W; destruct (proj2 (gd_wait _ _ G _ _ W) _ H) as (X & _); congruence|]. intros d O. destruct (owned_src _ _ _ _ _ R O H) as (X & _). symmetry. exact X.
      * intros _. split; [exact F|]. rewrite Rs. unfold all_of, size_of. cbn [w_on w_rd w_at w_head w_ka w_n w_no]. now rewrite Eb.
  - exact Rd.
  - intros k0 w0 E0. destruct (put_some _ _ _ _ _ E0) as [(-> & <-)|(_ & E1)]; [|auto]. destruct (Wr _ _ E) as [B1 B2 B3 B4 Bm B5 B6 B7]. split; auto.
  - intros c r E0. destruct (end_is _ _ _ _ _ _ S Ew) as (U & _). exact (rd_step _ _ _ _ R S (U c) (Rd _ _ E0)).
  - intros k0 w0 E0. apply put_none in E0 as (D & E0). destruct (end_is _ _ _ _ _ _ S Ew) as (U & Cl & _). apply (wr_step _ _ _ _ _ R S); try (now rewrite (Cl _ D)); [|exact (Wr _ _ E0)]. intros r V. split; [exact (Rd _ _ V)|exact (U _)].
Qed.
Theorem flow_ok f : Frun f -> FlowOk f.
Proof. induction 1 as [f (m & _ & ->)|f f' R IH S]; [split; discriminate|exact (flow_step _ _ (pool_under _ _ _ _ _ _ _ R) IH S)]. Qed.
End ALL.
