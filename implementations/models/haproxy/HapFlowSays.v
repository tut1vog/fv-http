(** * DELTA-O97 (file HapFlowSays): what the executions of [HapFlow] say

    - Independent progress: [in_order]: of the response that is being written to
      a client, what was written is not more than what was read, and this is not
      more than what arrived; [read_in_order]: the same for the reading alone;
      [last_can], [end_can]: once all of the content was read, or written, the
      step of the pool that ends it can be taken;
    - Each octet: [every_octet]: an octet written to a client is of a response
      under way, or of a message on the record.  For a response under way
      ([given_from]) and for one that was relayed whole ([told_from]) it is in
      the head that HAProxy made, or it is the octet of the content at the same
      distance from the head, at a known place of what came from the server on
      the connection where the request was sent;
    - Ended in the middle: [cut_down]: when the client's side has ended, what
      was written stays what it is; [cut_up]: when the connection to the server
      was let go, it is not read on and has no new owner;
      [out_grows]: no step takes back, or changes, what a client was given;
    - Back to the pool: [not_kept]: a connection from which a response is being
      read, or was left in the middle, is not in the pool; [back_whole]: it
      comes back only by the step that reads the end of the response.

    The server is any, and may send any octets.  Whether the content belongs to
    the request in the sense of the RFCs is not said here, and no security
    property is.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From FvHttp Require HapResp.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HapHtx HapEmit HapBack.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMHaproxy Require Import HapProxy HapFacts HapPool HapPoolLine HapPoolFacts HapPart HapFlow HapFlowFacts.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Ltac flat := cbn [h_c h_p h_log p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out g_for g_put g_whole g_rd g_wr b_ph b_cur b_buf b_err b_put b_sent b_lost b_log more_back with_heap open_stream so_req so_int so_resp so_lab so_fin so_no] in *.

(** ** One step: what is written, and what was read for a stream *)
Lemma slice_end {T : Type} (z t : list T) : firstn (length t) (skipn (length z) (z ++ t)) = t.
Proof. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn. apply firstn_all. Qed.
Lemma slice_on {T : Type} (z t : list T) a n : a + n <= length z -> firstn n (skipn a (z ++ t)) = firstn n (skipn a z).
Proof. intros L. rewrite skipn_less by lia. apply front_less. rewrite length_skipn. lia. Qed.
Section ONE.
Context {K : Type} {Sg : istages K} {kf : K -> N} {cap : nat}.
Local Abbreviation Hstep := (hstep K Sg kf cap).
(** What is written to a client is a message on the record. *)
Lemma step_tile (x y : st K) : Hstep x y -> (p_out (h_p y) = p_out (h_p x) /\ g_wr (h_log y) = g_wr (h_log x)) \/
  exists t w, p_out (h_p y) = p_out (h_p x) ++ t /\ g_wr (h_log y) = g_wr (h_log x) ++ [w] /\ wv_at w = (length (p_out (h_p x)), length (p_out (h_p x)) + length t).
Proof. intros S. destruct S; flat; auto; right; do 2 eexists; repeat split. Qed.
(** The final response in a stream, as it was read. *)
Definition ReadAs (at_ : nat) (i : bytes) (r : resp) (why : bytes) : Prop :=
  exists q11 q t rest z v x, skipn at_ i = (t ++ rest) ++ z /\ reads_final q11 q t rest r /\ HapResp.prun HapResp.PBefore (t ++ rest) = HapResp.PDone v (rp_code r) why x.
Lemma step_resp (x y : st K) a s' r why j : Hstep x y -> p_heap (h_p y) a = Some s' -> so_resp s' = Some (r, why) -> so_fin s' = Some j ->
  (exists s, p_heap (h_p x) a = Some s /\ so_no s' = so_no s /\ so_resp s = Some (r, why) /\ so_fin s = Some j) \/
  (p_bcur (h_p y) = Some a /\ exists e, nth_error (g_rd (h_log y)) j = Some e /\ ReadAs (fst (rv_at e)) (p_in (h_p y)) r why).
Proof.
  intros S H Rs Fi. destruct S; flat; try (left; exists s'; auto; fail);
    try (destruct (Nat.eq_dec a a0) as [->|N]; [rewrite upd_at in H; try discriminate H; injection H as <-; flat; first [discriminate Fi|left; exists s; auto; fail|idtac]|rewrite upd_off in H by exact N; left; exists s'; auto; fail]).
  right. split; [reflexivity|]. injection Rs as -> ->. injection Fi as <-. eexists. split; [apply nth_last|]. cbn [rv_at fst]. exists q11, (meth_of (s_h sv)), t, rest, [], v, x. rewrite app_nil_r. auto.
Qed.
Lemma step_wrote (x y : st K) w j : Hstep x y -> In w (g_wr (h_log y)) -> wv_fin w = true -> wv_src w = Some j -> In w (g_wr (h_log x)) \/
  exists a s r why, p_fcur (h_p x) = Some a /\ p_heap (h_p x) a = Some s /\ so_resp s = Some (r, why) /\ so_fin s = Some j /\ out_ok r /\ let t := final_text (p_keep (h_p x)) why r in
    p_out (h_p y) = p_out (h_p x) ++ t /\ wv_at w = (length (p_out (h_p x)), length (p_out (h_p x)) + length t) /\ wv_no w = pred (p_got (h_p x)) /\ g_rd (h_log y) = g_rd (h_log x) /\ p_in (h_p y) = p_in (h_p x) /\ p_bcur (h_p y) = p_bcur (h_p x) /\ g_for (h_log y) = g_for (h_log x).
Proof.
  intros S I F E. destruct S; flat; auto; apply in_app_or in I as [I|[<-|[]]]; auto; cbn [wv_fin wv_src] in *; try discriminate. right. exists a, s, r, why. cbn. auto 15.
Qed.
End ONE.

Section ALL.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat) (thr : nat -> nat) (tries : nat).
Local Abbreviation Hstep := (hstep K Sg kf cap).
Local Abbreviation Mstep := (mstep K Sg kf cap thr tries).
Local Abbreviation Mrun := (mrun K Sg kf cap thr tries).
Local Abbreviation Fstep := (fstep K Sg kf cap thr tries).
Local Abbreviation Frun := (frun K Sg kf cap thr tries).
Implicit Types (m : mst K) (f : flow K).

(** ** Responses that were read and written whole *)
(** Every octet that the pool gave to a client is of a message on the record. *)
Theorem all_tiled m k p : Mrun m -> p < length (to_client K m k) -> exists w, In w (cs_wr (m_cl m k)) /\ fst (wv_at w) <= p < snd (wv_at w).
Proof.
  intros R. revert p. induction R as [m (B & ->)|m m' R IH S]; intros p L; [cbn in L; lia|]. unfold to_client in *. destruct S as [i d y L0 A S T Hl|i d b t sv r0 b' Od Wt Cu Hb Cs Pu Tr B F0|t l d b r0 E0].
  - destruct (Nat.eq_dec k i) as [->|N]; [|cbn in *; rewrite put_off in * by exact N; auto]. rewrite cl_here in *. cbn in *. destruct (step_tile _ _ S) as [(E1 & E2)|(t & w & E1 & E2 & E3)]; cbn in E1, E2; rewrite E1, E2 in *; [auto|]. cbn in E3. rewrite length_app in L.
    destruct (Nat.lt_ge_cases p (length (cs_out (m_cl m i)))) as [Q|Q].
    + destruct (IH p Q) as (w0 & I & X). exists w0. split; [apply in_or_app; auto|exact X].
    + exists w. split; [apply in_or_app; right; left; reflexivity|]. rewrite E3. cbn. lia.
  - cbn in *. unfold put in *. destruct (Nat.eqb_spec k i) as [->|]; auto.
  - auto.
Qed.
Lemma tile_in m k w : Mrun m -> In w (cs_wr (m_cl m k)) -> fst (wv_at w) <= snd (wv_at w) <= length (to_client K m k).
Proof.
  intros R. revert w. induction R as [m (B & ->)|m m' R IH S]; intros w I; [destruct I|]. unfold to_client in *. destruct S as [i d y L0 A S T Hl|i d b t sv r0 b' Od Wt Cu Hb Cs Pu Tr B F0|t l d b r0 E0].
  - destruct (Nat.eq_dec k i) as [->|N]; [|cbn in *; rewrite put_off in * by exact N; auto]. rewrite cl_here in *. cbn in *. destruct (step_tile _ _ S) as [(E1 & E2)|(t & w0 & E1 & E2 & E3)]; cbn in E1, E2; rewrite E1, E2 in *; [auto|]. cbn in E3. rewrite length_app.
    apply in_app_or in I as [I|[<-|[]]]; [specialize (IH _ I); lia|]. rewrite E3. cbn. lia.
  - cbn in *. unfold put in *. destruct (Nat.eqb_spec k i) as [->|]; auto.
  - auto.
Qed.
Definition StreamRead (m : mst K) (k : nat) (s : stream) : Prop := forall r why j, so_resp s = Some (r, why) -> so_fin s = Some j ->
  exists e, nth_error (u_rd (m_up m (m_src m k (so_no s)))) j = Some e /\ ReadAs (fst (rv_at e)) (u_in (m_up m (m_src m k (so_no s)))) r why.
(** The text of a final response: its head, and behind it content at a known
    place of what came on [c]. *)
Record TextFrom (i : bytes) (at_ : nat) (o : bytes) (w : wr_ev) (ka : bool) (h : ohead) (n : nat) : Prop := mkTextFrom {
  tf_open : exists q, opens q (skipn at_ i) = Some h;
  tf_size : oh_bound h = BLen n /\ n <= length (content h (skipn at_ i));
  tf_end : snd (wv_at w) = fst (wv_at w) + (length (head_out ka h) + n);
  tf_text : firstn (length (head_out ka h) + n) (skipn (fst (wv_at w)) o) = firstn (length (head_out ka h) + n) (full_out ka h (skipn at_ i)) }.
Definition Relayed (m : mst K) (k : nat) (w : wr_ev) (j : nat) : Prop := let u := m_up m (m_src m k (wv_no w)) in
  exists e ka h n, nth_error (u_rd u) j = Some e /\ TextFrom (u_in u) (fst (rv_at e)) (cs_out (m_cl m k)) w ka h n.
Lemma read_more at_ i i' r why : More i i' -> ReadAs at_ i r why -> ReadAs at_ i' r why.
Proof.
  intros (y & ->) (q11 & q & t & rest & z & v & x & E & A & P). exists q11, q, t, rest, (z ++ y), v, x. split; [|auto]. rewrite app_assoc, <- E. apply skipn_less. destruct (Nat.le_gt_cases at_ (length i)) as [L|L]; [exact L|]. rewrite skipn_all2 in E by lia.
  symmetry in E. apply app_eq_nil in E as (E & _). rewrite E in P. discriminate P.
Qed.
Lemma text_more i i' at_ o o' w ka h n : More i i' -> More o o' -> snd (wv_at w) <= length o -> TextFrom i at_ o w ka h n -> TextFrom i' at_ o' w ka h n.
Proof.
  intros (y & ->) (z & ->) L [(q & Op) (B & Le) En Tx]. assert (La : at_ <= length i) by (destruct (Nat.le_gt_cases at_ (length i)) as [X|X]; [exact X|]; rewrite skipn_all2 in Op by lia; discriminate Op).
  destruct (opens_more _ _ _ y Op) as (Op' & (_ & Lh) & Ct). rewrite <- (skipn_less i y at_ La) in Op', Ct. split; [eauto| |exact En|].
  - rewrite Ct, length_app. split; [exact B|lia].
  - rewrite slice_on by lia. rewrite Tx, (skipn_less i y at_ La), full_more by exact Lh. symmetry. apply front_less. rewrite full_len. lia.
Qed.
Lemma text_made at_ i r why ka z w : ReadAs at_ i r why -> out_ok r -> let t := final_text ka why r in wv_at w = (length z, length z + length t) -> exists h n, TextFrom i at_ (z ++ t) w ka h n.
Proof.
  intros (q11 & q & t & rest & y & v & x & E & A & P) Ok t0 W. destruct (reads_opens _ _ _ _ _ A Ok) as (h & n & Op & B & Er & Lt). exists h, n. destruct (opens_cut _ _ _ Op) as (_ & _ & _ & _ & _ & _ & v' & w' & P'). rewrite P in P'. injection P' as _ _ Ew _.
  destruct (opens_more _ _ _ y Op) as (Op' & (_ & Lh) & Ct). rewrite <- E in Op', Ct. assert (Le : n <= length (content h (t ++ rest))) by (unfold content; rewrite length_skipn, length_app; lia).
  assert (T : t0 = firstn (length (head_out ka h) + n) (full_out ka h (skipn at_ i))).
  { unfold t0. rewrite Er, Ew, text_split. unfold full_out. rewrite firstn_app, (firstn_all2 (head_out ka h)) by lia. f_equal. rewrite Ct. replace (_ + n - _) with n by lia. symmetry. apply front_less. exact Le. }
  assert (Lt0 : length t0 = length (head_out ka h) + n) by (rewrite T, length_firstn, full_len, Ct, length_app; lia). split.
  - eauto.
  - split; [exact B|]. rewrite Ct, length_app. lia.
  - rewrite W. cbn [fst snd]. lia.
  - rewrite W. cbn [fst]. rewrite <- T, <- Lt0. apply slice_end.
Qed.
Theorem all_relayed m : Mrun m -> (forall k a s, cs_heap (m_cl m k) a = Some s -> StreamRead m k s) /\ forall k w j, In w (cs_wr (m_cl m k)) -> wv_fin w = true -> wv_src w = Some j -> Relayed m k w j.
Proof.
  induction 1 as [m (B & ->)|m m' R (IH1 & IH2) S]; [split; [discriminate|contradiction]|]. pose proof (MRS _ _ _ _ _ _ _ _ R S) as R'. pose proof (good_run _ _ _ _ _ _ _ R) as G. destruct (m_onward _ _ _ _ _ _ _ _ S) as (U & C).
  (* a stream that has read keeps its connection *)
  assert (Src : forall k a s j, cs_heap (m_cl m k) a = Some s -> so_fin s = Some j -> m_src m' k (so_no s) = m_src m k (so_no s)).
  { intros k a s j H F. destruct S as [i d y L0 A S T Hl| |]; [|reflexivity|reflexivity]. destruct (Nat.eq_dec k i) as [->|N].
    - destruct (src_here _ _ _ _ _ _ _ _ L0 G S (so_no s)) as [X|(_ & Q)]; [exact X|]. destruct (sent_not _ _ _ G _ _ _ Q H eq_refl) as (X & _). congruence.
    - cbn. unfold src_of. destruct (news K (m_up m d) y); [reflexivity|]. unfold set2. now rewrite put_off. }
  assert (Keep : forall k a s s', cs_heap (m_cl m k) a = Some s -> so_no s' = so_no s -> (forall r why j, so_resp s' = Some (r, why) -> so_fin s' = Some j -> so_resp s = Some (r, why) /\ so_fin s = Some j) -> StreamRead m' k s').
  { intros k a s s' H No Sm r why j Rs F. destruct (Sm _ _ _ Rs F) as (Rs0 & F0). destruct (IH1 _ _ _ H _ _ _ Rs0 F0) as (e & E1 & E2). rewrite No, (Src _ _ _ _ H F0). exists e. split; [exact (more_nth _ _ _ _ (lo_rd _ _ (U _)) E1)|exact (read_more _ _ _ _ _ (lo_in _ _ (U _)) E2)]. }
  split.
  - intros k a s' H. destruct S as [i d y L0 A S T Hl|i d b t sv r0 b' Od Wt Cu Hb Cs Pu Tr B F0|t l d b r0 E0].
    + destruct (Nat.eq_dec k i) as [->|N]; [|cbn in H; rewrite put_off in H by exact N; apply (Keep _ _ _ _ H eq_refl); auto].
      intros r why j Rs F. pose proof H as H1. rewrite cl_here in H1. destruct (step_resp _ _ _ _ _ _ _ S H1 Rs F) as [(s & H0 & No & Rs0 & F0)|(Bc & e & E1 & E2)].
      * apply (Keep _ _ _ _ H0 No); [|assumption|assumption]. intros r1 w1 j1 X1 X2. split; congruence.
      * assert (O : u_own (m_up (after K m i d y L0) d) = Some (i, a)) by (rewrite up_here; cbn; now rewrite Bc). destruct (owned_src _ _ _ _ _ _ _ _ _ _ _ R' O H) as (X & _). rewrite X, up_here. eauto.
    + cbn in H. destruct (Nat.eq_dec k i) as [->|N]; [rewrite put_at in H|rewrite put_off in H by exact N; apply (Keep _ _ _ _ H eq_refl); auto]. cbn in H. destruct (Nat.eq_dec a b) as [->|N]; [rewrite upd_at in H; injection H as <-; apply (Keep _ _ _ _ Hb eq_refl); auto|rewrite upd_off in H by exact N; apply (Keep _ _ _ _ H eq_refl); auto].
    + apply (Keep _ _ _ _ H eq_refl); auto.
  - intros k w j I F E. assert (Old : In w (cs_wr (m_cl m k)) -> Relayed m' k w j).
    { intros I0. destruct (IH2 _ _ _ I0 F E) as (e & ka & h & n & E1 & E2). unfold Relayed. rewrite (src_stays _ _ _ _ _ _ _ _ _ _ _ R S I0 E). exists e, ka, h, n. split; [exact (more_nth _ _ _ _ (lo_rd _ _ (U _)) E1)|].
      apply (text_more _ _ _ _ _ _ _ _ _ (lo_in _ _ (U _)) (co_out _ _ _ (C k))); [exact (proj2 (tile_in _ _ _ R I0))|exact E2]. }
    destruct S as [i d y L0 A S T Hl|i d b t sv r0 b' Od Wt Cu Hb Cs Pu Tr B F0|t l d b r0 E0].
    + destruct (Nat.eq_dec k i) as [->|N]; [|cbn in I; rewrite put_off in I by exact N; auto]. pose proof I as I1. rewrite cl_here in I1. destruct (step_wrote _ _ _ _ S I1 F E) as [I0|(a & s & r & why & Cu & H & Rs & Fi & Ok & Ou & At & No & _)]; [exact (Old I0)|]. cbn in Cu, H, Ou, At, No.
      destruct (IH1 _ _ _ H _ _ _ Rs Fi) as (e & E1 & E2). destruct (gd_cur _ _ G _ _ Cu) as (s1 & H1 & Gt). rewrite H in H1. injection H1 as <-. assert (Nw : wv_no w = so_no s) by lia.
      unfold Relayed. rewrite Nw, (Src _ _ _ _ H Fi). destruct (text_made _ _ _ _ (cs_keep (m_cl m i)) (cs_out (m_cl m i)) w (read_more _ _ _ _ _ (lo_in _ _ (U _)) E2) Ok At) as (h & n & Tx). exists e, (cs_keep (m_cl m i)), h, n.
      split; [exact (more_nth _ _ _ _ (lo_rd _ _ (U _)) E1)|]. rewrite cl_here. cbn [cl_of cs_out]. rewrite Ou. exact Tx.
    + cbn in I. unfold put in I. destruct (Nat.eqb_spec k i) as [->|]; auto.
    + auto.
Qed.

(** ** Three places on one line: written, read, arrived *)
Lemma ok_of f : Frun f -> Mrun (f_m f) /\ FlowOk K f.
Proof. intros R. split; [exact (pool_under _ _ _ _ _ _ _ R)|exact (flow_ok _ _ _ _ _ _ _ R)]. Qed.
Lemma got_there f k w : Frun f -> f_wr f k = Some w -> got K (f_m f) (f_rd f (w_on w)) w <= length (content (w_head w) (came K (f_m f) (w_on w) (w_at w))).
Proof.
  intros R E. destruct (ok_of _ R) as (_ & Rd & Wr). destruct (wo_state _ _ _ _ _ (Wr _ _ E)) as [(r & X1 & X2 & X3 & X4 & _)|P].
  - rewrite X1, (got_now _ _ _ _ X2), X3, <- X4. exact (proj1 (ro_len _ _ _ _ (Rd _ _ X1))).
  - rewrite (got_past _ _ _ _ _ P). destruct P as (e & n & _ & _ & _ & _ & B & L). unfold size_of. rewrite B. exact L.
Qed.
(** What was written to the client is not more than the head and the content
    that was read, and that is not more than what has arrived. *)
Theorem in_order f k w : Frun f -> f_wr f k = Some w -> let h := w_head w in
  w_n w <= length (head_out (w_ka w) h) + got K (f_m f) (f_rd f (w_on w)) w /\ w_at w + (oh_len h + got K (f_m f) (f_rd f (w_on w)) w) <= length (from_server K (f_m f) (w_on w)).
Proof.
  intros R E h. destruct (ok_of _ R) as (_ & _ & Wr). pose proof (Wr _ _ E) as W. split; [exact (wo_n _ _ _ _ _ W)|]. pose proof (got_there _ _ _ R E) as L. destruct (wo_open _ _ _ _ _ W) as (q & Op). destruct (opens_more _ _ _ [] Op) as (_ & Lh & _).
  unfold content, came, from_server in *. rewrite !length_skipn in *. fold h in L, Lh. lia.
Qed.
Theorem read_in_order f c r : Frun f -> f_rd f c = Some r -> read_at K f c <= length (from_server K (f_m f) c) /\ u_res (m_up (f_m f) c) = false.
Proof.
  intros R E. destruct (ok_of _ R) as (_ & Rd & _). destruct (Rd _ _ E) as [(q & Op) (L & _) _ Re _ _ _]. split; [|exact Re]. destruct (opens_more _ _ _ [] Op) as (_ & Lh & _). unfold read_at, content, came, from_server in *. rewrite E. rewrite !length_skipn in *. lia.
Qed.

(** ** What the client was given stays, and is added to *)
Lemma given_same m m' w h0 : Mstep m m' -> (exists q, opens q (came K m (w_on w) (w_at w)) = Some h0) -> h0 = w_head w -> w_n w <= length (full_out (w_ka w) (w_head w) (came K m (w_on w) (w_at w))) -> given K m' w = given K m w.
Proof.
  intros S (q & Op) -> L. destruct (came_more _ _ _ _ (w_at w) (in_more _ _ _ _ _ _ _ _ (w_on w) S) (opens_some _ _ _ Op)) as (z & Z). destruct (opens_more _ _ _ [] Op) as (_ & (_ & Lh) & _). unfold given. rewrite Z, full_more by exact Lh. apply front_less. exact L.
Qed.
Lemma given_on f m' k w : Frun f -> Mstep (f_m f) m' -> f_wr f k = Some w -> given K m' w = given K (f_m f) w.
Proof.
  intros R S E. destruct (ok_of _ R) as (_ & _ & Wr). pose proof (Wr _ _ E) as W. apply (given_same _ _ _ _ S (wo_open _ _ _ _ _ W) eq_refl). rewrite full_len. pose proof (got_there _ _ _ R E). pose proof (wo_n _ _ _ _ _ W). lia.
Qed.
(** The step [HPut] that ends a writing gives nothing new: it was all written
    before. *)
Theorem end_silent f k w m' p : Frun f -> f_wr f k = Some w -> Mstep (f_m f) m' -> w_n w = length (head_out (w_ka w) (w_head w)) + size_of (w_head w) ->
  cs_wr (m_cl m' k) = cs_wr (m_cl (f_m f) k) ++ [WrEv (w_no w) true p (Some (w_rd w))] -> to_client K m' k = to_client K (f_m f) k ++ given K (f_m f) w.
Proof.
  intros R E S En Ew. destruct (ok_of _ R) as (R0 & _ & Wr). pose proof (Wr _ _ E) as W. destruct (end_is _ _ _ _ _ _ _ _ _ _ _ _ S Ew) as (_ & _ & a & s & r & why & Cu & H & Rs & Fi & _ & Ou).
  destruct (wo_live _ _ _ _ _ W _ Cu) as (s1 & H1 & No & _ & Ke & ((_ & Src) & _) & Pa). rewrite H in H1. injection H1 as <-.
  assert (P : Past K (f_m f) k w).
  { destruct (wo_state _ _ _ _ _ W) as [(r0 & _ & X & _)|P]; [exfalso|exact P]. destruct (proj1 (gd_heap _ _ (good_run _ _ _ _ _ _ _ R0) _ _ _ H) _ Fi) as (e & Ee & _). rewrite No, Src in Ee. assert (Lt : w_rd w < length (u_rd (m_up (f_m f) (w_on w)))) by (apply nth_error_Some; congruence). lia. }
  destruct (Pa P) as (_ & Rs'). rewrite Rs in Rs'. injection Rs' as -> ->. destruct P as (e & n & _ & _ & _ & _ & B & L). unfold to_client. rewrite Ou, Ke. f_equal. unfold all_of, given, size_of in *. rewrite B in *. rewrite text_split, En. unfold full_out. rewrite firstn_app, (firstn_all2 (head_out _ _)) by lia. do 2 f_equal. lia.
Qed.
Lemma out_kept f m' k : Frun f -> Mstep (f_m f) m' -> (forall w, f_wr f k = Some w -> cs_out (m_cl m' k) = cs_out (m_cl (f_m f) k)) -> More (out_at K f k) (to_client K m' k ++ match f_wr f k with Some w => given K m' w | None => [] end).
Proof.
  intros R S Q. unfold out_at. destruct (f_wr f k) as [w|] eqn:E.
  - unfold to_client. rewrite (Q _ eq_refl), (given_on _ _ _ _ R S E). apply more_refl.
  - rewrite !app_nil_r. destruct (m_onward _ _ _ _ _ _ _ _ S) as (_ & C). exact (co_out _ _ _ (C k)).
Qed.
Lemma last_quiet f m' c r a i p k w : Frun f -> Mstep (f_m f) m' -> u_own (m_up (f_m f) c) = Some (r_cl r, a) -> u_rd (m_up m' c) = u_rd (m_up (f_m f) c) ++ [RdEv i true p] -> f_wr f k = Some w -> cs_out (m_cl m' k) = cs_out (m_cl (f_m f) k).
Proof.
  intros R S O Er _. destruct (ok_of _ R) as (R0 & _). destruct (last_is _ _ _ _ _ _ _ _ _ _ _ _ _ S O R0 Er) as (_ & Cl & _ & (_ & _ & _ & _ & M) & _). destruct (Nat.eq_dec k (r_cl r)) as [->|D]; [exact M|now rewrite (Cl _ D)].
Qed.
Theorem out_grows f f' k : Frun f -> Fstep f f' -> More (out_at K f k) (out_at K f' k).
Proof.
  intros R S. destruct S as [m' S [Q1 Q2]|c i a s sv h u N O H Cs Pu Re Op|c r n u E O Lt Le Ib|c r n a s' m' u E Eb Ek O S Er H' Rs|i a s c j p h x N Cu Se H Nt Rdy May Kp|i w n E Cu Lt Le|i w m' z E S En Ew].
  - apply (out_kept _ _ _ R S). intros w E. exact (proj1 (Q2 _ _ E)).
  - apply more_refl.
  - apply more_refl.
  - apply (out_kept _ _ _ R S). intros w E0. exact (last_quiet _ _ _ _ _ _ _ _ _ R S O Er E0).
  - unfold out_at. cbn [f_m f_wr]. unfold put. destruct (Nat.eqb_spec k i) as [->|]; [|apply more_refl]. rewrite N. cbn. apply more_refl.
  - unfold out_at. cbn [f_m f_wr]. unfold put. destruct (Nat.eqb_spec k i) as [->|]; [|apply more_refl]. rewrite E. unfold given. cbn [with_n w_n w_ka w_head w_on w_at]. rewrite (front_front _ (w_n w) n) by lia. rewrite app_assoc. apply more_app.
  - destruct (Nat.eq_dec k i) as [->|D].
    + unfold out_at. cbn [f_m f_wr]. rewrite E, put_at, app_nil_r, (end_silent _ _ _ _ _ R E S En Ew). apply more_refl.
    + unfold out_at at 2. cbn [f_m f_wr]. rewrite put_off by exact D. apply (out_kept _ _ _ R S). intros w0 _. destruct (end_is _ _ _ _ _ _ _ _ _ _ _ _ S Ew) as (_ & Cl & _). now rewrite (Cl _ D).
Qed.

(** ** Each octet *)
(** Octet [b] is in the head that HAProxy made, or it is octet [i] of the
    content of the response that begins at [at_] of what came on [c]. *)
Definition HeadOr (m : mst K) (c at_ : nat) (ka : bool) (h : ohead) (n z : nat) (b : byte) : Prop :=
  (z < length (head_out ka h) /\ nth_error (head_out ka h) z = Some b) \/ exists i, z = length (head_out ka h) + i /\ i < n /\ nth_error (from_server K m c) (at_ + (oh_len h + i)) = Some b.
Theorem given_from f k w z b : Frun f -> f_wr f k = Some w -> nth_error (given K (f_m f) w) z = Some b ->
  HeadOr (f_m f) (w_on w) (w_at w) (w_ka w) (w_head w) (got K (f_m f) (f_rd f (w_on w)) w) z b /\ exists i, nth_error (u_for (m_up (f_m f) (w_on w))) i = Some (k, w_no w).
Proof.
  intros R E N. destruct (ok_of _ R) as (_ & Rd & Wr). pose proof (Wr _ _ E) as W. split.
  - destruct (full_at _ _ _ _ _ _ N) as (Lz & [X|(i & E1 & _ & E3)]); [left; exact X|right]. exists i. split; [exact E1|]. pose proof (wo_n _ _ _ _ _ W). split; [lia|]. unfold came in E3. rewrite nth_error_skipn in E3. exact E3.
  - destruct (wo_state _ _ _ _ _ W) as [(r & X1 & _ & _ & _ & <- & <-)|(e & n & _ & _ & _ & X & _)]; [|eauto]. eexists. exact (ro_for _ _ _ _ (Rd _ _ X1)).
Qed.
Theorem told_from m k w j p b : Mrun m -> In w (cs_wr (m_cl m k)) -> wv_fin w = true -> wv_src w = Some j -> fst (wv_at w) <= p < snd (wv_at w) -> nth_error (to_client K m k) p = Some b ->
  let c := m_src m k (wv_no w) in exists e ka h n, nth_error (u_rd (m_up m c)) j = Some e /\ nth_error (u_for (m_up m c)) (rv_no e) = Some (k, wv_no w) /\ oh_bound h = BLen n /\ HeadOr m c (fst (rv_at e)) ka h n (p - fst (wv_at w)) b.
Proof.
  intros R I F E L N c. destruct (proj2 (all_relayed _ R) _ _ _ I F E) as (e & ka & h & n & E1 & [(q & Op) (B & Le) En Tx]). destruct (pool_paired _ _ _ _ _ _ _ _ _ _ R I E) as (e' & E1' & _ & E2). rewrite E1 in E1'. injection E1' as <-. exists e, ka, h, n. do 3 (split; [assumption|]).
  assert (X : nth_error (firstn (length (head_out ka h) + n) (full_out ka h (skipn (fst (rv_at e)) (u_in (m_up m c))))) (p - fst (wv_at w)) = Some b).
  { unfold c. rewrite <- Tx, nth_error_firstn. destruct (Nat.ltb_spec (p - fst (wv_at w)) (length (head_out ka h) + n)); [|lia]. rewrite nth_error_skipn. replace (fst (wv_at w) + _) with p by lia. exact N. }
  destruct (full_at _ _ _ _ _ _ X) as (Lz & [Y|(i & Y1 & _ & Y3)]); [left; exact Y|right]. exists i. split; [exact Y1|]. split; [lia|]. rewrite nth_error_skipn in Y3. exact Y3.
Qed.
(** All that was written to a client: HAProxy's own text or an interim response, a
    response that was relayed whole, or the one under way. *)
Inductive Whence (f : flow K) (k p : nat) (b : byte) : Prop :=
| WhMade w : In w (cs_wr (m_cl (f_m f) k)) -> fst (wv_at w) <= p < snd (wv_at w) -> wv_src w = None \/ wv_fin w = false -> Whence f k p b
| WhWhole w j e ka h n : let c := m_src (f_m f) k (wv_no w) in In w (cs_wr (m_cl (f_m f) k)) -> fst (wv_at w) <= p < snd (wv_at w) -> wv_fin w = true -> wv_src w = Some j -> nth_error (u_rd (m_up (f_m f) c)) j = Some e ->
    nth_error (u_for (m_up (f_m f) c)) (rv_no e) = Some (k, wv_no w) -> oh_bound h = BLen n -> HeadOr (f_m f) c (fst (rv_at e)) ka h n (p - fst (wv_at w)) b -> Whence f k p b
| WhPart w i : f_wr f k = Some w -> length (to_client K (f_m f) k) <= p -> nth_error (u_for (m_up (f_m f) (w_on w))) i = Some (k, w_no w) ->
    HeadOr (f_m f) (w_on w) (w_at w) (w_ka w) (w_head w) (got K (f_m f) (f_rd f (w_on w)) w) (p - length (to_client K (f_m f) k)) b -> Whence f k p b.
Theorem every_octet f k p b : Frun f -> nth_error (out_at K f k) p = Some b -> Whence f k p b.
Proof.
  intros R N. destruct (ok_of _ R) as (R0 & _). unfold out_at in N. destruct (Nat.lt_ge_cases p (length (to_client K (f_m f) k))) as [L|L].
  - rewrite nth_error_app1 in N by exact L. destruct (all_tiled _ _ _ R0 L) as (w & I & X). destruct (wv_src w) as [j|] eqn:E; [|exact (WhMade _ _ _ _ w I X (or_introl E))]. destruct (wv_fin w) eqn:F; [|exact (WhMade _ _ _ _ w I X (or_intror F))].
    destruct (told_from _ _ _ _ _ _ R0 I F E X N) as (e & ka & h & n & E1 & E2 & E3 & E4). exact (WhWhole _ _ _ _ w j e ka h n I X F E E1 E2 E3 E4).
  - rewrite nth_error_app2 in N by exact L. destruct (f_wr f k) as [w|] eqn:E; [|destruct (p - _); discriminate N]. destruct (given_from _ _ _ _ _ R E N) as (H & i & Hi). exact (WhPart _ _ _ _ w i E L Hi H).
Qed.

(** ** A response that does not come to its end *)
Lemma m_ended m m' k : Mstep m m' -> cs_cur (m_cl m k) = None -> cs_end (m_cl m k) = true -> cs_cur (m_cl m' k) = None /\ cs_end (m_cl m' k) = true /\ cs_out (m_cl m' k) = cs_out (m_cl m k) /\ cs_wr (m_cl m' k) = cs_wr (m_cl m k).
Proof.
  intros S C E. destruct S as [i d y L0 A S T Hl|i d b t sv r0 b' Od Wt Cu Hb Cs Pu Tr B F0|t l d b r0 E0]; [| |auto].
  - destruct (Nat.eq_dec k i) as [->|N]; [|cbn; rewrite put_off by exact N; auto]. rewrite cl_here. destruct (step_ended _ _ S C E) as (_ & X). exact X.
  - cbn. unfold put. destruct (Nat.eqb_spec k i) as [->|]; [congruence|auto].
Qed.
(** The client's side ended in the middle: what it has is what it keeps, and
    nothing follows, no other response and no answer of HAProxy's own. *)
Definition CutDown (f : flow K) (k : nat) (w : writing) : Prop := f_wr f k = Some w /\ cs_cur (m_cl (f_m f) k) = None.
Theorem cut_down f f' k w : Frun f -> Fstep f f' -> CutDown f k w -> CutDown f' k w /\ out_at K f' k = out_at K f k.
Proof.
  intros R S (E & Cu). destruct (ok_of _ R) as (R0 & _ & Wr). pose proof (wo_end _ _ _ _ _ (Wr _ _ E) Cu) as En. unfold CutDown, out_at.
  assert (Q : forall m', Mstep (f_m f) m' -> cs_cur (m_cl m' k) = None /\ to_client K m' k ++ given K m' w = to_client K (f_m f) k ++ given K (f_m f) w).
  { intros m' S0. destruct (m_ended _ _ _ S0 Cu En) as (X1 & _ & X2 & _). split; [exact X1|]. unfold to_client. now rewrite X2, (given_on _ _ _ _ R S0 E). }
  destruct S as [m' S _|c i a s sv h u N O H Cs Pu Re Op|c r n u E0 O Lt Le Ib|c r n a s' m' u E0 Eb Ek O S Er H' Rs|i a s c j p h x N Cu0 Se H Nt Rdy May Kp|i w0 n E0 Cu0 Lt Le|i w0 m' z E0 S En0 Ew]; cbn [f_m f_wr].
  - destruct (Q _ S). rewrite E. auto.
  - rewrite E. auto.
  - rewrite E. auto.
  - destruct (Q _ S). rewrite E. auto.
  - assert (D : k <> i) by congruence. rewrite put_off by exact D. rewrite E. auto.
  - assert (D : k <> i) by congruence. rewrite put_off by exact D. rewrite E. auto.
  - assert (D : k <> i) by (intros ->; destruct (end_is _ _ _ _ _ _ _ _ _ _ _ _ S Ew) as (_ & _ & a & s & r & why & X & _); congruence). rewrite put_off by exact D. destruct (Q _ S). rewrite E. auto.
Qed.
(** The connection to the server was let go in the middle: it is not read on,
    it gets no other request, and it does not go to the pool. *)
Definition CutUp (f : flow K) (c : nat) (r : reading) : Prop := f_rd f c = Some r /\ u_own (m_up (f_m f) c) = None.
Theorem cut_up f f' c r : Frun f -> Fstep f f' -> CutUp f c r -> CutUp f' c r /\ u_for (m_up (f_m f') c) = u_for (m_up (f_m f) c) /\ read_at K f' c = read_at K f c.
Proof.
  intros R S (E & O). destruct (ok_of _ R) as (R0 & Rd & _). unfold CutUp, read_at.
  assert (Q : forall m', Mstep (f_m f) m' -> u_rd (m_up m' c) = u_rd (m_up (f_m f) c) -> u_own (m_up m' c) = None /\ u_for (m_up m' c) = u_for (m_up (f_m f) c) /\ u_pos (m_up m' c) = u_pos (m_up (f_m f) c)).
  { intros m' S0 X. destruct (read_up _ _ _ _ _ _ _ _ _ _ R0 S0 X (Rd _ _ E)) as (_ & _ & S3 & S4 & S5 & _). rewrite O in S5. destruct S5; auto. }
  destruct S as [m' S [Q1 _]|d i a s sv h u N O0 H Cs Pu Re Op|d r0 n u E0 O0 Lt Le Ib|d r0 n a s' m' u E0 Eb Ek O0 S Er H' Rs|i a s d j p h x N Cu0 Se H Nt Rdy May Kp|i w0 n E0 Cu0 Lt Le|i w0 m' z E0 S En0 Ew]; cbn [f_m f_rd].
  - destruct (Q _ S (Q1 _ _ E)) as (X1 & X2 & X3). rewrite E, X3. auto.
  - assert (D : c <> d) by congruence. rewrite put_off by exact D. rewrite E. auto.
  - assert (D : c <> d) by (intros ->; unfold u in *; congruence). rewrite put_off by exact D. rewrite E. auto.
  - assert (D : c <> d) by (intros ->; unfold u in *; congruence). rewrite put_off by exact D. destruct (last_is _ _ _ _ _ _ _ _ _ _ _ _ _ S O0 R0 Er) as (U & _). rewrite (U _ D), E. auto.
  - rewrite E. auto.
  - rewrite E. auto.
  - destruct (end_is _ _ _ _ _ _ _ _ _ _ _ _ S Ew) as (U & _). destruct (Q _ S (U c)) as (X1 & X2 & X3). rewrite E, X3. auto.
Qed.

(** ** Back to the pool *)
(** While a response is being read, or was left in the middle, the connection
    is in no place of the pool. *)
Theorem not_kept f c r : Frun f -> f_rd f c = Some r -> free (u_back (m_up (f_m f) c)) = false /\ ~ Kept (m_pool (f_m f)) c.
Proof.
  intros R E. destruct (ok_of _ R) as (R0 & Rd & _). pose proof (ro_free _ _ _ _ (Rd _ _ E)) as F. split; [exact F|]. apply busy_unlisted; [exact (pool_all _ _ _ _ _ _ _ R0)|auto].
Qed.
(** It is given back only when the response to its last request was read whole
    and that request was written whole.  Nothing is said of the client: the
    response may still be on its way to it. *)
Theorem back_whole f f' c : Frun f -> Fstep f f' -> free (u_back (m_up (f_m f) c)) = false -> free (u_back (m_up (f_m f') c)) = true ->
  f_rd f c = None /\ f_rd f' c = None /\ exists i, S i = length (u_for (m_up (f_m f') c)) /\ Done (rec_of_up (m_up (f_m f') c)) i.
Proof.
  intros R S F F'. destruct (ok_of _ R) as (R0 & _). pose proof (FRS _ _ _ _ _ _ _ _ R S) as R'. destruct (ok_of _ R') as (R0' & _). split; [|split].
  - destruct (f_rd f c) as [r|] eqn:E; [|reflexivity]. exfalso. assert (N : f_rd f' c <> Some r) by (intros X; destruct (not_kept _ _ _ R' X); congruence).
    destruct S as [m' S _|d i a s sv h u X O0 H Cs Pu Re Op|d r0 n u E0 O0 Lt Le Ib|d r0 n a s' m' u E0 Eb Ek O0 S Er H' Rs|i a s d j p h x X Cu0 Se H Nt Rdy May Kp|i w0 n E0 Cu0 Lt Le|i w0 m' z E0 S En0 Ew]; cbn [f_m f_rd] in *; try congruence.
    destruct (Nat.eq_dec c d) as [->|D]; [|rewrite put_off in N by exact D; congruence]. destruct (last_is _ _ _ _ _ _ _ _ _ _ _ _ _ S O0 R0 Er) as (_ & _ & (_ & X & _) & _). congruence.
  - destruct (f_rd f' c) as [r|] eqn:E; [|reflexivity]. destruct (not_kept _ _ _ R' E). congruence.
  - assert (L : 0 < length (u_for (m_up (f_m f') c))).
    { pose proof (busy_used _ _ _ (pool_all _ _ _ _ _ _ _ R0) (or_introl F)) as U. unfold used in U. destruct (u_for (m_up (f_m f) c)) as [|x l] eqn:X; [discriminate U|]. destruct (pool_sees _ _ _ _ _ _ _ _ S) as [->|S']; [rewrite X; cbn; lia|].
      pose proof (more_len _ _ (lo_for _ _ (proj1 (m_onward _ _ _ _ _ _ _ _ S') c))) as M. rewrite X in M. cbn in M. lia. }
    exists (pred (length (u_for (m_up (f_m f') c)))). split; [lia|]. apply (ln_done _ _ (proj1 (whole_run _ _ _ _ _ _ _ R0') c)). right. cbn. rewrite length_map. split; [lia|exact F'].
Qed.

(** ** The two ends can be reached *)
(** All of the content was read: then the pool can take the response.  The
    method of the message that is being sent is the one for which the head was
    read; it stays while only the body of the request grows. *)
Lemma held_all m k : Mrun m -> Held K m k.
Proof. intros R c a O. destruct (gd_own _ _ (good_run _ _ _ _ _ _ _ R) _ _ _ O) as (s & H & _). congruence. Qed.
Theorem last_can f c r k a sv n : Frun f -> let u := m_up (f_m f) c in f_rd f c = Some r -> u_own u = Some (k, a) -> b_cur (u_back u) = Some sv -> opens (meth_of (s_h sv)) (came K (f_m f) c (u_pos u)) = Some (r_head r) -> oh_bound (r_head r) = BLen n -> r_k r = n ->
  exists m', Fstep f (Flow m' (put c None (f_rd f)) (f_wr f)) /\ u_res (m_up m' c) = true.
Proof.
  intros R u E O Cs Op B Ek. destruct (ok_of _ R) as (R0 & Rd & _). destruct (Rd _ _ E) as [_ (L1 & _) _ Re Fr Ow _]. destruct (Ow _ _ O) as (-> & Pn & s & H & No). fold u in L1, Re, Pn.
  assert (Le : n <= length (content (r_head r) (came K (f_m f) c (u_pos u)))) by lia. destruct (opens_whole _ _ _ _ Op B Le) as (Rf & Lt & _). destruct (opens_more _ _ _ [] Op) as (_ & Lh & _).
  set (x := came K (f_m f) c (u_pos u)) in *. set (t := firstn (oh_len (r_head r) + n) x) in *. set (rest := skipn (oh_len (r_head r) + n) x) in *. set (rp := whole (r_head r) (firstn n (content (r_head r) x))) in *.
  assert (Ex : x = t ++ rest) by (symmetry; apply firstn_skipn). destruct (opens_cut _ _ _ Op) as (_ & _ & _ & _ & _ & _ & v & w & Pr_).
  assert (Mi : mine u (r_cl r) = Some a) by (unfold mine; now rewrite O, Nat.eqb_refl).
  assert (S : exists y, Hstep (as_one K (f_m f) (r_cl r) c) y /\ p_res (h_p y) = true /\ p_heap (h_p y) = upd (cs_heap (m_cl (f_m f) (r_cl r))) a (Some (Stream (so_req s) (so_int s) (Some (rp, oh_why (r_head r))) (so_lab s) (Some (length (u_rd u))) (so_no s))) /\
    g_rd (h_log y) = u_rd u ++ [RdEv (no_msg (u_back u)) true (u_pos u, u_pos u + length t)]).
  { unfold as_one, pair_of. fold u. rewrite Mi, Re. eexists. split; [eapply (HFinal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a s sv true t rest rp v (oh_why (r_head r)) w); try eassumption|].
    - unfold put_now in Pn. now rewrite Cs in Pn.
    - intros Z. rewrite Z in Lt. cbn in Lt. lia.
    - rewrite <- Ex. exact Pr_.
    - cbn. auto. }
  destruct S as (y & S & Y1 & Y2 & Y3). assert (A : Mine u (r_cl r)) by (intros j a0 O0; congruence).
  assert (M : exists L, marks (m_pool (f_m f)) (r_cl r) c rp L).
  { destruct (must_bind rp) eqn:Mb; [|eexists; exact (MkNot _ _ _ _ Mb)]. exists (seize (r_cl r) c (m_pool (f_m f))). apply MkBound. unfold must_bind, may_bind in *. apply existsb_exists in Mb as (g & I & Q). apply existsb_exists. exists g. apply andb_true_iff in Q. tauto. }
  destruct M as (L & M). assert (Ha : p_heap (h_p y) a = Some (Stream (so_req s) (so_int s) (Some (rp, oh_why (r_head r))) (so_lab s) (Some (length (u_rd u))) (so_no s))) by (rewrite Y2; apply upd_at).
  assert (Hl : Held K (after K (f_m f) (r_cl r) c y L) (r_cl r)).
  { intros d b Od. rewrite cl_here. cbn. rewrite Y2. unfold upd. destruct (Nat.eqb_spec b a) as [->|D]; [discriminate|]. destruct (Nat.eq_dec d c) as [->|D1].
    - rewrite up_here in Od. cbn in Od. destruct (p_bcur (h_p y)) as [a1|] eqn:Bc; [|discriminate Od]. injection Od as ->. destruct (step_own _ _ _ S Bc) as [(X & _)|(X & _ & X1 & _)]; cbn in X; [fold u in X; congruence|]. cbn in X1. fold u in X1. congruence.
    - rewrite (up_there _ _ _ _ _ _ _ D1) in Od. exact (held_all _ _ R0 _ _ Od). }
  exists (after K (f_m f) (r_cl r) c y L). split.
  - eapply (FLast _ _ _ _ _ _ _ c r n a _ _ E B Ek O).
    + apply MRun; [exact A|exact S|eapply TnRead; eauto; cbn; reflexivity|exact Hl].
    + rewrite up_here. cbn [up_of u_rd]. rewrite Y3, Lt. reflexivity.
    + rewrite cl_here. exact Ha.
    + reflexivity.
  - rewrite up_here. exact Y1.
Qed.
(** All was written: then the pool can take it as written.  The step is one of
    the client alone; [c] is any connection that no other client has. *)
Theorem end_can f k w a c : Frun f -> f_wr f k = Some w -> Past K (f_m f) k w -> cs_cur (m_cl (f_m f) k) = Some a -> w_n w = length (head_out (w_ka w) (w_head w)) + size_of (w_head w) -> Mine (m_up (f_m f) c) k ->
  exists m', Fstep f (Flow m' (f_rd f) (put k None (f_wr f))) /\ cs_sent (m_cl m' k) = true.
Proof.
  intros R E P Cu En A. destruct (ok_of _ R) as (R0 & _ & Wr). pose proof (Wr _ _ E) as W. destruct (wo_live _ _ _ _ _ W _ Cu) as (s & H & No & Nt & Ke & _ & Pa). destruct (Pa P) as (Fi & Rs). pose proof (wo_sent _ _ _ _ _ W) as Se.
  destruct (gd_cur _ _ (good_run _ _ _ _ _ _ _ R0) _ _ Cu) as (s1 & H1 & Gt). rewrite H in H1. injection H1 as <-.
  assert (Ok : out_ok (all_of K (f_m f) w)) by (destruct P as (e & n & _ & _ & _ & _ & B & L); pose proof (wo_may _ _ _ _ _ W) as My; unfold may_write in My; rewrite B in My; apply My; unfold size_of; rewrite B, length_firstn; lia).
  set (u := m_up (f_m f) c). set (x := m_cl (f_m f) k). set (t := final_text (w_ka w) (oh_why (w_head w)) (all_of K (f_m f) w)).
  assert (Lt : length t = w_n w).
  { destruct P as (e & n & _ & _ & _ & _ & B & L). unfold t, all_of, size_of in *. rewrite B in *. rewrite text_split, length_app, length_firstn. lia. }
  assert (S : exists y, Hstep (as_one K (f_m f) k c) y /\ p_bcur (h_p y) = mine u k /\ p_back (h_p y) = u_back u /\ p_in (h_p y) = u_in u /\ p_res (h_p y) = u_res u /\ p_pos (h_p y) = u_pos u /\ p_fsent (h_p y) = true /\ g_put (h_log y) = u_put u /\ g_whole (h_log y) = u_whole u /\ g_rd (h_log y) = u_rd u /\
    p_wait (h_p y) = cs_wait x /\ p_heap (h_p y) = upd (cs_heap x) a (Some (Stream (so_req s) [] None (so_lab s) None (so_no s))) /\ g_wr (h_log y) = cs_wr x ++ [WrEv (w_no w) true (length (cs_out x), length (cs_out x) + w_n w) (Some (w_rd w))]).
  { unfold as_one, pair_of. fold u x. fold x in Cu, Se. rewrite Cu, Se. eexists. split; [eapply (HPut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a s _ _ H Nt Rs Ok)|]. flat. fold x in Ke, Gt. rewrite Ke, Fi. fold t. rewrite Lt. replace (pred (cs_got x)) with (w_no w) by lia. auto 15. }
  destruct S as (y & S & Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12). exists (after K (f_m f) k c y (m_pool (f_m f))). split.
  - eapply (FEnd _ _ _ _ _ _ _ k w _ E).
    + apply MRun; [exact A|exact S| |].
      * apply TnKeep; [split; fold u; try congruence|]. intros U. destruct (po_off _ _ (pool_all _ _ _ _ _ _ _ R0) _ U) as (Z & _). fold u. unfold Still. fold u in Z. rewrite Y1, Y2, Y3, Y4, Y5, Y7, Y8, Y9. unfold mine. rewrite Z. cbn. auto 10.
      * intros d b Od. rewrite cl_here. cbn. rewrite Y11. unfold upd. destruct (Nat.eqb_spec b a) as [->|D]; [discriminate|]. destruct (Nat.eq_dec d c) as [->|D1].
        -- rewrite up_here in Od. cbn in Od. rewrite Y1 in Od. destruct (mine u k) as [a1|] eqn:Mi; [|discriminate Od]. injection Od as ->. exact (held_all _ _ R0 _ _ (mine_own _ _ _ Mi)).
        -- rewrite (up_there _ _ _ _ _ _ _ D1) in Od. exact (held_all _ _ R0 _ _ Od).
    + exact En.
    + rewrite cl_here. exact Y12.
  - rewrite cl_here. exact Y6.
Qed.
End ALL.
