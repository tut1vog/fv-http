(** * DELTA-D3-A (file HapPoolFacts): whose response a client gets

    [HapFacts.hap_paired] is about one client and one connection.  Here are all
    of them.  HAProxy's pointers go from a client to a stream and from a
    connection to a stream; a connection goes from one client to the next, and
    a request that was not written can go to another connection.

    - [pool_paired]: a response written to client [k] for its request [q] and
      made from a response that HAProxy read was made from one on connection
      [m_src k q], and HAProxy had taken that one for a message which was made
      from just this request of just this client;
    - [m_says k]: the facts of communication as client [k] sees them: [Down] is
      its own connection, [Up c] is connection [c], which it may share;
    - [m_grows]: these facts only grow, for each [k];
    - [m_paired]: [pool_paired] in these words;
    - [one_maker]: a message on a connection is made from a request of one
      client only;
    - [port_adds]: at each port HAProxy only adds octets.

    As before this is HAProxy's own pairing.  Whether a server meant its
    response for that message is not said, and cannot be said here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HapHtx HapEmit HapBack.
From DMCommon Require Import MsgText Facts Compose.
From DMHaproxy Require Import HapProxy HapFacts HapPool HapPoolLine.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition put_now (b : bst) : bytes := match b_cur b with Some s => s_put s | None => [] end.
Local Ltac flat := cbn [h_c h_p h_log p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out g_for g_put g_whole g_rd g_wr b_ph b_cur b_buf b_err b_put b_sent b_lost b_log more_back with_heap open_stream so_req so_int so_resp so_lab so_fin so_no] in *.

(** ** One step, by what it changes *)
Section ONE.
Context {K : Type} {Sg : istages K} {kf : K -> N} {cap : nat}.
Local Abbreviation Hstep := (hstep K Sg kf cap).
(** Read number [j] was put into the stream at [b] by this step. *)
Definition New (x y : st K) (b : nat) (f : bool) (j : nat) : Prop :=
  p_bcur (h_p x) = Some b /\ put_now (p_back (h_p x)) <> [] /\ exists e, nth_error (g_rd (h_log y)) j = Some e /\ rv_fin e = f /\ rv_no e = no_msg (p_back (h_p x)).
Lemma step_heap x y b s' : Hstep x y -> p_heap (h_p y) b = Some s' ->
  (exists s, p_heap (h_p x) b = Some s /\ so_no s' = so_no s /\ (forall j, so_fin s' = Some j -> so_fin s = Some j \/ New x y b true j) /\ (forall j, In j (so_lab s') -> In j (so_lab s) \/ New x y b false j)) \/
  (p_heap (h_p x) b = None /\ p_fcur (h_p x) = None /\ so_no s' = p_got (h_p x) /\ p_got (h_p y) = S (p_got (h_p x)) /\ so_fin s' = None /\ so_lab s' = [] /\ p_fcur (h_p y) = Some b).
Proof.
  intros S E. destruct S; flat; try (left; exists s'; auto 8; fail).
  - destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at in E; injection E as <-; right; flat; auto 8|rewrite upd_off in E by exact Q; left; exists s'; auto 8].
  - left. destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at in E; injection E as <-; exists s; flat; auto 8|rewrite upd_off in E by exact Q; exists s'; auto 8].
  - left. destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at in E; injection E as <-; exists s; flat|rewrite upd_off in E by exact Q; exists s'; auto 8].
    split; [assumption|]. split; [reflexivity|]. split; [|auto]. intros j [= <-]. right. unfold New. flat. split; [reflexivity|]. split; [unfold put_now; now rewrite H0|]. eexists. split; [apply nth_last|]. split; reflexivity.
  - left. destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at in E; injection E as <-; exists s; flat|rewrite upd_off in E by exact Q; exists s'; auto 8].
    split; [assumption|]. split; [reflexivity|]. split; [auto|]. intros j I. apply in_app_or in I as [I|[<-|[]]]; [auto|]. right. unfold New. flat. split; [reflexivity|]. split; [unfold put_now; now rewrite H0|]. eexists. split; [apply nth_last|]. split; reflexivity.
  - left. destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at in E; injection E as <-; exists s; flat|rewrite upd_off in E by exact Q; exists s'; auto 8].
    split; [assumption|]. split; [reflexivity|]. split; [auto|]. intros j I. left. destruct (so_lab s); [destruct I|right; exact I].
  - left. destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at in E; injection E as <-; exists s; flat|rewrite upd_off in E by exact Q; exists s'; auto 8].
    split; [assumption|]. split; [reflexivity|]. split; [discriminate|auto].
  - left. destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at in E; discriminate E|rewrite upd_off in E by exact Q; exists s'; auto 8].
Qed.
Lemma step_wr x y w : Hstep x y -> In w (g_wr (h_log y)) -> In w (g_wr (h_log x)) \/
  exists a s, p_fcur (h_p x) = Some a /\ p_heap (h_p x) a = Some s /\ wv_no w = pred (p_got (h_p x)) /\ forall j, wv_src w = Some j -> (wv_fin w = true /\ so_fin s = Some j) \/ (wv_fin w = false /\ In j (so_lab s)).
Proof.
  intros S I. destruct S; flat; auto; apply in_app_or in I as [I|[<-|[]]]; auto; right; exists a, s; cbn [wv_no wv_src wv_fin]; repeat split; auto.
  - intros j E. right. split; [reflexivity|]. destruct (so_lab s); [discriminate E|]. injection E as ->. left. reflexivity.
  - discriminate.
Qed.
Lemma step_got x y : Hstep x y -> p_got (h_p x) <= p_got (h_p y).
Proof. intros S. destruct S; flat; auto. Qed.
Lemma step_cur x y a : Hstep x y -> p_fcur (h_p y) = Some a ->
  (p_fcur (h_p x) = Some a /\ p_got (h_p y) = p_got (h_p x) /\ (p_heap (h_p x) a <> None -> p_heap (h_p y) a <> None)) \/ exists s, p_heap (h_p y) a = Some s /\ S (so_no s) = p_got (h_p y).
Proof.
  intros S E. destruct S; flat; auto; try discriminate E.
  1: { injection E as <-. right. eexists. rewrite upd_at. split; reflexivity. }
  all: left; repeat split; auto; intros Z; unfold upd; match goal with |- context [?u =? ?v] => destruct (Nat.eqb_spec u v) end; [congruence|exact Z].
Qed.
Lemma step_wait x y a : Hstep x y -> p_wait (h_p y) = Some a -> p_wait (h_p x) = Some a \/ (p_heap (h_p x) a = None /\ p_bcur (h_p y) = p_bcur (h_p x)).
Proof.
  intros S E. destruct S; flat; auto; try discriminate E. destruct (so_far K (snd (c_at c))); [|discriminate E]. injection E as <-. auto.
Qed.
Lemma step_own x y a : Hstep x y -> p_bcur (h_p y) = Some a -> (p_bcur (h_p x) = Some a /\ g_for (h_log y) = g_for (h_log x) /\ (put_now (p_back (h_p y)) = [] -> put_now (p_back (h_p x)) = [])) \/
  (p_wait (h_p x) = Some a /\ p_wait (h_p y) = None /\ b_cur (p_back (h_p x)) = None /\ exists s, p_heap (h_p x) a = Some s /\ p_heap (h_p y) a = Some s /\ g_for (h_log y) = g_for (h_log x) ++ [so_no s]).
Proof.
  intros S E. destruct S; flat; auto.
  - left. repeat split; auto. unfold put_now, more_back. cbn. destruct (b_cur (p_back p)); auto.
  - right. injection E as <-. inversion H1; subst. eauto 8.
  - assert (E' : bc = Some a) by (destruct v; auto; discriminate E). left. repeat split; auto. unfold put_now. inversion H; subst; flat; auto; try discriminate E.
    + destruct (H0 Logic.I).
    + match goal with C : b_cur bk = Some _ |- _ => rewrite C end. intros Z. apply app_eq_nil in Z. tauto.
Qed.
End ONE.

(** ** All clients *)
Section ALL.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat) (thr : nat -> nat) (tries : nat).
Local Abbreviation Mstep := (mstep K Sg kf cap thr tries).
Local Abbreviation Mrun := (mrun K Sg kf cap thr tries).
Implicit Types (m : mst K).
(** Read number [j] on the connection where request [n] of client [k] was
    sent was taken for a message made from that request. *)
Definition SrcAt (m : mst K) (k n : nat) (f : bool) (j : nat) : Prop :=
  let u := m_up m (m_src m k n) in exists e, nth_error (u_rd u) j = Some e /\ rv_fin e = f /\ nth_error (u_for u) (rv_no e) = Some (k, n).
(** Nothing was read for this stream. *)
Definition Clean (m : mst K) (k : nat) (s : stream) : Prop := so_fin s = None /\ so_lab s = [] /\ forall w, In w (cs_wr (m_cl m k)) -> wv_no w = so_no s -> wv_src w = None.
Record Good (m : mst K) : Prop := mkGood {
  gd_own : forall c k a, u_own (m_up m c) = Some (k, a) -> exists s, cs_heap (m_cl m k) a = Some s /\ m_src m k (so_no s) = c /\ nth_error (u_for (m_up m c)) (pred (length (u_for (m_up m c)))) = Some (k, so_no s) /\
    (put_now (u_back (m_up m c)) = [] -> Clean m k s);
  gd_wait : forall k a, cs_wait (m_cl m k) = Some a -> (forall c, u_own (m_up m c) <> Some (k, a)) /\ forall s, cs_heap (m_cl m k) a = Some s -> Clean m k s;
  gd_cur : forall k a, cs_cur (m_cl m k) = Some a -> exists s, cs_heap (m_cl m k) a = Some s /\ S (so_no s) = cs_got (m_cl m k);
  gd_no : forall k a s, cs_heap (m_cl m k) a = Some s -> so_no s < cs_got (m_cl m k);
  gd_one : forall k a b s s', cs_heap (m_cl m k) a = Some s -> cs_heap (m_cl m k) b = Some s' -> so_no s = so_no s' -> a = b;
  gd_heap : forall k a s, cs_heap (m_cl m k) a = Some s -> (forall j, so_fin s = Some j -> SrcAt m k (so_no s) true j) /\ forall j, In j (so_lab s) -> SrcAt m k (so_no s) false j;
  gd_wr : forall k w, In w (cs_wr (m_cl m k)) -> wv_no w < cs_got (m_cl m k) /\ forall j, wv_src w = Some j -> SrcAt m k (wv_no w) (wv_fin w) j }.
(** The records of a connection are only added to. *)
Definition Adding (m m' : mst K) : Prop := forall c, More (u_rd (m_up m c)) (u_rd (m_up m' c)) /\ More (u_for (m_up m c)) (u_for (m_up m' c)).
Lemma src_add m m' k n f j : Adding m m' -> m_src m' k n = m_src m k n -> SrcAt m k n f j -> SrcAt m' k n f j.
Proof. intros A E (e & E1 & E2 & E3). unfold SrcAt. rewrite E. destruct (A (m_src m k n)) as (A1 & A2). exists e. split; [exact (more_nth _ _ _ _ A1 E1)|]. split; [exact E2|exact (more_nth _ _ _ _ A2 E3)]. Qed.
(** A client that does nothing. *)
Record Away (m m' : mst K) (k : nat) : Prop := mkAway { aw_cl : m_cl m' k = m_cl m k; aw_src : m_src m' k = m_src m k; aw_up : forall c a, u_own (m_up m' c) = Some (k, a) -> m_up m' c = m_up m c }.

Section STEP.
Variables (m : mst K) (k c : nat) (y : st K) (L : pool).
Hypothesis (G : Good m) (W : Whole K m) (A : Mine (m_up m c) k) (S : hstep K Sg kf cap (as_one K m k c) y) (Hl : Held K (after K m k c y L) k).
Local Notation m' := (after K m k c y L).
Lemma cl_here : m_cl m' k = cl_of K y. Proof. apply put_at. Qed.
Lemma run_adding : Adding m m'.
Proof.
  intros d. destruct (Nat.eq_dec d c) as [->|D]; [rewrite up_here|rewrite (up_there _ _ _ _ _ _ _ D); split; apply more_refl].
  split; [exact (on_rd _ _ _ (hstep_onward _ _ _ _ _ _ S))|apply more_app].
Qed.
(** Request [n] goes out now, in a stream for which nothing was read. *)
Definition Sent (n : nat) : Prop := exists a s, cs_wait (m_cl m k) = Some a /\ cs_heap (m_cl m k) a = Some s /\ so_no s = n /\ Clean m k s.
Lemma src_here n : m_src m' k n = m_src m k n \/ (m_src m' k n = c /\ Sent n).
Proof.
  cbn. unfold src_of, news. destruct (step_for _ _ S) as [E|(a & s & _ & Wt & _ & H & _ & E)]; rewrite E; cbn in *; rewrite <- (length_map snd (u_for (m_up m c))).
  - rewrite skipn_all. auto.
  - rewrite skipn_app, skipn_all, Nat.sub_diag. cbn. unfold set2. rewrite put_at. unfold put. destruct (Nat.eqb_spec n (so_no s)) as [->|]; [|auto]. right. split; [reflexivity|]. exists a, s. repeat split; auto; apply (proj2 (gd_wait _ G _ _ Wt) _ H).
Qed.
Lemma srcat_here n f j : SrcAt m k n f j -> ~ Sent n -> SrcAt m' k n f j.
Proof. intros X N. destruct (src_here n) as [E|(_ & E)]; [exact (src_add _ _ _ _ _ _ run_adding E X)|destruct (N E)]. Qed.
Lemma mine_up a : mine (m_up m c) k = Some a -> u_own (m_up m c) = Some (k, a). Proof. apply mine_own. Qed.
Lemma busy_log : length (u_for (m_up m c)) = length (b_log (u_back (m_up m c))).
Proof. pose proof (ln_len _ _ (proj1 W c)) as E. cbn in E. now rewrite length_map in E. Qed.
(** What a new read says. *)
Lemma new_src b s f j : cs_heap (m_cl m k) b = Some s -> New (as_one K m k c) y b f j -> SrcAt m' k (so_no s) f j.
Proof.
  intros H (O & P & e & E1 & E2 & E3). cbn in O, P, E3. apply mine_up in O. destruct (gd_own _ G _ _ _ O) as (s0 & H0 & R & N & _). rewrite H in H0. injection H0 as <-.
  unfold SrcAt. assert (X : m_src m' k (so_no s) = c).
  { destruct (src_here (so_no s)) as [E|(E & _)]; congruence. }
  rewrite X, up_here. exists e. split; [exact E1|]. split; [exact E2|]. cbn. eapply more_nth; [apply more_app|]. rewrite E3. unfold no_msg. now rewrite <- busy_log.
Qed.
(** A stream that is clean stays so, if its connection does not read for it. *)
Lemma clean_here b s s' : cs_heap (m_cl m k) b = Some s -> cs_heap (m_cl m' k) b = Some s' -> Clean m k s -> (u_own (m_up m c) = Some (k, b) -> put_now (u_back (m_up m c)) = []) -> Clean m' k s'.
Proof.
  intros H H' (C1 & C2 & C3) N. rewrite cl_here in H'. assert (NN : forall f j, ~ New (as_one K m k c) y b f j) by (intros f j (O & P & _); cbn in O, P; exact (P (N (mine_up _ O)))).
  destruct (step_heap _ _ _ _ S H') as [(s1 & H1 & No & F & La)|(H1 & _)]; cbn in H1; [|congruence]. rewrite H in H1. injection H1 as <-. split; [|split].
  - destruct (so_fin s') as [j|]; [|reflexivity]. destruct (F j eq_refl) as [X|X]; [congruence|destruct (NN _ _ X)].
  - destruct (so_lab s') as [|j l]; [reflexivity|]. destruct (La j (or_introl eq_refl)) as [X|X]; [rewrite C2 in X; destruct X|destruct (NN _ _ X)].
  - intros w I Q. rewrite cl_here in I. rewrite No in Q. destruct (step_wr _ _ _ S I) as [I'|(a & s0 & Cu & H0 & Nw & Sr)]; [exact (C3 w I' Q)|]. cbn in Cu, H0, Nw.
    destruct (gd_cur _ G _ _ Cu) as (s1 & H1 & Gt). rewrite H0 in H1. injection H1 as <-. assert (b = a) as -> by (apply (gd_one _ G k _ _ _ _ H H0); lia). rewrite H in H0. injection H0 as <-.
    destruct (wv_src w) as [j|]; [|reflexivity]. destruct (Sr j eq_refl) as [(_ & X)|(_ & X)]; [congruence|rewrite C2 in X; destruct X].
Qed.
Lemma sent_not n b s : Sent n -> cs_heap (m_cl m k) b = Some s -> so_no s = n -> Clean m k s.
Proof. intros (a & s0 & _ & H0 & N & C) H E. assert (a = b) as -> by (apply (gd_one _ G k _ _ _ _ H0 H); congruence). rewrite H in H0. now injection H0 as ->. Qed.
Lemma here_heap b s' : cs_heap (m_cl m' k) b = Some s' -> (forall j, so_fin s' = Some j -> SrcAt m' k (so_no s') true j) /\ forall j, In j (so_lab s') -> SrcAt m' k (so_no s') false j.
Proof.
  intros H'. rewrite cl_here in H'. destruct (step_heap _ _ _ _ S H') as [(s & H & No & F & La)|(_ & _ & _ & _ & F & La & _)]; cbn in *.
  - destruct (gd_heap _ G _ _ _ H) as (G1 & G2). rewrite No. split; intros j E.
    + destruct (F j E) as [X|X]; [|exact (new_src _ _ _ _ H X)]. apply srcat_here; [exact (G1 j X)|]. intros Q. destruct (sent_not _ _ _ Q H eq_refl) as (C & _). congruence.
    + destruct (La j E) as [X|X]; [|exact (new_src _ _ _ _ H X)]. apply srcat_here; [exact (G2 j X)|]. intros Q. destruct (sent_not _ _ _ Q H eq_refl) as (_ & C & _). rewrite C in X. destruct X.
  - rewrite F, La. split; [discriminate|contradiction].
Qed.
Lemma here_wr w : In w (cs_wr (m_cl m' k)) -> wv_no w < cs_got (m_cl m' k) /\ forall j, wv_src w = Some j -> SrcAt m' k (wv_no w) (wv_fin w) j.
Proof.
  rewrite cl_here. intros I. pose proof (step_got _ _ S) as Le. cbn in Le. cbn [cl_of cs_got]. destruct (step_wr _ _ _ S I) as [I'|(a & s & Cu & H & N & Sr)]; cbn in *.
  - destruct (gd_wr _ G _ _ I') as (G1 & G2). split; [lia|]. intros j E. apply srcat_here; [exact (G2 j E)|]. intros (b & s & _ & _ & N & _ & _ & C). rewrite (C w I' (eq_sym N)) in E. discriminate E.
  - destruct (gd_cur _ G _ _ Cu) as (s1 & H1 & Gt). rewrite H in H1. injection H1 as <-. split; [lia|]. intros j E. rewrite N. replace (pred (cs_got (m_cl m k))) with (so_no s) by lia. destruct (gd_heap _ G _ _ _ H) as (G1 & G2).
    destruct (Sr j E) as [(-> & X)|(-> & X)]; (apply srcat_here; [auto|]); intros Q; destruct (sent_not _ _ _ Q H eq_refl) as (C1 & C2 & _); [congruence|rewrite C2 in X; destruct X].
Qed.
Lemma here_own d a : u_own (m_up m' d) = Some (k, a) -> exists s, cs_heap (m_cl m' k) a = Some s /\ m_src m' k (so_no s) = d /\ nth_error (u_for (m_up m' d)) (pred (length (u_for (m_up m' d)))) = Some (k, so_no s) /\
    (put_now (u_back (m_up m' d)) = [] -> Clean m' k s).
Proof.
  intros O. pose proof (Hl _ _ O) as Hp. destruct (cs_heap (m_cl m' k) a) as [s'|] eqn:H'; [|congruence]. clear Hp. exists s'. split; [reflexivity|].
  destruct (Nat.eq_dec d c) as [->|D].
  - rewrite up_here in *. cbn in O. destruct (p_bcur (h_p y)) as [a1|] eqn:B; [|discriminate O]. injection O as ->. pose proof H' as H2. rewrite cl_here in H2. destruct (step_own _ _ _ S B) as [(B0 & F & Pu)|(Wt & _ & Cu & s & H & _ & F)]; cbn in *.
    + apply mine_up in B0. destruct (gd_own _ G _ _ _ B0) as (s & H & R & N & C). destruct (step_heap _ _ _ _ S H2) as [(s1 & H1 & No & _)|(H1 & _)]; cbn in H1; [|congruence]. rewrite H in H1. injection H1 as <-. rewrite No.
      assert (Nw : news K (m_up m c) y = []) by (unfold news; rewrite F; cbn; rewrite <- (length_map snd); apply skipn_all). split; [|split].
      * destruct (src_here (so_no s)) as [X|(X & _)]; cbn in X; congruence.
      * rewrite Nw, app_nil_r. exact N.
      * intros Z. apply (clean_here _ _ _ H H'); auto.
    + destruct (step_heap _ _ _ _ S H2) as [(s1 & H1 & No & _)|(H1 & _)]; cbn in H1; [|congruence]. rewrite H in H1. injection H1 as <-. rewrite No.
      assert (Nw : news K (m_up m c) y = [so_no s]) by (unfold news; rewrite F; cbn; rewrite <- (length_map snd), skipn_app, skipn_all, Nat.sub_diag; reflexivity). destruct (gd_wait _ G _ _ Wt) as (G1 & G2). split; [|split].
      * unfold src_of. rewrite Nw. unfold set2. now rewrite !put_at.
      * rewrite Nw. cbn. rewrite length_app, Nat.add_1_r. cbn. apply nth_last.
      * intros _. apply (clean_here _ _ _ H H'); [exact (G2 _ H)|]. intros X. destruct (G1 _ X).
  - rewrite (up_there _ _ _ _ _ _ _ D) in *. destruct (gd_own _ G _ _ _ O) as (s & H & R & N & C). pose proof H' as H2. rewrite cl_here in H2. destruct (step_heap _ _ _ _ S H2) as [(s1 & H1 & No & _)|(H1 & _)]; cbn in H1; [|congruence]. rewrite H in H1. injection H1 as <-. rewrite No.
    assert (NO : u_own (m_up m c) <> Some (k, a)) by (intros X; destruct (gd_own _ G _ _ _ X) as (s2 & H3 & R3 & _); congruence). split; [|split; [exact N|]].
    + destruct (src_here (so_no s)) as [X|(_ & a2 & s2 & Wt & H3 & E3 & _)]; [congruence|]. assert (a2 = a) as -> by (apply (gd_one _ G k _ _ _ _ H3 H E3)). destruct (proj1 (gd_wait _ G _ _ Wt) _ O).
    + intros Z. apply (clean_here _ _ _ H H'); [auto|]. intros X. destruct (NO X).
Qed.
Lemma here_wait a : cs_wait (m_cl m' k) = Some a -> (forall d, u_own (m_up m' d) <> Some (k, a)) /\ forall s, cs_heap (m_cl m' k) a = Some s -> Clean m' k s.
Proof.
  intros E. pose proof E as E'. rewrite cl_here in E'. destruct (step_wait _ _ _ S E') as [Wt|(H & B)]; cbn in *.
  - destruct (gd_wait _ G _ _ Wt) as (G1 & G2). split.
    + intros d O. change (u_own (m_up (after K m k c y L) d) = Some (k, a)) in O. destruct (Nat.eq_dec d c) as [->|D]; [|rewrite (up_there _ _ _ _ _ _ _ D) in O; exact (G1 _ O)]. rewrite up_here in O. cbn in O. destruct (p_bcur (h_p y)) as [a1|] eqn:B; [|discriminate O]. injection O as ->.
      destruct (step_own _ _ _ S B) as [(B0 & _)|(_ & X & _)]; cbn in *; [exact (G1 _ (mine_up _ B0))|congruence].
    + intros s' H'. change (cs_heap (m_cl (after K m k c y L) k) a = Some s') in H'. pose proof H' as H2. rewrite cl_here in H2. destruct (step_heap _ _ _ _ S H2) as [(s & H & _)|(H & Cu & No & _ & F & La & _)]; cbn in *; [apply (clean_here _ _ _ H H'); [exact (G2 _ H)|intros X; destruct (G1 _ X)]|].
      split; [exact F|]. split; [exact La|]. intros w I Q. rewrite cl_here in I. destruct (step_wr _ _ _ S I) as [I'|(b & s0 & Cu' & _)]; cbn in *; [|congruence]. destruct (gd_wr _ G _ _ I'). lia.
  - split.
    + intros d O. change (u_own (m_up (after K m k c y L) d) = Some (k, a)) in O. destruct (Nat.eq_dec d c) as [->|D].
      * rewrite up_here in O. cbn in O. rewrite B in O. destruct (mine (m_up m c) k) as [a1|] eqn:M; [|discriminate O]. injection O as ->. destruct (gd_own _ G _ _ _ (mine_up _ M)) as (s & H1 & _). congruence.
      * rewrite (up_there _ _ _ _ _ _ _ D) in O. destruct (gd_own _ G _ _ _ O) as (s & H1 & _). congruence.
    + intros s' H'. change (cs_heap (m_cl (after K m k c y L) k) a = Some s') in H'. rewrite cl_here in H'. destruct (step_heap _ _ _ _ S H') as [(s & H1 & _)|(_ & Cu & No & _ & F & La & _)]; cbn in *; [congruence|].
      split; [exact F|]. split; [exact La|]. intros w I Q. rewrite cl_here in I. destruct (step_wr _ _ _ S I) as [I'|(b & s0 & Cu' & _)]; cbn in *; [|congruence]. destruct (gd_wr _ G _ _ I'). lia.
Qed.
Lemma here_cur a : cs_cur (m_cl m' k) = Some a -> exists s, cs_heap (m_cl m' k) a = Some s /\ Datatypes.S (so_no s) = cs_got (m_cl m' k).
Proof.
  rewrite cl_here. cbn. intros E. destruct (step_cur _ _ _ S E) as [(E0 & Gt & H)|X]; [|exact X]. cbn in *. destruct (gd_cur _ G _ _ E0) as (s & H0 & N). destruct (p_heap (h_p y) a) as [s'|] eqn:H'; [|destruct H; congruence].
  exists s'. split; [reflexivity|]. destruct (step_heap _ _ _ _ S H') as [(s1 & H1 & No & _)|(H1 & _)]; cbn in *; congruence.
Qed.
Lemma here_no a s' : cs_heap (m_cl m' k) a = Some s' -> so_no s' < cs_got (m_cl m' k).
Proof.
  rewrite cl_here. cbn. intros H'. pose proof (step_got _ _ S) as Le. destruct (step_heap _ _ _ _ S H') as [(s & H & No & _)|(_ & _ & No & Gt & _)]; cbn in *; [pose proof (gd_no _ G _ _ _ H)|]; lia.
Qed.
Lemma here_one a b s s' : cs_heap (m_cl m' k) a = Some s -> cs_heap (m_cl m' k) b = Some s' -> so_no s = so_no s' -> a = b.
Proof.
  rewrite cl_here. cbn. intros Ha Hb E. destruct (step_heap _ _ _ _ S Ha) as [(s1 & H1 & N1 & _)|(H1 & _ & N1 & _ & _ & _ & F1)], (step_heap _ _ _ _ S Hb) as [(s2 & H2 & N2 & _)|(H2 & _ & N2 & _ & _ & _ & F2)]; cbn in *.
  - apply (gd_one _ G k _ _ _ _ H1 H2). congruence.
  - pose proof (gd_no _ G _ _ _ H1). lia.
  - pose proof (gd_no _ G _ _ _ H2). lia.
  - congruence.
Qed.
End STEP.
(** [Good], client by client. *)
Definition GoodAt (m : mst K) (k : nat) : Prop :=
  (forall c a, u_own (m_up m c) = Some (k, a) -> exists s, cs_heap (m_cl m k) a = Some s /\ m_src m k (so_no s) = c /\ nth_error (u_for (m_up m c)) (pred (length (u_for (m_up m c)))) = Some (k, so_no s) /\ (put_now (u_back (m_up m c)) = [] -> Clean m k s)) /\
  (forall a, cs_wait (m_cl m k) = Some a -> (forall c, u_own (m_up m c) <> Some (k, a)) /\ forall s, cs_heap (m_cl m k) a = Some s -> Clean m k s) /\
  (forall a, cs_cur (m_cl m k) = Some a -> exists s, cs_heap (m_cl m k) a = Some s /\ S (so_no s) = cs_got (m_cl m k)) /\
  (forall a s, cs_heap (m_cl m k) a = Some s -> so_no s < cs_got (m_cl m k)) /\
  (forall a b s s', cs_heap (m_cl m k) a = Some s -> cs_heap (m_cl m k) b = Some s' -> so_no s = so_no s' -> a = b) /\
  (forall a s, cs_heap (m_cl m k) a = Some s -> (forall j, so_fin s = Some j -> SrcAt m k (so_no s) true j) /\ forall j, In j (so_lab s) -> SrcAt m k (so_no s) false j) /\
  (forall w, In w (cs_wr (m_cl m k)) -> wv_no w < cs_got (m_cl m k) /\ forall j, wv_src w = Some j -> SrcAt m k (wv_no w) (wv_fin w) j).
Lemma good_at m : Good m <-> forall k, GoodAt m k.
Proof.
  split; [intros [A B C D E F G] k; repeat split; try apply (B k a H); try apply (F k a s H); try apply (G k w H); eauto|].
  intros H. split; intros k; try intros j; destruct (H k) as (A & B & C & D & E & F & G); try (destruct (H j) as (A' & _)); eauto.
Qed.
Lemma good_away m m' k : GoodAt m k -> Adding m m' -> Away m m' k -> GoodAt m' k.
Proof.
  intros (A & B & C & D & E & F & G) Ad [Cl So Up]. assert (Cn : forall s, Clean m k s -> Clean m' k s) by (intros s; unfold Clean; now rewrite Cl).
  assert (Sr : forall n f j, SrcAt m k n f j -> SrcAt m' k n f j) by (intros n f j; apply (src_add _ _ _ _ _ _ Ad); now rewrite So). unfold GoodAt. rewrite Cl, So. repeat apply conj; auto.
  - intros c a O. pose proof (Up _ _ O) as X. rewrite X in *. destruct (A _ _ O) as (s & H1 & H2 & H3 & H4). exists s. auto 6.
  - intros a Wt. destruct (B _ Wt) as (B1 & B2). split; [|auto]. intros c O. pose proof (Up _ _ O) as X. rewrite X in O. exact (B1 _ O).
  - intros a s H. destruct (F _ _ H) as (F1 & F2). auto.
  - intros w I. destruct (G _ I) as (G1 & G2). auto.
Qed.
Theorem good_step m m' : Mstep m m' -> Whole K m -> Good m -> Good m'.
Proof.
  intros St W G. apply good_at. intros j. destruct St as [k c y L A S T Hl|k c a s sv r b' O Wt Cu H Cs Pu Tr B F|t l c b r E].
  - destruct (Nat.eq_dec j k) as [->|N].
    + repeat apply conj; [eapply here_own|eapply here_wait|eapply here_cur|eapply here_no|eapply here_one|eapply here_heap|eapply here_wr]; eassumption.
    + apply (good_away m); [exact (proj1 (good_at m) G j)|exact (run_adding _ _ _ _ _ S)|]. split.
      * exact (put_off _ _ _ _ N).
      * cbn. unfold src_of. destruct (news K (m_up m c) y); [reflexivity|]. exact (put_off _ _ _ _ N).
      * intros d a O. destruct (Nat.eq_dec d c) as [->|D]; [|exact (up_there _ _ _ _ _ _ _ D)]. rewrite up_here in O. cbn in O. destruct (p_bcur (h_p y)); [|discriminate O]. injection O as E _. congruence.
  - assert (Ad : Adding m (M (put k (set_wait K (m_cl m k) a s (s_h sv)) (m_cl m)) (put c (let_go (m_up m c) b') (m_up m)) (m_pool m) (m_src m) (set2 k (so_no s) (S (m_try m k (so_no s))) (m_try m)))).
    { intros d. cbn. unfold put. destruct (Nat.eqb_spec d c) as [->|]; split; apply more_refl. }
    destruct (Nat.eq_dec j k) as [->|N].
    + destruct (proj1 (good_at m) G k) as (G1 & G2 & G3 & G4 & G5 & G6 & G7). destruct (G1 _ _ O) as (s0 & H0 & R0 & N0 & C0). rewrite H in H0. injection H0 as <-. assert (C1 : Clean m k s) by (apply C0; unfold put_now; now rewrite Cs).
      set (m1 := M _ _ _ _ _) in *. assert (Ecl : m_cl m1 k = set_wait K (m_cl m k) a s (s_h sv)) by apply put_at.
      assert (Up : forall d e, u_own (m_up m1 d) = Some (k, e) -> d <> c /\ m_up m1 d = m_up m d). { intros d e. cbn. unfold put. destruct (Nat.eqb_spec d c) as [->|]; [discriminate|auto]. }
      assert (Cn : forall t, Clean m k t -> Clean m1 k t) by (intros t; unfold Clean; now rewrite Ecl).
      assert (Hp : forall b t', cs_heap (m_cl m1 k) b = Some t' -> exists t, cs_heap (m_cl m k) b = Some t /\ so_no t' = so_no t /\ so_fin t' = so_fin t /\ so_lab t' = so_lab t /\ (Clean m1 k t -> Clean m1 k t')).
      { intros b t'. rewrite Ecl. cbn. unfold upd. destruct (Nat.eqb_spec b a) as [->|]; [intros [= <-]; exists s; auto 8|intros X; exists t'; auto 8]. }
      assert (Sr : forall n f i, SrcAt m k n f i -> SrcAt m1 k n f i) by (intros n f i; exact (src_add _ _ _ _ _ _ Ad eq_refl)).
      assert (Hs : forall b t, cs_heap (m_cl m k) b = Some t -> exists t', cs_heap (m_cl m1 k) b = Some t' /\ so_no t' = so_no t /\ (Clean m1 k t -> Clean m1 k t')).
      { intros b t X. rewrite Ecl. cbn. unfold upd. destruct (Nat.eqb_spec b a) as [->|]; [|eauto]. rewrite H in X. injection X as <-. eexists. split; [reflexivity|]. split; [reflexivity|auto]. }
      unfold GoodAt. repeat apply conj.
      * intros d e X. destruct (Up _ _ X) as (D & Q). rewrite Q in *. destruct (G1 _ _ X) as (t & H1 & H2 & H3 & H4). destruct (Hs _ _ H1) as (t' & H5 & H6 & H7). exists t'. rewrite H6. auto 8.
      * intros e X. rewrite Ecl in X. cbn in X. injection X as <-. split.
        -- intros d X. destruct (Up _ _ X) as (D & Q). rewrite Q in X. destruct (G1 _ _ X) as (t & H1 & H2 & _). congruence.
        -- intros t' X. destruct (Hp _ _ X) as (t & H1 & _ & _ & _ & H5). apply H5, Cn. congruence.
      * intros e X. rewrite Ecl in X |- *. destruct (G3 _ X) as (t & H1 & H2). destruct (Hs _ _ H1) as (t' & H5 & H6 & _). rewrite Ecl in H5. exists t'. rewrite H6. auto.
      * intros b t' X. destruct (Hp _ _ X) as (t & H1 & -> & _). rewrite Ecl. exact (G4 _ _ H1).
      * intros b d t t' X Y Q. destruct (Hp _ _ X) as (t1 & H1 & E1 & _), (Hp _ _ Y) as (t2 & H2 & E2 & _). apply (G5 _ _ _ _ H1 H2). congruence.
      * intros b t' X. destruct (Hp _ _ X) as (t & H1 & -> & -> & -> & _). destruct (G6 _ _ H1). auto.
      * intros w I. rewrite Ecl in I |- *. destruct (G7 _ I). auto.
    + apply (good_away m); [exact (proj1 (good_at m) G j)|exact Ad|]. split; [exact (put_off _ _ _ _ N)|reflexivity|]. intros d e. cbn. unfold put. destruct (Nat.eqb_spec d c) as [->|]; [discriminate|auto].
  - apply (good_away m); [exact (proj1 (good_at m) G j)|intros d; split; apply more_refl|split; reflexivity].
Qed.
Theorem good_run m : Mrun m -> Good m.
Proof.
  induction 1 as [m (B & ->)|m m' R IH S]; [|exact (good_step _ _ S (whole_run _ _ _ _ _ _ _ R) IH)]. split; cbn; try discriminate; try contradiction.
Qed.
(** A response to client [k]: which request it is for, from where it was
    read, and for what. *)
Theorem pool_paired m k w j : Mrun m -> In w (cs_wr (m_cl m k)) -> wv_src w = Some j -> SrcAt m k (wv_no w) (wv_fin w) j.
Proof. intros R I E. exact (proj2 (gd_wr _ (good_run _ R) _ _ I) j E). Qed.

(** ** The facts, for each client *)
Definition uqc (c n : nat) : msg := Msg (Up c) Outof n.
Definition usc (c n : nat) : msg := Msg (Up c) Into n.
Inductive m_says (k : nat) (m : mst K) : fact -> Prop :=
(* its own connection *)
| MsReq n a : nth_error (c_from (cs_cl (m_cl m k))) n = Some a -> m_says k m (Begins (cq n) a)
| MsReqEnd n a : In (n, a) (c_upto (cs_cl (m_cl m k))) -> m_says k m (Ends (cq n) a)
| MsRead n : n <= length (from_client K m k) -> m_says k m (Passed Down Into n)
| MsWrote n : n <= length (to_client K m k) -> m_says k m (Passed Down Outof n)
| MsWr i e : nth_error (cs_wr (m_cl m k)) i = Some e -> m_says k m (Begins (cs i) (fst (wv_at e)))
| MsWrEnd i e : nth_error (cs_wr (m_cl m k)) i = Some e -> m_says k m (Ends (cs i) (snd (wv_at e)))
| MsWrKind i e : nth_error (cs_wr (m_cl m k)) i = Some e -> m_says k m (IsKind (cs i) (kind_of (wv_fin e)))
| MsWrFor i e : nth_error (cs_wr (m_cl m k)) i = Some e -> m_says k m (Answers (cs i) (cq (wv_no e)))
| MsWrOwn i e : nth_error (cs_wr (m_cl m k)) i = Some e -> wv_src e = None -> m_says k m (OwnMade (cs i))
| MsKept n : n < c_n (cs_cl (m_cl m k)) -> m_says k m (GoesOn Down n)
| MsShut : cs_end (m_cl m k) = true -> m_says k m (Shut Down)
(* any connection to the server *)
| MsSent c n : n <= length (to_server K m c) -> m_says k m (Passed (Up c) Outof n)
| MsCame c n : n <= length (from_server K m c) -> m_says k m (Passed (Up c) Into n)
| MsPut c i a : nth_error (u_put (m_up m c)) i = Some a -> m_says k m (Begins (uqc c i) a)
| MsPutEnd c i a : In (i, a) (u_whole (m_up m c)) -> m_says k m (Ends (uqc c i) a)
| MsUpKept c i a : In (i, a) (u_whole (m_up m c)) -> m_says k m (GoesOn (Up c) i)
| MsRd c i e : nth_error (u_rd (m_up m c)) i = Some e -> m_says k m (Begins (usc c i) (fst (rv_at e)))
| MsRdEnd c i e : nth_error (u_rd (m_up m c)) i = Some e -> m_says k m (Ends (usc c i) (snd (rv_at e)))
| MsRdKind c i e : nth_error (u_rd (m_up m c)) i = Some e -> m_says k m (IsKind (usc c i) (kind_of (rv_fin e)))
| MsRdFor c i e : nth_error (u_rd (m_up m c)) i = Some e -> m_says k m (Answers (usc c i) (uqc c (rv_no e)))
| MsUpShut c : b_ph (u_back (m_up m c)) = CClosed -> m_says k m (Shut (Up c))
(* between the two: only what is this client's *)
| MsFor c i q : nth_error (u_for (m_up m c)) i = Some (k, q) -> m_says k m (MadeFrom (uqc c i) (cq q))
| MsWrFrom i e j : nth_error (cs_wr (m_cl m k)) i = Some e -> wv_src e = Some j -> m_says k m (MadeFrom (cs i) (usc (m_src m k (wv_no e)) j)).
Local Hint Constructors m_says : core.
(** What a step keeps of one line. *)
Record Line_on (u u' : uside) : Prop := mkLineOn {
  lo_sent : More (b_sent (u_back u)) (b_sent (u_back u')); lo_in : More (u_in u) (u_in u'); lo_for : More (u_for u) (u_for u'); lo_put : More (u_put u) (u_put u');
  lo_whole : More (u_whole u) (u_whole u'); lo_rd : More (u_rd u) (u_rd u'); lo_shut : b_ph (u_back u) = CClosed -> b_ph (u_back u') = CClosed }.
Record Client_on (x x' : cside K) : Prop := mkClientOn {
  co_from : More (c_from (cs_cl x)) (c_from (cs_cl x')); co_upto : More (c_upto (cs_cl x)) (c_upto (cs_cl x')); co_had : More (c_had (cs_cl x)) (c_had (cs_cl x')); co_n : c_n (cs_cl x) <= c_n (cs_cl x');
  co_out : More (cs_out x) (cs_out x'); co_wr : More (cs_wr x) (cs_wr x'); co_end : cs_end x = true -> cs_end x' = true }.
Lemma line_on_refl u : Line_on u u. Proof. split; auto using more_refl. Qed.
Lemma client_on_refl x : Client_on x x. Proof. split; auto using more_refl. Qed.
Lemma m_onward m m' : Mstep m m' -> (forall c, Line_on (m_up m c) (m_up m' c)) /\ forall k, Client_on (m_cl m k) (m_cl m' k).
Proof.
  intros S. destruct S as [k c y L A S T Hl|k c a s sv r b' O Wt Cu H Cs Pu Tr B F|t l c b r E].
  - destruct (hstep_onward _ _ _ _ _ _ S) as [O1 O2 O3 O4 O5 O6 O7 O8 O9 O10 O11 O12 O13 O14]. split.
    + intros d. destruct (Nat.eq_dec d c) as [->|D]; [rewrite up_here; split; auto; apply more_app|rewrite (up_there _ _ _ _ _ _ _ D); apply line_on_refl].
    + intros j. cbn. unfold put. destruct (Nat.eqb_spec j k) as [->|]; [split; auto|apply client_on_refl].
  - split.
    + intros d. cbn. unfold put. destruct (Nat.eqb_spec d c) as [->|]; [|apply line_on_refl]. destruct (back_onward _ _ _ B) as (B1 & B2 & _). split; auto using more_refl.
    + intros j. cbn. unfold put. destruct (Nat.eqb_spec j k) as [->|]; [split; auto using more_refl|apply client_on_refl].
  - split; intros d; [apply line_on_refl|apply client_on_refl].
Qed.
(** Once something of the answer was written, the request is where it was. *)
Lemma src_stays m m' k w j : Mrun m -> Mstep m m' -> In w (cs_wr (m_cl m k)) -> wv_src w = Some j -> m_src m' k (wv_no w) = m_src m k (wv_no w).
Proof.
  intros R St I E. pose proof (good_run _ R) as G. destruct St as [i c y L A S T Hl| |]; [|reflexivity|reflexivity]. destruct (Nat.eq_dec k i) as [->|N].
  - destruct (src_here m i c y L G S (wv_no w)) as [X|(_ & a & s & _ & _ & Q & _ & _ & C)]; [exact X|]. rewrite (C w I (eq_sym Q)) in E. discriminate E.
  - cbn. unfold src_of. destruct (news K (m_up m c) y); [reflexivity|]. unfold set2. now rewrite put_off.
Qed.
Theorem m_grows m m' k f : Mrun m -> Mstep m m' -> m_says k m f -> m_says k m' f.
Proof.
  intros R S X. destruct (m_onward _ _ S) as (U & C). specialize (C k).
  destruct X as [n a E|n a E|n E|n E|i e E|i e E|i e E|i e E|i e E E2|n E|E|c n E|c n E|c i a E|c i a E|c i a E|c i e E|c i e E|c i e E|c i e E|c E|c i q E|i e j E E2];
    try (destruct C as [C1 C2 C3 C4 C5 C6 C7]); try (destruct (U c) as [U1 U2 U3 U4 U5 U6 U7]);
    try (econstructor; first [eapply more_nth; eassumption|eapply more_in; eassumption|assumption|lia|auto; fail]; fail).
  - apply more_len in C3. apply MsRead. unfold from_client in *. lia.
  - apply more_len in C5. apply MsWrote. unfold to_client in *. lia.
  - apply more_len in U1. apply MsSent. unfold to_server in *. lia.
  - apply more_len in U2. apply MsCame. unfold from_server in *. lia.
  - rewrite <- (src_stays _ _ _ _ _ R S (nth_error_In _ _ E) E2). apply MsWrFrom; [exact (more_nth _ _ _ _ C6 E)|exact E2].
Qed.
(** HAProxy's own pairing, for each client: a response for its request [q]
    that was made from one on connection [c] was made from one that HAProxy
    took for a message made from [q]. *)
Theorem m_paired m k i c j q u : Mrun m -> m_says k m (Answers (cs i) q) -> m_says k m (MadeFrom (cs i) (usc c j)) -> m_says k m (Answers (usc c j) u) -> m_says k m (MadeFrom u q).
Proof.
  intros R A F U. inversion A as [| | | | | | |i1 w E1| | | | | | | | | | | | | | |]; subst. inversion F as [| | | | | | | | | | | | | | | | | | | | | |i2 w2 j2 E2 Sw]; subst. rewrite E1 in E2. injection E2 as <-.
  destruct (pool_paired _ _ _ _ R (nth_error_In _ _ E1) Sw) as (e & Er & _ & Ef). inversion U as [| | | | | | | | | | | | | | | | | | |c3 i3 e3 E3| | |]; subst. rewrite Er in E3. injection E3 as <-. apply MsFor. exact Ef.
Qed.
Theorem one_maker m c i k k' q q' : m_says k m (MadeFrom (uqc c i) q) -> m_says k' m (MadeFrom (uqc c i) q') -> k = k' /\ q = q'.
Proof. intros A B. inversion A; subst. inversion B; subst. split; congruence. Qed.

(** ** The ports *)
Definition cport (k : nat) : port (mst K) := Port (fun m b => starts (from_client K m k) b) (fun m => to_client K m k).
Definition sport (c : nat) : port (mst K) := Port (fun m b => starts (from_server K m c) b) (fun m => to_server K m c).
Theorem port_adds : (forall k, Adds Mstep (cport k)) /\ forall c, Adds Mstep (sport c).
Proof. split; intros k m m' S; destruct (m_onward _ _ S) as (U & C); [destruct (co_out _ _ (C k)) as (x & E)|destruct (lo_sent _ _ (U k)) as (x & E)]; exists x; exact E. Qed.
Theorem port_fit : (forall k, Wider (cport k)) /\ forall c, Wider (sport c) /\ Fresh (minit K Sg) (sport c).
Proof. split; [|split]; [intros k m b x; apply starts_app|intros m b x; apply starts_app|intros m (B & ->); exists []; reflexivity]. Qed.
End ALL.
