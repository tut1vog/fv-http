(** * DELTA-O95 (file CacheFacts): what the order of a cache says of executions

    What is in it:
    - [line_exact], [line_once], [line_room]: the connections that the worker
      has and no request uses, each once, and no more than there is room for;
    - [line_fit]: each is below its two limits, with its timer set;
    - [apart_workers], [one_line]: no connection is in the queues of two
      workers, and a step changes the queue of one worker at most.

    Which one is used:
    - [takes_head]: an attempt takes the head of the queue of its own worker,
      and opens a connection only if that queue is empty;
    - [by_age], [head_latest]: the queue is in the order of the moments when the
      connections were given back, so the head is the one given back last.

    Which one goes:
    - [leaves_why]: one leaves the queue because it is taken, or it is closed
      for one of four causes;
    - [makes_room]: for want of room it is the last one, and only when the queue
      is full.  No request uses it, and its timer is the first of the queue to
      pass ([last_first]);
    - [room_used]: what follows is that the connection that needed the room
      becomes the head, unless the worker is ended between the two;
    - [shut_for_good]: what was closed carries no other attempt.

    With a worker that winds up: [quit_line]: it takes none, none is added, and
    no room is made.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Sorted.
From FvHttp Require Import Bytes HFServerRead.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxChunk.
From DMNgxProxy Require NgxProxy NgxProxyChunk.
From IVPair Require Import PoolView PoolLoans PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient OuterWorld TryRule TryBook TcpLine TcpWorld LifeWorld LifeTime LifeEnd CapWorld CapTime CacheWorld.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition set_of (t : tworld) (c : nat) : nat := match t_ent t (cq c) with Some e => e_set e | None => 0 end.
Definition Later (t : tworld) (a b : nat) : Prop := set_of t b <= set_of t a.
Lemma sorted_but {A : Type} (R : A -> A -> Prop) a x b : StronglySorted R (a ++ x :: b) -> StronglySorted R (a ++ b).
Proof.
  induction a as [|y a IH]; cbn; intros H; inversion H as [|? ? Hs Hf]; subst; [exact Hs|]. constructor; [exact (IH Hs)|]. rewrite Forall_app in *. destruct Hf as (F1 & F2). split; [exact F1|]. now inversion F2.
Qed.
Lemma sorted_eq {A : Type} (R S : A -> A -> Prop) l : (forall a b, In a l -> In b l -> R a b -> S a b) -> StronglySorted R l -> StronglySorted S l.
Proof.
  intros H Q. induction Q as [|a l Q IH F]; [constructor|]. constructor; [apply IH; intros x y Ix Iy; apply H; now right|]. rewrite Forall_forall in *. intros x Ix. apply H; [now left|now right|exact (F x Ix)].
Qed.
Lemma sorted_last {A : Type} (R : A -> A -> Prop) l c x : StronglySorted R (l ++ [c]) -> In x l -> R x c.
Proof.
  induction l as [|a l IH]; cbn; intros H I; [destruct I|]. inversion H as [|? ? Hs Hf]; subst. destruct I as [->|I]; [|exact (IH Hs I)]. rewrite Forall_forall in Hf. apply Hf, in_or_app. right. now left.
Qed.

Section WORLD.
Context {Tm : times}.
Variables (ca : caps) (ph : nat) (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (One : 0 < cp_req ca) (Two : 0 < cu_req ca).
Local Abbreviation Tstep := (tstep rd cd1 cd2 hostv).
Local Abbreviation Qhist := (qhist ca ph rd cd1 cd2 hostv).
Local Abbreviation Rank := (Rank ca ph).
Local Abbreviation Fact := (Fact ca ph).

Lemma ranks h M n : Qhist h M -> n <= M -> Rank (h n). Proof. exact (rank_all ca ph rd cd1 cd2 hostv One Two h M n). Qed.
Lemma qsteps h M n : Qhist h M -> n < M -> exists t' o', h (S n) = QW (next ca ph (z_c (h n)) t') (ord_next (h n) t') o' /\ Tstep (z_t (h n)) t' /\ Within ca ph (z_c (h n)) t' /\ Turns ca (h n) t' o'.
Proof. intros H L. pose proof (Hist.hi_step _ _ _ _ H n L) as S. inversion S as [t' o' T W R E]. exists t', o'. auto. Qed.
Lemma qhome q : Rank q -> Home (z_t q). Proof. intros R. exact (td_home _ (fa_tidy _ _ _ (ra_fact _ _ _ R))). Qed.

(** ** What is in it *)
Theorem line_exact h M n W c : Qhist h M -> n <= M -> In c (z_ord (h n) W) <-> Free (z_w (h n)) c /\ t_own (z_t (h n)) c = Some W.
Proof. intros H L. apply (ra_in _ _ _ (ranks _ _ _ H L)). Qed.
Theorem line_once h M n W : Qhist h M -> n <= M -> NoDup (z_ord (h n) W).
Proof. intros H L. apply (ra_nd _ _ _ (ranks _ _ _ H L)). Qed.
Lemma rank_room q W : Rank q -> len (z_ord q W) <= cu_room ca.
Proof.
  intros R. refine (Nat.le_trans _ _ _ _ (fa_room _ _ _ (ra_fact _ _ _ R) W)). apply NoDup_incl_length; [exact (ra_nd _ _ _ R W)|]. intros c I. apply (parks_in _ _ _ (fa_user _ _ _ (ra_fact _ _ _ R))). exact (proj1 (ra_in _ _ _ R W c) I).
Qed.
Theorem line_room h M n W : Qhist h M -> n <= M -> len (z_ord (h n) W) <= cu_room ca.
Proof. intros H L. exact (rank_room _ W (ranks _ _ _ H L)). Qed.
Theorem apart_workers h M n W V c : Qhist h M -> n <= M -> In c (z_ord (h n) W) -> In c (z_ord (h n) V) -> W = V.
Proof. intros H L A B. apply (line_exact _ _ _ _ _ H L) in A as (_ & A). apply (line_exact _ _ _ _ _ H L) in B as (_ & B). congruence. Qed.
Theorem one_line h M n : Qhist h M -> n < M -> exists W, forall V, V <> W -> z_ord (h (S n)) V = z_ord (h n) V.
Proof.
  intros H L. destruct (qsteps _ _ _ H L) as (t' & o' & E & S & _ & R). pose proof (ranks _ _ n H ltac:(lia)) as Ra. pose proof (qhome _ Ra) as Ho. rewrite E. cbn [z_ord]. set (q := h n) in *. destruct (t_one _ _ _ _ _ _ S) as (d & On).
  exists (match t_own t' d with Some W => W | None => Px 0 end). intros V N.
  assert (Ow : forall c, t_own (z_t q) c = Some V -> c <> d). { intros c O ->. pose proof (t_owner _ _ _ _ _ _ (Up d) Front V S O) as O'. cbn in O'. rewrite O' in N. now apply N. }
  destruct (line_step _ _ _ _ _ _ q t' o' V Ra S R) as [Q|k c (T & T') A _ _ _|k c l (T & T') A Eo _|c a b Eo _ Q Q' _]; [exact Q| | |]; exfalso.
  - pose proof (ho_tx _ Ho k c T) as (_ & O). rewrite A in O. symmetry in O. destruct (On c (Ow c O)) as (_ & B). apply B in T. congruence.
  - assert (I : In c (z_ord q V)) by (rewrite Eo; now left). apply (ra_in _ _ _ Ra) in I as (_ & O). destruct (On c (Ow c O)) as (_ & B). apply B in T'. unfold z_w in T. congruence.
  - assert (I : In c (z_ord q V)) by (rewrite Eo; apply in_or_app; right; now left). apply (ra_in _ _ _ Ra) in I as (_ & O). destruct (On c (Ow c O)) as (B & _). cbn [quit] in Q, Q'. unfold z_w in Q. rewrite B in Q'. congruence.
Qed.

(** ** Their timers *)
Lemma line_ent q W c : Rank q -> alive (t_ph (z_t q) W) = true -> In c (z_ord q W) -> exists e, t_ent (z_t q) (cq c) = Some e /\ e_kind e = KIdle /\ e_set e <= t_clk (z_t q) W /\ e_due e = e_set e + 60 * 1000.
Proof.
  intros R A I. apply (ra_in _ _ _ R) in I as (F & O). pose proof (ra_fact _ _ _ R) as Fa. pose proof (proj2 (idle_is _ _ _ (fa_tidy _ _ _ Fa) (fa_user _ _ _ Fa) O A) F) as H. fold (cq c) in H.
  pose proof (td_right _ (fa_tidy _ _ _ Fa) (cq c)) as Rg. unfold Right in Rg. fold (z_t q) in Rg, H. rewrite H in Rg. destruct (t_ent (z_t q) (cq c)) as [e|]; [|discriminate Rg]. destruct Rg as ([= K] & S1 & _ & _ & S2). exists e. split; [reflexivity|]. split; [now symmetry|].
  split; [revert S1; unfold clk_at, qowner; cbn [cq q_i q_s owner at_end]; now rewrite O|]. rewrite <- K in S2. exact (S2 eq_refl).
Qed.
Definition Aged (q : qworld) : Prop := forall W, alive (t_ph (z_t q) W) = true -> StronglySorted (Later (z_t q)) (z_ord q W).
Lemma aged_step q q' : qstep ca ph rd cd1 cd2 hostv q q' -> Rank q -> Aged q -> Aged q'.
Proof.
  intros Qs Ra Ag W Al. pose proof (rank_step _ _ _ _ _ _ One Two _ _ Qs Ra) as Ra'. destruct Qs as [t' o' S Wi R]. set (q' := QW (next ca ph (z_c q) t') (ord_next q t') o') in *. change (z_t q') with t' in *. change (z_ord q' W) with (ord_next q t' W) in *. pose proof (fa_tidy _ _ _ (ra_fact _ _ _ Ra)) as Td. fold (z_t q) in Td.
  assert (Was : forall c, t_own (z_t q) c = Some W -> alive (t_ph (z_t q) W) = true) by (intros c O; destruct (alive (t_ph (z_t q) W)) eqn:B; [reflexivity|destruct (dead_alive _ _ _ _ _ _ c W Td S O B Al)]).
  assert (Keep : forall c, In c (z_ord q W) -> In c (ord_next q t' W) -> set_of t' c = set_of (z_t q) c).
  { intros c I I'. pose proof (proj1 (ra_in _ _ _ Ra W c) I) as (_ & O). destruct (line_ent q W c Ra (Was c O) I) as (e & E & K & _). destruct (line_ent q' W c Ra' Al I') as (e' & E' & K' & _). change (z_t q') with t' in E'. unfold set_of. rewrite E, E'. now rewrite (idle_once _ _ _ _ _ _ _ _ _ S E K E' K'). }
  assert (Old : StronglySorted (Later (z_t q)) (z_ord q W)). { destruct (z_ord q W) as [|c l] eqn:El; [constructor|]. rewrite <- El. apply Ag. apply (Was c). apply (ra_in _ _ _ Ra). rewrite El. now left. }
  assert (Mono : forall l, incl l (z_ord q W) -> incl l (ord_next q t' W) -> StronglySorted (Later (z_t q)) l -> StronglySorted (Later t') l).
  { intros l I1 I2. apply sorted_eq. intros a b Ia Ib. unfold Later. rewrite (Keep a (I1 a Ia) (I2 a Ia)), (Keep b (I1 b Ib) (I2 b Ib)). auto. }
  destruct (line_step _ _ _ _ _ _ q t' o' W Ra S R) as [E|k d En A Fr N E|k d l _ _ E0 E|c a b E0 E _ _ _].
  - rewrite E in *. exact (Mono _ (incl_refl _) (incl_refl _) Old).
  - rewrite E in *. constructor; [apply Mono; [apply incl_refl|now apply incl_tl, incl_refl|exact Old]|]. apply Forall_forall. intros c I. unfold Later.
    assert (Id : In d (ord_next q t' W)) by (rewrite E; now left). assert (Ic : In c (ord_next q t' W)) by (rewrite E; now right). destruct (line_ent q' W d Ra' Al Id) as (e & Ee & Ke & _). change (z_t q') with t' in Ee. destruct (line_ent q' W c Ra' Al Ic) as (x & Ex & _ & Lx & _). change (z_t q') with t' in Ex, Lx. unfold set_of. rewrite Ee, Ex.
    destruct (put_now _ _ _ _ _ _ _ _ S Ee) as [E1|E1].
    + exfalso. pose proof (ho_tx _ (td_home _ Td) k d (proj1 En)) as (_ & O). rewrite A in O. symmetry in O. pose proof (td_right _ Td (cq d)) as Rg. unfold Right in Rg. rewrite E1, Ke in Rg. destruct Rg as (Hs & _). apply (idle_is _ _ _ Td (fa_user _ _ _ (ra_fact _ _ _ Ra)) O (Was d O)) in Hs. exact (proj2 Hs k (proj1 En)).
    + rewrite E1. replace (clk_at t' (cq d)) with (t_clk t' W); [exact Lx|]. pose proof (proj1 (ra_in _ _ _ Ra' W d) Id) as (_ & O). change (z_t q') with t' in O. unfold clk_at, qowner. cbn [cq q_i q_s owner at_end]. now rewrite O.
  - rewrite E in *. rewrite E0 in *. apply Mono; [now apply incl_tl, incl_refl|apply incl_refl|]. now inversion Old.
  - rewrite E in *. rewrite E0 in *. apply Mono; [intros x I; apply in_app_or in I; apply in_or_app; destruct I; [now left|right; now right]|apply incl_refl|exact (sorted_but _ _ _ _ Old)].
Qed.
Lemma aged_all h M n : Qhist h M -> n <= M -> Aged (h n).
Proof.
  intros H. induction n as [|n IH]; intros L; [intros W _; rewrite (qs_ord _ (Hist.hi_start _ _ _ _ H)); constructor|]. exact (aged_step _ _ (Hist.hi_step _ _ _ _ H n L) (ranks _ _ n H ltac:(lia)) (IH ltac:(lia))).
Qed.
Theorem by_age h M n W : Qhist h M -> n <= M -> alive (t_ph (z_t (h n)) W) = true -> StronglySorted (fun a b => set_of (z_t (h n)) b <= set_of (z_t (h n)) a) (z_ord (h n) W).
Proof. intros H L A. exact (aged_all _ _ _ H L W A). Qed.
Theorem head_latest h M n W c l d : Qhist h M -> n <= M -> alive (t_ph (z_t (h n)) W) = true -> z_ord (h n) W = c :: l -> In d l -> set_of (z_t (h n)) d <= set_of (z_t (h n)) c.
Proof. intros H L A E I. pose proof (aged_all _ _ _ H L W A) as Q. rewrite E in Q. inversion Q as [|? ? _ F]; subst. rewrite Forall_forall in F. exact (F d I). Qed.
(** The last one is the first whose timer passes. *)
Theorem last_first h M n W c l d e x : Qhist h M -> n <= M -> alive (t_ph (z_t (h n)) W) = true -> z_ord (h n) W = l ++ [c] -> In d l -> t_ent (z_t (h n)) (cq c) = Some e -> t_ent (z_t (h n)) (cq d) = Some x -> e_due e <= e_due x.
Proof.
  intros H L A E I Ee Ex. pose proof (ranks _ _ _ H L) as Ra. pose proof (aged_all _ _ _ H L W A) as Q. rewrite E in Q. pose proof (sorted_last _ _ _ _ Q I) as Le. unfold Later, set_of in Le. rewrite Ee, Ex in Le.
  destruct (line_ent _ W c Ra A) as (e0 & E0 & _ & _ & D0); [rewrite E; apply in_or_app; right; now left|]. destruct (line_ent _ W d Ra A) as (x0 & X0 & _ & _ & D1); [rewrite E; apply in_or_app; now left|]. assert (e0 = e) as -> by congruence. assert (x0 = x) as -> by congruence. lia.
Qed.
(** Each of them is below the limits of [CapWorld]. *)
Theorem line_fit h M n W c : Qhist h M -> n <= M -> alive (t_ph (z_t (h n)) W) = true -> In c (z_ord (h n) W) ->
  asks (z_w (h n)) c < cu_req ca /\ exists b e, r_born (z_c (h n)) (Up c) Front = Some b /\ t_ent (z_t (h n)) (cq c) = Some e /\ e_kind e = KIdle /\ e_set e <= b + cu_ms ca /\ e_due e = e_set e + 60 * 1000.
Proof.
  intros H L A I. pose proof (ranks _ _ _ H L) as Ra. pose proof (proj1 (ra_in _ _ _ Ra W c) I) as (F & O). split; [exact (proj2 (fa_up _ _ _ (ra_fact _ _ _ Ra) c) F)|]. destruct (fa_born _ _ _ (ra_fact _ _ _ Ra) (Up c) Front W O) as (b & B & _). destruct (line_ent _ W c Ra A I) as (e & E & K & _ & D).
  exists b, e. split; [exact B|]. split; [exact E|]. split; [exact K|]. split; [|exact D]. exact (proj1 (idle_due _ _ _ _ _ _ One Two (fun m => z_c (h m)) M n c b e (cache_under _ _ _ _ _ _ _ _ H) L E K B)).
Qed.

(** ** Which one is used *)
Theorem takes_head h M n k d : Qhist h M -> n < M -> Takes_up (z_w (h n)) (z_w (h (S n))) k d -> exists W, t_acc (z_t (h n)) (Dn k) = Some W /\
  ((z_ord (h n) W = [] /\ con_o (z_w (h n)) d = None /\ z_ord (h (S n)) W = []) \/ exists l, z_ord (h n) W = d :: l /\ z_ord (h (S n)) W = l).
Proof.
  intros H L Tk. destruct (qsteps _ _ _ H L) as (t' & o' & E & S & _ & R). pose proof (ranks _ _ n H ltac:(lia)) as Ra. pose proof (qhome _ Ra) as Ho. rewrite E in *. cbn [z_ord]. change (z_w (QW _ _ _)) with (t_w t') in Tk. set (q := h n) in *. destruct Tk as (T & T').
  pose proof (ho_tx _ (home_step _ _ _ _ _ _ S Ho) k d T') as (N & A). destruct (t_own t' d) as [W|] eqn:O; [|contradiction N; reflexivity].
  assert (Ac : t_acc (z_t q) (Dn k) = Some W) by (destruct (work_case _ _ _ _ _ _ S) as [El|(_ & Ea & _)]; [unfold z_w, t_w in T, T'; rewrite El in T'; congruence|congruence]).
  exists W. split; [exact Ac|]. pose proof (tu_take _ _ _ _ R W k d Ac (conj T T')) as Hd. destruct (t_one _ _ _ _ _ _ S) as (y & Oy).
  assert (Dy : d = y) by (destruct (Nat.eq_dec d y) as [Q|Q]; [exact Q|]; destruct (Oy d Q) as (_ & B); apply B in T'; unfold z_w in T; congruence).
  assert (Nd : ~ In d (ord_next q t' W)) by (intros I; apply (ord_is _ _ _ _ _ _ q t' W d Ra S) in I as (F & _); exact (proj2 F k T')).
  destruct (line_step _ _ _ _ _ _ q t' o' W Ra S R) as [Q|j c (T1 & T2) _ _ _ _|j c l (T1 & T2) _ Eo Q|c a b Eo Q Q1 Q2 _].
  - rewrite Q in *. destruct (z_ord q W) as [|c l]; [left; auto|]. destruct Nd. left. now symmetry.
  - exfalso. assert (c = y) as -> by (destruct (Nat.eq_dec c y) as [Z|Z]; [exact Z|]; destruct (Oy c Z) as (_ & B); apply B in T1; congruence). subst y.
    destruct (t_lent _ _ _ _ _ _ d S) as [_ _ B|_ [B|B] _ _]; [apply B in T'; unfold z_w in T; congruence| |exact (proj2 B j T1)]. destruct (ho_tx _ Ho j d T1) as (B1 & _). apply B1, (ho_own _ Ho), B.
  - right. rewrite Eo in Hd. subst c. exists l. split; [exact Eo|exact Q].
  - exfalso. assert (c = y) as -> by (destruct (Nat.eq_dec c y) as [Z|Z]; [exact Z|]; destruct (Oy c Z) as (B & _); cbn [quit] in Q1, Q2; unfold z_w in Q1; rewrite B in Q2; congruence). subst y.
    pose proof (t_last _ _ _ _ _ _ S (fa_user _ _ _ (ra_fact _ _ _ Ra))) as Lu. destruct (t_or_w _ _ _ _ _ _ S) as [Ew|Ps]; [unfold z_w in T; rewrite Ew in T'; congruence|]. unfold z_w, tx_of in T. unfold tx_of in T'. remember (t_w t') as w1 eqn:Ew1. destruct Ps as [|i p' P Al _ _|]; [cbn [o_px] in T'; congruence| |cbn [o_px] in T'; congruence].
    cbn [o_px] in T'. destruct (Nat.eq_dec k i) as [->|Ni]; [|rewrite after_off in T' by exact Ni; congruence]. rewrite after_at in T'. cbn [q_tx] in T'.
    pose proof (pbody_deal _ _ _ _ P) as De. destruct De as [(Z & _)|[(e & v & _ & _ & Z & _ & V & Op & _)|[(e & u & v & Z & _)|(e & u & _ & Z & _)]]]; cbn [as_one X.p_cs X.p_tx] in *; try (rewrite Z in T'; congruence); try congruence. assert (e = d) as -> by congruence. cbn [quit] in Q2. unfold con_o in Q2. cbn [o_px after m_cs] in Q2. rewrite V, Op in Q2. discriminate Q2.
Qed.

(** ** Which one goes *)
Theorem leaves_why h M n W c : Qhist h M -> n < M -> In c (z_ord (h n) W) -> ~ In c (z_ord (h (S n)) W) ->
  (exists k l, Takes_up (z_w (h n)) (z_w (h (S n))) k c /\ z_ord (h n) W = c :: l) \/
  (quit (z_w (h n)) (Up c) Front = false /\ quit (z_w (h (S n))) (Up c) Front = true /\ Why_shut (h n) (z_out (h (S n)) W) W c).
Proof.
  intros H L I N. destruct (qsteps _ _ _ H L) as (t' & o' & E & S & _ & R). pose proof (ranks _ _ n H ltac:(lia)) as Ra. rewrite E in *. cbn [z_ord z_out] in *. change (z_w (QW _ _ _)) with (t_w t'). set (q := h n) in *.
  destruct (line_step _ _ _ _ _ _ q t' o' W Ra S R) as [Q|k d _ _ _ _ Q|k d l Tk _ Eo Q|x a b Eo Q Q1 Q2 Wh]; rewrite Q in N.
  - contradiction.
  - destruct N. now right.
  - left. rewrite Eo in I. destruct I as [<-|I]; [eauto|contradiction].
  - right. assert (x = c) as -> by (rewrite Eo in I; apply in_app_or in I as [I|[I|I]]; [destruct N; apply in_or_app; now left|exact I|destruct N; apply in_or_app; now right]). auto.
Qed.
Lemma cut_last (l a b : list nat) c x : NoDup (l ++ [c]) -> l ++ [c] = a ++ x :: b -> ~ In c (a ++ b) -> a ++ b = l.
Proof.
  intros N E Nc. assert (x = c) as ->.
  { assert (I : In c (a ++ x :: b)) by (rewrite <- E; apply in_or_app; right; now left). apply in_app_or in I as [I|[I|I]]; [destruct Nc; apply in_or_app; now left|exact I|destruct Nc; apply in_or_app; now right]. }
  destruct b as [|y b] using rev_ind; [apply app_inj_tail in E as (-> & _); apply app_nil_r|]. exfalso. clear IHb. apply Nc. rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as (_ & <-). apply in_or_app. right. apply in_or_app. right. now left.
Qed.
Theorem makes_room h M n W d : Qhist h M -> n < M -> z_out (h n) W = None -> z_out (h (S n)) W = Some d -> exists l c, z_ord (h n) W = l ++ [c] /\ len (l ++ [c]) = cu_room ca /\ z_ord (h (S n)) W = l /\
  quit (z_w (h n)) (Up c) Front = false /\ quit (z_w (h (S n))) (Up c) Front = true /\ (forall k, X.tx_on (tx_of (z_w (h n)) k) <> Some c) /\ Goes_back ca (z_c (h n)) W d.
Proof.
  intros H L O O'. destruct (qsteps _ _ _ H L) as (t' & o' & E & S & _ & R). pose proof (ranks _ _ n H ltac:(lia)) as Ra. rewrite E in *. cbn [z_ord z_out] in *. change (z_w (QW _ _ _)) with (t_w t'). set (q := h n) in *. pose proof (tu_out _ _ _ _ R W) as U. rewrite O' in U. inversion U as [|l c d0 _ P Eo Le Q G|d0 Ou _| |]; [subst d0|congruence].
  assert (I : In c (z_ord q W)) by (rewrite Eo; apply in_or_app; right; now left). pose proof (proj1 (ra_in _ _ _ Ra W c) I) as (F & _). exists l, c. split; [exact Eo|]. split; [now rewrite <- Eo|]. split; [|split; [exact (open_quit _ _ (proj1 F))|split; [exact Q|split; [exact (proj2 F)|exact G]]]].
  assert (Nc : ~ In c (ord_next q t' W)) by (intros I'; apply (ord_is _ _ _ _ _ _ q t' W c Ra S) in I' as ((Op & _) & _); rewrite (open_quit _ _ Op) in Q; discriminate Q). pose proof (ra_nd _ _ _ Ra W) as Nd.
  destruct (line_step _ _ _ _ _ _ q t' o' W Ra S R) as [Z|k e _ _ _ _ Z|k e l' _ _ Ee Z|x a b Ee Z _ _ _]; rewrite Z in *.
  - contradiction.
  - destruct Nc. now right.
  - rewrite Eo in Nd, Ee. exact (cut_last l [] l' c e Nd Ee Nc).
  - rewrite Eo in Nd, Ee. exact (cut_last l a b c x Nd Ee Nc).
Qed.
Theorem room_used h M n W d l m : Qhist h M -> n < m -> m <= M -> z_out (h n) W = Some d -> z_ord (h n) W = l ->
  (z_out (h m) W = Some d /\ z_ord (h m) W = l) \/
  exists j, n <= j /\ j < m /\ z_out (h j) W = Some d /\ z_ord (h j) W = l /\ z_out (h (S j)) W = None /\ (t_ph (z_t (h (S j))) W = Dead \/ (z_ord (h (S j)) W = d :: l /\ len (d :: l) = cu_room ca)).
Proof.
  intros H L Lm O Eo. enough (Go : forall m, n <= m -> m <= M -> (z_out (h m) W = Some d /\ z_ord (h m) W = l) \/
    exists j, n <= j /\ j < m /\ z_out (h j) W = Some d /\ z_ord (h j) W = l /\ z_out (h (S j)) W = None /\ (t_ph (z_t (h (S j))) W = Dead \/ (z_ord (h (S j)) W = d :: l /\ len (d :: l) = cu_room ca))) by (apply Go; lia).
  clear m L Lm. intros m L. induction L as [|m L IH]; intros Lm; [auto|]. destruct (IH ltac:(lia)) as [(O1 & E1)|(j & J1 & J2 & J)]; [|right; exists j; split; [exact J1|split; [lia|exact J]]].
  destruct (qsteps _ _ _ H Lm) as (t' & o' & E & S & _ & R). pose proof (ranks _ _ m H ltac:(lia)) as Ra. pose proof (tu_out _ _ _ _ R W) as U. assert (Os : z_out (h (Datatypes.S m)) W = o' W) by now rewrite E. assert (Es : z_ord (h (Datatypes.S m)) W = ord_next (h m) t' W) by now rewrite E. assert (Et : z_t (h (Datatypes.S m)) = t') by now rewrite E.
  inversion U as [Ou Z|l0 c d0 Ou _ _ _ _ _ Z|d0 Ou Wo Z|d0 k Ou En Q Z|d0 Ou Dd Z]; try congruence.
  - left. split; [congruence|]. rewrite Es, (waits_line _ _ _ _ _ _ _ _ _ W Ra S R Wo). exact E1.
  - right. exists m. do 4 (split; [first [lia|assumption]|]). split; [congruence|]. right. assert (d0 = d) as -> by congruence. destruct (ra_out _ _ _ Ra W d O1) as (_ & Le & _). rewrite E1 in Le. split; [|exact Le]. rewrite Es.
    destruct (t_one _ _ _ _ _ _ S) as (y & Oy). assert (Yd : forall c, c <> y -> c <> d \/ False) by (intros c N; left; intros ->; destruct (Oy d N) as (_ & B); destruct En as (T & T'); apply B in T; congruence).
    assert (Dy : d = y) by (destruct (Nat.eq_dec d y) as [Z1|Z1]; [exact Z1|destruct (Yd d Z1) as [Z2|[]]; now destruct Z2]).
    destruct (line_step _ _ _ _ _ _ (h m) t' o' W Ra S R) as [Z1|i c (T & T') _ _ _ Z1|i c l1 (T & T') _ Ec _|c a b Ec _ Q1 Q2 _].
    + exfalso. assert (I : In d (ord_next (h m) t' W)).
      { apply (ord_is _ _ _ _ _ _ (h m) t' W d Ra S). pose proof (qhome _ Ra) as Ho. destruct (ra_out _ _ _ Ra W d O1) as (_ & _ & k0 & A & T0). pose proof (ho_tx _ Ho k0 d T0) as (_ & Ow). rewrite A in Ow. split; [|exact (t_owner _ _ _ _ _ _ (Up d) Front W S (eq_sym Ow))].
        assert (Cd : con_o (t_w t') d <> None) by (apply (t_cons _ _ _ _ _ _ d S); intros Z2; apply (ho_own _ Ho) in Z2; congruence). split.
        - cbn [quit] in Q. destruct (con_o (t_w t') d) as [u|] eqn:Eu; [|contradiction Cd; reflexivity]. exists u. split; [exact Eu|now apply negb_false_iff in Q].
        - intros i Ti. destruct (t_lent _ _ _ _ _ _ d S) as [_ _ B|_ [B|B] _ _]; [|apply (ho_own _ Ho) in B; congruence|exact (proj2 B k0 T0)]. pose proof (B i Ti) as Ti0. destruct En as (T & T'). pose proof (user_has _ _ _ (fa_user _ _ _ (ra_fact _ _ _ Ra)) T) as U1. pose proof (user_has _ _ _ (fa_user _ _ _ (ra_fact _ _ _ Ra)) Ti0) as U2. congruence. }
      rewrite Z1 in I. apply (ra_in _ _ _ Ra) in I as (F & _). exact (proj2 F k (proj1 En)).
    + assert (c = y) as -> by (destruct (Nat.eq_dec c y) as [Z2|Z2]; [exact Z2|]; destruct (Oy c Z2) as (_ & B); apply B in T; congruence). rewrite Z1, E1. congruence.
    + exfalso. assert (c = y) as -> by (destruct (Nat.eq_dec c y) as [Z2|Z2]; [exact Z2|]; destruct (Oy c Z2) as (_ & B); apply B in T'; unfold z_w in T; congruence). assert (I : In y (z_ord (h m) W)) by (rewrite Ec; now left). apply (ra_in _ _ _ Ra) in I as (F & _). subst y. exact (proj2 F k (proj1 En)).
    + exfalso. assert (c = y) as -> by (destruct (Nat.eq_dec c y) as [Z2|Z2]; [exact Z2|]; destruct (Oy c Z2) as (B & _); cbn [quit] in Q1, Q2; unfold z_w in Q1; rewrite B in Q2; congruence). subst y. congruence.
  - right. exists m. do 4 (split; [first [lia|assumption]|]). split; [congruence|]. left. rewrite Et. exact Dd.
Qed.
Theorem shut_for_good h M c n m : Qhist h M -> n <= m -> m <= M -> quit (z_w (h n)) (Up c) Front = true -> quit (z_w (h m)) (Up c) Front = true /\ asks (z_w (h m)) c = asks (z_w (h n)) c.
Proof.
  intros H L. induction L as [|m L IH]; intros Lm Q; [auto|]. destruct (IH ltac:(lia) Q) as (Q1 & A1). destruct (qsteps _ _ _ H Lm) as (t' & o' & E & S & _ & _). rewrite E. change (z_w (QW _ _ _)) with (t_w t'). split; [exact (t_quits _ _ _ _ _ _ c S Q1)|]. rewrite <- A1.
  destruct (t_lent _ _ _ _ _ _ c S) as [B _ _|_ [B|(B & _)] _ _]; [exact B| |pose proof (open_quit _ _ B) as Q2; unfold z_w in Q1; congruence]. exfalso. cbn [quit] in Q1. unfold z_w in Q1. rewrite B in Q1. discriminate Q1.
Qed.

(** ** A worker that winds up *)
Theorem quit_line h M W n m : Qhist h M -> n <= m -> m <= M -> Stops (z_t (h n)) W ->
  z_out (h m) W = None /\ (forall k d, m < M -> t_acc (z_t (h m)) (Dn k) = Some W -> Takes_up (z_w (h m)) (z_w (h (S m))) k d -> con_o (z_w (h m)) d = None /\ z_ord (h m) W = []) /\ (t_ph (z_t (h m)) W = Quit -> incl (z_ord (h m) W) (z_ord (h n) W)).
Proof.
  intros H L Lm P. pose proof (cache_under _ _ _ _ _ _ _ _ H) as Hc. assert (Ps : forall j, n <= j -> j <= M -> Stops (z_t (h j)) W) by (intros j J1 J2; exact (stops_on _ _ _ _ _ _ One Two _ _ W n j Hc J1 J2 P)).
  split; [|split].
  - destruct (z_out (h m) W) as [d|] eqn:O; [|reflexivity]. destruct (ra_out _ _ _ (ranks _ _ _ H Lm) W d O) as (R & _). destruct (Ps m L Lm) as [Z|Z]; congruence.
  - intros k d Lt A Tk. destruct (qsteps _ _ _ H Lt) as (t' & o' & E & S & _ & _). pose proof Tk as (T & T'). rewrite E in T'. change (z_w (QW _ _ _)) with (t_w t') in T'. destruct (quit_connects _ _ _ _ _ _ W k d S (Ps m L Lm) A T T') as (_ & N). split; [exact N|].
    destruct (takes_head _ _ _ _ _ H Lt Tk) as (V & AV & [(E0 & _)|(l & E0 & _)]); assert (V = W) as -> by congruence; [exact E0|]. exfalso. assert (I : In d (z_ord (h m) W)) by (rewrite E0; now left). apply (line_exact _ _ _ _ _ H Lm) in I as (((u & U & _) & _) & _). unfold z_w in U, N. congruence.
  - induction L as [|m L IH]; intros Q; [apply incl_refl|]. destruct (qsteps _ _ _ H Lm) as (t' & o' & E & S & _ & R). pose proof (ranks _ _ m H ltac:(lia)) as Ra. rewrite E in Q. change (t_ph t' W = Quit) in Q.
    assert (Qm : t_ph (z_t (h m)) W = Quit) by (destruct (Ps m L ltac:(lia)) as [Z|Z]; [exact Z|]; destruct (quit_on _ _ _ _ _ _ W S (or_intror Z)) as (_ & Z'); rewrite (Z' Z) in Q; discriminate Q). specialize (IH ltac:(lia) Qm). rewrite E. cbn [z_ord].
    destruct (line_step _ _ _ _ _ _ (h m) t' o' W Ra S R) as [->|k d En A Fr _ _|k d l _ _ Eo ->|c a b Eo -> _ _ _]; [exact IH| |intros x I; apply IH; rewrite Eo; now right|intros x I; apply IH; rewrite Eo; apply in_app_or in I; apply in_or_app; destruct I; [now left|right; now right]].
    exfalso. destruct (work_case _ _ _ _ _ _ S) as [El|(_ & _ & [Qu|(V & Ob & On)])].
    + destruct En as (T & T'). unfold z_w, t_w in T, T'. rewrite El in T'. congruence.
    + destruct (qu_ends _ _ Qu (Dn k) Back) as [B|(? & B)]; [|discriminate B]. cbn [same_end] in B. destruct En as (T & T'). unfold tx_of, z_w, t_w in T, T'. rewrite B in T'. congruence.
    + destruct (On (Dn k) Back) as [B|B]; [cbn [same_end] in B; destruct En as (T & T'); unfold tx_of, z_w in T, T'; rewrite B in T'; congruence|]. pose proof (t_owner _ _ _ _ _ _ (Dn k) Back W S A) as B'. assert (V = W) as -> by congruence. unfold Obeys in Ob. rewrite Qm in Ob. pose proof (wi_save _ _ _ _ Ob k d A En) as Z. change (l_w (t_l t')) with (t_w t') in Z. rewrite (open_quit _ _ (proj1 Fr)) in Z. discriminate Z.
Qed.
End WORLD.

(** ** With the defaults *)
Corollary room_32 {Tm : times} ph rd cd1 cd2 hostv h M n W : qhist dcaps ph rd cd1 cd2 hostv h M -> n <= M -> len (z_ord (h n) W) <= 32.
Proof. intros H L. exact (line_room _ _ _ _ _ _ one_d two_d _ _ _ W H L). Qed.
