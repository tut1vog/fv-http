(** * DELTA-O92 (file OldOne): one connection to the origin, in the latest model

    The latest model is [CacheWorld.qhist]: what is on the way, workers, clocks
    and timers, the limits, and the queue of a cache.  [CacheOld.line_enters]
    brings an execution of [TcpWorld.lhist] into it if each step keeps to the
    queue ([CacheOld.Fair]).  The older instances have one connection to the
    origin, and there this is little:

    - [one_fair]: an attempt opens a connection only if there is none, or takes
      the one that there is, so it takes the head; what is left to ask is that
      nginx does not close the connection while nobody uses it;
    - [Well_shut], [held_step]: this is so if the connection is open at the end,
      or if at some moment it is open and lent to a client whose response asks
      for the close: it is closed before that client gives it back;
    - [one_kept]: an execution of [OuterWorld.phist_o] with these conditions and
      those of [OldKept], and with few requests, is one of [qhist] ([Kept_in]):
      the same states, in the same order, all at time 0, and no note names a
      timer.

    What [Kept_in] does not say: that the execution is there when time passes
    between its steps, and why nginx closed a connection; the notes of a close
    have [ReOther].  [OldEnd] looks at both where the instances need it.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes HFServerRead.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxChunk.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyChunk.
From IVPair Require Import PoolView PoolLoans PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient OuterWorld TryRule TryConn TryBook TcpLine TcpWorld TcpFail TcpFacts TcpLift LifeWorld LifeTime LifeEnd LifeOld CapWorld CapTime CapOld CacheWorld CacheFacts CacheOld OldKept.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** From the new moments to the old ones, and back *)
Lemma sections (e : nat -> nat) N : e 0 = 0 -> (forall m, m < N -> e (S m) = e m \/ e (S m) = S (e m)) -> exists f, f (e N) = N /\ (forall i j, i <= j -> j <= e N -> f i <= f j) /\ forall n, n <= e N -> f n <= N /\ e (f n) = n.
Proof.
  intros E0. induction N as [|N IH]; intros St.
  - exists (fun _ => 0). rewrite E0. split; [reflexivity|]. split; [lia|]. intros n L. split; lia.
  - destruct (IH ltac:(intros m L; apply St; lia)) as (f & F1 & F2 & F3). pose proof (St N (Nat.lt_succ_diag_r N)) as Q. exists (fun n => if n =? e (S N) then S N else f n). split; [now rewrite Nat.eqb_refl|]. split.
    + intros i j L Lj. destruct (Nat.eqb_spec j (e (S N))) as [Ej|Nj].
      * destruct (i =? e (S N)) eqn:Ei; [lia|]. apply Nat.eqb_neq in Ei. pose proof (proj1 (F3 i ltac:(lia))). lia.
      * rewrite (proj2 (Nat.eqb_neq i (e (S N)))) by lia. apply F2; lia.
    + intros n L. destruct (Nat.eqb_spec n (e (S N))) as [->|Nn]; [auto|]. destruct (F3 n ltac:(lia)) as (A & B). split; [lia|exact B].
Qed.

(** ** A connection that is closed behind its last response *)
Definition Held (w : oworld) (k : nat) : Prop := quit w (Up 0) Front = true \/ exists x, tx_of w k = Some x /\ match X.t_ph x with X.TBody 0 _ _ true => True | X.TDone 0 true => True | _ => False end.

Section WORLD.
Context {Tm : times}.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Step := (pstep_o rd cd1 cd2 hostv).
Local Abbreviation Hist_o := (phist_o rd cd1 cd2 hostv).
Local Abbreviation Lstep := (lstep rd cd1 cd2 hostv).
Local Abbreviation Lhist := (lhist rd cd1 cd2 hostv).
Lemma shut_at cs k u : nth_error cs k = Some u -> nth_error (X.setn k (X.closed u) cs) k = Some (X.closed u).
Proof. intros E. exact (NgxProxyFacts.setn_at _ _ _ _ E). Qed.
Lemma held_step w w' k : Step w w' -> Held w k -> Held w' k.
Proof.
  intros S [Q|(x & E & P)]; [left; exact (quit_stays _ _ _ _ _ _ _ _ S Q)|]. destruct S as [j e ev _ _ _ _|j p' S _ _ _|d u o' _ _ _]; [right; eauto| |right; eauto].
  destruct (Nat.eq_dec k j) as [->|N]; [|right; exists x; split; [unfold tx_of; cbn [o_px]; now rewrite after_off by exact N|exact P]].
  unfold Held, tx_of. cbn [o_px quit]. unfold con_o. cbn [o_px]. rewrite after_at. cbn [q_tx]. change (m_cs (after (o_px w) j p')) with (X.p_cs p'). unfold tx_of in E.
  destruct (Y.conns_shadow _ _ _ _ S) as [(C & T)|(s1 & S1 & C & T)]; rewrite C, T; [right; eauto|]. clear S C T.
  assert (Cl : forall cs u, nth_error cs 0 = Some u -> match nth_error (X.setn 0 (X.closed u) cs) 0 with Some v => negb (X.u_open v) | None => false end = true) by (intros cs u H; rewrite (shut_at _ _ _ H); reflexivity).
  assert (Ep : X.p_tx (as_one (o_px w) j) = Some x) by exact E. clear E. destruct S1; cbn [X.p_tx X.p_cs] in *; try discriminate Ep; try (injection Ep as <-; cbn [X.t_ph] in P); try contradiction; try (right; eexists; split; [reflexivity|]; exact P); try (right; eexists; split; [exact Ep|exact P]);
    try (destruct k as [|k]; [|contradiction]); try (destruct k0 as [|k0]; [|contradiction]); try (left; eapply Cl; eassumption); try contradiction.
  - (* data *) right. eexists. split; [reflexivity|]. cbn [X.t_ph]. destruct (NgxProxy.over f'); exact P.
  - (* the end of the connection *) left. erewrite NgxProxyFacts.setn_at by eassumption. reflexivity.
  - (* given up *) left. destruct (H0 0) as (u & U & O); [cbn; destruct (X.t_ph t) as [|d ca|[|d] f0 co cl|[|d] cl]; try contradiction; reflexivity|]. rewrite U, O. reflexivity.
Qed.

(** ** One step, for the queue *)
Lemma l_or l l' : Lstep l l' -> l_w l' = l_w l \/ Step (l_w l) (l_w l').
Proof. intros S. destruct (line_silent _ _ _ _ _ _ S) as [E|(_ & _ & _ & E)]; auto. Qed.
Lemma idle_free w c : Last_user w -> idle_b w c = true <-> Free w c.
Proof.
  intros L. unfold idle_b, Free, Open. split.
  - destruct (con_o w c) as [u|]; [|discriminate]. intros Q. apply andb_true_iff in Q as (O & U). split; [eauto|]. intros k T. rewrite (user_has _ _ _ L T) in U. discriminate U.
  - intros ((u & -> & ->) & N). destruct (user w c) as [k|] eqn:U; [|reflexivity]. destruct (N k (user_is _ _ _ U)).
Qed.
Section RUN.
Variables (g : nat -> lworld) (N : nat).
Hypothesis G : Lhist g N.
Hypothesis One : len (m_cs (o_px (l_w (g N)))) <= 1.
Local Abbreviation wd := (fun n => l_w (g n)).
Lemma cons_on n m c : n <= m -> m <= N -> con_o (wd n) c <> None -> con_o (wd m) c <> None.
Proof using G. clear One.
  intros L Lm Q. induction L as [|m L IH]; [exact Q|]. specialize (IH ltac:(lia)). cbv beta in *. destruct (l_or _ _ (Hist.hi_step _ _ _ _ G m ltac:(lia))) as [->|S]; [exact IH|exact (mo_con _ _ (moves_step _ _ _ _ _ _ S) c IH)].
Qed.
Lemma quit_on n m c : n <= m -> m <= N -> quit (wd n) (Up c) Front = true -> quit (wd m) (Up c) Front = true.
Proof using G. clear One.
  intros L Lm Q. induction L as [|m L IH]; [exact Q|]. specialize (IH ltac:(lia)). cbv beta in *. destruct (l_or _ _ (Hist.hi_step _ _ _ _ G m ltac:(lia))) as [->|S]; [exact IH|exact (quit_stays _ _ _ _ _ _ _ _ S IH)].
Qed.
Lemma held_on n m k : n <= m -> m <= N -> Held (wd n) k -> Held (wd m) k.
Proof using G. clear One.
  intros L Lm Q. induction L as [|m L IH]; [exact Q|]. specialize (IH ltac:(lia)). cbv beta in *. destruct (l_or _ _ (Hist.hi_step _ _ _ _ G m ltac:(lia))) as [->|S]; [exact IH|exact (held_step _ _ _ S IH)].
Qed.
Lemma last_at n : n <= N -> Last_user (wd n).
Proof using G. clear One.
  induction n as [|n IH]; intros L; cbv beta in *; [destruct (Hist.hi_start _ _ _ _ G) as [I _ _ _ _ _]; eapply last_start; exact I|]. destruct (l_or _ _ (Hist.hi_step _ _ _ _ G n ltac:(lia))) as [->|S]; [exact (IH ltac:(lia))|exact (last_step _ _ _ _ _ _ S (IH ltac:(lia)))].
Qed.
Lemma only n c : n <= N -> con_o (wd n) c <> None -> c = 0.
Proof. intros L Q. pose proof (cons_on n N c L (le_n N) Q) as Z. destruct c as [|c]; [reflexivity|]. apply nth_error_Some in Z. cbv beta in Z. lia. Qed.
Lemma few_idle n : n <= N -> len (idles (wd n)) <= 1.
Proof.
  intros L. assert (Q : len (m_cs (o_px (wd n))) <= 1). { destruct (m_cs (o_px (wd n))) as [|u [|v l]] eqn:E; cbn; try lia. assert (Z : 1 = 0) by (apply (only n 1 L); unfold con_o; rewrite E; discriminate). discriminate Z. }
  unfold idles. pose proof (filter_length_le (idle_b (wd n)) (seq 0 (len (m_cs (o_px (wd n)))))) as F. rewrite length_seq in F. lia.
Qed.
Definition Never_idle_shut : Prop := forall n, n < N -> Free (wd n) 0 -> quit (wd (S n)) (Up 0) Front = false.
Theorem one_fair n : Never_idle_shut -> n < N -> Fair (g n) (g (S n)) (queue wd n).
Proof.
  intros Sh L. assert (Z : m_cs (o_px (wd 0)) = []) by exact (base_none _ _ _ _ _ _ G). pose proof (last_at n ltac:(lia)) as Lu.
  assert (Qu : forall c, In c (queue wd n) <-> Free (wd n) c) by (intros c; rewrite (queue_exact wd n c Z); exact (idle_free _ c Lu)).
  assert (In0 : forall c, In c (queue wd n) -> c = 0) by (intros c I; apply Qu in I as ((u & E & _) & _); apply (only n c ltac:(lia)); congruence).
  split.
  - intros k d (T & T'). destruct (l_or _ _ (Hist.hi_step _ _ _ _ G n L)) as [E|St]; [rewrite E in T'; congruence|].
    destruct (lent_all _ _ _ _ _ _ d St) as [_ _ Ho|As Or _ _]; [specialize (Ho k T'); congruence|].
    assert (d = 0) as ->. { apply (only (S n) d L). intros Q. unfold CapWorld.asks, asked_on in As. unfold con_o in Q. cbv beta in Q. rewrite Q in As. discriminate As. }
    destruct (queue wd n) as [|c r] eqn:E; [|symmetry; apply In0; now left]. destruct Or as [Q|Q]; [exact Q|]. destruct (proj2 (Qu 0) Q).
  - intros c I Q. exfalso. assert (c = 0) as -> by exact (In0 c I). apply Qu in I. pose proof (Sh n L I) as F. cbv beta in F. congruence.
Qed.
(** Two ways in which that holds. *)
Lemma shut_open : (forall u, con_o (wd N) 0 = Some u -> X.u_open u = true) -> Never_idle_shut.
Proof using G. clear One. intros O n L _. destruct (quit (wd (S n)) (Up 0) Front) eqn:Q; [|reflexivity]. pose proof (quit_on (S n) N 0 L (le_n N) Q) as Z. cbn [quit] in Z. cbv beta in *. destruct (con_o (l_w (g N)) 0) as [u|]; [|discriminate Z]. rewrite (O u eq_refl) in Z. discriminate Z. Qed.
Lemma shut_held p k : p <= N -> quit (wd p) (Up 0) Front = false -> Held (wd p) k -> Never_idle_shut.
Proof using G. clear One.
  intros Lp Op He n L Fr. destruct (Nat.lt_ge_cases n p) as [Lt|Ge].
  - destruct (quit (wd (S n)) (Up 0) Front) eqn:Q; [|reflexivity]. pose proof (quit_on (S n) p 0 Lt Lp Q). congruence.
  - exfalso. destruct (held_on p n k Ge ltac:(lia) He) as [Q|(x & E & P)]; [pose proof (open_quit _ _ (proj1 Fr)); congruence|]. apply (proj2 Fr k). cbv beta. rewrite E. cbn. destruct (X.t_ph x) as [|d ca|[|d] f0 co cl|[|d] cl]; try contradiction; reflexivity.
Qed.
End RUN.

(** ** In the latest model *)
Theorem one_enters ca ph g N : 0 < cp_req ca -> 0 < cu_req ca -> 5 <= c_drain ca -> 1 <= cu_room ca -> Lhist g N -> len (m_cs (o_px (l_w (g N)))) <= 1 -> Never_idle_shut g N ->
  (forall i, S (kepts (back (l_w (g N)) i)) < cp_req ca) -> (forall d, asks (l_w (g N)) d < cu_req ca) ->
  exists q K f, Good ca ph rd cd1 cd2 hostv q K /\ f N = K /\ (forall i j, i <= j -> j <= N -> f i <= f j) /\ forall n, n <= N -> f n <= K /\ t_l (z_t (q (f n))) = with_log (g n) (map plain (l_log (g n))) /\ Steady (z_t (q (f n))) /\ At0 (z_t (q (f n))) /\ forall W, z_out (q (f n)) W = None.
Proof.
  intros One Two L5 R1 G Le Sh F1 F2.
  destruct (line_enters ca ph rd cd1 cd2 hostv One Two L5 g N G (fun n L => one_fair g N G Le n Sh L)) as (q & K & e & [Go E0 En Gs Is]).
  { intros n L. destruct (counts_last ca rd cd1 cd2 hostv One Two L5 g N G (fun i => or_introl (F1 i)) (fun d => or_introl (F2 d)) n L) as (A & B). split; [exact A|]. split; [exact B|]. pose proof (few_idle g N G Le n L). lia. }
  destruct (sections e K E0 Gs) as (f & Ff & Mo & At_). rewrite En in *. exists q, K, f. split; [exact Go|]. split; [exact Ff|]. split; [exact Mo|]. intros n L. destruct (At_ n L) as (A & B). destruct (Is (f n) A) as (_ & C & D & E & _ & O). rewrite B in C. auto.
Qed.
(** [h] is in the latest model, with the limits [ca]: moment by moment the same
    states, no time passes, and no timer is named. *)
Definition Kept_in (ca : caps) (ph : nat) (h : nat -> oworld) (M : nat) : Prop := exists q K f, qhist ca ph rd cd1 cd2 hostv q K /\ f M = K /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\
  forall n, n <= M -> z_w (q (f n)) = h n /\ At0 (z_t (q (f n))) /\ Bare (l_log (t_l (z_t (q (f n))))).
(** The connection to the origin is open at the end; or at one moment it was
    open and lent to a client whose response asks for the close. *)
Definition Well_shut (h : nat -> oworld) (M : nat) : Prop := (forall u, con_o (h M) 0 = Some u -> X.u_open u = true) \/ exists n k, n <= M /\ quit (h n) (Up 0) Front = false /\ Held (h n) k.
Theorem one_kept ph h M : Hist_o h M -> Untroubled (h M) -> Settled h M -> Well_shut h M -> len (m_cs (o_px (h M))) <= 1 -> (forall i, len (D.s_lives (back (h M) i)) < 999) -> (forall d, asks (h M) d < 1000) -> Kept_in dcaps ph h M.
Proof.
  intros H U Se Ws One F1 F2. destruct (mild_lift _ _ _ _ h M H U Se) as (g & N & f & G & Fm & Mo & A). destruct (A M (le_n M)) as (EM & _). rewrite Fm in EM.
  destruct (one_enters dcaps ph g N) as (q & K & f' & Go & Fk & Mk & B); try (cbn [dcaps cp_req cu_req c_drain cu_room]; lia); rewrite ?EM; try assumption.
  - destruct Ws as [O|(n & k & L & Op & He)]; [apply (shut_open g N G); rewrite EM; exact O|]. destruct (A n L) as (En & _). apply (shut_held g N G (f n) k); [rewrite <- Fm; exact (Mo _ _ L (le_n M))|now rewrite En|now rewrite En].
  - intros i. pose proof (lived_any _ _ _ _ h M M i H (le_n M)). specialize (F1 i). cbn [dcaps cp_req]. lia.
  - exists q, K, (fun n => f' (f n)). split; [exact (go_hist _ _ _ _ _ _ _ _ Go)|]. split; [now rewrite Fm|]. split.
    { intros i j Lij Lj. apply Mk; [exact (Mo _ _ Lij Lj)|rewrite <- Fm; exact (Mo _ _ Lj (le_n M))]. }
    intros n L. destruct (A n L) as (En & _ & Bn & _). destruct (B (f n) ltac:(rewrite <- Fm; exact (Mo _ _ L (le_n M)))) as (_ & Et & _ & Z & _). split; [unfold z_w, t_w; rewrite Et; exact En|]. split; [exact Z|]. rewrite Et. cbn [with_log l_log]. apply Forall_map. revert Bn. apply Forall_impl. intros x _. apply plain_untimed.
Qed.
End WORLD.
