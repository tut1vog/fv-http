(** * DELTA-O90 (file LifeTime): deadlines

    What the clock and the timers of [LifeWorld] say of executions.

    - [never_early]: when a worker handles a timer, its clock is at or beyond
      the deadline, and the deadline is the default after the moment when the
      timer was set; for a timer that is set again while it is set, up to
      300 ms less (NGX_TIMER_LAZY_DELAY).  [set_before]: that moment is one of
      the execution;
    - [timed_by]: each timeout that is noted is one of a timer that had passed.
      [timed_late]: so none is noted in the first 700 ms of the system;
    - [blocks_clock]: a worker does not read the clock again before it has
      handled, or deleted, each timer that had passed.  So a timer is not
      handled early, and not left behind;
    - [in_order]: within one worker no timer is handled while one with an
      earlier deadline is set;
    - [other_first]: between two workers that is not so: whatever the deadlines,
      one worker may read the clock, and handle what has passed, while the
      other has not read it;
    - [others_keep]: a step of one worker changes no timer of another;
    - [idle_margin]: the origin closes a connection that it keeps ([keep_ms])
      before the proxy does (60 s) only if the worker of the proxy has not read
      its clock for about [keep_ms] - 60 s: 15 s with the default of 75 s
      ([idle_margin_75]), 5 s with 65 s ([idle_margin_65]).

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes HFServerRead.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxChunk.
From DMNgxProxy Require NgxProxy NgxProxyChunk.
From IVPair Require Import PoolView PoolLoans PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient OuterWorld TryRule TryBook TcpLine TcpWorld LifeWorld.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".


Section WORLD.
Context {Tm : times}.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Lstep := (lstep rd cd1 cd2 hostv).
Local Abbreviation Tstep := (tstep rd cd1 cd2 hostv).
Local Abbreviation Thist := (thist rd cd1 cd2 hostv).

(** ** Not before the deadline *)
Lemma first_has t W q e : Tidy t -> First_due t W q e -> has t q = Some (e_kind e) /\ Sound (t_clk t W) e.
Proof. intros T (O & E & _). pose proof (td_right _ T q) as R. unfold Right in R. rewrite E in R. unfold clk_at in R. rewrite O in R. exact R. Qed.
Theorem never_early t W q e : Tidy t -> First_due t W q e ->
  e_due e <= t_clk t W /\ t_clk t W <= t_now t /\ e_set e + lo (e_kind e) <= t_clk t W + lazy_ms /\ (again_set (e_kind e) = false -> e_set e + lo (e_kind e) <= t_clk t W).
Proof.
  intros T F. destruct (first_has _ _ _ _ T F) as (_ & _ & B & _ & D). destruct F as (_ & _ & L & _). split; [exact L|]. split; [apply (td_clk _ T)|]. split; [lia|]. intros A. rewrite <- (D A). exact L.
Qed.
(** The head of a response: 60 s from the moment when the whole request was
    given to the system, whatever part of the head has come. *)
Corollary reply_waits t W q e : Tidy t -> First_due t W q e -> e_kind e = KReply -> e_set e + 60 * 1000 <= t_clk t W.
Proof. intros T F K. destruct (never_early _ _ _ _ T F) as (_ & _ & _ & A). rewrite K in A. exact (A eq_refl). Qed.

(** ** The moment when it was set *)
Lemma put_now t t' q e : Tstep t t' -> t_ent t' q = Some e -> t_ent t q = Some e \/ e_set e = clk_at t' q.
Proof.
  intros S. assert (En : Ents t t' -> t_ent t' q = Some e -> t_ent t q = Some e \/ e_set e = clk_at t' q).
  { intros En E. specialize (En q). rewrite E in En. inversion En; subst; auto. }
  destruct S as [l' S Q|W fire l' E t' S On Ca Ob Fi N|W P|W i E t' P Sv Na U N|W P|W P N|W E t' P N|n L|W P N|p x d E A L L']; auto.
  cbn [t_ent]. destruct (slot_eqb q p) eqn:B; [|unfold set_e; rewrite B; auto]. apply slot_is in B as ->. rewrite set_e_at. intros [= <-]. right. reflexivity.
Qed.
Theorem set_before h M n q e : Thist h M -> n <= M -> t_ent (h n) q = Some e -> exists m, m < n /\ t_ent (h m) q <> Some e /\ clk_at (h (S m)) q = e_set e /\ forall j, m < j -> j <= n -> t_ent (h j) q = Some e.
Proof.
  intros H. induction n as [|n IH]; intros L E; [rewrite (ts_ent _ (Hist.hi_start _ _ _ _ H)) in E; discriminate E|].
  destruct (ent_dec (t_ent (h n) q) (Some e)) as [A|A].
  - destruct (IH ltac:(lia) A) as (m & Lm & B & C & D). exists m. split; [lia|]. do 2 (split; [assumption|]). intros j Lj Lj'. destruct (Nat.eq_dec j (S n)) as [->|N]; [exact E|apply D; lia].
  - exists n. split; [lia|]. split; [exact A|]. split; [|intros j Lj Lj'; now replace j with (S n) by lia]. destruct (put_now _ _ _ _ (Hist.hi_step _ _ _ _ H n ltac:(lia)) E) as [B|B]; [contradiction|now symmetry].
Qed.

(** ** No timeout without one *)
Lemma effect_note q k l l' x : Effect q k l l' -> In x (l_log l') -> In x (l_log l) \/ exists t, tm k = Some t /\ (x = NtShut (q_i q) (ReTimer t) \/ exists c j u n f, q_i q = Up c /\ x = NtEnd c j u n f (Some (Timed t))).
Proof.
  unfold Effect. destruct q as [i s w]. cbn [q_i q_s]. intros E I. destruct s.
  - destruct i as [k0|c]; [destruct E|]. destruct (tm k) as [t|].
    + destruct E as (j & u & n & f & E). rewrite E in I. apply in_app_iff in I as [I|[<-|[]]]; [auto|]. right. exists t. split; [reflexivity|]. right. exists c, j, u, n, f. auto.
    + destruct E as (E & _). rewrite E in I. auto.
  - assert (E' : exists t, tm k = Some t /\ l_log l' = l_log l ++ [NtShut i (ReTimer t)]) by (destruct i; exact E). destruct E' as (t & T & E'). rewrite E' in I. apply in_app_iff in I as [I|[<-|[]]]; [auto|]. right. eauto.
Qed.
Theorem timed_by h M n x : Thist h M -> n <= M -> In x (l_log (t_l (h n))) -> timed x = true -> exists m W q e t, m < n /\ First_due (h m) W q e /\ tm (e_kind e) = Some t /\ (x = NtShut (q_i q) (ReTimer t) \/ exists c j u i f, q_i q = Up c /\ x = NtEnd c j u i f (Some (Timed t))).
Proof.
  intros H. induction n as [|n IH]; intros L I Tx; [rewrite (ls_log _ (ts_l _ (Hist.hi_start _ _ _ _ H))) in I; destruct I|].
  assert (Old : In x (l_log (t_l (h n))) -> exists m W q e t, m < S n /\ First_due (h m) W q e /\ tm (e_kind e) = Some t /\ (x = NtShut (q_i q) (ReTimer t) \/ exists c j u i f, q_i q = Up c /\ x = NtEnd c j u i f (Some (Timed t)))).
  { intros J. destruct (IH ltac:(lia) J Tx) as (m & W & q & e & t & Lm & R). exists m, W, q, e, t. split; [lia|exact R]. }
  pose proof (Hist.hi_step _ _ _ _ H n ltac:(lia)) as St. remember (h n) as a eqn:Ea. remember (h (S n)) as b eqn:Eb.
  destruct St as [l' S Q|W fire l' E t' S On Ca Ob Fi N|W P|W i E t' P Sv Na U N|W P|W P N|W E t' P N|k Lk|W P N|p y d E A L1 L2]; cbn [t_l] in I; auto.
  - rewrite (qu_log _ _ Q) in I. auto.
  - cbn [t' t_l] in I. destruct fire as [q|].
    + destruct Fi as (e & Fd & Ef). destruct (effect_note _ _ _ _ _ Ef I) as [J|(t & T & J)]; [auto|]. exists n, W, q, e, t. rewrite <- Ea. auto.
    + destruct Fi as (N0 & El & Fa). rewrite El in I. apply in_app_iff in I as [I|I]; [auto|]. rewrite Forall_forall in Fa. rewrite (Fa _ I) in Tx. discriminate Tx.
Qed.
(** An attempt that ended by the read timer: the request was given to the
    system, or octets of the body came, about 60 s before. *)
Corollary timed_late h M n x : Thist h M -> n <= M -> In x (l_log (t_l (h n))) -> timed x = true -> exists m, m < n /\ 1000 <= t_now (h m) + lazy_ms.
Proof.
  intros H L I T. destruct (timed_by _ _ _ _ H L I T) as (m & W & q & e & t & Lm & F & _). exists m. split; [exact Lm|]. destruct (never_early _ _ _ _ (tidy_all _ _ _ _ _ _ m H ltac:(lia)) F) as (_ & A & B & _). pose proof (lo_least (e_kind e)). lia.
Qed.
Corollary read_late h M n c j k i f : Thist h M -> n <= M -> In (NtEnd c j k i f (Some (Timed TmRead))) (l_log (t_l (h n))) -> exists m, m < n /\ 60 * 1000 <= t_now (h m) + lazy_ms.
Proof.
  intros H L I. destruct (timed_by _ _ _ _ H L I eq_refl) as (m & W & q & e & t & Lm & F & T & E). exists m. split; [exact Lm|]. destruct (never_early _ _ _ _ (tidy_all _ _ _ _ _ _ m H ltac:(lia)) F) as (_ & A & B & _).
  assert (t = TmRead) as -> by (destruct E as [E|(? & ? & ? & ? & ? & _ & E)]; congruence). assert (Q : lo (e_kind e) = 60 * 1000) by (destruct (e_kind e); try discriminate T; reflexivity). lia.
Qed.

(** ** Handled before the clock is read again *)
Theorem blocks_clock t t' W q e : Tstep t t' -> qowner t q = Some W -> t_ent t q = Some e -> e_due e <= t_clk t W -> t_ph t W <> Off -> t_clk t' W = t_clk t W.
Proof.
  intros S O E L P. destruct S as [l' S Q|V fire l' F t' S On Ca Ob Fi N|V P'|V i F t' P' Sv Na U N|V P'|V P' N|V F t' P' N|k Lk|V P' N|p y d F A L1 L2]; try reflexivity; cbn [t_clk].
  - apply set_w_off. congruence.
  - apply set_w_off. intros ->. destruct (N q e O E) as (A & _). lia.
Qed.
Theorem in_order t t' W q e : Tidy t -> First_due t W q e -> forall p x, Tstep t t' -> qowner t p = Some W -> t_ent t p = Some x -> e_due e <= e_due x.
Proof. intros _ (_ & _ & _ & A) p x _. apply A. Qed.

(** ** Two workers *)
Theorem other_first t W V n : Tidy t -> W <> V -> alive (t_ph t V) = true -> t_now t <= n -> (forall q e, qowner t q = Some V -> t_ent t q = Some e -> t_clk t V < e_due e /\ (t_ph t V = Quit -> idle_kind (e_kind e) = false)) ->
  exists t', star Tstep t t' /\ t_l t' = t_l t /\ t_ent t' = t_ent t /\ t_now t' = n /\ t_clk t' V = n /\ t_clk t' W = t_clk t W /\ (forall q, qowner t' q = qowner t q) /\
  forall q e, qowner t q = Some V -> t_ent t q = Some e -> e_due e <= n -> (forall p x, qowner t p = Some V -> t_ent t p = Some x -> e_due e <= e_due x) -> First_due t' V q e.
Proof.
  intros T N A L B. set (t1 := TW (t_l t) n (t_clk t) (t_ph t) (t_acc t) (t_own t) (t_ent t)). assert (S1 : Tstep t t1) by exact (TsTick _ _ _ _ t n L).
  assert (S2 : Tstep t1 (TW (t_l t1) (t_now t1) (set_w V (t_now t1) (t_clk t1)) (t_ph t1) (t_acc t1) (t_own t1) (t_ent t1))) by (apply TsClock; [exact A|exact B]).
  eexists. split; [exact (star_app _ _ _ _ (star_one _ _ _ S1) (star_one _ _ _ S2))|]. cbn [t1 t_l t_ent t_now t_clk]. do 3 (split; [reflexivity|]). split; [apply set_w_at|]. split; [now apply set_w_off|]. split; [reflexivity|].
  intros q e O E D Mi. split; [exact O|]. split; [exact E|]. split; [cbn [t_clk]; rewrite set_w_at; exact D|exact Mi].
Qed.

Lemma who_same l l' W : forall (own : nat -> option wid) (acc : conn -> option wid), Lstep l l' ->
  (forall i s, same_end (l_w l) (l_w l') i s \/ at_end acc (own_next own W (l_w l')) i s = Some W) -> (forall k, l_sent l' k = l_sent l k /\ l_saw l' k = l_saw l k \/ acc (Dn k) = Some W) ->
  (forall k c, X.tx_on (tx_of (l_w l) k) = Some c -> own c <> None /\ acc (Dn k) = own c) -> (forall c k, In k (m_who (o_px (l_w l)) c) -> own c <> None /\ acc (Dn k) = own c) ->
  forall q V, at_end acc own (q_i q) (q_s q) = Some V -> V <> W -> kind_of l' q = kind_of l q.
Proof.
  intros own acc S On Ca Tx Who q V O N.
  assert (Q : forall i s, at_end acc own i s = Some V -> same_end (l_w l) (l_w l') i s).
  { intros i s A. destruct (On i s) as [B|B]; [exact B|]. exfalso. apply N. destruct i as [k|c], s; cbn in *; try congruence. rewrite own_later in B by congruence. congruence. }
  destruct q as [i s wr]. cbn [q_i q_s] in O. destruct i as [k|c], s; cbn [at_end] in O; try (unfold kind_of; cbn; reflexivity).
  - apply kind_same; cbn [q_i q_s]; [intros i s [= -> ->]; exact (Q (Dn k) Back O)|discriminate].
  - (* the front end of a connection to the origin *)
    pose proof (Q (Up c) Front O) as Qc. unfold kind_of, up_kind. cbn [q_i q_s q_wr quit]. cbn [same_end] in Qc. rewrite Qc.
    assert (Ew : m_who (o_px (l_w l')) c = m_who (o_px (l_w l)) c) by (destruct (mo_who _ _ (moves_life _ _ _ _ _ _ S) c) as [E|(j & _ & B & _)]; [exact E|contradiction]).
    assert (Uk : forall k, In k (m_who (o_px (l_w l)) c) -> m_cl (o_px (l_w l')) k = m_cl (o_px (l_w l)) k /\ l_sent l' k = l_sent l k).
    { intros k I. destruct (Who c k I) as (_ & A). rewrite O in A. split; [exact (Q (Dn k) Back A)|]. destruct (Ca k) as [(B & _)|B]; [exact B|congruence]. }
    unfold user. rewrite Ew. destruct (rev (m_who (o_px (l_w l)) c)) as [|k r] eqn:Er; [reflexivity|]. assert (I : In k (m_who (o_px (l_w l)) c)) by (rewrite in_rev, Er; left; reflexivity). destruct (Uk k I) as (A & B).
    unfold tx_of. rewrite A. destruct (X.tx_on _) as [d|]; [destruct (d =? c); [now rewrite A, B|reflexivity]|reflexivity].
  - apply kind_same; cbn [q_i q_s]; [intros i s [= -> ->]; exact (Q (Up c) Back O)|discriminate].
Qed.
Theorem others_keep t t' W fire l' : Tidy t -> t_l t' = l' -> Lstep (t_l t) l' -> t_acc t' = t_acc t -> t_ph t' = t_ph t -> t_own t' = own_next (t_own t) W (l_w l') ->
  (forall i s, same_end (t_w t) (l_w l') i s \/ owner t' i s = Some W) -> (forall k, l_sent l' k = l_sent (t_l t) k /\ l_saw l' k = l_saw (t_l t) k \/ t_acc t (Dn k) = Some W) -> Fires t W fire l' -> Ents t t' ->
  forall q V, qowner t q = Some V -> V <> W -> t_ent t' q = t_ent t q.
Proof.
  intros T <- S Ea Ep Eo On Ca _ En q V O N. specialize (En q). pose proof (td_right _ T q) as R. unfold Right in R.
  assert (H : has t' q = has t q).
  { assert (O' : qowner t' q = Some V) by (revert O; unfold qowner, owner; rewrite Ea, Eo; destruct (q_i q), (q_s q); cbn; auto; intros O; unfold own_next; now rewrite O).
    unfold has. rewrite O, O', Ep. destruct (alive (t_ph t V)); [|reflexivity]. refine (who_same _ _ W (t_own t) (t_acc t) S _ Ca (ho_tx _ T) (ho_who _ T) q V O N). unfold owner in On. rewrite Ea, Eo in On. exact On. }
  rewrite H in En. destruct (t_ent t q) as [e|] eqn:E; [destruct R as (R & _)|]; rewrite R in En; inversion En; subst; try reflexivity; try congruence.
  match goal with X : forall x, Some e = Some x -> _ |- _ => destruct (X e eq_refl eq_refl) end.
Qed.

(** ** The two ends of a connection that is kept *)
(** The origin closes by its timer ([keep_ms]), the proxy by that of its cache
    (60 s).  If the timer of the cache has not passed by the clock of its worker
    and that of the origin is handled, then the origin had set its timer
    earlier than the cache, by the difference of the two, but for what the
    clock of the worker is behind. *)
Theorem idle_margin t c W e x V : Tidy t -> qowner t (Slot (Up c) Front false) = Some W -> t_ent t (Slot (Up c) Front false) = Some e -> e_kind e = KIdle -> t_clk t W < e_due e ->
  First_due t V (Slot (Up c) Back false) x -> e_kind x = KKeep -> e_set x + keep_ms < e_set e + 60 * 1000 + (t_now t - t_clk t W).
Proof.
  intros T O E K L F Kx. destruct (never_early _ _ _ _ T F) as (_ & A & _ & B). rewrite Kx in B. specialize (B eq_refl). pose proof (td_right _ T (Slot (Up c) Front false)) as R. unfold Right in R. rewrite E in R. destruct R as (_ & _ & _ & _ & R). rewrite K in R. specialize (R eq_refl).
  pose proof (td_clk _ T W). change (lo KKeep) with keep_ms in B. change (lo KIdle) with (60 * 1000) in R. lia.
Qed.
End WORLD.
(** With keepalive_timeout 75 s, the default, 15 s; with the 65 s of the
    configuration that comes with nginx, 5 s.  The difference is there only if
    the time of the origin is more than that of the cache. *)
Corollary idle_margin_75 t c W e x V : Tidy (Tm := keep75) t -> qowner t (Slot (Up c) Front false) = Some W -> t_ent t (Slot (Up c) Front false) = Some e -> e_kind e = KIdle -> t_clk t W < e_due e ->
  First_due t V (Slot (Up c) Back false) x -> e_kind x = KKeep -> e_set x + 15 * 1000 < e_set e + (t_now t - t_clk t W).
Proof. intros T O E K L F Kx. assert (Q : e_set x + @keep_ms keep75 < e_set e + 60 * 1000 + (t_now t - t_clk t W)) by (exact (idle_margin (Tm := keep75) (fun _ => OuterClient.anyhow) _ _ _ _ _ _ T O E K L F Kx)). change (@keep_ms keep75) with (75 * 1000) in Q. lia. Qed.
Corollary idle_margin_65 t c W e x V : Tidy (Tm := keep65) t -> qowner t (Slot (Up c) Front false) = Some W -> t_ent t (Slot (Up c) Front false) = Some e -> e_kind e = KIdle -> t_clk t W < e_due e ->
  First_due t V (Slot (Up c) Back false) x -> e_kind x = KKeep -> e_set x + 5 * 1000 < e_set e + (t_now t - t_clk t W).
Proof. intros T O E K L F Kx. assert (Q : e_set x + @keep_ms keep65 < e_set e + 60 * 1000 + (t_now t - t_clk t W)) by (exact (idle_margin (Tm := keep65) (fun _ => OuterClient.anyhow) _ _ _ _ _ _ T O E K L F Kx)). change (@keep_ms keep65) with (65 * 1000) in Q. lia. Qed.
