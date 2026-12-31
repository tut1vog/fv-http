(** * DELTA-V-B (file PoolTaken): what nginx really took for each octet, with
      many clients

    [PoolSeen.pool_sd21] judges what is on record: for each octet written for a
    client, all that left the buffers of nginx in the step that wrote it.
    Here it is said without that record what the value of the octet was taken
    from, and that this is on record.

    The definition is that of [TakenFrom.wrote] (IV-XXI), of one step of the
    proxy.  A step of the pool is a step of one client on the connections that
    all share, so it is used as it is, for each client by itself:

    - [Taken] (V-B06): in step [n] octet [p] for client [k] was made, it is
      [y], and [f] says what its value was taken from on connection [c];
      [real_drew]: the sources of the octets that were sent;
      [sent_by]: for which request of which client a request was made, by the
      state of nginx;
    - [each_taken]: every octet that was made has such an account, and
      [taken_copy]: an octet that was copied is the one that lay there;
    - [taken_drawn] (V-B08): what was really taken is on record;
    - [pool_registers] (V-B09): so all five clauses of [TRLinkReal.Registers]
      hold, for every execution in the domain of [PoolSeen.Fit];
    - [pool_real] (V-B10): and so there is no desync in fact, and whatever the
      value of an octet that a client uses for its request [i] was taken from,
      an origin made it for a request that was sent for request [i] of that
      very client.

    What it still does not say: the account is of the model of the proxy
    ([NgxProxy]).  For a field that nginx writes itself it allows any octet of
    the head as a source, which may be more than was so.  [Own] says that no
    octet of a connection gave the value; that an octet decided how far nginx
    read is not counted as a source.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TRCommon TROrigin TRDesync TRRelay TRLink TRMany TRPart1 TRLinkReal QARead QABound.
From FvHttp Require Import Bytes HFServerConn HFClientConn.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead PairFacts PairSD.
From IVPair Require Import ConnDrawn TakenFrom PoolView PoolDraw PoolLoans PoolNgx PoolJoin PoolMade PoolLinked OneEnd PoolUp PoolDown PoolSeen.
From IVPair Require PartWhole PoolWorld.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module R := FvHttp.TRLinkReal.
Module W := IVPair.PoolWorld.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.

(** ** One step *)
Section STEP.
Variables (cd : code) (host : list Z).
Local Abbreviation octs p := (texts (s_resp (p_n p))).
Lemma pstep_octs p p' : pstep cd host p p' -> exists x, octs p' = octs p ++ x.
Proof. intros S. destruct (wrote_all _ _ _ _ S) as (u & b & t & Wr). eexists. exact (wrote_text _ _ _ _ _ _ Wr). Qed.
(** Where a response begins that was made from one upstream, the first octet
    of its status line was copied ([TakenFrom.head_sourced], with no premise
    on the run). *)
Lemma head_from p p' j u m : pstep cd host p p' -> ~ In (j, Some (u, m)) (p_src p) -> In (j, Some (u, m)) (p_src p') ->
  j = len (s_resp (p_n p)) /\ exists b t, wrote cd p p' u b t /\ ((exists y q, nth_error t 9 = Some (y, Copy q)) \/ nth_error t 9 = Some (x0d, Own)).
Proof.
  intros S Old Is. destruct S; cbn [p_src p_n p_cs] in *; try (destruct (Old Is)); try (apply in_app_or in Is as [Is|[Is|[]]]; [destruct (Old Is)|try discriminate Is]).
  injection Is as Q1 Q2 Q3. subst k. split; [symmetry; exact Q1|]. destruct (head_at_ok _ _ H0) as (pl & Pl & El & _ & Ef & _). destruct (ann_head_all (there u0) h pl _ _ _ _ _ _ pre mid post (o_keep o) Ef H3 H7 H9) as (t & T).
  exists (u_used u0), t. split; [eapply WHead; try eassumption; rewrite (plain_head _ _ _ _ _ _ _ _ _ _ El T); exact H10|].
  destruct T as [t1 t2 t3 t4 _ _ _ _]. rewrite nth_error_app2 by (rewrite own_len; cbn; lia). rewrite own_len. cbn [length Nat.sub]. destruct (cut_ (there u0) (pl_a pl) (pl_n pl)) as [|x1 r1] eqn:C; [right; reflexivity|left]. cbn.
  assert (Ix : In x1 (cut_ (there u0) (pl_a pl) (pl_n pl))) by (rewrite C; left; reflexivity). apply in_map_iff in Ix as (q & <- & _). eauto.
Qed.
End STEP.

(** ** Along the steps of the proxy *)
Section NGX.
Variables (cd : code) (host : list Z).
Local Abbreviation octs s k := (texts (s_resp (q_n (m_cl s k)))).
Section STEPS.
(** The states of the proxy, moment by moment; at some of them it does
    nothing. *)
Variable s : nat -> mst.
(** V-B06 *)
Definition Taken (n k p c b : nat) (y : byte) (f : from) : Prop :=
  exists t i, wrote cd (as_one (s n) k) (as_one (s (S n)) k) c b t /\ p = len (octs (s n) k) + i /\ nth_error t i = Some (y, f).
Definition real_drew (M : nat) (x : nat * unit) (p c : nat) (_ : unit) (q : nat) : Prop :=
  p < len (s_wire (q_n (m_cl (s M) (fst x)))) /\ exists n b y f q', n < M /\ Taken n (fst x) p c b y f /\ In q' (srcs f) /\ q = b + q'.
End STEPS.
(** Request [j] on connection [c] was made for a request of a client. *)
Definition sent_by (m : mst) (c j : nat) (o : TROrigin.Origin nat) : Prop :=
  exists k w a, nth_error (m_who m c) j = Some k /\ nth_error (m_cs m) c = Some w /\ nth_error (u_att w) j = Some a /\ o = TROrigin.ClientRequest (Y.code k (a_no a)).

Lemma taken_text s n k p c b y f : Taken s n k p c b y f -> len (octs (s n) k) <= p < len (octs (s (S n)) k) /\ nth_error (octs (s (S n)) k) p = Some y.
Proof.
  intros (t & i & Wr & -> & E). pose proof (wrote_text _ _ _ _ _ _ Wr) as T. cbn [as_one p_n] in T. assert (Li : i < len t) by (apply nth_error_Some; congruence). rewrite T, length_app. unfold plain. rewrite length_map. split; [lia|].
  rewrite nth_error_app2 by lia. replace (len (octs (s n) k) + i - len (octs (s n) k)) with i by lia. rewrite nth_error_map, E. reflexivity.
Qed.
(** An octet that was copied is the one that lies there. *)
Theorem taken_copy s n k p c b y q : Taken s n k p c b y (Copy q) -> exists w z, nth_error (m_cs (s n)) c = Some w /\ nth_error (u_got w) (b + q) = Some z /\ zo z = y.
Proof. intros (t & i & Wr & _ & E). exact (wrote_copy _ _ _ _ _ _ _ _ _ Wr E). Qed.

Section POOL.
Variables (g : nat -> mst) (N : nat).
Hypothesis Hg : History cd host g N.
Lemma octs_step n k : n < N -> exists x, octs (g (S n)) k = octs (g n) k ++ x.
Proof.
  intros L. destruct (step_at cd host g N Hg n L) as (k' & S1 & _ & _ & O). destruct (Nat.eq_dec k k') as [->|Ne]; [exact (pstep_octs _ _ _ _ S1)|]. rewrite (O k Ne). exists []. symmetry. apply app_nil_r.
Qed.
Lemma octs_on n n' k : n <= n' -> n' <= N -> exists x, octs (g n') k = octs (g n) k ++ x.
Proof.
  induction 1 as [|n' Le IH]; intros K; [exists []; symmetry; apply app_nil_r|]. destruct (IH ltac:(lia)) as (x & E). destruct (octs_step n' k ltac:(lia)) as (y & E'). exists (x ++ y). rewrite E', E. symmetry. apply app_assoc.
Qed.
Lemma octs_le n n' k : n <= n' -> n' <= N -> len (octs (g n) k) <= len (octs (g n') k).
Proof. intros A B. destruct (octs_on n n' k A B) as (x & ->). rewrite length_app. lia. Qed.

(** [s] is laid over [g]: at each step it does one step of it or none. *)
Variables (s : nat -> mst) (M : nat) (f : nat -> nat).
Hypotheses (S0 : s 0 = m0) (Fm : f M = N) (Mo : forall i j, i <= j -> j <= M -> f i <= f j) (At : forall n, n <= M -> g (f n) = s n) (Sp : forall n, n < M -> f (S n) <= S (f n)).
Lemma laid_in n : n <= M -> f n <= N. Proof. intros L. rewrite <- Fm. exact (Mo n M L (le_n M)). Qed.
Lemma laid_step n : n < M -> s (S n) = s n \/ (f n < N /\ f (S n) = S (f n)).
Proof.
  intros L. pose proof (Mo n (S n) ltac:(lia) L) as A. pose proof (Sp n L) as B. pose proof (laid_in (S n) L). destruct (Nat.eq_dec (f (S n)) (f n)) as [E|Ne]; [left|right; lia]. rewrite <- (At n), <- (At (S n)), E by lia. reflexivity.
Qed.
(** Every octet has an account. *)
Theorem each_taken k p : p < len (octs (s M) k) -> exists n c b y e, n < M /\ Taken s n k p c b y e /\ nth_error (octs (s M) k) p = Some y.
Proof.
  intros Lp. enough (Q : exists n c b y e, n < M /\ Taken s n k p c b y e).
  { destruct Q as (n & c & b & y & e & Ln & T). exists n, c, b, y, e. split; [exact Ln|]. split; [exact T|]. destruct (taken_text _ _ _ _ _ _ _ _ T) as (Lt & E). rewrite <- (At (S n)) in E, Lt by lia. rewrite <- (At M (le_n M)).
    destruct (octs_on (f (S n)) (f M) k (Mo _ _ Ln (le_n M)) (laid_in M (le_n M))) as (x & ->). rewrite nth_error_app1 by lia. exact E. }
  assert (Go : forall m, m <= M -> p < len (octs (s m) k) -> exists n c b y e, n < m /\ Taken s n k p c b y e); [|exact (Go M (le_n M) Lp)]. clear Lp.
  induction m as [|m IH]; intros Lm Lp.
  - rewrite S0 in Lp. cbn in Lp. lia.
  - destruct (Nat.lt_ge_cases p (len (octs (s m) k))) as [Lt|Ge]; [destruct (IH ltac:(lia) Lt) as (n & c & b & y & e & Ln & T); exists n, c, b, y, e; split; [lia|exact T]|].
    destruct (laid_step m Lm) as [E|(Lf & E)]; [rewrite E in Lp; lia|]. destruct (step_at cd host g N Hg (f m) Lf) as (k' & S1 & _ & _ & O). rewrite <- E, !At in S1, O by lia. destruct (Nat.eq_dec k k') as [->|Ne]; [|rewrite (O k Ne) in Lp; lia].
    destruct (wrote_all _ _ _ _ S1) as (c & b & t & Wr). pose proof (wrote_text _ _ _ _ _ _ Wr) as T. cbn [as_one p_n] in T. rewrite T, length_app in Lp. unfold plain in Lp. rewrite length_map in Lp.
    destruct (nth_error t (p - len (octs (s m) k'))) as [(y & e)|] eqn:Et; [|apply nth_error_None in Et; lia]. exists m, c, b, y, e. split; [lia|]. exists t, (p - len (octs (s m) k')). split; [exact Wr|]. split; [lia|exact Et].
Qed.
(** V-B08: whatever the value of an octet was taken from is on record. *)
Theorem taken_drawn n k p c b y e q : n < M -> Taken s n k p c b y e -> In q (srcs e) -> exists l, drawn_for g N unit tt k p = Some l /\ In (c, (tt, b + q)) l.
Proof.
  intros Ln T I. destruct (taken_text _ _ _ _ _ _ _ _ T) as (Lt & _). destruct T as (t & i & Wr & _ & E). pose proof (wrote_in _ _ _ _ _ _ _ _ _ _ Wr E I) as D.
  destruct (laid_step n Ln) as [Q|(Lf & Q)]; [rewrite Q in Lt; lia|]. rewrite <- (At n), <- (At (S n)), Q in Lt, D by lia. pose proof (octs_le (S (f n)) N k Lf (le_n _)) as Le.
  destruct (drawn_there cd host g N Hg unit tt k p ltac:(lia)) as (m & Lm & Lp & _ & _ & _ & Dr).
  assert (m = f n) as ->. { destruct (Nat.lt_trichotomy m (f n)) as [Lx|[X|Lx]]; [|exact X|]; [pose proof (octs_le (S m) (f n) k Lx ltac:(lia))|pose proof (octs_le (S (f n)) m k Lx ltac:(lia))]; lia. }
  eexists. split; [exact Dr|]. apply in_map_iff. exists (c, (tt, b + q)). split; [reflexivity|exact D].
Qed.
(** The first octet of the status line of a response that was passed on. *)
Theorem status_taken k j c m : In (j, Some (c, m)) (q_src (m_cl (s M) k)) -> exists n b y e, n < M /\ j = len (s_resp (q_n (m_cl (s n) k))) /\ Taken s n k (len (octs (s n) k) + 9) c b y e /\ ((exists q, e = Copy q) \/ y = x0d).
Proof.
  assert (Go : forall x, x <= M -> In (j, Some (c, m)) (q_src (m_cl (s x) k)) -> exists n, n < x /\ ~ In (j, Some (c, m)) (q_src (m_cl (s n) k)) /\ In (j, Some (c, m)) (q_src (m_cl (s (S n)) k))).
  { induction x as [|x IH]; intros Lx I; [rewrite S0 in I; destruct I|]. assert (De : In (j, Some (c, m)) (q_src (m_cl (s x) k)) \/ ~ In (j, Some (c, m)) (q_src (m_cl (s x) k))) by (destruct (in_dec (fun a b : nat * option (nat * nat) => ltac:(repeat decide equality)) (j, Some (c, m)) (q_src (m_cl (s x) k))); auto).
    destruct De as [Y0|N0]; [destruct (IH ltac:(lia) Y0) as (n & Ln & Q); exists n; split; [lia|exact Q]|exists x; auto]. }
  intros I. destruct (Go M (le_n M) I) as (n & Ln & N0 & Y0). destruct (laid_step n Ln) as [Q|(Lf & Q)]; [rewrite Q in Y0; contradiction|].
  destruct (step_at cd host g N Hg (f n) Lf) as (k' & S1 & _ & _ & O). rewrite <- Q, !At in S1, O by lia. destruct (Nat.eq_dec k k') as [->|Ne]; [|rewrite (O k Ne) in Y0; contradiction].
  destruct (head_from _ _ _ _ _ _ _ S1 N0 Y0) as (Ej & b & t & Wr & Cs). destruct Cs as [(y & q & E)|E]; [exists n, b, y, (Copy q)|exists n, b, x0d, Own]; (split; [exact Ln|]; split; [exact Ej|]; split; [exists t, 9; auto|eauto]).
Qed.
End POOL.
End NGX.

(** ** The program beside the record *)
Section WORLD.
Variables (cc : nat -> ccfg) (cd1 cd2 : code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Exp : Expecting cd2).
Variables (ck cu : ccfg) (sc su : scfg).
Local Abbreviation A := (V.engine_part (FvHttp.QARead.std sc) ck sc).
Local Abbreviation B := (V.engine_part (FvHttp.QARead.std su) cu su).
Local Abbreviation LA := (V.part_lawful (FvHttp.QARead.std sc) ck sc (FvHttp.QABound.solid_std sc)).
Local Abbreviation LB := (V.part_lawful (FvHttp.QARead.std su) cu su (FvHttp.QABound.solid_std su)).
Local Abbreviation dn t := (L.dn (Y.many A) B t).
Local Abbreviation ups c t := (L.ups (Y.many A) B c t).
Lemma steady_a : Y.Steady A. Proof. intros t0 e. exists (V.pconn [e]). apply V.pconn_app. Qed.
Local Abbreviation LM := (Y.many_lawful A LA steady_a).

Section RUN.
Variables (h : nat -> W.world) (M : nat).
Hypothesis H : W.phist_w cc cd1 cd2 hostv h M.
Local Abbreviation s := (fun n => W.w_px (h n)).
Local Abbreviation wire k := (s_wire (q_n (m_cl (s M) k))).
(** The program: on each connection what was said and used there; whom its
    requests were for, and what its octets were taken from, by its own states
    and steps. *)
Definition real_pool (t : list (L.jev (Y.many A) B)) : R.real (Y.many A) B :=
  @R.Real (Y.many A) B (L.g_side (Y.many A) (dn t)) (fun c => L.g_side B (ups c t)) (sent_by (s M)) (real_drew cd1 s M).

Section SD.
Variables (g : nat -> mst) (N : nat) (Ls : list deal) (w1 w2 Ws : nat -> list V.tev) (K : nat) (t : list (L.jev (Y.many A) B)).
Hypothesis J : Joint_sd cc cd1 hostv ck cu sc su h M g N Ls w1 w2 Ws K t.
Local Abbreviation JF F := (F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J).
(** What was sent to a client is what SD 2.1 has as made on its connection. *)
Lemma sent_made k p : p < len (wire k) <-> L.Is_made (L.g_side A (Y.at_c k (dn t))) tt p.
Proof.
  destruct (Nat.lt_ge_cases k K) as [Lk|Ge].
  - rewrite (JF js_dn k Lk). destruct (JF js_down k) as [C|(E1 & E2 & Z)]; [split; [apply (cu_writ _ _ _ _ _ _ _ _ C)|apply (cu_all _ _ _ _ _ _ _ _ C)]|].
    rewrite E1, E2, Z. split; [cbn; lia|intros Md; destruct (L.g_unmade_yet _ LA _ _ Md)].
  - destruct (JF js_rest k Ge) as (Z & ->). rewrite Z. split; [cbn; lia|intros Md; destruct (L.g_unmade_yet _ LA _ _ Md)].
Qed.
Lemma wire_octs k p : p < len (wire k) -> p < len (texts (s_resp (q_n (m_cl (s M) k)))).
Proof. intros Lp. destruct (at_wire _ _ (nd_at cc cd1 cd2 hostv h M H k M (le_n M))) as (z & ->). rewrite length_app. lia. Qed.
Lemma none_first : s 0 = m0. Proof. destruct H as (I & _). exact (W.sw_px _ I). Qed.
(** Whom a request was sent for: the record is exact. *)
Lemma sent_exact c j o : sent_by (s M) c j o <-> L.snt_ (Y.many A) B t c j o.
Proof.
  split.
  - intros (k & w & a & E1 & E2 & E3 & ->). change (Y.Sent_for A B t c j k (a_no a)). apply (JF js_sent). split; [apply nth_error_Some; congruence|]. split.
    + destruct (JF js_up c w E2) as (v1 & v2 & -> & (qu & Au & C)). apply (cu_ask _ _ _ _ _ _ _ _ C). rewrite <- (Forall2_length (proj1 Au)), (twin_asked _ _ _ E2). unfold renum. rewrite length_map, length_combine, length_seq, Nat.min_id. apply nth_error_Some. congruence.
    + apply (loan_request _ _ _ _ _ _ _ _ (JF js_loans)). split; [exact E1|]. eauto.
  - intros S. destruct o as [|n]; [destruct (JF js_none c j S)|]. rewrite <- (Y.code_who n) in S |- *. apply (JF js_sent) in S as (_ & _ & Q). apply (loan_request _ _ _ _ _ _ _ _ (JF js_loans)) in Q as (E1 & w & a & E2 & E3 & E4). exists (fst (Y.who n)), w, a. rewrite E4. auto.
Qed.
(** V-B09 *)
Theorem pool_registers : R.Registers (Y.many A) B t (real_pool t).
Proof.
  constructor; cbn [R.r_dn R.r_up R.r_sent R.r_took real_pool].
  - apply R.same_refl.
  - intros c. apply R.same_refl.
  - exact sent_exact.
  - exact (JF js_record).
  - intros [k []] p c [] q (Lp & n & b & y & e & q' & Ln & T & I & ->). cbn [fst] in Lp, T. destruct (JF js_laid) as (f & Fm & Mo & At & Sp).
    destruct (taken_drawn cd1 (zs hostv) g N (JF js_pool) s M f Fm Mo At Sp n k p c b y e q' Ln T I) as (l & D & In_).
    assert (Md : L.Is_made (L.g_side (Y.many A) (dn t)) (k, tt) p) by (apply (Y.made_all (fun k => L.g_side A (Y.at_c k (dn t)))); apply sent_made; exact Lp).
    destruct (L.rec_there _ _ LM t _ p (JF js_run) Md) as ([l'|] & Rc); [|destruct (proj1 (JF js_record) _ _ Rc)]. exists l'. split; [exact Rc|]. pose proof (JF js_drawn k tt p l' Rc) as D'. pose proof (eq_trans (eq_sym D') D) as Q. injection Q as ->. exact In_.
Qed.
(** V-B10: no desync in fact. *)
Theorem pool_quiet : ~ R.Real_desync (Y.many A) B (real_pool t).
Proof. exact (R.registered_safe _ _ _ _ pool_registers (JF js_quiet)). Qed.
(** V-B10: an octet that client [k] uses for its request [i]: it is the
    octet [y], it was made in one step of nginx, and whatever its value was
    taken from there, an origin made that for a request that nginx had sent
    for request [i] of client [k]. *)
Theorem pool_real k p i : FvHttp.TRRelay.s_takes (L.g_side A (Y.at_c k (dn t))) tt p i ->
  exists n c b y e, n < M /\ Taken cd1 s n k p c b y e /\ nth_error (texts (s_resp (q_n (m_cl (s M) k)))) p = Some y /\
    forall q, In q (srcs e) -> exists q' j, FvHttp.TRRelay.s_for (L.g_side B (ups c t)) tt (b + q) q' /\ FvHttp.TRRelay.s_deeds (L.g_side B (ups c t)) (FvHttp.TRDesync.Asked q' j) /\ sent_by (s M) c j (TROrigin.ClientRequest (Y.code k i)).
Proof.
  intros U. assert (Tk : FvHttp.TRRelay.s_takes (R.r_dn (real_pool t)) (k, tt) p (Y.code k i)) by (exists i; auto).
  destruct (R.registered_source _ _ LM LB t _ pool_registers (JF js_run) (JF js_goods) (k, tt) p _ (JF js_quiet) Tk) as ((l & Rl) & Hl).
  assert (Lp : p < len (wire k)). { apply sent_made. apply (Y.made_all (fun k => L.g_side A (Y.at_c k (dn t))) (k, tt) p). destruct Rl as (t1 & e & d & t2 & E & (Md & _) & _). pose proof (L.jrun_dn _ _ LM _ (JF js_run)) as Ra. rewrite E, L.dn_app in *. change (L.dn (Y.many A) B (L.JDn (Y.many A) B e d :: t2)) with ([e] ++ dn t2) in *. rewrite app_assoc in *. exact (L.made_grows _ _ _ _ (L.g_grows _ LM _ _ Ra) Md). }
  destruct (JF js_laid) as (f & Fm & Mo & At & Sp). destruct (each_taken cd1 (zs hostv) g N (JF js_pool) s M f none_first Fm Mo At Sp k p (wire_octs k p Lp)) as (n & c & b & y & e & Ln & T & Y0).
  exists n, c, b, y, e. split; [exact Ln|]. split; [exact T|]. split; [exact Y0|]. intros q I. destruct (Hl c tt (b + q)) as (q' & j & S1 & S2 & S3); [|exists q', j; auto]. split; [exact Lp|]. exists n, b, y, e, q. auto.
Qed.
End SD.

(** V-B09, V-B10: all in one, for every execution in the domain. *)
Theorem pool_whole : Fit hostv ck cu sc su h M -> exists g N Ls w1 w2 Ws K t, Joint_sd cc cd1 hostv ck cu sc su h M g N Ls w1 w2 Ws K t /\
  R.Registers (Y.many A) B t (real_pool t) /\ ~ R.Real_desync (Y.many A) B (real_pool t).
Proof.
  intros Fi. destruct (pool_sd21 cc cd1 cd2 hostv Ct1 Ct2 Nh Exp ck cu sc su h M H Fi) as (g & N & Ls & w1 & w2 & Ws & K & t & J). exists g, N, Ls, w1, w2, Ws, K, t. split; [exact J|]. split; [eapply pool_registers|eapply pool_quiet]; exact J.
Qed.
End RUN.
End WORLD.
