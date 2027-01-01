(** * IV1344, IV1345, IV1346 (file PoolView): one pool of server
      connections, many clients

    [NgxProxy] has one client and the connections to the server that it uses.
    nginx keeps those connections for all its clients.  Here is that: many
    clients, each with its own side, its transaction and the record of the
    sources of its answers, and one list of server connections.

    A step of the whole is a step [NgxProxy.pstep] of one client on the list
    that all share.  One thing is asked of it, [Alone]: a connection that
    another client has in use now is not touched and not taken.  This is what
    nginx does when it takes a connection out of the cache for a request and
    puts it back after it.  Nothing is said of whose the octets on it are.
    That a kept connection may have been used by anyone before is part of the
    model: [PReuse] takes any that is open and has nothing left to be read.

    [m_who]: for each connection, which client each request on it was sent
    for.  It is written when the request is made, by the client that makes the
    step; it is not read by any step.

    - [xrun]: [NgxProxy.prun] with one more step, [XCached]: the connection
      that the client gets is new to it and yet from the cache, so that an
      attempt on it can be made again;
    - [run_good]: what [NgxProxyWide.Good] says holds of these too;
    - [Seen]: what a client sees.  Each time that it has a connection is a
      connection of its own ([xrun]), which is a piece of the shared one,
      from the place where it was taken ([base]);
    - [own_step] (IV1344), [pool_all] (IV1345): this is kept by each step, of
      the client and of the others;
    - [pool_seen] (IV1346): in every execution of the whole, each client sees
      an execution of a proxy that it has for itself; [pool_one_client]: the
      executions with one client that there were are among those here;
    - [pool_source] (IV1347), [pool_request] (IV1348), [pool_once] (IV1349):
      a client is answered from what was read for its own request; every
      request on a shared connection is that of the client it is noted for;
      and no response is given twice.
    What is read for a request is what nginx takes for its response.  Whether
    the server made it for that request is not said here.

    So what holds of every execution with one client holds of each client
    here.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From DMCommon Require Import Facts.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyOctets.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Lemma nth_error_Some_lt {T : Type} (l : list T) n x : nth_error l n = Some x -> n < length l. Proof. intros E. apply nth_error_Some. congruence. Qed.

(** ** A connection from where it was taken *)
Definition sh_att (b : uconn) (a : att) : att := Att (a_no a) (length (u_wire b) + a_beg a) (a_text a).
Definition sh_rd (b : uconn) (r : rd) : rd := Rd (length (u_got b) + r_beg r) (option_map (Nat.add (length (u_got b))) (r_end r)) (r_fin r) (length (u_att b) + r_for r).
Definition sh (b u : uconn) : uconn := Uc (u_got b ++ u_got u) (length (u_got b) + u_used u) (u_wire b ++ u_wire u) (u_open u) (u_att b ++ map (sh_att b) (u_att u)) (u_rd b ++ map (sh_rd b) (u_rd u)).
Lemma skip_past {T : Type} (a l : list T) n : skipn (length a + n) (a ++ l) = skipn n l.
Proof. induction a as [|x a IH]; [reflexivity|exact IH]. Qed.
Lemma sh_there b u : there (sh b u) = there u. Proof. exact (skip_past _ _ _). Qed.
Lemma sh_ask b no x : there b = [] -> u_used b <= length (u_got b) -> u_open b = true -> asks b no x = sh b (asks uc0 no x).
Proof.
  intros T L O. unfold there in T. assert (E : u_used b = length (u_got b)) by (assert (X := f_equal (@length _) T); rewrite length_skipn in X; cbn in X; lia).
  unfold asks, sh, uc0. cbn. unfold sh_att. cbn. rewrite !app_nil_r, !Nat.add_0_r, <- E, O. reflexivity.
Qed.
Lemma sh_new no x : asks uc0 no x = sh uc0 (asks uc0 no x). Proof. reflexivity. Qed.
Lemma sh_closed b u : closed (sh b u) = sh b (closed u). Proof. reflexivity. Qed.
Lemma sh_reads b u m rs : reads (sh b u) m (u_rd b ++ map (sh_rd b) rs) = sh b (reads u m rs).
Proof. unfold reads, sh. cbn. now rewrite Nat.add_assoc. Qed.
Lemma sh_pred b u : u_att u <> [] -> pred (length (u_att (sh b u))) = length (u_att b) + pred (length (u_att u)).
Proof. intros N. cbn. rewrite length_app, length_map. destruct (u_att u); [congruence|]. cbn. lia. Qed.
Lemma sh_more b u r : u_rd (sh b u) ++ [sh_rd b r] = u_rd b ++ map (sh_rd b) (u_rd u ++ [r]).
Proof. cbn. now rewrite map_app, app_assoc. Qed.
Lemma sh_fin b u e : u_rd u <> [] -> fin_at (u_rd (sh b u)) (length (u_got b) + e) = u_rd b ++ map (sh_rd b) (fin_at (u_rd u) e).
Proof.
  intros N. destruct (last_split (u_rd u)) as [E|(l & r & E)]; [congruence|]. cbn [sh u_rd]. rewrite E, map_app, app_assoc. cbn [map]. rewrite !fin_snoc, map_app, app_assoc. unfold sh_rd. cbn. now destruct (r_end r).
Qed.
Lemma sh_bare b u : u_att u <> [] -> u_rd u <> [] -> bare_last (sh b u) -> bare_last u.
Proof.
  intros Na Nr (l & a & rs & r & h & Ea & Er & H & B). destruct (last_split (u_att u)) as [E|(l1 & a1 & E1)]; [congruence|]. destruct (last_split (u_rd u)) as [E|(l2 & r2 & E2)]; [congruence|].
  cbn in Ea, Er. rewrite E1, map_app, app_assoc in Ea. rewrite E2, map_app, app_assoc in Er. apply app_inj_tail in Ea as (_ & <-). apply app_inj_tail in Er as (_ & <-).
  exists l1, a1, l2, r2, h. repeat split; auto. cbn in H. now rewrite skip_past in H.
Qed.
Lemma sh_emptied b u : emptied (sh b u) = sh b (emptied u).
Proof. unfold emptied. rewrite sh_there. apply sh_reads. Qed.

(** ** A client that has the proxy for itself *)
Definition on_conn (v : nat) (p : phase) : phase := match p with TWait => TWait | THead _ ca => THead v ca | TBody _ f c cl => TBody v f c cl | TDone _ cl => TDone v cl end.
Definition moved (v : nat) (t : option tx) : option tx := option_map (fun x => Tx (t_no x) (t_text x) (t_put x) (on_conn v (t_ph x))) t.
Section PROXY.
Variables (cd : code) (host : list Z).
Local Abbreviation Pstep := (pstep cd host).
Inductive xstep : pst -> pst -> Prop :=
| XOne s s' : Pstep s s' -> xstep s s'
| XCached n cs sr no x : xstep (P n cs (Some (Tx no x 0 TWait)) sr) (P n (cs ++ [asks uc0 no x]) (Some (Tx no x 0 (THead (length cs) true))) sr).
Inductive xrun : pst -> Prop := XR0 : xrun p0 | XRS s s' : xrun s -> xstep s s' -> xrun s'.
Lemma old_xrun s : prun cd host s -> xrun s. Proof. induction 1; [constructor|eapply XRS; [eassumption|now constructor]]. Qed.

Lemma good_flag n cs no x p k ca ca' sr : Good host (P n cs (Some (Tx no x p (THead k ca))) sr) -> Good host (P n cs (Some (Tx no x p (THead k ca'))) sr).
Proof.
  intros [[I1 I2 I3 I4] R Sr F T]. split.
  - split; [exact I1| |intros y [= <-]; destruct (I3 _ eq_refl) as (B1 & _ & B3 & B4); refine (conj B1 (conj _ (conj B3 B4))); discriminate|exact I4]. intros j u E. destruct (I2 j u E) as ((l & a & q & S & A & B) & At). split; [|exact At]. exists l, a, q. split; [exact S|]. split; [intros y [= <-] O; exact (A _ eq_refl O)|exact B].
  - intros j u E. destruct (R j u E) as [A B]. split; [intros y [= <-] O; exact (A _ eq_refl O)|exact B].
  - exact Sr.
  - intros y j f c cl [= <-] Ph. discriminate Ph.
  - destruct T as [T|(_ & T & _)]; [left; exact T|discriminate T].
Qed.
Lemma good_xstep s s' : xstep s s' -> Turns (p_n s) -> Good host s -> Good host s'.
Proof.
  intros [s0 s1 S|n cs sr no x] T G; [exact (good_base _ _ _ _ S T G)|]. apply (good_flag _ _ _ _ _ _ false). exact (good_base _ _ _ _ (PConnect cd host n cs sr no x) T G).
Qed.
Lemma xstep_turns s s' : xstep s s' -> Turns (p_n s) -> Turns (p_n s').
Proof. intros [s0 s1 S|n cs sr no x] T; [|exact T]. destruct (pstep_moves _ _ _ _ S) as [->|M]; [exact T|exact (turns_moves _ _ _ M T)]. Qed.
Theorem run_good s : xrun s -> Good host s /\ Turns (p_n s).
Proof.
  induction 1 as [|s s' R (G & T) S]; [split; [exact (wide_good cd host _ (PW0 cd host))|exact turns0]|]. split; [exact (good_xstep _ _ S T G)|exact (xstep_turns _ _ S T)].
Qed.
(** Nothing is used that has not come. *)
Definition Fits_ (cs : list uconn) : Prop := forall k u, nth_error cs k = Some u -> u_used u <= length (u_got u).
Lemma fits_step s s' : Pstep s s' -> Fits_ (p_cs s) -> Fits_ (p_cs s').
Proof.
  intros S F. assert (St : forall cs k u v, Fits_ cs -> nth_error cs k = Some u -> (u_used u <= length (u_got u) -> u_used v <= length (u_got v)) -> Fits_ (setn k v cs)).
  { intros cs k u v F0 E H j w Ej. destruct (setn_find _ _ _ _ _ _ E Ej) as [(-> & ->)|(_ & Ej')]; [exact (H (F0 _ _ E))|exact (F0 _ _ Ej')]. }
  destruct S; cbn [p_cs] in *; try exact F; try (eapply St; [exact F|eassumption|]; intros U0; try exact U0; cbn [reads closed emptied u_used u_got]).
  - intros j u E. destruct (Nat.lt_ge_cases j (length cs)) as [L|L]; [rewrite nth_error_app1 in E by exact L; exact (F _ _ E)|]. rewrite nth_error_app2 in E by exact L. destruct (j - length cs) as [|z]; [|destruct z; discriminate E]. injection E as <-. cbn. lia.
  - rewrite length_app. lia.
  - pose proof (head_end _ _ H0) as L. unfold there in L. rewrite length_skipn in L. lia.
  - pose proof (head_end _ _ H0) as L. unfold there in L. rewrite length_skipn in L. lia.
  - pose proof (eat_end _ _ _ _ _ H0) as L. unfold there in L. rewrite length_skipn in L. lia.
  - rewrite Nat.add_0_r. exact U0.
  - unfold there. rewrite length_skipn. lia.
Qed.
Lemma uon_trans a b c : UOn a b -> UOn b c -> UOn a c.
Proof.
  intros [A1 A2 A3 A4 A5] [B1 B2 B3 B4 B5]. split; eauto using more_trans. intros m r E. destruct (A5 _ _ E) as (r1 & E1 & (X1 & X2 & X3 & X4)). destruct (B5 _ _ E1) as (r2 & E2 & (Y1 & Y2 & Y3 & Y4)). exists r2. split; [exact E2|]. repeat split; try congruence. auto.
Qed.

(** ** Many clients *)
Record cl := Cl { q_n : st; q_tx : option tx; q_src : list (nat * option (nat * nat)) }.
Record mst := Mst { m_cl : nat -> cl; m_cs : list uconn; m_who : nat -> list nat }.
Definition as_one (s : mst) (k : nat) : pst := P (q_n (m_cl s k)) (m_cs s) (q_tx (m_cl s k)) (q_src (m_cl s k)).
Definition asked_on (cs : list uconn) (c : nat) : nat := match nth_error cs c with Some u => length (u_att u) | None => 0 end.
(** Who has a connection in use keeps it for himself. *)
Definition Alone (s : mst) (k : nat) (p' : pst) : Prop := forall k' c, k' <> k -> tx_on (q_tx (m_cl s k')) = Some c -> nth_error (p_cs p') c = nth_error (m_cs s) c /\ tx_on (p_tx p') <> Some c.
Definition after (s : mst) (k : nat) (p' : pst) : mst :=
  Mst (fun k' => if k' =? k then Cl (p_n p') (p_tx p') (p_src p') else m_cl s k') (p_cs p') (fun c => m_who s c ++ repeat k (asked_on (p_cs p') c - asked_on (m_cs s) c)).
Definition m0 : mst := Mst (fun _ => Cl s0 None []) [] (fun _ => []).
Inductive mrun : mst -> Prop :=
| MR0 : mrun m0
| MRS s k p' : mrun s -> Pstep (as_one s k) p' -> Alone s k p' -> mrun (after s k p').

(** ** What one client sees *)
(** [Xr]: the executions that one client can see; they are [xrun] here, and
    with refusals ([PoolRefuse]) there are more.  What is said of a step is the
    step that the client sees; that it goes on to an execution is for [Xr]. *)
Section VIEW.
Variable Xr : pst -> Prop.
Hypothesis Xg : forall s, Xr s -> Good host s.
Definition may (s s' : pst) : Prop := s' = s \/ xstep s s'.
Definition src_at (pl : list (nat * uconn)) (x : nat * option (nat * nat)) : nat * option (nat * nat) :=
  match x with (i, Some (v, m)) => match nth_error pl v with Some (c, b) => (i, Some (c, length (u_rd b) + m)) | None => (i, None) end | (i, None) => (i, None) end.
Record SeenBy (cs : list uconn) (who : nat -> list nat) (k : nat) (q : cl) (vs : list uconn) (vt : option tx) (vr : list (nat * option (nat * nat))) (pl : list (nat * uconn)) : Prop := mkSeen {
  se_run : Xr (P (q_n q) vs vt vr);
  se_len : length pl = length vs;
  se_tx : match tx_on (q_tx q) with None => vt = q_tx q | Some c => exists v b u, nth_error pl v = Some (c, b) /\ nth_error vs v = Some u /\ nth_error cs c = Some (sh b u) /\ vt = moved v (q_tx q) end;
  se_past : forall v c b u, nth_error pl v = Some (c, b) -> nth_error vs v = Some u -> exists w, nth_error cs c = Some w /\ UOn (sh b u) w;
  se_src : q_src q = map (src_at pl) vr;
  se_rng : forall i v m, In (i, Some (v, m)) vr -> v < length pl;
  se_who : forall v c b u j, nth_error pl v = Some (c, b) -> nth_error vs v = Some u -> j < length (u_att u) -> nth_error (who c) (length (u_att b) + j) = Some k;
  se_own : forall c j, nth_error (who c) j = Some k -> exists v b u i, nth_error pl v = Some (c, b) /\ nth_error vs v = Some u /\ i < length (u_att u) /\ j = length (u_att b) + i }.
Lemma sh_uon b u u' : UOn u u' -> UOn (sh b u) (sh b u').
Proof.
  assert (M : forall (T : Type) (a l l' : list T), More l l' -> More (a ++ l) (a ++ l')) by (intros T a l l' (x & ->); exists x; now rewrite app_assoc).
  intros [A1 A2 (x & A3) A4 A5]. split; cbn [sh u_got u_wire u_att u_open u_rd]; auto.
  - rewrite A3, map_app. apply M. now exists (map (sh_att b) x).
  - intros m r E. destruct (Nat.lt_ge_cases m (length (u_rd b))) as [L|L].
    + rewrite nth_error_app1 in E |- * by exact L. exists r. split; [exact E|apply rdon_refl].
    + rewrite nth_error_app2 in E |- * by exact L. rewrite nth_error_map in E |- *. destruct (nth_error (u_rd u) _) as [r0|] eqn:E0; [|discriminate E]. injection E as <-. destruct (A5 _ _ E0) as (r1 & -> & (X1 & X2 & X3 & X4)). eexists. split; [reflexivity|]. unfold sh_rd. repeat split; cbn; try congruence. intros e. destruct (r_end r0) as [e0|]; [|discriminate]. rewrite (X4 _ eq_refl). auto.
Qed.
Lemma src_old pl x vr : (forall i v m, In (i, Some (v, m)) vr -> v < length pl) -> map (src_at (pl ++ x)) vr = map (src_at pl) vr.
Proof. intros H. apply map_ext_in. intros [i [[v m]|]] I; [|reflexivity]. cbn. now rewrite nth_error_app1 by exact (H _ _ _ I). Qed.
Lemma asked_set cs c u v : nth_error cs c = Some u -> length (u_att v) = length (u_att u) -> forall j, asked_on (setn c v cs) j = asked_on cs j.
Proof. intros E L j. unfold asked_on. destruct (Nat.eq_dec j c) as [->|N]; [now rewrite (setn_at _ _ _ _ E), E|now rewrite setn_off by exact N]. Qed.
Definition who_next (who : nat -> list nat) (k : nat) (cs cs' : list uconn) (c : nat) : list nat := who c ++ repeat k (asked_on cs' c - asked_on cs c).
Lemma who_same who k cs cs' c : asked_on cs' c = asked_on cs c -> who_next who k cs cs' c = who c.
Proof. intros E. unfold who_next. rewrite E, Nat.sub_diag. apply app_nil_r. Qed.

(** The client goes on with the connection that it has. *)
Lemma goes_on cs who k q vs vt vr pl c v b u u' n' t' sr' vt' vr' : SeenBy cs who k q vs vt vr pl -> nth_error pl v = Some (c, b) -> nth_error vs v = Some u -> nth_error cs c = Some (sh b u) ->
  UOn u u' -> u_att u' = u_att u -> Xr (P n' (setn v u' vs) vt' vr') -> match tx_on t' with None => vt' = t' | Some c' => c' = c /\ vt' = moved v t' end ->
  (exists x, sr' = q_src q ++ map (src_at pl) x /\ vr' = vr ++ x /\ forall i w m, In (i, Some (w, m)) x -> w < length pl) ->
  SeenBy (setn c (sh b u') cs) (who_next who k cs (setn c (sh b u') cs)) k (Cl n' t' sr') (setn v u' vs) vt' vr' pl.
Proof.
  intros [A1 A2 A3 A4 A5 A6 A7 A8] Pv Vv Cc On Sa R Tx (x & -> & -> & Rx).
  assert (Wh : forall j, who_next who k cs (setn c (sh b u') cs) j = who j) by (intros j; apply who_same, (asked_set _ _ _ _ Cc); cbn; now rewrite Sa).
  split; cbn [q_n q_tx q_src].
  - exact R.
  - now rewrite setn_len.
  - destruct (tx_on t') as [c'|]; [|exact Tx]. destruct Tx as (-> & ->). exists v, b, u'. split; [exact Pv|]. split; [exact (setn_at _ _ _ _ Vv)|]. split; [exact (setn_at _ _ _ _ Cc)|reflexivity].
  - intros v0 c0 b0 u0 P0 V0. assert (Old : forall w, nth_error cs c0 = Some w -> exists w', nth_error (setn c (sh b u') cs) c0 = Some w' /\ UOn w w') by exact (fun w => con_set _ _ _ _ Cc (sh_uon _ _ _ On) c0 w).
    destruct (setn_find _ _ _ _ _ _ Vv V0) as [(-> & ->)|(_ & V1)].
    + assert (X := eq_trans (eq_sym Pv) P0). injection X as <- <-. exists (sh b u'). split; [exact (setn_at _ _ _ _ Cc)|apply uon_refl].
    + destruct (A4 _ _ _ _ P0 V1) as (w & W1 & W2). destruct (Old _ W1) as (w' & W3 & W4). exists w'. split; [exact W3|exact (uon_trans _ _ _ W2 W4)].
  - now rewrite A5, map_app.
  - intros i w m I. apply in_app_or in I as [I|I]; [exact (A6 _ _ _ I)|exact (Rx _ _ _ I)].
  - intros v0 c0 b0 u0 j P0 V0 L. rewrite Wh. destruct (setn_find _ _ _ _ _ _ Vv V0) as [(-> & ->)|(_ & V1)]; [|exact (A7 _ _ _ _ _ P0 V1 L)]. rewrite Sa in L. exact (A7 _ _ _ _ _ P0 Vv L).
  - intros c0 j. rewrite Wh. intros H. destruct (A8 _ _ H) as (v0 & b0 & u0 & i & P0 & V0 & L & E). destruct (Nat.eq_dec v0 v) as [->|N].
    + exists v, b0, u', i. rewrite Sa. assert (u0 = u) as -> by congruence. repeat split; auto. exact (setn_at _ _ _ _ Vv).
    + exists v0, b0, u0, i. rewrite setn_off by exact N. auto.
Qed.
(** It does something that is of no server connection. *)
Lemma goes_aside cs who k q vs vt vr pl n' t' sr' vt' vr' : SeenBy cs who k q vs vt vr pl -> xstep (P (q_n q) vs vt vr) (P n' vs vt' vr') ->
  match tx_on t' with None => vt' = t' | Some c => tx_on (q_tx q) = Some c /\ t' = q_tx q /\ vt' = vt end ->
  (exists x, sr' = q_src q ++ map (src_at pl) x /\ vr' = vr ++ x /\ forall i w m, In (i, Some (w, m)) x -> w < length pl) ->
  may (P (q_n q) vs vt vr) (P n' vs vt' vr') /\ (Xr (P n' vs vt' vr') -> SeenBy cs (who_next who k cs cs) k (Cl n' t' sr') vs vt' vr' pl).
Proof.
  intros [A1 A2 A3 A4 A5 A6 A7 A8] X Tx (x & -> & -> & Rx). split; [right; exact X|]. intros R. assert (Wh : forall j, who_next who k cs cs j = who j) by (intros j; now apply who_same).
  split; cbn [q_n q_tx q_src]; auto.
  - destruct (tx_on t') as [c'|]; [|exact Tx]. destruct Tx as (T1 & -> & ->). rewrite T1 in A3. exact A3.
  - now rewrite A5, map_app.
  - intros i w m I. apply in_app_or in I as [I|I]; [exact (A6 _ _ _ I)|exact (Rx _ _ _ I)].
  - intros. rewrite Wh. eauto.
  - intros c0 j. rewrite Wh. apply A8.
Qed.
(** Others go on, or it closes a connection that it does not use. *)
Lemma stays cs cs' who who' k q vs vt vr pl : SeenBy cs who k q vs vt vr pl -> COn cs cs' -> (forall c, tx_on (q_tx q) = Some c -> nth_error cs' c = nth_error cs c) ->
  (forall c j z, nth_error (who c) j = Some z -> nth_error (who' c) j = Some z) -> (forall c j, nth_error (who' c) j = Some k -> nth_error (who c) j = Some k) -> SeenBy cs' who' k q vs vt vr pl.
Proof.
  intros [A1 A2 A3 A4 A5 A6 A7 A8] C H W1 W2. split; eauto.
  - destruct (tx_on (q_tx q)) as [c|]; [|exact A3]. destruct A3 as (v & b & u & X1 & X2 & X3 & X4). exists v, b, u. rewrite (H _ eq_refl). auto.
  - intros v c b u P V. destruct (A4 _ _ _ _ P V) as (w & X1 & X2). destruct (C _ _ X1) as (w' & X3 & X4). exists w'. split; [exact X3|exact (uon_trans _ _ _ X2 X4)].
Qed.
(** It takes a connection: a new one, or one that is there. *)
Lemma takes cs cs' who k n no x sr vs vr pl c b ca : SeenBy cs who k (Cl n (Some (Tx no x 0 TWait)) sr) vs (Some (Tx no x 0 TWait)) vr pl ->
  xstep (P n vs (Some (Tx no x 0 TWait)) vr) (P n (vs ++ [asks uc0 no x]) (Some (Tx no x 0 (THead (length vs) ca))) vr) -> COn cs cs' -> nth_error cs' c = Some (sh b (asks uc0 no x)) ->
  asked_on cs c = length (u_att b) -> length (who c) = asked_on cs c -> (forall j, j <> c -> asked_on cs' j = asked_on cs j) ->
  may (P n vs (Some (Tx no x 0 TWait)) vr) (P n (vs ++ [asks uc0 no x]) (Some (Tx no x 0 (THead (length vs) ca))) vr) /\
  (Xr (P n (vs ++ [asks uc0 no x]) (Some (Tx no x 0 (THead (length vs) ca))) vr) -> SeenBy cs' (who_next who k cs cs') k (Cl n (Some (Tx no x 0 (THead c ca))) sr) (vs ++ [asks uc0 no x]) (Some (Tx no x 0 (THead (length vs) ca))) vr (pl ++ [(c, b)])).
Proof.
  intros [A1 A2 A3 A4 A5 A6 A7 A8] X C Cc Eb Lw Oth. split; [right; exact X|]. intros R. cbn [q_n q_tx q_src] in *.
  assert (Ac : asked_on cs' c = S (length (u_att b))) by (unfold asked_on; rewrite Cc; cbn; rewrite length_app; cbn; lia).
  assert (Wc : who_next who k cs cs' c = who c ++ [k]) by (unfold who_next; rewrite Ac, Eb; replace (S (length (u_att b)) - length (u_att b)) with 1 by lia; reflexivity).
  assert (Wo : forall j, j <> c -> who_next who k cs cs' j = who j) by (intros j N; apply who_same; auto).
  assert (Wm : forall j i z, nth_error (who j) i = Some z -> nth_error (who_next who k cs cs' j) i = Some z).
  { intros j i z E. destruct (Nat.eq_dec j c) as [->|N]; [rewrite Wc|rewrite Wo by exact N; exact E]. rewrite nth_error_app1; [exact E|]. apply nth_error_Some. congruence. }
  assert (Last : forall (T : Type) (l : list T) y, nth_error (l ++ [y]) (length l) = Some y) by (intros T l y; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity).
  assert (Cut : forall (T : Type) (l : list T) y i z, nth_error (l ++ [y]) i = Some z -> (i = length l /\ z = y) \/ nth_error l i = Some z).
  { intros T l y i z E. destruct (Nat.lt_ge_cases i (length l)) as [L|L]; [rewrite nth_error_app1 in E by exact L; auto|]. rewrite nth_error_app2 in E by exact L. destruct (i - length l) as [|w] eqn:D; [injection E as <-; left; split; [lia|reflexivity]|destruct w; discriminate E]. }
  split; cbn [q_n q_tx q_src tx_on t_ph].
  - exact R.
  - rewrite !length_app. cbn. now rewrite A2.
  - exists (length vs), b, (asks uc0 no x). split; [rewrite <- A2; apply Last|]. split; [apply Last|]. split; [exact Cc|reflexivity].
  - intros v c0 b0 u P V. destruct (Cut _ _ _ _ _ P) as [(-> & [= -> ->])|P0].
    + rewrite A2, Last in V. injection V as <-. exists (sh b (asks uc0 no x)). split; [exact Cc|apply uon_refl].
    + destruct (Cut _ _ _ _ _ V) as [(-> & _)|V0]; [apply nth_error_Some_lt in P0; lia|]. destruct (A4 _ _ _ _ P0 V0) as (w & X1 & X2). destruct (C _ _ X1) as (w' & X3 & X4). exists w'. split; [exact X3|exact (uon_trans _ _ _ X2 X4)].
  - now rewrite src_old.
  - intros i v m I. rewrite length_app. specialize (A6 _ _ _ I). lia.
  - intros v c0 b0 u j P V L. destruct (Cut _ _ _ _ _ P) as [(-> & [= -> ->])|P0].
    + rewrite A2, Last in V. injection V as <-. cbn in L. assert (j = 0) as -> by lia. rewrite Wc, Nat.add_0_r, <- Eb, <- Lw. apply Last.
    + destruct (Cut _ _ _ _ _ V) as [(-> & _)|V0]; [apply nth_error_Some_lt in P0; lia|]. apply Wm. exact (A7 _ _ _ _ _ P0 V0 L).
  - intros c0 j H. assert (Old : nth_error (who c0) j = Some k -> exists v b0 u i, nth_error (pl ++ [(c, b)]) v = Some (c0, b0) /\ nth_error (vs ++ [asks uc0 no x]) v = Some u /\ i < length (u_att u) /\ j = length (u_att b0) + i).
    { intros H0. destruct (A8 _ _ H0) as (v & b0 & u & i & P & V & L & E). exists v, b0, u, i. rewrite !nth_error_app1 by (eapply nth_error_Some_lt; eassumption). auto. }
    destruct (Nat.eq_dec c0 c) as [->|N]; [|rewrite Wo in H by exact N; exact (Old H)]. rewrite Wc in H. destruct (Cut _ _ _ _ _ H) as [(-> & _)|H0]; [|exact (Old H0)].
    exists (length vs), b, (asks uc0 no x), 0. split; [rewrite <- A2; apply Last|]. split; [apply Last|]. split; [cbn; lia|]. rewrite Lw, Eb. lia.
Qed.
Lemma moved_on v t c : tx_on t = Some c -> tx_on (moved v t) = Some v.
Proof. destruct t as [[no x p [|k ca|k f c0 cl0|k cl0]]|]; cbn; congruence. Qed.

(** A step on the connection that it has. *)
Lemma held_step cs who k n t sr vs vt vr pl c v b u u' n' t' sr' vt' vr' : SeenBy cs who k (Cl n t sr) vs vt vr pl -> nth_error pl v = Some (c, b) -> nth_error vs v = Some u -> nth_error cs c = Some (sh b u) ->
  Pstep (P n vs vt vr) (P n' (setn v u' vs) vt' vr') -> u_att u' = u_att u -> match tx_on t' with None => vt' = t' | Some c' => c' = c /\ vt' = moved v t' end ->
  (exists x, sr' = sr ++ map (src_at pl) x /\ vr' = vr ++ x /\ forall i w m, In (i, Some (w, m)) x -> w < length pl) ->
  may (P n vs vt vr) (P n' (setn v u' vs) vt' vr') /\ (Xr (P n' (setn v u' vs) vt' vr') -> SeenBy (setn c (sh b u') cs) (who_next who k cs (setn c (sh b u') cs)) k (Cl n' t' sr') (setn v u' vs) vt' vr' pl).
Proof.
  intros A Pv Vv Cc W Sa Tx X. split; [right; exact (XOne _ _ W)|]. intros R. destruct (pstep_onward _ _ _ _ W) as (_ & C & _). destruct (C _ _ Vv) as (w & Ew & On). cbn [p_cs] in Ew. rewrite (setn_at _ _ _ _ Vv) in Ew. injection Ew as <-.
  exact (goes_on _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Pv Vv Cc On Sa R Tx X).
Qed.
Lemma no_src (pl : list (nat * uconn)) sr vr : exists x, sr = sr ++ map (src_at pl) x /\ vr = vr ++ x /\ forall i w m, In (i, Some (w, m)) x -> w < length pl.
Proof. exists []. cbn. rewrite !app_nil_r. split; [reflexivity|]. split; [reflexivity|]. intros i w m []. Qed.
Lemma own_src (pl : list (nat * uconn)) sr (vr : list (nat * option (nat * nat))) i : exists x, sr ++ [(i, None)] = sr ++ map (src_at pl) x /\ vr ++ [(i, None)] = vr ++ x /\ forall i w m, In (i, Some (w, m)) x -> w < length pl.
Proof. exists [(i, None)]. split; [reflexivity|]. split; [reflexivity|]. intros j w m [E|[]]. discriminate E. Qed.
Lemma good_on n vs vt vr v u x : Xr (P n vs vt vr) -> nth_error vs v = Some u -> vt = Some x -> tx_on vt = Some v -> On x u /\ u_att u <> [].
Proof.
  intros R V Ex O. destruct (Xg _ R) as [I Ru _ _ _]. destruct (Ru _ _ V) as [A _]. split; [exact (proj1 (A _ Ex O))|]. destruct (iv_conn _ _ I _ _ V) as ((l & a & q & (E & _) & _) & _). rewrite E. now destruct l.
Qed.
Lemma rest_rd u : u_att u <> [] -> AtRest u -> u_rd u <> [].
Proof. intros N (F & _) E. unfold fors in F. rewrite E in F. cbn in F. destruct (u_att u); [congruence|discriminate F]. Qed.
Lemma body_rd u : AtBody u -> u_rd u <> []. Proof. intros (_ & _ & l & r & E & _). rewrite E. now destruct l. Qed.

(** IV1344: what a client does on the shared connections is a step that it
    sees as one of its own; or it is none, when it closes a connection that no
    one has. *)
Lemma view_step cz who k q vs vt vr pl p' : SeenBy cz who k q vs vt vr pl -> Fits_ cz -> (forall c, length (who c) = asked_on cz c) -> Pstep (P (q_n q) cz (q_tx q) (q_src q)) p' ->
  exists vs' vt' vr' pl', may (P (q_n q) vs vt vr) (P (p_n p') vs' vt' vr') /\ (Xr (P (p_n p') vs' vt' vr') -> SeenBy (p_cs p') (who_next who k cz (p_cs p')) k (Cl (p_n p') (p_tx p') (p_src p')) vs' vt' vr' pl').
Proof.
  intros A Fi Lw St. pose proof (se_run _ _ _ _ _ _ _ _ A) as R0. pose proof (se_tx _ _ _ _ _ _ _ _ A) as Ht. pose proof (se_src _ _ _ _ _ _ _ _ A) as Sr.
  assert (Lr : length (s_resp (q_n q)) = length (s_resp (q_n q))) by reflexivity.
  destruct q as [qn qt qs]. cbn [q_n q_tx q_src] in *. remember (P qn cz qt qs) as p eqn:Ep. pose proof St as St0.
  assert (Hd : forall c, tx_on qt = Some c -> forall w, nth_error cz c = Some w -> exists v b u, nth_error pl v = Some (c, b) /\ nth_error vs v = Some u /\ w = sh b u /\ nth_error cz c = Some (sh b u) /\ vt = moved v qt /\ v < length pl).
  { intros c E w W. rewrite E in Ht. destruct Ht as (v & b & u & X1 & X2 & X3 & X4). exists v, b, u. repeat split; auto; [congruence|exact (nth_error_Some_lt _ _ _ X1)]. }
  destruct St; injection Ep as <- <- <- <-; cbn [p_n p_cs p_tx p_src].
  - (* the client side *) exists vs, vt, vr, pl. refine (goes_aside _ _ _ _ _ _ _ _ _ _ _ _ _ A ((XOne _ _ (PSide cd host n n' vs vt vr H))) _ (no_src _ _ _)). cbn [q_tx]. destruct (tx_on t); auto.
  - cbn in Ht. subst vt. eexists vs, None, _, pl. refine (goes_aside _ _ _ _ _ _ _ _ _ _ _ _ _ A ((XOne _ _ (POwn cd host n n' vs vr H))) _ (own_src _ _ _ _)); try reflexivity.
  - cbn in Ht. subst vt. eexists vs, _, _, pl. refine (goes_aside _ _ _ _ _ _ _ _ _ _ _ _ _ A ((XOne _ _ (PStart cd host n vs vr o x H H0 H1 H2 H3 H4 H5))) _ (no_src _ _ _)); try reflexivity.
  - (* a new connection *) cbn in Ht. subst vt. do 4 eexists. refine (takes _ _ _ _ _ _ _ _ _ _ _ (length cs) uc0 false A ((XOne _ _ (PConnect cd host n vs vr no x))) (con_app _ _) _ _ _ _).
    + cbn. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
    + unfold asked_on. destruct (nth_error cs (length cs)) eqn:Q; [apply nth_error_Some_lt in Q; lia|reflexivity].
    + apply Lw.
    + intros j N. unfold asked_on. destruct (Nat.lt_ge_cases j (length cs)) as [L|L]; [now rewrite nth_error_app1 by exact L|]. rewrite (proj2 (nth_error_None cs j) L), (proj2 (nth_error_None (cs ++ [asks uc0 no x]) j)); [reflexivity|rewrite length_app; cbn; lia].
  - (* one that is there *) cbn in Ht. subst vt. pose proof (sh_ask u no x H1 (Fi _ _ H) H0) as Es. rewrite Es. do 4 eexists. refine (takes _ _ _ _ _ _ _ _ _ _ _ k0 u true A ((XCached n vs vr no x)) _ (setn_at _ _ _ _ H) _ (Lw _) _).
    + rewrite <- Es. exact (proj1 (proj2 (pstep_onward _ _ _ _ St0))).
    + unfold asked_on. now rewrite H.
    + intros j N. unfold asked_on. now rewrite setn_off by exact N.
  - (* writes *) destruct (Hd _ H _ H0) as (v & b & w & Pv & Vv & -> & Cc & -> & Lv). exists (setn v (Uc (u_got w) (u_used w) (u_wire w ++ y) true (u_att w) (u_rd w)) vs), (Some (Tx no x (p + length y) (on_conn v ph))), vr, pl.
    replace (Uc (u_got (sh b w)) (u_used (sh b w)) (u_wire (sh b w) ++ y) true (u_att (sh b w)) (u_rd (sh b w))) with (sh b (Uc (u_got w) (u_used w) (u_wire w ++ y) true (u_att w) (u_rd w))) by (unfold sh; cbn; now rewrite app_assoc).
    refine (held_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Pv Vv Cc (PWrite cd host n vs vr no x p (on_conn v ph) v w y (moved_on _ _ _ H) Vv H1 H2 H3) eq_refl _ (no_src _ _ _)).
    cbn. cbn in H. destruct ph; try discriminate H; injection H as ->; auto.
  - (* octets come *) destruct (Hd _ H _ H0) as (v & b & w & Pv & Vv & -> & Cc & -> & Lv). exists (setn v (Uc (u_got w ++ y) (u_used w) (u_wire w) true (u_att w) (u_rd w)) vs), (moved v t), vr, pl.
    replace (Uc (u_got (sh b w) ++ y) (u_used (sh b w)) (u_wire (sh b w)) true (u_att (sh b w)) (u_rd (sh b w))) with (sh b (Uc (u_got w ++ y) (u_used w) (u_wire w) true (u_att w) (u_rd w))) by (unfold sh; cbn; now rewrite app_assoc).
    refine (held_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Pv Vv Cc (PRecv cd host n vs vr _ v w y (moved_on _ _ _ H) Vv H1 H2) eq_refl _ (no_src _ _ _)). rewrite H. auto.
  - (* 103 *) destruct (Hd _ eq_refl _ H) as (v & b & w & Pv & Vv & -> & Cc & -> & Lv). destruct (good_on _ _ _ _ _ _ _ R0 Vv eq_refl eq_refl) as (_ & Na). do 3 eexists. exists pl. rewrite sh_there in *. rewrite (sh_pred _ _ Na).
    replace (Rd (u_used (sh b w)) (Some (u_used (sh b w) + uh_len h)) false (length (u_att b) + pred (length (u_att w)))) with (sh_rd b (Rd (u_used w) (Some (u_used w + uh_len h)) false (pred (length (u_att w))))) by (unfold sh_rd; cbn; now rewrite Nat.add_assoc).
    rewrite sh_more, sh_reads. refine (held_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Pv Vv Cc (PHint cd host n vs vr no x p v ca w h Vv H0 H1 H2) eq_refl _ (no_src _ _ _)). cbn. auto.
  - (* the head *) destruct (Hd _ eq_refl _ H) as (v & b & w & Pv & Vv & -> & Cc & -> & Lv). destruct (good_on _ _ _ _ _ _ _ R0 Vv eq_refl eq_refl) as (_ & Na). do 3 eexists. exists pl. rewrite sh_there in *. rewrite (sh_pred _ _ Na).
    pose proof (PHead cd host n n' vs vr no x p v ca w h d m o l c fr mk pre mid post Vv H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10) as W. cbv zeta in W. fold f in W.
    replace (Rd (u_used (sh b w)) (if over f then Some (u_used (sh b w) + uh_len h) else None) true (length (u_att b) + pred (length (u_att w)))) with (sh_rd b (Rd (u_used w) (if over f then Some (u_used w + uh_len h) else None) true (pred (length (u_att w))))) by (unfold sh_rd; cbn; destruct (over f); cbn; now rewrite ?Nat.add_assoc).
    rewrite sh_more, sh_reads. refine (held_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Pv Vv Cc W eq_refl _ _).
    + destruct (over f); cbn; auto.
    + exists [(length (s_resp n), Some (v, length (u_rd w)))]. split; [|split; [reflexivity|]]. { cbn. rewrite Pv, length_app, length_map. reflexivity. } intros i j r [[= <- <- <-]|[]]. exact Lv.
  - (* the body *) destruct (Hd _ eq_refl _ H) as (v & b & w & Pv & Vv & -> & Cc & -> & Lv). destruct (good_on _ _ _ _ _ _ _ R0 Vv eq_refl eq_refl) as (Ob & Na). do 3 eexists. exists pl. rewrite sh_there in *.
    pose proof (PData cd host n n' vs vr no x p v f c cl0 w m y f' Vv H0 H1) as W. 
    replace (if over f' then fin_at (u_rd (sh b w)) (u_used (sh b w) + m) else u_rd (sh b w)) with (u_rd b ++ map (sh_rd b) (if over f' then fin_at (u_rd w) (u_used w + m) else u_rd w)) by (destruct (over f'); [|reflexivity]; rewrite <- (sh_fin _ _ _ (body_rd _ Ob)); f_equal; cbn; lia).
    rewrite sh_reads. refine (held_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Pv Vv Cc W eq_refl _ (no_src _ _ _)). destruct (over f'); cbn; auto.
  - (* its end by the close *) destruct (Hd _ eq_refl _ H) as (v & b & w & Pv & Vv & -> & Cc & -> & Lv). destruct (good_on _ _ _ _ _ _ _ R0 Vv eq_refl eq_refl) as (Ob & Na). do 3 eexists. exists pl. rewrite sh_there in *.
    replace (u_used (sh b w)) with (length (u_got b) + u_used w) by reflexivity. rewrite (sh_fin _ _ _ (body_rd _ Ob)), sh_reads, sh_closed.
    refine (held_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Pv Vv Cc (PEof cd host n n' vs vr no x p v c cl0 w Vv H0 H1) eq_refl _ (no_src _ _ _)); try reflexivity.
  - destruct (Hd _ eq_refl _ H) as (v & b & w & Pv & Vv & -> & Cc & -> & Lv). do 3 eexists. exists pl. rewrite sh_closed.
    refine (held_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Pv Vv Cc (PCut cd host n n' vs vr no x p v f c cl0 w Vv H0) eq_refl _ (no_src _ _ _)); try reflexivity.
  - (* kept *) destruct (Hd _ eq_refl _ H) as (v & b & w & Pv & Vv & -> & Cc & -> & Lv). rewrite sh_there in *. do 3 eexists. exists pl.
    refine (goes_aside _ _ _ _ _ _ _ _ _ _ _ _ _ A ((XOne _ _ (PKeep cd host n vs vr no x v w Vv H0))) _ (no_src _ _ _)); try reflexivity.
  - destruct (Hd _ eq_refl _ H) as (v & b & w & Pv & Vv & -> & Cc & -> & Lv). destruct (good_on _ _ _ _ _ _ _ R0 Vv eq_refl eq_refl) as (Ob & Na). do 3 eexists. exists pl. rewrite sh_emptied.
    refine (held_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Pv Vv Cc (PLeave cd host n vs vr no x v w Vv (sh_bare _ _ Na (rest_rd _ Na Ob) H0)) eq_refl _ (no_src _ _ _)); try reflexivity.
  - destruct (Hd _ eq_refl _ H) as (v & b & w & Pv & Vv & -> & Cc & -> & Lv). do 3 eexists. exists pl. rewrite sh_closed.
    refine (held_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Pv Vv Cc (PClose cd host n vs vr no x p v w cl0 Vv) eq_refl _ (no_src _ _ _)); try reflexivity.
  - (* one that is idle, of anyone *) exists vs, vt, vr, pl. split; [left; reflexivity|]. intros _. refine (stays _ _ _ _ _ _ _ _ _ _ A (proj1 (proj2 (pstep_onward _ _ _ _ St0))) _ _ _); cbn [q_tx p_cs].
    + intros c E. apply setn_off. intros ->. exact (H E).
    + intros c j z E. rewrite who_same; [exact E|]. now apply (asked_set _ _ u).
    + intros c j E. rewrite who_same in E; [exact E|]. now apply (asked_set _ _ u).
  - destruct (Hd _ eq_refl _ H) as (v & b & w & Pv & Vv & -> & Cc & -> & Lv). do 3 eexists. exists pl. rewrite sh_closed.
    refine (held_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Pv Vv Cc (PRetry cd host n vs vr no x p v w m Vv H0 H1) eq_refl _ (no_src _ _ _)); try reflexivity.
  - destruct (Hd _ eq_refl _ H) as (v & b & w & Pv & Vv & -> & Cc & -> & Lv). do 3 eexists. exists pl. rewrite sh_closed.
    refine (held_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Pv Vv Cc (PFail cd host n n' vs vr no x p v ca w Vv H0) eq_refl _ (own_src _ _ _ _)); try reflexivity.
  - cbn in Ht. subst vt. do 3 eexists. exists pl. refine (goes_aside _ _ _ _ _ _ _ _ _ _ _ _ _ A ((XOne _ _ (PNone cd host n n' vs vr no x p H))) _ (own_src _ _ _ _)); try reflexivity.
  - (* the client is gone *) assert (V : exists t', vt = Some t' /\ forall v, tx_on (Some t') = Some v -> exists u, nth_error vs v = Some u /\ u_open u = false).
    { destruct (tx_on (Some t)) as [c|] eqn:O; [|exists t; split; [exact Ht|intros v E; congruence]]. destruct (H0 _ eq_refl) as (z & Ez & Oz). destruct (Hd _ eq_refl _ Ez) as (v & b & w & Pv & Vv & -> & Cc & -> & Lv). eexists. split; [reflexivity|]. intros v' E. rewrite (moved_on _ _ _ O : tx_on (Some _) = _) in E. injection E as <-. exists w. auto. }
    destruct V as (t' & -> & V). do 3 eexists. exists pl. refine (goes_aside _ _ _ _ _ _ _ _ _ _ _ _ _ A ((XOne _ _ (PAbort cd host n vs vr t' H V))) _ (no_src _ _ _)); try reflexivity.
  - destruct (Hd _ H0 _ H1) as (v & b & w & Pv & Vv & -> & Cc & -> & Lv). do 3 eexists. exists pl. rewrite sh_closed.
    refine (held_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Pv Vv Cc (PDrop cd host n vs vr _ v w H (moved_on _ _ _ H0) Vv) eq_refl _ (no_src _ _ _)). rewrite H0. auto.
Qed.

(** ** All of them *)
Record PooledBy (s : mst) : Prop := mkPooled {
  po_fits : Fits_ (m_cs s);
  po_who : forall c, length (m_who s c) = asked_on (m_cs s) c;
  po_one : forall k k' c, tx_on (q_tx (m_cl s k)) = Some c -> tx_on (q_tx (m_cl s k')) = Some c -> k = k';
  po_seen : forall k, exists vs vt vr pl, SeenBy (m_cs s) (m_who s) k (m_cl s k) vs vt vr pl }.
Lemma asked_more cs cs' c : COn cs cs' -> asked_on cs c <= asked_on cs' c.
Proof. intros C. unfold asked_on. destruct (nth_error cs c) as [u|] eqn:E; [|lia]. destruct (C _ _ E) as (u' & -> & O). exact (more_len _ _ (uo_att _ _ O)). Qed.
Hypothesis X0 : Xr p0.
Lemma by_start : PooledBy m0.
Proof.
  split; cbn.
  - intros [|k] u E; discriminate E.
  - intros c. now destruct c.
  - discriminate.
  - intros k. exists [], None, [], []. split; cbn; auto; try (intros [|v]; discriminate); try (intros i v m []); try exact X0. intros c [|j]; discriminate.
Qed.
(** One client makes a step: it sees one of its own, and the others go on. *)
Lemma by_step s k p' : PooledBy s -> COn (m_cs s) (p_cs p') -> Fits_ (p_cs p') -> Alone s k p' ->
  (forall vs vt vr pl, SeenBy (m_cs s) (m_who s) k (m_cl s k) vs vt vr pl -> exists vs' vt' vr' pl', SeenBy (p_cs p') (who_next (m_who s) k (m_cs s) (p_cs p')) k (Cl (p_n p') (p_tx p') (p_src p')) vs' vt' vr' pl') -> PooledBy (after s k p').
Proof.
  intros [F W O Se] C F' Al St. split; cbn [after m_cs m_who m_cl].
  - exact F'.
  - intros c. rewrite length_app, repeat_length, W. pose proof (asked_more _ _ c C). lia.
  - intros k1 k2 c. destruct (Nat.eqb_spec k1 k) as [->|N1], (Nat.eqb_spec k2 k) as [->|N2]; cbn [q_tx]; auto.
    + intros T1 T2. destruct (proj2 (Al _ _ N2 T2) T1).
    + intros T1 T2. destruct (proj2 (Al _ _ N1 T1) T2).
    + apply O.
  - intros k1. destruct (Se k1) as (vs & vt & vr & pl & A). destruct (Nat.eqb_spec k1 k) as [->|N].
    + exact (St _ _ _ _ A).
    + exists vs, vt, vr, pl. refine (stays _ _ _ _ _ _ _ _ _ _ A C _ _ _).
      * intros c T. exact (proj1 (Al _ _ N T)).
      * intros c j z E. rewrite nth_error_app1; [exact E|exact (nth_error_Some_lt _ _ _ E)].
      * intros c j E. destruct (Nat.lt_ge_cases j (length (m_who s c))) as [L|L]; [now rewrite nth_error_app1 in E by exact L|]. rewrite nth_error_app2 in E by exact L. apply nth_error_In, repeat_spec in E. congruence.
Qed.

(** ** Whose request, whose response *)
(** One request has one final answer, behind a refusal too. *)
Lemma good_place s i i' e e' : Good host s -> FE (p_n s) i e -> FE (p_n s) i' e' -> e_no e = e_no e' -> i = i'.
Proof. intros G. destruct (go_turns _ _ G) as [T|(_ & _ & T)]; [exact (place_unique _ _ _ _ _ T)|exact (place_one _ _ _ _ _ _ T)]. Qed.
Lemma by_source s k i c m : PooledBy s -> In (i, Some (c, m)) (q_src (m_cl s k)) -> exists w r a e,
  nth_error (m_cs s) c = Some w /\ nth_error (u_rd w) m = Some r /\ r_fin r = true /\ nth_error (u_att w) (r_for r) = Some a /\
  nth_error (m_who s c) (r_for r) = Some k /\ nth_error (s_resp (q_n (m_cl s k))) i = Some e /\ a_no a = e_no e /\ Asked host (q_n (m_cl s k)) (a_no a) (a_text a).
Proof.
  intros R I. destruct (po_seen _ R k) as (vs & vt & vr & pl & A). pose proof (Xg _ (se_run _ _ _ _ _ _ _ _ A)) as G. rewrite (se_src _ _ _ _ _ _ _ _ A) in I. apply in_map_iff in I as ([i0 [[v m0]|]] & E & I); [|discriminate E]. cbn in E.
  pose proof (se_rng _ _ _ _ _ _ _ _ A _ _ _ I) as L. apply nth_error_Some in L. destruct (nth_error pl v) as [[c0 b]|] eqn:Pv; [|congruence]. injection E as -> -> <-.
  destruct (iv_src _ _ (go_inv _ _ G) _ _ _ I) as (e & u & r & a & E1 & E2 & E3 & E4 & E5). cbn [p_n p_cs] in *. destruct (so_of _ _ _ (go_src _ _ G) _ _ _ I) as (_ & r' & _ & ((u' & U1 & U2) & U3) & _). cbn [p_cs] in U1. assert (r' = r) as -> by congruence.
  destruct (se_past _ _ _ _ _ _ _ _ A _ _ _ _ Pv E2) as (w & W1 & W2).
  assert (Rm : nth_error (u_rd (sh b u)) (length (u_rd b) + m0) = Some (sh_rd b r)) by (cbn; rewrite nth_error_app2 by lia; replace (length (u_rd b) + m0 - length (u_rd b)) with m0 by lia; rewrite nth_error_map, E3; reflexivity).
  assert (Am : nth_error (u_att (sh b u)) (r_for (sh_rd b r)) = Some (sh_att b a)) by (cbn; rewrite nth_error_app2 by lia; replace (length (u_att b) + r_for r - length (u_att b)) with (r_for r) by lia; rewrite nth_error_map, E4; reflexivity).
  destruct (uo_rd _ _ W2 _ _ Rm) as (r1 & R1 & (_ & X2 & X3 & _)). exists w, r1, (sh_att b a), e. rewrite X3. cbn [r_fin sh_rd a_no a_text sh_att] in *.
  split; [exact W1|]. split; [exact R1|]. split; [congruence|]. split; [exact (more_nth _ _ _ _ (uo_att _ _ W2) Am)|]. split; [exact (se_who _ _ _ _ _ _ _ _ A _ _ _ _ _ Pv E2 (nth_error_Some_lt _ _ _ E4))|]. split; [exact E1|]. split; [exact E5|].
  exact (proj1 (proj2 (iv_conn _ _ (go_inv _ _ G) _ _ E2) _ _ E4)).
Qed.
Lemma by_request s c w j a : PooledBy s -> nth_error (m_cs s) c = Some w -> nth_error (u_att w) j = Some a -> exists k, nth_error (m_who s c) j = Some k /\ Asked host (q_n (m_cl s k)) (a_no a) (a_text a).
Proof.
  intros R W Aj. pose proof R as Po. assert (L : j < length (m_who s c)) by (rewrite (po_who _ Po); unfold asked_on; rewrite W; exact (nth_error_Some_lt _ _ _ Aj)).
  destruct (nth_error (m_who s c) j) as [k|] eqn:E; [|apply nth_error_Some in E; [contradiction|exact L]]. exists k. split; [reflexivity|]. destruct (po_seen _ R k) as (vs & vt & vr & pl & A). pose proof (Xg _ (se_run _ _ _ _ _ _ _ _ A)) as G.
  destruct (se_own _ _ _ _ _ _ _ _ A _ _ E) as (v & b & u & i & Pv & Vv & Li & ->). destruct (se_past _ _ _ _ _ _ _ _ A _ _ _ _ Pv Vv) as (w' & W1 & W2). assert (w' = w) as -> by congruence.
  apply nth_error_Some in Li. destruct (nth_error (u_att u) i) as [a0|] eqn:E0; [|congruence]. assert (Am : nth_error (u_att (sh b u)) (length (u_att b) + i) = Some (sh_att b a0)) by (cbn; rewrite nth_error_app2 by lia; replace (length (u_att b) + i - length (u_att b)) with i by lia; rewrite nth_error_map, E0; reflexivity).
  apply (more_nth _ _ _ _ (uo_att _ _ W2)) in Am. assert (a = sh_att b a0) as -> by congruence. exact (proj1 (proj2 (iv_conn _ _ (go_inv _ _ G) _ _ Vv) _ _ E0)).
Qed.
Lemma by_once s k i k' i' c m : PooledBy s -> In (i, Some (c, m)) (q_src (m_cl s k)) -> In (i', Some (c, m)) (q_src (m_cl s k')) -> k = k' /\ i = i'.
Proof.
  intros R I I'. destruct (by_source _ _ _ _ _ R I) as (w & r & a & e & W & Rm & _ & Am & Wh & Er & Ea & _). destruct (by_source _ _ _ _ _ R I') as (w' & r' & a' & e' & W' & Rm' & _ & Am' & Wh' & Er' & Ea' & _).
  assert (w' = w) as -> by congruence. assert (r' = r) as -> by congruence. assert (k' = k) as -> by congruence. split; [reflexivity|]. assert (a' = a) as -> by congruence.
  assert (Fe : forall j d, In (j, d) (q_src (m_cl s k)) -> forall x, nth_error (s_resp (q_n (m_cl s k))) j = Some x -> e_final x = true).
  { intros j d J x Ex. destruct (po_seen _ R k) as (vs & vt & vr & pl & A). pose proof (Xg _ (se_run _ _ _ _ _ _ _ _ A)) as G. rewrite (se_src _ _ _ _ _ _ _ _ A) in J. apply in_map_iff in J as ([j0 o] & E & J). assert (j0 = j) as -> by (destruct o as [[v m1]|]; cbn in E; [destruct (nth_error pl v) as [[? ?]|]|]; congruence).
    destruct o as [[v m1]|]; [destruct (so_of _ _ _ (go_src _ _ G) _ _ _ J) as (x' & _ & (X1 & X2) & _)|destruct (so_own _ _ _ (go_src _ _ G) _ J) as (x' & (X1 & X2) & _)]; cbn in X1; congruence. }
  destruct (po_seen _ R k) as (vs & vt & vr & pl & A). apply (good_place _ _ _ e e' (Xg _ (se_run _ _ _ _ _ _ _ _ A))); [split; [exact Er|exact (Fe _ _ I _ Er)]|split; [exact Er'|exact (Fe _ _ I' _ Er')]|congruence].
Qed.
End VIEW.

(** ** The executions without refusals *)
Definition Seen := SeenBy xrun.
Definition Pooled := PooledBy xrun.
Lemma xrun_good s : xrun s -> Good host s. Proof. intros R. exact (proj1 (run_good _ R)). Qed.
Lemma own_step cz who k q vs vt vr pl p' : Seen cz who k q vs vt vr pl -> Fits_ cz -> (forall c, length (who c) = asked_on cz c) -> Pstep (P (q_n q) cz (q_tx q) (q_src q)) p' ->
  exists vs' vt' vr' pl', Seen (p_cs p') (who_next who k cz (p_cs p')) k (Cl (p_n p') (p_tx p') (p_src p')) vs' vt' vr' pl'.
Proof.
  intros A F W S. destruct (view_step _ xrun_good _ _ _ _ _ _ _ _ _ A F W S) as (vs' & vt' & vr' & pl' & M & B). exists vs', vt', vr', pl'. apply B. pose proof (se_run _ _ _ _ _ _ _ _ _ A) as R. destruct M as [->|M]; [exact R|exact (XRS _ _ R M)].
Qed.
Lemma pool_step s k p' : Pooled s -> Pstep (as_one s k) p' -> Alone s k p' -> Pooled (after s k p').
Proof.
  intros Po S Al. pose proof Po as [F W _ _]. apply by_step; [exact Po|exact (proj1 (proj2 (pstep_onward _ _ _ _ S)))|exact (fits_step _ _ S F)|exact Al|]. intros vs vt vr pl A. exact (own_step _ _ _ _ _ _ _ _ _ A F W S).
Qed.
(** IV1345 *)
Theorem pool_all s : mrun s -> Pooled s.
Proof. induction 1 as [|s k p' R IH S A]; [exact (by_start _ XR0)|exact (pool_step _ _ _ IH S A)]. Qed.
(** IV1346: a client sees a proxy that it has for itself.  [xrun] is an
    execution with one client; its side, what it was answered and what its
    transaction has written are the same. *)
Theorem pool_seen s k : mrun s -> exists vs vt vr pl, Seen (m_cs s) (m_who s) k (m_cl s k) vs vt vr pl /\ xrun (P (q_n (m_cl s k)) vs vt vr) /\ Good host (P (q_n (m_cl s k)) vs vt vr) /\ Turns (q_n (m_cl s k)).
Proof.
  intros R. destruct (po_seen _ _ (pool_all _ R) k) as (vs & vt & vr & pl & A). exists vs, vt, vr, pl. pose proof (se_run _ _ _ _ _ _ _ _ _ A) as X. destruct (run_good _ X) as (G & T). auto.
Qed.
(** The other way: with one client this is the model that there was. *)
Theorem pool_one_client p : prun cd host p -> exists s, mrun s /\ as_one s 0 = p /\ forall k, k <> 0 -> m_cl s k = Cl s0 None [].
Proof.
  induction 1 as [|p p' R (s & M & <- & O) S]; [exists m0; split; [constructor|auto]|]. exists (after s 0 p'). split; [|split].
  - refine (MRS s 0 p' M S _). intros k c N T. rewrite (O _ N) in T. discriminate T.
  - now destruct p'.
  - intros k N. cbn. destruct (Nat.eqb_spec k 0); [congruence|exact (O _ N)].
Qed.

(** ** Whose request, whose response *)
(** IV1347: the response [m] on [c] from which client [k] was answered was read
    for a request on [c] that was sent for [k], and for the very request that
    is answered; its text is made of that request. *)
Theorem pool_source s k i c m : mrun s -> In (i, Some (c, m)) (q_src (m_cl s k)) -> exists w r a e,
  nth_error (m_cs s) c = Some w /\ nth_error (u_rd w) m = Some r /\ r_fin r = true /\ nth_error (u_att w) (r_for r) = Some a /\
  nth_error (m_who s c) (r_for r) = Some k /\ nth_error (s_resp (q_n (m_cl s k))) i = Some e /\ a_no a = e_no e /\ Asked host (q_n (m_cl s k)) (a_no a) (a_text a).
Proof. intros R. exact (by_source _ xrun_good _ _ _ _ _ (pool_all _ R)). Qed.
(** IV1348: every request on a connection was sent for a client, and is what
    the writer makes of the request that this client sent. *)
Theorem pool_request s c w j a : mrun s -> nth_error (m_cs s) c = Some w -> nth_error (u_att w) j = Some a -> exists k, nth_error (m_who s c) j = Some k /\ Asked host (q_n (m_cl s k)) (a_no a) (a_text a).
Proof. intros R. exact (by_request _ xrun_good _ _ _ _ _ (pool_all _ R)). Qed.
(** IV1349: no response of the server is given twice, not to one client and not
    to two. *)
Theorem pool_once s k i k' i' c m : mrun s -> In (i, Some (c, m)) (q_src (m_cl s k)) -> In (i', Some (c, m)) (q_src (m_cl s k')) -> k = k' /\ i = i'.
Proof. intros R. exact (by_once _ xrun_good _ _ _ _ _ _ _ (pool_all _ R)). Qed.
End PROXY.
