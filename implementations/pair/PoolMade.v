(** * IV1399 (file PoolMade): the requests on a shared connection, as an origin
      gets them

    An origin is given the requests of any clients, one behind the other.
    What is proved of it ([RespAgree.handed_sent], [giving_side],
    [giving_answer]) is said of the requests of one proxy with one client.
    [twin c] is a proxy in form only: its requests on its one connection are
    those on [c], each made of what its own client had asked.  It is not said
    to be a state that is reached.

    - [made_shared]: each request on a shared connection is a message of the
      strict grammar, made of the request of the client it is noted for;
    - [twin_made], [twin_back]: it is so in [twin c] if and only if it is so
      for that client;
    - [twin_grows]: a step of any client adds to it only;
    - [twin_sends] (IV1399): so what the origin gets is as [RespAgree.Sends]
      asks.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCaller.
From IVLife Require Import HapFwdObs.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxNormal.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree.
From IVPair Require Import PoolView PoolAlone PoolPick.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.

Definition no_life : D.life := let s := D.start_in [] [] DMNginx.NgxNormal.fresh0 in D.Life s s s [] [].
Definition renum (l : list X.att) : list X.att := map (fun x => X.Att (fst x) (X.a_beg (snd x)) (X.a_text (snd x))) (combine (seq 0 (length l)) l).
Lemma renum_nth l j : nth_error (renum l) j = option_map (fun a : X.att => X.Att j (X.a_beg a) (X.a_text a)) (nth_error l j).
Proof.
  unfold renum. rewrite nth_error_map. assert (G : forall (l : list X.att) b j, nth_error (combine (seq b (length l)) l) j = option_map (fun a : X.att => (b + j, a)) (nth_error l j)).
  { clear. induction l as [|a l IH]; intros b [|j]; cbn; try reflexivity; [now rewrite Nat.add_0_r|]. rewrite IH. destruct (nth_error l j); cbn; [now rewrite Nat.add_succ_r|reflexivity]. }
  rewrite G. destruct (nth_error l j); reflexivity.
Qed.
Lemma renum_len l : length (renum l) = length l. Proof. unfold renum. rewrite length_map, length_combine, length_seq. lia. Qed.
Lemma renum_texts l : map X.a_text (renum l) = map X.a_text l.
Proof. apply nth_error_ext. intros j. rewrite !nth_error_map, renum_nth. destruct (nth_error l j); reflexivity. Qed.
Lemma more_nths {T : Type} (l l' : list T) : (forall j x, nth_error l j = Some x -> nth_error l' j = Some x) -> More l l'.
Proof.
  revert l'. induction l as [|a l IH]; intros l' H; [exists l'; reflexivity|]. destruct l' as [|b l']; [discriminate (H 0 a eq_refl)|]. pose proof (H 0 a eq_refl) as Q. cbn in Q. injection Q as ->. destruct (IH l' (fun j => H (S j))) as (x & ->). exists x. reflexivity.
Qed.

Section POOL.
Variables (cd : D.code) (hostv : bytes).
Hypotheses (Ct : Contracts cd) (Nh : hostv <> []).
Local Abbreviation host := (zs hostv).
Local Abbreviation Mrun := (mrun cd host).
Definition life_of (s : mst) (c j : nat) : option D.life := match nth_error (m_who s c) j, nth_error (m_cs s) c with
  | Some k, Some u => match nth_error (X.u_att u) j with Some a => nth_error (D.s_lives (q_n (m_cl s k))) (X.a_no a) | None => None end | _, _ => None end.
Definition twin (s : mst) (c : nat) : X.pst :=
  X.P (D.N None None [] false [] [] false D.c0 (map (fun j => match life_of s c j with Some l => l | None => no_life end) (seq 0 (asked_on (m_cs s) c))) [] [])
    (match nth_error (m_cs s) c with Some u => [X.Uc (X.u_got u) (X.u_used u) (X.u_wire u) (X.u_open u) (renum (X.u_att u)) (X.u_rd u)] | None => [] end) None [].
Lemma twin_asked s c u : nth_error (m_cs s) c = Some u -> asked (twin s c) = renum (X.u_att u).
Proof. intros E. unfold asked, twin. cbn [X.p_cs]. rewrite E. reflexivity. Qed.
Lemma twin_lives s c j l : life_of s c j = Some l -> nth_error (D.s_lives (X.p_n (twin s c))) j = Some l.
Proof.
  intros E. assert (L : j < asked_on (m_cs s) c). { unfold life_of in E. unfold asked_on. destruct (nth_error (m_who s c) j); [|discriminate E]. destruct (nth_error (m_cs s) c) as [u|]; [|discriminate E]. destruct (nth_error (X.u_att u) j) eqn:A; [|discriminate E]. apply nth_error_Some. congruence. }
  cbn [twin X.p_n D.s_lives]. rewrite nth_error_map, nth_error_seq. rewrite (proj2 (Nat.ltb_lt _ _) L). cbn. now rewrite E.
Qed.

Section STATE.
Variable s : mst.
(** Nothing more is asked of the executions, so that the wider ones can use it
    too ([ChunkWorld]). *)
Hypothesis Rq : forall c u j a, nth_error (m_cs s) c = Some u -> nth_error (X.u_att u) j = Some a -> exists k, nth_error (m_who s c) j = Some k /\ XF.Asked host (q_n (m_cl s k)) (X.a_no a) (X.a_text a).
(** Each is noted for a client, and made of a request that it had asked. *)
Lemma noted_by c u j a : nth_error (m_cs s) c = Some u -> nth_error (X.u_att u) j = Some a -> exists k l, nth_error (m_who s c) j = Some k /\ nth_error (D.s_lives (q_n (m_cl s k))) (X.a_no a) = Some l /\ life_of s c j = Some l.
Proof.
  intros E A. destruct (Rq _ _ _ _ E A) as (k & W & (l & o & L & _)). exists k, l. split; [exact W|]. split; [exact L|]. unfold life_of. rewrite W, E, A. exact L.
Qed.
Hypothesis Mk : forall c u j a k, nth_error (m_cs s) c = Some u -> nth_error (X.u_att u) j = Some a -> nth_error (m_who s c) j = Some k -> exists q, MadeOf hostv (as_one s k) a q.
Lemma twin_made_by c u j a k q : nth_error (m_cs s) c = Some u -> nth_error (X.u_att u) j = Some a -> nth_error (m_who s c) j = Some k ->
  MadeOf hostv (as_one s k) a q <-> MadeOf hostv (twin s c) (X.Att j (X.a_beg a) (X.a_text a)) q.
Proof.
  intros E A W. destruct (noted_by c u j a E A) as (k' & l & W' & L & Lf). assert (k' = k) as -> by congruence. pose proof (twin_lives _ _ _ _ Lf) as T.
  split; intros [(l' & m & t & fs & lo & El & Rm) Tx]; (split; [|exact Tx]); exists l', m, t, fs, lo; (split; [|exact Rm]); cbn [X.a_no as_one X.p_n] in *; congruence.
Qed.
Theorem twin_sends_by c o t : (forall u, nth_error (m_cs s) c = Some u -> Shape t u /\ exists z, D.octz (X.u_wire u) = D.s_got o ++ z) -> (nth_error (m_cs s) c = None -> D.s_got o = []) -> Sends hostv (twin s c) o.
Proof.
  intros H H0. destruct (nth_error (m_cs s) c) as [u|] eqn:E.
  2:{ unfold twin. split; unfold asked; cbn [X.p_cs]; rewrite ?E; [exists []; constructor|intros [|n] a Q; discriminate Q|exists []; cbn; rewrite (H0 eq_refl); reflexivity|rewrite (H0 eq_refl); cbn; lia]. }
  destruct (H u eq_refl) as (((l & a & p & (A1 & A2 & A3) & _) & Pl) & (z & Ez)). pose proof (twin_asked _ _ _ E) as As.
  assert (Al : forall j b, nth_error (renum (X.u_att u)) j = Some b -> exists q, MadeOf hostv (twin s c) b q).
  { intros j b Q. rewrite renum_nth in Q. destruct (nth_error (X.u_att u) j) as [a0|] eqn:Aj; [|discriminate Q]. injection Q as <-. destruct (noted_by _ _ _ _ E Aj) as (k & _ & W & _). destruct (Mk _ _ _ _ _ E Aj W) as (q & M). exists q. exact (proj1 (twin_made_by _ _ _ _ _ q E Aj W) M). }
  split.
  - rewrite As. revert Al. generalize (renum (X.u_att u)) as L. induction L as [|b L IH]; intros Al; [exists []; constructor|]. destruct (Al 0 b eq_refl) as (q & Mq). destruct IH as (qs & F); [intros j; exact (Al (S j))|]. exists (q :: qs). now constructor.
  - rewrite As. intros j b Q. rewrite renum_nth in Q. destruct (nth_error (X.u_att u) j) as [a0|] eqn:Aj; [|discriminate Q]. injection Q as <-. cbn [X.a_beg]. rewrite renum_texts, (Pl _ _ Aj). unfold place, XF.whole_of. cbn [fst]. now rewrite xlen_concat, firstn_map.
  - rewrite As, renum_texts. exists (z ++ ReqLineStep.zs (skipn p (X.a_text a))). change (ReqLineStep.zs (concat (map X.a_text (X.u_att u)))) with (D.octz (concat (map X.a_text (X.u_att u)))). rewrite app_assoc, <- Ez, A1, map_app, concat_app. cbn. rewrite app_nil_r, A3. unfold XF.whole_of, D.octz, ReqLineStep.zs. rewrite <- map_app, <- app_assoc, firstn_skipn. reflexivity.
  - unfold X.up_gives, twin. cbn [X.p_cs]. rewrite E. cbn [X.u_wire]. apply (f_equal (@length Z)) in Ez. unfold D.octz in Ez. rewrite length_map, length_app in Ez. lia.
Qed.
End STATE.
Section OLD.
Variable s : mst.
Hypothesis R : Mrun s.
Lemma noted_life c u j a : nth_error (m_cs s) c = Some u -> nth_error (X.u_att u) j = Some a -> exists k l, nth_error (m_who s c) j = Some k /\ nth_error (D.s_lives (q_n (m_cl s k))) (X.a_no a) = Some l /\ life_of s c j = Some l.
Proof. exact (noted_by s (fun c u j a => pool_request _ _ _ _ _ _ _ R) c u j a). Qed.
Lemma twin_made c u j a k q : nth_error (m_cs s) c = Some u -> nth_error (X.u_att u) j = Some a -> nth_error (m_who s c) j = Some k ->
  MadeOf hostv (as_one s k) a q <-> MadeOf hostv (twin s c) (X.Att j (X.a_beg a) (X.a_text a)) q.
Proof. exact (twin_made_by s (fun c u j a => pool_request _ _ _ _ _ _ _ R) c u j a k q). Qed.
Hypothesis Rc : forall k, Reach hostv (as_one s k).
Lemma view_run k : exists p, X.prun cd host p /\ X.p_n p = q_n (m_cl s k).
Proof.
  destruct (pool_seen _ _ _ k R) as (vs & vt & vr & pl & _ & A & _). exact (alone_run _ _ _ A).
Qed.
Lemma made_shared c u j a k : nth_error (m_cs s) c = Some u -> nth_error (X.u_att u) j = Some a -> nth_error (m_who s c) j = Some k -> exists q, MadeOf hostv (as_one s k) a q.
Proof.
  intros E A W. destruct (pool_request _ _ _ _ _ _ _ R E A) as (k' & W' & (l & o & El & Eo & Ea & Tx)). assert (k' = k) as -> by congruence.
  destruct (view_run k) as (p & Rp & Ep). pose proof (text_obj _ _ _ _ Eo Ea Tx) as Tx'. pose proof (Rc k) as Dm. unfold Reach in Dm. rewrite Forall_forall in Dm. specialize (Dm l (nth_error_In _ _ El)). rewrite <- Ep in El.
  destruct (made_whole hostv (life_obj l) (X.a_text a) Nh Dm Tx' (proj2 (up_held _ _ _ _ _ Ct Rp El)) (body_len _ _ _ _ _ Ct Rp El)) as (m & t & fs & lo & M1 & M2 & M3 & M4 & _ & _ & cl & M5).
  eexists. split; [|exists cl; exact M5]. exists l, m, t, fs, lo. cbn [as_one X.p_n]. rewrite <- Ep. auto 10.
Qed.
Theorem twin_sends c o t : (forall u, nth_error (m_cs s) c = Some u -> Shape t u /\ exists z, D.octz (X.u_wire u) = D.s_got o ++ z) -> (nth_error (m_cs s) c = None -> D.s_got o = []) -> Sends hostv (twin s c) o.
Proof. exact (twin_sends_by s (fun c u j a => pool_request _ _ _ _ _ _ _ R) made_shared c o t). Qed.
End OLD.
Theorem twin_grows s k p' c : Mrun s -> X.pstep cd host (as_one s k) p' -> Alone s k p' ->
  More (D.s_lives (X.p_n (twin s c))) (D.s_lives (X.p_n (twin (after s k p') c))) /\ More (asked (twin s c)) (asked (twin (after s k p') c)).
Proof.
  intros R S Al. destruct (XF.pstep_onward _ _ _ _ S) as (On & Co & _). cbn [as_one X.p_n X.p_cs] in On, Co. destruct (nth_error (m_cs s) c) as [u|] eqn:E.
  2:{ unfold twin, asked, asked_on. cbn [X.p_n X.p_cs D.s_lives]. rewrite E. split; eexists; reflexivity. }
  destruct (Co _ _ E) as (u' & E' & [_ _ At _ _]). split.
  - apply more_nths. intros j l Q. cbn [twin X.p_n D.s_lives] in Q. rewrite nth_error_map, nth_error_seq in Q. destruct (Nat.ltb_spec j (asked_on (m_cs s) c)) as [L|L]; [|discriminate Q]. unfold asked_on in L. rewrite E in L. cbn in Q.
    destruct (nth_error (X.u_att u) j) as [a|] eqn:Aj; [|apply nth_error_None in Aj; lia]. destruct (noted_life s R _ _ _ _ E Aj) as (k0 & l0 & W & L0 & Lf). rewrite Lf in Q. injection Q as ->. apply twin_lives. unfold life_of. cbn [after m_who m_cs m_cl].
    rewrite E', nth_error_app1 by (apply nth_error_Some; congruence). rewrite W, (more_nth _ _ _ _ At Aj). destruct (Nat.eqb_spec k0 k) as [->|N]; [cbn; exact (more_nth _ _ _ _ (NgxFacts.on_lives _ _ On) L0)|exact L0].
  - rewrite (twin_asked _ _ _ E), (twin_asked (after s k p') c u' E'). apply more_nths. intros j b Q. rewrite renum_nth in Q |- *. destruct (nth_error (X.u_att u) j) as [a|] eqn:Aj; [|discriminate Q]. now rewrite (more_nth _ _ _ _ At Aj).
Qed.
End POOL.
