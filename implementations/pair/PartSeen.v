(** * IV1315, IV1316 (file PartSeen): what [TRLinks.pledge1] can see of a
      connection on which not all is over

    [Part_seen F c t] sets an account [F] of the connection [c] next to an
    execution [t] of [TRMade1.RRun], as [PledgeSame.Same_seen] does, but
    nothing has to be over.  On both sides are the same: each request; each
    request that was read whole, or whose end its reader holds; each response
    with its beginning, and its end if it has one; how many octets of the
    responses are written; if the server closed; each response that was read
    whole, and for which request; and for which request each octet that is
    written was made.

    What the account has and [t] has not: that a request was read in part and
    its end is not known; that a response was read in part, and the use of its
    octets.  For the last [RRun] has no event ([PledgePart.part_blind]).
    What [t] has and the account has not: where a response that is under way
    would have ended ([ps_put] and [ps_give] allow it).  A response of which
    nothing is written yet may be on one side only.

    - [part_quiet] (IV1315): if the account is [Lined] and [Firm], [pledge1]
      finds no desync in [t];
    - [part_spoken] (IV1316): for texts that fit ([PartRun.Partly]) there is
      such a [t], and [Shown_part] says what is on it.  It comes in two parts:
      in the first are all requests and nothing of a response.

    No implementation is named here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require TRCommon TRDesync TRUnits TRSpots TRRelay TRLinks TRMade1 TRHop TRShape TRBook TRPledge HFXInst HFXRun HFXOctets QARead QABound HFServerConn HFClientConn HFContext.
From DMCommon Require Import Facts CommFacts.
From DMJoint Require Import PairSD.
From IVDelta Require Import DeltaPath DeltaSerial.
From IVPair Require Import PairLined ConnSide PledgeSame OneConn PartRun.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section SEEN.
Variables (r : FvHttp.QARead.rule) (cc : FvHttp.HFClientConn.ccfg) (sc : FvHttp.HFServerConn.scfg).
Variables (F : nat -> cfact -> Prop) (c : conn) (t : list M.rev1).
Local Abbreviation up := (Line c ToServer).
Local Abbreviation back := (Line c ToClient).
Local Abbreviation e := (M.conn t).
Record Part_seen : Prop := mkPartSeen {
  ps_ask : forall i a z, (exists k, F k (Put up i a z Complete true)) <-> exists y, nth_error (X.begun e) i = Some y /\ a = X.qi_at y /\ z = X.qi_at y + len (X.qi_text y);
  ps_take : forall a n f, Taken r cc sc e a n f <-> f = true /\ 0 < n /\ exists k i, (exists fin, F k (Got up i a (a + n) Complete fin)) \/ F k (Decided up i a (a + n));
  ps_put : forall k i a z g fin, F k (Put back i a z g fin) -> a < Hp.wrote_ e -> exists x s, In (x, fin, s) (Hp.gives_ e) /\ a = E.ri_at x /\ z <= Hp.stop x /\ (g = Complete -> z = Hp.stop x);
  ps_give : forall g l s, In (g, l, s) (Hp.gives_ e) -> Hp.wrote_ e <= E.ri_at g \/ exists k i z gr, F k (Put back i (E.ri_at g) z gr l) /\ Nat.min (Hp.stop g) (Hp.wrote_ e) <= z;
  ps_wrote : forall n, (exists k, F k (Written back n)) <-> n <= Hp.wrote_ e;
  ps_shut : (exists k, F k (Shuts back)) <-> In FvHttp.HFXRun.XsShut e;
  ps_read : forall a z f, (exists k i, F k (Got back i a z Complete f)) <-> exists n s, In (n, a, z, f, s) (Hp.files_ e);
  ps_made : forall p j, p < Hp.wrote_ e -> ((exists k i, In_put F c k i p /\ F k (Answer c i j)) <-> exists k, M.Octet t p k /\ M.Right t k j);
  ps_none : forall p, ~ M.Made_none t tt p;
  ps_used : forall p n, M.Takes t p n <-> exists k i a z f, F k (Got back i a z Complete f) /\ a <= p < z /\ F k (Paired c i n);
  ps_framed : forall g l s, In (g, l, s) (Hp.gives_ e) -> Hp.Framed g /\ s = false;
  ps_stay : forall n a z f s, In (n, a, z, f, s) (Hp.files_ e) -> s = false }.

Hypothesis So : FvHttp.QABound.Solid r.
Variable b : FvHttp.HFClientConn.cconn * FvHttp.HFServerConn.sconn.
Hypothesis R : M.RRun r cc sc t b.
Hypothesis Q : Part_seen.
Hypotheses (L : Lined F) (W : Firm F c).
Local Abbreviation B := (FvHttp.TRLinks.pledge1 r cc sc t).
Local Abbreviation DB := (FvHttp.TRLinks.pledged_deeds r cc sc e).
Local Abbreviation shape := (M.shape_ _ _ _ So _ _ R).
(** A request that was taken is one that was sent, and all of it. *)
Lemma taken_sent a n f : Taken r cc sc e a n f -> f = true /\ exists i y, nth_error (X.begun e) i = Some y /\ a = X.qi_at y /\ n = len (X.qi_text y).
Proof.
  intros T0. apply (ps_take Q) in T0 as (-> & _ & k & i & H). split; [reflexivity|]. assert (P : exists k', F k' (Put up i a (a + n) Complete true)).
  { destruct H as [(fin & G)|D]; [destruct (fm_read F c W _ _ _ _ _ _ G) as (z' & P & _ & _ & Ez); rewrite <- (Ez eq_refl) in P; eauto|exact (fm_bound F c W _ _ _ _ D)]. }
  apply (ps_ask Q) in P as (y & N & -> & E0). exists i, y. repeat split; [exact N|lia].
Qed.
(** What was read whole was given so, by the one response that is there. *)
Lemma read_given a z f n s g l s' : In (n, a, z, f, s) (Hp.files_ e) -> In (g, l, s') (Hp.gives_ e) -> Nat.max a (E.ri_at g) < Nat.min z (Hp.stop g) -> a = E.ri_at g /\ z = Hp.stop g /\ f = l /\ z <= Hp.wrote_ e.
Proof.
  intros I G O. destruct (proj2 (ps_read Q a z f) (ex_intro _ n (ex_intro _ s I))) as (k & i & Gt). destruct (li_got F L _ _ _ _ _ _ _ Gt) as [(X0 & _)|(z0 & g0 & P & _ & Wr & E0)]; [discriminate X0|]. destruct (E0 eq_refl) as (-> & <-).
  assert (Lz : z <= Hp.wrote_ e) by (apply (ps_wrote Q); eauto). destruct (ps_give Q _ _ _ G) as [Far|(k' & i' & z' & gr & P' & Le)]; [lia|].
  assert (i = i') as <- by (apply (same_number F L _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.max a (E.ri_at g)) P P'); lia). destruct (li_start F L _ _ _ _ _ _ _ _ _ _ _ _ P P') as (Ea & Ef).
  destruct (ps_put Q _ _ _ _ _ _ P ltac:(pose proof (li_some F L _ _ _ _ _ _ _ P); lia)) as (x & sx & Ix & Ax & _ & Ex). assert (Same : (g, l, s') = (x, f, sx)) by (apply (FvHttp.TRShape.sh_give _ shape _ _ G Ix); cbn; congruence). injection Same as -> _ _. rewrite (Ex eq_refl) in *. auto.
Qed.
(** What an octet was used for is what it was made for, also where the
    response was read in part only. *)
Lemma used_made p n q j : Used_c F c tt p n -> M.Made_for t tt p q -> DB (T.Asked q j) -> j = n.
Proof.
  intros (k & i & a & z & g & f & G & Rg & Pr) (k0 & j0 & y & O & Rt & N & ->) As. apply (b_asked r cc sc t) in As as (y' & N' & E0). injection E0 as E0. pose proof (of_req_at r cc sc t So b R _ _ N) as O1. rewrite E0 in O1. pose proof (req_one r cc sc t So b R _ _ _ O1 (of_req_at r cc sc t So b R _ _ N')) as ->.
  destruct (li_got F L _ _ _ _ _ _ _ G) as [(X0 & _)|(z0 & g0 & P & Le & Wr & _)]; [discriminate X0|]. assert (Lp : p < Hp.wrote_ e) by (assert (z <= Hp.wrote_ e) by (apply (ps_wrote Q); eauto); lia).
  destruct (proj2 (ps_made Q p j Lp) (ex_intro _ k0 (conj O Rt))) as (k1 & i1 & (a1 & z1 & g1 & f1 & P1 & R1) & An). assert (i = i1) as <- by (apply (same_number F L _ _ _ _ _ _ _ _ _ _ _ _ _ p P P1); lia).
  exact (li_answer F L _ _ _ _ _ _ An (li_paired F L _ _ _ _ Pr)).
Qed.
(** IV1315 *)
Theorem part_quiet : ~ TRRelay.Desync_on B.
Proof.
  rewrite (verdict_b r cc sc t). intros [[D|D]|D].
  - assert (Up : forall a z x a' z' v p, DB (T.Put true a z x) -> DB (T.Got true a' z' v) -> a <= p < z -> a' <= p < z' -> a = a' /\ z = z').
    { intros a z x a' z' v p P G H1 H2. apply (b_put_up r cc sc t) in P as (_ & i & y & N & -> & ->). apply (b_got r cc sc t) in G as [(_ & n & -> & Tk)|(X0 & _)]; [|discriminate X0]. destruct (taken_sent _ _ _ Tk) as (_ & j & y' & N' & -> & ->).
      assert (i = j) as <- by (apply (FvHttp.TRShape.h_one _ shape p); [exists y|exists y']; auto). rewrite N in N'. injection N' as <-. auto. }
    assert (Ne : forall l a z v, DB (T.Got l a z v) -> a < z).
    { intros l a z v G. apply (b_got r cc sc t) in G as [(_ & n & -> & Tk)|(_ & _ & n & f & s & _ & L0)]; [|exact L0]. apply (ps_take Q) in Tk. lia. }
    assert (Dn : forall a z x a' z' v p, DB (T.Put false a z x) -> DB (T.Got false a' z' v) -> a <= p < z -> a' <= p < z' -> a = a' /\ z <= z' /\ (x = T.Over -> z = z')).
    { intros a z x a' z' v p P G H1 H2. apply (b_got r cc sc t) in G as [(X0 & _)|(_ & _ & n & f & s & I0 & _)]; [discriminate X0|]. apply (b_plain r cc sc t) in P; [|exact I]. destruct P as [P|(? & ? & _ & X0)]; [|discriminate X0].
      inversion P as [| | |g l s0 G Fr|g l s0 G|g l s0 G Fr Sh| | | | | |]; subst.
      - destruct (read_given _ _ _ _ _ _ _ _ I0 G ltac:(lia)) as (-> & -> & _). auto.
      - destruct (read_given _ _ _ _ _ _ _ _ I0 G ltac:(lia)) as (-> & -> & _). repeat split; [lia|discriminate].
      - destruct (Fr (proj1 (ps_framed Q _ _ _ G))). }
    destruct D as [l a z x a' z' v P G K|l a z x a' z' v P G K1 K2|l a z x z' P G K|l a z z' v P G K|l a z z' P G K]; pose proof (Ne _ _ _ _ G); destruct l;
      try (destruct (Up _ _ _ _ _ _ (Nat.max a a') P G ltac:(lia) ltac:(lia)); lia); try (destruct (Dn _ _ _ _ _ _ (Nat.max a a') P G ltac:(lia) ltac:(lia)) as (? & ? & ?); lia).
    + destruct (Up _ _ _ _ _ _ a P G ltac:(lia) ltac:(lia)); lia.
    + destruct (Dn _ _ _ _ _ _ a P G ltac:(lia) ltac:(lia)) as (? & ? & ?); lia.
    + destruct (Up _ _ _ _ _ _ a P G ltac:(lia) ltac:(lia)); lia.
    + destruct (Dn _ _ _ _ _ _ a P G ltac:(lia) ltac:(lia)) as (? & ? & E0). specialize (E0 eq_refl). lia.
    + apply (b_plain r cc sc t) in P; [|exact I]. destruct P as [P|(? & ? & _ & X0)]; [inversion P|discriminate X0].
    + apply (b_plain r cc sc t) in P; [|exact I]. destruct P as [P|(? & ? & _ & X0)]; [inversion P|discriminate X0].
  - destruct D as (m & x & y & D1 & D2 & Ne). apply (b_plain r cc sc t) in D1; [|exact I]. apply (b_plain r cc sc t) in D2; [|exact I]. destruct D1 as [D1|(? & ? & _ & X0)]; [|discriminate X0]. destruct D2 as [D2|(? & ? & _ & X0)]; [|discriminate X0].
    inversion D1 as [| | | | | |g l s G| | | | |]; subst. inversion D2 as [| | | | | | | | | | |n a z f s' I0 L0]; subst.
    pose proof (FvHttp.TRShape.sh_some M.no_for M.no_none _ shape _ (Hp.gives_in _ _ _ _ G)) as Ls. destruct (read_given _ _ _ _ _ _ _ _ I0 G ltac:(lia)) as (_ & _ & -> & _). rewrite (proj2 (ps_framed Q _ _ _ G)), (ps_stay Q _ _ _ _ _ I0) in Ne. exact (Ne eq_refl).
  - destruct D as (x & p & n & U & D). destruct x. cbn in U. destruct D as [D|(q & j & Md & As & Ne)]; [exact (ps_none Q p D)|]. apply (ps_used Q) in U as (k & i & a & z & f & G & Rg & Pr).
    exact (Ne (used_made p n q j ltac:(exists k, i, a, z, Complete, f; auto) Md As)).
Qed.
End SEEN.

(** ** The execution *)
Import FvHttp.Bytes FvHttp.Spec FvHttp.HFXRun FvHttp.HFXInst FvHttp.HFXOctets FvHttp.HFServerConn FvHttp.HFClientConn FvHttp.HFContext FvHttp.TRHop FvHttp.TRMade1.
Lemma insts_first i : forall (l : list item) m o a, firstn m (insts i o a (map fst l) (map snd l)) = insts i o a (map fst (firstn m l)) (map snd (firstn m l)).
Proof. induction l as [|[x u] l IH]; intros [|m] o a; try reflexivity. cbn. f_equal. apply IH. Qed.
Lemma first_at ll : forall i a m p, a <= p < a + len (gtext (firstn m (items ll))) -> exists g, In g (firstn m (gins i a ll)) /\ ri_at g <= p < stop g.
Proof.
  induction ll as [|l ll IH]; intros i a m p H; [change (items []) with (@nil item) in H; rewrite firstn_nil in H; cbn in H; lia|]. change (items (l :: ll)) with (l ++ items ll) in H. cbn [gins]. rewrite firstn_app, gtext_app, length_app in H. rewrite firstn_app, gnews_len.
  destruct (Nat.lt_ge_cases p (a + len (gtext (firstn m l)))) as [B|B].
  - destruct (insts_at i (firstn m l) 0 a p ltac:(lia)) as (g & I & _ & Rg). exists g. split; [|exact Rg]. apply in_or_app. left. unfold gnews. rewrite insts_first. exact I.
  - destruct (Nat.le_gt_cases m (len l)) as [Lm|Lm]; [replace (m - len l) with 0 in H by lia; cbn in H; lia|]. rewrite (firstn_all2 l) in * by lia. destruct (IH (S i) (a + len (gtext l)) (m - len l) p ltac:(lia)) as (g & I & Rg). exists g. split; [apply in_or_app; right; exact I|exact Rg].
Qed.
Lemma first_in ll : forall i a m g, In g (firstn m (gins i a ll)) -> In g (gins i a ll) /\ a <= ri_at g /\ stop g <= a + len (gtext (firstn m (items ll))).
Proof.
  induction ll as [|l ll IH]; intros i a m g I; [cbn in I; rewrite firstn_nil in I; destruct I|]. change (items (l :: ll)) with (l ++ items ll). cbn [gins] in *. rewrite firstn_app, gnews_len in I. rewrite firstn_app, gtext_app, length_app. apply in_app_or in I as [I|I].
  - pose proof I as I'. unfold gnews in I. rewrite insts_first in I. destruct (insts_in _ _ _ _ _ I) as (_ & A & B). split; [apply in_or_app; left; rewrite <- (firstn_skipn m); apply in_or_app; left; exact I'|lia].
  - destruct (Nat.le_gt_cases m (len l)) as [Lm|Lm]; [replace (m - len l) with 0 in I by lia; destruct I|]. rewrite (firstn_all2 l) by lia. destruct (IH _ _ _ _ I) as (A & B & C). split; [apply in_or_app; right; exact A|lia].
Qed.
Definition src_ (ll : list (list item)) (p : nat) : option nat := nth_error (lab 0 ll) p.
Definition read_far (ll : list (list item)) (m : nat) : nat := len (gtext (firstn m (items ll))).
Record Shown_part (ql : list (request * bytes)) (n : nat) (ll : list (list item)) (v : bytes) (m : nat) (sh : bool) (t1 t2 : list rev1) : Prop := {
  sp_told : Told_part ql n ll v m sh (TRMade1.conn t1) (TRMade1.conn t2);
  sp_first : labels t1 = [] /\ makes t1 = [];
  sp_made : forall p j, (exists k, Octet (t1 ++ t2) p k /\ Right (t1 ++ t2) k j) <-> p < len (text_ ll v) /\ src_ ll p = Some j;
  sp_none : forall x p, ~ Made_none (t1 ++ t2) x p;
  sp_used : forall p n, Takes (t1 ++ t2) p n <-> p < read_far ll m /\ src_ ll p = Some n }.
Lemma quiet_lifts src e : Forall (fun x => forall w, x <> XsWrite w) e -> forall n, labels (lifts src n e) = [] /\ makes (lifts src n e) = [].
Proof.
  induction 1 as [|x e N _ IH]; intros n; [split; reflexivity|]. cbn [lifts]. rewrite labels_app, makes_app. destruct (IH (n + wrote_ [x])) as (A & B). rewrite A, B, !app_nil_r. destruct x; try (split; reflexivity). destruct (N v eq_refl).
Qed.
Lemma bound_rdy src nb : (forall p j, src p = Some j -> j < nb) -> forall e nb' nw, nb <= nb' -> rdy src nb' nw e.
Proof. intros H. induction e as [|x e IH]; intros nb' nw Le; [exact Logic.I|]. split; [intros v p j _ _ E; pose proof (H _ _ E); lia|apply IH; lia]. Qed.
Lemma qins_len ql : forall i a, len (qins i a ql) = len ql.
Proof. induction ql as [|[q u] ql IH]; intros i a; cbn; auto. Qed.
Lemma said_fewer ql v : forall ll, Said_ok (map (@fst request bytes) ql) ll v -> len ll <= len ql.
Proof. induction ql as [|[q u] ql IH]; intros [|l ll] H; cbn; try lia; [destruct H|]. destruct H as (k & _ & H). destruct ll as [|l' ll]; [cbn; lia|]. apply le_n_S. apply IH. exact (proj2 (proj2 H)). Qed.
(** IV1316 *)
Theorem part_spoken c d ql n ll v m sh : c_persist c = true -> k_persist d = true -> k_lv d = Must -> Partly (k_proxy d) ql n ll v m ->
  exists t1 t2 b, RRun (FvHttp.QARead.std d) c d (t1 ++ t2) b /\ Shown_part ql n ll v m sh t1 t2 /\ c_all (fst b) = text_ ll v /\ kpos (fst b) = read_far ll m.
Proof.
  intros Pc Pd Lv P. destruct (partly_run c d ql n ll v m sh Pc Pd Lv P) as (e1 & e2 & b & R & T & Kp). apply FvHttp.QARead.run_embeds in R. set (src := src_ ll).
  assert (Bd : forall p j, src p = Some j -> j < len ql).
  { intros p j E. destruct (lab_at _ _ 0 _ _ E) as (g & I & Eg & _). destruct (gins_in _ _ _ _ I) as (l & _ & N & _). rewrite Nat.sub_0_r, Eg in N. pose proof (said_fewer _ _ _ (proj2 (pt_said _ _ _ _ _ _ P))). apply Nat.lt_le_trans with (len ll); [apply nth_error_Some; congruence|assumption]. }
  destruct (tp_first _ _ _ _ _ _ _ _ T) as (F1 & F2 & F3).
  assert (Rd : rdy src 0 0 (e1 ++ e2)).
  { apply rdy_app. split; [exact (rdy_quiet _ _ F3 _ _)|]. apply (bound_rdy src (len ql) Bd). pose proof (tp_begun _ _ _ _ _ _ _ _ T) as Bg. unfold begun in *. rewrite flat_map_app, F1, app_nil_r in Bg. rewrite Bg, qins_len. apply le_n. }
  destruct (lift_run _ c d src _ b R (rdy_ready _ _ Rd)) as (Rl & _). unfold lift in Rl. rewrite lifts_app in Rl. assert (W1 : wrote_ e1 = 0) by (unfold wrote_; now rewrite F2). rewrite W1 in Rl. cbn [Nat.add] in Rl.
  assert (Wt : wrote_ e2 = len (text_ ll v)) by (pose proof (tp_outs _ _ _ _ _ _ _ _ T) as O; unfold wrote_, outs in *; rewrite flat_map_app, F2 in O; cbn [app] in O; now rewrite O).
  set (l2 := lifts src 0 e2) in *. set (us := uses src (seq 0 (read_far ll m))). destruct (uses_none src (seq 0 (read_far ll m))) as (Cu & Lu & Mu). fold us in Cu, Lu, Mu.
  destruct (quiet_lifts src e1 F3 0) as (La1 & Ma1). destruct (lifts_labels src e2 0) as (La2 & Ma2). fold l2 in La2, Ma2.
  assert (Ls : labels (lifts src 0 e1 ++ l2 ++ us) = seq 0 (len (text_ ll v))) by (rewrite !labels_app, La1, La2, Lu, app_nil_r, Wt; reflexivity).
  assert (Ms : makes (lifts src 0 e1 ++ l2 ++ us) = map src (seq 0 (len (text_ ll v)))) by (rewrite !makes_app, Ma1, Ma2, Mu, app_nil_r, Wt; reflexivity).
  assert (Oc : forall p k, Octet (lifts src 0 e1 ++ l2 ++ us) p k <-> k = p /\ p < len (text_ ll v)).
  { intros p k. unfold Octet. rewrite Ls. split; [intros N; assert (L : p < len (text_ ll v)) by (rewrite <- (length_seq (len (text_ ll v)) 0); apply nth_error_Some; congruence); rewrite nth_error_seq in N; destruct (p <? len (text_ ll v)); [injection N as <-; auto|discriminate N]|].
    intros (-> & L). rewrite nth_error_seq. now rewrite (proj2 (Nat.ltb_lt _ _) L). }
  assert (Mk : forall k, k < len (text_ ll v) -> nth_error (makes (lifts src 0 e1 ++ l2 ++ us)) k = Some (src k)) by (intros k L; rewrite Ms, nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt _ _) L); reflexivity).
  assert (Le : len (text_ ll v) <= len (gtexts ll)) by (destruct (text_pre _ _ _ (proj2 (pt_said _ _ _ _ _ _ P))) as (w & ->); rewrite length_app; lia).
  exists (lifts src 0 e1), (l2 ++ us), b. split; [|split; [|exact Kp]].
  - rewrite app_assoc. assert (G : forall k, k <= read_far ll m -> RRun (FvHttp.QARead.std d) c d ((lifts src 0 e1 ++ l2) ++ uses src (seq 0 k)) b); [|exact (G _ (le_n _))].
    induction k as [|k IH]; intros Lk; [cbn; now rewrite app_nil_r|]. rewrite seq_S. unfold uses. rewrite flat_map_app, app_assoc. cbn [flat_map Nat.add]. rewrite app_nil_r. specialize (IH ltac:(lia)). fold (uses src (seq 0 k)). destruct (src k) as [n0|] eqn:E; [|rewrite app_nil_r; exact IH].
    assert (Cn : TRMade1.conn ((lifts src 0 e1 ++ l2) ++ uses src (seq 0 k)) = e1 ++ e2) by (rewrite !conn_app, (proj1 (uses_none _ _)), app_nil_r; unfold l2; now rewrite !lifts_conn).
    constructor; [exact IH| |]; rewrite Cn.
    + destruct (first_at ll 0 0 m k ltac:(unfold read_far in Lk; lia)) as (g & I & Rg). exists (ri_group g), (ri_at g), (stop g), (fin_of g), false. split; [|exact Rg]. rewrite (tp_files _ _ _ _ _ _ _ _ T). exact (in_map OneConn.filed _ _ I).
    + unfold Begun1. rewrite (tp_begun _ _ _ _ _ _ _ _ T), qins_len. exact (Bd _ _ E).
  - split.
    + rewrite conn_app, Cu, app_nil_r. unfold l2. rewrite !lifts_conn. exact T.
    + auto.
    + intros p j. split; [intros (k & O & Rt); apply Oc in O as (-> & L); unfold Right in Rt; rewrite (Mk _ L) in Rt; split; [exact L|injection Rt as Rt; exact Rt]|]. intros (L & E). exists p. split; [apply Oc; auto|]. unfold Right. rewrite (Mk _ L). f_equal. exact E.
    + intros x p (k & O & N). apply Oc in O as (-> & L). rewrite (Mk _ L) in N. injection N as N. apply nth_error_None in N. rewrite lab_len in N. lia.
    + intros p n0. unfold Takes. rewrite !in_app_iff. unfold us. rewrite uses_in, in_seq. split; [intros [H|[H|(H & E)]]; [destruct (lift_takes src e1 p n0 H)| |split; [lia|exact E]]|intros (L & E); right; right; split; [lia|exact E]].
      destruct (lift_takes src e2 p n0 H).
Qed.
