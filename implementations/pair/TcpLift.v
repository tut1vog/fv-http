(** * DELTA-D2-C2-A (file TcpLift): which executions of D2-B and D2-C1 are
      there

    [TcpWorld.lay_under] says that each new execution is an old one.  The other
    way: the new ones ask more, so some of the old are not there.  Here is a
    class that is: no end was found at an end that was not made, which for an
    old execution can be read from its last state ([Calm]): no client has seen
    an end, nginx has found no end of a client in either role and does not
    linger, and no connection that nginx closed has a whole last response (one
    that ends with the connection needs the end of the origin).

    - [lift]: such an execution is one of [TcpWorld], with the same states and
      in the same order; its first retry is for a path that failed, each other
      failure is a trouble of nginx itself, and [l_sent] is set only when an
      octet was written;
    - [lift_step]: one step of it.  What is on the way to an origin is left
      there when the step can do without;
    - [calm_back]: what the last state says holds at each before.

    - [go_one], [go_asides]: the same, one step or some steps, from any state
      of [TcpWorld] that is [Clean], also when a client has closed.

    [TcpTwo] builds its executions with this.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes HFServerRead.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxServe.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyChunk.
From DMJoint Require ReqMade.
From IVPair Require Import PoolView PoolLoans PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient OuterWorld TryRule TryConn TryBook TcpLine TcpWorld TcpFail.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Module XL := DMNgxProxy.NgxProxyLife.

(** ** At an end that is over, nothing is written *)
Lemma shut_client_wire cd n n' : NB.client cd n n' -> ~ NB.Same n n' -> D.s_shut n = true -> D.s_wire n' = D.s_wire n.
Proof. intros [S|S|S|S|a b _ Sh _ _ _ ->|s v kp bg at0 tb nx out g w t ls E F _ -> ->] N; try congruence; try contradiction; try reflexivity; destruct S; cbn; try discriminate; reflexivity. Qed.
Lemma own_shut n n' : X.own n n' -> D.s_shut n = false. Proof. intros (h & b & m & r & A & _). destruct A. reflexivity. Qed.
Lemma piece_shut x u n n' : X.piece x u n n' -> D.s_shut n = false. Proof. intros A. destruct A. reflexivity. Qed.
Lemma answer_shut h b u n n' : D.answer h b u n n' -> D.s_shut n = false. Proof. intros A. destruct A. reflexivity. Qed.
Lemma side_shut cd n n' : D.side cd n n' -> D.s_shut n = false. Proof. intros A. destruct A; reflexivity. Qed.
Lemma last_shut cd n n' : NgxRefuse.last cd n n' -> D.s_shut n = false. Proof. intros A. destruct A; reflexivity. Qed.
Lemma pool_shut cd host p p' : Y.pbody cd host p p' -> D.s_shut (X.p_n p) = true -> D.s_wire (X.p_n p') = D.s_wire (X.p_n p).
Proof.
  intros [W _|n' C ->] Sh; [|destruct (NB.chunk_still _ _ _ C) as (A & _); congruence]. revert Sh. destruct W as [s s' S _|n n' cs sr L _|n cs sr a b _ _ _ _ _|n n' cs sr N|n n' cs sr no x p k ca u h d m o l c fr mk _ _ _ _ _ _ _ _ _ _ _ f A|n n' cs sr _ (m & r & A & _)|n n' cs sr no x p k ca u _ _ (m & r & A & _)|n n' cs sr no x p _ (m & r & A & _)]; cbn [X.p_n]; intros Sh; try reflexivity.
  - revert Sh. destruct S; cbn [X.p_n]; intros Sh; try reflexivity; try (match goal with H : D.side _ _ _ |- _ => rewrite (side_shut _ _ _ H) in Sh end; discriminate Sh); try (match goal with H : X.own _ _ |- _ => rewrite (own_shut _ _ H) in Sh end; discriminate Sh); try (match goal with H : X.piece _ _ _ _ |- _ => rewrite (piece_shut _ _ _ _ H) in Sh end; discriminate Sh); try (match goal with H : D.answer _ _ _ _ _ |- _ => rewrite (answer_shut _ _ _ _ _ H) in Sh end; discriminate Sh).
    destruct (X.over f'); [rewrite (piece_shut _ _ _ _ H1) in Sh; discriminate Sh|]. destruct H1 as [(_ & ->)|(_ & Q)]; [reflexivity|rewrite (piece_shut _ _ _ _ Q) in Sh; discriminate Sh].
  - rewrite (last_shut _ _ _ L) in Sh. discriminate Sh.
  - destruct N. reflexivity.
  - destruct A. reflexivity.
  - destruct A. reflexivity.
  - destruct A. reflexivity.
  - destruct A. reflexivity.
Qed.
Lemma origin_shut cd n n' : NB.body_step cd n n' -> D.s_shut n = true -> D.s_wire n' = D.s_wire n.
Proof.
  intros [W _|C] Sh; [|destruct (NB.chunk_still _ _ _ C) as (A & _); congruence]. destruct W as [B|L|a b _ _ _ _ _ ->]; [|rewrite (last_shut _ _ _ L) in Sh; discriminate Sh|reflexivity].
  destruct B as [S|h0 b0 m r A _ _ _ _]; [rewrite (side_shut _ _ _ S) in Sh; discriminate Sh|]. destruct A. reflexivity.
Qed.
Lemma pool_closed cd host p p' c u : Y.pbody cd host p p' -> nth_error (X.p_cs p) c = Some u -> X.u_open u = false -> exists u', nth_error (X.p_cs p') c = Some u' /\ X.u_open u' = false /\ X.u_wire u' = X.u_wire u /\ X.u_got u' = X.u_got u.
Proof.
  intros S U O. destruct (Y.conns_shadow _ _ _ _ S) as [(-> & _)|(s1 & S1 & -> & _)]; [eauto|]. clear S.
  assert (Set_ : forall k v v' cs, nth_error cs k = Some v -> nth_error cs c = Some u -> (X.u_open v = false -> X.u_open v' = false /\ X.u_wire v' = X.u_wire v /\ X.u_got v' = X.u_got v) -> exists u', nth_error (X.setn k v' cs) c = Some u' /\ X.u_open u' = false /\ X.u_wire u' = X.u_wire u /\ X.u_got u' = X.u_got u).
  { intros k v v' cs K C Q. destruct (Nat.eq_dec c k) as [->|N]; [exists v'; assert (v = u) as -> by congruence; split; [exact (XF.setn_at _ _ _ _ K)|exact (Q O)]|exists u; rewrite XF.setn_off by exact N; auto]. }
  destruct S1; cbn [X.p_cs] in *; try (exists u; auto; fail); try (eapply Set_; [eassumption|exact U|]; cbn; intros; split; auto; congruence).
  exists u. rewrite nth_error_app1; [auto|]. apply nth_error_Some. congruence.
Qed.
(** ** What an end leaves behind *)
Lemma head_not_rest u : XL.AtHead u -> ~ XL.AtRest u.
Proof. intros (A & B & _) (C & _). rewrite C in B. apply (f_equal (@List.length _)) in B. rewrite !length_seq in B. destruct (X.u_att u); [congruence|cbn in B; lia]. Qed.
Lemma body_not_rest u : XL.AtBody u -> ~ XL.AtRest u.
Proof. intros (_ & _ & l & r & E & _ & R & _) (_ & F). apply (F r); [rewrite E; apply in_or_app; right; left; reflexivity|exact R]. Qed.
Definition Over (u : X.uconn) : Prop := X.u_open u = false /\ XL.AtRest u.
Lemma over_stays cd host p p' c u : Y.pbody cd host p p' -> FineAt p c -> nth_error (X.p_cs p) c = Some u -> Over u -> exists u', nth_error (X.p_cs p') c = Some u' /\ Over u'.
Proof.
  intros S Fi U (O & R). destruct (Y.conns_shadow _ _ _ _ S) as [(-> & _)|(s1 & S1 & -> & _)]; [exists u; split; [exact U|split; assumption]|]. clear S. pose proof (Fi u U) as [F1 _ _ _].
  assert (Set_ : forall k v v' cs, nth_error cs k = Some v -> nth_error cs c = Some u -> (c = k -> v = u -> Over v') -> exists u', nth_error (X.setn k v' cs) c = Some u' /\ Over u').
  { intros k v v' cs K C Q. destruct (Nat.eq_dec c k) as [->|N]; [exists v'; split; [exact (XF.setn_at _ _ _ _ K)|apply Q; congruence]|exists u; rewrite XF.setn_off by exact N; split; [exact C|split; assumption]]. }
  destruct S1; cbn [X.p_cs X.p_tx] in *; try (exists u; split; [exact U|split; assumption]; fail); try (eapply Set_; [eassumption|exact U|]; intros -> ->); try congruence; try (split; assumption).
  - exists u. split; [|split; assumption]. rewrite nth_error_app1; [exact U|]. apply nth_error_Some. congruence.
  - destruct (head_not_rest _ (F1 _ eq_refl eq_refl) R).
  - destruct (head_not_rest _ (F1 _ eq_refl eq_refl) R).
  - destruct (body_not_rest _ (F1 _ eq_refl eq_refl) R).
  - destruct (body_not_rest _ (F1 _ eq_refl eq_refl) R).
  - split; [reflexivity|]; destruct u; cbn in *; exact R.
  - split; [reflexivity|]; destruct u; cbn in *; exact R.
  - split; [reflexivity|]; destruct u; cbn in *; exact R.
  - split; [reflexivity|]; destruct u; cbn in *; exact R.
  - split; [reflexivity|]; destruct u; cbn in *; exact R.
  - split; [reflexivity|]; destruct u; cbn in *; exact R.
Qed.
Lemma done_over cd host p p' c x f0 co cl : Y.pbody cd host p p' -> FineAt p c -> X.p_tx p = Some x -> X.t_ph x = X.TBody c f0 co cl -> X.tx_on (X.p_tx p') = None -> fate_of p p' c = FDone -> exists u, nth_error (X.p_cs p') c = Some u /\ Over u.
Proof.
  intros S F E Ph T' Q. assert (T : X.tx_on (X.p_tx p) = Some c) by (rewrite E; cbn; now rewrite Ph). destruct (end_step _ _ _ _ _ S F T T') as (u & v & U & V & _ & _ & _ & R). rewrite Q in R. exists v. split; [exact V|]. split; [|exact R].
  destruct (Y.conns_shadow _ _ _ _ S) as [(_ & X0)|(s1 & S1 & C & X0)]; [congruence|]. rewrite C in V. rewrite X0 in T'. clear S C X0 Q R. destruct S1; cbn [X.p_tx X.p_cs] in *; try congruence; try discriminate T'; injection E as <-; cbn [X.t_ph] in Ph; try discriminate Ph; subst; first
    [ cbn in T', T; congruence
    | match goal with |- context [NgxProxy.over ?f] => destruct (NgxProxy.over f) | _ : context [NgxProxy.over ?f] |- _ => destruct (NgxProxy.over f) end; discriminate T'
    | injection Ph as -> _ _ _; rewrite (XF.setn_at _ _ _ _ U) in V; injection V as <-; reflexivity
    | destruct (H0 c) as (w & W & O); [cbn; now rewrite Ph|]; congruence
    | idtac ].
Qed.
(** An attempt at the head that ends, for a client that is there, has an
    answer of nginx. *)
Lemma own_more n n' : X.own n n' -> D.s_resp n' <> D.s_resp n.
Proof. intros (h & b & m & r & A & _) E. destruct A. cbn in E. apply (f_equal (@List.length _)) in E. rewrite length_app in E. cbn in E. lia. Qed.
Lemma head_resp cd host p p' x c ca : Y.pbody cd host p p' -> X.p_tx p = Some x -> X.t_ph x = X.THead c ca -> X.p_tx p' = None -> D.s_shut (X.p_n p) = false -> D.s_resp (X.p_n p') = D.s_resp (X.p_n p) -> False.
Proof.
  intros S E Ph E' Sh Re. revert E E' Sh Re. destruct S as [[s s' S _|n n' cs sr _ _|n cs sr a b _ _ _ _ _|n n' cs sr _|n n' cs sr no x1 p0 k ca1 u h d m o l c1 fr mk _ _ _ _ _ _ _ _ _ _ _ f _|n n' cs sr _ _|n n' cs sr no x1 p0 k ca1 u _ _ (m & r & A & _)|n n' cs sr no x1 p0 _ (m & r & A & _)] _|n' _ ->]; cbn [X.p_tx X.p_n]; intros E E' Sh Re; try congruence; try discriminate.
  - revert E E' Sh Re. destruct S; cbn [X.p_tx X.p_n]; intros E E' Sh Re; try congruence; try discriminate; try (injection E as <-; discriminate Ph). exact (own_more _ _ H0 Re).
  - destruct A. cbn in Re. apply (f_equal (@List.length _)) in Re. rewrite length_app in Re. cbn in Re. lia.
  - destruct A. cbn in Re. apply (f_equal (@List.length _)) in Re. rewrite length_app in Re. cbn in Re. lia.
Qed.
Definition Away_ctl (n : D.st) : Prop := D.k_gone (D.s_ctl n) = true \/ D.k_ling (D.s_ctl n) = true.
Lemma away_client cd n n' : NB.client cd n n' -> Away_ctl n -> Away_ctl n'.
Proof.
  unfold Away_ctl. intros [S|S|[_ _ _ _ B _ _]|S|a b _ _ _ _ _ ->|s v kp bg at0 tb nx out g w t ls E F _ -> ->].
  - destruct S; cbn [D.s_ctl]; auto; subst; cbn; try (intros [Q|Q]; congruence); auto; try (unfold D.again; destruct h; exact (fun H => H)); try (unfold D.final; destruct (D.k_cnt k =? 1); exact (fun H => H)).
  - destruct S; cbn [D.s_ctl]; auto; subst; cbn; try (intros [Q|Q]; congruence); auto; [unfold D.again; destruct h; exact (fun H => H)|unfold NB.spoiled; destruct (D.k_disc k); cbn; intros [Q|Q]; auto].
  - now rewrite B.
  - destruct S; cbn; intros [Q|Q]; discriminate Q.
  - auto.
  - cbn. intros [Q|Q]; discriminate Q.
Qed.

Section WORLD.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Step := (pstep_o rd cd1 cd2 hostv).
Local Abbreviation Lstep := (lstep rd cd1 cd2 hostv).
Local Abbreviation Lhist := (lhist rd cd1 cd2 hostv).
Local Abbreviation Hist_o := (phist_o rd cd1 cd2 hostv).

Record Calm (w : oworld) : Prop := mkCalm {
  ca_seen : forall k, seen (o_ev w k) = EOpen;
  ca_ctl : forall i, ~ Away_ctl (back w i);
  ca_over : forall c u, con_o w c = Some u -> ~ Over u }.
Lemma fine_at w j c : conn_fine (o_px w) -> brun cd1 (zs hostv) (o_px w) -> (exists k, k <> j /\ X.tx_on (q_tx (m_cl (o_px w) k)) = Some c) \/ FineAt (as_one (o_px w) j) c.
Proof.
  intros Cf R. destruct (holder _ _ _ c R) as [(k & T)|N]; [|right; apply Cf; auto]. destruct (Nat.eq_dec k j) as [->|Nk]; [|left; eauto]. right. apply Cf. intros i Ni Ti. exact (Ni (body_single _ _ _ R _ _ _ Ti T)).
Qed.
Lemma calm_step w w' : brun cd1 (zs hostv) (o_px w) -> Step w w' -> Calm w' -> Calm w.
Proof.
  intros R S [A B C]. pose proof (pool_fine _ _ _ R) as Cf. split.
  - intros k. specialize (A k). destruct S as [j e ev Cn _ E O|j p' _ _ _ _|c u o' _ _ _]; cbn [o_ev] in A; auto. destruct (Nat.eq_dec k j) as [->|N]; [|now rewrite O in A by exact N]. rewrite E, seen_snoc in A. destruct e; cbn [saw_ev Can] in *; auto. apply Cn.
  - intros i Q. apply (B i). destruct S as [j e ev _ _ _ _|j p' S _ _ _|c u o' _ S _]; destruct i as [k|d]; cbn [back] in *; unfold side_o in *; cbn [o_px o_or] in *; auto.
    + destruct (Nat.eq_dec k j) as [->|N]; [|rewrite after_off by exact N; exact Q]. rewrite after_at. cbn [q_n]. destruct (side_client cd1 hostv w j p' S) as [->|K]; [exact Q|exact (away_client _ _ _ K Q)].
    + destruct (Nat.eq_dec d c) as [->|N]; [rewrite put_at; exact (away_client _ _ _ (NB.body_client _ _ _ S) Q)|rewrite put_off by exact N; exact Q].
  - intros c u U Ov. destruct S as [j e ev _ _ _ _|j p' S Al _ _|d v o' _ _ _]; try exact (C c u U Ov). unfold con_o in *. cbn [o_px after m_cs] in C.
    destruct (fine_at w j c Cf R) as [(k & Nk & T)|F]; [destruct (Al _ _ Nk T) as (E & _); apply (C c u); [congruence|exact Ov]|]. destruct (over_stays _ _ _ _ c u S F U Ov) as (u' & U' & O'). exact (C c u' U' O').
Qed.
Lemma pool_run h M n : Hist_o h M -> n <= M -> brun cd1 (zs hostv) (o_px (h n)).
Proof. intros H L. exact (bo_px _ _ _ _ (outer_base _ _ _ _ _ _ n H L)). Qed.
Theorem calm_back h M : Hist_o h M -> Calm (h M) -> forall n, n <= M -> Calm (h n).
Proof.
  intros H C n L. remember (M - n) as d eqn:E. revert n L E. induction d as [|d IH]; intros n L E; [assert (n = M) as -> by lia; exact C|]. apply (calm_step _ (h (S n)) (pool_run _ _ n H L)); [exact (Hist.hi_step _ _ _ _ H n ltac:(lia))|]. apply IH; lia.
Qed.

(** ** The state beside it *)
Record Clean (l : lworld) : Prop := mkClean {
  cl_fit : Fit l;
  cl_told : forall i s, told l i s <> None -> told l i s = Some Fin \/ exists c, i = Up c /\ s = Back /\ quit (l_w l) (Up c) Front = true /\ told l i s = Some Cut;
  cl_sent : forall k x, tx_of (l_w l) k = Some x -> X.tx_on (Some x) <> None -> l_sent l k = true -> 0 < X.t_put x }.
Local Abbreviation Star := (star Lstep).
Lemma told_case l i s : told l i s = None \/ told l i s <> None. Proof. destruct (told l i s); [right; discriminate|auto]. Qed.
(** All that was written arrives. *)
Lemma carry l i s : Clean l -> exists l', Star l l' /\ l_w l' = l_w l /\ Clean l' /\ (told l i s = None -> arrived l' i s = wrote (l_w l) i s) /\ (forall j t, told l' j t = told l j t) /\ (forall j t, (j, t) <> (i, s) -> arrived l' j t = arrived l j t) /\ l_saw l' = l_saw l /\ l_sent l' = l_sent l /\ l_log l' = l_log l.
Proof.
  intros C. destruct (told_case l i s) as [T|T]; [|exists l; split; [apply star_refl|]; split; [reflexivity|]; split; [exact C|]; split; [congruence|auto 8]].
  pose proof (fi_in _ (cl_fit _ C) i s) as Le. destruct (Nat.eq_dec (arrived l i s) (wrote (l_w l) i s)) as [E|N]; [exists l; split; [apply star_refl|]; auto 9|].
  set (d := Dir (wrote (l_w l) i s) (d_rst (l_dir l i s)) None). assert (S : Lstep l (LW (l_w l) (set_dir i s d (l_dir l)) (l_cut l) (l_sent l) (l_saw l) (l_log l))) by (apply LsLine, TvOctets; [exact T|lia|lia]).
  assert (Q : forall j t, told (LW (l_w l) (set_dir i s d (l_dir l)) (l_cut l) (l_sent l) (l_saw l) (l_log l)) j t = told l j t).
  { intros j t. unfold told. cbn [l_dir]. destruct (set_dec i s j t) as [[= -> ->]|No]; [rewrite set_at; cbn; symmetry; exact T|now rewrite set_off by exact No]. }
  eexists. split; [exact (star_one _ _ _ S)|]. split; [reflexivity|]. split; [|split; [intros _; unfold arrived; cbn [l_dir]; now rewrite set_at|split; [exact Q|split; [|auto]]]].
  - split; cbn [l_w l_saw l_sent].
    + exact (fit_step _ _ _ _ _ _ S (cl_fit _ C)).
    + intros j t. rewrite Q. apply (cl_told _ C).
    + apply (cl_sent _ C).
  - intros j t No. unfold arrived. cbn [l_dir]. rewrite set_off by congruence. reflexivity.
Qed.
Lemma carry_all L l : Clean l -> exists l', Star l l' /\ l_w l' = l_w l /\ Clean l' /\ (forall i s, In (i, s) L -> told l i s = None -> arrived l' i s = wrote (l_w l) i s) /\ (forall j t, told l' j t = told l j t) /\
  (forall j t, ~ In (j, t) L -> arrived l' j t = arrived l j t) /\ l_saw l' = l_saw l /\ l_sent l' = l_sent l /\ l_log l' = l_log l.
Proof.
  induction L as [|(i, s) L IH]; intros C; [exists l; split; [apply star_refl|]; split; [reflexivity|]; split; [exact C|]; split; [intros i s []|auto 8]|].
  destruct (IH C) as (l1 & S1 & W1 & C1 & A1 & T1 & K1 & Q1 & Q2 & Q3). destruct (carry l1 i s C1) as (l2 & S2 & W2 & C2 & A2 & T2 & K2 & Q4 & Q5 & Q6). exists l2. split; [exact (star_app _ _ _ _ S1 S2)|]. split; [congruence|]. split; [exact C2|]. rewrite W1 in *. split; [|split; [intros j t; now rewrite T2|split; [|repeat split; congruence]]].
  - intros j t I T. destruct (set_dec i s j t) as [[= -> ->]|N]; [apply A2; now rewrite T1|]. rewrite K2 by exact N. destruct I as [I|I]; [congruence|exact (A1 _ _ I T)].
  - intros j t N. cbn [In] in N. rewrite K2; [apply K1; tauto|intros Q; apply N; left; congruence].
Qed.
(** The path to the origin fails, and nginx is told. *)
Lemma cut_up l c : Fit l -> (told l (Up c) Back = None \/ told l (Up c) Back = Some Fin \/ told l (Up c) Back = Some Cut) -> exists l', Star l l' /\ l_w l' = l_w l /\ Fit l' /\ l_saw l' = l_saw l /\ l_sent l' = l_sent l /\ told l' (Up c) Back = Some Cut /\
  (forall j t, (j, t) <> (Up c, Back) -> told l' j t = told l j t) /\ (forall j t, arrived l' j t = arrived l j t) /\ l_log l' = l_log l.
Proof.
  intros F T. assert (T' : told l (Up c) Back = Some Cut \/ (told l (Up c) Back = None \/ told l (Up c) Back = Some Fin)) by tauto. clear T. destruct T' as [T|T]; [exists l; split; [apply star_refl|]; auto 9|].
  assert (exists l1, Star l l1 /\ l_w l1 = l_w l /\ Fit l1 /\ l_saw l1 = l_saw l /\ l_sent l1 = l_sent l /\ l_dir l1 = l_dir l /\ l_log l1 = l_log l /\ l_cut l1 (Up c) = true) as (l1 & S1 & W1 & F1 & Sa1 & Se1 & D1 & Lg1 & K1).
  { destruct (l_cut l (Up c)) eqn:K; [exists l; split; [apply star_refl|]; split; [reflexivity|]; split; [exact F|]; auto|]. pose proof (LsCut rd cd1 cd2 hostv l (Up c) K) as S. eexists. split; [exact (star_one _ _ _ S)|]. split; [reflexivity|]. split; [exact (fit_step _ _ _ _ _ _ S F)|]. cbn [l_saw l_sent l_dir l_cut l_log]. do 4 (split; [reflexivity|]). apply cut_at. }
  assert (S : Lstep l1 (LW (l_w l1) (set_dir (Up c) Back (Dir (arrived l1 (Up c) Back) (d_rst (l_dir l1 (Up c) Back)) (Some Cut)) (l_dir l1)) (l_cut l1) (l_sent l1) (l_saw l1) (l_log l1))).
  { apply LsLine, TvCut; [exact K1|]. unfold told. rewrite D1. exact T. }
  eexists. split; [exact (star_app _ _ _ _ S1 (star_one _ _ _ S))|]. cbn [l_w l_saw l_sent]. split; [exact W1|]. split; [exact (fit_step _ _ _ _ _ _ S F1)|]. do 2 (split; [assumption|]). unfold told, arrived. cbn [l_dir]. split; [now rewrite set_at|]. split; [|split; [|exact Lg1]].
  - intros j t N. rewrite set_off by congruence. now rewrite D1.
  - intros j t. destruct (set_dec (Up c) Back j t) as [[= -> ->]|N]; [rewrite set_at; cbn [d_in]|rewrite set_off by exact N]; unfold arrived; now rewrite D1.
Qed.

(** ** One step *)
Lemma held_open_none s k c : brun cd1 (zs hostv) s -> X.tx_on (q_tx (m_cl s k)) = Some c -> nth_error (m_cs s) c = None -> False.
Proof. intros R T N. destruct (po_seen _ _ (body_all _ _ _ R) k) as (vs & vt & vr & pl & Se). pose proof (se_tx _ _ _ _ _ _ _ _ _ Se) as Q. rewrite T in Q. destruct Q as (v & b & u & _ & _ & U & _). congruence. Qed.
Lemma still_quit w w' i s : Calm w -> Step w w' -> wrote w' i s = wrote w i s \/ quit w i s = false.
Proof.
  intros [_ B _] S. destruct (quit w i s) eqn:Q; [left|auto]. destruct S as [j e ev C _ E O|j p' S _ _ _|c u o' _ S _]; destruct i as [k|d], s; cbn [wrote quit] in *; unfold con_o, side_o in *; cbn [o_ev o_px o_or] in *; auto.
  - destruct (Nat.eq_dec k j) as [->|N]; [|now rewrite O by exact N]. rewrite E, sent_snoc. destruct e; cbn [sent_ev Can] in *; rewrite ?app_nil_r; auto. congruence.
  - destruct (Nat.eq_dec k j) as [->|N]; [|now rewrite after_off by exact N]. rewrite after_at. cbn [q_n]. f_equal. refine (pool_shut _ _ _ _ S _). cbn [as_one X.p_n]. unfold no_more in Q. apply orb_true_iff in Q as [Q|Q]; [exact Q|]. destruct (B (Dn j)). right. exact Q.
  - cbn [after m_cs]. destruct (nth_error (m_cs (o_px w)) d) as [u|] eqn:U; [|discriminate Q]. apply negb_true_iff in Q. destruct (pool_closed _ _ _ _ _ _ S U Q) as (u' & -> & _ & -> & _). reflexivity.
  - destruct (Nat.eq_dec d c) as [->|N]; [|now rewrite put_off by exact N]. rewrite put_at. f_equal. refine (origin_shut _ _ _ S _). unfold no_more in Q. apply orb_true_iff in Q as [Q|Q]; [exact Q|]. destruct (B (Up c)). right. exact Q.
Qed.
Lemma ends_dec w w' : Step w w' -> (exists k c, Ends w w' k c) \/ forall k c, ~ Ends w w' k c.
Proof.
  intros S. destruct S as [j e ev _ _ _ _|j p' _ _ _ _|c u o' _ _ _]; try (right; intros k d (A & B); unfold tx_of in *; cbn [o_px] in B; congruence).
  destruct (X.tx_on (q_tx (m_cl (o_px w) j))) as [c|] eqn:T, (X.tx_on (X.p_tx p')) as [c'|] eqn:T';
    try (right; intros k d (A & B); unfold tx_of in *; cbn [o_px] in B; destruct (Nat.eq_dec k j) as [->|N]; [rewrite after_at in B; cbn [q_tx] in B|rewrite after_off in B by exact N]; congruence).
  left. exists j, c. split; [exact T|]. unfold tx_of. cbn [o_px]. rewrite after_at. exact T'.
Qed.
Lemma ends_one w w' k c j d : Step w w' -> Ends w w' k c -> Ends w w' j d -> j = k /\ d = c.
Proof.
  intros S En En'. destruct (ends_who _ _ _ _ _ _ _ _ S En) as (p' & _ & Ew & _). destruct En as (A & B), En' as (A' & B'). destruct (Nat.eq_dec j k) as [->|N]; [split; congruence|]. rewrite Ew in B'. unfold tx_of in A', B'. cbn [o_px] in B'. rewrite after_off in B' by exact N. congruence.
Qed.
Lemma shuts_dec w w' : Step w w' -> (exists i, Shuts w w' i) \/ forall i, ~ Shuts w w' i.
Proof.
  intros S. assert (G : forall i, (forall j, j <> i -> back w' j = back w j) -> (exists i, Shuts w w' i) \/ forall i, ~ Shuts w w' i).
  { intros i O. destruct (D.s_shut (back w i)) eqn:A, (D.s_shut (back w' i)) eqn:B; try (left; exists i; split; assumption); right; intros j (A' & B'); (destruct (conn_eqb j i) eqn:E; [apply conn_is in E as ->; congruence|]); (assert (N : j <> i) by (intros ->; rewrite (proj2 (conn_is i i) eq_refl) in E; discriminate E)); rewrite (O j N) in B'; congruence. }
  destruct S as [j e ev _ _ _ _|j p' _ _ _ _|c u o' _ _ _].
  - apply (G (Dn 0)). intros [i|i] _; reflexivity.
  - apply (G (Dn j)). intros [i|i] N; cbn [back]; [|reflexivity]. unfold side_o. cbn [o_px]. rewrite after_off by congruence. reflexivity.
  - apply (G (Up c)). intros [i|i] N; cbn [back]; [reflexivity|]. cbn [o_or]. apply put_off. congruence.
Qed.
Lemma wire_put cd host p p' x x' c u u' : Y.pbody cd host p p' -> X.p_tx p = Some x -> X.p_tx p' = Some x' -> X.tx_on (Some x) = Some c -> nth_error (X.p_cs p) c = Some u -> nth_error (X.p_cs p') c = Some u' -> len (X.u_wire u) < len (X.u_wire u') -> 0 < X.t_put x'.
Proof.
  intros S E E' T U U' L. destruct (Y.conns_shadow _ _ _ _ S) as [(A & _)|(s1 & S1 & A & B)]; [rewrite A in U'; assert (u' = u) as -> by congruence; lia|]. rewrite A in U'. rewrite B in E'. clear S A B.
  assert (Set_ : forall k v v' cs, nth_error cs k = Some v -> nth_error cs c = Some u -> nth_error (X.setn k v' cs) c = Some u' -> X.u_wire v' = X.u_wire v -> False).
  { intros k v v' cs K C C' Q. destruct (XF.setn_find _ _ _ _ _ _ K C') as [(-> & ->)|(_ & C2)]; [assert (v = u) as -> by congruence; rewrite Q in L|assert (u' = u) as -> by congruence]; lia. }
  destruct S1; cbn [X.p_cs X.p_tx] in *; try discriminate; try (exfalso; assert (u' = u) as -> by congruence; lia); try (exfalso; eapply Set_; [eassumption|exact U|exact U'|reflexivity]).
  - exfalso. rewrite nth_error_app1 in U' by (apply nth_error_Some; congruence). assert (u' = u) as -> by congruence. lia.
  - injection E' as <-. cbn. destruct y; [contradiction|cbn; lia].
Qed.

(** What is asked of a step, when nothing was found that is not so. *)
Lemma lawful_mild l w' : Fit l -> (forall k, seen (o_ev w' k) = seen (o_ev (l_w l) k)) -> (forall i, D.k_gone (D.s_ctl (back (l_w l) i)) = false -> D.k_gone (D.s_ctl (back w' i)) = false) ->
  (forall i s, wrote w' i s = wrote (l_w l) i s \/ quit (l_w l) i s = false) -> (forall i s, took w' i s <= arrived l i (other s)) ->
  (forall i s, told l i s <> None -> told l i s = Some Fin \/ exists c, i = Up c /\ s = Back /\ wrote w' (Up c) Front = wrote (l_w l) (Up c) Front) -> (forall k, l_saw l k = true -> Leaving (l_w l) w' k) -> Lawful l w'.
Proof.
  intros F Se Go Wq Rd T Lv. split.
  - exact Rd.
  - intros i s. destruct (Wq i s) as [Q|Q]; [left; exact Q|]. destruct (told_case l i (other s)) as [T0|T0]; [right; auto|]. destruct (T _ _ T0) as [Tf|(c & -> & Es & Wr)]; [right; auto|]. destruct s; [left; exact Wr|discriminate Es].
  - intros k. left. apply Se.
  - intros i A G _. rewrite (Go i A) in G. discriminate G.
  - exact Lv.
Qed.
Lemma calm_gone w i : Calm w -> D.k_gone (D.s_ctl (back w i)) = false.
Proof. intros Ca. destruct (D.k_gone (D.s_ctl (back w i))) eqn:G; [|reflexivity]. destruct (ca_ctl _ Ca i). left. exact G. Qed.
Lemma lawful_calm l w' : Fit l -> Calm (l_w l) -> Calm w' -> Step (l_w l) w' -> (forall i s, took w' i s <= arrived l i (other s)) ->
  (forall i s, told l i s <> None -> told l i s = Some Fin \/ exists c, i = Up c /\ s = Back /\ wrote w' (Up c) Front = wrote (l_w l) (Up c) Front) -> (forall k, l_saw l k = true -> Leaving (l_w l) w' k) -> Lawful l w'.
Proof.
  intros F Ca Ca' S. apply (lawful_mild l w' F).
  - intros k. now rewrite (ca_seen _ Ca'), (ca_seen _ Ca).
  - intros i _. exact (calm_gone _ i Ca').
  - intros i s. exact (still_quit _ _ i s Ca S).
Qed.
Lemma leaving_ends w w' k c : Step w w' -> Leaving w w' k -> Ends w w' k c -> fate_of (as_one (o_px w) k) (as_one (o_px w') k) c <> FOwn /\ fate_of (as_one (o_px w) k) (as_one (o_px w') k) c <> FAgain.
Proof.
  intros S (Tx & Re & _) En. destruct (ends_who _ _ _ _ _ _ _ _ S En) as (p' & P & Ew & T' & Aa). destruct En as (T & T1). split; intros F.
  - rewrite Ew in F. cbn [o_px] in F. rewrite Aa in F. destruct (q_tx (m_cl (o_px w) k)) as [x|] eqn:E; [|unfold fate_of in F; cbn [as_one X.p_tx] in F; rewrite E in F; discriminate F]. unfold tx_of in T. rewrite E in T.
    unfold fate_of in F. cbn [as_one X.p_tx X.p_n] in F. rewrite E in F. destruct (X.t_ph x) as [|d ca|d f0 co cl|d cl] eqn:Ph; cbn in T; rewrite Ph in T; try discriminate T; try discriminate F; try (destruct (D.s_shut _); [discriminate F|destruct (last_ended _ _); discriminate F]).
    destruct (X.p_tx p') as [|] eqn:E'; [discriminate F|]. destruct (D.s_shut (q_n (m_cl (o_px w) k))) eqn:Sh; [discriminate F|]. assert (Rs : D.s_resp (X.p_n p') = D.s_resp (side_o w k)) by (rewrite <- Re, Ew; unfold side_o; cbn [o_px]; now rewrite after_at).
    exact (head_resp _ _ _ _ _ _ _ P E Ph E' Sh Rs).
  - destruct (again_who _ _ _ _ _ _ _ _ S ltac:(split; eassumption) F) as (x & u & E & Ph & _ & _ & Ew'). destruct Tx as [Tx|Tx]; rewrite Ew' in Tx; unfold tx_of in Tx, E; cbn [o_px] in Tx; rewrite after_at in Tx; cbn [q_tx X.p_tx] in Tx; [|discriminate Tx]. rewrite E in Tx. injection Tx as Tx. rewrite <- Tx in Ph. discriminate Ph.
Qed.

(** What a step may do here.  No client finds an end; nginx finds none at a
    client, and a program that has closed, or lingers, writes nothing.  A body
    that goes on to the end of its connection ends when the origin has closed
    and all that it wrote was read. *)
Definition Body_ends (w w' : oworld) (k c : nat) : Prop := Ends w w' k c /\ fate_of (as_one (o_px w) k) (as_one (o_px w') k) c = FDone /\ exists x f0 co cl, tx_of w k = Some x /\ X.t_ph x = X.TBody c f0 co cl.
Record Mild (w w' : oworld) : Prop := mkMild {
  mi_seen : forall k, seen (o_ev w' k) = seen (o_ev w k);
  mi_gone : forall i, D.k_gone (D.s_ctl (back w i)) = false -> D.k_gone (D.s_ctl (back w' i)) = false;
  mi_wrote : forall i s, wrote w' i s = wrote w i s \/ quit w i s = false;
  mi_body : forall k c, Body_ends w w' k c -> (forall x f0 co cl, tx_of w k = Some x -> X.t_ph x = X.TBody c f0 co cl -> f0 = X.FEnd) /\ quit w (Up c) Back = true /\ quit w (Up c) Front = false /\ took w (Up c) Front = wrote w (Up c) Back }.
Lemma calm_body w w' k c : brun cd1 (zs hostv) (o_px w) -> Calm w' -> Step w w' -> ~ Body_ends w w' k c.
Proof.
  intros R Ca' S (En & F & x & f0 & co & cl & E & Ph). destruct (ends_who _ _ _ _ _ _ _ _ S En) as (p' & P & Ew & T' & Aa). assert (T : X.tx_on (tx_of w k) = Some c) by exact (proj1 En).
  assert (Fa : FineAt (as_one (o_px w) k) c) by (apply (pool_fine _ _ _ R); intros j Nj Tj; apply Nj; exact (body_single _ _ _ R _ _ _ Tj T)).
  rewrite Ew in F. cbn [o_px] in F. rewrite Aa in F. destruct (done_over _ _ _ _ c x f0 co cl P Fa E Ph T' F) as (u & U & Ov). apply (ca_over _ Ca' c u); [|exact Ov]. rewrite Ew. exact U.
Qed.
Lemma calm_mild w w' : brun cd1 (zs hostv) (o_px w) -> Calm w -> Calm w' -> Step w w' -> Mild w w'.
Proof.
  intros R Ca Ca' S. split.
  - intros k. now rewrite (ca_seen _ Ca'), (ca_seen _ Ca).
  - intros i _. exact (calm_gone _ i Ca').
  - intros i s. exact (still_quit _ _ i s Ca S).
  - intros k c B. destruct (calm_body _ _ _ _ R Ca' S B).
Qed.
Lemma fin_clean l i s : Clean l -> quit (l_w l) i s = true -> told l i s = None -> exists l', Star l l' /\ l_w l' = l_w l /\ Clean l' /\ told l' i s = Some Fin /\ arrived l' i s = wrote (l_w l) i s /\ (forall j t, (j, t) <> (i, s) -> told l' j t = told l j t /\ arrived l' j t = arrived l j t) /\ l_saw l' = l_saw l /\ l_sent l' = l_sent l /\ l_log l' = l_log l.
Proof.
  intros C Q T. destruct (carry l i s C) as (l1 & S1 & W1 & C1 & A1 & T1 & K1 & Sa1 & Se1 & Lg1).
  assert (S : Lstep l1 (LW (l_w l1) (set_dir i s (Dir (arrived l1 i s) (d_rst (l_dir l1 i s)) (Some Fin)) (l_dir l1)) (l_cut l1) (l_sent l1) (l_saw l1) (l_log l1))) by (apply LsLine, TvFin; [now rewrite W1|now rewrite T1|rewrite W1; exact (A1 T)]).
  eexists. split; [exact (star_app _ _ _ _ S1 (star_one _ _ _ S))|]. cbn [l_w l_saw l_sent l_log]. split; [exact W1|]. split; [|split; [unfold told; cbn [l_dir]; now rewrite set_at|split; [unfold arrived at 1; cbn [l_dir]; rewrite set_at; exact (A1 T)|split; [|auto]]]].
  - split; cbn [l_w l_sent]; [exact (fit_step _ _ _ _ _ _ S (cl_fit _ C1))| |exact (cl_sent _ C1)]. intros j t. unfold told. cbn [l_dir]. destruct (set_dec i s j t) as [[= -> ->]|N]; [rewrite set_at; auto|rewrite set_off by exact N; apply (cl_told _ C1)].
  - intros j t N. unfold told, arrived. cbn [l_dir]. rewrite set_off by congruence. split; [exact (T1 j t)|apply K1; congruence].
Qed.

Theorem mild_step l w' : Clean l -> Lined (l_w l) -> brun cd1 (zs hostv) (o_px (l_w l)) -> Mild (l_w l) w' -> Step (l_w l) w' -> (forall k, l_saw l k = true -> Leaving (l_w l) w' k) ->
  exists l', Star l l' /\ l_w l' = w' /\ Clean l' /\ l_saw l' = l_saw l /\ (forall i s, (told l' i s = told l i s \/ told l' i s = Some Cut /\ exists c, i = Up c /\ s = Back /\ quit w' (Up c) Front = true) \/ told l' i s = Some Fin /\ exists k c, i = Up c /\ s = Back /\ Body_ends (l_w l) w' k c) /\ (forall c, took w' (Up c) Back <= arrived l (Up c) Front -> arrived l' (Up c) Front = arrived l (Up c) Front) /\ More (l_log l) (l_log l') /\ (forall k c, Ends (l_w l) w' k c -> exists x q, tx_of (l_w l) k = Some x /\ In (NtEnd c (pred (asked_on (m_cs (o_px (l_w l))) c)) k (X.t_no x) (fate_of (as_one (o_px (l_w l)) k) (as_one (o_px w') k) c) q) (l_log l')) /\
    (exists N, l_log l' = l_log l ++ N /\ Forall (fun n => match n with NtEnd _ _ _ _ _ (Some (Timed _)) | NtShut _ (ReTimer _) => False | _ => True end) N).
Proof.
  intros C0 Ld R Mi S Lv. pose proof (lined_step _ _ _ _ _ _ S Ld) as Ld'. set (w := l_w l) in *.
  (* all that may be read arrives *)
  assert (exists l1, Star l l1 /\ l_w l1 = w /\ Clean l1 /\ (forall i s, took w' i s <= arrived l1 i (other s)) /\ (forall i s, told l1 i s = told l i s) /\ l_saw l1 = l_saw l /\ (forall c, took w' (Up c) Back <= arrived l (Up c) Front -> arrived l1 (Up c) Front = arrived l (Up c) Front) /\ l_log l1 = l_log l) as (l1 & S1 & W1 & C1 & Rd1 & T1 & Sa1 & Ar1 & Lg1).
  { assert (Go : forall L, (forall i s, took w' i s = took w i s \/ (In (i, other s) L /\ wrote w' i (other s) = wrote w i (other s))) -> 
      exists l1, Star l l1 /\ l_w l1 = w /\ Clean l1 /\ (forall i s, took w' i s <= arrived l1 i (other s)) /\ (forall i s, told l1 i s = told l i s) /\ l_saw l1 = l_saw l /\ (forall c, took w' (Up c) Back <= arrived l (Up c) Front -> arrived l1 (Up c) Front = arrived l (Up c) Front) /\ l_log l1 = l_log l).
    { intros L0 Q. destruct (carry_all (filter (fun p => negb (conn_eqb (fst p) (fst p) && endp_eqb (snd p) Front && match fst p with Up c => took w' (Up c) Back <=? arrived l (Up c) Front | _ => false end)) L0) l C0) as (l1 & S1 & W1 & C1 & A1 & T1 & K1 & Q1 & Q2 & Q3). exists l1. do 3 (split; [assumption|]). split; [|split; [exact T1|split; [exact Q1|split; [|exact Q3]]]].
      - intros i s. destruct (match i, s with Up c, Back => took w' (Up c) Back <=? arrived l (Up c) Front | _, _ => false end) eqn:Le.
        { destruct i as [k|c], s; cbv iota beta in Le; try discriminate Le. cbn [other]. rewrite K1; [apply Nat.leb_le; exact Le|]. intros I. apply filter_In in I as (_ & B). cbn [fst snd endp_eqb] in B. rewrite Le, (proj2 (conn_is (Up c) (Up c)) eq_refl) in B. discriminate B. }
        pose proof (fi_read _ (cl_fit _ C1) i s) as F. rewrite W1 in F. destruct (Nat.eq_dec (took w' i s) (took w i s)) as [->|Nt]; [exact F|]. destruct (Q i s) as [Q0|(I & Wr)]; [contradiction|].
        destruct (told_case l i (other s)) as [T|T].
        + rewrite (A1 i (other s)); [fold w; rewrite <- Wr; apply Ld'| |exact T]. apply filter_In. split; [exact I|]. cbn [fst snd]. destruct i as [k|c]; [now rewrite andb_false_r|]. destruct s; cbn [other endp_eqb]; cbv iota beta in Le; [now rewrite andb_false_r|]. rewrite Le. now rewrite andb_false_r.
        + destruct (cl_told _ C0 _ _ T) as [Tf|(c & -> & Es & Qu & _)].
          * destruct (fi_fin _ (cl_fit _ C1) i (other s)) as (_ & Al); [now rewrite T1|]. rewrite W1 in Al. fold w in Al. rewrite Al, <- Wr. apply Ld'.
          * exfalso. destruct s; [|discriminate Es]. apply Nt. cbn [took quit] in *. destruct S as [j e ev _ _ _ _|j p' S _ _ _|d u o' _ _ _]; try reflexivity. unfold con_o in *. cbn [o_px after m_cs]. fold w in Qu. destruct (nth_error (m_cs (o_px w)) c) as [u|] eqn:U; [|discriminate Qu]. apply negb_true_iff in Qu. destruct (pool_closed _ _ _ _ _ _ S U Qu) as (u' & -> & _ & _ & ->). reflexivity.
      - intros c Le. apply K1. intros I. apply filter_In in I as (_ & B). cbn [fst snd endp_eqb] in B. rewrite (proj2 (Nat.leb_le _ _) Le), (proj2 (conn_is (Up c) (Up c)) eq_refl) in B. discriminate B. }
    destruct S as [j e ev _ _ E O|j p' S _ _ _|c u o' _ _ _].
    - apply (Go [(Dn j, Back)]). intros [k|d] []; try (left; reflexivity). destruct (Nat.eq_dec k j) as [->|N]; [right; split; [left; reflexivity|reflexivity]|left; cbn [took o_ev]; now rewrite O by exact N].
    - apply (Go ((Dn j, Front) :: map (fun c => (Up c, Back)) (seq 0 (len (X.p_cs p'))))). intros [k|d] []; try (left; reflexivity).
      + destruct (Nat.eq_dec k j) as [->|N]; [right; split; [left; reflexivity|reflexivity]|left; cbn [took]; unfold side_o; cbn [o_px]; now rewrite after_off by exact N].
      + destruct (nth_error (X.p_cs p') d) as [u'|] eqn:U'.
        * right. split; [|reflexivity]. right. apply in_map_iff. exists d. split; [reflexivity|]. apply in_seq. assert (d < len (X.p_cs p')) by (apply nth_error_Some; congruence). lia.
        * left. cbn [took]. pose proof (con_step cd1 hostv w j p' d S) as Q. unfold con_o in *. cbn [o_px after m_cs]. rewrite U'. destruct (nth_error (m_cs (o_px w)) d) as [u|]; [|reflexivity]. destruct Q as (? & Q & _). congruence.
    - apply (Go [(Up c, Front)]). intros [k|d] []; try (left; reflexivity). destruct (Nat.eq_dec d c) as [->|N]; [right; split; [left; reflexivity|reflexivity]|left; cbn [took o_or]; now rewrite put_off by exact N]. }
  assert (Old : forall i s, told l1 i s <> None -> told l1 i s = Some Fin \/ exists c, i = Up c /\ s = Back /\ quit w' (Up c) Front = true /\ wrote w' (Up c) Front = wrote w (Up c) Front /\ told l1 i s = Some Cut).
  { intros i s T. destruct (cl_told _ C1 _ _ T) as [Tf|(c & -> & -> & Q & Tc)]; [auto|right]. rewrite W1 in Q. exists c. do 2 (split; [reflexivity|]). split; [exact (quit_stays _ _ _ _ _ _ _ _ S Q)|]. split; [|exact Tc]. destruct (mi_wrote _ _ Mi (Up c) Front) as [X0|X0]; [exact X0|congruence]. }
  (* for a retry, the path has failed; for a body up to the end, the end has come *)
  assert (exists l2, Star l1 l2 /\ l_w l2 = w /\ Fit l2 /\ l_saw l2 = l_saw l1 /\ l_sent l2 = l_sent l1 /\ (forall i s, arrived l1 i s <= arrived l2 i s) /\ (forall c, arrived l2 (Up c) Front = arrived l1 (Up c) Front) /\ l_log l2 = l_log l1 /\
    (forall i s, told l2 i s <> None -> told l2 i s = Some Fin \/ exists c, i = Up c /\ s = Back /\ quit w' (Up c) Front = true /\ wrote w' (Up c) Front = wrote w (Up c) Front /\ told l2 i s = Some Cut) /\
    (forall i s, (told l2 i s = told l1 i s \/ told l2 i s = Some Cut /\ exists c, i = Up c /\ s = Back /\ quit w' (Up c) Front = true) \/ told l2 i s = Some Fin /\ exists k c, i = Up c /\ s = Back /\ Body_ends w w' k c) /\
    (forall k c, Ends w w' k c -> fate_of (as_one (o_px w) k) (as_one (o_px w') k) c = FAgain -> told l2 (Up c) Back = Some Cut) /\
    (forall k c, Body_ends w w' k c -> told l2 (Up c) Back = Some Fin /\ took w (Up c) Front = arrived l2 (Up c) Back)) as (l2 & S2 & W2 & F2 & Sa2 & Se2 & Rd2 & Rf2 & Lg2 & T2 & N2 & Ag2 & Bo2).
  { assert (Rest_ : (forall k c, Ends w w' k c -> fate_of (as_one (o_px w) k) (as_one (o_px w') k) c <> FAgain) -> (forall k c, ~ Body_ends w w' k c) -> exists l2, Star l1 l2 /\ l_w l2 = w /\ Fit l2 /\ l_saw l2 = l_saw l1 /\ l_sent l2 = l_sent l1 /\ (forall i s, arrived l1 i s <= arrived l2 i s) /\ (forall c, arrived l2 (Up c) Front = arrived l1 (Up c) Front) /\ l_log l2 = l_log l1 /\
      (forall i s, told l2 i s <> None -> told l2 i s = Some Fin \/ exists c, i = Up c /\ s = Back /\ quit w' (Up c) Front = true /\ wrote w' (Up c) Front = wrote w (Up c) Front /\ told l2 i s = Some Cut) /\
      (forall i s, (told l2 i s = told l1 i s \/ told l2 i s = Some Cut /\ exists c, i = Up c /\ s = Back /\ quit w' (Up c) Front = true) \/ told l2 i s = Some Fin /\ exists k c, i = Up c /\ s = Back /\ Body_ends w w' k c) /\
      (forall k c, Ends w w' k c -> fate_of (as_one (o_px w) k) (as_one (o_px w') k) c = FAgain -> told l2 (Up c) Back = Some Cut) /\
      (forall k c, Body_ends w w' k c -> told l2 (Up c) Back = Some Fin /\ took w (Up c) Front = arrived l2 (Up c) Back)).
    { intros Na Nb. exists l1. split; [apply star_refl|]. split; [exact W1|]. split; [exact (cl_fit _ C1)|]. do 2 (split; [reflexivity|]). split; [auto|]. do 2 (split; [reflexivity|]). split; [exact Old|]. split; [auto|]. split; [intros k c En F; destruct (Na k c En F)|intros k c B; destruct (Nb k c B)]. }
    destruct (ends_dec _ _ S) as [(k & c & En)|No]; [|apply Rest_; [intros k c En; destruct (No k c En)|intros k c (En & _); destruct (No k c En)]].
    assert (One : forall j d, Ends w w' j d -> j = k /\ d = c) by (intros j d En'; exact (ends_one _ _ _ _ _ _ S En En')).
    destruct (fate_of (as_one (o_px w) k) (as_one (o_px w') k) c) eqn:F;
      try (apply Rest_; [intros j d En'; destruct (One _ _ En') as (-> & ->); congruence|intros j d (En' & F' & _); destruct (One _ _ En') as (-> & ->); congruence]).
    - (* done *) destruct (tx_of w k) as [x|] eqn:E; [|destruct En as (Q & _); rewrite E in Q; discriminate Q].
      assert (Ph : (exists f0 co cl, X.t_ph x = X.TBody c f0 co cl) \/ forall f0 co cl, X.t_ph x <> X.TBody c f0 co cl).
      { destruct (X.t_ph x) as [| |d f0 co cl|] eqn:Ph; try (right; intros; discriminate). destruct (Nat.eq_dec d c) as [->|N]; [left; eauto|right; intros ? ? ? Q; congruence]. }
      destruct Ph as [(f0 & co & cl & Ph)|Ph]; [|apply Rest_; [intros j d En'; destruct (One _ _ En') as (-> & ->); congruence|intros j d (En' & _ & y & f0 & co & cl & Ey & Phy); destruct (One _ _ En') as (-> & ->); apply (Ph f0 co cl); congruence]].
      assert (Be : Body_ends w w' k c) by (split; [exact En|split; [exact F|exists x, f0, co, cl; split; assumption]]). destruct (mi_body _ _ Mi _ _ Be) as (_ & Qb & Qf & Rw).
      assert (Ou : forall j d, Body_ends w w' j d -> d = c) by (intros j d (En' & _); exact (proj2 (One _ _ En'))).
      destruct (told_case l1 (Up c) Back) as [T|T].
      + destruct (fin_clean l1 (Up c) Back C1 ltac:(rewrite W1; exact Qb) T) as (l2 & S2 & W2 & C2 & T2 & A2 & O2 & Sa2 & Se2 & Lg2). rewrite W1 in W2, A2.
        exists l2. split; [exact S2|]. split; [exact W2|]. split; [exact (cl_fit _ C2)|]. do 2 (split; [assumption|]). split.
        { intros i s. destruct (set_dec (Up c) Back i s) as [[= -> ->]|N]; [rewrite A2, <- W1; exact (fi_in _ (cl_fit _ C1) (Up c) Back)|rewrite (proj2 (O2 _ _ N)); lia]. }
        split; [intros d; apply O2; discriminate|]. split; [exact Lg2|]. split; [|split; [|split]].
        * intros i s. destruct (set_dec (Up c) Back i s) as [[= -> ->]|N]; [auto|rewrite (proj1 (O2 _ _ N)); apply Old].
        * intros i s. destruct (set_dec (Up c) Back i s) as [[= -> ->]|N]; [right; split; [exact T2|]; exists k, c; auto|left; left; exact (proj1 (O2 _ _ N))].
        * intros j d En' F'. destruct (One _ _ En') as (-> & ->). congruence.
        * intros j d B. rewrite (Ou _ _ B). split; [exact T2|congruence].
      + destruct (cl_told _ C1 _ _ T) as [Tf|(d & [= <-] & _ & Q & _)]; [|rewrite W1 in Q; congruence]. destruct (fi_fin _ (cl_fit _ C1) _ _ Tf) as (_ & A). rewrite W1 in A.
        exists l1. split; [apply star_refl|]. split; [exact W1|]. split; [exact (cl_fit _ C1)|]. do 2 (split; [reflexivity|]). split; [auto|]. do 2 (split; [reflexivity|]). split; [exact Old|]. split; [auto|]. split; [intros j d En' F'; destruct (One _ _ En') as (-> & ->); congruence|].
        intros j d B. rewrite (Ou _ _ B). split; [exact Tf|congruence].
    - (* again *) destruct (cut_up l1 c (cl_fit _ C1)) as (l2 & S2 & W2 & F2 & Sa2 & Se2 & T2 & O2 & A2 & Lg2).
      { destruct (told_case l1 (Up c) Back) as [T|T]; [auto|]. destruct (cl_told _ C1 _ _ T) as [Tf|(? & _ & _ & _ & Tc)]; auto. }
      destruct (again_who _ _ _ _ _ _ _ _ S En F) as (x & u & _ & _ & U & _ & Ew). assert (Cl : quit w' (Up c) Front = true /\ wrote w' (Up c) Front = wrote w (Up c) Front) by (rewrite Ew; cbn [quit wrote]; unfold con_o in *; cbn [o_px after m_cs X.p_cs]; rewrite (XF.setn_at _ _ _ _ U), U; auto).
      exists l2. split; [exact S2|]. split; [congruence|]. split; [exact F2|]. do 2 (split; [assumption|]). split; [intros i s; rewrite A2; lia|]. split; [intros d; apply A2|]. split; [exact Lg2|]. split; [|split; [|split]].
      + intros i s T. destruct (set_dec (Up c) Back i s) as [[= -> ->]|N]; [|rewrite (O2 _ _ N) in *; exact (Old _ _ T)]. right. exists c. destruct Cl. auto 6.
      + intros i s. left. destruct (set_dec (Up c) Back i s) as [[= -> ->]|N]; [right; split; [exact T2|]; exists c; destruct Cl; auto|left; exact (O2 _ _ N)].
      + intros j d En' _. destruct (One _ _ En') as (-> & ->). exact T2.
      + intros j d (En' & F' & _). destruct (One _ _ En') as (-> & ->). congruence. }
  (* the note *)
  assert (Nsaw : forall k c, Ends w w' k c -> fate_of (as_one (o_px w) k) (as_one (o_px w') k) c = FOwn \/ fate_of (as_one (o_px w) k) (as_one (o_px w') k) c = FAgain -> l_saw l2 k = false).
  { intros k c En Or. rewrite Sa2, Sa1. destruct (l_saw l k) eqn:Sk; [|reflexivity]. destruct (leaving_ends _ _ _ _ S (Lv _ Sk) En) as (A & B). destruct Or; contradiction. }
  assert (exists N, notes l2 w' N /\ Forall (fun n => match n with NtEnd _ _ _ _ _ (Some (Timed _)) | NtShut _ (ReTimer _) => False | _ => True end) N) as (N & No & Nt).
  { destruct (ends_dec _ _ S) as [(k & c & En)|Nn].
    - destruct (ends_who _ _ _ _ _ _ _ _ S En) as (p' & P & Ew & T' & Aa). pose proof (proj1 En) as T. unfold tx_of in T. destruct (q_tx (m_cl (o_px w) k)) as [x|] eqn:E; [|discriminate T].
      set (q := match fate_of (as_one (o_px w) k) (as_one (o_px w') k) c with FAgain => Some (Stopped Cut) | FDone => match X.t_ph x with X.TBody _ _ _ _ => Some (Stopped Fin) | _ => None end | FLeft => None | _ => Some Itself end).
      assert (Uq : match q with Some (Timed _) => False | _ => True end) by (unfold q; destruct (fate_of _ _ _); try exact Logic.I; destruct (X.t_ph x); exact Logic.I).
      refine (ex_intro _ _ (conj (NsEnd l2 w' k c x (fate_of (as_one (o_px w) k) (as_one (o_px w') k) c) q _ _ _ _) _)); [rewrite W2; exact E|rewrite W2; exact En|rewrite W2; reflexivity| |constructor; [cbn; exact Uq|constructor]]. unfold q. clear q Uq.
      destruct (fate_of (as_one (o_px w) k) (as_one (o_px w') k) c) eqn:F; cbn iota.
      + (* done *) destruct (X.t_ph x) as [|d ca|d f0 co cl|d cl] eqn:Ph; cbn in T; rewrite Ph in T; try discriminate T; injection T as ->.
        * exfalso. unfold fate_of in F. rewrite Ew in F. cbn [o_px] in F. rewrite Aa in F. cbn [as_one X.p_tx] in F. rewrite E, Ph in F. destruct (X.p_tx p'); [discriminate F|]. destruct (D.s_shut _); discriminate F.
        * assert (Be : Body_ends w w' k c) by (split; [exact En|split; [exact F|exists x, f0, co, cl; split; [exact E|exact Ph]]]). rewrite (proj1 (mi_body _ _ Mi _ _ Be) _ _ _ _ E Ph) in Ph. destruct (Bo2 _ _ Be) as (Tf & Rf). eapply WhEof; [exact Ph|]. split; [exact Tf|rewrite W2; exact Rf].
        * eapply WhDone. exact Ph.
      + (* cut *) destruct (X.t_ph x) as [|d ca|d f0 co cl|d cl] eqn:Ph; cbn in T; rewrite Ph in T; try discriminate T; injection T as ->; try (exfalso; unfold fate_of in F; cbn [as_one X.p_tx] in F; rewrite E, Ph in F; repeat match type of F with context [match ?e with _ => _ end] => destruct e end; discriminate F).
        eapply WhCut; [exact Ph|exact I|discriminate].
      + (* own answer *) destruct (X.t_ph x) as [|d ca|d f0 co cl|d cl] eqn:Ph; cbn in T; rewrite Ph in T; try discriminate T; injection T as ->.
        * eapply WhOwn; [exact Ph|exact I|exact (Nsaw _ _ En (or_introl F))|reflexivity].
        * exfalso. unfold fate_of in F. cbn [as_one X.p_tx X.p_n] in F. rewrite E, Ph in F. destruct (D.s_shut _); [discriminate F|]. destruct (last_ended _ _); discriminate F.
        * exfalso. unfold fate_of in F. cbn [as_one X.p_tx] in F. rewrite E, Ph in F. discriminate F.
      + (* again *) destruct (again_who _ _ _ _ _ _ _ _ S En F) as (x0 & u & E0 & Ph & _ & (m & Me & Or) & _). unfold tx_of in E0. assert (x0 = x) as -> by congruence. eapply (WhAgain _ _ _ _ true _ m); [exact Ph|exact (Ag2 _ _ En F)|exact (Nsaw _ _ En (or_intror F))|rewrite W2; exact Me|]. apply decide_is. split; [reflexivity|]. split; [eauto|]. destruct Or as [Z|Or]; [left|auto].
        rewrite Se2. destruct (l_sent l1 k) eqn:Se; [|reflexivity]. pose proof (cl_sent _ C1 k x) as Q. rewrite W1 in Q. specialize (Q E ltac:(cbn; rewrite Ph; discriminate) Se). lia.
      + apply WhLeft.
    - destruct (shuts_dec _ _ S) as [(i & Si)|Ns]; [exists [NtShut i ReOther]; split; [apply NsShut; rewrite ?W2; auto; exact I|repeat constructor]|exists []; split; [apply NsNone; rewrite W2; auto|constructor]]. }
  assert (St : Lstep l2 (LW w' (l_dir l2) (l_cut l2) (sent_next l2 w') (l_saw l2) (l_log l2 ++ N))).
  { apply LsDo; [rewrite W2; exact S| |exact No]. apply lawful_mild; rewrite ?W2; auto.
    - exact (mi_seen _ _ Mi).
    - exact (mi_gone _ _ Mi).
    - exact (mi_wrote _ _ Mi).
    - intros i s. exact (Nat.le_trans _ _ _ (Rd1 i s) (Rd2 _ _)).
    - intros i s T. destruct (T2 _ _ T) as [Tf|(c & A & B & _ & Wr & _)]; [auto|right; eauto].
    - intros k. rewrite Sa2, Sa1. apply Lv. }
  eexists. split; [exact (star_app _ _ _ _ (star_app _ _ _ _ S1 S2) (star_one _ _ _ St))|]. split; [reflexivity|]. split; [|cbn [l_saw l_log]; split; [congruence|split; [intros i s; rewrite <- T1; apply N2|split; [intros c Le; change (arrived l2 (Up c) Front = arrived l (Up c) Front); rewrite Rf2; exact (Ar1 c Le)|split; [|split]]]]].
  2: { apply (more_trans _ (l_log l2)); [rewrite Lg2, Lg1; apply more_refl|apply more_app]. }
  2: { intros k c En. destruct No as [Nn _|k1 c1 x f q T1' En1 -> _|i r Nn _ _]; rewrite W2 in *; [destruct (Nn _ _ En)| |destruct (Nn _ _ En)]. destruct (ends_one _ _ _ _ _ _ S En En1) as (-> & ->). exists x, q. split; [exact T1'|]. apply in_or_app. right. left. reflexivity. }
  2: { exists N. split; [now rewrite Lg2, Lg1|exact Nt]. }
  split; cbn [l_w l_saw l_sent].
  - exact (fit_step _ _ _ _ _ _ St F2).
  - intros i s T. destruct (T2 i s T) as [Tf|(c & A & B & Q & _ & Tc)]; [auto|right; exists c; auto].
  - intros k x' E' T' Sn. unfold sent_next in Sn. rewrite W2 in Sn. destruct (X.tx_on (tx_of w k)) as [c|] eqn:T; [|discriminate Sn]. destruct (X.tx_on (tx_of w' k)) as [c'|]; [|discriminate Sn]. destruct (tx_of w k) as [x|] eqn:E; [|discriminate T].
    assert (Old0 : l_sent l2 k = true -> 0 < X.t_put x) by (rewrite Se2; intros Q; apply (cl_sent _ C1 k x); [rewrite W1; exact E|congruence|exact Q]).
    assert (Same_ : tx_of w' k = tx_of w k -> wrote w' (Up c) Front = wrote w (Up c) Front -> 0 < X.t_put x').
    { intros Q1 Q2. rewrite Q2, Nat.ltb_irrefl, orb_false_r in Sn. rewrite Q1, E in E'. injection E' as <-. auto. }
    destruct S as [j e ev _ _ _ _|j p' P Al _ _|d u o' _ _ _]; try (apply Same_; reflexivity). unfold tx_of in E, E'. cbn [o_px] in E'.
    destruct (Nat.eq_dec k j) as [->|Nj].
    + rewrite after_at in E'. cbn [q_tx] in E'. cbn [wrote] in Sn. unfold con_o in Sn. cbn [o_px after m_cs] in Sn. destruct (nth_error (m_cs (o_px w)) c) as [u|] eqn:U.
      * pose proof (con_step cd1 hostv w j p' c P) as Q. unfold con_o in Q. rewrite U in Q. destruct Q as (u' & U' & _). rewrite U' in Sn. apply orb_true_iff in Sn as [Sn|Sn].
        -- destruct (put_kept _ _ _ _ _ _ _ P E E' T T') as [Q|(v & v' & V & V' & Lw)]; [rewrite Q; auto|exact (wire_put _ _ _ _ _ _ _ _ _ P E E' T V V' Lw)].
        -- apply Nat.ltb_lt in Sn. exact (wire_put _ _ _ _ _ _ _ _ _ P E E' T U U' Sn).
      * exfalso. exact (held_open_none (o_px w) j c R ltac:(rewrite E; exact T) U).
    + apply Same_; [unfold tx_of; cbn [o_px]; now rewrite after_off by exact Nj|]. destruct (Al k c Nj) as (Q & _); [rewrite E; exact T|]. cbn [wrote]. unfold con_o. cbn [o_px after m_cs]. now rewrite Q.
Qed.
Theorem lift_step l w' : Clean l -> Lined (l_w l) -> brun cd1 (zs hostv) (o_px (l_w l)) -> Calm (l_w l) -> Calm w' -> Step (l_w l) w' -> (forall k, l_saw l k = true -> Leaving (l_w l) w' k) ->
  exists l', Star l l' /\ l_w l' = w' /\ Clean l' /\ l_saw l' = l_saw l /\ (forall i s, told l' i s = told l i s \/ told l' i s = Some Cut /\ exists c, i = Up c /\ s = Back /\ quit w' (Up c) Front = true) /\ (forall c, took w' (Up c) Back <= arrived l (Up c) Front -> arrived l' (Up c) Front = arrived l (Up c) Front) /\ More (l_log l) (l_log l') /\ (forall k c, Ends (l_w l) w' k c -> exists x q, tx_of (l_w l) k = Some x /\ In (NtEnd c (pred (asked_on (m_cs (o_px (l_w l))) c)) k (X.t_no x) (fate_of (as_one (o_px (l_w l)) k) (as_one (o_px w') k) c) q) (l_log l')).
Proof.
  intros C Ld R Ca Ca' S Lv. destruct (mild_step l w' C Ld R (calm_mild _ _ R Ca Ca' S) S Lv) as (l' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _). exists l'. do 4 (split; [assumption|]). split; [|auto].
  intros i s. destruct (A5 i s) as [Q|(_ & k & c & _ & _ & B)]; [exact Q|destruct (calm_body _ _ _ _ R Ca' S B)].
Qed.
Theorem lift h M : Hist_o h M -> Calm (h M) -> exists g N f, Lhist g N /\ f M = N /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\ forall n, n <= M -> l_w (g (f n)) = h n /\ Clean (g (f n)) /\ (forall k, l_saw (g (f n)) k = false) /\ forall i s, told (g (f n)) i s <> Some Fin.
Proof.
  intros H C. pose proof (calm_back _ _ H C) as Ca. set (l0 := LW (h 0) (fun _ _ => Dir 0 false None) (fun _ => false) (fun _ => false) (fun _ => false) []).
  assert (I0 : lstart l0) by (split; auto; exact (Hist.hi_start _ _ _ _ H)).
  destruct (follow Lstep (fun w l => l_w l = w /\ Clean l /\ (forall k, l_saw l k = false) /\ forall i s, told l i s <> Some Fin) h M l0) as (g & N & f & G0 & G & Fm & Mo & A).
  - split; [reflexivity|]. split; [split; [exact (fit_start _ I0)|intros i s T; contradiction T; reflexivity|discriminate]|split; [reflexivity|discriminate]].
  - intros n l L (E & Cl & Sa & Nf). destruct (lift_step l (h (S n)) Cl) as (l' & St & E' & Cl' & Sa' & Tl & _); rewrite ?E.
    + exact (took_wrote _ _ _ _ _ _ n H ltac:(lia)).
    + exact (pool_run _ _ n H ltac:(lia)).
    + exact (Ca n ltac:(lia)).
    + exact (Ca (S n) ltac:(lia)).
    + exact (Hist.hi_step _ _ _ _ H n L).
    + intros k Sk. rewrite Sa in Sk. discriminate Sk.
    + exists l'. split; [exact St|]. split; [exact E'|]. split; [exact Cl'|]. split; [intros k; now rewrite Sa'|]. intros i s. destruct (Tl i s) as [->|(-> & _)]; [apply Nf|discriminate].
  - exists g, N, f. split; [split; [rewrite G0; exact I0|exact G]|]. auto.
Qed.
(** All of it at once: the last state, with what is beside it. *)
Corollary lift_end h M : Hist_o h M -> Calm (h M) -> exists g N, Lhist g N /\ l_w (g N) = h M /\ Clean (g N) /\ (forall k, l_saw (g N) k = false) /\ forall i s, told (g N) i s <> Some Fin.
Proof. intros H C. destruct (lift h M H C) as (g & N & f & G & <- & _ & A). exists g, (f M). split; [exact G|]. exact (A M (le_n M)). Qed.

(** ** Going on from a state *)
Definition Reach (l : lworld) : Prop := exists g N, Lhist g N /\ g N = l.
Lemma reach_star l l' : Reach l -> Star l l' -> Reach l'.
Proof. intros (g & N & [I G] & <-) S. destruct (star_on _ _ _ _ G S) as (g' & N' & L & A & G' & E). exists g', N'. split; [split; [rewrite A by lia; exact I|exact G']|exact E]. Qed.
Lemma reach_one l l' : Reach l -> Lstep l l' -> Reach l'. Proof. intros R S. exact (reach_star _ _ R (star_one _ _ _ S)). Qed.
Lemma reach_base l : Reach l -> exists h M, Hist_o h M /\ h M = l_w l.
Proof. intros (g & N & G & <-). destruct (lay_under _ _ _ _ _ _ G) as (h & M & f & H & <- & _ & A). exists h, (f N). split; [exact H|exact (A N (le_n N))]. Qed.
Lemma reach_fit l : Reach l -> Fit l. Proof. intros (g & N & G & <-). exact (fit_all _ _ _ _ _ _ N G (le_n N)). Qed.
Lemma reach_runs l : Reach l -> Lined (l_w l) /\ brun cd1 (zs hostv) (o_px (l_w l)).
Proof. intros R. destruct (reach_base _ R) as (h & M & H & <-). split; [exact (took_wrote _ _ _ _ _ _ M H (le_n M))|exact (pool_run _ _ M H (le_n M))]. Qed.
Theorem go_one l w' : Reach l -> Clean l -> Calm (l_w l) -> Calm w' -> Step (l_w l) w' -> (forall k, l_saw l k = true -> Leaving (l_w l) w' k) ->
  exists l', Reach l' /\ Star l l' /\ l_w l' = w' /\ Clean l' /\ l_saw l' = l_saw l /\ (forall i s, told l' i s = told l i s \/ told l' i s = Some Cut /\ exists c, i = Up c /\ s = Back /\ quit w' (Up c) Front = true) /\ (o_or w' = o_or (l_w l) -> forall c, arrived l' (Up c) Front = arrived l (Up c) Front) /\ More (l_log l) (l_log l') /\ (forall k c, Ends (l_w l) w' k c -> exists x q, tx_of (l_w l) k = Some x /\ In (NtEnd c (pred (asked_on (m_cs (o_px (l_w l))) c)) k (X.t_no x) (fate_of (as_one (o_px (l_w l)) k) (as_one (o_px w') k) c) q) (l_log l')).
Proof.
  intros R C Ca Ca' S Lv. destruct (reach_runs _ R) as (Ld & Br). destruct (lift_step l w' C Ld Br Ca Ca' S Lv) as (l' & St & A1 & A2 & A3 & A4 & A5 & A6). exists l'. split; [exact (reach_star _ _ R St)|]. split; [exact St|]. do 4 (split; [assumption|]). split; [|exact A6].
  intros Eo c. apply A5. cbn [took]. rewrite Eo. exact (fi_read _ (cl_fit _ C) (Up c) Back).
Qed.
(** The end of an open direction arrives, behind all octets; or some octets. *)
Lemma fin_in l i s : Reach l -> Clean l -> quit (l_w l) i s = true -> told l i s = None -> exists l', Reach l' /\ Star l l' /\ l_w l' = l_w l /\ Clean l' /\ told l' i s = Some Fin /\ (forall j t, (j, t) <> (i, s) -> told l' j t = told l j t /\ arrived l' j t = arrived l j t) /\ l_saw l' = l_saw l /\ l_sent l' = l_sent l /\ l_log l' = l_log l.
Proof.
  intros R C Q T. destruct (fin_clean l i s C Q T) as (l' & S & A1 & A2 & A3 & _ & A4). exists l'. split; [exact (reach_star _ _ R S)|]. auto.
Qed.
Lemma some_in l i s n : Reach l -> Clean l -> told l i s = None -> arrived l i s < n -> n <= wrote (l_w l) i s -> exists l', Reach l' /\ Lstep l l' /\ l_w l' = l_w l /\ Clean l' /\ arrived l' i s = n /\ (forall j t, told l' j t = told l j t) /\ l_saw l' = l_saw l /\ l_log l' = l_log l.
Proof.
  intros R C T A B. pose proof (LsLine rd cd1 cd2 hostv l i s _ (TvOctets _ _ _ n T A B)) as S. eexists. split; [exact (reach_one _ _ R S)|]. split; [exact S|]. cbn [l_w l_saw l_log]. split; [reflexivity|].
  assert (Q : forall j t, told (LW (l_w l) (set_dir i s (Dir n (d_rst (l_dir l i s)) None) (l_dir l)) (l_cut l) (l_sent l) (l_saw l) (l_log l)) j t = told l j t) by (intros j t; unfold told; cbn [l_dir]; destruct (set_dec i s j t) as [[= -> ->]|N]; [rewrite set_at; symmetry; exact T|now rewrite set_off by exact N]).
  split; [|split; [unfold arrived; cbn [l_dir]; now rewrite set_at|auto]]. split; cbn [l_w l_sent]; [exact (fit_step _ _ _ _ _ _ S (cl_fit _ C))|intros j t; rewrite Q; apply (cl_told _ C)|exact (cl_sent _ C)].
Qed.
(** Steps of clients and origins: nginx does nothing meanwhile. *)
Theorem go_asides l w' : star (fun w w' => Step w w' /\ o_px w' = o_px w) (l_w l) w' -> Reach l -> Clean l -> Calm w' ->
  exists l', Reach l' /\ Star l l' /\ l_w l' = w' /\ Clean l' /\ l_saw l' = l_saw l /\ (forall i s, told l' i s = told l i s \/ told l' i s = Some Cut /\ exists c, i = Up c /\ s = Back /\ quit w' (Up c) Front = true) /\ More (l_log l) (l_log l').
Proof.
  intros S R C. induction S as [|b d (S & E) S0 IH]; intros Ca; [exists l; split; [exact R|]; split; [apply star_refl|]; repeat (split; [solve [reflexivity|exact C|auto]|]); apply more_refl|].
  assert (Rb : brun cd1 (zs hostv) (o_px b)).
  { destruct (reach_base _ R) as (h & M & H & Eh). assert (Sb : star Step (h M) b) by (rewrite Eh; clear - S0; induction S0 as [|x y (A & _) _ IH]; [apply star_refl|exact (star_app _ _ _ _ IH (star_one _ _ _ A))]). destruct (hist_on_o _ _ _ _ _ _ _ H Sb) as (h' & M' & H' & _ & _ & <-). exact (pool_run _ _ M' H' (le_n M')). }
  pose proof (calm_step _ _ Rb S Ca) as Cb. destruct (IH Cb) as (l1 & R1 & S1 & W1 & C1 & Sa1 & T1 & Lg1). subst b.
  destruct (go_one l1 d R1 C1 Cb Ca S) as (l2 & R2 & S2 & W2 & C2 & Sa2 & T2 & _ & Lg2 & _).
  { intros k _. unfold Leaving, tx_of, side_o, wrote, con_o. rewrite E. auto. }
  exists l2. split; [exact R2|]. split; [exact (star_app _ _ _ _ S1 S2)|]. split; [exact W2|]. split; [exact C2|]. split; [congruence|]. split; [|exact (more_trans _ _ _ Lg1 Lg2)]. intros i s. destruct (T2 i s) as [->|Q]; [|right; exact Q]. destruct (T1 i s) as [->|(Q1 & c & -> & -> & Q2)]; [left; reflexivity|right; split; [exact Q1|]; exists c; do 2 (split; [reflexivity|])]. cbn [quit] in *. unfold con_o in *. now rewrite E.
Qed.
End WORLD.
