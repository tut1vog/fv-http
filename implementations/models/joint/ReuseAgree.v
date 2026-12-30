(** * DELTA25, DELTA26: when a connection is used again, the exchange before is settled

    The executions of [RespAgree], with any number of exchanges on the one
    connection to the origin.

    [NgxProxy.PReuse] takes a connection if it is open and holds no unread
    octet; [NgxProxy.PKeep] leaves it open if the request was written whole and
    no octet is unread.  This is the C code
    (ngx_http_upstream_free_keepalive_peer, ngx_http_upstream_get_keepalive_peer;
    docs/delta-ii-b.md).  Neither knows of the origin: octets that were not yet
    there would not be seen.  That there are none is proved here.

    - [reuse_idle]: a new request comes on a connection that was used before
      only if nothing runs on it and it is open;
    - [idle_quiet]: on such a connection the origin has given exactly one
      response for each request, has written all of them, all octets have
      arrived and all were read: nothing is on the way and nothing is over;
    - [done_clean]: when the proxy is done with a response, nothing is behind
      it on the connection;
    - [reuse_settled]: whenever request [m] is on the connection, each request
      [i < m] before it is [Settled], and the two are [Separated];
    - [settled_stays]: what is settled does not change;
    - [stages]: given, written, arrived, read, as four places on the
      connection, in this order;
    - [response_conserved]: each response of the origin is taken whole, is
      being taken, or was abandoned with its connection;
    - [origin_conserved]: each request that the origin read whole is completed,
      active or abandoned, as on the client side of the proxy;
    - [Domain], [domain_front]: the executions of which all this is said, as
      one condition, and it holds of each earlier state too.

    What is *not* so: the origin may not have read a settled request to its
    end.  It may answer before that.  See [Settled], and [RoleEnds] for the
    ends of a request at each role.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvNgxBridge Require ReqLineStep.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require RoleRun RespHead.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module XL := DMNgxProxy.NgxProxyLife.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.

(** What the origin wrote on the connection and what the proxy did, for
    exchange [i].  The request: written whole.  The response: given for this
    request, written, arrived and read from its first octet to its last. *)
Record Settled (p : X.pst) (s : D.st) (i : nat) : Prop := mkSettled {
  se_sent : exists a, nth_error (asked p) i = Some a /\ X.a_beg a + length (X.a_text a) <= length (X.up_gives p);
  se_read : exists r e u cs, X.p_cs p = u :: cs /\ nth_error (X.u_rd u) i = Some r /\ nth_error (D.s_resp s) i = Some e /\ X.r_fin r = true /\ X.r_for r = i /\ D.e_no e = i /\ D.e_final e = true /\ D.e_upto e = D.Whole /\
    X.r_beg r = upto (D.s_resp s) i /\ X.r_end r = Some (upto (D.s_resp s) (S i)) /\ upto (D.s_resp s) (S i) <= X.u_used u /\ upto (D.s_resp s) (S i) <= length (D.s_wire s) }.
(** Exchange [m] has its own octets, after those of [i], in both directions. *)
Record Separated (p : X.pst) (s : D.st) (i m : nat) : Prop := mkSeparated {
  sp_req : forall a b, nth_error (asked p) i = Some a -> nth_error (asked p) m = Some b -> X.a_beg a + length (X.a_text a) <= X.a_beg b;
  sp_resp : forall r r' b, nth_error (answered p) i = Some r -> nth_error (answered p) m = Some r' -> X.r_end r = Some b -> b <= X.r_beg r';
  sp_gave : forall r e, nth_error (answered p) i = Some r -> nth_error (D.s_resp s) m = Some e -> D.e_no e <> i /\ exists b, X.r_end r = Some b /\ b <= upto (D.s_resp s) m }.

Lemma upto_le E i m : i <= m -> upto E i <= upto E m.
Proof. intros L. unfold upto. replace m with (i + (m - i)) by lia. rewrite <- (firstn_skipn i (firstn (i + (m - i)) E)), NgxFacts.texts_app, length_app, firstn_firstn, Nat.min_l by lia. lia. Qed.
Lemma whole_front l i m : i <= m -> length (XF.whole_of (firstn i l)) <= length (XF.whole_of (firstn m l)).
Proof. intros L. replace m with (i + (m - i)) by lia. rewrite <- (firstn_skipn i (firstn (i + (m - i)) l)), XF.whole_app, length_app, firstn_firstn, Nat.min_l by lia. lia. Qed.
Lemma asked_at p i a : nth_error (asked p) i = Some a -> exists u cs, X.p_cs p = u :: cs /\ nth_error (X.p_cs p) 0 = Some u /\ nth_error (X.u_att u) i = Some a.
Proof. unfold asked. destruct (X.p_cs p) as [|u cs]; [destruct i; discriminate|]. intros E. exists u, cs. auto. Qed.
Lemma whole_next l i a : nth_error l i = Some a -> length (XF.whole_of (firstn (S i) l)) = length (XF.whole_of (firstn i l)) + length (X.a_text a).
Proof. intros E. rewrite (NgxFacts.firstn_snoc _ _ _ E), XF.whole_app, length_app. unfold XF.whole_of at 2. cbn. rewrite app_nil_r. reflexivity. Qed.

(** The origin has the same client side: each request that it read whole is
    answered, at work, or left behind by its connection. *)
Lemma origin_turns cd s : O.origin_run cd s -> XL.Turns s.
Proof. induction 1 as [|s s' _ IH S]; [exact XL.turns0|]. apply (XL.turns_moves cd s s'); [|exact IH]. destruct S as [S|h b m r S _ _ _]; [exact (XL.MSide _ _ _ S)|exact (XL.MAnswer _ _ _ _ _ _ S)]. Qed.
Theorem origin_conserved cd s i : O.origin_run cd s -> i < length (D.s_lives s) -> XL.one_of (XL.Completed s i) (XL.Active s i) (XL.Abandoned s i).
Proof. intros R. exact (XL.client_conserved _ _ (origin_turns _ _ R)). Qed.

(** ** In one state *)
Section LINK.
Variable hostv : bytes.
Theorem linked_stages p s u cs : Linked hostv p s -> X.p_cs p = u :: cs -> X.u_used u <= length (X.u_got u) /\ length (X.u_got u) <= length (D.s_wire s) /\ length (D.s_wire s) <= length (texts (D.s_resp s)) /\
  octz (texts (D.s_resp s)) = X.u_got u ++ skipn (length (X.u_got u)) (octz (texts (D.s_resp s))).
Proof.
  intros [_ Rd Fd C T _ _ _] Ec. unfold Reading, X.up_covers, Fed in *. rewrite Ec in *. destruct Rd as [_ _ U]. destruct C as ((z & Ez) & _). destruct Fd as ((y & Ey) & _).
  split; [exact U|]. split; [apply (f_equal (@length Z)) in Ez; rewrite RH.octz_len, length_app in Ez; lia|]. split; [rewrite T, length_app; lia|]. rewrite Ey. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.
Theorem linked_idle p s u cs : Linked hostv p s -> X.p_cs p = u :: cs -> X.u_open u = true -> X.tx_on (X.p_tx p) <> Some 0 ->
  length (X.u_rd u) = length (X.u_att u) /\ length (D.s_resp s) = length (X.u_att u) /\ X.u_wire u = XF.whole_of (X.u_att u) /\
  D.s_wire s = texts (D.s_resp s) /\ X.u_got u = octz (D.s_wire s) /\ X.u_used u = length (X.u_got u) /\ X.there u = [].
Proof.
  intros Do Ec Op Nt. pose proof (linked_stages _ _ _ _ Do Ec) as (T1 & T2 & T3 & T4). destruct Do as [G Rd _ _ T Iv Ru _].
  destruct (XL.idle_state _ _ 0 u Iv Ru ltac:(rewrite Ec; reflexivity) Op Nt) as (W & _). unfold Reading in Rd. rewrite Ec in Rd. destruct Rd as [A P U]. apply (place_was _ _ _ Nt) in P. destruct (P Op) as (P1 & P2).
  pose proof (rds_few _ _ A) as Le. set (E := D.s_resp s) in *. assert (Ge : length E <= length (X.u_att u)).
  { destruct (Nat.le_gt_cases (length E) (length (X.u_att u))) as [L|L]; [exact L|]. destruct (nth_error E (length (X.u_att u))) as [e|] eqn:Q; [|apply nth_error_None in Q; lia]. destruct (G _ _ Q) as (_ & _ & _ & a & _ & _ & Ea & _). unfold asked in Ea. rewrite Ec in Ea.
    assert (length (X.u_att u) < length (X.u_att u)) by (apply nth_error_Some; congruence). lia. }
  assert (Le' : length (X.u_rd u) = length E) by lia. assert (Uq : X.u_used u = length (texts E)) by (rewrite P2, Le'; unfold upto; rewrite firstn_all; reflexivity).
  fold E in T.
  assert (Ws : D.s_wire s = texts E). { rewrite T in *. rewrite length_app in *. destruct (NgxFacts.waits s); [rewrite app_nil_r; reflexivity|cbn [length] in *; lia]. }
  assert (Gt : X.u_got u = octz (texts E)). { rewrite T4 at 1. rewrite skipn_all2 by (rewrite RH.octz_len; lia). rewrite app_nil_r. reflexivity. }
  split; [lia|]. split; [lia|]. split; [exact W|]. split; [exact Ws|]. split; [congruence|]. split; [lia|]. unfold X.there. apply skipn_all2. lia.
Qed.
Theorem linked_done p s u cs x cl : Linked hostv p s -> X.p_cs p = u :: cs -> X.p_tx p = Some x -> X.t_ph x = X.TDone 0 cl -> X.there u = [].
Proof.
  intros Do Ec Et Ph. pose proof (linked_stages _ _ _ _ Do Ec) as (T1 & T2 & T3 & _). destruct Do as [G Rd _ _ _ _ _ _]. unfold Reading in Rd. rewrite Ec in Rd. destruct Rd as [_ P _].
  unfold Place in P. rewrite Et in P. cbn [X.tx_on] in P. rewrite Ph in P. destruct P as (P1 & P2). set (E := D.s_resp s) in *. assert (Ge : length E <= length (X.u_att u)).
  { destruct (Nat.le_gt_cases (length E) (length (X.u_att u))) as [L|L]; [exact L|]. destruct (nth_error E (length (X.u_att u))) as [e|] eqn:Q; [|apply nth_error_None in Q; lia]. destruct (G _ _ Q) as (_ & _ & _ & a & _ & _ & Ea & _). unfold asked in Ea. rewrite Ec in Ea.
    assert (length (X.u_att u) < length (X.u_att u)) by (apply nth_error_Some; congruence). lia. }
  unfold X.there. apply skipn_all2. rewrite P2. unfold upto. rewrite firstn_all2 by lia. lia.
Qed.
Lemma linked_settled p s u cs i r a : Linked hostv p s -> X.p_cs p = u :: cs -> nth_error (X.u_att u) i = Some a -> X.a_beg a + length (X.a_text a) <= length (X.u_wire u) -> nth_error (X.u_rd u) i = Some r -> X.r_end r <> None -> Settled p s i.
Proof.
  intros Lk Ec Ea Wr Er En. destruct (linked_response _ _ _ Lk) as (_ & Ag). unfold answered in Ag. rewrite Ec in Ag. destruct (Ag i r Er) as (e & Ee & [S1 (S2 & S3) (S4 & S5) S6 (_ & _ & Wh & _)]).
  split; [exists a; unfold asked, X.up_gives; rewrite Ec; auto|]. destruct (X.r_end r) as [b|] eqn:Eb; [|congruence]. destruct (S6 b eq_refl) as (Q & Lw).
  pose proof (lk_used _ _ _ Lk 0 u ltac:(rewrite Ec; reflexivity) i r b Er Eb) as Us. exists r, e, u, cs. subst b. auto 15.
Qed.
Theorem linked_reuse p s i m : Linked hostv p s -> i < m -> m < length (asked p) -> Settled p s i /\ Separated p s i m.
Proof.
  intros Lk L Lm. pose proof (lk_inv _ _ _ Lk) as Iv. destruct (nth_error (asked p) i) as [a|] eqn:Ea; [|apply nth_error_None in Ea; lia].
  destruct (asked_at _ _ _ Ea) as (u & cs & Ec & E0 & Ea'). assert (Eq : asked p = X.u_att u) by (unfold asked; rewrite Ec; reflexivity). rewrite Eq in Lm.
  assert (Bg : forall n x, nth_error (X.u_att u) n = Some x -> X.a_beg x = length (XF.whole_of (firstn n (X.u_att u)))) by (intros n x En; exact (proj2 (proj2 (XF.iv_conn _ _ Iv _ _ E0) _ _ En))).
  pose proof (lk_gave _ _ _ Lk) as G. pose proof (lk_read _ _ _ Lk) as Rd. unfold Reading in Rd. rewrite Ec in Rd. destruct Rd as [A _ _].
  (* the response of [i] was read whole, or [m] would not be here *)
  assert (An : exists r, nth_error (X.u_rd u) i = Some r /\ X.r_end r <> None).
  { destruct (proj2 (XL.attempt_state _ 0 u i (lk_runs _ _ _ Lk) E0 ltac:(lia)) ltac:(lia)) as (r & I & _ & Fo & En). apply In_nth_error in I as (n & I). destruct (A _ _ I) as (_ & _ & _ & F & _). exists r. split; [congruence|exact En]. }
  destruct An as (r & Er & En). assert (Wr : X.a_beg a + length (X.a_text a) <= length (X.u_wire u)).
  { destruct (proj1 (XF.iv_conn _ _ Iv _ _ E0)) as (l & x & k & (Ex1 & _ & Ew) & _). rewrite (Bg _ _ Ea'), <- (whole_next _ _ _ Ea'). rewrite Ew, length_app. assert (S i <= length l) by (rewrite Ex1, length_app in Lm; cbn in Lm; lia).
    rewrite Ex1, firstn_app. replace (S i - length l) with 0 by lia. rewrite firstn_O, app_nil_r. pose proof (whole_front l (S i) (length l) H) as Q. rewrite firstn_all in Q. lia. }
  split; [exact (linked_settled _ _ _ _ _ _ _ Lk Ec Ea' Wr Er En)|]. split.
  - intros a0 b Ha Hb. rewrite Eq in Ha, Hb. rewrite (Bg _ _ Ha), (Bg _ _ Hb), <- (whole_next _ _ _ Ha). apply whole_front. lia.
  - unfold answered. rewrite Ec. intros r1 r2 b H1 H2 Eb. destruct (A _ _ H1) as (_ & _ & _ & _ & A1). destruct (A _ _ H2) as (_ & A2 & _). rewrite (A1 _ Eb), A2. apply upto_le. lia.
  - unfold answered. rewrite Ec. intros r1 e H1 H2. destruct (G _ _ H2) as (-> & _). split; [lia|]. assert (r1 = r) as -> by congruence. destruct (A _ _ H1) as (_ & _ & _ & _ & A1). destruct (X.r_end r) as [b|]; [|congruence]. exists b. split; [reflexivity|]. rewrite (A1 _ eq_refl). apply upto_le. lia.
Qed.
(** Nothing runs on it: each exchange is settled. *)
Theorem linked_quiet p s u cs : Linked hostv p s -> X.p_cs p = u :: cs -> X.u_open u = true -> X.tx_on (X.p_tx p) <> Some 0 -> forall i, i < length (asked p) -> Settled p s i.
Proof.
  intros Lk Ec Op Nt. destruct (linked_idle _ _ _ _ Lk Ec Op Nt) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
  assert (Eq : asked p = X.u_att u) by (unfold asked; rewrite Ec; reflexivity). rewrite Eq. intros i L.
  assert (E0 : nth_error (X.p_cs p) 0 = Some u) by (rewrite Ec; reflexivity). pose proof (lk_inv _ _ _ Lk) as Iv. destruct (nth_error (X.u_att u) i) as [a|] eqn:Ea; [|apply nth_error_None in Ea; lia]. destruct (nth_error (X.u_rd u) i) as [r|] eqn:Er; [|apply nth_error_None in Er; lia].
  refine (linked_settled _ _ _ _ _ _ _ Lk Ec Ea _ Er _).
  - rewrite (proj2 (proj2 (XF.iv_conn _ _ Iv _ _ E0) _ _ Ea)), <- (whole_next _ _ _ Ea), Q3. pose proof (whole_front (X.u_att u) (Datatypes.S i) (length (X.u_att u)) ltac:(lia)) as Q. rewrite firstn_all in Q. exact Q.
  - destruct (XL.idle_state _ _ 0 u Iv (lk_runs _ _ _ Lk) E0 Op Nt) as (_ & _ & _ & En). exact (En _ (nth_error_In _ _ Er)).
Qed.
Theorem settled_onward p s p' s' i : More (D.s_resp s) (D.s_resp s') -> More (D.s_wire s) (D.s_wire s') -> XF.COn (X.p_cs p) (X.p_cs p') -> (forall k u, nth_error (X.p_cs p) k = Some u -> exists u', nth_error (X.p_cs p') k = Some u' /\ X.u_used u <= X.u_used u') ->
  Settled p s i -> Settled p' s' i.
Proof.
  intros (x & Mr) (y & Mw) C Gr [(a & Ea & Wa) (r & e & u & cs & Ec & Er & Ee & F & Fo & No & Fi & Wh & Bg & En & Us & Wr)].
  assert (Le : Datatypes.S i <= length (D.s_resp s)) by (apply (proj1 (nth_error_Some _ i)); congruence). rewrite <- !(upto_more _ x) in * by lia. rewrite <- Mr in *.
  assert (Ee' : nth_error (D.s_resp s') i = Some e) by (rewrite Mr; exact (more_nth _ _ _ _ (more_app _ _) Ee)). assert (Wr' : upto (D.s_resp s') (Datatypes.S i) <= length (D.s_wire s')) by (rewrite Mw, length_app; lia).
  destruct (C 0 u ltac:(rewrite Ec; reflexivity)) as (u' & E' & [_ (z & Uw) (w & Ua) _ Ur]). destruct (Gr 0 u ltac:(rewrite Ec; reflexivity)) as (u1 & E1 & Mono). rewrite E' in E1. injection E1 as <-.
  destruct (Ur _ _ Er) as (r' & Er' & R1 & R2 & R3 & R4). destruct (X.p_cs p') as [|u0 cs'] eqn:Ec'; [discriminate E'|]. injection E' as ->. unfold asked, X.up_gives in *. rewrite Ec in *.
  split; [exists a; unfold asked, X.up_gives; rewrite Ec', Ua, Uw, length_app; split; [exact (more_nth _ _ _ _ (more_app _ _) Ea)|lia]|]. exists r', e, u', cs'. specialize (R4 _ En). rewrite R1, R2, R3. split; [exact Ec'|]. do 8 (split; [assumption|]). split; [exact R4|]. split; [lia|exact Wr'].
Qed.
(** No step takes back what was read. *)
Lemma used_grows cd host p p' k u : X.pstep cd host p p' -> nth_error (X.p_cs p) k = Some u -> exists u', nth_error (X.p_cs p') k = Some u' /\ X.u_used u <= X.u_used u'.
Proof.
  intros S E. assert (Set1 : forall cs j v w, nth_error cs k = Some u -> nth_error cs j = Some v -> X.u_used v <= X.u_used w -> exists u', nth_error (X.setn j w cs) k = Some u' /\ X.u_used u <= X.u_used u').
  { intros cs j v w E1 E2 L. destruct (Nat.eq_dec k j) as [->|N]; [exists w; split; [exact (XF.setn_at _ _ _ _ E2)|]; rewrite E1 in E2; injection E2 as ->; exact L|exists u; rewrite XF.setn_off by exact N; auto]. }
  destruct S; cbn [X.p_cs] in *; try (exists u; split; [exact E|lia]); try (eapply Set1; [exact E|eassumption|cbn; lia]).
  exists u. split; [|lia]. rewrite nth_error_app1; [exact E|]. apply nth_error_Some. congruence.
Qed.
Theorem linked_conserved p s n : Linked hostv p s -> n < length (D.s_resp s) -> exists u cs, X.p_cs p = u :: cs /\ n < length (X.u_att u) /\
  XL.one_of (XL.Answered u n) (XL.Running p 0 u n) (XL.Dropped u n) /\ (XL.Answered u n -> upto (D.s_resp s) (S n) <= X.u_used u).
Proof.
  intros Lk L. pose proof (lk_runs _ _ _ Lk) as Ru. destruct (nth_error (D.s_resp s) n) as [e|] eqn:Ee; [|apply nth_error_None in Ee; lia]. pose proof (lk_gave _ _ _ Lk) as G. pose proof (lk_read _ _ _ Lk) as Rd. destruct (G _ _ Ee) as (_ & _ & _ & a & _ & _ & Ea & _).
  destruct (asked_at _ _ _ Ea) as (u & cs & Ec & E0 & Ea'). exists u, cs. assert (Ln : n < length (X.u_att u)) by (apply nth_error_Some; congruence). split; [exact Ec|]. split; [exact Ln|]. split; [exact (proj1 (XL.attempt_state _ 0 u n Ru E0 Ln))|].
  intros (r & I & _ & Fo & En). unfold Reading in Rd. rewrite Ec in Rd. destruct Rd as [A _ _]. apply In_nth_error in I as (m & I). destruct (A _ _ I) as (_ & _ & _ & F & Q). assert (m = n) as -> by congruence. destruct (X.r_end r) as [b|] eqn:Eb; [|congruence]. rewrite <- (Q _ eq_refl). exact (lk_used _ _ _ Lk 0 u E0 _ _ _ I Eb).
Qed.
End LINK.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Sized := (jo_run (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B).
Local Abbreviation Step := (jo_step (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl).
Local Abbreviation Prun := (X.prun cd1 (zs hostv)).
Local Abbreviation Jt := (joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).

Lemma px_of (j : Jt) : Sized j -> Prun (jo_px j).
Proof. intros J. exact (proj1 (roles_run _ _ _ _ _ _ (sized_joined _ _ _ _ _ _ J))). Qed.

(** ** The domain *)
(** Of which executions the theorems on both directions speak: of the joint
    runs with the bound of [sized_step], in a state in which each request of
    the client was one that can be passed on, and the octets can be counted. *)
Definition Domain (j : Jt) : Prop := Sized j /\ Reach hostv (jo_px j).
Lemma step_px j j' : Step j j' -> jo_px j' = jo_px j \/ X.pstep cd1 (zs hostv) (jo_px j) (jo_px j').
Proof. intros S. destruct S; cbn [jo_px]; auto. Qed.
Theorem domain_front j j' : Sized j -> Step j j' -> Domain j' -> Domain j.
Proof.
  intros J S (_ & Rc). split; [exact J|]. destruct (step_px _ _ S) as [E|P]; [rewrite <- E; exact Rc|]. destruct (asked_step _ _ _ _ P) as (M1 & M2). exact (reach_less _ _ _ M1 M2 Rc).
Qed.
Inductive later (j : Jt) : Jt -> Prop := L0 : later j j | LS j1 j2 : later j j1 -> Step j1 j2 -> later j j2.
Lemma later_run j j' : Sized j -> later j j' -> Sized j'.
Proof. intros J. induction 1 as [|j1 j2 _ IH S]; [exact J|exact (JoStep _ _ _ _ _ _ IH S)]. Qed.
Theorem domain_all j j' : Sized j -> later j j' -> Domain j' -> Domain j.
Proof. intros J L. induction L as [|j1 j2 L IH S]; [auto|]. intros Do. apply IH. exact (domain_front _ _ (later_run _ _ J L) S Do). Qed.

Lemma link j : Domain j -> Linked hostv (jo_px j) (jo_or j).
Proof. intros (J & Rc). exact (linked_of _ _ _ _ _ Ct1 Ct2 Nh Ex j J Rc). Qed.

(** ** Places on the connection *)
(** Read, arrived, written, given: from the proxy's state the first two, from
    the origin's the others. *)
Theorem stages j u cs : Domain j -> X.p_cs (jo_px j) = u :: cs -> X.u_used u <= length (X.u_got u) /\ length (X.u_got u) <= length (D.s_wire (jo_or j)) /\ length (D.s_wire (jo_or j)) <= length (texts (D.s_resp (jo_or j))) /\
  octz (texts (D.s_resp (jo_or j))) = X.u_got u ++ skipn (length (X.u_got u)) (octz (texts (D.s_resp (jo_or j)))).
Proof. intros Do. exact (linked_stages _ _ _ _ _ (link _ Do)). Qed.

(** ** An open connection on which nothing runs *)
Theorem idle_quiet j u cs : Domain j -> X.p_cs (jo_px j) = u :: cs -> X.u_open u = true -> X.tx_on (X.p_tx (jo_px j)) <> Some 0 ->
  length (X.u_rd u) = length (X.u_att u) /\ length (D.s_resp (jo_or j)) = length (X.u_att u) /\ X.u_wire u = XF.whole_of (X.u_att u) /\
  D.s_wire (jo_or j) = texts (D.s_resp (jo_or j)) /\ X.u_got u = octz (D.s_wire (jo_or j)) /\ X.u_used u = length (X.u_got u) /\ X.there u = [].
Proof. intros Do. exact (linked_idle _ _ _ _ _ (link _ Do)). Qed.

(** When the proxy is done with a response, nothing is behind it.  So the
    condition of [NgxProxy.PKeep] that no octet is unread holds by itself here,
    also after a response without a body, where the C code does not look
    ([NgxProxy.PLeave]): with this origin it drops nothing there. *)
Theorem done_clean j u cs x cl : Domain j -> X.p_cs (jo_px j) = u :: cs -> X.p_tx (jo_px j) = Some x -> X.t_ph x = X.TDone 0 cl -> X.there u = [].
Proof. intros Do. exact (linked_done _ _ _ _ _ _ _ (link _ Do)). Qed.

(** When a request comes on a connection that was used before, it was open and
    nothing ran on it. *)
Theorem reuse_idle p p' u cs : X.pstep cd1 (zs hostv) p p' -> X.p_cs p = u :: cs -> asked p' <> asked p -> X.u_open u = true /\ X.tx_on (X.p_tx p) <> Some 0 /\ exists a, asked p' = asked p ++ [a].
Proof.
  intros S E N. unfold asked in *. destruct S; cbn [X.p_cs X.p_tx] in *; subst cs0 || idtac; try (exfalso; apply N; reflexivity); try (rewrite set_head in N; destruct k; cbn in N; [match goal with H : nth_error _ 0 = Some _ |- _ => injection H as <- end|]; exfalso; apply N; reflexivity).
  rewrite set_head in *. destruct k as [|k]; [|exfalso; apply N; reflexivity]. injection H as <-. split; [exact H0|]. split; [discriminate|]. eexists. reflexivity.
Qed.

(** ** Settled, and separated *)
Theorem reuse_settled j i m : Domain j -> i < m -> m < length (asked (jo_px j)) -> Settled (jo_px j) (jo_or j) i /\ Separated (jo_px j) (jo_or j) i m.
Proof. intros Do. exact (linked_reuse _ _ _ _ _ (link _ Do)). Qed.
(** At the moment of the reuse itself, with all that was before. *)
Theorem reuse_moment j j' u cs : Domain j -> Step j j' -> X.p_cs (jo_px j) = u :: cs -> asked (jo_px j') <> asked (jo_px j) ->
  X.there u = [] /\ X.u_got u = octz (D.s_wire (jo_or j)) /\ D.s_wire (jo_or j) = texts (D.s_resp (jo_or j)) /\ length (D.s_resp (jo_or j)) = length (asked (jo_px j)) /\ (forall i, i < length (asked (jo_px j)) -> Settled (jo_px j) (jo_or j) i) /\ exists a, asked (jo_px j') = asked (jo_px j) ++ [a].
Proof.
  intros Do S Ec N. destruct (step_px _ _ S) as [E|P]; [congruence|]. destruct (reuse_idle _ _ _ _ P Ec N) as (Op & Nt & Nx). destruct (idle_quiet _ _ _ Do Ec Op Nt) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
  assert (Eq : asked (jo_px j) = X.u_att u) by (unfold asked; rewrite Ec; reflexivity). split; [exact Q7|]. split; [exact Q5|]. split; [exact Q4|]. split; [congruence|]. split; [|exact Nx]. exact (linked_quiet _ _ _ _ _ (link _ Do) Ec Op Nt).
Qed.
Theorem settled_stays j j' i : Step j j' -> Settled (jo_px j) (jo_or j) i -> Settled (jo_px j') (jo_or j') i.
Proof.
  intros S. assert (Ms : More (D.s_resp (jo_or j)) (D.s_resp (jo_or j')) /\ More (D.s_wire (jo_or j)) (D.s_wire (jo_or j'))).
  { destruct S as [| | |c p r0 o o' H _]; cbn [jo_or]; try (split; apply more_refl). split; [exact (resp_grows _ _ _ H)|]. destruct H as [H|h b m r1 H _ _ _ _]; [exact (NgxFacts.on_wire _ _ (NgxFacts.side_onward _ _ _ H))|exact (NgxFacts.on_wire _ _ (NgxFacts.answer_onward _ _ _ _ _ H))]. }
  destruct Ms as (Mr & Mw). apply (settled_onward _ _ _ _ _ Mr Mw).
  - destruct (step_px _ _ S) as [->|P]; [apply XF.con_refl|exact (proj1 (proj2 (XF.pstep_onward _ _ _ _ P)))].
  - intros k u E. destruct (step_px _ _ S) as [->|P]; [eauto|exact (used_grows _ _ _ _ _ _ P E)].
Qed.

(** ** No response of the origin is lost sight of *)
Theorem response_conserved j n : Domain j -> n < length (D.s_resp (jo_or j)) -> exists u cs, X.p_cs (jo_px j) = u :: cs /\ n < length (X.u_att u) /\
  XL.one_of (XL.Answered u n) (XL.Running (jo_px j) 0 u n) (XL.Dropped u n) /\ (XL.Answered u n -> upto (D.s_resp (jo_or j)) (S n) <= X.u_used u).
Proof. intros Do. exact (linked_conserved _ _ _ _ (link _ Do)). Qed.
End PAIR.
