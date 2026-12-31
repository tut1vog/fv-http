(** * IV1278 to IV1281 (file RefusedStood): whose the page of a refusal is,
      also where nothing was read of the request (IV-O608)

    In [RefusedLined] an account has [Got] of a request only when at some
    moment the origin stood in it and had used an octet of it.  An origin may
    refuse a request the first time that it looks at it, and then there is no
    such moment.  [PairSD.Stands] had nothing to go by, so there was no
    [Made_at] for the page, and the points of the desync that ask whom a
    response was made for did not look at it.

    What is missing is where the request began, and the origin has that in its
    own state: its requests lie end to end, so the one at hand begins where
    the last one that was read whole ended ([stood]).  This is measured at the
    origin alone, not taken from the proxy.

    - [RAll]: the account with one kind of fact more: of a request that was
      answered and not read whole, a reading from [stood] to [stood], of no
      octets.  It says where the origin stands.  It does not say that nothing
      was read, and not that something was;
    - [stood_put] (IV1278): that place is where the proxy put the request with
      this number.  This is shown, it is not in what the fact says;
    - [all_lined] (IV1279): the account is still [Lined]; so the core holds,
      [Backed], and there is no desync ([all_safe]), now with every page looked
      at;
    - [page_made] (IV1280): each response of the origin, a refusal too, has a
      [Made_at], and it names the request with the number that the proxy counts
      it for; where one was made, [stood_adds] says what the account has more;
    - [page_checked] (IV1281): so in each execution, if an octet of any response
      of the origin were used for another request, there would be a desync.
      Before, that was so only if there was a [Got].

    That the function model stands where the C program stands is a premise as
    before.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxCaller.
From IVLife Require RespEvents.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require RoleRun RespHead PassOn.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead ReadEnd PairFacts PairCause PairStop PairSD Refused RefusedReads.
From IVPair Require Import PairPlace PairLined PairInst RefusedFacts RefusedLined.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation answering := (Line (Up 0) ToClient).
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

(** Where the request at hand begins, as the server has it. *)
Definition stood (cd : D.code) (s : D.st) : nat := match rev (D.s_lives s) with l :: _ => life_end cd l | [] => 0 end.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (X.nginx_proxy cd1 (zs hostv)) (refusing_origin cd2)).
Local Abbreviation RDom := (RDom cd1 cd2 hostv Cl B).
Local Abbreviation History := (jo_hist (X.nginx_proxy cd1 (zs hostv)) (refusing_origin cd2) Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation rsays := (rsays cd1 cd2 hostv).

(** IV1278 *)
Theorem stood_put (j : Jt) i : RDom j -> rsays j (Answer (Up 0) i (len (D.s_lives (jo_or j)))) ->
  i = len (D.s_lives (jo_or j)) /\ exists z, rsays j (Put asking i (stood cd2 (jo_or j)) z Complete true) /\ rsays j (Written asking (stood cd2 (jo_or j))).
Proof.
  intros Do A. unfold RefusedFacts.rsays in A. cbn [says gave_for] in A. destruct (nth_error (D.s_resp (jo_or j)) i) as [e|] eqn:Ee; [|discriminate A]. destruct (rd_gave _ _ _ _ _ Ct1 Ct2 Nh Ex j Do _ _ Ee) as (No & _ & _ & a & q & r & Ea & _). cbn in A. injection A as A. rewrite No in A. subst i. split; [reflexivity|].
  destruct (asked_at _ _ _ Ea) as (u & cs & Ec & Eu & Ua). pose proof (rd_px _ _ _ _ _ j Do) as R1. pose proof (proj2 (XF.px_request _ _ _ _ _ _ _ R1 Eu Ua)) as Pl.
  exists (X.a_beg a + len (X.a_text a)). assert (Pu : forall m b, nth_error (X.u_att u) m = Some b -> put (jo_px j) (jo_or j) asking m = Some (X.a_beg b, X.a_beg b + len (X.a_text b), Complete, true)) by (intros m b Eb; cbn [put]; unfold on_conn, att_at; rewrite Eu, Eb; reflexivity).
  assert (S : X.a_beg a = stood cd2 (jo_or j) /\ rsays j (Written asking (stood cd2 (jo_or j)))).
  { unfold stood. destruct (XF.last_split (D.s_lives (jo_or j))) as [Q|(ls & l & Q)].
    - rewrite Q in *. cbn [rev]. split; [exact Pl|]. unfold RefusedFacts.rsays. cbn [says]. lia.
    - assert (Er : rev (D.s_lives (jo_or j)) = l :: rev ls) by (rewrite Q, rev_app_distr; reflexivity). rewrite Er. assert (Li : len (D.s_lives (jo_or j)) = Datatypes.S (len ls)) by (rewrite Q, length_app; cbn; lia). rewrite Li in *.
      assert (G : got cd1 cd2 (jo_px j) (jo_or j) asking (len ls) = Some (first_of cd2 l, life_end cd2 l, Complete, true)) by (cbn [got]; unfold req_at; rewrite Q, nth_error_app2, Nat.sub_diag by lia; reflexivity).
      destruct (r_got_put cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j asking _ _ _ _ _ Do G) as [X|(z' & P & _ & W & Ez)]; [discriminate X|]. rewrite (Ez eq_refl) in *. split; [|exact W].
      destruct (nth_error (X.u_att u) (len ls)) as [b|] eqn:Eb; [|apply nth_error_None in Eb; assert (Datatypes.S (len ls) < len (X.u_att u)) by (apply nth_error_Some; congruence); lia]. unfold RefusedFacts.rsays in P. cbn [says] in P. rewrite (Pu _ _ Eb) in P. injection P as Pa Pz.
      rewrite Pl, (whole_next _ _ _ Eb), <- (proj2 (XF.px_request _ _ _ _ _ _ _ R1 Eu Eb)). exact Pz. }
  destruct S as (S & W). rewrite <- S. split; [unfold RefusedFacts.rsays; cbn [says]; exact (Pu _ _ Ua)|rewrite S; exact W].
Qed.

(** No response is ahead of the request at hand. *)
Lemma sized_number (j0 : joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)) i e : Domain cd1 cd2 hostv Cl B j0 -> nth_error (D.s_resp (jo_or j0)) i = Some e -> D.e_no e <= len (D.s_lives (jo_or j0)).
Proof.
  intros (J & Rc) E. destruct (both_inv cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j0 J Rc) as ([G N _] & _). rewrite (proj1 (G _ _ E)). assert (L : i < len (D.s_resp (jo_or j0))) by (apply nth_error_Some; congruence). rewrite N in L. unfold D.now in L. destruct (D.s_cur (jo_or j0)) as [o|]; [destruct (D.o_sent o), (D.o_left o); lia|lia].
Qed.
Lemma number_there (j : Jt) i e : RDom j -> nth_error (D.s_resp (jo_or j)) i = Some e -> D.e_no e <= len (D.s_lives (jo_or j)).
Proof.
  intros [J Rc] E. destruct (joint_split _ _ _ _ _ _ J) as [(j0 & J0 & ->)|(j1 & s2 & J1 & L & T & _ & Fr)]; [exact (sized_number j0 i e (conj J0 Rc) E)|].
  destruct (onward_px _ _ _ _ _ _ T) as (R1 & _). cbn [jo_px] in R1. destruct (NR.last_at _ _ _ L) as (e1 & o & _ & _ & _ & _ & _ & _ & _ & E4 & E5 & _ & _ & _ & E8 & _). rewrite (NR.fr_lives _ _ Fr), E8. rewrite (NR.fr_resp _ _ Fr), E4 in E.
  destruct (RespEvents.nth_snoc _ _ _ _ E) as [E1|(_ & ->)]; [exact (sized_number j1 i e (conj J1 (R1 Rc)) E1)|lia].
Qed.

Section HISTORY.
Variables (h : nat -> Jt) (M : nat).
Hypotheses (H : History h M) (Do : RDom (h M)).
Local Abbreviation F := (RUpto cd1 cd2 hostv h M).
Local Abbreviation lives k := (len (D.s_lives (jo_or (h k)))).
(** The origin answered the request at hand and has not read it whole. *)
Definition At_hand (k : nat) (f : cfact) : Prop := k <= M /\ f = Got asking (lives k) (stood cd2 (jo_or (h k))) (stood cd2 (jo_or (h k))) SoFar true /\ exists i, rsays (h k) (Answer (Up 0) i (lives k)).
Definition RAll (k : nat) (f : cfact) : Prop := F k f \/ At_hand k f.
Local Abbreviation Ln := (refused_lined cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex h M H Do).
Local Abbreviation dom k K := (r_dom_at cd1 cd2 hostv Cl B h M H Do k K).
Lemma old k f : (forall l i a z g fin, f <> Got l i a z g fin) -> RAll k f -> F k f. Proof. intros N [X|(_ & E & _)]; [exact X|destruct (N _ _ _ _ _ _ E)]. Qed.
Lemma hand_put k l i a z g fin : At_hand k (Got l i a z g fin) -> l = asking /\ z = a /\ g = SoFar /\ fin = true /\ exists z', F k (Put asking i a z' Complete true) /\ a < z' /\ F k (Written asking a).
Proof.
  intros (K & [= -> -> -> -> -> ->] & i' & A). destruct (stood_put (h k) i' (dom k K) A) as (-> & z' & P & W). do 4 (split; [reflexivity|]). exists z'. split; [split; [exact K|exact P]|]. split; [|split; [exact K|exact W]]. exact (li_some _ Ln _ _ _ _ _ _ _ (conj K P)).
Qed.
Lemma got_put k l i a z g fin : RAll k (Got l i a z g fin) -> l <> from_client -> exists z' g', F k (Put l i a z' g' fin) /\ z <= z' /\ F k (Written l z) /\ (g = Complete -> g' = Complete /\ z = z').
Proof.
  intros [(K & G)|G] Nl.
  - destruct (r_got_put cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex (h k) l i a z g fin (dom k K) G) as [->|(z' & P & L & W & E)]; [destruct (Nl eq_refl)|]. exists z', Complete. split; [split; [exact K|exact P]|]. split; [exact L|]. split; [split; [exact K|exact W]|auto].
  - apply hand_put in G as (-> & -> & -> & -> & z' & P & L & W). exists z', Complete. split; [exact P|]. split; [lia|]. split; [exact W|discriminate].
Qed.
Lemma client_old k i a z g fin : RAll k (Got from_client i a z g fin) -> F k (Got from_client i a z g fin). Proof. intros [X|(_ & E & _)]; [exact X|discriminate E]. Qed.
Lemma from_bare k i a z g fin : ~ F k (Put from_client i a z g fin). Proof. intros (_ & P). discriminate P. Qed.
Ltac plain := intros; discriminate.
(** IV1279 *)
Theorem all_lined : Lined RAll.
Proof.
  constructor.
  - intros k k' l i a z g fin a' z' g' fin' P P'. apply old in P, P'; try plain. exact (li_start _ Ln _ _ _ _ _ _ _ _ _ _ _ _ P P').
  - intros k k' l i m a z g fin a' z' g' fin' L P P'. apply old in P, P'; try plain. exact (li_apart _ Ln _ _ _ _ _ _ _ _ _ _ _ _ _ L P P').
  - intros k l i a z g fin P. apply old in P; try plain. exact (li_some _ Ln _ _ _ _ _ _ _ P).
  - intros k k' l i a z fin a' z' g' fin' P P'. apply old in P, P'; try plain. exact (li_full _ Ln _ _ _ _ _ _ _ _ _ _ _ P P').
  - intros k k' l i a z g fin a' z' fin' (P & Br) P' W. apply old in P, P', W; try plain. refine (li_broke _ Ln _ _ _ _ _ _ _ _ _ _ _ (conj P _) P' W). destruct Br as [E|(S & [E|N])]; [auto|apply old in S; [auto|plain]|]. apply old in S; [|plain]. right. split; [exact S|]. right. intros X. apply N. left. exact X.
  - intros k l i a z g fin G. assert (Dc : l = from_client \/ l <> from_client) by (destruct l as [[|u] []]; (left; reflexivity) || (right; discriminate)). destruct Dc as [->|Nl].
    + left. split; [reflexivity|]. intros k0 i0 a0 z0 g0 f0 P. apply old in P; try plain. exact (from_bare _ _ _ _ _ _ P).
    + destruct (got_put _ _ _ _ _ _ _ G Nl) as (z' & g' & P & L & W & E). right. exists z', g'. split; [left; exact P|]. split; [exact L|]. split; [left; exact W|exact E].
  - intros k k' l i a z g fin i' a' z' g' fin' Ba G G'. assert (Dc : l = from_client \/ l <> from_client) by (destruct l as [[|u] []]; (left; reflexivity) || (right; discriminate)). destruct Dc as [->|Nl].
    + apply client_old in G, G'. refine (li_bare _ Ln _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G'). intros k0 i0 a0 z0 g0 f0 P. exact (from_bare _ _ _ _ _ _ P).
    + destruct (got_put _ _ _ _ _ _ _ G Nl) as (z1 & g1 & P & _). destruct (Ba _ _ _ _ _ _ (or_introl P)).
  - intros k k' l i a z g fin a' z' g' fin' G G'. assert (Dc : l = from_client \/ l <> from_client) by (destruct l as [[|u] []]; (left; reflexivity) || (right; discriminate)). destruct Dc as [->|Nl].
    + apply client_old in G, G'. exact (li_from _ Ln _ _ _ _ _ _ _ _ _ _ _ _ G G').
    + destruct (got_put _ _ _ _ _ _ _ G Nl) as (z1 & g1 & P & _), (got_put _ _ _ _ _ _ _ G' Nl) as (z2 & g2 & P' & _). exact (proj1 (li_start _ Ln _ _ _ _ _ _ _ _ _ _ _ _ P P')).
  - intros k k' c i j j' A A'. apply old in A, A'; try plain. exact (li_answer _ Ln _ _ _ _ _ _ A A').
  - intros k c i a z g fin P. apply old in P; try plain. destruct (li_gave _ Ln _ _ _ _ _ _ _ P) as (j & A). exists j. left. exact A.
  - intros k c i a z g fin [G|(_ & E & _)]; [|discriminate E]. destruct (li_took _ Ln _ _ _ _ _ _ _ G) as (j & A). exists j. left. exact A.
  - intros k c i j P. apply old in P; try plain. left. exact (li_paired _ Ln _ _ _ _ P).
  - intros k k1 k2 k3 i u m j n n' S A Bh A'. apply old in S, A, Bh, A'; try plain. exact (li_chain _ Ln _ _ _ _ _ _ _ _ _ _ S A Bh A').
  - intros k l n m W L. apply old in W; try plain. left. exact (li_written _ Ln _ _ _ _ W L).
  - intros k l n A. apply old in A; try plain. left. exact (li_made _ Ln _ _ _ A).
Qed.
Theorem all_core : TRCommon.Core (Said RAll). Proof. exact (core_lined _ all_lined). Qed.
Theorem all_backed : TRTwice.Backed (Said RAll) (Did RAll). Proof. exact (backed_lined _ all_lined). Qed.
Theorem all_safe : ~ TRUnits.Desync_u (Did RAll) (Took_all RAll) (Unsent_all RAll). Proof. exact (no_desync_lined _ all_lined). Qed.

(** ** Each response has its request *)
Lemma answer_stands k i j : F k (Answer (Up 0) i j) -> exists q, Stands RAll (Up 0) j q.
Proof.
  intros (K & A). pose proof (dom k K) as Dk. pose proof A as A0. unfold RefusedFacts.rsays in A0. cbn [says gave_for] in A0. destruct (nth_error (D.s_resp (jo_or (h k))) i) as [e|] eqn:Ee; [|discriminate A0]. injection A0 as <-.
  destruct (nth_error (D.s_lives (jo_or (h k))) (D.e_no e)) as [l|] eqn:El.
  - exists (first_of cd2 l), k, (life_end cd2 l), Complete, true. left. split; [exact K|]. unfold RefusedFacts.rsays. cbn [says got]. unfold req_at. rewrite El. reflexivity.
  - apply nth_error_None in El. pose proof (number_there _ _ _ Dk Ee) as Le. assert (Q : D.e_no e = lives k) by lia. exists (stood cd2 (jo_or (h k))), k, (stood cd2 (jo_or (h k))), SoFar, true. right. split; [exact K|]. rewrite Q. split; [reflexivity|]. exists i. rewrite <- Q. exact A.
Qed.
(** IV1280 *)
Theorem page_made k i a z g fin : F k (Put answering i a z g fin) -> exists q z', F k (Answer (Up 0) i i) /\ F k (Put asking i q z' Complete true) /\ Did RAll (TRDesync.Made_at (answering, a) (asking, q)) /\ Said RAll (TRCommon.Answers (answering, a) (asking, q)).
Proof.
  intros P. destruct (li_gave _ Ln _ _ _ _ _ _ _ P) as (j & A). assert (i = j) as <-.
  { destruct A as (K & A). unfold RefusedFacts.rsays in A. cbn [says gave_for] in A. destruct (nth_error (D.s_resp (jo_or (h k))) i) as [e|] eqn:Ee; [|discriminate A]. injection A as <-. symmetry. exact (proj1 (rd_gave _ _ _ _ _ Ct1 Ct2 Nh Ex _ (dom k K) _ _ Ee)). }
  destruct (answer_stands k i i A) as (q & St). pose proof St as (k1 & z1 & g1 & f1 & G). destruct (got_put _ _ _ _ _ _ _ G ltac:(discriminate)) as (z2 & g2 & P2 & _).
  assert (Dk : exists z', F k (Put asking i q z' Complete true)).
  { destruct A as (K & A). unfold RefusedFacts.rsays in A. cbn [says gave_for] in A. destruct (nth_error (D.s_resp (jo_or (h k))) i) as [e|] eqn:Ee; [|discriminate A]. destruct (rd_gave _ _ _ _ _ Ct1 Ct2 Nh Ex _ (dom k K) _ _ Ee) as (_ & _ & _ & a0 & _ & _ & Ea & _). destruct (asked_at _ _ _ Ea) as (u & cs & Ec & Eu & Ua).
    assert (P3 : F k (Put asking i (X.a_beg a0) (X.a_beg a0 + len (X.a_text a0)) Complete true)) by (split; [exact K|]; unfold RefusedFacts.rsays; cbn [says put]; unfold on_conn, att_at; rewrite Eu, Ua; reflexivity). destruct (li_start _ Ln _ _ _ _ _ _ _ _ _ _ _ _ P2 P3) as (-> & _). eauto. }
  destruct Dk as (z' & P3). exists q, z'. split; [exact A|]. split; [exact P3|]. split; [exact (D_made RAll k (Up 0) i i a z g fin q (or_introl A) (or_introl P) St)|exact (S_answer RAll k (Up 0) i i a z g fin q (or_introl A) (or_introl P) St)].
Qed.
(** All that was done before is so still, and what comes in is only for whom a
    response was made. *)
Lemma stands_more c j q : Stands F c j q -> Stands RAll c j q. Proof. intros (k & z & g & fin & G). exists k, z, g, fin. left. exact G. Qed.
Lemma stands_down j q : Stands RAll Down j q -> Stands F Down j q. Proof. intros (k & z & g & fin & G). exists k, z, g, fin. exact (client_old _ _ _ _ _ _ G). Qed.
Lemma broke_old k l i a z g fin : Broke RAll k l i a z g fin <-> Broke F k l i a z g fin.
Proof.
  split; intros (P & Br).
  - split; [apply old in P; [exact P|plain]|]. destruct Br as [E|(S & Br)]; [auto|right]. split; [apply old in S; [exact S|plain]|]. destruct Br as [E|N]; [auto|right]. intros X. apply N. left. exact X.
  - split; [left; exact P|]. destruct Br as [E|(S & Br)]; [auto|right]. split; [left; exact S|]. destruct Br as [E|N]; [auto|right]. intros X. apply N. apply old in X; [exact X|plain].
Qed.
Theorem stood_adds d : Did RAll d <-> Did F d \/ exists k i j a z g fin q, d = TRDesync.Made_at (answering, a) (asking, q) /\ F k (Answer (Up 0) i j) /\ F k (Put answering i a z g fin) /\ Stands RAll (Up 0) j q.
Proof.
  split.
  - intros D. destruct D; repeat match goal with X : RAll _ (Got (Line _ ToClient) _ _ _ _ _) |- _ => destruct X as [X|(_ & X & _)]; [|discriminate X] | X : RAll _ (Got _ _ _ _ _ _) |- _ => fail 1 | X : RAll _ _ |- _ => apply old in X; [|plain] | X : Broke RAll _ _ _ _ _ _ _ |- _ => apply broke_old in X | X : Stands RAll Down _ _ |- _ => apply stands_down in X end; try solve [left; econstructor; eassumption].
    + match goal with X : RAll _ _ |- _ => destruct X as [X|X]; [left; econstructor; eassumption|apply hand_put in X as (_ & -> & _); lia] end.
    + destruct c as [|[|u]]; [match goal with X : Stands _ _ _ _ |- _ => apply stands_down in X end; left; econstructor; eassumption|right; do 8 eexists; split; [reflexivity|]; eauto|match goal with X : F _ (Answer _ _ _) |- _ => destruct X as (_ & X); discriminate X end].
  - intros [D|(k & i & j & a & z & g & fin & q & -> & A & P & S)]; [|exact (D_made RAll k (Up 0) i j a z g fin q (or_introl A) (or_introl P) S)].
    destruct D; repeat match goal with X : F ?k ?f |- _ => assert (RAll k f) by (left; exact X); clear X | X : Broke F _ _ _ _ _ _ _ |- _ => apply broke_old in X | X : Stands F _ _ _ |- _ => apply stands_more in X end; econstructor; eassumption.
Qed.
(** IV1281 *)
Theorem page_checked k i a z fin p n k' q z' m : F k' (Put asking i q z' Complete true) -> F k' (Written asking m) -> q < m -> F k (Put answering i a z Complete fin) -> F k (Written answering z) -> a <= p < z -> n <> i ->
  TRDesync.Desync (fun d => Did RAll d \/ d = TRDesync.Used (answering, p) (xid (Up 0) n)).
Proof.
  intros Pq Wq Lm P W Lp Ne. destruct (page_made _ _ _ _ _ _ P) as (q1 & z1 & _ & P1 & Md & _). destruct (li_start _ Ln _ _ _ _ _ _ _ _ _ _ _ _ Pq P1) as (<- & _). right. left.
  exists answering, a, z, TRDesync.Over, p, (asking, q), (xid (Up 0) i), (xid (Up 0) n). split; [left; exact (D_whole RAll k answering i a z fin (or_introl P) (or_introl W) ltac:(lia))|]. split; [exact Lp|].
  split; [left; exact Md|]. split; [|split; [right; reflexivity|]].
  - left. exact (D_asked RAll k' (Up 0) i q z' Complete true m (or_introl Pq) (or_introl Wq) Lm (li_some _ Ln _ _ _ _ _ _ _ Pq)).
  - intros Q. apply xid_one in Q as (_ & Q). exact (Ne (eq_sym Q)).
Qed.
End HISTORY.
End PAIR.
