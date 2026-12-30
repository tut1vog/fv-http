(** * IV1288 to IV1292 (file RefusedWhole): the client, nginx, and an nginx
      that refuses, have no desync in the sense of SD 2.0 (IV-O607, the first
      part)

    [RefusedLined] ends at what the proxy writes to its client.  Here the
    client of RFC 9112 stands before it and runs by itself, as in [WholeSafe];
    and the origin may refuse, at any place, with all that comes behind it.

    - [add_hand] (IV1288): to any [Lined] account readings of no octets may be
      added on a line to a server, where the message was put.  So the readings of [RefusedStood],
      where the origin stands when it refuses, are in the account here too
      ([Front_all]);
    - [front_lined] (IV1289): the accounts of the client, the proxy and the
      origin are [Lined] together;
    - [front_core], [front_backed], [front_safe] (IV1290): the five clauses,
      the eleven points, and no desync, with the units taken of nothing;
    - [front_right] (IV1291): each response that the client took, the page of
      a refusal too, it took for the request that the proxy answered with it;
      that is a request that the client made; and if the response came from the
      origin, the origin gave it to the request that the proxy sent for that
      one;
    - [front_looked] (IV1292): no response on either connection is left out:
      each has the place of its request ([TRDesync.Made_at]).  So one octet of
      it used for another request would be a desync ([front_checked]).

    It does not say that the proxy may refuse its client; see [docs/iv-xix.md].
    That the function models do as the C programs do is a premise as before.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFServerConn HFClientConn HFConn HFXRun.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PairFacts PairSD Refused RefusedReads.
From IVPair Require Import PairLined ClientRun GoodText ClientOwn RefusedFacts RefusedLined RefusedStood JoinLined FrontRun RefusedPassed.
From IVPair Require PairInst PairCover FrontReads WholeConn.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation answering := (Line (Up 0) ToClient).
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

(** ** Readings of no octets *)
Section ADD.
Variables (L Hd : nat -> cfact -> Prop).
Hypothesis Ln : Lined L.
(** What is added says where a server stands in a message that was put. *)
Hypothesis Hp : forall k f, Hd k f -> exists c i a z', f = Got (Line c ToServer) i a a SoFar true /\ L k (Put (Line c ToServer) i a z' Complete true) /\ L k (Written (Line c ToServer) a).
Definition With_hand (k : nat) (f : cfact) : Prop := L k f \/ Hd k f.
Local Abbreviation A := With_hand.
Lemma hand_old k f : (forall l i a z g fin, f <> Got l i a z g fin) -> A k f -> L k f.
Proof. intros N [X|X]; [exact X|]. destruct (Hp _ _ X) as (c & i & a & z' & E & _). destruct (N _ _ _ _ _ _ E). Qed.
Lemma hand_got k l i a z g fin : A k (Got l i a z g fin) -> L k (Got l i a z g fin) \/ ln_way l = ToServer /\ exists z', L k (Put l i a z' Complete fin) /\ z <= z' /\ L k (Written l z) /\ g = SoFar /\ a < z'.
Proof. intros [X|X]; [auto|right]. destruct (Hp _ _ X) as (c0 & i0 & a0 & z' & [= -> -> -> -> -> ->] & P & W). split; [reflexivity|]. exists z'. pose proof (li_some _ Ln _ _ _ _ _ _ _ P). auto 6 using Nat.lt_le_incl. Qed.
Ltac plain := intros; discriminate.
(** IV1288 *)
Theorem add_hand : Lined A.
Proof.
  constructor.
  - intros k k' l i a z g fin a' z' g' fin' P P'. apply hand_old in P, P'; try plain. exact (li_start _ Ln _ _ _ _ _ _ _ _ _ _ _ _ P P').
  - intros k k' l i m a z g fin a' z' g' fin' Le P P'. apply hand_old in P, P'; try plain. exact (li_apart _ Ln _ _ _ _ _ _ _ _ _ _ _ _ _ Le P P').
  - intros k l i a z g fin P. apply hand_old in P; try plain. exact (li_some _ Ln _ _ _ _ _ _ _ P).
  - intros k k' l i a z fin a' z' g' fin' P P'. apply hand_old in P, P'; try plain. exact (li_full _ Ln _ _ _ _ _ _ _ _ _ _ _ P P').
  - intros k k' l i a z g fin a' z' fin' (P & Br) P' W. apply hand_old in P, P', W; try plain. refine (li_broke _ Ln _ _ _ _ _ _ _ _ _ _ _ (conj P _) P' W). destruct Br as [E|(S & [E|N])]; [auto|apply hand_old in S; [auto|plain]|]. apply hand_old in S; [|plain]. right. split; [exact S|]. right. intros X. apply N. left. exact X.
  - intros k l i a z g fin G. apply hand_got in G as [G|(_ & z' & P & Le & W & -> & _)].
    + destruct (li_got _ Ln _ _ _ _ _ _ _ G) as [(E & B)|(z' & g' & P & Le & W & Q)]; [left; split; [exact E|]; intros k0 i0 a0 z0 g0 f0 P; apply hand_old in P; [exact (B _ _ _ _ _ _ P)|plain]|]. right. exists z', g'. split; [left; exact P|]. split; [exact Le|]. split; [left; exact W|exact Q].
    + right. exists z', Complete. split; [left; exact P|]. split; [exact Le|]. split; [left; exact W|discriminate].
  - intros k k' l i a z g fin i' a' z' g' fin' Ba G G'. assert (B0 : Bare L l) by (intros k0 i0 a0 z0 g0 f0 P; exact (Ba _ _ _ _ _ _ (or_introl P))).
    apply hand_got in G as [G|(_ & y & P & _)]; [|destruct (B0 _ _ _ _ _ _ P)]. apply hand_got in G' as [G'|(_ & y & P & _)]; [|destruct (B0 _ _ _ _ _ _ P)]. exact (li_bare _ Ln _ _ _ _ _ _ _ _ _ _ _ _ _ B0 G G').
  - intros k k' l i a z g fin a' z' g' fin' G G'.
    assert (Pt : forall k0 a0 z0 g0 f0 k1 i1 a1 z1 g1 f1, A k0 (Got l i a0 z0 g0 f0) -> L k1 (Put l i1 a1 z1 g1 f1) -> exists z2 g2, L k0 (Put l i a0 z2 g2 f0)).
    { intros k0 a0 z0 g0 f0 k1 i1 a1 z1 g1 f1 X P1. apply hand_got in X as [X|(_ & y & P & _)]; [|eauto]. destruct (li_got _ Ln _ _ _ _ _ _ _ X) as [(_ & B)|(y & g2 & P & _)]; [destruct (B _ _ _ _ _ _ P1)|eauto]. }
    destruct (hand_got _ _ _ _ _ _ _ G) as [X|(_ & y0 & P0 & _)], (hand_got _ _ _ _ _ _ _ G') as [X'|(_ & y1 & P1 & _)]; [exact (li_from _ Ln _ _ _ _ _ _ _ _ _ _ _ _ X X')|..].
    + destruct (Pt _ _ _ _ _ _ _ _ _ _ _ G P1) as (y & g1 & Q), (Pt _ _ _ _ _ _ _ _ _ _ _ G' P1) as (y' & g1' & Q'); exact (proj1 (li_start _ Ln _ _ _ _ _ _ _ _ _ _ _ _ Q Q')).
    + destruct (Pt _ _ _ _ _ _ _ _ _ _ _ G P0) as (y & g1 & Q), (Pt _ _ _ _ _ _ _ _ _ _ _ G' P0) as (y' & g1' & Q'); exact (proj1 (li_start _ Ln _ _ _ _ _ _ _ _ _ _ _ _ Q Q')).
    + destruct (Pt _ _ _ _ _ _ _ _ _ _ _ G P0) as (y & g1 & Q), (Pt _ _ _ _ _ _ _ _ _ _ _ G' P0) as (y' & g1' & Q'); exact (proj1 (li_start _ Ln _ _ _ _ _ _ _ _ _ _ _ _ Q Q')).
  - intros k k' c i j j' X X'. apply hand_old in X, X'; try plain. exact (li_answer _ Ln _ _ _ _ _ _ X X').
  - intros k c i a z g fin P. apply hand_old in P; try plain. destruct (li_gave _ Ln _ _ _ _ _ _ _ P) as (j & X). exists j. left. exact X.
  - intros k c i a z g fin G. apply hand_got in G as [G|(E & _)]; [|discriminate E]. destruct (li_took _ Ln _ _ _ _ _ _ _ G) as (j & X). exists j. left. exact X.
  - intros k c i j P. apply hand_old in P; try plain. left. exact (li_paired _ Ln _ _ _ _ P).
  - intros k k1 k2 k3 i u m j n n' S X Bh X'. apply hand_old in S, X, Bh, X'; try plain. exact (li_chain _ Ln _ _ _ _ _ _ _ _ _ _ S X Bh X').
  - intros k l n m W Le. apply hand_old in W; try plain. left. exact (li_written _ Ln _ _ _ _ W Le).
  - intros k l n X. apply hand_old in X; try plain. left. exact (li_made _ Ln _ _ _ X).
Qed.
End ADD.

Section FRONT.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation Ps := (nginx_steps cd1 hostv).
Local Abbreviation Os := (refusing_steps cd2).
Local Abbreviation seen := (seen Ps Os).
Local Abbreviation FDom := (FDom cd1 cd2 hostv).
Variables (h : nat -> seen) (M : nat).
Hypotheses (H : front_hist c Ps Os h M) (Do : FDom (h M)).
Local Abbreviation hj := (fun k => f_j (h k)).
Local Abbreviation Hj := (front_joint c Ps Os h M H : jo_hist (X.nginx_proxy cd1 (zs hostv)) (refusing_origin cd2) Free [] hj M).
Local Abbreviation F := (RUpto cd1 cd2 hostv hj M).
Local Abbreviation G := (Front_upto c Ps Os cd1 cd2 h M).
Local Abbreviation dom k K := (fdom_all c cd1 cd2 hostv h M H Do k K).
Local Abbreviation own k K := (front_owns c Ps Os h M k H K).
Local Abbreviation rds k K := (r_reads_all c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do k K).
Local Abbreviation px k := (jo_px (f_j (h k))).
Lemma px_runs k : k <= M -> X.prun cd1 (zs hostv) (px k). Proof. intros K. exact (rd_px _ _ _ _ _ _ (dom k K)). Qed.
Lemma f_asked k i a z g fin : k <= M -> req_at cd1 (X.p_n (px k)) i = Some (a, z, g, fin) ->
  exists x, nth_error (starts_of (f_t (h k))) i = Some x /\ a = snd x /\ a < z /\ z <= a + len (text_at x) /\ z <= len (c_out (f_k (h k))) /\ fin = true /\ (g = Complete -> z = a + len (text_at x)).
Proof.
  intros K Gt. destruct (f_octets cd1 cd2 hostv _ (own k K) (dom k K)) as (z0 & Oz). destruct (f_got cd1 cd2 hostv _ (own k K) (dom k K)) as (z1 & Ez). pose proof (ow_place _ _ (fo_own _ _ _ (own k K))) as Pl.
  destruct (FrontReads.span_in cd1 (zs hostv) (px k) _ _ z0 Ct1 (px_runs k K) (f_texts cd1 cd2 hostv _ (own k K)) Oz i a z g fin Gt) as (u & Eu & Ea & L1 & L2 & L3 & L4 & L5).
  rewrite nth_error_map in Eu. destruct (nth_error (starts_of (f_t (h k))) i) as [x|] eqn:Exx; [|discriminate Eu]. injection Eu as <-. exists x. split; [reflexivity|]. split; [rewrite Ea, firstn_map; symmetry; exact (Pl _ _ Exx)|]. split; [exact L1|]. split; [exact L2|]. split; [|auto].
  apply (f_equal (@length _)) in Ez. unfold D.octz in Ez. rewrite length_map, length_app in Ez. rewrite Ez. lia.
Qed.
Lemma f_front : Lined G.
Proof.
  pose proof (servers_same c Ps Os cd1 cd2 h M H) as Sm. pose proof (refused_lined cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex hj M Hj Do) as Ln.
  apply join_lined.
  - intros k K. exact (fo_own _ _ _ (own k K)).
  - intros k K. exact (front_goes c Ps Os _ _ (hi_step _ _ _ _ H k K)).
  - intros k K. exact (rds k K).
  - intros k K. exact (rows_proxy _ _ _ (px_runs k K)).
  - intros k K. exact (ex_intro _ _ (XF.px_text _ _ _ (px_runs k K))).
  - intros k K. exact (PairInst.full_proxy _ _ _ (px_runs k K)).
  - exact (WholeConn.lined_same _ _ Sm Ln).
  - intros k l i a z g fin Gt. apply Sm in Gt. destruct Gt as (K & Gt). destruct (r_got_put cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex (f_j (h k)) l i a z g fin (dom k K) Gt) as [E|(z' & P & Le & W & Q)]; [auto|right].
    exists z'. split; [apply Sm; split; [exact K|exact P]|]. split; [exact Le|]. split; [apply Sm; split; [exact K|exact W]|exact Q].
  - intros k i a z g fin (K & Gt). exact (f_asked k i a z g fin K Gt).
Qed.
(** Each fact of the servers is in the account. *)
Lemma f_lift k f : F k f -> G k f.
Proof. intros X. apply (servers_same c Ps Os cd1 cd2 h M H) in X as (K & X). split; [exact K|left; exact X]. Qed.
(** The account, with where the origin stood when it refused. *)
Definition Front_all : nat -> cfact -> Prop := With_hand G (At_hand cd1 cd2 hostv hj M).
(** IV1289 *)
Theorem front_lined : Lined Front_all.
Proof.
  apply add_hand; [exact f_front|]. intros k f (K & -> & i & X). destruct (stood_put cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex (f_j (h k)) i (dom k K) X) as (-> & z & P & W).
  do 4 eexists. split; [reflexivity|]. split; apply f_lift; (split; [exact K|]); [exact P|exact W].
Qed.
(** IV1290 *)
Theorem front_core : TRCommon.Core (Said Front_all). Proof. exact (core_lined _ front_lined). Qed.
Theorem front_backed : TRTwice.Backed (Said Front_all) (Did Front_all). Proof. exact (backed_lined _ front_lined). Qed.
Theorem front_safe : ~ TRUnits.Desync_u (Did Front_all) (Took_all Front_all) (Unsent_all Front_all). Proof. exact (no_desync_lined _ front_lined). Qed.
Corollary front_no_desync : ~ TRDesync.Desync (Did Front_all).
Proof. intros X. apply front_safe. apply TRUnits.desync_u_is. left. exact X. Qed.

(** ** Whose response it is *)
(** IV1291 *)
Theorem front_right k i a z g fin : k <= M -> client_facts c (f_t (h k)) (f_k (h k)) (Got to_client i a z g fin) -> exists j x, client_facts c (f_t (h k)) (f_k (h k)) (Paired Down i j) /\ nth_error (starts_of (f_t (h k))) j = Some x /\ F k (Answer Down i j) /\
  (exists z' g', F k (Got from_client j (snd x) z' g' true) /\ snd x < z' <= snd x + len (text_at x)) /\
  forall u m, F k (Source i u m) -> u = 0 /\ F k (Behalf 0 m j) /\ F k (Answer (Up 0) m m) /\ exists q r r', PO.Passed hostv (px k) (D.s_resp (jo_or (f_j (h k)))) i m q r r'.
Proof.
  intros K C. pose proof (px_runs k K) as R1. destruct (took_is c _ _ _ (rds k K) (rows_proxy _ _ _ R1) (ex_intro _ _ (XF.px_text _ _ _ R1)) (PairInst.full_proxy _ _ _ R1) (ow_waits _ _ (fo_own _ _ _ (own k K))) _ _ _ _ _ C) as (e & Ee & _ & _ & _ & _ & _ & _ & Pr).
  destruct (PairCover.served_proxy _ _ _ R1) as (_ & Sv). destruct (PairCover.there_read _ _ Ct1 (or_introl (ex_intro _ _ (ex_intro _ _ (conj R1 eq_refl)))) _ (Sv e (nth_error_In _ _ Ee))) as (q0 & z' & g' & Gt & L).
  destruct (f_asked k _ _ _ _ _ K Gt) as (x & Ei & -> & L1 & L2 & _). exists (D.e_no e), x. split; [exact Pr|]. split; [exact Ei|].
  assert (An : F k (Answer Down i (D.e_no e))) by (split; [exact K|]; unfold rsays; cbn [says gave_for]; change (option_map D.e_no (nth_error (D.s_resp (X.p_n (px k))) i) = Some (D.e_no e)); rewrite Ee; reflexivity).
  split; [exact An|]. split; [exists z', g'; split; [split; [exact K|exact Gt]|lia]|].
  intros u m (_ & S). unfold rsays in S. cbn [says] in S. destruct (r_all_passed cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex _ (dom k K) _ _ _ S) as (-> & q & r & r' & Pa). split; [reflexivity|].
  destruct (XF.iv_src _ _ (XF.px_inv _ _ _ R1) _ _ _ S) as (e1 & v & x1 & a1 & E1 & Ev & Ex1 & Ea & En). assert (e1 = e) as -> by congruence.
  destruct (r_first _ _ _ _ _ Ct1 Ct2 Nh Ex _ v (dom k K) Ev) as ([Al _ _] & _). destruct (Al _ _ Ex1) as (Li & _ & _ & Fo & _). rewrite Fo in Ea.
  split; [split; [exact K|]; unfold rsays; cbn [says]; unfold sent_for, on_conn; change (match nth_error (X.p_cs (px k)) 0 with Some u => option_map X.a_no (nth_error (X.u_att u) m) | None => None end = Some (D.e_no e)); rewrite Ev, Ea, <- En; reflexivity|].
  split; [|eauto]. destruct (nth_error (D.s_resp (jo_or (f_j (h k)))) m) as [e2|] eqn:E2; [|apply nth_error_None in E2; destruct (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Li E2))]. destruct (rd_gave _ _ _ _ _ Ct1 Ct2 Nh Ex _ (dom k K) _ _ E2) as (No & _). split; [exact K|]. unfold rsays. cbn [says gave_for].
  change (option_map D.e_no (nth_error (D.s_resp (jo_or (f_j (h k)))) m) = Some m). rewrite E2, <- No at 1. cbn. congruence.
Qed.
(** ** No response is left out *)
Lemma f_all k f : RAll cd1 cd2 hostv hj M k f -> Front_all k f. Proof. intros [X|X]; [left; exact (f_lift _ _ X)|right; exact X]. Qed.
Lemma f_stands k u i j : u = Down \/ u = Up 0 -> F k (Answer u i j) -> exists q, Stands Front_all u j q.
Proof.
  intros [->| ->] A.
  - destruct A as (K & A). pose proof (px_runs k K) as R1. change (option_map D.e_no (nth_error (D.s_resp (X.p_n (px k))) i) = Some j) in A. destruct (nth_error (D.s_resp (X.p_n (px k))) i) as [e|] eqn:Ee; [|discriminate A]. injection A as <-.
    destruct (PairCover.served_proxy _ _ _ R1) as (_ & Sv). destruct (PairCover.there_read _ _ Ct1 (or_introl (ex_intro _ _ (ex_intro _ _ (conj R1 eq_refl)))) _ (Sv e (nth_error_In _ _ Ee))) as (q & z & g & Gt & _).
    exists q, k, z, g, true. apply f_all. left. split; [exact K|exact Gt].
  - destruct (answer_stands cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex hj M Hj Do k i j A) as (q & k1 & z & g & fin & S). exists q, k1, z, g, fin. exact (f_all _ _ S).
Qed.
(** IV1292 *)
Theorem front_looked k u i a z g fin : F k (Put (Line u ToClient) i a z g fin) -> exists j q, F k (Answer u i j) /\ Did Front_all (TRDesync.Made_at (Line u ToClient, a) (Line u ToServer, q)) /\ Said Front_all (TRCommon.Answers (Line u ToClient, a) (Line u ToServer, q)).
Proof.
  intros P. assert (Du : u = Down \/ u = Up 0) by (destruct u as [|[|u]]; [auto|auto|destruct P as (_ & P); discriminate P]).
  destruct (li_gave _ (refused_lined cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex hj M Hj Do) _ _ _ _ _ _ _ P) as (j & A). destruct (f_stands k u i j Du A) as (q & S). exists j, q. split; [exact A|].
  pose proof (f_all _ _ (or_introl P)) as P'. pose proof (f_all _ _ (or_introl A)) as A'. split; [exact (D_made _ k u i j a z g fin q A' P' S)|exact (S_answer _ k u i j a z g fin q A' P' S)].
Qed.
(** So an octet of it used for another request would be a desync, whoever
    used it: the client, or the proxy. *)
Theorem front_checked k u i j a z fin p n k' q z' m : F k (Put (Line u ToClient) i a z Complete fin) -> F k (Written (Line u ToClient) z) -> F k (Answer u i j) -> a <= p < z -> n <> j ->
  Front_all k' (Put (Line u ToServer) j q z' Complete true) -> Front_all k' (Written (Line u ToServer) m) -> q < m -> TRDesync.Desync (fun d => Did Front_all d \/ d = TRDesync.Used (Line u ToClient, p) (xid u n)).
Proof.
  intros P W A Lp Ne Pq Wq Lm. destruct (front_looked _ _ _ _ _ _ _ P) as (j1 & q1 & A1 & Md & _). assert (j1 = j) as -> by (destruct A as (K & A), A1 as (_ & A1); unfold rsays in A, A1; cbn [says] in A, A1; congruence).
  assert (Du : u = Down \/ u = Up 0) by (destruct u as [|[|u]]; [auto|auto|destruct P as (_ & P); discriminate P]).
  destruct (f_stands k u i j Du A) as (q2 & S). pose proof (f_all _ _ (or_introl P)) as P'. pose proof (f_all _ _ (or_introl A)) as A'. pose proof (D_made _ k u i j a z Complete fin q2 A' P' S) as Md2. 
  assert (q2 = q) as ->.
  { destruct S as (k2 & z2 & g2 & f2 & S). destruct (li_got _ front_lined _ _ _ _ _ _ _ S) as [(_ & B)|(z3 & g3 & P3 & _)]; [destruct (B _ _ _ _ _ _ Pq)|]. destruct (li_start _ front_lined _ _ _ _ _ _ _ _ _ _ _ _ P3 Pq) as (E & _). congruence. }
  right. left. exists (Line u ToClient), a, z, TRDesync.Over, p, (Line u ToServer, q), (xid u j), (xid u n). split; [left; exact (D_whole _ k (Line u ToClient) i a z fin P' (f_all _ _ (or_introl W)) ltac:(lia))|]. split; [exact Lp|].
  split; [left; exact Md2|]. split; [left; exact (D_asked _ k' u j q z' Complete true m Pq Wq Lm (li_some _ front_lined _ _ _ _ _ _ _ Pq))|]. split; [right; reflexivity|]. intros Q. apply xid_one in Q as (_ & Q). exact (Ne (eq_sym Q)).
Qed.
End FRONT.
