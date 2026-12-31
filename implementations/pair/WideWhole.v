(** * IV1307 to IV1310 (file WideWhole): the client, nginx, and nginx have no
      desync in the sense of SD 2.0, where both programs may refuse (IV-O607)

    [RefusedWhole] is about an origin that refuses.  Here the proxy may refuse
    its client too, at any place, and what comes behind is in the execution:
    the page, the octets that are read and dropped, the closing.

    - [both_lined] (IV1307): the accounts of the client, the proxy and the
      origin are [Lined] together.  To them are added readings of no octets:
      where each server stands when it answers a request that it has not read
      to its end ([Stood_o], [Stood_p]).  That the request was put there is
      shown, not said;
    - [both_core], [both_backed], [both_safe] (IV1308): the five clauses, the
      eleven points, and no desync, with the units taken of nothing;
    - [both_right] (IV1309): each response that the client took, a page of
      either refusal too, it took for the request that the proxy answered with
      it, and the client had begun that request; if the response came from the
      origin, the origin gave it to the request that the proxy sent for that
      one;
    - [both_looked], [both_checked] (IV1310): no response on either connection
      is left out: each has the place of its request, so one octet of it used
      for another request would be a desync.

    The domain is asked of the last state alone ([BDom]): what the proxy read
    whole can be passed on, and the pages of the origin have a length.  That
    the function models do as the C programs do is a premise as before.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFServerConn HFClientConn HFConn HFXRun.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PairFacts PairSD Refused RefusedReads BothRefuse.
From IVPair Require Import PairLined ClientRun GoodText ClientOwn RefusedFacts RefusedLined RefusedStood JoinLined FrontRun RefusedPassed RefusedWhole PageAfter WideTwin WideLined WidePassed.
From IVPair Require PairInst PairCover FrontReads WholeConn RefusalSeen.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation answering := (Line (Up 0) ToClient).
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

Section FRONT.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation Ws := (wide_steps cd1 hostv).
Local Abbreviation Os := (refusing_steps cd2).
Local Abbreviation seen := (seen Ws Os).
Local Abbreviation Prun := (X.prun cd1 (zs hostv)).
Definition BDom (w : seen) : Prop := WDom cd1 cd2 hostv (f_j w).
Variables (h : nat -> seen) (M : nat).
Hypotheses (H : front_hist c Ws Os h M) (Do : BDom (h M)).
Local Abbreviation hj := (WidePassed.hj cd1 cd2 hostv h).
Local Abbreviation Hj := (hj_hist c cd1 cd2 hostv h M H).
Local Abbreviation Nn := (wide_no_nine c cd1 cd2 hostv Ct1 h M H).
Local Abbreviation F := (WUpto cd1 cd2 hostv hj M).
Local Abbreviation G := (Front_upto c Ws Os cd1 cd2 h M).
Local Abbreviation px k := (jo_px (hj k)).
Local Abbreviation nx k := (X.p_n (px k)).
Local Abbreviation ox k := (jo_or (hj k)).
Local Abbreviation own k K := (front_owns c Ws Os h M k H K).
(** Where a server stands when it has answered the request at hand. *)
Definition Stood_o (k : nat) (f : cfact) : Prop := k <= M /\ let n := len (D.s_lives (ox k)) in f = Got asking n (stood cd2 (ox k)) (stood cd2 (ox k)) SoFar true /\ exists i, F k (Answer (Up 0) i n).
Definition Stood_p (k : nat) (f : cfact) : Prop := k <= M /\ let n := len (D.s_lives (nx k)) in f = Got from_client n (stood cd1 (nx k)) (stood cd1 (nx k)) SoFar true /\ exists i, F k (Answer Down i n).
Definition Both_all : nat -> cfact -> Prop := With_hand G (fun k f => Stood_o k f \/ Stood_p k f).
Lemma b_same k f : Bare_upto cd1 cd2 (fun k => f_k (h k)) (fun k => jo_px (f_j (h k))) (fun k => jo_net (f_j (h k))) (fun k => jo_or (f_j (h k))) M k f <-> F k f.
Proof. exact (servers_same c Ws Os cd1 cd2 h M H k f). Qed.
Lemma b_lift k f : F k f -> G k f. Proof. intros X. apply b_same in X as (K & X). split; [exact K|left; exact X]. Qed.

Section TWIN.
Variables (h1 : nat -> joint (X.nginx_proxy cd1 (zs hostv)) (refusing_origin cd2)) (M1 : nat) (at_ : nat -> nat).
Hypotheses (T : Twins cd1 cd2 hostv [] hj M h1 M1 at_) (D1 : RDom cd1 cd2 hostv Free [] (h1 M1)).
Local Abbreviation bes k K := (be cd1 cd2 hostv [] hj M h1 M1 at_ T k K).
Local Abbreviation runs k K := (run1 cd1 cd2 hostv [] hj M h1 M1 at_ T D1 k K).
Local Abbreviation dom k K := (dom1 cd1 cd2 hostv h M h1 M1 at_ T D1 k K).
Local Abbreviation asked_of := (w_asked c cd1 cd2 hostv Ct1 h M H h1 M1 at_ T D1).
Lemma t_front : Lined G.
Proof.
  pose proof (wide_lined cd1 cd2 hostv [] Ct1 Ct2 Nh Ex hj M Hj Nn Do) as Ln.
  apply join_lined.
  - intros k K. exact (fo_own _ _ _ (own k K)).
  - intros k K. exact (front_goes c Ws Os _ _ (hi_step _ _ _ _ H k K)).
  - intros k K. exact (wide_reads c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H h1 M1 at_ T D1 k K).
  - intros k K. exact (w_rows cd1 cd2 hostv h M h1 M1 at_ T k K).
  - intros k K. exact (w_text cd1 cd2 hostv h M h1 M1 at_ T k K).
  - intros k K. exact (w_full cd1 cd2 hostv h M h1 M1 at_ T D1 k K).
  - exact (WholeConn.lined_same _ _ b_same Ln).
  - intros k l i a z g fin Gt. apply b_same in Gt. destruct (w_got cd1 cd2 hostv [] Ct1 Ct2 Nh Ex hj M h1 M1 at_ T D1 _ _ _ _ _ _ _ Gt) as [E|(_ & z' & P & Le & W & Q)]; [auto|right].
    exists z'. split; [apply b_same; exact P|]. split; [exact Le|]. split; [apply b_same; exact W|exact Q].
  - intros k i a z g fin (K & Gt). exact (asked_of k i a z g fin K Gt).
Qed.
(** The request that the proxy answers was begun by the client, and stands
    where the proxy stands. *)
Lemma t_begun k i j : F k (Answer Down i j) -> exists x, nth_error (starts_of (f_t (h k))) j = Some x.
Proof.
  intros (K & A). change (option_map D.e_no (nth_error (D.s_resp (nx k)) i) = Some j) in A. destruct (nth_error (D.s_resp (nx k)) i) as [e|] eqn:Ee; [|discriminate A]. injection A as <-.
  assert (Old : forall p, Prun p -> X.p_n p = X.p_n (jo_px (h1 (at_ k))) -> In e (D.s_resp (X.p_n p)) -> exists a z g, req_at cd1 (X.p_n (jo_px (h1 (at_ k)))) (D.e_no e) = Some (a, z, g, true)).
  { intros p R Ep I. destruct (PairCover.served_proxy _ _ _ R) as (_ & Sv). destruct (PairCover.there_read _ _ Ct1 (or_introl (ex_intro _ _ (ex_intro _ _ (conj R eq_refl)))) _ (Sv e I)) as (q & z & g & Gt & _). rewrite <- Ep. eauto. }
  destruct (w_octets c cd1 cd2 hostv h M H k K) as (z0 & Oz). pose proof (w_texts c cd1 cd2 hostv h M H k K) as Tx. rewrite (got_same cd1 cd2 hostv h M h1 M1 at_ T k K) in Oz.
  assert (Rd : forall a z g, req_at cd1 (X.p_n (jo_px (h1 (at_ k)))) (D.e_no e) = Some (a, z, g, true) -> exists x, nth_error (starts_of (f_t (h k))) (D.e_no e) = Some x).
  { intros a z g Gt. destruct (FrontReads.span_in cd1 (zs hostv) _ _ _ z0 Ct1 (runs k K) Tx Oz _ a z g true Gt) as (u & Eu & _). rewrite nth_error_map in Eu. destruct (nth_error (starts_of (f_t (h k))) (D.e_no e)); [eauto|discriminate Eu]. }
  destruct (bs_px _ _ _ _ _ (bes k K)) as [(Ep & R)|A].
  - destruct (Old _ (runs k K) eq_refl) as (a & z & g & Gt); [rewrite Ep; exact (nth_error_In _ _ Ee)|exact (Rd _ _ _ Gt)].
  - destruct (af_page _ _ _ _ A) as (e1 & Er & Pg). rewrite Er in Ee. apply nth_error_In in Ee. apply in_app_or in Ee as [I|[<-|[]]]; [destruct (Old _ (runs k K) eq_refl I) as (a & z & g & Gt); exact (Rd _ _ _ Gt)|].
    destruct (page_fine cd1 hostv _ e1 _ _ z0 Ct1 (runs k K) Tx Oz Pg) as (q & Eq & _). rewrite <- (ow_sent _ _ (fo_own _ _ _ (own k K))), nth_error_map in Eq. destruct (nth_error (starts_of (f_t (h k))) (D.e_no e1)); [eauto|discriminate Eq].
Qed.
Lemma t_place k x : k <= M -> nth_error (starts_of (f_t (h k))) (len (D.s_lives (nx k))) = Some x -> snd x = stood cd1 (nx k) /\ stood cd1 (nx k) <= len (c_out (f_k (h k))).
Proof.
  intros K Ei. pose proof (ow_place _ _ (fo_own _ _ _ (own k K))) as Pl. rewrite (Pl _ _ Ei). unfold stood. destruct (XF.last_split (D.s_lives (nx k))) as [Q|(ls & l & Q)]; [rewrite Q; cbn; split; [reflexivity|lia]|].
  assert (Er : rev (D.s_lives (nx k)) = l :: rev ls) by (rewrite Q, rev_app_distr; reflexivity). rewrite Er. assert (Li : len (D.s_lives (nx k)) = Datatypes.S (len ls)) by (rewrite Q, length_app; cbn; lia). rewrite Li.
  assert (Gt : req_at cd1 (nx k) (len ls) = Some (first_of cd1 l, life_end cd1 l, Complete, true)) by (unfold req_at; rewrite Q, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct (asked_of k _ _ _ _ _ K Gt) as (y & Ey & Ea & _ & _ & L & _ & Ez). split; [|exact L]. rewrite (Ez eq_refl), Ea, (Pl _ _ Ey), (NgxFacts.firstn_snoc _ _ _ Ey), map_app, concat_app, length_app. cbn. rewrite app_nil_r. reflexivity.
Qed.
Lemma t_lined : Lined Both_all.
Proof.
  apply add_hand; [exact t_front|]. intros k f [(K & -> & i & X)|(K & -> & i & X)].
  - pose proof (bes k K) as Be. destruct X as (_ & X). pose proof (bs_or _ _ _ _ _ Be) as Eo. apply (b_answer _ _ _ _ _ Be) in X. rewrite <- Eo in X. destruct (stood_put cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex (h1 (at_ k)) i (dom k K) X) as (-> & z & P & W). rewrite Eo in P, W.
    exists (Up 0). do 3 eexists. split; [reflexivity|]. split; apply b_lift; (split; [exact K|]); [apply (b_put _ _ _ _ _ Be); [discriminate|exact P]|apply (b_written _ _ _ _ _ Be); [discriminate|exact W]].
  - destruct (t_begun k i _ X) as (x & Ei). destruct (t_place k x K Ei) as (Ex1 & L). exists Down. do 3 eexists. split; [reflexivity|]. split; [|split; [exact K|right; exact L]].
    split; [exact K|]. right. cbn. split; [reflexivity|]. split; [reflexivity|]. exists x. split; [exact Ei|]. split; [symmetry; exact Ex1|reflexivity].
Qed.
(** ** Whose response it is *)
Lemma t_right k i a z g fin : k <= M -> client_facts c (f_t (h k)) (f_k (h k)) (Got to_client i a z g fin) -> exists j x, client_facts c (f_t (h k)) (f_k (h k)) (Paired Down i j) /\ nth_error (starts_of (f_t (h k))) j = Some x /\ F k (Answer Down i j) /\
  forall u m, F k (Source i u m) -> u = 0 /\ F k (Behalf 0 m j) /\ F k (Answer (Up 0) m m) /\ exists p1 q r r', Twin p1 (px k) /\ nth_error (D.s_resp (X.p_n p1)) i = nth_error (D.s_resp (nx k)) i /\ PO.Passed hostv p1 (D.s_resp (ox k)) i m q r r'.
Proof.
  intros K C. pose proof (bes k K) as Be. pose proof (runs k K) as R1.
  destruct (took_is c _ _ _ (wide_reads c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H h1 M1 at_ T D1 k K) (w_rows cd1 cd2 hostv h M h1 M1 at_ T k K) (w_text cd1 cd2 hostv h M h1 M1 at_ T k K) (w_full cd1 cd2 hostv h M h1 M1 at_ T D1 k K) (ow_waits _ _ (fo_own _ _ _ (own k K))) _ _ _ _ _ C) as (e & Ee & _ & _ & _ & _ & _ & _ & Pr).
  assert (An : F k (Answer Down i (D.e_no e))) by (split; [exact K|]; change (option_map D.e_no (nth_error (D.s_resp (nx k)) i) = Some (D.e_no e)); rewrite Ee; reflexivity).
  destruct (t_begun k i _ An) as (x & Ei). exists (D.e_no e), x. split; [exact Pr|]. split; [exact Ei|]. split; [exact An|].
  intros u m (_ & S). apply (b_source _ _ _ _ _ Be) in S. change (In (i, Some (u, m)) (X.p_src (jo_px (h1 (at_ k))))) in S. destruct (r_all_passed cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex _ (dom k K) _ _ _ S) as (-> & q & r & r' & Pa). split; [reflexivity|].
  destruct (XF.iv_src _ _ (XF.px_inv _ _ _ R1) _ _ _ S) as (e1 & v & x1 & a1 & E1 & Ev & Ex1 & Ea & En).
  assert (Tw : Twin (jo_px (h1 (at_ k))) (px k) /\ nth_error (D.s_resp (nx k)) i = Some e1).
  { destruct (bs_px _ _ _ _ _ Be) as [(Ep & _)|A]; [rewrite <- Ep; split; [apply twin_refl|exact E1]|]. split; [exact (af_twin _ _ _ _ A)|]. destruct (af_page _ _ _ _ A) as (e2 & -> & _). rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact E1. }
  destruct Tw as (Tw & E1'). assert (e1 = e) as -> by congruence.
  destruct (r_first _ _ _ _ _ Ct1 Ct2 Nh Ex _ v (dom k K) Ev) as ([Al _ _] & _). destruct (Al _ _ Ex1) as (Li & _ & _ & Fo & _). rewrite Fo in Ea.
  split; [split; [exact K|]; apply (b_behalf _ _ _ _ _ Be); unfold rsays; cbn [says]; unfold sent_for, on_conn; rewrite Ev, Ea, <- En; reflexivity|].
  split; [|exists (jo_px (h1 (at_ k))), q, r, r'; split; [exact Tw|]; split; [congruence|]; rewrite <- (bs_or _ _ _ _ _ Be); exact Pa].
  split; [exact K|]. apply (b_answer _ _ _ _ _ Be). unfold rsays. cbn [says gave_for]. destruct (nth_error (D.s_resp (jo_or (h1 (at_ k)))) m) as [e2|] eqn:E2; [|apply nth_error_None in E2; lia]. destruct (rd_gave _ _ _ _ _ Ct1 Ct2 Nh Ex _ (dom k K) _ _ E2) as (No & _). cbn. rewrite <- No. reflexivity.
Qed.
(** ** No response is left out *)
Lemma t_stands k u i j : u = Down \/ u = Up 0 -> F k (Answer u i j) -> exists q, Stands Both_all u j q.
Proof.
  intros Du A. pose proof A as (K & A0). pose proof (bes k K) as Be.
  assert (Rd : forall q z g fin l, F k (Got l j q z g fin) -> l = Line u ToServer -> exists q, Stands Both_all u j q) by (intros q z g fin l Q ->; exists q, k, z, g, fin; left; exact (b_lift _ _ Q)).
  destruct Du as [->| ->].
  - destruct (nth_error (D.s_lives (nx k)) j) as [l|] eqn:El; [refine (Rd (first_of cd1 l) (life_end cd1 l) Complete true from_client (conj K _) eq_refl); change (req_at cd1 (nx k) j = Some (first_of cd1 l, life_end cd1 l, Complete, true)); unfold req_at; rewrite El; reflexivity|].
    assert (Q : j = len (D.s_lives (nx k))).
    { apply nth_error_None in El. change (option_map D.e_no (nth_error (D.s_resp (nx k)) i) = Some j) in A0. destruct (nth_error (D.s_resp (nx k)) i) as [e|] eqn:Ee; [|discriminate A0]. injection A0 as <-.
      assert (Old : In e (D.s_resp (X.p_n (jo_px (h1 (at_ k))))) -> D.e_no e <= len (D.s_lives (X.p_n (jo_px (h1 (at_ k)))))).
      { intros I. destruct (PairCover.served_proxy _ _ _ (runs k K)) as (_ & Sv). destruct (Sv e I) as [L|(Q & _)]; lia. }
      destruct (bs_px _ _ _ _ _ Be) as [(Ep & _)|Af]; [rewrite Ep in Old; specialize (Old (nth_error_In _ _ Ee)); change (jo_px (f_j (h k))) with (px k) in *; lia|].
      pose proof (tw_lives _ _ (af_twin _ _ _ _ Af)) as Lv. destruct (af_page _ _ _ _ Af) as (e1 & Er & Pg). rewrite Er in Ee. apply nth_error_In in Ee. rewrite Lv in *. apply in_app_or in Ee as [I|[<-|[]]]; [specialize (Old I); lia|exact (pg_no _ _ _ Pg)]. }
    exists (stood cd1 (nx k)), k, (stood cd1 (nx k)), SoFar, true. right. right. split; [exact K|]. cbv zeta. rewrite <- Q. split; [reflexivity|eauto].
  - destruct (nth_error (D.s_lives (ox k)) j) as [l|] eqn:El; [refine (Rd (first_of cd2 l) (life_end cd2 l) Complete true asking (conj K _) eq_refl); change (req_at cd2 (ox k) j = Some (first_of cd2 l, life_end cd2 l, Complete, true)); unfold req_at; rewrite El; reflexivity|].
    assert (Q : j = len (D.s_lives (ox k))).
    { apply nth_error_None in El. change (option_map D.e_no (nth_error (D.s_resp (ox k)) i) = Some j) in A0. destruct (nth_error (D.s_resp (ox k)) i) as [e|] eqn:Ee; [|discriminate A0]. injection A0 as <-.
      pose proof (bs_or _ _ _ _ _ Be) as Eo. rewrite <- Eo in Ee, El |- *. pose proof (number_there cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex _ i e (dom k K) Ee). lia. }
    exists (stood cd2 (ox k)), k, (stood cd2 (ox k)), SoFar, true. right. left. split; [exact K|]. cbv zeta. rewrite <- Q. split; [reflexivity|eauto].
Qed.
End TWIN.
Local Abbreviation Tw := (beside_dom cd1 cd2 hostv [] hj M Hj Nn Do).
(** IV1307 *)
Theorem both_lined : Lined Both_all.
Proof. destruct Tw as (h1 & M1 & at_ & T & D1). exact (t_lined h1 M1 at_ T D1). Qed.
(** IV1308 *)
Theorem both_core : TRCommon.Core (Said Both_all). Proof. exact (core_lined _ both_lined). Qed.
Theorem both_backed : TRTwice.Backed (Said Both_all) (Did Both_all). Proof. exact (backed_lined _ both_lined). Qed.
Theorem both_safe : ~ TRUnits.Desync_u (Did Both_all) (Took_all Both_all) (Unsent_all Both_all). Proof. exact (no_desync_lined _ both_lined). Qed.
Corollary both_no_desync : ~ TRDesync.Desync (Did Both_all).
Proof. intros X. apply both_safe. apply TRUnits.desync_u_is. left. exact X. Qed.
(** IV1309 *)
Theorem both_right k i a z g fin : k <= M -> client_facts c (f_t (h k)) (f_k (h k)) (Got to_client i a z g fin) -> exists j x, client_facts c (f_t (h k)) (f_k (h k)) (Paired Down i j) /\ nth_error (starts_of (f_t (h k))) j = Some x /\ F k (Answer Down i j) /\
  forall u m, F k (Source i u m) -> u = 0 /\ F k (Behalf 0 m j) /\ F k (Answer (Up 0) m m) /\ exists p1 q r r', Twin p1 (px k) /\ nth_error (D.s_resp (X.p_n p1)) i = nth_error (D.s_resp (nx k)) i /\ PO.Passed hostv p1 (D.s_resp (ox k)) i m q r r'.
Proof. destruct Tw as (h1 & M1 & at_ & T & D1). exact (t_right h1 M1 at_ T D1 k i a z g fin). Qed.
Lemma f_all k f : F k f -> Both_all k f. Proof. intros X. left. exact (b_lift _ _ X). Qed.
Lemma f_stands k u i j : u = Down \/ u = Up 0 -> F k (Answer u i j) -> exists q, Stands Both_all u j q.
Proof. destruct Tw as (h1 & M1 & at_ & T & D1). exact (t_stands h1 M1 at_ T D1 k u i j). Qed.
(** IV1310 *)
Theorem both_looked k u i a z g fin : F k (Put (Line u ToClient) i a z g fin) -> exists j q, F k (Answer u i j) /\ Did Both_all (TRDesync.Made_at (Line u ToClient, a) (Line u ToServer, q)) /\ Said Both_all (TRCommon.Answers (Line u ToClient, a) (Line u ToServer, q)).
Proof.
  intros P. assert (Du : u = Down \/ u = Up 0) by (destruct u as [|[|u]]; [auto|auto|destruct P as (_ & P); discriminate P]).
  destruct (li_gave _ (wide_lined cd1 cd2 hostv [] Ct1 Ct2 Nh Ex hj M Hj Nn Do) _ _ _ _ _ _ _ P) as (j & A). destruct (f_stands k u i j Du A) as (q & S). exists j, q. split; [exact A|].
  pose proof (f_all _ _ P) as P'. pose proof (f_all _ _ A) as A'. split; [exact (D_made _ k u i j a z g fin q A' P' S)|exact (S_answer _ k u i j a z g fin q A' P' S)].
Qed.
(** So an octet of it used for another request would be a desync, whoever
    used it: the client, or the proxy. *)
Theorem both_checked k u i j a z fin p n k' q z' m : F k (Put (Line u ToClient) i a z Complete fin) -> F k (Written (Line u ToClient) z) -> F k (Answer u i j) -> a <= p < z -> n <> j ->
  Both_all k' (Put (Line u ToServer) j q z' Complete true) -> Both_all k' (Written (Line u ToServer) m) -> q < m -> TRDesync.Desync (fun d => Did Both_all d \/ d = TRDesync.Used (Line u ToClient, p) (xid u n)).
Proof.
  intros P W A Lp Ne Pq Wq Lm. destruct (both_looked _ _ _ _ _ _ _ P) as (j1 & q1 & A1 & Md & _). assert (j1 = j) as -> by (destruct A as (K & A), A1 as (_ & A1); unfold wsays in A, A1; cbn [says] in A, A1; congruence).
  assert (Du : u = Down \/ u = Up 0) by (destruct u as [|[|u]]; [auto|auto|destruct P as (_ & P); discriminate P]).
  destruct (f_stands k u i j Du A) as (q2 & S). pose proof (f_all _ _ P) as P'. pose proof (f_all _ _ A) as A'. pose proof (D_made _ k u i j a z Complete fin q2 A' P' S) as Md2. 
  assert (q2 = q) as ->.
  { destruct S as (k2 & z2 & g2 & f2 & S). destruct (li_got _ both_lined _ _ _ _ _ _ _ S) as [(_ & B)|(z3 & g3 & P3 & _)]; [destruct (B _ _ _ _ _ _ Pq)|]. destruct (li_start _ both_lined _ _ _ _ _ _ _ _ _ _ _ _ P3 Pq) as (E & _). congruence. }
  right. left. exists (Line u ToClient), a, z, TRDesync.Over, p, (Line u ToServer, q), (xid u j), (xid u n). split; [left; exact (D_whole _ k (Line u ToClient) i a z fin P' (f_all _ _ W) ltac:(lia))|]. split; [exact Lp|].
  split; [left; exact Md2|]. split; [left; exact (D_asked _ k' u j q z' Complete true m Pq Wq Lm (li_some _ both_lined _ _ _ _ _ _ _ Pq))|]. split; [right; reflexivity|]. intros Q. apply xid_one in Q as (_ & Q). exact (Ne (eq_sym Q)).
Qed.
End FRONT.
