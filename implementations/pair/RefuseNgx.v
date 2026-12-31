(** * IV1376-IV1378 (file RefuseNgx): nginx + nginx where both may refuse a
      request, in the interface of SD 2.1

    The client of RFC 9112, nginx as a proxy and nginx as an origin, either of
    which may refuse a request with any rule and at any place ([WideWhole]).
    [WideWhole.both_safe] has that there is no desync of SD 2.0.

    - [refused_b], [rule_b]: a connection on which a request was refused is
      read by the rule [refusing]; any other by [QARead.std], as before;
    - [both_rightly] (IV1376): what the proxy drew each octet from, and what it
      sent each request for, step by step, is a record that the account keeps;
    - [near_run] (IV1377): each of the two connections is an execution of
      [TRPart1.PRun];
    - [both_link] (IV1378): with the proxy between them they are an execution
      of [TRLink.JRun], with everything on record as it was step by step, and
      without a desync of SD 2.1; each octet that the client used for a request
      has its sources, and the origin made these for the same request;
    - [both_verdicts]: the verdict of SD 2.0, which does not rest on that, and
      the one of SD 2.1.

    [Kept_b] asks what [PartWhole.Kept] does: that a connection that is used
    again could be kept open.  The execution does not say which octets of a
    refused request nginx had read: the log has none ([Shown_b]).  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp Response RRole HFContext HFOctets HFServerRead HFClientRead HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyOctets.
From DMJoint Require BodyFacts.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PairFacts PairSD PartRead Refused RefusedReads BothRefuse.
From IVPair Require Import PairLined ClientRun GoodText ClientOwn RefusedFacts RefusedLined RefusedStood JoinLined FrontRun RefusedPassed RefusedWhole PageAfter WideTwin WideLined WidePassed WideWhole ConnSide PledgeSame OneConn OverConn OverText OverNgx PartRun PartSeen PartFull PartText PartConn PartHeld RefuseRun RefuseConn RefuseTurn RefuseFirm RefuseSeen ConnDrawn PartLink.
From FvHttp Require TRCommon TRUnits TROrigin TRRelay TRLink TRLinks TRMade1 TRPart1 TRHop TRDesync QARead QABound HFXInst HFXOctets.
From IVPair Require PartWhole PairInst PairCover PartNgx ClientTold WholeConn ClientTexts.
From DMNgxProxy Require NgxProxyWide.
From IVDelta Require Import DeltaSerial.
Module X := DMNgxProxy.NgxProxy.
Module XO := DMNgxProxy.NgxProxyOctets.
Module V := FvHttp.TRPart1.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).


Section FRONT.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation Ws := (wide_steps cd1 hostv).
Local Abbreviation Os := (refusing_steps cd2).
Local Abbreviation seen := (seen Ws Os).
Variables (h : nat -> seen) (M : nat).
Hypotheses (H : front_hist c Ws Os h M) (Do : BDom cd1 cd2 hostv (h M)).
Local Abbreviation hj := (WidePassed.hj cd1 cd2 hostv h).
Local Abbreviation Hj := (hj_hist c cd1 cd2 hostv h M H).
Local Abbreviation px k := (jo_px (hj k)).
Local Abbreviation ox k := (jo_or (hj k)).
Local Abbreviation nx k := (X.p_n (px k)).
Local Abbreviation tr k := (f_t (h k)).
Local Abbreviation cl k := (f_k (h k)).
Local Abbreviation own k K := (front_owns c Ws Os h M k H K).
Local Abbreviation A := (Both_all c cd1 cd2 hostv h M).
Local Abbreviation G := (Front_upto c Ws Os cd1 cd2 h M).
Local Abbreviation F := (WUpto cd1 cd2 hostv hj M).
Local Abbreviation Lb := (both_lined c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do).
Local Abbreviation srv := (RefuseTurn.srv cd1 cd2 hostv h).
Local Abbreviation whose := (put_is c cd1 cd2 hostv h M H).
Local Abbreviation mine := (put_mine c cd1 cd2 hostv h M).
Local Abbreviation lift := (lift_f c cd1 cd2 hostv h M H).
Local Abbreviation resp := (resp_is c cd1 cd2 hostv h M H).
Local Abbreviation numb k := (len (taken_of (tr k))).
Local Abbreviation asked_by := (RefuseSeen.asked_by cd1 cd2 hostv h M).

(** ** What was taken, and what for, on record *)
Definition made_b (p k : nat) : bool := p <? len (texts (D.s_resp (X.p_n (px k)))).
Definition drawn_b (k : nat) : list (nat * (unit * nat)) := match k with 0 => [] | S k' => drawn (px k') (px (S k')) end.
Definition taken_b (p : nat) : option (list (nat * (unit * nat))) := option_map drawn_b (PartWhole.first_at (made_b p) (S M)).
Definition sent_b (j : nat) : option (TROrigin.Origin nat) := option_map (@TROrigin.ClientRequest nat) (sent_for (px M) 0 j).

Section TWIN.
Variables (h1 : nat -> joint (X.nginx_proxy cd1 (zs hostv)) (refusing_origin cd2)) (M1 : nat) (at_ : nat -> nat).
Hypotheses (T : Twins cd1 cd2 hostv [] hj M h1 M1 at_) (D1 : RDom cd1 cd2 hostv Free [] (h1 M1)).
Local Abbreviation bes k K := (be cd1 cd2 hostv [] hj M h1 M1 at_ T k K).
Local Abbreviation runs k K := (run1 cd1 cd2 hostv [] hj M h1 M1 at_ T D1 k K).
Lemma px_goes k : k < M -> px (S k) = px k \/ Ws (px k) (px (S k)).
Proof. intros K. pose proof (hi_step _ _ _ _ Hj k K) as St. destruct St; cbn [jo_px]; auto. Qed.
(** The octets that are new at a step: they are of a response for which
    something was taken in that step, or the page of the proxy itself. *)
Lemma step_took k p u y q : S k <= M -> len (texts (D.s_resp (X.p_n (px k)))) <= p < len (texts (D.s_resp (X.p_n (px (S k))))) -> In (u, (y, q)) (drawn (px k) (px (S k))) ->
  exists i m v r, In (i, Some (u, m)) (X.p_src (px (S k))) /\ In_resp (X.p_n (px (S k))) i p /\ nth_error (X.p_cs (px (S k))) u = Some v /\ nth_error (X.u_rd v) m = Some r /\ XO.Holds v r q /\ q < len (X.u_got v).
Proof.
  intros K Lp I. assert (K0 : k <= M) by lia. destruct (px_goes k K) as [E|St]; [rewrite E in Lp; lia|]. destruct (bs_px _ _ _ _ _ (bes k K0)) as [(_ & R)|Af].
  - destruct (refuse_or cd1 hostv _ _ R (wide_no_nine c cd1 cd2 hostv Ct1 h M H k K0 R) St) as [P|Af].
    + destruct (step_drawn cd1 (zs hostv) _ _ p u y q R P Lp I) as (i & m & v & r & X1 & X2 & X3 & X4 & X5). destruct (drawn_there _ _ _ _ _ _ _ R P I) as (v' & X6 & X7). rewrite X3 in X6. injection X6 as <-. exists i, m, v, r. auto 8.
    + exfalso. apply in_drawn in I. destruct (tw_conns _ _ (af_twin _ _ _ _ Af)) as (Ln & Rs). unfold used_at in I. destruct (nth_error (X.p_cs (px k)) u) as [v|] eqn:Ev; [destruct (Rs _ _ Ev) as (v' & Ev' & _ & _ & _ & Eu & _); rewrite Ev', Eu in I; lia|].
      assert (Q : nth_error (X.p_cs (px (S k))) u = None) by (apply nth_error_None; rewrite Ln; apply nth_error_None; exact Ev). rewrite Q in I. lia.
  - exfalso. destruct (W.refusal_stays _ _ _ _ St (af_ref _ _ _ _ Af)) as (_ & _ & Fr & _). rewrite (NR.fr_resp _ _ Fr) in Lp. lia.
Qed.
Lemma later_none k u v : k <= M -> nth_error (X.p_cs (px k)) (S u) = Some v -> X.u_got v = [].
Proof.
  intros K Ev. pose proof (dom1 cd1 cd2 hostv h M h1 M1 at_ T D1 k K) as Dk. assert (Rs : W.Rests (X.p_cs (jo_px (h1 (at_ k)))) (X.p_cs (px k))) by (destruct (bs_px _ _ _ _ _ (bes k K)) as [(-> & _)|Af]; [apply W.rests_refl|exact (tw_conns _ _ (af_twin _ _ _ _ Af))]).
  destruct Rs as (Ln & Rs). destruct (nth_error (X.p_cs (jo_px (h1 (at_ k)))) (S u)) as [w|] eqn:Ew; [|exfalso; apply nth_error_None in Ew; assert (S u < len (X.p_cs (px k))) by (apply nth_error_Some; congruence); lia].
  destruct (Rs _ _ Ew) as (v' & Ev' & _ & _ & Eg & _). rewrite Ev in Ev'. injection Ev' as <-. rewrite Eg. exact (r_later_empty cd1 cd2 hostv Free [] _ _ _ Dk Ew).
Qed.
Lemma t_rightly nd : (forall m, (exists k, A k (Written to_client m)) <-> m <= nd) -> Rightly A nd taken_b sent_b.
Proof.
  intros Wr. constructor.
  - intros p Lp. assert (Md : made_b p M = true).
    { unfold made_b. apply Nat.ltb_lt. destruct (proj2 (Wr nd) (le_n _)) as (k & Wk). apply (back_g c cd1 cd2 hostv h M H _ Down) in Wk as (K & Wk); [|exact Logic.I].
      pose proof (stays_wire c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H h1 M1 at_ T D1 Down (or_introl eq_refl) k K) as Q1. pose proof (srv_wire cd1 cd2 hostv h M h1 M1 at_ T D1 Down (or_introl eq_refl)) as Q2. cbn [RefuseTurn.srv] in Q1, Q2. assert (Q3 : nd <= len (D.s_wire (X.p_n (px k)))) by exact Wk. lia. }
    unfold taken_b. destruct (PartWhole.first_at (made_b p) (S M)) as [k|] eqn:E; [|rewrite (proj1 (PartWhole.first_none _ _) E M (le_n _)) in Md; discriminate Md].
    apply PartWhole.first_some in E as (K & Y & Nf). exists (drawn_b k). split; [reflexivity|]. intros u y q I. destruct k as [|k]; [destruct I|]. cbn [drawn_b] in I. assert (K1 : S k <= M) by lia.
    pose proof (Nf k (le_n _)) as Lo. unfold made_b in Lo, Y. apply Nat.ltb_ge in Lo. apply Nat.ltb_lt in Y. destruct (step_took k p u y q K1 (conj Lo Y) I) as (i & m & v & r & Is & (Li & Lr) & Ev & Er & Hr & Lg).
    assert (u = 0) as ->. { destruct u as [|u]; [reflexivity|]. rewrite (later_none (S k) u v K1 Ev) in Lg. cbn in Lg. lia. } split; [reflexivity|].
    destruct (nth_error (D.s_resp (X.p_n (px (S k)))) i) as [e|] eqn:Ee; [|apply nth_error_None in Ee; lia].
    exists (S k), i, m, (X.r_beg r), (XO.rd_to v r), (match X.r_end r with Some _ => Complete | None => if X.u_open v then SoFar else GivenUp end), (X.r_fin r). split; [|split; [|split]].
    + do 4 eexists. split; [|exact Lr]. apply (resp _ Down); [auto|]. split; [exact K1|]. cbn [RefuseTurn.srv]. unfold resp_at. rewrite Ee. reflexivity.
    + apply lift. split; [exact K1|exact Is].
    + apply lift. split; [exact K1|]. unfold wsays. cbn [says got]. unfold on_conn, rd_at. rewrite Ev, Er. cbn [option_map]. unfold XO.rd_to. destruct (X.r_end r); reflexivity.
    + exact Hr.
  - intros k j a z P. apply whose in P as [((K & P) & _)|(Q & _)]; [|discriminate Q]. unfold wsays in P. cbn [says put] in P. unfold on_conn, att_at in P. destruct (nth_error (X.p_cs (px k)) 0) as [v|] eqn:Ev; [|discriminate P]. destruct (nth_error (X.u_att v) j) as [b|] eqn:Eb; [|discriminate P].
    assert (Bh : wsays cd1 cd2 hostv (hj k) (Behalf 0 j (X.a_no b))) by (unfold wsays; cbn [says]; unfold sent_for, on_conn; rewrite Ev, Eb; reflexivity).
    apply (b_behalf _ _ _ _ _ (bes k K)) in Bh. pose proof (to_last cd1 cd2 hostv Ct1 Ct2 Nh Ex h M h1 M1 at_ T D1 k (Behalf 0 j (X.a_no b)) K eq_refl Bh) as Bm.
    exists (X.a_no b), M. split; [|split].
    + apply (b_behalf _ _ _ _ _ (bes M (le_n M))) in Bm. unfold wsays in Bm. cbn [says] in Bm. unfold sent_b. rewrite Bm. reflexivity.
    + apply lift. split; [apply le_n|]. exact (proj2 (b_behalf _ _ _ _ _ (bes M (le_n M)) _ _ _) Bm).
    + unfold RefusedFacts.rsays in Bm. cbn [says] in Bm. unfold sent_for, on_conn in Bm. destruct (nth_error (X.p_cs (jo_px (h1 (at_ M)))) 0) as [v1|] eqn:Ev1; [|discriminate Bm]. destruct (nth_error (X.u_att v1) j) as [b1|] eqn:Eb1; [|discriminate Bm]. injection Bm as En.
      destruct (XF.px_request _ _ _ _ _ _ _ (runs M (le_n M)) Ev1 Eb1) as ((l & o & El & _) & _). rewrite En in El.
      assert (Elw : nth_error (D.s_lives (X.p_n (px M))) (X.a_no b) = Some l) by (destruct (bs_px _ _ _ _ _ (bes M (le_n M))) as [(<- & _)|Af]; [exact El|rewrite (tw_lives _ _ (af_twin _ _ _ _ Af)); exact El]).
      assert (Gt : req_at cd1 (X.p_n (px M)) (X.a_no b) = Some (first_of cd1 l, BodyFacts.life_end cd1 l, Complete, true)) by (unfold req_at; rewrite Elw; reflexivity).
      destruct (w_asked c cd1 cd2 hostv Ct1 h M H h1 M1 at_ T D1 M _ _ _ _ _ (le_n M) Gt) as (x & Ex1 & _). exists M. do 2 eexists. exact (mine M _ x (le_n M) Ex1).
Qed.
End TWIN.
(** IV1376 *)
Theorem both_rightly nd : (forall m, (exists k, A k (Written to_client m)) <-> m <= nd) -> Rightly A nd taken_b sent_b.
Proof. destruct (beside_dom cd1 cd2 hostv [] hj M Hj (wide_no_nine c cd1 cd2 hostv Ct1 h M H) Do) as (h1 & M1 & at_ & T & D1). exact (t_rightly h1 M1 at_ T D1 nd). Qed.

(** ** One connection *)
(** A server answers a request that it has not taken only when it refuses it. *)
Definition refused_b (u : conn) : bool := existsb (fun e => D.e_no e =? taken_n (srv M u)) (D.s_resp (srv M u)).
Definition engaged (u : conn) : nat := if refused_b u then S (taken_n (srv M u)) else taken_n (srv M u).
Definition rule_b (u : conn) (sc : scfg) : FvHttp.QARead.rule := if refused_b u then refusing (FvHttp.QARead.std sc) else FvHttp.QARead.std sc.
Lemma rule_solid u sc : FvHttp.QABound.Solid (rule_b u sc).
Proof. unfold rule_b. destruct (refused_b u); [apply refusing_solid|]; exact (FvHttp.QABound.solid_std sc). Qed.
(** What the execution [t] has of the connection.  Of a refused request no
    octet is said to be read; which were, nginx does not say in the facts. *)
Definition Shown_b (cc : ccfg) (sc : scfg) (u : conn) (qu : list (request * bytes)) (t : list V.tev) : Prop :=
  if refused_b u then exists q w, nth_error qu (taken_n (srv M u)) = Some (q, w) /\ Refused_as cc sc A u qu (taken_n (srv M u)) 0 q w t
  else exists d0, Full_seen (FvHttp.QARead.std sc) cc sc A u t d0.
Lemma shown_used cc sc u qu t p i : Shown_b cc sc u qu t -> V.Ptakes t p i <-> Used_c A u tt p i.
Proof.
  unfold Shown_b. destruct (refused_b u); [|intros (d0 & Fs); exact (fu_used _ _ _ _ _ _ _ Fs p i)]. intros (q & w & _ & [_ (st & t0 & d0 & -> & Fs)]). rewrite sw_use, (fu_used _ _ _ _ _ _ _ Fs p i).
  split; intros (k & j & a & z & g & fin & X & L & Y); exists k, j, a, z, g, fin; (split; [|split; [exact L|]]); try (apply held_same in X; [exact X|discriminate]); try (apply held_same in Y; [exact Y|discriminate]); left; assumption.
Qed.
(** IV1377 *)
Theorem near_run cc sc u qu : u = Down \/ u = Up 0 -> c_persist cc = true -> k_persist sc = true -> k_lv sc = Must -> asked_by u qu -> Keeps_part (k_proxy sc) qu (engaged u) (D.s_resp (srv M u)) ->
  exists w1 w2 b, V.PRun (rule_b u sc) cc sc (w1 ++ w2) b /\ Fits A (V.engine_part (rule_b u sc) cc sc) u (w1 ++ w2) (Hp.wrote_ (V.pconn (w1 ++ w2))) /\ Shown_b cc sc u qu (w1 ++ w2) /\
  FvHttp.TRMade1.labels (V.bare w1) = [] /\ HFXInst.begun (V.pconn w2) = [] /\ Hp.wrote_ (V.pconn (w1 ++ w2)) = len (HFXOctets.ins HFXOctets.ToClient (V.pconn (w1 ++ w2))).
Proof.
  intros Nu Pc Pd Lv As Ke. pose proof (both_firm c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do u Nu) as Fm. destruct (near_seen c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do u qu Nu As) as (m & pa & So). cbv zeta in So. unfold engaged, rule_b, Shown_b in *.
  destruct So as [(Fo & So)|(_ & (i & e & Ne & No) & One & q & w & N & So)].
  - assert (Rf : refused_b u = false).
    { unfold refused_b. destruct (existsb _ _) eqn:E; [|reflexivity]. apply existsb_exists in E as (e & I & Q). apply Nat.eqb_eq in Q. pose proof (Fo e I). lia. }
    rewrite Rf in *. pose proof (FvHttp.QABound.solid_std sc) as Sd.
    destruct (conn_part cc sc _ u M qu _ _ _ m _ pa Pc Pd Lv Lb Fm Ke So) as (t1 & t2 & t & b & R0 & R & (ll & v & _ & Sh) & Fs & _). pose proof (fits_part _ _ _ Sd A u Lb Fm _ _ R0 (fu_seen _ _ _ _ _ _ _ Fs) _ _ R Fs) as Ft.
    destruct (PartWhole.full_cut _ _ _ _ _ _ _ _ _ _ Sh) as (w1 & w2 & -> & C1 & C2). destruct (PartWhole.shown_cut _ _ _ _ _ _ _ _ (sf_old _ _ _ _ _ _ _ _ _ _ Sh)) as (_ & _ & A3). rewrite (proj1 (fu_same _ _ _ _ _ _ _ Fs)) in A3.
    exists w1, w2, b. split; [exact R|]. split; [exact Ft|]. split; [eauto|]. auto.
  - assert (Rf : refused_b u = true) by (unfold refused_b; apply existsb_exists; exists e; split; [exact (nth_error_In _ _ Ne)|apply Nat.eqb_eq; exact No]).
    rewrite Rf in *. destruct (conn_refused cc sc A u M qu _ _ 0 _ m _ pa q w Pc Pd Lv Lb Fm N ltac:(lia) Ke So One) as (w1 & w2 & b & R & Ra & Ft & C1 & C2 & A3). exists w1, w2, b. split; [exact R|]. split; [exact Ft|]. split; [eauto|]. auto.
Qed.

Lemma engaged_most u qu : u = Down \/ u = Up 0 -> asked_by u qu -> engaged u <= len qu.
Proof.
  intros Nu As. destruct (near_seen c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do u qu Nu As) as (m & pa & So). cbv zeta in So. unfold engaged. destruct So as [(Fo & So)|(_ & _ & _ & q & w & _ & So)].
  - assert (Rf : refused_b u = false) by (unfold refused_b; destruct (existsb _ _) eqn:E; [|reflexivity]; apply existsb_exists in E as (e & I & Q); apply Nat.eqb_eq in Q; pose proof (Fo e I); lia). rewrite Rf. exact (so_most _ _ _ _ _ _ _ _ _ _ So).
  - pose proof (so_most _ _ _ _ _ _ _ _ _ _ So). destruct (refused_b u); lia.
Qed.

(** ** The two, with the proxy between them *)
Record Kept_b (cc cu : ccfg) (sc su : scfg) (qd qu : list (request * bytes)) : Prop := mkKeptB {
  kb_down : c_persist cc = true /\ k_persist sc = true /\ k_lv sc = Must;
  kb_up : c_persist cu = true /\ k_persist su = true /\ k_lv su = Must;
  kb_asked : asked_by Down qd /\ asked_by (Up 0) qu;
  kb_texts : Keeps_part (k_proxy sc) qd (engaged Down) (D.s_resp (srv M Down)) /\ Keeps_part (k_proxy su) qu (engaged (Up 0)) (D.s_resp (srv M (Up 0))) }.
(** IV1378 *)
Theorem both_link cc cu sc su qd qu : Kept_b cc cu sc su qd qu -> let EA := V.engine_part (rule_b Down sc) cc sc in let EB := V.engine_part (rule_b (Up 0) su) cu su in exists t : list (TRLink.jev EA EB),
  TRLink.JRun EA EB t /\ TRLink.On_record EA EB t /\ ~ TRLink.Link_desync EA EB t /\ TRCommon.Core (TRLink.Link_facts EA EB t) /\
  Shown_b cc sc Down qd (TRLink.dn EA EB t) /\ Shown_b cu su (Up 0) qu (TRLink.ups EA EB 0 t) /\ (forall u, TRLink.ups EA EB (S u) t = []) /\
  (forall x p r, TRLink.Rec_of EA EB t x p r <-> p < Hp.wrote_ (V.pconn (TRLink.dn EA EB t)) /\ r = taken_b p) /\
  (forall u j r, TRLink.Sent_as EA EB t u j r <-> u = 0 /\ (exists k a z, A k (Put asking j a z Complete true)) /\ r = sent_b j) /\
  forall p i, Used_c A Down tt p i -> exists l, TRLink.Rec_of EA EB t tt p (Some l) /\ taken_b p = Some l /\ forall u y q, In (u, (y, q)) l -> u = 0 /\ exists q' j,
    TRRelay.s_for (TRLink.g_side EB (TRLink.ups EA EB 0 t)) y q q' /\ TRRelay.s_deeds (TRLink.g_side EB (TRLink.ups EA EB 0 t)) (TRDesync.Asked q' j) /\ TRLink.Sent_as EA EB t 0 j (Some (TROrigin.ClientRequest i)) /\ sent_b j = Some (TROrigin.ClientRequest i).
Proof.
  intros [(P1 & P2 & P3) (P4 & P5 & P6) (As1 & As2) (K1 & K2)] EA EB.
  destruct (near_run cc sc Down qd (or_introl eq_refl) P1 P2 P3 As1 K1) as (w1 & w2 & b & R & Qd & S1 & C1 & C2 & _). destruct (near_run cu su (Up 0) qu (or_intror eq_refl) P4 P5 P6 As2 K2) as (w3 & w4 & b' & R' & Qu & S2 & _ & _ & Al).
  set (nd := Hp.wrote_ (V.pconn (w1 ++ w2))) in *. set (nu := Hp.wrote_ (V.pconn (w3 ++ w4))) in *. pose proof (both_rightly nd (ft_wrote _ _ _ _ _ Qd)) as Rt.
  assert (Am : forall x p, p < nu -> TRLink.g_came EB (w3 ++ w4) x p) by (intros x p Lp; cbn [TRLink.g_came V.engine_part EB]; rewrite Al in Lp; exact Lp).
  pose proof (PartWhole.part_unmade _ _ _ _ _ _ R C1) as Um. pose proof (PartWhole.part_unasked (rule_b Down sc) cc sc w1 _ C2) as Ua. pose proof (V.part_lawful _ cc sc (rule_solid Down sc)) as LA. pose proof (V.part_lawful _ cu su (rule_solid (Up 0) su)) as LB.
  assert (Rn := one_run EA EB LA LB A Lb w1 w2 (w3 ++ w4) nd nu Qd Qu Um Ua Am _ _ Rt). assert (Or := one_record EA EB LA LB A Lb w1 w2 (w3 ++ w4) nd nu Qd Qu Um Ua Am _ _ Rt). assert (Nd := one_quiet EA EB LA LB A Lb w1 w2 (w3 ++ w4) nd nu Qd Qu Um Ua Am _ _ Rt Logic.I).
  assert (Rc := one_rec EA EB LA LB A Lb w1 w2 (w3 ++ w4) nd nu Qd Qu Um Ua Am _ _ Rt). assert (Sn := one_sent EA EB LA LB A Lb w1 w2 (w3 ++ w4) nd nu Qd Qu Um Ua Am _ _ Rt).
  exists (one_link EA EB w1 w2 (w3 ++ w4) taken_b sent_b). split; [exact Rn|]. split; [exact Or|]. split; [exact Nd|]. split; [exact (one_core EA EB LA LB A Lb w1 w2 (w3 ++ w4) nd nu Qd Qu Um Ua Am _ _ Rt Logic.I)|]. rewrite one_dn, one_up.
  split; [exact S1|]. split; [exact S2|]. split; [intros u; apply one_later|]. split; [exact Rc|]. split; [exact Sn|].
  intros p i U. assert (Tk : TRRelay.s_takes (TRLink.g_side EA (TRLink.dn EA EB (one_link EA EB w1 w2 (w3 ++ w4) taken_b sent_b))) tt p i) by (rewrite one_dn; exact (proj2 (shown_used cc sc Down qd _ p i S1) U)).
  destruct (TRLink.link_source EA EB LA LB _ Rn (one_goods EA EB A w1 w2 (w3 ++ w4) nd nu Qd Qu _ _ Logic.I) tt p i Or Nd Tk) as (l & Rl & Hl). exists l. split; [exact Rl|]. split; [symmetry; exact (proj2 (proj1 (Rc _ _ _) Rl))|]. intros u y q I.
  destruct (Hl _ _ _ I) as (q' & j & X1 & X2 & X3). pose proof (proj1 (Sn _ _ _) X3) as (-> & _ & Es). rewrite one_up in X1, X2. split; [reflexivity|]. exists q', j. auto.
Qed.
(** The two verdicts, each from its own side. *)
Corollary both_verdicts cc cu sc su qd qu : Kept_b cc cu sc su qd qu -> ~ TRUnits.Desync_u (Did A) (Took_all A) (Unsent_all A) /\ exists t : list (TRLink.jev (V.engine_part (rule_b Down sc) cc sc) (V.engine_part (rule_b (Up 0) su) cu su)), TRLink.JRun _ _ t /\ TRLink.On_record _ _ t /\ ~ TRLink.Link_desync _ _ t.
Proof. intros K. split; [exact (both_safe c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do)|]. destruct (both_link cc cu sc su qd qu K) as (t & X1 & X2 & X3 & _). exists t. auto. Qed.
End FRONT.
