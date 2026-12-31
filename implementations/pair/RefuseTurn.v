(** * IV1373 (file RefuseTurn): what a server of nginx has taken and answered
      at any moment, where it may refuse

    The client of RFC 9112, nginx as a proxy that may refuse it, and nginx as
    an origin that may refuse the proxy ([WideWhole]).  [taken_n] counts the
    requests that a server has read whole, or whose end it holds.

    - [near_turn] (IV1373): the server of the client's connection, and that of
      the first upstream connection, hold an end for each request that they
      have taken; they answered none behind those but, it may be, the one that
      comes next.  That one was refused: the response is a final one, and
      nothing is taken afterwards.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyOctets.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PairFacts PairSD PartRead Refused RefusedReads BothRefuse.
From IVPair Require Import PairLined ClientRun GoodText ClientOwn RefusedFacts RefusedLined RefusedStood JoinLined FrontRun RefusedPassed RefusedWhole PageAfter WideTwin WideLined WidePassed WideWhole PartHeld.
From IVPair Require PairInst PairCover PartNgx FrontReads.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.

(** ** Behind the last response *)
Lemma closing_hand n : NR.Closing n -> in_hand n = 0.
Proof. intros (o & Eo & Ho & _). unfold in_hand. now rewrite Eo, Ho. Qed.
Lemma base_held cd s : NR.base_run (NgxOrigin.origin_step cd) s -> Held_up s.
Proof. induction 1 as [|a b _ IH S]; [exact held_start|exact (proj1 (held_moves cd _ _ (origin_moves _ _ _ S) IH))]. Qed.
Lemma origin_grows cd s s' : NR.wide_run cd (NgxOrigin.origin_step cd) s -> NR.wide cd (NgxOrigin.origin_step cd) s s' -> taken_n s <= taken_n s'.
Proof.
  intros R W. assert (Sw : forall a b, NgxOrigin.origin_step cd a b -> D.side cd a b \/ exists h b0 u, D.answer h b0 u a b) by (intros a b [S|h b0 m r A _ _ _]; eauto 6).
  destruct (NR.wide_split cd (NgxOrigin.origin_step cd) Sw _ R) as [B|(s1 & s2 & _ & _ & _ & C & _)].
  - pose proof (base_held cd s B) as Hu.
    destruct W as [S|L|a b C _ _ _ _ ->]; [exact (proj2 (held_moves cd _ _ (origin_moves _ _ _ S) Hu))| |].
    + destruct (NR.last_at _ _ _ L) as (e & o & Eo & _ & Ho & _ & _ & _ & _ & _ & _ & _ & _ & _ & El & _). pose proof (closing_hand _ (NR.last_closing _ _ _ L)) as Z. unfold taken_n in *. rewrite Z, El. unfold in_hand. rewrite Eo, Ho. cbn. lia.
    + destruct s. apply le_n.
  - destruct (NR.closing_stays cd _ Sw _ _ W C) as (C' & F). unfold taken_n. rewrite (closing_hand _ C), (NR.fr_lives _ _ F). lia.
Qed.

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
Definition srv (k : nat) (u : conn) : D.st := match u with Down => X.p_n (px k) | Up _ => jo_or (hj k) end.
Definition cdu (u : conn) : D.code := match u with Down => cd1 | Up _ => cd2 end.
Definition Near (u : conn) : Prop := u = Down \/ u = Up 0.
(** What a server has done with the requests of its connection: each that it
    took it holds with its end, and it answered none behind them, or the one
    that comes next, and then it takes nothing more. *)
Record Turn (u : conn) (rf : bool) : Prop := mkTurn {
  tn_up : forall k, k <= M -> taken_n (srv k u) <= taken_n (srv M u);
  tn_all : forall i, i < taken_n (srv M u) -> exists a z, req_at (cdu u) (srv M u) i = Some (a, z, Complete, true) \/ req_end (cdu u) (srv M u) i = Some (a, z);
  tn_for : forall e, In e (D.s_resp (srv M u)) -> D.e_no e < taken_n (srv M u) \/ rf = true /\ D.e_no e = taken_n (srv M u) /\ D.e_final e = true;
  tn_end : rf = true -> taken_n (srv M u) = len (D.s_lives (srv M u)) /\ exists i e, nth_error (D.s_resp (srv M u)) i = Some e /\ D.e_no e = len (D.s_lives (srv M u)) }.
Lemma all_lives cd n : in_hand n = 0 -> forall i, i < taken_n n -> exists a z, req_at cd n i = Some (a, z, Complete, true) \/ req_end cd n i = Some (a, z).
Proof. intros Z i L. unfold taken_n in L. rewrite Z, Nat.add_0_r in L. destruct (nth_error (D.s_lives n) i) as [l|] eqn:E; [|apply nth_error_None in E; lia]. do 2 eexists. left. unfold req_at. rewrite E. reflexivity. Qed.

Section TWIN.
Variables (h1 : nat -> joint (X.nginx_proxy cd1 (zs hostv)) (refusing_origin cd2)) (M1 : nat) (at_ : nat -> nat).
Hypotheses (T : Twins cd1 cd2 hostv [] hj M h1 M1 at_) (D1 : RDom cd1 cd2 hostv Free [] (h1 M1)).
Local Abbreviation bes k K := (be cd1 cd2 hostv [] hj M h1 M1 at_ T k K).
Local Abbreviation dom j K := (r_dom_at cd1 cd2 hostv Free [] h1 M1 (tw_hist _ _ _ _ _ _ _ _ _ T) D1 j K).
Local Abbreviation st j K := (r_step_at cd1 cd2 hostv Free [] h1 M1 (tw_hist _ _ _ _ _ _ _ _ _ T) j K).
Local Abbreviation up_to k K := (at_in cd1 cd2 hostv [] hj M h1 M1 at_ T k K).
Local Abbreviation runs k K := (run1 cd1 cd2 hostv [] hj M h1 M1 at_ T D1 k K).
Lemma steps_px j : j < M1 -> taken_n (X.p_n (jo_px (h1 j))) <= taken_n (X.p_n (jo_px (h1 (S j)))).
Proof. intros J. pose proof (rd_px _ _ _ _ _ _ (dom j ltac:(lia))) as R. destruct (r_px_step _ _ _ _ _ _ (st j J)) as [->|S]; [apply le_n|exact (held_pstep _ _ _ _ R S)]. Qed.
Lemma steps_or j : j < M1 -> taken_n (jo_or (h1 j)) <= taken_n (jo_or (h1 (S j))).
Proof. intros J. pose proof (proj2 (refusing_roles _ _ _ _ _ _ (rd_run _ _ _ _ _ _ (dom j ltac:(lia))))) as R. destruct (r_or_step _ _ _ _ _ _ (st j J)) as [->|S]; [apply le_n|exact (origin_grows _ _ _ R S)]. Qed.
Lemma px_near k : k <= M -> taken_n (X.p_n (px k)) <= taken_n (X.p_n (jo_px (h1 M1))).
Proof.
  intros K. pose proof (PartNgx.grown _ M1 steps_px (at_ k) (up_to k K)) as G. cbv beta in G. destruct (bs_px _ _ _ _ _ (bes k K)) as [(Ep & _)|A]; [rewrite <- Ep; exact G|]. unfold taken_n at 1. rewrite (closing_hand _ (proj1 (af_ref _ _ _ _ A))), (tw_lives _ _ (af_twin _ _ _ _ A)). unfold taken_n in G at 1. lia.
Qed.
Lemma down_turn : exists rf, Turn Down rf.
Proof.
  pose proof (px_near) as Up. pose proof (rd_px _ _ _ _ _ _ D1) as R1. pose proof (bes M (le_n M)) as Be. rewrite (tw_last _ _ _ _ _ _ _ _ _ T) in Be. destruct (bs_px _ _ _ _ _ Be) as [(Ep & R)|A].
  - exists false. pose proof (held_proxy _ _ _ R) as Hu. split; cbn [srv cdu].
    + intros k K. rewrite <- Ep. exact (Up k K).
    + intros i Li. destruct (w_octets c cd1 cd2 hostv h M H M (le_n M)) as (z0 & Oz). refine (taken_req cd1 _ i (FrontReads.phases_proxy _ _ _ R) _ Li). intros o Eo Lo Ho. exact (hand_half cd1 (zs hostv) _ _ _ z0 o Ct1 R (w_texts c cd1 cd2 hostv h M H M (le_n M)) Oz Eo Lo Ho).
    + intros e I. left. exact (hu_for _ Hu e I).
    + discriminate.
  - exists true. pose proof (closing_hand _ (proj1 (af_ref _ _ _ _ A))) as Z. pose proof (tw_lives _ _ (af_twin _ _ _ _ A)) as El. pose proof (held_proxy _ _ _ R1) as Hu. destruct (af_page _ _ _ _ A) as (e & Er & [P1 P2 _ _ (o & s2 & z & hd & nine & r & Eo & Lo & _ & Rf & _)]).
    assert (Z1 : in_hand (X.p_n (jo_px (h1 M1))) = 0).
    { unfold in_hand. rewrite Eo. destruct (D.o_hand o) eqn:Ho; [exfalso|reflexivity]. pose proof (proj2 (FrontReads.phases_proxy _ _ _ R1 _ Eo) Ho) as B. unfold D.by_length in B. destruct Rf; exact B. }
    assert (Tn : taken_n (X.p_n (px M)) = taken_n (X.p_n (jo_px (h1 M1)))) by (unfold taken_n; rewrite Z, Z1, El; reflexivity).
    split; cbn [srv cdu].
    + intros k K. rewrite Tn. exact (Up k K).
    + exact (all_lives cd1 _ Z).
    + intros e0 I. rewrite Tn. rewrite Er in I. apply in_app_or in I as [I|[<-|[]]]; [left; exact (hu_for _ Hu e0 I)|right]. split; [reflexivity|]. split; [|exact P2]. rewrite P1. unfold taken_n. lia.
    + intros _. split; [unfold taken_n; lia|]. exists (len (D.s_resp (X.p_n (jo_px (h1 M1))))), e. rewrite Er, El. split; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|exact P1].
Qed.
Lemma up_turn : exists rf, Turn (Up 0) rf.
Proof.
  assert (Oe : forall k (K : k <= M), jo_or (hj k) = jo_or (h1 (at_ k))) by (intros k K; symmetry; exact (bs_or _ _ _ _ _ (bes k K))).
  assert (Om : jo_or (hj M) = jo_or (h1 M1)) by (rewrite (Oe M (le_n M)), (tw_last _ _ _ _ _ _ _ _ _ T); reflexivity).
  assert (Up : forall k, k <= M -> taken_n (srv k (Up 0)) <= taken_n (srv M (Up 0))) by (intros k K; cbn [srv]; rewrite Om, (Oe k K); exact (PartNgx.grown _ M1 steps_or (at_ k) (up_to k K))).
  pose proof (rd_gave _ _ _ _ _ Ct1 Ct2 Nh Ex _ D1) as Gv. pose proof (rd_reach _ _ _ _ _ _ D1) as Rc.
  destruct (joint_split _ _ _ _ _ _ (rd_run _ _ _ _ _ _ D1)) as [(j0 & J0 & Ej)|(j1 & s2 & J1 & L & Tl & C & F)].
  - exists false. assert (Eo : jo_or (h1 M1) = jo_or j0) by (rewrite Ej; reflexivity). assert (D0 : Domain cd1 cd2 hostv Free [] j0) by (split; [exact J0|rewrite Ej in Rc; exact Rc]).
    destruct (PairInst.dom_runs cd1 cd2 hostv Free [] j0 D0) as (_ & R2). split; [exact Up| | |discriminate]; cbn [srv cdu]; rewrite Om, Eo.
    + intros i. apply (taken_req cd2 _ i (phases_origin _ _ R2)). intros o Q Lo Ho. destruct (part_handed cd1 cd2 hostv Free [] Ct1 Ct2 Nh j0 o D0 Q Lo Ho) as (a & q & b & e & _ & _ & Hf & _). congruence.
    + intros e I. left. exact (hu_for _ (held_origin _ _ R2) e I).
  - exists true. pose proof (closing_hand _ C) as Z. destruct (NR.last_at _ _ _ L) as (e & o & _ & _ & _ & _ & _ & _ & _ & Er & En & _ & _ & _ & El & _).
    split; [exact Up| | |]; cbn [srv cdu]; rewrite Om.
    + exact (all_lives cd2 _ Z).
    + intros e0 I. apply In_nth_error in I as (i & I). pose proof (number_there cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex _ i e0 D1 I) as Le. destruct (Gv _ _ I) as (_ & Fe & _). unfold taken_n. rewrite Z, Nat.add_0_r. destruct (Nat.eq_dec (D.e_no e0) (len (D.s_lives (jo_or (h1 M1))))); [right; auto|left; lia].
    + intros _. split; [unfold taken_n; lia|]. exists (len (D.s_resp (jo_or j1))), e. rewrite (NR.fr_resp _ _ F), (NR.fr_lives _ _ F), Er, El. split; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|exact En].
Qed.
End TWIN.
(** IV1373 *)
Theorem near_turn u : Near u -> exists rf, Turn u rf.
Proof. destruct (beside_dom cd1 cd2 hostv [] hj M Hj (wide_no_nine c cd1 cd2 hostv Ct1 h M H) Do) as (h1 & M1 & at_ & T & D1). intros [-> | ->]; [exact (down_turn h1 M1 at_ T D1)|exact (up_turn h1 M1 at_ T D1)]. Qed.
End FRONT.
