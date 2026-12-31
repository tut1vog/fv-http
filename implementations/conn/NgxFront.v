(** * DELTA-IV (B3): in each state, each side has a front part of the other

    - [got_front]: what the proxy used, by its own ends, is the first octets of
      what the origin made;
    - [own_front]: what the origin took, by its own ends, is the first octets
      of what the proxy wrote.
    So no number, end or head is different.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvHttp Require NgxReqLine.
From NginxFV Require SpecBodyEnd SpecRequestInit SpecTarget SpecChunked.
From FvNgxBridge Require ReqLineStep IVNgxTarget.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace HccWhose NgxSpans.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxContent NgxBodies NgxEnds.
From IVLife Require BodyCount.
From DMJoint Require RoleRun ChunkReads RespHead.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead LineRead Refused RefusedReads NoChunk PassOn BothRefuse ChunkPass BodyPair PartAll ReadEnd BodyAgree.
From IVPair Require PairPlace.
From IVConn Require HandLen.
From FvHttp Require Import TRCommon TRDesync.
From DMSource Require Import EarlyConn EarlyFacts.
From DMAttr Require Import LineCuts ConnBook ConnUnits.
From IVConn Require Import NgxHeads.
From DMJoint Require BodyFacts BodySide.
From IVConn Require Import NgxView.
From DMCommon Require Import Compose.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Dom := (BodyDomain cd1 cd2 hostv Cl B).
Local Abbreviation Step := (jo_step (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl).
Local Abbreviation Jt := (joint (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2)).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation lnk j Do := (body_linked cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j Do).
Local Abbreviation inv j Do := (pair_inv cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j Do).

(** ** The proxy, in the responses *)
Lemma resp_len (j : Jt) : len (texts (D.s_resp (jo_or j))) = total (lens (jo_or j)).
Proof. unfold NgxFacts.texts, total, lens. now rewrite length_concat, map_map. Qed.
(** With each response at its end but perhaps the last. *)
Theorem got_open (j : Jt) u cs : Dom j -> X.p_cs (jo_px j) = u :: cs -> X.u_open u = true -> used_k u = firstn (X.u_used u) (kinds (lens (jo_or j))).
Proof.
  intros Do Ec Op. pose proof (lnk j Do) as Lk. pose proof (inv j Do) as Iv. pose proof (lk_read _ _ _ Lk) as Rd. unfold Reading in Rd. rewrite Ec in Rd. destruct Rd as [A P _]. assert (E0 : nth_error (X.p_cs (jo_px j)) 0 = Some u) by (rewrite Ec; reflexivity).
  pose proof (lk_runs _ _ _ Lk 0 u E0) as Cr. pose proof (rds_few _ _ A) as Few. set (E := D.s_resp (jo_or j)) in *.
  assert (Al : XL.Ends (X.u_rd u) -> forall i r, nth_error (X.u_rd u) i = Some r -> X.r_beg r = upto E (0 + i) /\ X.r_fin r = true /\ X.r_end r = Some (upto E (0 + S i))).
  { intros En i r Er. destruct (A i r Er) as (_ & B1 & B2 & _ & B3). split; [exact B1|]. split; [exact B2|]. destruct (X.r_end r) as [e|] eqn:Ee; [now rewrite (B3 e eq_refl)|destruct (En r (nth_error_In _ _ Er) Ee)]. }
  assert (Whole : XL.Ends (X.u_rd u) -> X.u_used u = upto E (len (X.u_rd u)) -> used_k u = firstn (X.u_used u) (kinds (lens (jo_or j)))).
  { intros En U. unfold used_k. rewrite (rds_kinds E _ _ 0 (Al En) Few). rewrite U. unfold E. rewrite upto_total, kinds_front. reflexivity. }
  assert (Dc : X.tx_on (X.p_tx (jo_px j)) = Some 0 \/ X.tx_on (X.p_tx (jo_px j)) <> Some 0) by (destruct (X.tx_on (X.p_tx (jo_px j))) as [[|k]|]; [now left|right; discriminate|right; discriminate]). destruct Dc as [T|T].
  - destruct (X.p_tx (jo_px j)) as [x|] eqn:Et; [|discriminate T]. destruct (XL.cr_on _ _ _ Cr x Et ltac:(rewrite Et; exact T)) as (On & _). unfold XL.On in On. unfold Place in P. rewrite T in P. pose proof (body_part_response _ _ _ _ _ Ct1 Ct2 Nh Ex j u cs x Do Ec Et) as Pt. cbv zeta in Pt. fold E in Pt.
    unfold X.tx_on in T. destruct (X.t_ph x) as [|k ca|k f c cl|k cl]; [discriminate T| | |]; injection T as ->.
    + destruct On as (_ & _ & En). exact (Whole En (proj2 P)).
    + destruct On as (_ & _ & l & r & El & En & Er & Fn). destruct Pt as (m & r0 & e & k & Ln & _ & Er0 & _ & Bg & _ & [Ee (L1 & _) _] & _ & _ & K0 & Us). fold E in Ee, L1.
      assert (m = len l) as -> by (rewrite El, length_app in Ln; cbn in Ln; lia). rewrite El, nth_error_app2, Nat.sub_diag in Er0 by lia. injection Er0 as ->. rewrite (upto_next _ _ _ Ee) in Us.
      replace (X.u_used u) with (upto E (len l) + (X.u_used u - upto E (len l))) at 1 by lia. unfold E. rewrite upto_total. rewrite (kinds_part _ _ (len (D.e_text e))); [|exact (lens_at _ _ _ Ee)|rewrite <- upto_total; fold E; lia].
      unfold used_k. rewrite El, flat_map_app. cbn [flat_map]. rewrite app_nil_r. rewrite (rds_kinds E (X.u_used u) l 0).
      * f_equal. unfold rd_k. rewrite Er, Fn, Bg. unfold E. now rewrite upto_total.
      * intros i r' F. assert (Li : i < len l) by (apply nth_error_Some; congruence). assert (F' : nth_error (X.u_rd u) i = Some r') by (rewrite El, nth_error_app1 by exact Li; exact F). destruct (A i r' F') as (_ & B1 & B2 & _ & B3). split; [exact B1|]. split; [exact B2|].
        destruct (X.r_end r') as [e'|] eqn:Ee'; [now rewrite (B3 e' eq_refl)|destruct (En r' (nth_error_In _ _ F) Ee')].
      * rewrite El, length_app in Few. cbn in *. lia.
    + destruct On as (_ & En). exact (Whole En (proj2 P)).
  - destruct (body_idle _ _ _ _ _ Ct1 Ct2 Nh Ex j u cs Do Ec Op T) as (Q1 & Q2 & _ & Q4 & Q5 & Q6 & _). destruct (proj1 (XL.cr_off _ _ _ Cr T) Op) as (_ & En). apply (Whole En). rewrite Q6, Q5, Q4. fold E in Q2 |- *. rewrite Q1, <- Q2. rewrite RH.octz_len. unfold upto. now rewrite firstn_all.
Qed.
Theorem got_front (j : Jt) u cs : Dom j -> X.p_cs (jo_px j) = u :: cs -> used_k u = firstn (X.u_used u) (kinds (lens (jo_or j))).
Proof.
  intros Do. pose proof Do as (J & _). revert u cs Do. induction J as [p o Ip Io _|j j' J IH S]; intros u' cs' Do' Ec'; [cbn in Ip, Ec'; subst p; discriminate Ec'|].
  destruct (X.u_open u') eqn:Op'; [exact (got_open _ _ _ Do' Ec' Op')|]. pose proof (body_domain_front _ _ _ _ _ _ _ J S Do') as Do.
  assert (Mr : More (D.s_resp (jo_or j)) (D.s_resp (jo_or j'))) by (destruct (step_body _ _ _ _ _ _ S) as (_ & [->|H]); [apply more_refl|exact (body_resp _ _ _ H)]).
  assert (Old : forall u cs, X.p_cs (jo_px j) = u :: cs -> X.u_used u' = X.u_used u -> X.u_rd u' = X.u_rd u -> used_k u' = firstn (X.u_used u') (kinds (lens (jo_or j')))).
  { intros u cs Ec Eu Er. unfold used_k. rewrite Eu, Er. fold (used_k u). rewrite (IH u cs Do Ec). destruct Mr as (x & Mx). unfold lens. rewrite Mx, map_app, kinds_app, firstn_app. fold (lens (jo_or j)).
    destruct (body_stages _ _ _ _ _ Ct1 Ct2 Nh Ex j u cs Do Ec) as (S1 & S2 & S3 & _). rewrite kinds_len. rewrite resp_len in S3. replace (X.u_used u - total (lens (jo_or j))) with 0 by lia. now rewrite firstn_O, app_nil_r. }
  assert (E0' : nth_error (X.p_cs (jo_px j')) 0 = Some u') by (rewrite Ec'; reflexivity).
  destruct (X.p_cs (jo_px j)) as [|u cs] eqn:Ec.
  - destruct (step_body _ _ _ _ _ _ S) as ([P|P] & _); [rewrite P in Ec'; congruence|]. destruct (body_shadow _ _ _ _ P) as [(C & _)|(p1 & S1 & C & _)]; [congruence|].
    exfalso. rewrite Ec' in C. clear - S1 C Ec Op'. destruct S1; cbn [X.p_cs] in *; subst; try discriminate C; try (match goal with H : nth_error [] ?k = Some _ |- _ => destruct k; discriminate H end). cbn in C. injection C as -> _. discriminate Op'.
  - assert (E0 : nth_error (X.p_cs (jo_px j)) 0 = Some u) by (rewrite Ec; reflexivity). destruct (X.u_open u) eqn:Op.
    + pose proof (BF.closing_keeps _ _ _ _ _ Ct1 Ct2 Nh Ex j j' 0 u u' Do S E0 E0' Op Op') as ->. exact (Old u cs eq_refl eq_refl eq_refl).
    + destruct (BF.closed_stays _ _ _ _ _ Ct1 Ct2 Nh Ex j j' 0 u Do S E0 Op) as (u1 & E1 & St). rewrite E0' in E1. injection E1 as <-. exact (Old u cs eq_refl (BF.st_used _ _ St) (BF.st_rd _ _ St)).
Qed.
End PAIR.
