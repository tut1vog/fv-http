(** * DELTA-IV (B3): where the head of a request ends, for both nginx

    For the proxy a request is a head and the octets of the client's body
    ([head_of]).  For the origin the head ends where its handler began
    ([head_place], from [o_at] and [l_at]).  Nothing compared the two before:
    [ReqAgree.SameRequest] has the first octet, the last and the content.

    - [cur_head]: of the request that the handler has, the body still on its
      way;
    - [life_head]: of each request that was read whole;
    - [lives_plain]: no request of this origin came in chunks.
    So the head ends at the same octet for both.  No axiom. *)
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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Module NO := DMNginx.NgxBodies.
Module NT := DMNginx.NgxContent.
Module NC := DMNginx.NgxChunk.

(** ** The proxy *)
Definition body_of (p : X.pst) (a : X.att) : nat := match nth_error (D.s_lives (X.p_n p)) (X.a_no a) with Some l => len (X.body_octs (life_obj l)) | None => 0 end.
Definition head_of (p : X.pst) (a : X.att) : nat := len (X.a_text a) - body_of p a.
Lemma made_body hostv p a q : MadeOf hostv p a q -> len (req_body q) = body_of p a.
Proof. intros [(l & m & t & fs & lo & El & _ & _ & _ & _ & Eq) _]. cbv zeta in Eq. unfold body_of. rewrite El, Eq. cbn. unfold D.zoct. apply length_map. Qed.
Lemma body_more p p' a : More (D.s_lives (X.p_n p)) (D.s_lives (X.p_n p')) -> nth_error (D.s_lives (X.p_n p)) (X.a_no a) <> None -> body_of p' a = body_of p a.
Proof. intros M N. unfold body_of. destruct (nth_error (D.s_lives (X.p_n p)) (X.a_no a)) as [l|] eqn:E; [|destruct (N eq_refl)]. now rewrite (more_nth _ _ _ _ M E). Qed.

(** ** The origin *)
Section OR.
Variables (cd2 : D.code) (hostv : bytes).
Hypothesis Ct2 : Contracts cd2.
Definition head_place (bg at0 : cst) (tb : list Z) : nat := Z.to_nat (NgxFacts.shift (D.cd_mem cd2) bg tb + D.stands at0).
Lemma open_client s : O.origin_run cd2 s -> NC.client_run cd2 s.
Proof. intros R. exact (NC.body_client_run _ _ (NC.body_old _ _ (NR.base_wide _ _ _ (proj2 (NR.base_origin _ _) R)))). Qed.
(** The count of the request that a handler has is the length of its body. *)
Theorem hand_count p s o : Sends hostv p s -> O.origin_run cd2 s -> D.s_cur s = Some o -> D.o_left o = true -> D.o_hand o = true ->
  exists a, nth_error (asked p) (len (D.s_lives s)) = Some a /\ body_of p a = HandLen.count (D.o_c o).
Proof.
  intros [(qs & Fq) _ (z & Ew) _] R Eo Lo Ho. pose proof (texts_read _ _ _ Fq) as Os. set (os := map X.a_text (asked p)) in *. pose proof (plain_run _ _ R) as Pl.
  assert (Pc : Q.rq_ch (c_rq (D.o_c o)) <> 1%Z).
  { destruct (NO.he_cur _ (NO.heads_run cd2 s (open_client _ R)) o Eo Ho) as (at0 & Ea & [[->|(r & ->)] _]); exact (Pl o at0 Eo Ho Ea). }
  assert (H : exists q, nth_error qs (len (D.s_lives s)) = Some q /\ len (req_body q) = HandLen.count (D.o_c o)).
  { destruct Ct2 as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
    destruct (reads_as V Call Disp PCall KR IR BR CR K0 Expects s R) as (x & t & X & N & A). pose proof (got_of os s z Ew x t N A) as Gx. pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) as El.
    pose proof (al_cur _ _ A) as C1. rewrite (nr_cur _ _ N), Eo in C1. unfold x_j in C1. destruct (j_cur (i_j (x_i x))) as [o0|] eqn:E0; [|discriminate C1]. cbn [option_map] in C1. injection C1 as Q1 Q2 Q3 Q4 _ Q5 _ _ _.
    assert (Ll : length (D.s_lives s) = length (j_lives (i_j (x_i x)))) by (rewrite <- (al_lives _ _ A), (nr_lives _ _ N), length_map; reflexivity).
    destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ El) as (i' & E' & L & Ls & Gt & Cu). rewrite E0 in Cu. destruct Cu as (o' & Eo' & B1 & B2 & B3 & _). rewrite <- Gt in Gx.
    destruct (HandLen.hand_len on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os i' E' z o' L Gx) as (a & Ea & H); [|exact Eo'|congruence|congruence|rewrite B1, Q1; exact Pc|].
    - intros o1 X1 _. rewrite Eo' in X1. injection X1 as <-. rewrite B1, Q1. pose proof (handed_length _ _ R o Eo Ho) as By. unfold D.by_length in By. unfold scan.
      destruct (c_ph (D.o_c o)) as [| | | | |c0| |e]; try contradiction; [split; [discriminate|exact Logic.I]|]. destruct e; try contradiction. split; [discriminate|exact Logic.I].
    - exists a. rewrite Ll, <- Ls. split; [exact Ea|]. rewrite H, B1, Q1. reflexivity. }
  destruct H as (q & Eq & Lq). clear - Fq Eq Lq. revert Eq. generalize (len (D.s_lives s)). induction Fq as [|a q0 A qs M F IH]; intros [|n] E; try discriminate E; cbn in *; [injection E as ->; exists a; split; [reflexivity|]; now rewrite <- (made_body _ _ _ _ M)|exact (IH n E)].
Qed.
Theorem cur_head p s o b e : Sends hostv p s -> O.origin_run cd2 s -> D.s_cur s = Some o -> D.o_left o = true -> D.o_hand o = true -> half s = Some (b, e) ->
  exists a at0, nth_error (asked p) (len (D.s_lives s)) = Some a /\ D.o_at o = Some at0 /\ b = X.a_beg a /\ (0 <= D.to_come (D.o_c o))%Z /\ (Z.of_nat e + D.to_come (D.o_c o))%Z = Z.of_nat (X.a_beg a + len (X.a_text a)) /\
    head_place (D.o_beg o) at0 (D.o_tb o) = X.a_beg a + len (X.a_text a) - body_of p a.
Proof.
  intros Sn R Eo Lo Ho Hf. destruct (hand_count p s o Sn R Eo Lo Ho) as (a & Ea & Ct). destruct (sent_end _ _ _ _ _ _ _ Ct2 Sn R Eo Lo Ho Hf) as (a' & Ea' & Eb & T0 & Te). rewrite Ea in Ea'. injection Ea' as <-.
  pose proof (open_client _ R) as Rc. destruct (NO.he_cur _ (NO.heads_run _ _ Rc) o Eo Ho) as (at0 & Eat & Sa & _). exists a, at0. repeat (split; [assumption|]).
  destruct (NO.bo_late _ (NO.body_forms _ _ Rc) o Eo Ho) as (at1 & Eat1 & F & _). rewrite Eat in Eat1. injection Eat1 as <-. pose proof (plain_run _ _ R o at0 Eo Ho Eat) as Pl.
  assert (Cn : NO.chunked at0 = false) by (unfold NO.chunked; now apply Z.eqb_neq). assert (Lc : NO.the_len at0 = Z.of_nat (HandLen.count (D.o_c o))) by (unfold NO.the_len, HandLen.count; destruct Sa as [->|(r & ->)]; cbn [with_keep Q.rq_cl]; lia).
  assert (Pe : (Z.of_nat e = NgxFacts.shift (D.cd_mem cd2) (D.o_beg o) (D.o_tb o) + D.stands (D.o_c o))%Z).
  { destruct Ct2 as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. pose proof (reads_as V Call Disp PCall KR IR BR CR K0 Expects s R) as Se.
    destruct (PairPlace.half_at V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf s b e Se Hf) as (o1 & c & K & r & q & Eo1 & _ & _ & _ & _ & Sc & _ & _ & Ee). rewrite Eo in Eo1. injection Eo1 as <-. rewrite Ee. cbn [ocd D.cd_mem]. f_equal.
    pose proof (handed_length _ _ R o Eo Ho) as By. unfold D.by_length in By. unfold scan in Sc. unfold D.stands. destruct (c_ph (D.o_c o)) as [| | | | |c0| |x]; try contradiction; [injection Sc as <-; reflexivity|]. destruct x; try contradiction. injection Sc as <-. reflexivity. }
  assert (Pt : (D.stands (D.o_c o) + D.to_come (D.o_c o) = D.stands at0 + NO.the_len at0)%Z).
  { destruct F as [v P Q|k C P _|W p0 x C P _ _ _|x C P _ _|l C P _ _ _ Rs _|W p0 x C P _ Q _ _]; try congruence.
    - exfalso. pose proof (handed_length _ _ R o Eo Ho) as By. unfold D.by_length in By. rewrite Q, P in By. exact By.
    - unfold D.to_come. rewrite P. exact Rs.
    - unfold D.stands at 1, D.to_come. rewrite P. lia. }
  unfold head_place. lia.
Qed.
Lemma plain_lives s : O.origin_run cd2 s -> forall l, In l (D.s_lives s) -> NO.chunked (D.l_at l) = false.
Proof.
  induction 1 as [|s s' R IH S]; [intros l []|]. pose proof (plain_run _ _ R) as Pl. assert (Sd : D.side cd2 s s' \/ D.s_lives s' = D.s_lives s) by (destruct S as [S|h b m r S _ _ _ _]; [now left|right; destruct S; reflexivity]).
  destruct Sd as [Sd|E]; [|rewrite E; exact IH]. destruct Sd; cbn [D.s_lives] in *; try exact IH. intros l I. apply in_app_or in I as [I|[<-|[]]]; [exact (IH _ I)|]. cbn [D.l_at]. unfold NO.chunked. apply Z.eqb_neq. exact (Pl _ _ eq_refl eq_refl eq_refl).
Qed.
End OR.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Dom := (BodyDomain cd1 cd2 hostv Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Theorem lives_plain j : Dom j -> forall l, In l (D.s_lives (jo_or j)) -> NO.chunked (D.l_at l) = false.
Proof.
  intros Do. pose proof Do as (J & _). revert Do. induction J as [p o Ip Io _|j j' J IH S]; intros Do; [cbn in *; subst; intros l []|].
  destruct (pi_stand _ _ _ _ (pair_inv _ _ _ _ _ Ct1 Ct2 Nh Ex _ Do)) as [R _|C _]; [exact (plain_lives _ _ R)|].
  pose proof (body_domain_front _ _ _ _ _ _ _ J S Do) as D0. specialize (IH D0). destruct (step_body _ _ _ _ _ _ S) as (_ & [E|H]); [rewrite E; exact IH|].
  destruct (pi_stand _ _ _ _ (pair_inv _ _ _ _ _ Ct1 Ct2 Nh Ex _ D0)) as [R G|C0 _].
  - destruct (origin_next _ _ _ _ _ Ct2 Ex (body_sends _ _ _ _ _ Ct1 Nh _ D0) (body_lined _ _ _ _ _ Ct1 Nh _ D0) R G H) as [(S1 & _)|(L & _)]; [exact (plain_lives _ _ (O.ORS _ _ _ R S1))|]. destruct L; exact IH.
  - destruct (closed_next _ _ _ C0 H) as (_ & F). rewrite (NR.fr_lives _ _ F). exact IH.
Qed.
Theorem life_head j n l : Dom j -> nth_error (D.s_lives (jo_or j)) n = Some l -> exists a, nth_error (asked (jo_px j)) n = Some a /\ first_of cd2 l = X.a_beg a /\ end_of cd2 l = X.a_beg a + len (X.a_text a) /\
  head_place cd2 (D.l_beg l) (D.l_at l) (D.l_tb l) = X.a_beg a + len (X.a_text a) - body_of (jo_px j) a.
Proof.
  intros Do El. pose proof Do as (J & _). destruct (proj2 (body_request_agree _ _ _ _ _ Ct1 Ct2 Nh j Do) n l El) as (a & Ea & [Sb Se _ (q & d & Mq & Hd & _ & _ & _ & _ & Bd)]). exists a. split; [exact Ea|]. split; [exact Sb|]. split; [exact Se|].
  pose proof (origin_whole _ _ (proj2 (body_roles _ _ _ _ _ j J)) l (nth_error_In _ _ El)) as (W & pos & out & Ph). pose proof (lives_plain _ Do l (nth_error_In _ _ El)) as Pl.
  destruct (NO.bo_lives _ (NO.body_forms _ _ (NC.body_client_run _ _ (proj2 (body_roles _ _ _ _ _ j J)))) l (nth_error_In _ _ El)) as (F & _).
  assert (Lx : len out = body_of (jo_px j) a) by (rewrite <- (made_body _ _ _ _ Mq), <- Bd, (held_out _ _ Hd _ _ _ Ph); unfold D.zoct; symmetry; apply length_map).
  destruct F as [v P Q|k C P _|W1 p0 x C P _ _ _|x C P N _|l0 C P _ _ _ _ _|W1 p0 x C P At0 Q L Ox]; try congruence.
  all: try (exfalso; rewrite Q in Ph; congruence); try (exfalso; rewrite P in Ph; injection Ph as Ph; exact (N _ _ _ Ph)).
  rewrite P in Ph. injection Ph as -> -> ->. assert (Lo : Z.of_nat (len out) = NO.the_len (D.l_at l)) by (unfold NO.the_len in *; rewrite Ox, NT.wire_len by lia; lia).
  unfold end_of in Se. unfold D.stands in Se at 1. rewrite P in Se. unfold head_place. destruct (Z.le_gt_cases 0 (NgxFacts.shift (D.cd_mem cd2) (D.l_beg l) (D.l_tb l) + D.stands (D.l_at l))); lia.
Qed.
End PAIR.
