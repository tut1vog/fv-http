(** * DELTA14: the client side of the nginx proxy, and the request it holds

    The proxy answers with other responses than the origin, and in pieces.
    What it reads of its client does not depend on them ([px_reads_as]):
    beside each run of the proxy there is a run of IV's nginx that reads the
    same.  So the facts of IV on one request object hold for the proxy.

    - [px_body]: when a request was read whole, the octets that the proxy
      takes for its body ([NgxProxy.body_octs]) are as many as the length
      that it holds, or none if it holds none.
    Nothing here is about what stands behind the proxy.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets.
From NginxFV Require SpecBodyEnd SpecJoin SpecRequestInit SpecChunked.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace HccWhose NgxSpans.
From DMJoint Require Import NgxCorr NgxReadsAs.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module X := DMNgxProxy.NgxProxy.

Definition Done (s : D.st) : Prop := forall o, D.s_cur s = Some o -> (D.o_hand o = false -> D.o_left o = true) /\ (D.o_left o = false -> D.whole (D.o_c o)).
Lemma done_side cd s s' : D.side cd s s' -> Done s -> Done s'.
Proof.
  intros S H. destruct S; try exact H; intros o1 E1; try discriminate E1; injection E1 as <-; cbn [D.o_hand D.o_left D.o_c] in *; try (specialize (H _ eq_refl); cbn [D.o_hand D.o_left D.o_c] in H); try exact H; try (split; intros; congruence).
  - split; [exact (proj1 H)|]. intros Y. rewrite (proj1 H eq_refl) in Y. discriminate Y.
  - split; [discriminate|]. intros Y. rewrite (proj1 H eq_refl) in Y. discriminate Y.
Qed.

Section PX.
Variables (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop) (host : list Z).
Local Abbreviation cdp := (ocd V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Ivs := (ivs V Call Disp PCall KR IR BR CR K0 Expects).
Lemma alike_piece x u s s' t : X.piece x u s s' -> Alike s t -> exists t', Ivs t t' /\ Alike s' t'.
Proof.
  intros S A. destruct t as [cur nx' out' sh' g' w' t0 k' ls' E' F']. destruct S. destruct A as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10]; cbn in A1, A2, A3, A4, A5, A6, A7, A8, A9, A10; subst. rewrite map_app in A9. unfold strip in *; cbn in *.
  destruct u; [eexists; split; [apply Iv0|split; try reflexivity; cbn; rewrite A9, map_app; reflexivity]..|].
  eexists. split; [apply iv_one; apply (D.NNoKeep cdp)|]. split; try reflexivity. cbn. rewrite A9, map_app. reflexivity.
Qed.
Lemma done_answer h b u s s' : D.answer h b u s s' -> Done s -> Done s'.
Proof. intros S H. destruct S. intros o1 X. injection X as <-. exact (H _ eq_refl). Qed.
Lemma done_piece x u s s' : X.piece x u s s' -> Done s -> Done s'.
Proof. intros S H. destruct S. intros o1 X. injection X as <-. exact (H _ eq_refl). Qed.
Lemma own_one n n' : X.own n n' -> exists h b m, D.answer h b false n n' /\ O.holds n (fun o => D.Meth (D.o_c o) m).
Proof. intros (h & b & m & r & A & _ & _ & _ & (o & E & M & _)). exists h, b, m. split; [exact A|]. exists o. auto. Qed.
Lemma holds_done n m : Done n -> O.holds n (fun o => D.Meth (D.o_c o) m) -> O.holds n (fun o => D.Meth (D.o_c o) m /\ (D.o_left o = false -> D.whole (D.o_c o))).
Proof. intros H (o & E & M). exists o. split; [exact E|]. split; [exact M|exact (proj2 (H o E))]. Qed.
Lemma px_step s s' t : X.pstep cdp host s s' -> Done (X.p_n s) -> Alike (X.p_n s) t -> Done (X.p_n s') /\ exists t', Ivs t t' /\ Alike (X.p_n s') t'.
Proof.
  intros S H A. assert (Y : exists t', Ivs t t' /\ Alike (X.p_n s) t') by (exists t; split; [apply Iv0|exact A]).
  assert (OW : forall n', X.own (X.p_n s) n' -> Done n' /\ exists t', Ivs t t' /\ Alike n' t').
  { intros n' Q. destruct (own_one _ _ Q) as (h & b & m & Q1 & Q2). split; [exact (done_answer _ _ _ _ _ Q1 H)|]. exact (alike_answer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m Q1 (holds_done _ _ H Q2) A). }
  destruct S; cbn [X.p_n] in *; try (split; [exact H|exact Y]); try (match goal with Q : X.own _ _ |- _ => exact (OW _ Q) end).
  - split; [exact (done_side _ _ _ H0 H)|exact (alike_side _ _ _ _ _ _ _ _ _ _ _ _ _ H0 A)].
  - match goal with Q : D.answer _ _ _ _ _ |- _ => split; [exact (done_answer _ _ _ _ _ Q H)|]; refine (alike_answer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m Q _ A) end. apply holds_done; [exact H|]. exists o. auto.
  - destruct (X.over f').
    + split; [eapply done_piece; eassumption|eapply alike_piece; eassumption].
    + match goal with Q : _ \/ _ |- _ => destruct Q as [(_ & ->)|(_ & Q)] end; [split; [exact H|exact Y]|]. split; [eapply done_piece; eassumption|eapply alike_piece; eassumption].
  - split; [eapply done_piece; eassumption|eapply alike_piece; eassumption].
  - split; [eapply done_piece; eassumption|eapply alike_piece; eassumption].
Qed.
Variable on : S.guard -> bool.
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Hypotheses (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c) (IRm : forall i, IR i -> i = SI.new_request).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Theorem px_reads_as s : X.prun cdp host s -> Done (X.p_n s) /\ exists x t, xrun Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects true x /\ NR x t /\ Alike (X.p_n s) t.
Proof.
  induction 1 as [|s s' R (H & x & t & Y & N & A) S]; [split; [discriminate|]; exists x0, D.s0; split; [constructor|]; split; [apply nr0|split; reflexivity]|].
  destruct (px_step _ _ _ S H A) as (H' & t' & T & A'). split; [exact H'|]. destruct (iv_runs _ _ _ _ _ _ _ _ _ _ _ _ _ T Y N) as (x' & X' & N'). exists x', t'. auto.
Qed.

(** ** The body of a request that was read whole *)
Lemma frames_piece x u s s' : X.piece x u s s' -> Frames s -> Frames s'.
Proof. intros S (H1 & H2). destruct S. split; [exact H1|]. intros o1 E1 _. injection E1 as <-. exact (H2 _ eq_refl eq_refl). Qed.
Lemma frames s : X.prun cdp host s -> Frames (X.p_n s).
Proof.
  induction 1 as [|s s' _ H S]; [split; [intros [|m] l E; discriminate E|discriminate]|].
  destruct S; cbn [X.p_n] in *; try exact H; try (match goal with Q : X.own _ _ |- _ => destruct (own_one _ _ Q) as (h1 & b1 & m1 & Q1 & _); exact (frames_answer _ _ _ _ _ Q1 H) end).
  - eapply frames_side; eassumption.
  - eapply frames_answer; eassumption.
  - destruct (X.over f'); [eapply frames_piece; eassumption|]. match goal with Q : _ \/ _ |- _ => destruct Q as [(_ & ->)|(_ & Q)] end; [exact H|eapply frames_piece; eassumption].
  - eapply frames_piece; eassumption.
  - eapply frames_piece; eassumption.
Qed.
Theorem px_body s n l : X.prun cdp host s -> nth_error (D.s_lives (X.p_n s)) n = Some l -> let c := Q.rq_cl (c_rq (D.l_end l)) in
  (0 <= D.stands (D.l_at l))%Z /\ D.stands (D.l_end l) = (D.stands (D.l_at l) + Z.max 0 c)%Z /\ (D.stands (D.l_end l) <= Z.of_nat (length (got (c_ph (D.l_end l)))))%Z.
Proof.
  intros R El. cbv zeta. destruct (proj1 (frames s R) _ _ El) as ((h & k & Ph) & Cl & Ch1). destruct (px_reads_as s R) as (_ & x & t & Rx & N & A). destruct (live_of _ _ _ _ _ N A El) as (l0 & El0 & ->).
  cbn [ml D.l_at D.l_end] in *. destruct (fate_past Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf x n l0 Rx El0) as (_ & Se & _). unfold body_end in Se. rewrite Ph in Se. rewrite <- Cl in Se.
  assert (S1 : D.stands (l_at l0) = (HSC.h_d h + (k + 1))%Z) by (unfold D.stands; rewrite Ph; reflexivity). assert (S2 : D.stands (l_end l0) = (D.stands (l_at l0) + Z.max 0 (Q.rq_cl (c_rq (l_end l0))))%Z) by (rewrite S1; exact Se).
  pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ x Rx) as L1. destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ L1) as (i' & E' & L & Ls & _). unfold x_j in El0. rewrite <- Ls in El0.
  destruct (life_facts V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i' E' n l0 L El0) as (St & (W & pos & out & Ac) & _).
  destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i' E' L) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (Ch & _). pose proof (two_at _ _ _ (sm_lives _ _ Sm) n) as T. rewrite El0 in T. destruct (nth_error (j_lives j) n) as [l1|] eqn:El1; [|destruct T]. destruct T as (T1 & _).
  destruct (follows_form IR K0 IRm _ _ _ (proj2 (chain_nth V Call Disp PCall KR IR K0 _ Ch n l1 El1))) as (K & R0 & q & Eb & Fq). rewrite T1 in Eb. rewrite Eb in St. destruct (entry_refines K _ _ _ _ _ _ _ _ _ Fq St) as (t1 & St' & Rl). pose proof (sr_ph _ _ _ Rl) as Pr. pose proof (sr_rq _ _ _ Rl) as (_ & _ & _ & _ & C1 & C2 & _). rewrite Ac in Pr.
  destruct (c_ph t1) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr. destruct et as [| | | | | | |W' pos' out'|]; try discriminate Pr. injection Pr as E1 E2 E3.
  destruct (body_source Q.conf_default V Call Disp PCall KR W' t1 _ _ _ ltac:(exists R0, q; split; [exact Fq|]; split; [exact St'|]; exists []; rewrite Et, app_nil_r; reflexivity) Et) as (p0 & P0 & P1 & _ & B).
  rewrite C1, C2 in B. unfold bdec_of in B. apply Z.eqb_neq in Ch1. rewrite Ch1 in B. assert (S3 : D.stands (l_end l0) = pos) by (unfold D.stands; rewrite Ac; reflexivity).
  assert (Pz : pos' = (p0 + Z.max 0 (Q.rq_cl (c_rq (l_end l0))))%Z) by (destruct (Q.rq_cl (c_rq (l_end l0)) <? 0)%Z eqn:N0; [apply Z.ltb_lt in N0|apply Z.ltb_ge in N0]; destruct B as (_ & B); lia).
  assert (Lk : (0 <= PL.blen K)%Z) by (unfold PL.blen; lia). split; [lia|]. split; [exact S2|]. rewrite S3, Ac. cbn [got]. rewrite E1, length_app. unfold PL.blen in *. lia.
Qed.
(** The length that a request holds came from [ngx_atoof], or is the -1 of a
    new request: an [off_t] holds it (DELTA-O13-B). *)
Lemma cl_step s s' : CStep Q.conf_default V Call Disp PCall KR s s' -> (Q.rq_cl (c_rq s) < 2 ^ 63)%Z -> (Q.rq_cl (c_rq s') < 2 ^ 63)%Z.
Proof.
  assert (Pr : forall q x o, Q.Rec q x -> PCall x o -> (Q.rq_cl q < 2 ^ 63)%Z -> (P.out_content_length_n o < 2 ^ 63)%Z).
  { intros q x o Rc Pc L. rewrite (cs_prh _ _ _ _ _ _ _ CS _ _ Pc). pose proof (Q.rc_cl_n _ _ Rc) as E. rewrite <- E in L. clear E Rc Pc. assert (A : forall bs, (P.spec_atoof bs <= 9223372036854775807)%Z) by (intros bs; exact (proj2 (P.spec_atoof_repable bs))).
    assert (B : (match P.in_content_length x with Some bs => P.spec_atoof bs | None => P.in_content_length_n x end < 2 ^ 63)%Z) by (destruct (P.in_content_length x) as [bs|]; [specialize (A bs); lia|exact L]).
    unfold P.spec_process_request_header. cbv zeta. repeat match goal with |- context [if ?b then _ else _] => destruct b; cbn [P.out_content_length_n]; try exact L; try exact B | |- context [match P.in_transfer_encoding x with _ => _ end] => destruct (P.in_transfer_encoding x) end; try exact B.
    all: destruct (P.in_content_length x); cbn [P.out_content_length_n]; repeat match goal with |- context [if ?b then _ else _] => destruct b; cbn [P.out_content_length_n] end; exact B || exact L. }
  intros S L. destruct S; cbn [c_rq] in *; try exact L; exact (Pr _ _ _ ltac:(eassumption) ltac:(eassumption) L).
Qed.
Lemma px_cl s n l : X.prun cdp host s -> nth_error (D.s_lives (X.p_n s)) n = Some l -> (Q.rq_cl (c_rq (D.l_end l)) < 2 ^ 63)%Z.
Proof.
  intros R El. destruct (px_reads_as s R) as (_ & x & t & Rx & N & A). destruct (live_of _ _ _ _ _ N A El) as (l0 & El0 & ->). cbn [ml D.l_end].
  pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ x Rx) as L1. destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ L1) as (i' & E' & L & Ls & _). unfold x_j in El0. rewrite <- Ls in El0.
  destruct (life_facts V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i' E' n l0 L El0) as (St & _).
  destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i' E' L) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (Ch & _). pose proof (two_at _ _ _ (sm_lives _ _ Sm) n) as T. rewrite El0 in T. destruct (nth_error (j_lives j) n) as [l1|] eqn:El1; [|destruct T]. destruct T as (T1 & _).
  destruct (follows_form IR K0 IRm _ _ _ (proj2 (chain_nth V Call Disp PCall KR IR K0 _ Ch n l1 El1))) as (K & R0 & q & Eb & Fq). rewrite T1 in Eb. rewrite Eb in St.
  assert (B : (Q.rq_cl (c_rq (start_in K R0 q)) < 2 ^ 63)%Z) by (cbn [start_in c_rq]; rewrite (Q.fr_cl _ Fq); reflexivity). clear - CS St B. induction St as [|s s1 s2 S _ IH]; [exact B|]. exact (IH (cl_step _ _ S B)).
Qed.
End PX.
