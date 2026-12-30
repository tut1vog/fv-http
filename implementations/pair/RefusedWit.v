(** * IV1266, IV1267 (file RefusedWit): the refusal of DELTA in the words of
      SD 2.0

    [RefusedLined] speaks of each execution in which the origin may refuse.
    Here is one in which it does: [RefusedRun.refused_history], a GET with one
    long header line that the proxy takes and the origin answers with 400.

    - [header_begun] (IV1266): an nginx that is in the header section of a
      request has taken an octet of it, so [PairFacts.half] tells where it
      stands;
    - [refused_told] (IV1267): the history has the facts that the refusal
      consists of.  At one moment the origin has read a part of request 0 and
      no more; at the end its page is written whole, was read whole by the
      proxy as the response to request 0, and passed on to the client; the
      origin gave the request up and closed; no request was read whole.  The
      three conclusions of [RefusedLined] hold of it;
    - [refused_sharp]: with one use more, of the page for another request, the
      same history has a desync.  So the conclusion is not empty.
    No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice.
From NginxFV Require SpecBodyEnd SpecRequestInit SpecTarget SpecChunked.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxNormal NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace NgxOctets.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqAgree RespAgree PartRead PairFacts PairSD Refused RefusedReads.
From DMJoint Require PartAll PairRun RefusedLong RefusedRun.
From IVPair Require Import PairPlace PairLined RefusedFacts RefusedLined.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation len := List.length.
Local Abbreviation got := IVNgxCaller.got.

(** ** Behind the request line there is an octet *)
Section OF.
Variables (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KR).
Local Abbreviation Step := (CStep Q.conf_default V Call Disp PCall KR).
Local Abbreviation At := (IVNgxCallerRun.At Q.conf_default V Call Disp PCall KR).
Local Abbreviation cdx := (ocd V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Seen := (Seen V Call Disp PCall KR IR BR CR K0 Expects).
Definition past (s : cst) : Prop := match c_ph s with PLine _ | PEnd _ => False | _ => True end.
Lemma line_pos c k : (0 <= CL.c_pos c)%Z -> RL.r_rc (line_call c) = RL.NGX_OK -> RL.r_pos (line_call c) = Some k -> (0 < k)%Z.
Proof.
  intros P0 Rc Ps. unfold line_call, RL.parse in Rc, Ps. pose proof (RL.run_pos (CL.cbuf c) (CL.c_pos c) (skipn (Z.to_nat (CL.c_pos c)) (CL.cbuf c)) (CL.c_m c)) as P.
  destruct (RL.run _ _ _ _) as [k' s|k' s|rc s]; cbn [RL.finish RL.r_pos RL.r_rc] in *; [discriminate Rc|injection Ps as <-; lia|discriminate Ps].
Qed.
Lemma past_pos s s' : Star s s' -> At s -> (past s -> forall a, scan s = Some a -> (0 < a)%Z) -> past s' -> forall a, scan s' = Some a -> (0 < a)%Z.
Proof.
  induction 1 as [s|s s1 s2 X _ IH]; intros I J; [exact J|]. apply IH; [exact (at_step _ _ _ _ _ _ _ _ I X)|]. clear IH. intros T b Eb.
  assert (Old : past s -> (0 < b)%Z).
  { intros T0. destruct (scan s) as [a|] eqn:Ea; [pose proof (J T0 a eq_refl); pose proof (scan_mono _ _ _ _ _ _ _ _ _ _ I X Ea Eb); lia|]. unfold past, scan in *. destruct (c_ph s) as [| | | | | | |e]; try discriminate Ea. destruct T0. }
  destruct X; unfold past in *; cbn [c_ph] in *; try (exact (Old Logic.I)); try contradiction T.
  unfold scan in Eb. cbn [c_ph] in Eb. injection Eb as <-. unfold IVNgxCallerRun.At in I. cbn [c_ph] in I. destruct I as (St & _). destruct (line_inv c St) as (D & R & _). pose proof (CL.reach_bound _ _ _ _ _ R) as (P1 & P2).
  match goal with H1 : RL.r_rc _ = RL.NGX_OK, H2 : RL.r_pos _ = Some _ |- _ => pose proof (line_pos c _ ltac:(lia) H1 H2) end. lia.
Qed.
Theorem header_half s o hc : Seen s -> D.s_cur s = Some o -> c_ph (D.o_c o) = PHead hc -> exists b e, half s = Some (b, e).
Proof.
  intros (x & t & X & N & A) Eo Ph. destruct (cur_same _ _ _ _ N A Eo) as (o0 & Eo0 & Q1 & Q2 & Q3 & Q4).
  assert (Lo : D.o_left o = true).
  { destruct (D.o_left o) eqn:Lo; [reflexivity|exfalso]. pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) as El. destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ El) as (i' & E' & L & _ & _ & Cu). unfold x_j in *. rewrite Eo0 in Cu. destruct Cu as (o' & Eo' & B1 & B2 & _ & B3 & B4 & _).
    destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i' E' L) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (_ & Iv). rewrite (sm_cur _ _ Sm), Eo' in Iv.
    destruct (ob_done _ _ _ _ _ _ _ _ _ _ _ _ Iv ltac:(congruence)) as ((W & pos & out & E) & _). rewrite B1, Q1, Ph in E. discriminate E. }
  rewrite Lo in Q2. destruct (object_facts V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf x o0 X Eo0 Q2) as (St & _).
  destruct (begun_place V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf x X (len (j_lives (x_j x))) (o_beg o0) (o_tb o0)) as (K & r & q & Eb & F & _ & _); [right; split; [reflexivity|]; exists o0; auto|].
  rewrite Q1, Q3 in *. rewrite Eb in St. destruct (entry_refines K _ _ _ _ _ _ _ _ _ F St) as (t1 & R1 & Rl). pose proof (srel_scan _ _ _ Rl) as Sc. pose proof (sr_ph _ _ _ Rl) as Pr. rewrite Ph in Pr.
  destruct (c_ph t1) as [| |h1| | | | |] eqn:P1; cbn [prel] in Pr; try contradiction Pr.
  assert (A1 : scan t1 = Some (HSC.h_d h1 + HSC.h_pos h1)%Z) by (unfold scan; rewrite P1; reflexivity). rewrite A1 in Sc. cbn [option_map] in Sc.
  assert (Pos : (0 < HSC.h_d h1 + HSC.h_pos h1)%Z) by (refine (past_pos _ _ R1 (at_start _ _ _ _ _ _ r q F) _ _ _ A1); [intros []|unfold past; rewrite P1; exact Logic.I]).
  unfold half. rewrite Eo, Lo. unfold taken. rewrite Eb, Sc. cbn [scan start_in c_ph CL.c_d CL.c_pos]. destruct (Nat.eqb_spec (Z.to_nat (PL.blen K + (HSC.h_d h1 + HSC.h_pos h1) - (0 + PL.blen K))) 0) as [Z0|_]; [unfold PL.blen in *; lia|]. eauto.
Qed.
End OF.
Theorem header_begun cd s o hc : Contracts cd -> O.origin_run cd s -> D.s_cur s = Some o -> c_ph (D.o_c o) = PHead hc -> exists b e, half s = Some (b, e).
Proof.
  intros [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf] R. exact (header_half V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf s o hc (reads_as V Call Disp PCall KR IR BR CR K0 Expects _ R)).
Qed.

(** ** A request behind its first line, with no request before it *)
Definition behind (c : cst) : Prop := match c_ph c with PLine _ | PHost _ _ | PEnd (E09 _) => False | _ => True end.
Lemma behind_step cf V Call Disp PCall KR a b : CStep cf V Call Disp PCall KR a b -> behind a -> behind b.
Proof.
  intros S. destruct S; unfold behind; cbn [c_ph]; auto; try contradiction.
  unfold body_of. destruct (_ =? 1)%Z; [auto|]. destruct (_ <? 0)%Z; auto.
Qed.
Definition Stood (s : D.st) : Prop := D.s_lives s = [] /\ exists o, D.s_cur s = Some o /\ D.o_left o = true /\ behind (D.o_c o).
Lemma stood_wide cd s s' : NR.wide cd (sized_step cd) s s' -> D.s_lives s' = [] -> Stood s -> Stood s'.
Proof.
  intros W E' (E & o & Eo & Lo & Bo). split; [exact E'|]. destruct W as [S|L|a b _ _ _ _ _ ->]; [|destruct L|cbn [D.s_cur]; eauto].
  - destruct (sized_moves _ _ _ S) as [Sd|h b u A|x u A].
    + destruct Sd; cbn [D.s_cur D.s_lives] in *; try discriminate Eo; try solve [exists o; auto]; injection Eo as <-; cbn [D.o_left D.o_c] in *; subst; try discriminate Lo;
        try solve [eexists; split; [reflexivity|]; cbn [D.o_left D.o_c]; split; [first [reflexivity|assumption]|]; first [assumption|eapply behind_step; [|exact Bo]; first [eassumption|apply SClose; assumption]]].
      all: try (cbn in E'; discriminate E'). all: eexists; split; [reflexivity|]; split; [reflexivity|]; cbn [D.o_c]; try exact Bo. all: match goal with X := _ : cst, Y := _ : cst |- _ => unfold behind; cbn; unfold body_of; destruct (_ =? 1)%Z; [exact Logic.I|]; destruct (_ <? 0)%Z; exact Logic.I end.
    + destruct A. cbn [D.s_cur] in *. injection Eo as <-. eexists. split; [reflexivity|]. auto.
    + destruct A. cbn [D.s_cur] in *. injection Eo as <-. eexists. split; [reflexivity|]. auto.
  - cbn [D.s_cur] in *. injection Eo as <-. eexists. split; [reflexivity|]. split; [reflexivity|]. cbn [D.o_c] in *. eapply behind_step; [|exact Bo]. match goal with X : NR.refuses _ _ _ _ _ _ |- _ => exact (proj1 (NR.refuses_step _ _ _ _ _ _ X)) end.
  - cbn [D.s_cur] in *. injection Eo as <-. cbn [D.o_c] in Bo. unfold behind in Bo. match goal with X : c_ph _ = PEnd (E09 _) |- _ => rewrite X in Bo end. destruct Bo.
Qed.

(** ** The history *)
Import RefusedLong RefusedRun.
Local Abbreviation cdw := DMNginx.NgxNormal.cdw.
Local Abbreviation hostb := PairRun.hostb.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation answering := (Line (Up 0) ToClient).
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).
Local Abbreviation History := (jo_hist (X.nginx_proxy cdw (ReqLineStep.zs hostb)) (refusing_origin cdw) once []).
Local Abbreviation RDom := (RDom cdw cdw hostb once []).
Local Abbreviation Upto := (RUpto cdw cdw hostb).
Local Abbreviation rsays := (rsays cdw cdw hostb).
Lemma cdw_expecting : Expecting cdw. Proof. intros c []. Qed.
Lemma host_there : hostb <> []. Proof. discriminate. Qed.
Local Abbreviation Ct := PairRun.cdw_contracts.
Local Abbreviation Nh := host_there.
Local Abbreviation Ex := cdw_expecting.
Definition page_len : nat := Eval vm_compute in len epage.
Definition down_len : nat := Eval vm_compute in len ptext.
Lemma none_whole s i a z fin : D.s_lives s = [] -> req_at cdw s i <> Some (a, z, Complete, fin).
Proof. intros E G. unfold req_at in G. rewrite E in G. destruct i; cbn in G; [|discriminate G]. destruct (half s) as [(b, e)|]; discriminate G. Qed.
Lemma half_left s o x : D.s_cur s = Some o -> half s = Some x -> D.o_left o = true.
Proof. intros E H. unfold half in H. rewrite E in H. destruct (D.o_left o); [reflexivity|discriminate H]. Qed.
Lemma one_read s : len (D.s_lives s) = 1 -> exists q z, req_at cdw s 0 = Some (q, z, Complete, true).
Proof. intros L. unfold req_at. destruct (D.s_lives s) as [|l ls]; [discriminate L|]. cbn [nth_error]. eauto. Qed.
Definition EndFacts (R : cfact -> Prop) : Prop := R (Put answering 0 0 page_len Complete true) /\ R (Written answering page_len) /\ R (Answer (Up 0) 0 0) /\
  R (Got answering 0 0 page_len Complete true) /\ R (Paired (Up 0) 0 0) /\ R (Shuts answering) /\ R (Source 0 0 0) /\ R (Put to_client 0 0 down_len Complete true) /\ R (Written to_client down_len) /\ R (Answer Down 0 0).
Lemma end_says c p r s u : D.s_shut s = true -> D.s_resp s = [D.OutEv 0 true epage D.Whole] -> D.s_wire s = epage -> X.p_cs p = [u] -> X.u_rd u = [X.Rd 0 (Some (len epage)) true 0] ->
  D.s_resp (X.p_n p) = [D.OutEv 0 true ptext D.Whole] -> D.s_wire (X.p_n p) = ptext -> X.p_src p = [(0, Some (0, 0))] -> EndFacts (says cdw cdw c p r s).
Proof.
  intros A4 P1 P2 U1 U2 D1 D2 D3. unfold EndFacts. cbn [says put PairFacts.got wrote gave_for took_for shuts]. unfold on_conn, resp_at, rd_at. rewrite A4, P1, P2, U1, D1, D2, D3. cbn [nth_error option_map]. rewrite U2.
  split; [vm_compute; reflexivity|]. split; [vm_compute; lia|]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [left; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; lia|reflexivity].
Qed.

Section WIT.
Variables (h : nat -> joint (X.nginx_proxy cdw (ReqLineStep.zs hostb)) (refusing_origin cdw)) (k M : nat).
Hypotheses (H : History h M) (Lk : k <= M) (Rk : Ready (h k)) (RM : Relayed (h M)) (Rc : RQ.Reach hostb (jo_px (h M))).
Lemma wit_dom : RDom (h M).
Proof. split; [exact (hist_run _ _ _ _ _ _ H M (le_n M))|exact Rc|exact (epage_paged _ (proj1 (re_page _ RM)))]. Qed.
Local Abbreviation Dm := wit_dom.
Lemma wit_none j i a z fin : j <= M -> ~ rsays (h j) (Got asking i a z Complete fin).
Proof.
  intros K G. apply (r_last_so cdw cdw hostb once [] Ct Ct Nh Ex h M H Dm j _ K) in G; [|reflexivity]. unfold RefusedFacts.rsays in G. cbn [says PairFacts.got] in G. exact (none_whole _ _ _ _ _ (proj1 (proj2 (proj2 (re_got _ RM)))) G).
Qed.
Lemma wit_lives j : j <= M -> D.s_lives (jo_or (h j)) = [].
Proof.
  intros K. destruct (D.s_lives (jo_or (h j))) as [|l ls] eqn:E; [reflexivity|exfalso]. refine (wit_none j 0 (first_of cdw l) (PairFacts.life_end cdw l) true K _). unfold RefusedFacts.rsays. cbn [says PairFacts.got]. unfold req_at. rewrite E. reflexivity.
Qed.
(** Where the origin stood when it refused. *)
Lemma wit_part : (exists z, 0 < z /\ rsays (h k) (Got asking 0 0 z SoFar true)) /\ Stood (jo_or (h k)).
Proof.
  destruct (ry_refuses _ Rk) as (o & s2 & Eo & Rf & w & E2).
  assert (P : exists hc, c_ph (D.o_c o) = PHead hc).
  { inversion Rf; subst; cbn [c_ph] in *; try discriminate E2; try (eexists; match goal with X : _ = D.o_c o |- _ => rewrite <- X end; reflexivity); eauto. }
  destruct P as (hc & P). pose proof (r_dom_at cdw cdw hostb once [] h M H Dm k Lk) as Dk. pose proof (wit_lives k Lk) as Lv.
  assert (Hb : exists b e, half (jo_or (h k)) = Some (b, e)).
  { destruct (joint_split _ _ _ _ _ _ (rd_run _ _ _ _ _ _ Dk)) as [(j0 & J0 & E)|(j1 & s3 & _ & _ & _ & (o1 & C1 & _ & _ & _ & _ & _ & (e1 & C3) & _) & _)].
    - rewrite E in Eo |- *. exact (header_begun cdw _ o hc Ct (DMJoint.PartAll.origin_of _ _ _ _ _ _ J0) Eo P).
    - pose proof (eq_trans (eq_sym C1) Eo) as Q. injection Q as ->. rewrite P in C3. discriminate C3. }
  destruct Hb as (b & e & Hb). assert (G : rsays (h k) (Got asking 0 b e SoFar true)) by (unfold RefusedFacts.rsays; cbn [says PairFacts.got]; unfold req_at; rewrite Lv, Hb; reflexivity).
  destruct (r_got_req _ _ _ _ _ Ct Ct Nh Ex (h k) _ _ _ _ _ Dk G) as (z' & Pu & L & _). assert (b = 0).
  { cbn [put] in Pu. unfold on_conn, att_at in Pu. destruct (nth_error (X.p_cs (jo_px (h k))) 0) as [u|] eqn:Eu; [|discriminate Pu]. destruct (nth_error (X.u_att u) 0) as [a1|] eqn:Ea; [|discriminate Pu]. injection Pu as <- _. exact (proj2 (XF.px_request _ _ _ _ _ _ _ (rd_px _ _ _ _ _ _ Dk) Eu Ea)). }
  subst b. split; [exists e; auto|]. split; [exact Lv|]. exists o. split; [exact Eo|]. split; [exact (half_left _ _ _ Eo Hb)|]. unfold behind. rewrite P. exact Logic.I.
Qed.
Lemma wit_quit : rsays (h M) (Quit asking 0).
Proof.
  assert (S : Stood (jo_or (h M))).
  { assert (G : forall j, k <= j -> j <= M -> Stood (jo_or (h j))).
    { induction 1 as [|j L IH]; intros K; [exact (proj2 wit_part)|]. specialize (IH ltac:(lia)). destruct (r_or_step _ _ _ _ _ _ (r_step_at cdw cdw hostb once [] h M H j K)) as [E|W]; [rewrite E; exact IH|exact (stood_wide _ _ _ W (wit_lives _ K) IH)]. }
    exact (G M Lk (le_n M)). }
  destruct S as (Lv & o & Eo & Lo & Bo). unfold RefusedFacts.rsays. cbn [says quit]. unfold quits. rewrite Lv. split; [reflexivity|]. split; [eauto|]. split; [|left; exact (proj2 (proj2 (proj2 (re_got _ RM))))].
  intros [X|(_ & o1 & v & Eo1 & _ & Q)]; [rewrite Lv in X; cbn in X; lia|]. pose proof (eq_trans (eq_sym Eo1) Eo) as Q1. injection Q1 as ->. unfold behind in Bo. rewrite Q in Bo. exact Bo.
Qed.
(** What the end of the history shows. *)
Lemma wit_end : EndFacts (rsays (h M)).
Proof. destruct RM as [(_ & _ & _ & A4) (P1 & P2) (u & U1 & U2 & _) (D1 & D2 & D3)]. exact (end_says _ _ _ _ u A4 P1 P2 U1 U2 D1 D2 D3). Qed.
(** The proxy had read its client's request whole. *)
Lemma wit_client : exists q z, rsays (h k) (Got from_client 0 q z Complete true).
Proof.
  destruct (one_read _ (proj2 (ry_read _ Rk))) as (q & z & G). exists q, z. exact G.
Qed.
End WIT.

(** IV1267 *)
Theorem refused_told : exists h k M z, History h M /\ RDom (h M) /\ k <= M /\ 0 < z /\ let F := Upto h M in let D := Did F in
  (F k (Got asking 0 0 z SoFar true) /\ (forall j i a y fin, ~ F j (Got asking i a y Complete fin)) /\ F M (Quit asking 0)) /\
  (F M (Put answering 0 0 page_len Complete true) /\ F M (Written answering page_len) /\ F M (Shuts answering) /\ F M (Got answering 0 0 page_len Complete true) /\ F M (Paired (Up 0) 0 0)) /\
  (F M (Source 0 0 0) /\ F M (Put to_client 0 0 down_len Complete true) /\ F M (Written to_client down_len)) /\
  (D (TRDesync.Made_at (answering, 0) (asking, 0)) /\ D (TRDesync.Asked (asking, 0) (xid (Up 0) 0)) /\ (forall p, p < page_len -> D (TRDesync.Used (answering, p) (xid (Up 0) 0))) /\ exists q, D (TRDesync.Passed (to_client, 0) (answering, 0) (from_client, q))) /\
  TRCommon.Core (Said F) /\ TRTwice.Backed (Said F) D /\ ~ TRUnits.Desync_u D (Took_all F) (Unsent_all F).
Proof.
  destruct refused_history as (h & k & M & H & Lk & Rk & RM & Rc). pose proof (wit_dom h M H RM Rc) as Do. destruct (wit_part h k M H Lk Rk RM Rc) as ((z & Z0 & G) & _). destruct (wit_end h M RM) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10). destruct (wit_client h k Rk) as (q & y & Gc).
  pose proof (r_dom_at cdw cdw hostb once [] h M H Do k Lk) as Dk. assert (U : forall f, rsays (h M) f -> Upto h M M f) by (intros f A; split; [apply le_n|exact A]). assert (Uk : forall f, rsays (h k) f -> Upto h M k f) by (intros f A; split; [exact Lk|exact A]).
  exists h, k, M, z. split; [exact H|]. split; [exact Do|]. split; [exact Lk|]. split; [exact Z0|]. cbv zeta.
  assert (St : Stands (Upto h M) (Up 0) 0 0) by (exists k, z, SoFar, true; exact (Uk _ G)). assert (Sd : Stands (Upto h M) Down 0 q) by (exists k, y, Complete, true; exact (Uk _ Gc)).
  split; [split; [exact (Uk _ G)|split; [intros j i a y0 fin (K & A); exact (wit_none h M H RM Rc j i a y0 fin K A)|exact (U _ (wit_quit h k M H Lk Rk RM Rc))]]|]. split; [auto 6|]. split; [auto|]. split.
  - split; [eapply D_made; eauto|]. split.
    + destruct (r_got_put cdw cdw hostb once [] Ct Ct Nh Ex (h k) _ _ _ _ _ _ Dk G) as [X|(z' & P & L & W & _)]; [discriminate X|]. eapply D_asked; [exact (Uk (Put asking 0 0 z' Complete true) P)|exact (Uk _ W)|exact Z0|lia].
    + split; [intros p Lp; eapply D_used; [exact (U _ E4)|exact (U _ E5)|lia]|]. exists q. eapply D_passed; eauto.
  - split; [exact (refused_core cdw cdw hostb once [] Ct Ct Nh Ex h M H Do)|]. split; [exact (refused_backed cdw cdw hostb once [] Ct Ct Nh Ex h M H Do)|exact (refused_safe cdw cdw hostb once [] Ct Ct Nh Ex h M H Do)].
Qed.
(** The page used for another request would be a desync. *)
Theorem refused_sharp : exists h M, History h M /\ RDom (h M) /\ TRDesync.Desync (fun d => Did (Upto h M) d \/ d = TRDesync.Used (answering, 0) (xid (Up 0) 1)).
Proof.
  destruct refused_told as (h & k & M & z & H & Do & _ & _ & _ & (P & W & _) & _ & (Md & As & _) & _). exists h, M. split; [exact H|]. split; [exact Do|]. right. left.
  exists answering, 0, page_len, TRDesync.Over, 0, (asking, 0), (xid (Up 0) 0), (xid (Up 0) 1). split; [left; eapply D_whole; [exact P|exact W|vm_compute; lia]|]. split; [vm_compute; lia|].
  split; [left; exact Md|]. split; [left; exact As|]. split; [right; reflexivity|]. intros Q. apply xid_one in Q as (_ & Q). discriminate Q.
Qed.
