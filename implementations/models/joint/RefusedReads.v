(** * DELTA58: both nginx take the response to a refused request alike

    [Refused] left open how the proxy reads the last response of an origin
    that refused.  Here, for each execution in which the origin also refuses:

    - [asked_line]: the text that the proxy wrote for a request begins with a
      line that nginx's parser takes whole, with the method of that request;
    - [refusal_gave]: so the origin frames the refusal of it for the same
      method that the proxy will read it with.  The refusal is a final
      response, given whole, to the request with that number ([Gave]);
    - [refused_shape]: such a refusal is never one that the parser of the line
      gives ([RfLine]: a bad line or version), and has a head;
    - [refused_agree]: response [n] that the proxy read is response [n] that
      the origin gave, also when this is the refusal: same beginning, same
      request, and the same end if the proxy found it whole.
    The client's request must be one of [Reach], as before.  [Paged] is a bound
    on a number: the length of the page can be held in an [off_t].  No axiom. *)
From Stdlib Require Import String ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets RSer Response.
From FvHttp Require NgxReqLine.
From NginxFV Require SpecBodyEnd SpecRequestInit SpecTarget SpecChunked.
From FvNgxBridge Require ReqLineStep ImplDecide IVNgxTarget.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds.
From DMNgxProxy Require NgxProxy NgxProxyFacts.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace HccWhose NgxSpans.
From IVLife Require NgxPlace NgxSpans NgxLateNext NgxEarlyNext.
From DMJoint Require RoleRun RespHead.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead Refused LineRead.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation Bs := (Forall ST.isb).

Lemma app_inj_length {T : Type} (a b c d : list T) : a ++ b = c ++ d -> length a = length c -> a = c /\ b = d.
Proof. revert c. induction a as [|x a IH]; intros [|y c] E L; try discriminate L; [auto|]. injection E as -> E. injection L as L. destruct (IH _ E L) as (-> & ->). auto. Qed.
Lemma start_inj K1 R1 q1 K2 R2 q2 : start_in K1 R1 q1 = start_in K2 R2 q2 -> K1 = K2 /\ R1 = R2.
Proof.
  unfold start_in. intros E. injection E as E1 E2 _ _. assert (Ln : length K1 = length K2) by (unfold PL.blen in *; lia). apply app_inj_length in E1; [exact E1|exact Ln].
Qed.

(** ** The client's line, from the proxy's own run *)
Section PX.
Variables (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop) (host : list Z).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation Klog := (klog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KR).
Lemma life_bytes i E : Klog i E -> Bs (j_got (i_j i)) -> forall n l, nth_error (j_lives (i_j i)) n = Some l ->
  exists K R0 q D g, l_beg l = start_in K R0 q /\ Q.Fresh q /\ l_te l = l_tb l ++ D /\ Bs (R0 ++ D) /\ l_te l = K0 ++ g.
Proof.
  intros R Bg. induction n as [|n IH]; intros l El; destruct (NgxPlace.life_facts V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E _ l R El) as (_ & _ & d & d2 & _ & Te & Eg).
  - destruct (proj1 (NgxPlace.begun_facts V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf i E 0 _ _ R (NgxPlace.begun_life _ _ _ El)) eq_refl) as (w & q & Eb & Fq & Tb).
    exists K0, w, q, d, (w ++ d). split; [exact Eb|]. split; [exact Fq|]. split; [exact Te|]. rewrite Te, Tb, <- !app_assoc in Eg. apply app_inv_head in Eg. rewrite Eg, app_assoc in Bg. apply Forall_app in Bg as (Bg & _). split; [exact Bg|]. rewrite Te, Tb, app_assoc. reflexivity.
  - destruct (NgxPlace.begun_before _ _ _ _ (NgxPlace.begun_life _ _ _ El)) as (l0 & E0). destruct (IH l0 E0) as (K & R0 & q & D & g & Eb & Fq & Te0 & B0 & G0).
    destruct (NgxLateNext.exchange V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf i E n l0 _ _ R E0 (NgxPlace.begun_life _ _ _ El)) as (K1 & R1 & q1 & D1 & M & K' & R2 & q' & out & t & Eb1 & _ & Te1 & Tb & _ & Es & Fq' & X & _).
    assert (R1 = R0) as -> by (rewrite Eb in Eb1; symmetry; exact (proj2 (start_inj _ _ _ _ _ _ Eb1))).
    assert (D1 = D) as -> by (rewrite Te0 in Te1; apply app_inv_head in Te1; congruence). rewrite X in B0. apply Forall_app in B0 as (_ & B2).
    exists K', R2, q', d, (g ++ d). split; [exact Es|]. split; [exact Fq'|]. split; [exact Te|]. rewrite Te, Tb, G0, <- !app_assoc in Eg. apply app_inv_head in Eg. rewrite Eg in Bg. apply Forall_app in Bg as (_ & Bg). apply Forall_app in Bg as (Bg & _).
    split; [apply Forall_app; auto|]. rewrite Te, Tb, G0, app_assoc. reflexivity.
Qed.
Lemma line_shown s : FromLine s -> Bs (got (c_ph s)) -> exists l, LineShown (c_rq s) l.
Proof.
  intros (c & k & ver & L & El & Ep & z & Eg) B. assert (Bb : Bs (CL.cbuf c)) by (rewrite Eg in B; apply Forall_app in B; apply isb_skipn; apply B).
  destruct (line_continuity c k ver [] L) as (_ & _ & _ & _ & Lb & _). pose proof (proj1 (proj2 L)) as Rc. rewrite Lb in Rc, Ep.
  destruct (ST.target_end _ Bb Rc) as (f & a & e & Sp & _). eexists. exists f, a, e. rewrite Ep. split; [exact Sp|reflexivity].
Qed.
(** The line that a request of the client shows is one that nginx's parser
    found in octets. *)
Theorem px_line s n l lo : X.prun (ocd V Call Disp PCall KR IR BR CR K0 Expects) host s -> Bs (D.s_got (X.p_n s)) -> nth_error (D.s_lives (X.p_n s)) n = Some l -> LineShown (c_rq (D.l_end l)) lo ->
  exists t, FromLine t /\ Bs (got (c_ph t)) /\ LineShown (c_rq t) lo.
Proof.
  intros R Bg El Ln. destruct (px_reads_as V Call Disp PCall KR IR BR CR K0 Expects host s R) as (_ & x & t & Rx & N & A). destruct (live_of _ _ _ _ _ N A El) as (l0 & El0 & ->). cbn [ml D.l_end] in Ln.
  pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ x Rx) as L1. destruct (NgxEarlyNext.with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ L1) as (i' & E' & L & Ls & Gt & _). unfold x_j in El0. rewrite <- Ls in El0.
  assert (Bj : Bs (j_got (i_j i'))) by (rewrite Gt; change (Bs (j_got (x_j x))); rewrite <- (nr_got _ _ N), (al_got _ _ A); exact Bg).
  destruct (life_bytes i' E' L Bj n l0 El0) as (K & R0 & q & D & g & Eb & Fq & Te & B0 & _). destruct (NgxPlace.life_facts V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i' E' n l0 L El0) as (St & (W & pos & out & Ac) & d & d2 & G & Te2 & _).
  assert (d = D) as -> by (rewrite Te in Te2; apply app_inv_head in Te2; congruence). rewrite Eb in St, G. cbn [start_in c_ph got CL.c_w] in G. rewrite <- app_assoc in G.
  destruct (entry_refines K _ _ _ _ _ _ _ _ _ Fq St) as (t1 & St' & Rl). pose proof (srel_got _ _ _ Rl) as G1. rewrite G in G1. apply app_inv_head in G1. pose proof (sr_ph _ _ _ Rl) as Pr. rewrite Ac in Pr.
  assert (Hl : has_line (c_ph t1) = true) by (destruct (c_ph t1) as [| | | | | | |et]; cbn [prel] in Pr; try contradiction Pr; destruct et; try discriminate Pr; reflexivity).
  pose proof (run_has_line _ _ _ _ _ _ _ _ _ Fq St' Hl) as Fl. assert (B1 : Bs (got (c_ph t1))) by (rewrite <- G1; exact B0). destruct (line_shown t1 Fl B1) as (lo1 & S1).
  exists t1. split; [exact Fl|]. split; [exact B1|]. rewrite <- (shown_one _ _ _ Ln (shown_same _ _ _ Fl B1 (sr_rq _ _ _ Rl) S1)). exact S1.
Qed.
End PX.

(** ** The text of a request of the proxy *)
(** [q]: the request that [a] is. *)
Definition Lined (a : X.att) (q : request) : Prop := Letters (req_method q) /\ exists t r, X.a_text a = wline (req_method q) t r /\ NL.ngx_reqline (X.a_text a) = NL.LDone (req_method q, t, (1, 1)) r.
Theorem asked_line cd hostv p : Contracts cd -> hostv <> [] -> X.prun cd (zs hostv) p -> Reach hostv p -> Bs (D.s_got (X.p_n p)) -> forall n a q, nth_error (asked p) n = Some a -> MadeOf hostv p a q -> Lined a q.
Proof.
  intros Ct Nh R (Dm & Sh) Bg n a q E Mq. unfold asked in E. destruct (X.p_cs p) as [|u cs] eqn:Ec; [destruct n; discriminate E|]. assert (E0 : nth_error (X.p_cs p) 0 = Some u) by (rewrite Ec; reflexivity).
  destruct (XF.px_request _ _ _ _ _ _ _ R E0 E) as ((l & o & El & Eo & Ea & Tx) & _). pose proof (text_obj _ _ _ _ Eo Ea Tx) as Tx'. rewrite Forall_forall in Dm. specialize (Dm l (nth_error_In _ _ El)).
  assert (Bx : (Z.of_nat (length (X.a_text a)) < 10 ^ 64)%Z) by (apply (short_one _ _ Sh); unfold asked; rewrite Ec; apply in_map; exact (nth_error_In _ _ E)).
  destruct (made_whole hostv (life_obj l) (X.a_text a) Nh Dm Tx' Bx (body_len _ _ _ _ _ Ct R El)) as (m & t & fs & lo & M1 & M2 & M3 & _ & Ok & Etx & _).
  destruct Mq as [(l1 & m1 & t1 & fs1 & lo1 & El1 & N1 & N2 & _ & _ & Eq) _]. rewrite El in El1. injection El1 as <-. cbn [life_obj D.o_c] in M1. rewrite <- (shown_one _ _ _ N1 M1), M2 in N2. apply ReqLineStep.zs_inj in N2. subst m1. cbv zeta in Eq.
  destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. destruct (px_line V Call Disp PCall KR IR BR CR K0 Expects (zs hostv) IRm BRm BRi CRm Xf p _ l lo R Bg El M1) as (t0 & Fl & B0 & S0).
  assert (Em : req_method q = m) by (rewrite Eq; reflexivity). unfold Lined. rewrite Em. cbv zeta in Etx. unfold qser_sp in Etx.
  destruct (made_line hostv t0 lo m t fs (flat_map ser_field_sp (made_fs hostv (of_len (X.up_len (life_obj l)) (zoct (X.body_octs (life_obj l)))) fs) ++ CRLF_b ++ zoct (X.body_octs (life_obj l))) Fl B0 S0 M2 M3 Ok) as (Lt & Ln).
  split; [exact Lt|]. exists t. eexists. split; [exact Etx|]. rewrite Etx. exact Ln.
Qed.


(** ** A request that the origin refuses *)
Section OR.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation cdo := (ocd V Call Disp PCall KR IR BR CR K0 Expects).
Variables (os : list bytes) (qs : list request).
Hypotheses (Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs) (Sh : NgxHF.Short (concat os)).
(** The octets of the request at hand, wherever its reader is. *)
Lemma at_open i E z o : klog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects i E -> enc (concat os) = j_got (i_j i) ++ z -> j_cur (i_j i) = Some o -> o_left o = true ->
  exists K R0 q t, Q.Fresh q /\ enc (concat (skipn (length (j_lives (i_j i))) os)) = got (c_ph t) ++ z /\ CStar Q.conf_default V Call Disp PCall KR (start R0 q) t /\ srel K (o_req o) t.
Proof.
  intros R Ew Eo Lo. pose proof (lives_le on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh i E z R Ew) as Le. assert (Bn : begun (i_j i) (length (j_lives (i_j i))) (o_beg o) (o_tb o)) by (right; split; [reflexivity|]; exists o; auto).
  destruct (begins_at on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os Sh i E z R Ew _ _ _ Le Bn) as (K & R0 & q & D & Eb & Fq & Ed & Er).
  destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (_ & Iv). rewrite (sm_cur _ _ Sm), Eo in Iv.
  pose proof (ob_run _ _ _ _ _ _ _ _ _ _ _ _ Iv) as St. destruct (ob_read _ _ _ _ _ _ _ _ _ _ _ _ Iv) as (d & G & Rd). rewrite (sm_got _ _ Sm), Ed in Rd. apply app_inv_head in Rd. subst d. rewrite Eb in St, G. cbn [start_in c_ph got CL.c_w] in G. rewrite <- app_assoc in G.
  destruct (entry_refines _ _ _ _ _ _ _ _ _ _ Fq St) as (t & St' & Rl). exists K, R0, q, t. split; [exact Fq|]. pose proof (srel_got _ _ _ Rl) as Gt. rewrite G in Gt. apply app_inv_head in Gt. rewrite <- Gt. split; [rewrite Er; apply app_assoc|]. auto.
Qed.
Lemma origin_open s z o : O.origin_run cdo s -> enc (concat os) = D.s_got s ++ z -> D.s_cur s = Some o -> D.o_left o = true ->
  exists K R0 q t, Q.Fresh q /\ enc (concat (skipn (length (D.s_lives s)) os)) = got (c_ph t) ++ z /\ CStar Q.conf_default V Call Disp PCall KR (start R0 q) t /\ srel K (D.o_c o) t.
Proof.
  intros R Ew Eo Lo. destruct (reads_as V Call Disp PCall KR IR BR CR K0 Expects s R) as (x & t & X & N & A). pose proof (got_of os s z Ew x t N A) as Gx. pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) as El.
  pose proof (al_cur _ _ A) as C1. rewrite (nr_cur _ _ N) in C1. unfold x_j in C1. rewrite Eo in C1. destruct (j_cur (i_j (x_i x))) as [o0|] eqn:E0; [|discriminate C1]. cbn [option_map] in C1. injection C1 as Q1 Q2 Q3 Q4 _ Q5 Q6 Q7 Q8.
  destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ El) as (i' & E' & L & Ls & Gt & Cu). rewrite E0 in Cu. destruct Cu as (o' & Eo' & A1 & A2 & A3 & _). rewrite <- Gt in Gx.
  assert (Ec : o_req o' = D.o_c o) by congruence. destruct (at_open i' E' z o' L Gx Eo' ltac:(congruence)) as (K & R0 & q & t0 & H). rewrite Ec in H.
  assert (Ll : length (D.s_lives s) = length (j_lives (i_j i'))) by (rewrite Ls; change (length (D.s_lives s) = length (j_lives (x_j x))); rewrite <- (al_lives _ _ A), (nr_lives _ _ N), length_map; reflexivity). rewrite Ll. exists K, R0, q, t0. exact H.
Qed.
Definition tried (m : bytes) : bytes := wline m [x2f] [].
Lemma empty_no K R0 q s s2 t0 code hd nine : Q.Fresh q -> CStar Q.conf_default V Call Disp PCall KR (start R0 q) t0 -> srel K s t0 -> got (c_ph t0) = [] -> ~ NR.refuses cdo s s2 code hd nine.
Proof.
  intros Fq St Rl G Rf. assert (H : forall m, Letters m -> NL.ngx_reqline (tried m) = NL.LDone (m, [x2f], (1, 1)) [] -> hd = bytes_eqb m s_HEAD).
  { intros m Lm Nu. refine (proj1 (refusal_method V Call Disp PCall KR cdo m [x2f] (tried m) [] _ Lm eq_refl Nu K R0 q s s2 t0 (zs (tried m)) [] code hd nine Fq St Rl _ Rf)). rewrite app_nil_r, G. reflexivity. }
  assert (H1 := H [x47; x45; x54] ltac:(split; [discriminate|repeat constructor]) ltac:(vm_compute; reflexivity)). assert (H2 := H s_HEAD ltac:(split; [discriminate|repeat constructor]) ltac:(vm_compute; reflexivity)). rewrite H1 in H2. vm_compute in H2. discriminate H2.
Qed.
Theorem origin_refuses s z o s2 code hd nine : O.origin_run cdo s -> enc (concat os) = D.s_got s ++ z -> D.s_cur s = Some o -> D.o_left o = true -> NR.refuses cdo (D.o_c o) s2 code hd nine ->
  exists u, nth_error os (length (D.s_lives s)) = Some u /\ forall m t x u1, Letters m -> u = m ++ SP :: x -> NL.ngx_reqline u = NL.LDone (m, t, (1, 1)) u1 ->
    hd = bytes_eqb m s_HEAD /\ nine = false /\ forall c, c_ph (D.o_c o) = PLine c -> RL.r_rc (line_call c) = RL.NGX_AGAIN.
Proof.
  intros R Ew Eo Lo Rf. destruct (origin_open s z o R Ew Eo Lo) as (K & R0 & q & t0 & Fq & Er & St & Rl). destruct (nth_error os (length (D.s_lives s))) as [u|] eqn:Eu.
  - exists u. split; [reflexivity|]. intros m t1 x1 u1 Lm Ex Nu. rewrite (from_cons os _ u Eu) in Er.
    exact (refusal_method V Call Disp PCall KR cdo m t1 u u1 x1 Lm Ex Nu K R0 q _ s2 t0 z _ code hd nine Fq St Rl Er Rf).
  - exfalso. apply nth_error_None in Eu. rewrite skipn_all2 in Er by exact Eu. symmetry in Er. apply app_eq_nil in Er as (Er & _). exact (empty_no K R0 q _ s2 t0 code hd nine Fq St Rl Er Rf).
Qed.
(** The form of HTTP/0.9 comes only from a line that says so. *)
Lemma nine_star s s' : CStar Q.conf_default V Call Disp PCall KR s s' -> IVNgxCallerRun.At Q.conf_default V Call Disp PCall KR s -> forall w, c_ph s' = PEnd (E09 w) ->
  c_ph s = PEnd (E09 w) \/ exists c k ver, Line c k ver /\ (ver < 1000)%Z /\ CL.c_w c = w.
Proof.
  induction 1 as [s|s s1 s2 X _ IH]; intros I w E; [left; exact E|]. destruct (IH (at_step _ _ _ _ _ _ _ _ I X) w E) as [E1|H]; [|right; exact H]. right.
  destruct X; cbn [c_ph] in E1; try discriminate E1; try (unfold body_of in E1; repeat match type of E1 with context [if ?b then _ else _] => destruct b end; discriminate E1). injection E1 as <-. destruct I as (ver & q0 & L & _ & Eq & _). cbn [c_rq] in Eq. subst q. exists c, k, ver. split; [exact L|]. split; [assumption|reflexivity].
Qed.
Theorem origin_not_nine s z o v : O.origin_run cdo s -> enc (concat os) = D.s_got s ++ z -> D.s_cur s = Some o -> D.o_left o = true -> c_ph (D.o_c o) = PEnd (E09 v) ->
  (forall u, nth_error os (length (D.s_lives s)) = Some u -> exists m t u1, NL.ngx_reqline u = NL.LDone (m, t, (1, 1)) u1) -> False.
Proof.
  intros R Ew Eo Lo E9 Tx. destruct (origin_open s z o R Ew Eo Lo) as (K & R0 & q & t0 & Fq & Er & St & Rl). pose proof (sr_ph _ _ _ Rl) as Pr. rewrite E9 in Pr.
  destruct (c_ph t0) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr. destruct et as [| |w| | | | | |]; try discriminate Pr. cbn [got] in Er.
  destruct (nine_star _ _ St (at_start _ _ _ _ _ _ R0 q Fq) w Et) as [Q|(c & k & ver & L & Lv & Ec)]; [discriminate Q|]. destruct (line_continuity c k ver z L) as (_ & V1 & _). rewrite Ec, <- Er in V1.
  destruct (nth_error os (length (D.s_lives s))) as [u|] eqn:Eu.
  - destruct (Tx u eq_refl) as (m & t & u1 & Nu). rewrite (from_cons os _ u Eu) in V1. destruct (whole_line m t u u1 Nu (concat (skipn (S (length (D.s_lives s))) os))) as (_ & V2 & _). cbv zeta in V2. rewrite V1 in V2. injection V2 as ->. lia.
  - apply nth_error_None in Eu. rewrite skipn_all2 in V1 by exact Eu. vm_compute in V1. discriminate V1.
Qed.
End OR.

Lemma refusal_is m r : NR.refusal (bytes_eqb m s_HEAD) false r = O.resp_text m r.
Proof. unfold NR.refusal, O.resp_text, O.resp_body. destruct (bytes_eqb m s_HEAD) eqn:E; reflexivity. Qed.

(** ** Both together *)
Lemma octz_bytes c : Bs (octz c). Proof. exact (IVNgxTarget.isb_zs c). Qed.
Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation PX := (X.nginx_proxy cd1 (zs hostv)).
Local Abbreviation Sized := (jo_run PX (sized_origin cd2) Cl B).
Local Abbreviation Refusing := (jo_run PX (refusing_origin cd2) Cl B).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Local Abbreviation Jw := (joint PX (refusing_origin cd2)).
Lemma client_octets O j : jo_run PX O Cl B j -> Bs (D.s_got (X.p_n (jo_px j))).
Proof.
  intros J. enough (H : exists z, octz (jo_client j) = D.s_got (X.p_n (jo_px j)) ++ z) by (destruct H as (z & H); pose proof (octz_bytes (jo_client j)) as Bc; rewrite H in Bc; apply Forall_app in Bc; apply Bc).
  induction J as [p o _ _ Co|j j' _ (z & IH) S]; [exact (proj1 Co)|]. destruct S; cbn [jo_client jo_px] in *; [|exact (proj1 H0)|eauto..].
  exists (z ++ octz x). unfold D.octz in *. rewrite map_app, IH, app_assoc. reflexivity.
Qed.
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
(** The length that each page gives can be held in an [off_t]: a text that is
    one of a refusal is one of a response with such a length. *)
Definition Paged (s : D.st) : Prop := forall e m r, In e (D.s_resp s) -> O.resp_ok r -> 400 <= O.r_code r -> D.e_text e = O.resp_text m r ->
  exists r', O.resp_ok r' /\ (Z.of_nat (length (O.r_body r')) < 2 ^ 63)%Z /\ D.e_text e = O.resp_text m r'.
Theorem refused_shape j o s2 code hd nine : Dom j -> D.s_cur (jo_or j) = Some o -> D.o_left o = true -> NR.refuses cd2 (D.o_c o) s2 code hd nine ->
  nine = false /\ (forall c, c_ph (D.o_c o) = PLine c -> RL.r_rc (line_call c) = RL.NGX_AGAIN) /\
  exists a q, nth_error (asked (jo_px j)) (length (D.s_lives (jo_or j))) = Some a /\ MadeOf hostv (jo_px j) a q /\ hd = bytes_eqb (req_method q) s_HEAD.
Proof.
  intros (J & Rc) Eo Lo Rf. pose proof (sized_joined _ _ _ _ _ _ J) as Jj. destruct (roles_run _ _ _ _ _ _ Jj) as (R1 & R2). destruct (asked_all _ _ Ct1 Nh _ R1 Rc) as (qs & Fq).
  pose proof (texts_read _ _ _ Fq) as Os. destruct (origin_got_front _ _ _ _ _ _ Jj) as (z & Ew). cbn [jo_px jo_or] in *. pose proof (client_octets _ _ J) as Bg.
  destruct Ct2 as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
  destruct (origin_refuses on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf _ qs Os (proj2 Rc) _ z o _ _ _ _ R2 Ew Eo Lo Rf) as (u & Eu & H).
  rewrite nth_error_map in Eu. destruct (nth_error (asked (jo_px j)) (length (D.s_lives (jo_or j)))) as [a|] eqn:Ea; [|discriminate Eu]. injection Eu as <-. destruct (proj1 (proxy_made _ _ _ Ct1 Nh R1 Rc _ _ Ea)) as (q & Mq).
  destruct (asked_line _ _ _ Ct1 Nh R1 Rc Bg _ _ _ Ea Mq) as (Lm & t0 & r0 & Tx & Nl). destruct (H _ _ _ _ Lm Tx Nl) as (H1 & H2 & H3). split; [exact H2|]. split; [exact H3|]. exists a, q. auto.
Qed.
Theorem refusal_gave j1 s2 : Dom j1 -> NR.last cd2 (jo_or j1) s2 -> Paged s2 -> exists e, D.s_resp s2 = D.s_resp (jo_or j1) ++ [e] /\ Gave hostv (jo_px j1) (length (D.s_resp (jo_or j1))) e.
Proof.
  intros (J & Rc) L Pg. destruct (both_inv cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j1 J Rc) as ([_ Gn _] & _). pose proof (sized_joined _ _ _ _ _ _ J) as Jj. destruct (roles_run _ _ _ _ _ _ Jj) as (R1 & R2). destruct (asked_all _ _ Ct1 Nh _ R1 Rc) as (qs & Fq).
  pose proof (texts_read _ _ _ Fq) as Os. destruct (origin_got_front _ _ _ _ _ _ Jj) as (z & Ew). cbn [jo_px jo_or] in *. pose proof (client_octets _ _ J) as Bg.
  assert (Li : forall n u, nth_error (map X.a_text (asked (jo_px j1))) n = Some u -> exists a q, nth_error (asked (jo_px j1)) n = Some a /\ X.a_text a = u /\ MadeOf hostv (jo_px j1) a q /\ Lined a q).
  { intros n u E. rewrite nth_error_map in E. destruct (nth_error (asked (jo_px j1)) n) as [a|] eqn:Ea; [|discriminate E]. injection E as <-. destruct (proj1 (proxy_made _ _ _ Ct1 Nh R1 Rc _ _ Ea)) as (q & Mq). exists a, q. do 3 (split; [first [reflexivity|assumption]|]). exact (asked_line _ _ _ Ct1 Nh R1 Rc Bg _ _ _ Ea Mq). }
  destruct Ct2 as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. destruct (jo_or j1) as [cur nx out sh g w t k ls E F] eqn:Eo. inversion L; subst; cbn [D.s_resp] in *.
  - (* a special response *) unfold D.now in Gn. cbn in Gn. eexists. split; [reflexivity|]. rewrite Gn. unfold Gave. cbn [D.e_no D.e_final D.e_upto D.e_text]. do 3 (split; [reflexivity|]).
    destruct (origin_refuses on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf _ qs Os (proj2 Rc) _ z _ _ _ _ _ R2 Ew eq_refl eq_refl ltac:(eassumption)) as (u & Eu & H). cbn [D.s_lives] in Eu.
    destruct (Li _ _ Eu) as (a & q & Ea & <- & Mq & Lm & t0 & r0 & Tx & Nl). destruct (H _ _ _ _ Lm Tx Nl) as (-> & -> & _).
    assert (Et : h ++ b = O.resp_text (req_method q) r) by (etransitivity; [eassumption|apply refusal_is]).
    destruct (Pg (D.OutEv (length ls) true (h ++ b) D.Whole) (req_method q) r ltac:(apply in_or_app; right; left; reflexivity) ltac:(assumption) ltac:(assumption) Et) as (r1 & P1 & P2 & P3). exists a, q, r1. auto.
  - (* the form of HTTP/0.9 *) exfalso. refine (origin_not_nine on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf _ qs Os (proj2 Rc) _ z _ _ R2 Ew eq_refl eq_refl ltac:(eassumption) _).
    intros u Eu. destruct (Li _ _ Eu) as (a & q & _ & <- & _ & _ & t0 & r0 & _ & Nl). eauto.
Qed.
(** The ports, when the origin refuses. *)
Lemma fit_refusing : Fit_origin (refusing_origin cd2).
Proof.
  destruct (RoleRun.fit_nginx_origin cd2) as [_ F2 F3]. split; [|exact F2|exact F3]. intros s s' S. exact (NgxFacts.on_wire _ _ (NR.wide_onward cd2 _ (sized_wide cd2) _ _ S)).
Qed.
Lemma refusing_ports j : Refusing j -> X.up_covers (jo_px j) (D.s_wire (jo_or j)).
Proof. intros J. exact (proj1 (proj2 (joint_order _ _ _ _ _ (RoleRun.fit_nginx_proxy cd1 (zs hostv)) fit_refusing J))). Qed.
Lemma refusing_roles j : Refusing j -> X.prun cd1 (zs hostv) (jo_px j) /\ NR.wide_run cd2 (sized_step cd2) (jo_or j).
Proof. induction 1 as [p o Ip Io _|j j' _ (I1 & I2) S]; [cbn in *; subst; split; constructor|]. destruct S; cbn [jo_px jo_or] in *; (split; [try exact I1|try exact I2]); econstructor; eassumption. Qed.
Lemma refusing_fed j : Refusing j -> Fed (D.s_resp (jo_or j)) (jo_px j).
Proof.
  intros J. pose proof (refusing_ports j J) as C. pose proof (NR.wide_text cd2 _ (sized_wide cd2) _ (proj2 (refusing_roles j J))) as T. unfold X.up_covers, Fed in *. destruct (X.p_cs (jo_px j)) as [|u cs]; [exact Logic.I|].
  destruct C as ((z & C) & F). split; [|exact F]. rewrite T, RH.octz_app, C, <- app_assoc. eauto.
Qed.
Lemma onward_all j j' : onward cd1 cd2 hostv Cl j j' -> More (D.s_lives (X.p_n (jo_px j))) (D.s_lives (X.p_n (jo_px j'))) /\ More (asked (jo_px j)) (asked (jo_px j')).
Proof.
  induction 1 as [|j1 j2 _ (I1 & I2) S]; [split; apply more_refl|]. destruct S; cbn [jo_px] in *; auto. destruct (asked_step _ _ _ _ H) as (M1 & M2). split; [exact (NR.more_trans _ _ _ I1 M1)|exact (NR.more_trans _ _ _ I2 M2)].
Qed.
(** Each response of the origin, the refusal too, is one for the request with
    its number, framed for the method of that request. *)
Theorem all_gave j : Refusing j -> Reach hostv (jo_px j) -> Paged (jo_or j) -> forall i e, nth_error (D.s_resp (jo_or j)) i = Some e -> Gave hostv (jo_px j) i e.
Proof.
  intros J Rc Pg i e E. destruct (joint_split _ _ _ _ _ _ J) as [(j0 & J0 & ->)|(j1 & s2 & J1 & L & T & _ & F)].
  - destruct (both_inv cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j0 J0 Rc) as ([G _ _] & _). exact (G _ _ E).
  - destruct (onward_all _ _ T) as (M1 & M2). cbn [jo_px] in M1, M2. pose proof (reach_less _ _ _ M1 M2 Rc) as Rc1. pose proof (NR.fr_resp _ _ F) as Fr. assert (Pg2 : Paged s2) by (unfold Paged in *; rewrite <- Fr; exact Pg).
    destruct (refusal_gave j1 s2 (conj J1 Rc1) L Pg2) as (e0 & Er & Gv). apply (gave_more _ _ _ _ _ M1 M2). rewrite Fr, Er in E. destruct (both_inv cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j1 J1 Rc1) as ([G _ _] & _).
    destruct (nth_snoc _ _ _ _ E) as [E1|(-> & ->)]; [exact (G _ _ E1)|exact Gv].
Qed.
Lemma wide_resp s s' : NR.wide cd2 (sized_step cd2) s s' -> More (D.s_resp s) (D.s_resp s').
Proof. intros [S|L|a b _ _ _ _ _ ->]; [exact (resp_grows _ _ _ S)| |apply more_refl]. destruct (NR.last_at _ _ _ L) as (e & o & _ & _ & _ & _ & _ & _ & _ & E & _). rewrite E. apply more_app. Qed.
Lemma paged_less s s' : More (D.s_resp s) (D.s_resp s') -> Paged s' -> Paged s.
Proof. intros (x & E) H e m r I. apply H. rewrite E. apply in_or_app. auto. Qed.
Theorem refused_reading j : Refusing j -> Reach hostv (jo_px j) -> Paged (jo_or j) -> Reading (D.s_resp (jo_or j)) (jo_px j).
Proof.
  induction 1 as [p o Ip Io _|j j' J IH S]; [cbn in Ip; subst; intros _ _; exact Logic.I|]. destruct (refusing_roles _ J) as (R1 & _). pose proof (refusing_fed _ J) as Fd. pose proof (all_gave _ J) as Gv.
  destruct S as [c p r o x H|c p r o p' H H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_client jo_px jo_net jo_or] in *; try exact IH; intros Rc Pg.
  - destruct (asked_step _ _ _ _ H) as (M1 & M2). pose proof (reach_less _ _ _ M1 M2 Rc) as Rc0. exact (reading_step cd1 hostv _ _ _ (XF.px_inv _ _ _ R1) H Fd (Gv Rc0 Pg) (IH Rc0 Pg)).
  - pose proof (wide_resp _ _ H) as M. pose proof (paged_less _ _ M Pg) as Pg0. destruct M as (x & ->). apply reading_more. exact (IH Rc Pg0).
Qed.
Theorem refused_agree j : Refusing j -> Reach hostv (jo_px j) -> Paged (jo_or j) ->
  length (answered (jo_px j)) <= length (D.s_resp (jo_or j)) /\
  forall n r, nth_error (answered (jo_px j)) n = Some r -> exists e, nth_error (D.s_resp (jo_or j)) n = Some e /\ SameResponse hostv (jo_px j) (jo_or j) n r e.
Proof.
  intros J Rc Pg. pose proof (refused_reading j J Rc Pg) as Rd. pose proof (all_gave j J Rc Pg) as G. destruct (refusing_roles _ J) as (R1 & _). pose proof (refusing_ports j J) as C.
  unfold answered, Reading, X.up_covers in *. destruct (X.p_cs (jo_px j)) as [|u cs] eqn:Ec; [split; [cbn; lia|intros [|n] r Q; discriminate Q]|]. destruct Rd as [A _ U]. split; [exact (rds_few _ _ A)|]. intros n r Q. destruct (A n r Q) as (B1 & B2 & B3 & B4 & B5).
  destruct (nth_error (D.s_resp (jo_or j)) n) as [e|] eqn:En; [|apply nth_error_None in En; lia]. exists e. split; [reflexivity|]. pose proof (G n e En) as Gv. pose proof Gv as (E1 & E2 & _). split; auto. intros b Eb. split; [exact (B5 _ Eb)|].
  pose proof (ended_used _ _ _ R1 0 u ltac:(rewrite Ec; reflexivity) n r b Q Eb) as L. destruct C as ((z & Ez) & _). apply (f_equal (@length Z)) in Ez. rewrite RH.octz_len, length_app in Ez. lia.
Qed.
End PAIR.
