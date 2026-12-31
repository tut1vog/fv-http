(** * IV1274, IV1275 (file OverNgx): each connection of nginx + nginx that is
      over is an execution of [TRLinks.pledge1]

    The histories are those of [ClientRun.Domain_w]: a client, an nginx as a
    proxy, an nginx as the origin.

    - [ngx_over] (IV1274): for the connection of the client and for the one to
      the origin: if it is over ([OverConn.Closed_out]) and its texts keep the
      connection between the exchanges ([OverText.Keeps]), its facts are those
      of a list of exchanges;
    - [ngx_expressed] (IV1275): so there is an execution of [TRMade1.RRun] that
      has seen the same, [pledge1] and [conn_side] give the same verdict of it,
      and there is no desync by [pledge1].

    A connection that is not over in this sense is not here: a response may be
    under way, or was cut.  Of a request it is enough that its end is decided.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TRRelay TRLinks TRMade1 TRHop QARead HFXInst.
From FvHttp Require NgxPassed NgxHeaders NgxReqLine NgxReq.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From FvNgxBridge Require ReqLineStep.
From IVLife Require SentText.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require Import NgxCorr NgxReadsAs ReqMade ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVDelta Require Import DeltaSerial.
From IVPair Require Import PairLined ClientTexts ClientRun GoodText ClientOwn WholeLined ConnSide PledgeSame OneConn OverConn OverText WholeConn.
From IVPair Require PairInst.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Module X := DMNgxProxy.NgxProxy.
Module I1 := FvHttp.HFXInst.

Lemma qins_at qu : forall i0 a i y, nth_error (qins i0 a qu) i = Some y <-> exists q u, nth_error qu i = Some (q, u) /\ y = I1.mkQinst (i0 + i) q u (a + len (qtext (firstn i qu))).
Proof.
  induction qu as [|[q u] qu IH]; intros i0 a i y; [split; [destruct i; discriminate|intros (q & u & E & _); destruct i; discriminate E]|]. destruct i as [|i]; cbn [qins nth_error firstn].
  - unfold qtext. cbn [map concat]. split; [intros [= <-]; exists q, u; split; [reflexivity|]|intros (q0 & u0 & [= <- <-] & ->); f_equal]; f_equal; cbn; lia.
  - rewrite IH. unfold qtext. cbn [map snd concat]. split; intros (q0 & u0 & E & ->); exists q0, u0; (split; [exact E|]); rewrite length_app, Nat.add_assoc, <- Nat.add_succ_comm; reflexivity.
Qed.

Section CONN.
Variables (F : nat -> cfact -> Prop) (u : conn) (M : nat) (px : bool) (qu : list (request * bytes)) (E : list D.out_ev).
Local Abbreviation up := (Line u ToServer).
Local Abbreviation back := (Line u ToClient).
Hypotheses (L : Lined F) (Co : Closed_out F u) (Ke : Keeps px qu E).
Hypothesis Ask : forall i a z, (exists k, F k (Put up i a z Complete true)) <-> exists q w, nth_error qu i = Some (q, w) /\ a = len (qtext (firstn i qu)) /\ z = a + len w.
Hypothesis Few : forall k i a z g fin, F k (Put back i a z g fin) -> i < len E.
Hypothesis Has : forall i e, nth_error E i = Some e -> F M (Put back i (upto E i) (upto E (S i)) (grade_of (D.e_upto e)) (D.e_final e)) /\ F M (Answer u i (D.e_no e)) /\ forall a z g fin, F M (Put back i a z g fin) -> g = grade_of (D.e_upto e).
Hypothesis Last : forall k i a z fin, F k (Put back i a z Complete fin) -> F M (Put back i a z Complete fin).
Hypothesis Tex : forall j q w, nth_error qu j = Some (q, w) -> exists cl, ReqOctets strict w q cl.
Hypothesis No : forall i e, nth_error E i = Some e -> D.e_no e = nfin (firstn i E).
Hypothesis Fi : forall e, In e E -> D.e_upto e = D.Whole -> exists q w, nth_error qu (D.e_no e) = Some (q, w) /\ Fit_text (len qu) (req_method q) e.
Lemma all_whole i e : nth_error E i = Some e -> D.e_upto e = D.Whole.
Proof.
  intros N. destruct (Has _ _ N) as (P & _ & Q). destruct (co_got _ _ Co _ _ _ _ _ _ P) as (k' & z' & G). destruct (li_got F L _ _ _ _ _ _ _ G) as [(X0 & _)|(z1 & g1 & P1 & _ & _ & W)]; [discriminate X0|]. destruct (W eq_refl) as (-> & _).
  apply Last in P1. apply Q in P1. destruct (D.e_upto e); [discriminate P1|reflexivity|discriminate P1].
Qed.
Theorem conn_over : exists xs, Talk px xs /\ All_over F u xs /\ map x_qu xs = qu.
Proof.
  assert (Aa : Answered_all px qu E).
  { constructor.
    - intros j q w N. destruct (Nat.lt_ge_cases (S j) (len qu)) as [Lj|Lj]; [pose proof (ke_ask _ _ _ Ke _ _ _ N Lj) as A; destruct (Tex _ _ _ N) as (cl & U); exists false; split; [exact (req_goes _ _ _ _ U A)|auto]|]. destruct (Tex _ _ _ N) as (cl & U). exists cl. split; [exact U|]. intros Q0. exfalso. lia.
    - exact No.
    - apply nfin_all; [exact No| |].
      + intros e I. pose proof I as I0. apply In_nth_error in I0 as (i & N). destruct (Fi e I (all_whole _ _ N)) as (q & w & Q & _). apply nth_error_Some. congruence.
      + intros j Lj. destruct (nth_error qu j) as [[q w]|] eqn:N; [|apply nth_error_None in N; lia]. destruct (proj2 (Ask j _ _) (ex_intro _ q (ex_intro _ w (conj N (conj eq_refl eq_refl))))) as (k & P).
        destruct (co_answered _ _ Co _ _ _ _ P) as (k' & i & a' & z' & g' & P' & A'). pose proof (Few _ _ _ _ _ _ P') as Li. destruct (nth_error E i) as [e|] eqn:Ei; [|apply nth_error_None in Ei; lia]. destruct (Has _ _ Ei) as (P1 & A1 & _).
        exists i, e. split; [exact Ei|]. split; [symmetry; exact (proj2 (li_start F L _ _ _ _ _ _ _ _ _ _ _ _ P' P1))|exact (li_answer F L _ _ _ _ _ _ A1 A')].
    - intros e I. pose proof I as I0. apply In_nth_error in I0 as (i & N). exact (Fi e I (all_whole _ _ N)). }
  destruct (answered_exch _ _ _ Aa) as (xs & T & Mq & Ln & At). exists xs. split; [exact T|]. split; [|exact Mq]. apply closed_over; [exact L|exact Co| | |].
  - intros i a z. rewrite Ask. unfold asks. rewrite Mq. split.
    + intros (q & w & N & -> & ->). eexists. split; [apply qins_at; eauto|]. cbn. auto.
    + intros (y & N & -> & ->). apply qins_at in N as (q & w & N & ->). exists q, w. cbn. auto.
  - intros k i a z g fin P. rewrite Ln. exact (Few _ _ _ _ _ _ P).
  - intros i g N. assert (Li : i < len E) by (rewrite <- Ln; apply nth_error_Some; congruence). destruct (nth_error E i) as [e|] eqn:Ei; [|apply nth_error_None in Ei; lia]. destruct (At _ _ Ei) as (g0 & N0 & G1 & G2 & G3 & G4). rewrite N in N0. injection N0 as <-.
    destruct (Has _ _ Ei) as (P1 & A1 & _). rewrite (all_whole _ _ Ei) in P1. exists M. rewrite G1, G2, G3, G4. auto.
Qed.
End CONN.

Section WHOLE.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation whole := (whole cd1 cd2 hostv).
Local Abbreviation Dom := (Domain_w cd1 cd2 hostv).
(** HF-X has a client write its requests by the strict grammar.  nginx passes on
    requests that are not of it ([FvHttp.NgxPassed.Passable]), so for the
    connection to the origin this is a condition on what was written there. *)
Definition Writes (qu : list (request * bytes)) : Prop := forall j q w, nth_error qu j = Some (q, w) -> exists cl, ReqOctets strict w q cl.
(** What nginx passes on is read in one way, so for a text that is written
    out the condition is decided by computing. *)
Lemma writes_one u a ca m t r fs b cl : IVLife.SentText.Text u a ca -> NgxReqLine.ngx_reqline u = NgxReqLine.LDone (m, t, (1, 1)) r -> NgxHeaders.ngx_headers r = NgxHeaders.HDone fs b ->
  ReqOctets strict u (mkRequest m t (1, 1) (map NgxReq.tp fs) b []) cl -> exists cl1, ReqOctets strict u a cl1.
Proof.
  intros [U|m0 t0 fs0 b0 P L E -> _] E1 E2 V; [eauto|]. exists cl. rewrite <- (app_nil_r u) in E1. rewrite E, FvHttp.NgxPassed.sent_split, (FvHttp.NgxPassed.line_text _ _ fs0 _ P) in E1. injection E1 as <- <- <-.
  assert (E3 : NgxHeaders.HDone fs b = NgxHeaders.HDone fs0 (b0 ++ [])) by (rewrite <- E2; exact (FvHttp.NgxPassed.headers_text fs0 (b0 ++ []) (FvHttp.NgxPassed.pa_fields _ _ _ P))). injection E3 as -> ->. rewrite app_nil_r in V. exact V.
Qed.
(** What was asked on a connection, and what its server gave there. *)
Definition asked_on (u : conn) (w : whole) (qu : list (request * bytes)) : Prop := match u with
  | Down => qu = map (fun x => (asked_at x, text_at x)) (starts_of (w_t w))
  | Up 0 => Forall2 (fun a x => snd x = X.a_text a /\ MadeOf hostv (jo_px (w_j w)) a (fst x)) (asked (jo_px (w_j w))) qu /\ Writes qu
  | Up _ => qu = [] end.
Definition gave_on (u : conn) (w : whole) : list D.out_ev := match u with Down => D.s_resp (X.p_n (jo_px (w_j w))) | Up 0 => D.s_resp (jo_or (w_j w)) | Up _ => [] end.

Section HISTORY.
Variables (h : nat -> whole) (M : nat) (px : bool).
Hypotheses (H : whist c cd1 cd2 hostv h M) (Do : Dom (h M)).
Local Abbreviation F := (Upto cd1 cd2 hostv (fun k => w_j (h k)) M).
Local Abbreviation G := (Upto_w c cd1 cd2 hostv h M).
Local Abbreviation jo := (jo_k c cd1 cd2 hostv h M H).
Local Abbreviation Lw := (whole_lined c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do).
Lemma last_line k l i a z fin : l <> Line Down ToServer -> G k (Put l i a z Complete fin) -> G M (Put l i a z Complete fin).
Proof.
  intros Nl P. destruct (put_whose c cd1 cd2 hostv h M H _ _ _ _ _ _ _ P) as [((K & J) & _)|(Q & _)]; [|contradiction]. split; [apply le_n|left].
  exact (PairInst.last_so cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex (fun k => w_j (h k)) M (wrun_joint c cd1 cd2 hostv h M H) Do k _ K J eq_refl).
Qed.
Lemma last_put k u i a z fin : G k (Put (Line u ToClient) i a z Complete fin) -> G M (Put (Line u ToClient) i a z Complete fin).
Proof. apply last_line. discriminate. Qed.
Lemma resp_down k i a z g fin : G k (Put (Line Down ToClient) i a z g fin) -> k <= M /\ resp_at (X.p_n (jo_px (w_j (h k)))) i = Some (a, z, g, fin).
Proof. intros P. destruct (put_whose c cd1 cd2 hostv h M H _ _ _ _ _ _ _ P) as [((K & J) & _)|(Q & _)]; [|discriminate Q]. split; [exact K|exact J]. Qed.
Lemma resp_up k u i a z g fin : G k (Put (Line (Up u) ToClient) i a z g fin) -> k <= M /\ u = 0 /\ resp_at (jo_or (w_j (h k))) i = Some (a, z, g, fin).
Proof. intros P. destruct (put_whose c cd1 cd2 hostv h M H _ _ _ _ _ _ _ P) as [((K & J) & _)|(Q & _)]; [|discriminate Q]. destruct u; [auto|discriminate J]. Qed.
Lemma resp_in s i a z g fin : resp_at s i = Some (a, z, g, fin) -> exists e, nth_error (D.s_resp s) i = Some e /\ g = grade_of (D.e_upto e).
Proof. unfold resp_at. destruct (nth_error (D.s_resp s) i) as [e|]; [|discriminate]. cbn. intros [= _ _ <- _]. eauto. Qed.
Lemma put_later k u i a z g fin : G k (Put (Line u ToClient) i a z g fin) -> exists z' g', G M (Put (Line u ToClient) i a z' g' fin).
Proof.
  intros P. destruct (put_whose c cd1 cd2 hostv h M H _ _ _ _ _ _ _ P) as [((K & J) & _)|(Q & _)]; [|discriminate Q].
  destruct (PairInst.put_to cd1 cd2 hostv Free [] (fun k => w_j (h k)) M (wrun_joint c cd1 cd2 hostv h M H) k M _ _ _ _ _ _ K (le_n M) J) as (z' & g' & J' & _). exists z', g'. split; [apply le_n|left; exact J'].
Qed.
Lemma down_over : Closed_out G Down -> Keeps px (map (fun x => (asked_at x, text_at x)) (starts_of (w_t (h M)))) (gave_on Down (h M)) -> exists xs, Talk px xs /\ All_over G Down xs /\ map x_qu xs = map (fun x => (asked_at x, text_at x)) (starts_of (w_t (h M))).
Proof.
  intros Co Ke. set (st := starts_of (w_t (h M))) in *. pose proof (jn_own _ _ _ _ (jo M (le_n M))) as Ow. pose proof (dom_proxy _ _ _ _ Do) as R1. pose proof (rd_k c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do M (le_n M)) as Rd.
  assert (Pl : forall i, len (concat (map text_at (firstn i st))) = len (qtext (firstn i (map (fun x => (asked_at x, text_at x)) st)))) by (intros i; unfold qtext; now rewrite firstn_map, map_map).
  apply (conn_over G Down M px _ (gave_on Down (h M)) Lw Co Ke).
  - intros i a z. split.
    + intros (k & P). destruct (put_whose c cd1 cd2 hostv h M H _ _ _ _ _ _ _ P) as [(_ & Q)|(_ & _ & _ & _ & x & N & -> & ->)]; [destruct (Q eq_refl)|]. exists (asked_at x), (text_at x). fold st in N. rewrite nth_error_map, N. split; [reflexivity|]. split; [|reflexivity]. rewrite (ow_place _ _ Ow _ _ N). apply Pl.
    + intros (q & w & N & -> & ->). rewrite nth_error_map in N. destruct (nth_error st i) as [x|] eqn:Nx; [|discriminate N]. injection N as <- <-. exists M. pose proof (ow_place _ _ Ow _ _ Nx) as Qp. fold st in Qp. rewrite <- Pl, <- Qp. exact (put_client c cd1 cd2 hostv h M M i x (le_n M) Nx).
  - intros k i a z g fin P. apply put_later in P as (z' & g' & P). apply resp_down in P as (_ & P). apply resp_in in P as (e & N & _). apply nth_error_Some. cbn [gave_on]. congruence.
  - intros i e N. cbn [gave_on] in N. split; [|split].
    + split; [apply le_n|left]. unfold PairFacts.jsays. cbn [PairFacts.says put]. unfold resp_at. rewrite N. reflexivity.
    + split; [apply le_n|left]. unfold PairFacts.jsays. cbn [PairFacts.says gave_for]. now rewrite N.
    + intros a z g fin P. apply resp_down in P as (_ & P). apply resp_in in P as (e' & N' & ->). now rewrite N in N'; injection N' as <-.
  - intros k i a z fin. apply last_put.
  - intros j q w N. rewrite nth_error_map in N. destruct (nth_error st j) as [x|] eqn:Nx; [|discriminate N]. injection N as <- <-. pose proof (ow_text _ _ Ow) as T. rewrite Forall_forall in T. exact (T _ (nth_error_In _ _ Nx)).
  - exact (rw_no _ (rows_proxy _ _ _ R1)).
  - intros e I W. refine (fine_fit px _ _ e Ke I _ W). apply In_nth_error in I as (i & N). rewrite map_map. pose proof (rr_fine _ _ _ Rd i e N) as Q. rewrite <- (ow_sent _ _ Ow) in Q. exact Q.
Qed.
Lemma up_over u qu : asked_on (Up u) (h M) qu -> Closed_out G (Up u) -> Keeps px qu (gave_on (Up u) (h M)) -> exists xs, Talk px xs /\ All_over G (Up u) xs /\ map x_qu xs = qu.
Proof.
  intros As Co Ke. destruct u as [|u].
  - cbn [asked_on gave_on] in *. destruct As as (As & Wr). set (p := jo_px (w_j (h M))) in *. pose proof (dom_proxy _ _ _ _ Do) as R1. fold p in R1. destruct (both_inv _ _ _ _ _ Ct1 Ct2 Nh Ex _ (proj1 Do) (proj2 Do)) as ([Gi _ _] & _). fold p in Gi.
    assert (Tq : forall l1 l2, Forall2 (fun a x => snd x = X.a_text a /\ MadeOf hostv p a (fst x)) l1 l2 -> XF.whole_of l1 = qtext l2) by (intros l1 l2 Fo; unfold XF.whole_of, qtext; f_equal; induction Fo as [|a x l1 l2 (Q & _) _ IH]; [reflexivity|]; cbn; now rewrite Q, IH).
    assert (Pu : forall i a z, G M (Put (Line (Up 0) ToServer) i a z Complete true) <-> exists b, nth_error (asked p) i = Some b /\ a = X.a_beg b /\ z = a + len (X.a_text b)).
    { intros i a z. split.
      - intros P. destruct (put_whose c cd1 cd2 hostv h M H _ _ _ _ _ _ _ P) as [((_ & J) & _)|(Q & _)]; [|discriminate Q]. unfold PairFacts.jsays in J. cbn [PairFacts.says put] in J. fold p in J. unfold on_conn, asked in *. destruct (X.p_cs p) as [|v cs]; [discriminate J|]. cbn in J. unfold att_at in J. destruct (nth_error (X.u_att v) i) as [b|]; [|discriminate J]. injection J as <- <-. eauto.
      - intros (b & N & -> & ->). split; [apply le_n|left]. unfold PairFacts.jsays. cbn [PairFacts.says put]. fold p. unfold on_conn, asked in *. destruct (X.p_cs p) as [|v cs]; [destruct i; discriminate N|]. cbn. unfold att_at. now rewrite N. }
    assert (Pl : forall i b, nth_error (asked p) i = Some b -> X.a_beg b = len (qtext (firstn i qu))).
    { intros i b N. rewrite <- (Tq _ _ (forall2_first _ _ _ As i)). unfold asked in *. destruct (X.p_cs p) as [|v cs] eqn:Ec; [destruct i; discriminate N|]. exact (proj2 (XF.px_request _ _ _ 0 v i b R1 ltac:(rewrite Ec; reflexivity) N)). }
    assert (Fl : forall i b, nth_error (asked p) i = Some b -> exists x, nth_error qu i = Some x /\ snd x = X.a_text b /\ MadeOf hostv p b (fst x)).
    { clear - As. induction As as [|b0 x0 l1 l2 Q _ IH]; intros [|i] b N; try discriminate N; [injection N as <-; exists x0; auto|exact (IH _ _ N)]. }
    apply (conn_over G (Up 0) M px qu (D.s_resp (jo_or (w_j (h M)))) Lw Co Ke).
    + intros i a z. split.
      * intros (k & P). apply (last_line k) in P; [|discriminate]. apply Pu in P as (b & N & -> & ->). destruct (Fl _ _ N) as ([q w] & Nq & Tw & _). cbn in Tw. subst w. exists q, (X.a_text b). split; [exact Nq|]. split; [exact (Pl _ _ N)|reflexivity].
      * intros (q & w & N & -> & ->). destruct (forall2_nth _ _ _ As _ _ N) as (b & Nb & Tw & _). cbn in Tw. subst w. exists M. apply Pu. exists b. split; [exact Nb|]. split; [symmetry; exact (Pl _ _ Nb)|reflexivity].
    + intros k i a z g fin P. apply put_later in P as (z' & g' & P). apply resp_up in P as (_ & _ & P). apply resp_in in P as (e & N & _). apply nth_error_Some. congruence.
    + intros i e N. split; [|split].
      * split; [apply le_n|left]. unfold PairFacts.jsays. cbn [PairFacts.says put]. unfold resp_at. rewrite N. reflexivity.
      * split; [apply le_n|left]. unfold PairFacts.jsays. cbn [PairFacts.says gave_for]. now rewrite N.
      * intros a z g fin P. apply resp_up in P as (_ & _ & P). apply resp_in in P as (e' & N' & ->). now rewrite N in N'; injection N' as <-.
    + intros k i a z fin. apply last_put.
    + exact Wr.
    + (* every response is a last one *)
      assert (Al : forall i, i <= len (D.s_resp (jo_or (w_j (h M)))) -> nfin (firstn i (D.s_resp (jo_or (w_j (h M))))) = i).
      { induction i as [|i IH]; intros Li; [reflexivity|]. destruct (nth_error (D.s_resp (jo_or (w_j (h M)))) i) as [e|] eqn:N; [|apply nth_error_None in N; lia]. rewrite (NgxFacts.firstn_snoc _ _ _ N), nfin_app, IH by lia. destruct (Gi _ _ N) as (_ & Fe & _). unfold nfin. cbn. rewrite Fe. cbn. lia. }
      intros i e N. rewrite Al by (apply Nat.lt_le_incl, nth_error_Some; congruence). exact (proj1 (Gi _ _ N)).
    + intros e I W. refine (fine_fit px _ _ e Ke I _ W). apply In_nth_error in I as (i & N). destruct (Gi _ _ N) as (En & Fe & _ & b & q & r & Nb & Mo & Ok & _ & Tx). destruct (Fl _ _ Nb) as (x & Nx & _ & Mx).
      assert (q = fst x) as ->.
      { destruct Mo as [(l & m & t & fs & lo & A1 & A2 & A3 & A4 & A5 & A6) _], Mx as [(l' & m' & t' & fs' & lo' & B1 & B2 & B3 & B4 & B5 & B6) _]. rewrite A1 in B1. injection B1 as <-. rewrite (shown_one _ _ _ A2 B2) in B3, B4. rewrite A3 in B3. rewrite A4 in B4. apply (f_equal D.zoct) in B3, B4. rewrite !zoct_zs in B3, B4. subst m' t'. cbv zeta in *. rewrite A6, B6.
        assert (fs = fs') as <-; [|reflexivity]. rewrite A5 in B5. clear - B5. revert fs' B5. induction fs as [|[n v] fs IH]; intros [|[n' v'] fs'] E; try discriminate E; [reflexivity|]. cbn in E. injection E as E1 E2 E. apply (f_equal D.zoct) in E1, E2. rewrite !zoct_zs in E1, E2. subst. f_equal. exact (IH _ E). }
      exists (fst x). split; [rewrite En, nth_error_map, Nx; reflexivity|]. rewrite Fe. exists r, []. rewrite app_nil_r.
      assert (Nc : req_method (fst x) <> s_CONNECT).
      { destruct Mx as [(l & m & t & fs & lo & A1 & A2 & A3 & _ & _ & A6) _]. cbv zeta in A6. pose proof (proj2 Do) as Ri. unfold Reach in Ri. rewrite Forall_forall in Ri. fold p in Ri. destruct (Ri _ (nth_error_In _ _ A1)) as (m1 & t1 & fs1 & (l1 & Ln1 & Lm1 & _) & _ & _ & Okk). rewrite (shown_one _ _ _ A2 Ln1), A3 in Lm1. apply (f_equal D.zoct) in Lm1. rewrite !zoct_zs in Lm1. subst m1. rewrite A6. cbn [req_method made]. pose proof (FvHttp.NgxPassed.pa_connect _ _ _ Okk) as Nn. intros Q. rewrite Q in Nn. vm_compute in Nn. discriminate Nn. }
      split; [exact Ok|]. split; [apply no_tunnel; [exact (proj1 (O.ro_code _ Ok))|right; exact Nc]|]. split; [symmetry; exact Tx|]. split; [reflexivity|]. intros Nw. contradiction.
  - (* a connection that was left has no response, so nothing was asked there *)
    cbn in As. subst qu. exists []. split; [constructor|]. split; [|reflexivity]. assert (Np : forall k i a z g fin, ~ G k (Put (Line (Up (S u)) ToClient) i a z g fin)) by (intros k i a z g fin P; apply resp_up in P as (_ & Q & _); discriminate Q).
    apply closed_over; [exact Lw|exact Co| | |].
    + intros i a z. split; [intros (k & P); destruct (co_answered _ _ Co _ _ _ _ P) as (k' & i' & a' & z' & g' & P' & _); destruct (Np _ _ _ _ _ _ P')|intros (y & N & _); destruct i; discriminate N].
    + intros k i a z g fin P. destruct (Np _ _ _ _ _ _ P).
    + intros [|i] g N; discriminate N.
Qed.
(** IV1274 *)
Theorem ngx_over u qu : asked_on u (h M) qu -> Closed_out G u -> Keeps px qu (gave_on u (h M)) -> exists xs, Talk px xs /\ All_over G u xs /\ map x_qu xs = qu.
Proof. destruct u as [|u]; [intros A; cbn in A; subst qu; apply down_over|apply up_over]. Qed.
End HISTORY.
(** IV1275 *)
Theorem ngx_expressed h M cc sc u qu : whist c cd1 cd2 hostv h M -> Dom (h M) -> c_persist cc = true -> k_persist sc = true -> k_lv sc = Must ->
  asked_on u (h M) qu -> Closed_out (Upto_w c cd1 cd2 hostv h M) u -> Keeps (k_proxy sc) qu (gave_on u (h M)) ->
  exists t b, TRMade1.RRun (QARead.std sc) cc sc t b /\ Same_seen (QARead.std sc) cc sc (Upto_w c cd1 cd2 hostv h M) u t /\
    (TRRelay.Desync_on (conn_side (Upto_w c cd1 cd2 hostv h M) u) <-> TRRelay.Desync_on (TRLinks.pledge1 (QARead.std sc) cc sc t)) /\ ~ TRRelay.Desync_on (TRLinks.pledge1 (QARead.std sc) cc sc t).
Proof.
  intros H Do Pc Pd Lv As Co Ke. destruct (ngx_over h M (k_proxy sc) H Do u qu As Co Ke) as (xs & T & Ov & _).
  refine (over_expressed cc sc Pc Pd Lv _ u xs (whole_lined c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do) _ Ov T). destruct u as [|u]; [exact (firm_down c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do)|exact (firm_up c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do u)].
Qed.
End WHOLE.

