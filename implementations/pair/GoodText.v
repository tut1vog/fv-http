(** * IV1218, IV1219 (file GoodText): each text that the proxy gives the client
      is one of a response to a request that the client made

    [Fine qs e]: [qs] are the requests that the client made, [e] is a text
    that the proxy put on the client's connection, for the request number
    [D.e_no e].  There is such a request, and

    - a final text is a front part of the text of a response to it, by its
      method; all of it, if the proxy says that it is whole, and less if not;
    - one that is not final is the 100 of nginx, and whole.

    [fine_step] (IV1218): each step of the proxy keeps this, and
    [fine_start] is its beginning.  What came from the origin is by
    [PassOn.all_passed], what the proxy made itself by
    [FrontReads.hand_method], and both are for the request of that number
    since the proxy read the client's texts where they are
    ([FrontReads.life_method]).  So here the method that a response was
    written by is compared with the method that the client sent, and not with
    what the proxy holds.

    [rows_*] (IV1219): in which order the texts are: one that is not whole is
    the last, and the number of each is that of the final ones before it.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require NgxPassed.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets Response RSer.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require RoleRun RespHead PassOn BodyAgree.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead.
From IVPair Require Import FrontReads.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module RH := DMJoint.RespHead.
Module PO := DMJoint.PassOn.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.

Definition Fine (qs : list request) (e : D.out_ev) : Prop := exists q, nth_error qs (D.e_no e) = Some q /\
  if D.e_final e then exists r w, O.resp_ok r /\ tunnel (req_method q) (O.r_code r) = false /\ O.resp_text (req_method q) r = D.e_text e ++ w /\ (D.e_upto e = D.Whole -> w = []) /\ (D.e_upto e <> D.Whole -> w <> [])
  else D.e_text e = D.s100 /\ D.e_upto e = D.Whole.
Definition AllFine (qs : list request) (n : D.st) : Prop := forall i e, nth_error (D.s_resp n) i = Some e -> Fine qs e.
Lemma fine_grows qs x e : Fine qs e -> Fine (qs ++ x) e.
Proof. intros (q & E & H). exists q. split; [exact (more_nth _ _ _ _ (more_app _ _) E)|exact H]. Qed.
Lemma no_tunnel m c : 200 <= c -> (300 <= c \/ m <> s_CONNECT) -> tunnel m c = false.
Proof.
  intros L H. unfold tunnel. destruct (bytes_eqb m s_CONNECT) eqn:E.
  - apply bytes_eqb_eq in E. destruct H as [H|H]; [|contradiction]. replace (c <? 300) with false by (symmetry; apply Nat.ltb_ge; exact H). replace (c =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). rewrite !andb_false_r. reflexivity.
  - replace (c =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). cbn. rewrite ?andb_false_r. reflexivity.
Qed.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Variables (os : list bytes) (qs : list request).
Hypothesis Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs.

(** ** A response that is passed on *)
(** Said of the proxy alone and of the texts [E] that it reads, whatever the
    origin is; so it serves for an origin that refuses too
    ([RefusedPassed]). *)
Section ONE.
(** [pv] is any run with the same client side: that [p] itself is one is not
    needed, so this can be said of a proxy with other clients too. *)
Lemma fine_passed pv p E0 z i m q r r' e : X.prun cd1 (zs hostv) pv -> X.p_n pv = X.p_n p -> Reach hostv p -> octz (concat os) = D.s_got (X.p_n p) ++ z -> PO.Flowing p ->
  (forall x k0 f c cl, X.p_tx p = Some x -> X.t_ph x = X.TBody k0 f c cl -> (exists u, nth_error (X.p_cs p) k0 = Some u) /\ X.over f = false) ->
  In (i, Some (0, m)) (X.p_src p) -> (forall a, nth_error (asked p) m = Some a -> X.a_no a = D.e_no e) -> PO.Passed hostv p E0 i m q r r' -> nth_error (D.s_resp (X.p_n p)) i = Some e ->
  D.e_upto e = D.Whole \/ (D.e_upto e = D.Open /\ exists x k0 f c cl, X.p_tx p = Some x /\ X.t_ph x = X.TBody k0 f c cl) -> Fine qs e.
Proof.
  intros R1 Epv Rc Ew Fl Bo I Nos (e1 & t & Pa) E Up. pose proof Pa as [(E1 & Fi) (g1 & Eg1 & Tg1) (a & Ea & Mq) _ Rl _ Tx (Lt & Wh) St]. assert (e1 = e) as -> by congruence.
  pose proof (Nos _ Ea) as No. rewrite <- Epv in Ew.
  destruct Mq as [(l & m0 & t0 & fs0 & lo & El & Ln & Lm & Lu & Ls & Eq) _]. rewrite No in El. cbv zeta in Eq. pose proof El as El'. rewrite <- Epv in El'.
  assert (Me : D.Meth (D.l_end l) (req_method q)) by (exists lo; split; [exact Ln|]; rewrite Lm, zoct_zs, Eq; reflexivity).
  destruct (life_method cd1 (zs hostv) pv os qs z Ct1 R1 Os Ew _ _ _ El' Me) as (q0 & Eq0 & Mm).
  assert (Nc : req_method q <> s_CONNECT).
  { pose proof Rc as Ri. unfold Reach in Ri. rewrite Forall_forall in Ri. destruct (Ri _ (nth_error_In _ _ El)) as (m1 & t1 & fs1 & (l1 & Ln1 & Lm1 & _) & _ & _ & Ok). rewrite (shown_one _ _ _ Ln Ln1), Lm in Lm1. apply (f_equal D.zoct) in Lm1. rewrite !zoct_zs in Lm1. subst m1. rewrite Eq. cbn [req_method made]. pose proof (FvHttp.NgxPassed.pa_connect _ _ _ Ok) as N. intros Q. rewrite Q in N. vm_compute in N. discriminate N. }
  exists q0. split; [exact Eq0|]. rewrite Fi, <- Mm. exists r', (skipn t (O.resp_body (req_method q) r)). split; [exact (PO.rl_ok _ _ Rl)|]. pose proof (O.ro_code _ (PO.rl_ok _ _ Rl)) as Bc. split; [apply no_tunnel; [lia|right; exact Nc]|].
  split; [rewrite RH.resp_split, (PO.relays_text _ _ (req_method q) Rl), Tx, <- Epv, (BodyAgree.head_there _ _ _ _ _ r' R1 El'), <- app_assoc, firstn_skipn; reflexivity|]. split; [intros W; rewrite (Wh W); apply skipn_all|].
  intros Nw. destruct Up as [Up|(Up & x1 & k0 & f & c & cl & Et & Ph)]; [contradiction|].
  pose proof (XL.px_turns _ _ _ R1) as T. rewrite Epv in T. assert (Fe : XL.FE (X.p_n p) i e) by (split; assumption). destruct (Bo _ _ _ _ _ Et Ph) as ((w & G1) & Ov).
  destruct (PO.fl_body _ Fl _ _ _ _ _ _ Et Ph G1) as (i2 & e2 & l2 & r2 & Q2 & I2 & Fe2 & U2). assert (i2 = i) as -> by (apply (XL.place_unique _ _ _ _ _ T Fe2 Fe); rewrite (XL.open_now _ _ _ T Fe2 U2), (XL.open_now _ _ _ T Fe Up); reflexivity).
  pose proof (XL.fst_unique _ _ _ _ (PO.fl_nd _ Fl) I I2) as Q. injection Q as <- ->.
  destruct (X.p_cs p) as [|v cs] eqn:Ec; [discriminate G1|]. injection G1 as ->. destruct (St w cs x1 f c cl Ec Et Ph ltac:(rewrite Q2, length_app; cbn; lia)) as (_ & _ & Ef). rewrite Ef in Ov. cbn in Ov. apply Z.leb_gt in Ov.
  intros Z0. apply (f_equal (@length _)) in Z0. rewrite length_skipn in Z0. cbn in Z0. lia.
Qed.
Variables (p : X.pst) (E0 : list D.out_ev) (z : list Z).
Hypotheses (R1 : X.prun cd1 (zs hostv) p) (Rc : Reach hostv p) (Rd : Reading E0 p) (Ew : octz (concat os) = D.s_got (X.p_n p) ++ z).
Lemma pass_fine i m q r r' e : In (i, Some (0, m)) (X.p_src p) -> PO.Passed hostv p E0 i m q r r' -> nth_error (D.s_resp (X.p_n p)) i = Some e ->
  D.e_upto e = D.Whole \/ (D.e_upto e = D.Open /\ exists x k0 f c cl, X.p_tx p = Some x /\ X.t_ph x = X.TBody k0 f c cl) -> Fine qs e.
Proof.
  intros I Pa E. refine (fine_passed p p E0 z i m q r r' e R1 eq_refl Rc Ew (PO.flowing_of _ _ (PO.old_good _ _ _ R1)) _ I _ Pa E).
  - intros x k0 f c cl Et Ph. split; [|exact (body_open _ _ _ R1 _ _ _ _ _ Et Ph)]. destruct (XF.iv_tx _ _ (XF.px_inv _ _ _ R1) _ Et) as (_ & _ & H & _). apply H. rewrite Et. cbn. now rewrite Ph.
  - intros a Ea. destruct (XF.iv_src _ _ (XF.px_inv _ _ _ R1) _ _ _ I) as (e2 & u2 & x2 & a2 & Q1 & Q2 & Q3 & Q4 & No). assert (e2 = e) as -> by congruence.
    unfold asked, Reading in *; destruct (X.p_cs p); [discriminate Q2|]; injection Q2 as ->; destruct Rd as [Al _ _]; destruct (Al _ _ Q3) as (_ & _ & _ & Fo & _); congruence.
Qed.
End ONE.
Lemma passed_fine (j : Jt) z (Do : Dom j) (Ew : octz (concat os) = D.s_got (X.p_n (jo_px j)) ++ z) i k m e : In (i, Some (k, m)) (X.p_src (jo_px j)) -> nth_error (D.s_resp (X.p_n (jo_px j))) i = Some e ->
  D.e_upto e = D.Whole \/ (D.e_upto e = D.Open /\ exists x k0 f c cl, X.p_tx (jo_px j) = Some x /\ X.t_ph x = X.TBody k0 f c cl) -> Fine qs e.
Proof.
  intros I E. destruct (PO.all_passed _ _ _ _ _ Ct1 Ct2 Nh Ex j Do _ _ _ I) as (-> & q & r & r' & Pa). exact (pass_fine _ _ z (px_of _ _ _ _ _ _ (proj1 Do)) (proj2 Do) (proj2 (both_inv _ _ _ _ _ Ct1 Ct2 Nh Ex j (proj1 Do) (proj2 Do))) Ew i m q r r' e I Pa E).
Qed.

(** ** What a step adds *)
Section STEP.
Variables (p : X.pst) (z : list Z).
Hypotheses (R : X.prun cd1 (zs hostv) p) (Ew : octz (concat os) = D.s_got (X.p_n p) ++ z).
Lemma own_fine n' : X.own (X.p_n p) n' -> AllFine qs (X.p_n p) -> AllFine qs n'.
Proof.
  intros (h & b & m & r & A & Ok & Cd & Tx & (o & Eo & Me & _)) Al i e E. assert (Ho : D.o_hand o = true /\ D.s_resp n' = D.s_resp (X.p_n p) ++ [D.OutEv (D.now (X.p_n p)) true (h ++ b) D.Whole]) by (destruct A; subst a; cbn [D.s_cur D.s_resp] in *; injection Eo as <-; auto). destruct Ho as (Ho & Er).
  rewrite Er in E. destruct (Nat.lt_ge_cases i (len (D.s_resp (X.p_n p)))) as [L|L]; [rewrite nth_error_app1 in E by exact L; exact (Al _ _ E)|]. rewrite nth_error_app2 in E by exact L. destruct (i - _) as [|k]; [|destruct k; discriminate E]. injection E as <-.
  destruct (hand_method cd1 (zs hostv) p os qs z Ct1 R Os Ew o m Eo Ho Me) as (q & Eq & ->). exists q. cbn [D.e_no D.e_final D.e_text D.e_upto]. split; [exact Eq|]. exists r, []. rewrite app_nil_r. split; [exact Ok|]. split; [apply no_tunnel; [lia|left; lia]|]. split; [congruence|]. split; congruence.
Qed.
Lemma side_fine n' : D.side cd1 (X.p_n p) n' -> AllFine qs (X.p_n p) -> AllFine qs n'.
Proof.
  intros S Al i e E. assert (H : D.s_resp n' = D.s_resp (X.p_n p) \/ exists o m, D.s_cur (X.p_n p) = Some o /\ D.o_hand o = true /\ D.Meth (D.o_c o) m /\ D.s_resp n' = D.s_resp (X.p_n p) ++ [D.OutEv (D.now (X.p_n p)) false D.s100 D.Whole]).
  { assert (Q : D.s_resp n' = D.s_resp (X.p_n p) \/ exists o, D.s_cur (X.p_n p) = Some o /\ D.o_hand o = true /\ D.s_resp n' = D.s_resp (X.p_n p) ++ [D.OutEv (D.now (X.p_n p)) false D.s100 D.Whole]) by (destruct S; cbn [D.s_resp D.s_cur]; auto; right; eauto).
    destruct Q as [Q|(o & Eo & Ho & Q)]; [auto|right]. destruct (hand_any cd1 (zs hostv) p os qs z Ct1 R Os Ew o Eo Ho) as (q & Eq & Me). exists o, (req_method q). auto. }
  destruct H as [H|(o & m & Eo & Ho & Me & H)]; rewrite H in E; [exact (Al _ _ E)|].
  destruct (Nat.lt_ge_cases i (len (D.s_resp (X.p_n p)))) as [L|L]; [rewrite nth_error_app1 in E by exact L; exact (Al _ _ E)|]. rewrite nth_error_app2 in E by exact L. destruct (i - _) as [|k]; [|destruct k; discriminate E]. injection E as <-.
  destruct (hand_method cd1 (zs hostv) p os qs z Ct1 R Os Ew o m Eo Ho Me) as (q & Eq & _). exists q. cbn. auto.
Qed.
End STEP.
Lemma piece_spots y u n n' : X.piece y u n n' -> exists E k x, D.s_resp n = E ++ [D.OutEv k true x D.Open] /\ D.s_resp n' = E ++ [D.OutEv k true (x ++ y) u].
Proof. intros S. destruct S. cbn [D.s_resp]. eauto. Qed.
Lemma piece_fine y u n n' : X.piece y u n n' -> AllFine qs n -> (forall i e e', nth_error (D.s_resp n) i = Some e -> D.e_final e = true -> D.e_upto e = D.Open -> D.e_text e' = D.e_text e ++ y -> D.e_no e' = D.e_no e -> D.e_final e' = true -> D.e_upto e' = u -> nth_error (D.s_resp n') i = Some e' -> Fine qs e') -> AllFine qs n'.
Proof.
  intros S Al H. destruct (piece_spots _ _ _ _ S) as (E & k & x & E1 & E2). intros i e' Q. pose proof Q as Q0. rewrite E2 in Q. destruct (Nat.lt_ge_cases i (len E)) as [L|L]; [rewrite nth_error_app1 in Q by exact L; apply (Al i); rewrite E1, nth_error_app1 by exact L; exact Q|].
  assert (Eo : nth_error (D.s_resp n) i = Some (D.OutEv k true x D.Open) /\ e' = D.OutEv k true (x ++ y) u) by (rewrite E1, nth_error_app2 by exact L; rewrite nth_error_app2 in Q by exact L; destruct (i - len E) as [|d]; [|destruct d; discriminate Q]; injection Q as <-; auto).
  destruct Eo as (Eo & ->). refine (H i _ _ Eo _ _ _ _ _ _ Q0); reflexivity.
Qed.
Lemma fine_moves p p' : (forall n', X.own (X.p_n p) n' -> AllFine qs (X.p_n p) -> AllFine qs n') -> (forall n', D.side cd1 (X.p_n p) n' -> AllFine qs (X.p_n p) -> AllFine qs n') ->
  (forall i e, nth_error (D.s_resp (X.p_n p)) i = Some e -> D.e_final e = true -> D.e_upto e = D.Open -> exists k m, In (i, Some (k, m)) (X.p_src p)) -> X.pstep cd1 (zs hostv) p p' ->
  (forall i k m e, In (i, Some (k, m)) (X.p_src p') -> nth_error (D.s_resp (X.p_n p')) i = Some e -> D.e_upto e = D.Whole \/ (D.e_upto e = D.Open /\ exists x k0 f c cl, X.p_tx p' = Some x /\ X.t_ph x = X.TBody k0 f c cl) -> Fine qs e) ->
  AllFine qs (X.p_n p) -> AllFine qs (X.p_n p').
Proof.
  intros Ow Sf Src S Pf Al.
  destruct S; cbn [X.p_n X.p_tx X.p_src] in *; try exact Al; try (apply Ow; [assumption|exact Al]); try (apply Sf; [assumption|exact Al]).
  - (* PHead *) destruct (XL.answer_at _ _ _ _ _ H10) as (y & Er). intros i e E. destruct (Nat.lt_ge_cases i (len (D.s_resp n))) as [L|L]; [apply (Al i); rewrite Er, nth_error_app1 in E by exact L; exact E|].
    pose proof E as E0. rewrite Er, nth_error_app2 in E0 by exact L. destruct (i - len (D.s_resp n)) as [|d0] eqn:Di; [|destruct d0; discriminate E0]. injection E0 as <-. assert (i = len (D.s_resp n)) as -> by lia.
    refine (Pf _ k (len (X.u_rd u)) _ _ E _); [apply in_or_app; right; left; reflexivity|]. cbn [D.e_upto]. destruct (X.over f); [left; reflexivity|right]. split; [reflexivity|]. do 5 eexists. split; reflexivity.
  - (* PData *) assert (Pc : forall u0, X.piece (X.dress c y ++ (if X.over f' then X.closing c else [])) u0 n n' -> u0 = (if X.over f' then D.Whole else D.Open) -> AllFine qs n').
    { intros u0 Pc Eu. apply (piece_fine _ _ _ _ Pc Al). intros i e e' E F U _ _ _ U' E'. destruct (Src _ _ E F U) as (k0 & m0 & I). refine (Pf _ _ _ _ I E' _). rewrite U', Eu. destruct (X.over f'); [left; reflexivity|right]. split; [reflexivity|]. do 5 eexists. split; reflexivity. }
    cbv zeta in H1. destruct (X.over f'); [exact (Pc _ H1 eq_refl)|]. destruct H1 as [(_ & ->)|(_ & H1)]; [exact Al|exact (Pc _ H1 eq_refl)].
  - (* PEof *) apply (piece_fine _ _ _ _ H1 Al). intros i e e' E F U _ _ _ U' E'. destruct (Src _ _ E F U) as (k0 & m0 & I). exact (Pf _ _ _ _ I E' (or_introl U')).
  - (* PCut *) apply (piece_fine _ _ _ _ H0 Al). intros i e e' E F U T N F' U' _. destruct (Al _ _ E) as (q & Eq & G). rewrite F in G. destruct G as (r0 & w & G1 & G2 & G3 & _ & G5). exists q. rewrite N, F', T, app_nil_r, U'. split; [exact Eq|]. exists r0, w. do 3 (split; [assumption|]). split; [discriminate|]. intros _. apply G5. rewrite U. discriminate.
Qed.
Lemma fine_pstep p p' z : X.prun cd1 (zs hostv) p -> octz (concat os) = D.s_got (X.p_n p) ++ z -> X.pstep cd1 (zs hostv) p p' ->
  (forall i k m e, In (i, Some (k, m)) (X.p_src p') -> nth_error (D.s_resp (X.p_n p')) i = Some e -> D.e_upto e = D.Whole \/ (D.e_upto e = D.Open /\ exists x k0 f c cl, X.p_tx p' = Some x /\ X.t_ph x = X.TBody k0 f c cl) -> Fine qs e) ->
  AllFine qs (X.p_n p) -> AllFine qs (X.p_n p').
Proof.
  intros R Ew S Pf Al. refine (fine_moves p p' (fun n' => own_fine _ z R Ew n') (fun n' => side_fine _ z R Ew n') _ S Pf Al).
  intros i e E F U. destruct (XL.one_source _ _ _ _ _ R E F) as ([[k m]|] & I & _); [eauto|]. destruct (XL.own_whole _ _ _ _ R I) as (e1 & E1 & _ & W). congruence.
Qed.
(** IV1218 *)
Theorem fine_step (j j' : Jt) z : Dom j' -> X.prun cd1 (zs hostv) (jo_px j) -> octz (concat os) = D.s_got (X.p_n (jo_px j)) ++ z -> (exists z', octz (concat os) = D.s_got (X.p_n (jo_px j')) ++ z') ->
  X.pstep cd1 (zs hostv) (jo_px j) (jo_px j') -> AllFine qs (X.p_n (jo_px j)) -> AllFine qs (X.p_n (jo_px j')).
Proof. intros Do' R Ew (z' & Ew') S. exact (fine_pstep _ _ z R Ew S (passed_fine j' z' Do' Ew')). Qed.
End PAIR.
Lemma fine_start qs : AllFine qs D.s0.
Proof. intros [|i] e E; discriminate E. Qed.

(** ** The order of the texts *)
Definition nfin (l : list D.out_ev) : nat := len (filter D.e_final l).
Lemma nfin_app a b : nfin (a ++ b) = nfin a + nfin b. Proof. unfold nfin. rewrite filter_app, length_app. reflexivity. Qed.
Record Rows (n : D.st) : Prop := mkRows {
  rw_no : forall i e, nth_error (D.s_resp n) i = Some e -> D.e_no e = nfin (firstn i (D.s_resp n));
  rw_last : forall i e, nth_error (D.s_resp n) i = Some e -> D.e_upto e <> D.Whole -> S i = len (D.s_resp n) }.
Lemma nfin_given n : XL.Turns n -> nfin (D.s_resp n) = XL.given n.
Proof. intros T. pose proof (f_equal (@length _) (XL.tu_no _ T)) as Q. rewrite length_map, length_seq in Q. exact Q. Qed.
(** The one that is not whole is the last: the request object holds it. *)
Lemma rows_add n n' e : D.s_resp n' = D.s_resp n ++ [e] -> D.e_no e = nfin (D.s_resp n) -> (forall i x, nth_error (D.s_resp n) i = Some x -> D.e_upto x = D.Whole) -> Rows n -> Rows n'.
Proof.
  intros E No W [A _]. split; rewrite E; intros i x Q; (destruct (Nat.lt_ge_cases i (len (D.s_resp n))) as [L|L]; [rewrite nth_error_app1 in Q by exact L|rewrite nth_error_app2 in Q by exact L; destruct (i - _) as [|k] eqn:Di; [|destruct k; discriminate Q]; injection Q as <-]).
  - rewrite firstn_app. replace (i - _) with 0 by lia. cbn [firstn]. rewrite app_nil_r. exact (A _ _ Q).
  - replace i with (len (D.s_resp n)) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r. exact No.
  - intros N. destruct (N (W _ _ Q)).
  - intros _. rewrite length_app. cbn. lia.
Qed.
Lemma whole_before n o : XL.Turns n -> (forall i e, nth_error (D.s_resp n) i = Some e -> D.e_final e = false -> D.e_upto e = D.Whole) -> D.s_cur n = Some o -> D.o_sent o = false -> forall i x, nth_error (D.s_resp n) i = Some x -> D.e_upto x = D.Whole.
Proof.
  intros T I Eo Se i x E. destruct (D.e_final x) eqn:F; [|exact (I _ _ E F)]. destruct (XL.tu_fits _ T x) as [W|(o' & E' & S' & _)]; [apply filter_In; split; [exact (nth_error_In _ _ E)|exact F]|exact W|congruence].
Qed.
Definition Hundreds (n : D.st) : Prop := forall i e, nth_error (D.s_resp n) i = Some e -> D.e_final e = false -> D.e_upto e = D.Whole.
Lemma rows_moves cd n n' : XL.moves cd n n' -> XL.Turns n -> Hundreds n /\ Rows n -> Hundreds n' /\ Rows n'.
Proof.
  intros M T (Hu & Ro).
  assert (Add : forall e o, D.s_resp n' = D.s_resp n ++ [e] -> D.s_cur n = Some o -> D.o_sent o = false -> D.e_no e = D.now n -> (D.e_final e = false -> D.e_upto e = D.Whole) -> Hundreds n' /\ Rows n').
  { intros e o E Eo Se No F. split.
    - intros i x Q Fx. rewrite E in Q. destruct (Nat.lt_ge_cases i (len (D.s_resp n))) as [L|L]; [rewrite nth_error_app1 in Q by exact L; exact (Hu _ _ Q Fx)|]. rewrite nth_error_app2 in Q by exact L. destruct (i - _) as [|k]; [|destruct k; discriminate Q]. injection Q as <-. exact (F Fx).
    - refine (rows_add n n' e E _ (whole_before n o T Hu Eo Se) Ro). rewrite (nfin_given _ T), No. unfold XL.given. rewrite Eo, Se. reflexivity. }
  assert (Same : D.s_resp n' = D.s_resp n -> Hundreds n' /\ Rows n') by (intros Q; destruct Ro as [A B]; split; [|split]; unfold Hundreds; rewrite Q; assumption).
  destruct M as [S|h b u S|x u S].
  - assert (Q : D.s_resp n' = D.s_resp n \/ exists o, D.s_cur n = Some o /\ D.o_sent o = false /\ D.s_resp n' = D.s_resp n ++ [D.OutEv (D.now n) false D.s100 D.Whole]) by (destruct S; cbn [D.s_resp D.s_cur]; auto; right; eexists; split; [reflexivity|]; split; [assumption|reflexivity]).
    destruct Q as [Q|(o & Eo & Se & Q)]; [exact (Same Q)|exact (Add _ o Q Eo Se eq_refl (fun _ => eq_refl))].
  - assert (Q : exists o, D.s_cur n = Some o /\ D.o_sent o = false) by (destruct S; subst a; eexists; split; reflexivity). destruct Q as (o & Eo & Se). destruct (XL.answer_at _ _ _ _ _ S) as (y & Q). refine (Add _ o Q Eo Se eq_refl _). cbn. discriminate.
  - destruct (piece_spots _ _ _ _ S) as (E & k & y & E1 & E2). destruct Ro as [A B]. unfold Hundreds. rewrite E1 in *. rewrite E2.
    assert (N : forall i e', nth_error (E ++ [D.OutEv k true (y ++ x) u]) i = Some e' -> (nth_error E i = Some e' /\ i < len E) \/ (i = len E /\ e' = D.OutEv k true (y ++ x) u)).
    { intros i e' Q. destruct (Nat.lt_ge_cases i (len E)) as [L|L]; [rewrite nth_error_app1 in Q by exact L; auto|]. rewrite nth_error_app2 in Q by exact L. destruct (i - len E) as [|d] eqn:Di; [|destruct d; discriminate Q]. injection Q as <-. right. split; [lia|reflexivity]. }
    assert (Fr : forall i w, i <= len E -> firstn i (E ++ w) = firstn i E) by (intros i w L; rewrite firstn_app; replace (i - len E) with 0 by lia; apply app_nil_r).
    split; [|split]; rewrite ?E2; intros i e' Q; destruct (N _ _ Q) as [(Q1 & L)|(-> & ->)].
    + intros F. apply (Hu i); [rewrite E1, nth_error_app1 by exact L; exact Q1|exact F].
    + discriminate.
    + rewrite Fr by lia. rewrite <- (Fr i [D.OutEv k true y D.Open]) by lia. apply A. rewrite nth_error_app1 by exact L. exact Q1.
    + rewrite Fr by lia. rewrite <- (Fr (len E) [D.OutEv k true y D.Open]) by lia. exact (A (len E) (D.OutEv k true y D.Open) ltac:(rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity)).
    + intros Nw. specialize (B i e' ltac:(rewrite nth_error_app1 by exact L; exact Q1) Nw). rewrite length_app in *. exact B.
    + intros _. rewrite length_app. cbn. lia.
Qed.
(** IV1219 *)
Theorem rows_proxy cd host p : X.prun cd host p -> Rows (X.p_n p).
Proof.
  intros R. enough (H : Hundreds (X.p_n p) /\ Rows (X.p_n p)) by exact (proj2 H). induction R as [|p p' R IH S]; [split; [|split]; intros [|i] e E; discriminate E|].
  destruct (XL.pstep_moves _ _ _ _ S) as [->|M]; [exact IH|exact (rows_moves _ _ _ M (XL.px_turns _ _ _ R) IH)].
Qed.
