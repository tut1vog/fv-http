(** * IV1296 to IV1298 (file RefusalSeen): a request of the client that nginx
      refuses, and the method that its page is made for

    [RefusedReads.origin_refuses] is about an origin and the texts that nginx
    itself writes.  Here the texts are any that a client of RFC 9112 may
    write ([ReqOctets strict]), also those with a line that nginx's parser
    does not take; and the reader is any that reads as the model of the IV
    line does ([PairPlace.Seen]), so the proxy too.

    - [any_method] (IV1296): whichever rule refuses such a request, the page
      has a body or not by the method that the client wrote, and it has a
      head;
    - [page_method] (IV1297): a request that is refused by nginx as a proxy is
      one that the client had begun: there is a text with its number;
    - [not_nine] (IV1298): and it is never read in the form of HTTP/0.9.
    No axiom. *)
From Stdlib Require Import String ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets RSer Response.
From FvHttp Require NgxReqLine Dead.
From NginxFV Require SpecBodyEnd SpecRequestInit SpecTarget SpecChunked SpecRequestLineProps SpecProcessLine.
From FvNgxBridge Require ReqLineStep ImplDecide IVNgxTarget.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds.
From DMNgxProxy Require NgxProxy NgxProxyFacts.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace HccWhose NgxSpans.
From IVLife Require BodyCount.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead Refused LineRead RefusedReads.
From IVPair Require Import PairPlace FrontReads.
From IVPair Require LineSeen.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.

(** ** The first line of a request that a client may write *)
Definition Plain (m : bytes) : Prop := m <> [] /\ Forall (fun b => LineSeen.blank (ReqLineStep.bz b) = false) m.
Definition LineOf (m u : bytes) : Prop := exists t x, u = m ++ SP :: t ++ SP :: x48 :: x /\ Plain m /\ Plain t.
Definition unblank (b : byte) : bool := negb (LineSeen.blank (ReqLineStep.bz b)).
Lemma plain_of r m : alpha_ok unblank r = true -> nullable r = false -> matches r m -> Plain m.
Proof.
  intros A N H. split; [intros ->; apply nullable_complete in H; congruence|]. eapply Forall_impl; [|exact (alpha_ok_sound _ _ _ A H)]. intros b B. apply negb_true_iff. exact B.
Qed.
Lemma line_there x c x1 : line false false x = LOk c x1 -> x = c ++ CR :: LF :: x1.
Proof.
  rewrite Spec.line_nocr. unfold Spec.next_line. destruct (split_lf x) as [[raw x']|] eqn:E; try discriminate.
  destruct (strip_cr raw) as [c'|] eqn:Es; try discriminate. intros H. injection H as <- <-.
  apply split_lf_spec in E as [-> _]. apply Dead.strip_cr_some in Es. subst raw. rewrite <- app_assoc. reflexivity.
Qed.
Lemma head_line x rl fs x' : Head strict x rl fs x' -> exists c x1, line false false x = LOk c x1 /\ ReqLine strict c rl.
Proof. destruct 1 as [x x1 rl fs x' Sk|x c x1 rl fs x' Pl Rl _]; [discriminate Sk|]. exists c, x1. auto. Qed.
Lemma method_plain : alpha_ok unblank method_r = true. Proof. vm_compute. reflexivity. Qed.
Lemma target_plain : alpha_ok unblank request_target = true. Proof. vm_compute. reflexivity. Qed.
Lemma version_h : first_ok (fun b => byte_eqb b x48) HTTP_version = true. Proof. vm_compute. reflexivity. Qed.
Theorem line_of_text u q c : ReqOctets strict u q c -> LineOf (req_method q) u.
Proof.
  intros (_ & H). specialize (H []). rewrite app_nil_r in H. destruct H as [x m t maj minor fs x1 b tr x' forced close Hd _ _ _ _ _ _]. cbn [req_method].
  destruct (head_line _ _ _ _ Hd) as (l & x2 & Pl & Rl). apply line_there in Pl. subst x. remember (m, t, (maj, minor)) as rl eqn:Er.
  destruct Rl as [m0 t0 v Mm Mt Mv|w0 m0 w1 t0 w2 v w3 Bad]; [|discriminate Bad]. pose proof (f_equal (fun x => fst (fst x)) Er) as E1. pose proof (f_equal (fun x => snd (fst x)) Er) as E2. cbn in E1, E2. subst m0 t0. clear Er.
  assert (Hv : exists y, v = x48 :: y).
  { destruct v as [|b0 y]; [apply nullable_complete in Mv; discriminate Mv|]. exists y. f_equal. apply byte_eqb_eq. exact (first_ok_sound _ _ _ _ version_h Mv). }
  destruct Hv as (y & ->). exists t, (y ++ CR :: LF :: x2). split; [rewrite <- !app_assoc; cbn; rewrite <- !app_assoc; reflexivity|].
  split; [exact (plain_of _ _ method_plain eq_refl Mm)|exact (plain_of _ _ target_plain eq_refl Mt)].
Qed.

(** ** What a refusal says of the method *)
Lemma head_bytes m : zs m = LineSeen.HEAD <-> m = s_HEAD.
Proof. change LineSeen.HEAD with (zs s_HEAD). split; [apply ReqLineStep.zs_inj|intros ->; reflexivity]. Qed.
Section READER.
Variables (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable cd : D.code.
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KR).
Variables (m t x : bytes) (u : bytes).
Hypotheses (Eu : u = m ++ SP :: t ++ SP :: x48 :: x) (Pm : Plain m) (Pt : Plain t).
Lemma zs_len w : LP.blen (zs w) = Z.of_nat (length w). Proof. unfold LP.blen, ReqLineStep.zs. rewrite length_map. reflexivity. Qed.
Lemma plain_at w i : Plain w -> i < length w -> LineSeen.blank (LP.B (zs w) (Z.of_nat i)) = false.
Proof. intros (_ & A) L. rewrite b_zs by exact L. rewrite Forall_forall in A. apply A. apply nth_In. exact L. Qed.
Lemma plain_some w : Plain w -> (1 <= LP.blen (zs w))%Z. Proof. intros (N & _). rewrite zs_len. destruct w; [congruence|cbn [length]; lia]. Qed.
Lemma b_front (w z v : list Z) i : w ++ z = v -> (0 <= i < LP.blen w)%Z -> LP.B w i = LP.B v i.
Proof. intros <- L. unfold LP.B, LP.blen in *. rewrite app_nth1 by lia. reflexivity. Qed.
Lemma text_at_line g i : (0 <= i)%Z -> let v := zs (u ++ g) in ((i < LP.blen (zs m))%Z -> LP.B v i = LP.B (zs m) i) /\ (i = LP.blen (zs m) -> LP.B v i = 32%Z) /\
  ((LP.blen (zs m) < i < LP.blen (zs m) + 1 + LP.blen (zs t))%Z -> LineSeen.blank (LP.B v i) = false) /\ (i = (LP.blen (zs m) + 1 + LP.blen (zs t))%Z -> LP.B v i = 32%Z) /\ (i = (LP.blen (zs m) + 1 + LP.blen (zs t) + 1)%Z -> LP.B v i = 72%Z).
Proof.
  intros I0 v. assert (Ev : v = zs m ++ 32%Z :: zs t ++ 32%Z :: 72%Z :: zs (x ++ g)) by (unfold v; rewrite Eu; unfold ReqLineStep.zs; rewrite <- app_assoc; cbn [app]; rewrite <- app_assoc; cbn [app]; rewrite !map_app; cbn [map]; rewrite !map_app; cbn [map]; rewrite ?map_app; reflexivity).
  rewrite Ev. unfold LP.B, LP.blen. set (M := zs m). set (T := zs t). repeat split; intros L.
  - rewrite app_nth1 by lia. reflexivity.
  - rewrite app_nth2 by lia. replace (Z.to_nat i - length M) with 0 by lia. reflexivity.
  - rewrite app_nth2 by lia. destruct (Z.to_nat i - length M) as [|n] eqn:En; [lia|]. cbn [nth]. rewrite app_nth1 by lia. pose proof (plain_at t n Pt) as Q. unfold LP.B in Q. rewrite Nat2Z.id in Q. apply Q. unfold T, ReqLineStep.zs in *. rewrite length_map in *. lia.
  - rewrite app_nth2 by lia. destruct (Z.to_nat i - length M) as [|n] eqn:En; [lia|]. cbn [nth]. rewrite app_nth2 by lia. replace (n - length T) with 0 by lia. reflexivity.
  - rewrite app_nth2 by lia. destruct (Z.to_nat i - length M) as [|n] eqn:En; [lia|]. cbn [nth]. rewrite app_nth2 by lia. replace (n - length T) with 1 by lia. reflexivity.
Qed.
Lemma front_heads w z g : zs (u ++ g) = w ++ z -> let r := RL.parse w 0 RL.fresh in (RL.r_rc r = RL.NGX_AGAIN -> RL.s_q (RL.r_st r) <> RL.QStart /\ (5 <= LP.blen w)%Z) -> (RL.s_method (RL.r_st r) =? RL.M_HEAD)%Z = bytes_eqb m s_HEAD.
Proof.
  intros Ew r Ag. apply eq_true_iff_eq. rewrite Z.eqb_eq, bytes_eqb_eq, <- head_bytes. symmetry in Ew. apply (LineSeen.method_seen w (zs m) (plain_some m Pm)).
  - intros i L. rewrite <- (Z2Nat.id i) by lia. apply (plain_at m _ Pm). rewrite zs_len in L. lia.
  - intros i L Lw. rewrite (b_front _ _ _ _ Ew) by lia. exact (proj1 (text_at_line g i ltac:(lia)) ltac:(lia)).
  - intros L. pose proof (plain_some m Pm). rewrite (b_front _ _ _ _ Ew) by lia. exact (proj1 (proj2 (text_at_line g (LP.blen (zs m)) ltac:(lia))) eq_refl).
  - exact Ag.
Qed.
Lemma whole_ten g : let r := RL.parse (zs (u ++ g)) 0 RL.fresh in RL.r_rc r <> RL.INVALID_09_METHOD /\ forall v, RL.r_version r = Some v -> (1000 <= v)%Z.
Proof.
  pose proof (plain_some m Pm) as Lm. pose proof (plain_some t Pt) as Lt. apply (LineSeen.never_nine _ (zs m) Lm) with (b := (LP.blen (zs m) + 1 + LP.blen (zs t))%Z).
  - intros i L. rewrite <- (Z2Nat.id i) by lia. apply (plain_at m _ Pm). rewrite zs_len in L. lia.
  - intros i L _. exact (proj1 (text_at_line g i ltac:(lia)) ltac:(lia)).
  - intros _. exact (proj1 (proj2 (text_at_line g (LP.blen (zs m)) ltac:(lia))) eq_refl).
  - lia.
  - intros i L. exact (proj1 (proj2 (proj2 (text_at_line g i ltac:(lia)))) L).
  - exact (proj1 (proj2 (proj2 (proj2 (text_at_line g (LP.blen (zs m) + 1 + LP.blen (zs t))%Z ltac:(lia))))) eq_refl).
  - exact (proj2 (proj2 (proj2 (proj2 (text_at_line g (LP.blen (zs m) + 1 + LP.blen (zs t) + 1)%Z ltac:(lia))))) eq_refl).
  - rewrite !zs_len, Eu, !length_app. cbn [length]. rewrite !length_app. cbn [length]. lia.
Qed.
Lemma firm_text g : NgxPartial.Firm (zs (u ++ g)).
Proof.
  rewrite Eu. destruct Pm as (N & A). destruct m as [|b w]; [congruence|]. inversion A as [|? ? B _]; subst. change (ReqLineStep.bz b <> 13%Z /\ ReqLineStep.bz b <> 10%Z). split; intros E; rewrite E in B; discriminate B.
Qed.
Lemma line_now c w z g : CL.Inv 0 c -> CL.c_w c = w -> zs (u ++ g) = w ++ z -> 0 < length w -> CL.cbuf c = w /\ line_call c = RL.parse w 0 RL.fresh.
Proof. intros I <- E L. apply line_of; [exact I|apply (firm_front _ z); rewrite <- E; apply firm_text|exact L]. Qed.
Lemma of_any_line s z g : FromLine s -> zs (u ++ g) = got (c_ph s) ++ z -> (RL.s_method (Q.rq_p (c_rq s)) =? RL.M_HEAD)%Z = bytes_eqb m s_HEAD.
Proof.
  intros (c & k & ver & L & _ & Ep & z1 & Eg) E. rewrite Eg, <- app_assoc in E. destruct (line_continuity c k ver (z1 ++ z) L) as (O & _ & _ & Sh & _). rewrite Ep, Sh, <- E.
  apply (front_heads (zs (u ++ g)) [] g); [symmetry; apply app_nil_r|]. rewrite E, O. discriminate.
Qed.
(** IV1296 *)
Theorem any_method K R0 q s s2 t0 z g code hd nine : Q.Fresh q -> Star (start R0 q) t0 -> srel K s t0 -> zs (u ++ g) = got (c_ph t0) ++ z -> NR.refuses cd s s2 code hd nine -> hd = bytes_eqb m s_HEAD /\ nine = false.
Proof.
  intros Fq St Rl Ew Rf. pose proof (at_star Q.conf_default V Call Disp PCall KR _ _ St (at_start _ _ _ _ _ _ R0 q Fq)) as I0.
  destruct Rl as [P ((j & J0 & _ & Rp) & Rv & _) _ _].
  (* the line is behind *)
  assert (Hl : has_line (c_ph t0) = true -> NR.heads (Q.rq_p (c_rq s)) = bytes_eqb m s_HEAD).
  { intros H. pose proof (of_any_line t0 z g (run_has_line _ _ _ _ _ _ _ _ _ Fq St H) Ew) as M. rewrite Rp in M. exact M. }
  assert (Hv : forall c k, c_ph s = PHost c k -> (Q.rq_ver (c_rq s) <? 1000)%Z = false).
  { intros c k E. rewrite E in P. destruct (c_ph t0) as [|c' k'| | | | | |] eqn:E'; try contradiction P. unfold IVNgxCallerRun.At in I0. rewrite E' in I0. destruct I0 as (ver & q0 & L & _ & Eq & _). rewrite <- Rv, Eq. cbn [Q.with_line Q.rq_ver].
    cbn [got] in Ew. destruct (line_continuity c' k' ver z L) as (_ & V1 & _). rewrite <- Ew in V1. apply Z.ltb_ge. exact (proj2 (whole_ten g) _ V1). }
  destruct Rf; cbn [c_ph c_rq] in *; destruct (c_ph t0) as [c'|c' k'|h'|h' k'|h' k'|c'|c'|e'] eqn:E'; try contradiction P;
    try (split; [apply Hl; reflexivity|first [reflexivity|eapply Hv; reflexivity]]).
  - (* a line that is refused *)
    subst rc. destruct P as (j1 & R). destruct (line_call_same K j1 c c' R) as (Rc & _ & _ & _ & Ms). specialize (Ms H).
    unfold IVNgxCallerRun.At in I0. rewrite E' in I0. destruct I0 as ((w1 & Sl) & _). cbn [got] in Ew. pose proof (CL.inv_star 0 _ _ (CL.inv_init 0 w1 ltac:(unfold SpecProcessLine.blen; lia)) Sl) as I.
    assert (N : 0 < length (CL.c_w c')).
    { destruct (Nat.eq_dec (length (CL.c_w c')) 0) as [N|N]; [exfalso|lia]. apply length_zero_iff_nil in N. apply H. rewrite <- Rc. unfold line_call, RL.parse, CL.cbuf. rewrite N, !skipn_nil. reflexivity. }
    destruct (line_now c' _ _ _ I eq_refl Ew N) as (_ & El). rewrite El in *. split.
    + rewrite <- (front_heads _ _ _ Ew ltac:(cbv zeta; rewrite Rc; intros X; destruct (H X))), Ms. reflexivity.
    + rewrite <- Rc, <- (parse_ext _ z) by (rewrite Rc; exact H). rewrite <- Ew. apply Z.eqb_neq. exact (proj1 (whole_ten g)).
  - (* one that is too long *)
    split; [|reflexivity]. destruct P as (j1 & R). pose proof R as (A & _). destruct (line_call_same K j1 c c' R) as (Rc & _ & _ & Ms & _). specialize (Ms H).
    destruct Ms as [(Ms & _)|(y1 & y2 & Ms & _)]; [|exfalso; apply H0; rewrite Ms; reflexivity].
    unfold IVNgxCallerRun.At in I0. rewrite E' in I0. destruct I0 as ((w1 & Sl) & _). cbn [got] in Ew. pose proof (CL.inv_star 0 _ _ (CL.inv_init 0 w1 ltac:(unfold SpecProcessLine.blen; lia)) Sl) as I.
    pose proof (al_len _ _ _ _ _ _ A) as Al. unfold SpecProcessLine.blen in Al. change (Z.of_nat (length (CL.cbuf c)) = Z.of_nat (length (CL.cbuf c')) + j1)%Z in Al.
    rewrite <- Rc in H. assert (Qs : RL.s_q (RL.r_st (line_call c')) <> RL.QStart) by (rewrite Ms; exact H0). assert (Sr : RL.s_rs (RL.r_st (line_call c')) = RL.PAt (a - j1)) by (rewrite Ms; cbn; rewrite H1; reflexivity).
    assert (N : 0 < length (CL.c_w c')).
    { destruct (Nat.eq_dec (length (CL.c_w c')) 0) as [N|N]; [exfalso|lia]. apply length_zero_iff_nil in N. apply Qs. unfold line_call. rewrite (CL.line_buffer 0 c' I). unfold RL.parse, CL.cbuf. rewrite N, !skipn_nil. reflexivity. }
    destruct (line_now c' _ _ _ I eq_refl Ew N) as (Eb & El). rewrite El in *. rewrite Eb in Al.
    assert (Eo : CL.c_w c' = zs (ImplDecide.bs (CL.c_w c'))) by (symmetry; apply IVNgxTarget.zs_bs; pose proof (IVNgxTarget.isb_zs (u ++ g)) as Is; rewrite Ew in Is; apply Forall_app in Is; apply Is).
    rewrite Eo in H, Qs, Sr. destruct (open_start _ H Qs) as (a1 & A1 & A2). rewrite Sr in A2. injection A2 as A2. rewrite <- Eo in H, Qs.
    rewrite <- (front_heads _ _ _ Ew ltac:(cbv zeta; intros _; split; [exact Qs|unfold LP.blen; unfold NR.big in H2; lia])), Ms. reflexivity.
Qed.
End READER.

(** ** In a run *)
Section OF.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation Seen := (Seen V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation cdx := (ocd V Call Disp PCall KR IR BR CR K0 Expects).
Variables (os : list bytes) (qs : list request).
Hypothesis Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs.
Variables (s : D.st) (z : list Z) (o : D.obj).
Hypotheses (Sn : Seen s) (Ew : enc (concat os) = D.s_got s ++ z) (Fh : Fitting os s) (Eo : D.s_cur s = Some o) (Lo : D.o_left o = true).
(** The octets of the request at hand, wherever its reader is. *)
Lemma seen_open : exists K R0 q t, Q.Fresh q /\ enc (concat (skipn (length (D.s_lives s)) os)) = got (c_ph t) ++ z /\ CStar Q.conf_default V Call Disp PCall KR (start R0 q) t /\ srel K (D.o_c o) t.
Proof.
  destruct Sn as (x & t & X & N & A). pose proof (got_of os s z Ew x t N A) as Gx. pose proof (fit_of os s x t N A Fh) as Fx. pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) as El.
  pose proof (al_cur _ _ A) as C1. rewrite (nr_cur _ _ N) in C1. unfold x_j in C1. rewrite Eo in C1. destruct (j_cur (i_j (x_i x))) as [o0|] eqn:E0; [|discriminate C1]. cbn [option_map] in C1. injection C1 as Q1 Q2 Q3 Q4 _ Q5 Q6 Q7 Q8.
  destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ El) as (i' & E' & L & Ls & Gt & Cu). pose proof Cu as Cu0. rewrite E0 in Cu. destruct Cu as (o' & Eo' & A1 & A2 & A3 & _). rewrite <- Gt in Gx.
  assert (Ec : o_req o' = D.o_c o) by congruence. destruct (at_open on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os i' E' z o' L Gx (BodyCount.fit_same os _ _ Ls Cu0 Fx) Eo' ltac:(congruence)) as (K & R0 & q & t0 & H). rewrite Ec in H.
  assert (Ll : length (D.s_lives s) = length (j_lives (i_j i'))) by (rewrite Ls; change (length (D.s_lives s) = length (j_lives (x_j x))); rewrite <- (al_lives _ _ A), (nr_lives _ _ N), length_map; reflexivity). rewrite Ll. exists K, R0, q, t0. exact H.
Qed.
Lemma both_nth {T U : Type} (R : T -> U -> Prop) a b i x : Forall2 R a b -> nth_error a i = Some x -> exists y, nth_error b i = Some y /\ R x y.
Proof. intros F. revert i. induction F as [|x0 y0 a b H _ IH]; intros [|i] E; try discriminate E; [injection E as <-; exists y0; split; [reflexivity|exact H]|exact (IH _ E)]. Qed.
Lemma next_text n : (exists u q, nth_error os n = Some u /\ nth_error qs n = Some q /\ LineOf (req_method q) u /\ concat (skipn n os) = u ++ concat (skipn (S n) os)) \/ concat (skipn n os) = [].
Proof.
  destruct (nth_error os n) as [u|] eqn:Eu; [left|right; rewrite skipn_all2 by (apply nth_error_None; exact Eu); reflexivity].
  destruct (both_nth _ _ _ _ _ Os Eu) as (q & Eq & c & Oc). exists u, q. split; [reflexivity|]. split; [exact Eq|]. split; [exact (line_of_text _ _ _ Oc)|exact (from_cons os _ u Eu)].
Qed.
Theorem seen_refuses s2 code hd nine : NR.refuses cdx (D.o_c o) s2 code hd nine -> exists q, nth_error qs (length (D.s_lives s)) = Some q /\ hd = bytes_eqb (req_method q) s_HEAD /\ nine = false.
Proof.
  intros Rf. destruct seen_open as (K & R0 & q & t0 & Fq & Er & St & Rl). destruct (next_text (length (D.s_lives s))) as [(u & a & Eu & Ea & (t & x & Ex & Pm & Pt) & Ec)|Ec]; rewrite Ec in Er.
  - exists a. split; [exact Ea|]. exact (any_method V Call Disp PCall KR cdx _ t x u Ex Pm Pt K R0 q _ s2 t0 z _ code hd nine Fq St Rl Er Rf).
  - exfalso. symmetry in Er. apply app_eq_nil in Er as (Er & _). exact (empty_no V Call Disp PCall KR IR BR CR K0 Expects K R0 q _ s2 t0 code hd nine Fq St Rl Er Rf).
Qed.
Theorem seen_not_nine v : c_ph (D.o_c o) <> PEnd (E09 v).
Proof.
  intros E9. destruct seen_open as (K & R0 & q & t0 & Fq & Er & St & Rl). pose proof (sr_ph _ _ _ Rl) as Pr. rewrite E9 in Pr.
  destruct (c_ph t0) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr. destruct et as [| |w| | | | | |]; try discriminate Pr. cbn [got] in Er.
  destruct (nine_star V Call Disp PCall KR _ _ St (at_start _ _ _ _ _ _ R0 q Fq) w Et) as [Q|(c & k & ver & L & Lv & Ew0)]; [discriminate Q|]. destruct (line_continuity c k ver z L) as (_ & V1 & _). rewrite Ew0, <- Er in V1.
  destruct (next_text (length (D.s_lives s))) as [(u & a & Eu & Ea & (t & x & Ex & Pm & Pt) & Ec)|Ec]; rewrite Ec in V1; [|vm_compute in V1; discriminate V1].
  pose proof (proj2 (whole_ten _ t x u Ex Pm Pt _) _ V1). lia.
Qed.
End OF.

(** ** nginx as a proxy *)
Section PROXY.
Variables (cd : D.code) (host : list Z) (p : NgxProxy.pst) (os : list bytes) (qs : list request) (z : list Z) (o : D.obj).
Hypotheses (Ct : Contracts cd) (R : NgxProxy.prun cd host p) (Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs).
Hypotheses (Ew : D.octz (concat os) = D.s_got (NgxProxy.p_n p) ++ z) (Eo : D.s_cur (NgxProxy.p_n p) = Some o) (Lo : D.o_left o = true).
(** IV1297 *)
Theorem page_method s2 code hd nine : NR.refuses cd (D.o_c o) s2 code hd nine -> exists q, nth_error qs (length (D.s_lives (NgxProxy.p_n p))) = Some q /\ hd = bytes_eqb (req_method q) s_HEAD /\ nine = false.
Proof.
  pose proof (fitting_proxy os _ _ _ Ct R) as Fh. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
  exact (seen_refuses on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os _ z o (proj2 (px_reads_as V Call Disp PCall KR IR BR CR K0 Expects host _ R)) Ew Fh Eo Lo s2 code hd nine).
Qed.
(** IV1298 *)
Theorem not_nine v : c_ph (D.o_c o) <> PEnd (E09 v).
Proof.
  pose proof (fitting_proxy os _ _ _ Ct R) as Fh. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
  exact (seen_not_nine on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os _ z o (proj2 (px_reads_as V Call Disp PCall KR IR BR CR K0 Expects host _ R)) Ew Fh Eo Lo v).
Qed.
End PROXY.
