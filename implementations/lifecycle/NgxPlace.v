(** * IV834, IV835: which message a request object of nginx is, for any
      number of requests, and also when its body is still arriving

    [NgxEarlyNext.second_ip] places the second request.  Here, by induction:

    - [begins_at]: with whole messages [os] one behind the other, of which
      nginx has received a front part, its request object number [n] begins
      at the end of the messages before number [n]: what it was given, and
      what was received since, and what is still to come, is the text from
      message [n] on;
    - [method_is]: the method that the fields of object [n] show is the one
      of message [n].  This holds when the request is at its end, and when
      its header section is, and the body is arriving;
    - [answers_message]: so a final response of nginx with the number [n] is
      a text of [NgxRespGen] for the method of message [n], also when it was
      given ahead of the body.

    [os] are whole texts, and nginx may have less than them ([z]).  This is
    a statement about front parts of texts: not one that the rest arrived.
    In [method_is], for a body that is arriving, a way for the body to go on
    is used to read off the method.  The method was fixed before that, by
    the fields that the object already has; nothing else is taken from it.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma short_tail a b : NgxHF.Short (a ++ b) -> NgxHF.Short b.
Proof. unfold NgxHF.Short. rewrite length_app. set (T := (SpecChunked.MAXOFF - 9)%Z). clearbody T. lia. Qed.
Lemma meth_one s m m' : Meth s m -> Meth s m' -> m = m'.
Proof. intros (l & (f & a & e & _ & ->) & ->) (l' & (f' & a' & e' & _ & ->) & ->). reflexivity. Qed.

Lemma forall2_nth_l {A T : Type} (P : A -> T -> Prop) l1 l2 : Forall2 P l1 l2 -> forall n y, nth_error l2 n = Some y -> exists x, nth_error l1 n = Some x /\ P x y.
Proof. induction 1 as [|x y l1 l2 H _ IH]; intros [|n] w E; try discriminate E; [injection E as <-; exists x; auto|exact (IH n w E)]. Qed.

Section OF.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation Klog := (klog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Elog := (elog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KR).
Local Abbreviation Chain := (Chain Q.conf_default V Call Disp PCall KR IR ok_in K0).
Local Abbreviation Follows := (Follows IR ok_in K0).
Local Abbreviation LifeOk := (LifeOk Q.conf_default V Call Disp PCall KR).

(** ** The octets that were received when a request began *)
Lemma chain_te ls : Chain ls -> forall l0 x, ls = l0 ++ [x] -> forall n l, nth_error ls n = Some l -> exists d, l_te x = l_te l ++ d.
Proof.
  induction 1 as [|ls y Ch IH F O]; intros l0 x E n l En; [destruct l0; discriminate E|]. apply app_inj_tail in E as (<- & <-).
  apply nth_snoc in En as [En|(_ & ->)]; [|exists []; symmetry; apply app_nil_r]. destruct O as [_ _ _ _ (d & _ & Te)].
  inversion F as [s d0 B E0 E1 E2|l1 l2 y0 s d0 Ha B E0 E1 E2]; subst; [destruct n; discriminate En|]. destruct (IH _ _ eq_refl n l En) as (d1 & E3). exists (d1 ++ d). rewrite Te, <- E2, E3, app_assoc. reflexivity.
Qed.
Lemma follows_form ls s tb : Follows ls s tb -> exists K R0 q, s = start_in K R0 q /\ Q.Fresh q.
Proof. intros Fl. inversion Fl as [s0 d B|l0 l y s0 d Ha B]; subst; [exact (begins_form IR K0 IRm _ _ _ B Logic.I)|exact (begins_form IR K0 IRm _ _ _ B (ha_call _ _ _ Ha))]. Qed.
Lemma first_form s tb : Follows [] s tb -> exists w q, s = start_in K0 w q /\ Q.Fresh q /\ tb = K0 ++ w.
Proof.
  intros F. inversion F as [s0 d B|l0 l y s0 d Ha B Eq]; subst; [|match goal with H : _ ++ _ = [] |- _ => apply app_eq_nil in H as (_ & H); discriminate H end].
  inversion B as [i q w Hi Iq|]; subst. exists d, q. split; [reflexivity|]. split; [apply init_fresh; rewrite <- (IRm i Hi); exact Iq|reflexivity].
Qed.
Lemma last_te j l0 x : NgxJoint.Inv Q.conf_default V Call Disp PCall KR IR ok_in K0 j -> j_lives j = l0 ++ [x] -> exists d, K0 ++ j_got j = l_te x ++ d.
Proof.
  intros (_ & Iv) Ls. destruct (j_cur j) as [o|].
  - destruct Iv as [_ (d2 & _ & Rd) _ _ Op Dn]. destruct (o_left o) eqn:Lo.
    + specialize (Op eq_refl). rewrite Ls in Op. inversion Op as [s0 d3 B Q|l1 l2 y s0 d3 Ha B Q Q1 Q2]; [destruct l0; discriminate Q|]. apply app_inj_tail in Q as (_ & ->). exists d2. rewrite Rd, <- Q2. reflexivity.
    + destruct (Dn eq_refl) as (_ & l1 & s0 & _ & Q). rewrite Ls in Q. apply app_inj_tail in Q as (_ & ->). exists []. symmetry. apply app_nil_r.
  - unfold Between in Iv. destruct (j_next j) as [y|]; [|destruct Iv as (Q & _); rewrite Ls in Q; destruct l0; discriminate Q]. destruct Iv as (l1 & l2 & Q & _ & Te2). rewrite Ls in Q. apply app_inj_tail in Q as (_ & ->). exists []. rewrite app_nil_r. symmetry. exact Te2.
Qed.
(** A request that was read to its end. *)
Lemma life_facts i E n l : Klog i E -> nth_error (j_lives (i_j i)) n = Some l ->
  Star (l_beg l) (l_end l) /\ accepted (l_end l) /\ exists d d2, got (c_ph (l_end l)) = got (c_ph (l_beg l)) ++ d /\ l_te l = l_tb l ++ d /\ K0 ++ j_got (i_j i) = l_te l ++ d2.
Proof.
  intros R El. destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as Iv. pose proof (proj1 Iv) as Ch.
  pose proof (two_at _ _ _ (sm_lives _ _ Sm) n) as T. rewrite El in T. destruct (nth_error (j_lives j) n) as [l1|] eqn:El1; [|destruct T]. destruct T as (T1 & T2 & T3 & T4). rewrite <- (sm_got _ _ Sm). rewrite T1, T2, T3, T4 || rewrite <- T1, <- T2, <- T3, <- T4.
  destruct (chain_nth V Call Disp PCall KR IR K0 _ Ch n l1 El1) as (O & F). destruct O as [O1 _ O2 O3 (d & G & Te)]. split; [exact (cstar_trans _ _ _ _ _ _ _ _ _ O1 O2)|]. split; [exact O3|].
  assert (Ls : exists l0 x, j_lives j = l0 ++ [x]) by (destruct (j_lives j) as [|x l0] using rev_ind; [destruct n; discriminate El1|eauto]). destruct Ls as (l0 & x & Ls). destruct (chain_te _ Ch _ _ Ls n l1 El1) as (d1 & E1).
  destruct (last_te j l0 x Iv Ls) as (d2 & E2). exists d, (d1 ++ d2). split; [exact G|]. split; [exact Te|]. rewrite E2, E1, <- app_assoc. reflexivity.
Qed.
(** What a request object that was made is, and what came after it began. *)
Lemma begun_facts i E n s tb : Klog i E -> begun (i_j i) n s tb -> (n = 0 -> exists w q, s = start_in K0 w q /\ Q.Fresh q /\ tb = K0 ++ w) /\ exists D, K0 ++ j_got (i_j i) = tb ++ D.
Proof.
  intros R Bn. pose proof Bn as Bn0. destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (j & Rj & Sm). apply (same_begun _ _ _ _ _ Sm) in Bn. pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (Ch & Iv).
  destruct Bn as [(l & El & <- & <-)|(-> & o & Eo & Lo & <- & <-)].
  - split; [intros ->; exact (first_form _ _ (proj2 (chain_nth V Call Disp PCall KR IR K0 _ Ch 0 l El)))|].
    destruct Bn0 as [(l1 & El1 & _ & Et)|(-> & _)]; [|pose proof (nth_lt _ _ _ El) as X; rewrite (same_len _ _ Sm) in X; lia]. rewrite <- Et. destruct (life_facts i E n l1 R El1) as (_ & _ & d & d2 & _ & Te & Eg). exists (d ++ d2). rewrite Eg, Te, <- app_assoc. reflexivity.
  - rewrite Eo in Iv. pose proof (ob_open _ _ _ _ _ _ _ _ _ _ _ _ Iv Lo) as F. split; [|destruct (ob_read _ _ _ _ _ _ _ _ _ _ _ _ Iv) as (d & _ & Rd); rewrite <- (sm_got _ _ Sm); eauto].
    intros Z0. destruct (j_lives j); [exact (first_form _ _ F)|discriminate Z0].
Qed.
Lemma begun_life j n l : nth_error (j_lives j) n = Some l -> begun j n (l_beg l) (l_tb l). Proof. intros E. left. eauto. Qed.
Lemma begun_before j n s tb : begun j (S n) s tb -> exists l, nth_error (j_lives j) n = Some l.
Proof.
  intros [(l & E & _)|(E & _)]; apply nth_some; [pose proof (nth_lt _ _ _ E); lia|lia].
Qed.

Variables (os : list bytes) (qs : list request).
Hypotheses (Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs) (Sh : NgxHF.Short (concat os)).
Lemma short_from n : NgxHF.Short (concat (skipn n os)).
Proof. rewrite <- (firstn_skipn n os), concat_app in Sh. exact (short_tail _ _ Sh). Qed.
Lemma os_at n o : nth_error os n = Some o -> exists a c, nth_error qs n = Some a /\ ReqOctets strict o a c.
Proof.
  intros E. clear Sh. revert n E. induction Os as [|o0 a0 l1 l2 (c & U) F IH]; intros [|n] E; try discriminate E; [injection E as <-; exists a0, c; auto|exact (IH F n E)].
Qed.
Lemma from_cons n o : nth_error os n = Some o -> concat (skipn n os) = o ++ concat (skipn (S n) os).
Proof. clear Os Sh. revert n. induction os as [|x l IH]; intros [|n] E; try discriminate E; cbn [nth_error] in E; [injection E as ->; reflexivity|exact (IH n E)]. Qed.

(** ** Where each request begins (IV834) *)
Theorem begins_at i E z : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> forall n s tb, n <= length os -> begun (i_j i) n s tb ->
  exists K R0 q D, s = start_in K R0 q /\ Q.Fresh q /\ K0 ++ j_got (i_j i) = tb ++ D /\ enc (concat (skipn n os)) = R0 ++ D ++ z.
Proof.
  intros R Ew. induction n as [|n IH]; intros s tb Ln Bn.
  - destruct (begun_facts i E 0 s tb R Bn) as (F & D & Ed). destruct (F eq_refl) as (w & q & -> & Fq & ->). exists K0, w, q, D. split; [reflexivity|]. split; [exact Fq|]. split; [exact Ed|]. rewrite <- app_assoc in Ed. apply app_inv_head in Ed. rewrite skipn_O, Ew, Ed, <- app_assoc. reflexivity.
  - destruct (begun_before _ _ _ _ Bn) as (l & El). destruct (IH _ _ ltac:(lia) (begun_life _ _ _ El)) as (K & R0 & q & D & Eb & Fq & Ed & Er). destruct (nth_some os n Ln) as (o & Eo). destruct (os_at n o Eo) as (a & c & _ & U).
    destruct (begun_facts i E (S n) s tb R Bn) as (_ & D2 & Ed2). pose proof (short_from n) as Sn. rewrite (from_cons n o Eo) in Er, Sn.
    destruct (exchange_text on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf i E n l s tb K R0 q o a c _ (D2 ++ z) R El Bn Eb U Sn) as (D1 & K' & R1 & q' & Te & Etb & Es & Fq' & _ & Ey).
    { intros D1 Te. rewrite Er. assert (Q0 : D = D1 ++ D2); [|rewrite Q0, <- !app_assoc; reflexivity]. apply (app_inv_head (l_tb l)). rewrite <- Ed, app_assoc, <- Te.
      destruct (exchange V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf i E n l s tb R El Bn) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & Etb & _). rewrite <- Etb. exact Ed2. }
    exists K', R1, q', D2. auto.
Qed.

(** ** The method (IV835) *)
(** An accepted object holds the request of the text it was read from. *)
Lemma accepted_request K R0 q s u a c y z : ReqOctets strict u a c -> NgxHF.Short (u ++ y) -> Q.Fresh q -> Star (start_in K R0 q) s -> accepted s -> K ++ enc (u ++ y) = got (c_ph s) ++ z -> exists d, Held s d /\ NgxHF.Corresponds a d.
Proof.
  intros U Su Fq St (W & pos & out & Ac) Ew. destruct (entry_refines _ _ _ _ _ _ _ _ _ _ Fq St) as (t & St' & Rl). pose proof (srel_got _ _ _ Rl) as Gt. rewrite Gt, <- app_assoc in Ew. apply app_inv_head in Ew.
  assert (Ex : u ++ y = xs [u; y]) by (cbn; rewrite app_nil_r; reflexivity). rewrite Ex in Su, Ew.
  assert (Rn : CallerRun Q.conf_default V Call Disp PCall KR (enc (xs [u; y])) t) by (exists R0, q; split; [exact Fq|]; split; [exact St'|]; exists z; exact Ew).
  pose proof (sr_ph _ _ _ Rl) as Pr. rewrite Ac in Pr. destruct (c_ph t) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr. destruct et as [| | | | | | |W' pos' out'|]; try discriminate Pr.
  destruct (ngx_first_text on V Call Disp PCall KR u a c [y] t W' pos' out' CS U Su Rn Et) as (_ & _ & _ & r & Ag & Co).
  pose proof (shows_same K _ _ _ _ _ _ _ s t _ Rn Rl ltac:(apply Forall_forall; intros v I; apply in_map_iff in I as (b & <- & _); destruct b; vm_compute; split; congruence) Ag) as Ag'.
  exists (NgxHF.ngx_reads r out'). split; [do 4 eexists; split; [exact Ag'|reflexivity]|exact Co].
Qed.
Lemma accepted_method K R0 q s u a c y z m : ReqOctets strict u a c -> NgxHF.Short (u ++ y) -> Q.Fresh q -> Star (start_in K R0 q) s -> accepted s -> K ++ enc (u ++ y) = got (c_ph s) ++ z -> Meth s m -> m = req_method a.
Proof.
  intros U Su Fq St Ac Ew M. destruct (accepted_request K R0 q s u a c y z U Su Fq St Ac Ew) as (d & H & Co). rewrite (meth_one _ _ _ M (held_meth _ _ H)). exact (NgxHF.co_method _ _ Co).
Qed.
(** The header section is at its end, and the body is arriving. *)
Lemma arriving_method K R0 q s c0 u a c y z m : ReqOctets strict u a c -> NgxHF.Short (u ++ y) -> Q.Fresh q -> Star (start_in K R0 q) s -> c_ph s = PLen c0 -> LI c0 -> (0 <= BSC.l_rest c0)%Z -> Counted s ->
  K ++ enc (u ++ y) = got (c_ph s) ++ z -> Meth s m -> m = req_method a.
Proof.
  intros U Su Fq St Ep Li R1 Ct Ew M. destruct s as [ph rq lh tr]. cbn [c_ph] in *. subst ph. cbn [got] in Ew. unfold Counted in Ct. cbn [c_ph] in Ct.
  set (n := Z.to_nat (BSC.l_d c0 + BSC.l_p c0 + BSC.l_rest c0 - PL.blen (BSC.l_w c0 ++ z))).
  assert (Lz : (PL.blen (BSC.l_w c0 ++ z) = PL.blen K + Z.of_nat (length (u ++ y)))%Z) by (rewrite <- Ew, blen_app; unfold PL.blen at 2, ReqLineStep.zs; rewrite length_map; reflexivity).
  destruct (body_out V Call Disp PCall KR c0 rq lh tr (z ++ enc (repeat x00 n)) Li R1) as (o1 & Sx).
  { rewrite app_assoc, blen_app. unfold PL.blen at 2. unfold ReqLineStep.zs. rewrite length_map, repeat_length. lia. }
  refine (accepted_method K R0 q _ u a c (y ++ repeat x00 n) [] m U _ Fq (cstar_trans _ _ _ _ _ _ _ _ _ St Sx) ltac:(do 3 eexists; reflexivity) _ _).
  - pose proof (blen_pos K). unfold NgxHF.Short in *. rewrite app_assoc, length_app, repeat_length. subst n. set (T := (SpecChunked.MAXOFF - 9)%Z) in *. clearbody T. lia.
  - cbn [c_ph got]. rewrite app_nil_r, (app_assoc _ z), <- Ew. unfold ReqLineStep.zs. rewrite !map_app, <- !app_assoc. reflexivity.
  - exact M.
Qed.

(** The other events are the fixed text of a 100. *)
Lemma hundreds i E n x : Elog i E -> nth_error E n = Some x -> t_fin x = false -> t_txt x = s100.
Proof.
  intros R Ex Fx. pose proof (beside_inv _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf i E R) as X. unfold EInv in X.
  assert (G : forall i1 E1, Klog i1 E1 -> nth_error E1 n = Some x -> t_txt x = s100) by (intros i1 E1 L Q; pose proof (proj2 (proj2 (klog_events _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf i1 E1 L)) n x Q) as A; rewrite Fx in A; exact A).
  destruct (early (i_j i)); [|exact (G _ _ X Ex)]. destruct X as (o & j' & w' & E' & m & r & u & [L _ _ _ _ _ _ _ _ _ ->]). apply nth_snoc in Ex as [Ex|(_ & ->)]; [exact (G _ _ L Ex)|discriminate Fx].
Qed.
(** The request object number [n], finished or at hand, and message [n]. *)
Theorem method_is i E z : Klog i E -> enc (concat os) = j_got (i_j i) ++ z ->
  (forall n l m a, nth_error (j_lives (i_j i)) n = Some l -> nth_error qs n = Some a -> Meth (l_end l) m -> m = req_method a) /\
  (forall o m a, j_cur (i_j i) = Some o -> o_left o = true -> o_hand o = true -> scan (o_req o) <> None -> Counted (o_req o) -> nth_error qs (length (j_lives (i_j i))) = Some a -> Meth (o_req o) m -> m = req_method a).
Proof.
  intros R Ew. assert (Lq : length os = length qs) by exact (Forall2_length Os).
  assert (Text : forall n a, nth_error qs n = Some a -> exists u c, n <= length os /\ ReqOctets strict u a c /\ concat (skipn n os) = u ++ concat (skipn (S n) os) /\ NgxHF.Short (u ++ concat (skipn (S n) os))).
  { intros n a Ea. pose proof (nth_lt _ _ _ Ea) as Ln. destruct (nth_some os n ltac:(rewrite Lq; exact Ln)) as (u & Eu). destruct (os_at n u Eu) as (a' & c & Ea' & U). rewrite Ea in Ea'. injection Ea' as <-. exists u, c. rewrite <- (from_cons n u Eu). split; [lia|]. split; [exact U|]. split; [reflexivity|exact (short_from n)]. }
  split.
  - intros n l m a El Ea M. destruct (Text n a Ea) as (u & c & Ln & U & Ec & Su). destruct (begins_at i E z R Ew n _ _ Ln (begun_life _ _ _ El)) as (K & R0 & q & D & Eb & Fq & Ed & Er).
    destruct (life_facts i E n l R El) as (St & Ac & d & d2 & G & Te & Eg). rewrite Ec in Er. rewrite Eb in St, G. cbn [start_in c_ph got CL.c_w] in G.
    assert (ED : D = d ++ d2) by (apply (app_inv_head (l_tb l)); rewrite <- Ed, Eg, Te, <- app_assoc; reflexivity).
    refine (accepted_method K R0 q _ u a c _ (d2 ++ z) m U Su Fq St Ac _ M). rewrite Er, G, ED, <- !app_assoc. reflexivity.
  - intros o m a Eo Lo Oh Sn Ct Ea M. destruct (Text _ a Ea) as (u & c & Ln & U & Ec & Su).
    assert (Bn : begun (i_j i) (length (j_lives (i_j i))) (o_beg o) (o_tb o)) by (right; split; [reflexivity|]; exists o; auto).
    destruct (begins_at i E z R Ew _ _ _ Ln Bn) as (K & R0 & q & D & Eb & Fq & Ed & Er). rewrite Ec in Er.
    destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (Ch & Iv). rewrite (sm_cur _ _ Sm), Eo in Iv.
    pose proof (ob_run _ _ _ _ _ _ _ _ _ _ _ _ Iv) as St. destruct (ob_read _ _ _ _ _ _ _ _ _ _ _ _ Iv) as (d & G & Rd). rewrite (sm_got _ _ Sm), Ed in Rd. apply app_inv_head in Rd. subst d. rewrite Eb in St, G. cbn [start_in c_ph got CL.c_w] in G.
    assert (Et : K ++ enc (u ++ concat (skipn (S (length (j_lives (i_j i)))) os)) = got (c_ph (o_req o)) ++ z) by (rewrite Er, G, <- !app_assoc; reflexivity).
    pose proof (reader_in V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf i E o (late_runs _ _ _ _ _ _ _ _ _ _ _ _ _ R) Eo Lo) as Li.
    destruct (ob_hand _ _ _ _ _ _ _ _ _ _ _ _ Iv Oh) as (_ & _ & _ & _ & _ & (_ & Ib) & _). unfold Counted, scan in Ct, Sn. destruct (c_ph (o_req o)) as [| | | | |c0| |e] eqn:Ep; try contradiction.
    + rewrite <- Ep in Et. exact (arriving_method K R0 q _ c0 u a c _ z m U Su Fq St Ep (proj1 Li) (proj2 Li) ltac:(unfold Counted; rewrite Ep; exact Ct) Et M).
    + destruct e as [| | | | | | |W pos out|]; try congruence. rewrite <- Ep in Et. exact (accepted_method K R0 q _ u a c _ z m U Su Fq St ltac:(do 3 eexists; exact Ep) Et M).
Qed.

(** The request that a finished object holds is the one of its message. *)
Theorem life_request i E z n l a : Klog i E -> enc (concat os) = j_got (i_j i) ++ z -> nth_error (j_lives (i_j i)) n = Some l -> nth_error qs n = Some a ->
  exists d, Held (l_end l) d /\ NgxHF.Corresponds a d.
Proof.
  intros R Ew El Ea. destruct (forall2_nth_l _ _ _ Os n a Ea) as (u & Eu & c & U). pose proof (nth_lt _ _ _ Eu) as Ln.
  destruct (begins_at i E z R Ew n _ _ ltac:(lia) (begun_life _ _ _ El)) as (K & R0 & q & D & Eb & Fq & Ed & Er).
  destruct (life_facts i E n l R El) as (St & Ac & d & d2 & G & Te & Eg). pose proof (short_from n) as Su. rewrite (from_cons n u Eu) in Er, Su. rewrite Eb in St, G. cbn [start_in c_ph got CL.c_w] in G.
  assert (ED : D = d ++ d2) by (apply (app_inv_head (l_tb l)); rewrite <- Ed, Eg, Te, <- app_assoc; reflexivity).
  refine (accepted_request K R0 q _ u a c _ (d2 ++ z) U Su Fq St Ac _). rewrite Er, G, ED, <- !app_assoc. reflexivity.
Qed.

(** IV835: whose response it is, and for which method, from the message. *)
Theorem answers_message i E z n x a : Elog i E -> enc (concat os) = j_got (i_j i) ++ z -> Going (i_j i) -> nth_error E n = Some x -> nth_error qs (t_no x) = Some a ->
  if t_fin x then (exists r, nresp_ok r /\ t_txt x = ngx_text (req_method a) r) /\ (t_no x < length (j_lives (i_j i)) \/ t_no x = length (j_lives (i_j i)) /\ exists o, j_cur (i_j i) = Some o /\ o_hand o = true /\ o_left o = true /\ o_sent o = true)
  else t_txt x = s100.
Proof.
  intros R Ew Go Ex Ea. destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (i' & E' & L & Ls & Gt & Cu). rewrite <- Gt in Ew. destruct (method_is i' E' z L Ew) as (M1 & M2). rewrite Ls in *. destruct (t_fin x) eqn:Fx.
  - destruct (attributed Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E n x R Ex Fx) as [(b & l & d & r & El & H & Ok & Et & _)|(En & _ & o & m & r & Eo & Oh & Ol & Os1 & M & Ok & Et)].
    + split; [|left; exact (nth_lt _ _ _ El)]. exists r. split; [exact Ok|]. rewrite Et. f_equal. exact (M1 _ _ _ _ El Ea (held_meth _ _ H)).
    + split; [|right; split; [exact En|eauto]]. exists r. split; [exact Ok|]. rewrite Et. f_equal. rewrite Eo in Cu. destruct Cu as (o' & Eo' & Er & Elf & Eh & _). destruct (Go o Eo Ol) as (Sn & Ct). rewrite En in Ea.
      apply (M2 o' m a Eo'); rewrite ?Er; congruence || assumption.
  - exact (hundreds i E n x R Ex Fx).
Qed.
End OF.
