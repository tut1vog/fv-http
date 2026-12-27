(** * IV815, IV816, IV824: where the next request begins, and how far nginx has
      read, with responses ahead of the body

    - [early_exchange]: [NgxLateNext.exchange] for the runs of [NgxEarly];
    - [taken_arrived]: the reader stands within the octets that were read;
    - [finish]: if the octets still to come of the body are there, a run goes
      on and takes them, with no other response and no other event.  It says
      what a run could do, not that the program gets there;
    - [second_ip]: the interval of the second request that nginx has read,
      when the first one is finished: it begins at the end of the first
      message, and its length and what is still to come make up the second.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section OF.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation Klog := (klog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Elog := (elog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Xrun := (xrun Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KR).

(** The octets read, the finished requests and the request at hand are those
    of a run that gives no response ahead of a body. *)
Lemma with_klog i E : Elog i E -> exists i' E', Klog i' E' /\ j_lives (i_j i') = j_lives (i_j i) /\ j_got (i_j i') = j_got (i_j i) /\
  match j_cur (i_j i) with None => j_cur (i_j i') = None | Some o => exists o', j_cur (i_j i') = Some o' /\ o_req o' = o_req o /\ o_left o' = o_left o /\ o_hand o' = o_hand o /\ o_beg o' = o_beg o /\ o_tb o' = o_tb o /\ o_at o' = o_at o end.
Proof.
  intros R. pose proof (beside_inv _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ R) as X. unfold EInv in X. destruct (early (i_j i)).
  - destruct X as (o & j' & w' & E' & m & r & u & [L Eo (Oh & Ol & _) Ej _ _ _ _ _ _ _]). exists (I j' (i_test i) w'), E'. split; [exact L|]. cbn [i_j]. rewrite Ej, Eo. cbn [j_cur j_lives j_got]. split; [reflexivity|]. split; [reflexivity|]. eexists. split; [reflexivity|]. cbn. auto 8.
  - exists i, E. split; [exact X|]. split; [reflexivity|]. split; [reflexivity|]. destruct (j_cur (i_j i)) as [o|]; [|reflexivity]. exists o. auto 8.
Qed.
Lemma begun_same j j' n s tb : j_lives j' = j_lives j -> (forall o, j_cur j = Some o -> exists o', j_cur j' = Some o' /\ o_left o' = o_left o /\ o_beg o' = o_beg o /\ o_tb o' = o_tb o) -> begun j n s tb -> begun j' n s tb.
Proof.
  intros L O [B|(En & o & Eo & Lo & Bo & To)]; [left; rewrite L; exact B|right]. rewrite L. split; [exact En|]. destruct (O o Eo) as (o' & Eo' & A1 & A2 & A3). exists o'. rewrite A1, A2, A3. auto.
Qed.

(** The octets of a request, and where the next one begins:
    [NgxLateNext.exchange] for these runs. *)
Theorem early_exchange i E n l s tb : Elog i E -> nth_error (j_lives (i_j i)) n = Some l -> begun (i_j i) (S n) s tb ->
  exists K R0 q D M K' R1 q' out t,
    l_beg l = start_in K R0 q /\ Q.Fresh q /\ l_te l = l_tb l ++ D /\ tb = l_te l /\
    c_ph (l_end l) = PEnd (EAcc (K ++ R0 ++ D) (PL.blen (K ++ M)) out) /\ s = start_in K' R1 q' /\ Q.Fresh q' /\ R0 ++ D = M ++ R1 /\
    Star (start R0 q) t /\ c_ph t = PEnd (EAcc (R0 ++ D) (PL.blen M) out).
Proof.
  intros R El Bn. destruct (with_klog i E R) as (i' & E' & L & Ls & _ & Cu). rewrite <- Ls in El.
  refine (exchange V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf i' E' n l s tb L El (begun_same _ _ _ _ _ Ls _ Bn)).
  intros o Eo. rewrite Eo in Cu. destruct Cu as (o' & A1 & _ & A2 & _ & A3 & A4 & _). exists o'. auto.
Qed.

Lemma beg_form j o : jrun Q.conf_default V Call Disp PCall KR IR ok_in K0 j -> j_cur j = Some o -> o_left o = true -> exists K R0 q t, o_beg o = start_in K R0 q /\ Q.Fresh q /\ Star (start R0 q) t /\ srel K (o_req o) t.
Proof.
  intros Rj Eo Lo. pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (Ch & Iv). rewrite Eo in Iv.
  pose proof (ob_run _ _ _ _ _ _ _ _ _ _ _ _ Iv) as Rn. pose proof (ob_open _ _ _ _ _ _ _ _ _ _ _ _ Iv Lo) as Fl.
  assert (Fb : exists K R0 q, o_beg o = start_in K R0 q /\ Q.Fresh q).
  { inversion Fl as [s0 d B|ls l0 y s0 d Ha B]; subst; [exact (begins_form IR K0 IRm _ _ _ B Logic.I)|exact (begins_form IR K0 IRm _ _ _ B (ha_call _ _ _ Ha))]. }
  destruct Fb as (K & R0 & q & Eb & Fq). rewrite Eb in Rn. destruct (entry_refines K _ _ _ _ _ _ _ _ _ Fq Rn) as (t & St & Rl). exists K, R0, q, t. auto.
Qed.
Lemma len_there R0 q t c : Q.Fresh q -> Star (start R0 q) t -> c_ph t = PLen c -> LI c /\ (0 <= BSC.l_rest c)%Z.
Proof.
  intros Fq St Et. pose proof (at_star _ _ _ _ _ _ _ _ St (at_start _ _ _ _ _ _ R0 q Fq)) as At. unfold IVNgxCallerRun.At in At. rewrite Et in At. destruct At as (h & kh & (q4 & r4 & Hd & _) & _ & Cl & Sb & _). destruct (headed_in _ _ _ _ _ _ _ _ _ Hd) as (Hi & Ek).
  split; [exact (len_in _ _ _ _ _ Hi Ek Sb)|exact (rest_pos _ _ _ _ _ Sb Cl)].
Qed.
(** What was taken had been read. *)
Lemma reader_in i E o : Elog i E -> j_cur (i_j i) = Some o -> o_left o = true -> match c_ph (o_req o) with PLen c => LI c /\ (0 <= BSC.l_rest c)%Z | PEnd (EAcc W pos _) => (0 <= pos <= Z.of_nat (length W))%Z | _ => True end.
Proof.
  intros R Eo Lo. destruct (with_klog i E R) as (i' & E' & L & _ & _ & Cu). rewrite Eo in Cu. destruct Cu as (o' & Eo' & Er & El & _). rewrite <- Er in *. rewrite <- El in Lo. clear R Eo Er El o i E.
  destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ L) as (j & Rj & Sm). rewrite <- (sm_cur _ _ Sm) in Eo'. destruct (beg_form j o' Rj Eo' Lo) as (K & R0 & q & t & _ & Fq & St & Rl). pose proof (sr_ph _ _ _ Rl) as Pr.
  destruct (c_ph (o_req o')) as [| | | | |c| |e] eqn:Ep; try exact Logic.I.
  - destruct (c_ph t) as [| | | | |c'| |e'] eqn:Et; cbn [prel] in Pr; try contradiction Pr. destruct Pr as (j0 & (Ew & D1 & D2 & J & Ej) & P1 & P2 & P3 & _).
    destruct (len_there _ _ _ _ Fq St Et) as ((_ & L2) & Rr). split; [|rewrite <- P3; exact Rr]. unfold LI, BSC.lbuf in *. rewrite blen_skip in * by (rewrite ?Ew, ?blen_app; pose proof (blen_pos K); lia). rewrite Ew, blen_app. pose proof (blen_pos K). lia.
  - destruct e as [| | | | | | |W pos out|]; try exact Logic.I. destruct (c_ph t) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr. destruct et as [| | | | | | |W' pos' out'|]; try discriminate Pr. injection Pr as -> -> ->.
    destruct (accept_parts Q.conf_default V Call Disp PCall KR W' t _ _ _ ltac:(exists R0, q; split; [exact Fq|]; split; [exact St|]; exists []; rewrite Et, app_nil_r; reflexivity) Et) as (hd & bd & lat & z & E7 & _ & _ & Pp & Lp & _).
    apply (f_equal (@length Z)) in E7. rewrite !length_app in *. unfold PL.blen in *. rewrite ?length_app in *. lia.
Qed.
Theorem taken_arrived i E o : Elog i E -> j_cur (i_j i) = Some o -> o_left o = true -> by_length (o_req o) -> (0 <= stands (o_req o) <= Z.of_nat (length (got (c_ph (o_req o)))))%Z.
Proof.
  intros R Eo Lo By. pose proof (reader_in i E o R Eo Lo) as X. unfold by_length, stands in *. destruct (c_ph (o_req o)) as [| | | | |c| |[| | | | | | |W pos out|]]; try contradiction; cbn [got].
  - destruct X as ((D & P) & _). unfold BSC.lbuf in P. rewrite blen_skip in P by exact D. unfold PL.blen in *. lia.
  - exact X.
Qed.

(** ** The rest of the body, when it is there

    [finish]: if the connection has the octets that are still to come, there
    is a run on that takes them all.  It gives no response, writes nothing,
    and has the same events. *)
Lemma along r s s' : Star s s' -> in_body r s -> forall o nx out g wj ls t w E, Elog (I (J (Some o) nx out false g wj ls) t w) E -> o_req o = s ->
  exists d, got (c_ph s') = got (c_ph s) ++ d /\ Elog (I (J (Some (Obj (o_adr o) s' (o_hand o) (o_left o) (o_sent o) (o_rest o) (o_keep o) (o_beg o) (o_at o) (o_tb o))) nx out false (g ++ d) wj ls) t w) E.
Proof.
  induction 1 as [s|s s1 s2 X _ IH]; intros Ib o nx out g wj ls t w E R Es.
  - exists []. rewrite !app_nil_r. split; [reflexivity|]. rewrite <- Es. destruct o; exact R.
  - destruct (step_reads _ _ _ _ _ _ _ _ X) as (d & Gd & _). rewrite <- Es in X, Gd.
    assert (S1 : estep Q.conf_default V Call Disp PCall KR IR BR CR K0 (J (Some o) nx out false g wj ls) (J (Some (Obj (o_adr o) s1 (o_hand o) (o_left o) (o_sent o) (o_rest o) (o_keep o) (o_beg o) (o_at o) (o_tb o))) nx out false (g ++ d) wj ls)).
    { apply EBase, KBase, JReq; [exact X| |exact Gd]. intros h k Q0. destruct Ib as (_ & Ib). rewrite <- Es, Q0 in Ib. exact Ib. }
    pose proof (ELBase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ R S1 (eq_sym (app_nil_r _))) as R1. unfold head_of in R1. cbn [j_cur o_sent] in R1. rewrite andb_negb_l, !app_nil_r in R1.
    destruct (IH (in_body_step _ _ _ _ _ _ _ _ _ Ib ltac:(rewrite <- Es; exact X)) _ _ _ _ _ _ _ _ _ R1 eq_refl) as (d2 & G2 & R2). exists (d ++ d2). rewrite G2, Gd, Es, <- !app_assoc. split; [reflexivity|]. rewrite app_assoc. exact R2.
Qed.
Theorem finish i E o more : Elog i E -> j_cur (i_j i) = Some o -> j_over (i_j i) = false -> o_hand o = true -> o_left o = true -> by_length (o_req o) ->
  (stands (o_req o) + to_come (o_req o) <= Z.of_nat (length (got (c_ph (o_req o)) ++ more)))%Z -> (more = [] \/ exists c, c_ph (o_req o) = PLen c) ->
  exists i' l, Elog i' E /\ i_wire i' = i_wire i /\ i_test i' = i_test i /\ early (i_j i') = false /\ j_lives (i_j i') = j_lives (i_j i) ++ [l] /\ l_beg l = o_beg o /\ l_tb l = o_tb o /\ j_got (i_j i') = j_got (i_j i) ++ more /\
    j_over (i_j i') = false /\ exists o', j_cur (i_j i') = Some o' /\ o_left o' = false /\ o_sent o' = o_sent o /\ l_end l = o_req o'.
Proof.
  intros R Eo Ov Oh Ol By Av Nm. destruct i as [j t w]. destruct j as [cur nx out ov g wj ls]. cbn [i_j j_cur j_over j_lives j_got] in *. subst cur ov.
  assert (Ib : in_body (Q.rq_keep (c_rq (o_req o))) (o_req o)) by (split; [reflexivity|]; unfold by_length in By; destruct (c_ph (o_req o)); try destruct By; exact Logic.I).
  assert (X : exists s', Star (o_req o) s' /\ accepted s' /\ got (c_ph s') = got (c_ph (o_req o)) ++ more).
  { pose proof (reader_in _ _ _ R eq_refl Ol) as Li. unfold by_length, stands, to_come in *. destruct (o_req o) as [ph rq lh tr]. cbn [c_ph] in *. destruct ph as [| | | | |c| |[| | | | | | |W pos o0|]]; try contradiction; cbn [got] in *.
    - destruct Li as (Li & R0). destruct (body_out V Call Disp PCall KR c rq lh tr more Li R0 Av) as (o1 & S1). eexists. split; [exact S1|]. split; [do 3 eexists; reflexivity|reflexivity].
    - destruct Nm as [->|(c & Q)]; [|discriminate Q]. eexists. split; [constructor|]. split; [do 3 eexists; reflexivity|symmetry; apply app_nil_r]. }
  destruct X as (s' & S1 & Ac & Gs). destruct (along _ _ _ S1 Ib o _ _ _ _ _ _ _ _ R eq_refl) as (d & Gd & R1). rewrite Gs in Gd. apply app_inv_head in Gd. subst d.
  destruct (o_at o) as [s0|] eqn:Ea.
  2: { exfalso. destruct (with_klog _ _ R) as (i' & E' & L & _ & _ & o1 & Eo1 & _ & _ & Eh & _ & _ & Et). destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ L) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (_ & Iv).
       rewrite (sm_cur _ _ Sm), Eo1 in Iv. destruct (ob_hand _ _ _ _ _ _ _ _ _ _ _ _ Iv ltac:(congruence)) as (s0 & Q & _). congruence. }
  rewrite Oh, Ol in R1.
  pose proof (ELBase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] _ R1 (EBase _ _ _ _ _ _ _ _ _ _ _ _ (KBase _ _ _ _ _ _ _ _ _ _ _ _ (JBody _ _ _ _ _ _ _ _ _ (o_adr o) s' (o_sent o) (o_rest o) (o_keep o) (o_beg o) s0 (o_tb o) nx out (g ++ more) wj ls Ac))) (eq_sym (app_nil_r _))) as R2.
  unfold head_of in R2. cbn [j_cur o_sent] in R2. rewrite andb_negb_l, !app_nil_r in R2. do 2 eexists. split; [exact R2|]. cbn [i_wire i_test i_j j_lives j_got j_over j_cur l_beg l_tb l_end]. do 2 (split; [reflexivity|]). split; [reflexivity|]. split; [reflexivity|]. do 4 (split; [reflexivity|]). eexists. split; [reflexivity|]. auto.
Qed.

(** ** The second request, with a response ahead of its body

    [second_ip]: nginx's place on the connection.  With the texts [u1], [u2]
    in front, it has read [n] octets of [u2], and what is still to come of
    the body is the rest of [u2]. *)
Theorem second_ip i E l1 o u1 a1 c1 u2 a2 c2 rest z : Elog i E -> j_lives (i_j i) = [l1] -> j_cur (i_j i) = Some o -> o_hand o = true -> o_left o = true -> by_length (o_req o) -> Going (i_j i) ->
  ReqOctets strict u1 a1 c1 -> ReqOctets strict u2 a2 c2 -> NgxHF.Short (u1 ++ u2 ++ rest) -> enc (u1 ++ u2 ++ rest) = j_got (i_j i) ++ z ->
  exists n, ngx_ip (i_j i) = Some (length u1, length u1 + n) /\ 0 < n /\ (Z.of_nat n + to_come (o_req o) = Z.of_nat (length u2))%Z /\
    (Z.of_nat (length (j_got (i_j i))) = Z.of_nat (length u1 + n) + (Z.of_nat (length (got (c_ph (o_req o)))) - stands (o_req o)))%Z.
Proof.
  intros R El Eo Oh Lo By Go U1 U2 Sh Ew. destruct (with_klog i E R) as (i' & E' & L & Ls & Gt0 & Cu). rewrite Eo in Cu. destruct Cu as (o' & Eo' & Er' & Elf & Ehd & Ebg & Etb & _).
  destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ L) as (j & Rj & Sm). pose proof (same_len _ _ Sm) as Ln. rewrite Ls, El in Ln. destruct (j_lives j) as [|l [|? ?]] eqn:Lj; try discriminate Ln. clear Ln.
  assert (Eoj : j_cur j = Some o') by (rewrite (sm_cur _ _ Sm); exact Eo'). assert (Gj : j_got j = j_got (i_j i)) by (rewrite (sm_got _ _ Sm); exact Gt0). rewrite <- Gj in Ew |- *.
  pose proof (inv _ _ _ _ _ _ _ _ _ j Rj) as (Ch & Iv). rewrite Eoj, Lj in Iv. rewrite Lj in Ch. pose proof Iv as Iv0. destruct Iv as [Ro (d3 & G3 & T3) _ _ Op _]. specialize (Op ltac:(congruence)).
  apply (chain_snoc _ _ _ _ _ _ _ _ _ [] l) in Ch. destruct Ch as (_ & F1 & O1). apply (follows_snoc _ _ _ [] l) in Op. destruct Op as (x1 & Ha1 & B2 & Tb2).
  inversion F1 as [s0 w1 B1 E0 E1 E2|? ? ? ? ? ? ? Eq]; [|match type of Eq with ?a ++ _ = _ => destruct a; discriminate Eq end].
  inversion B1 as [i1 q1 w' Ii Iq Ea Eb Ec|]; subst w'. inversion B2 as [|? q2 Iq2 Ea' Eb' Ec'].
  pose proof O1 as [_ _ _ _ (d1 & G1 & Te1)]. rewrite <- Eb in G1. cbn [start_in c_ph got CL.c_w] in G1. rewrite <- Eb' in G3. cbn [start_in c_ph got CL.c_w] in G3. rewrite <- app_assoc in G1, G3.
  set (K := firstn (SH.hd_used (SE.kp_hand x1)) (SH.hd_before (SE.kp_hand x1))) in *. set (r := SH.hd_next (SE.kp_hand x1)) in *.
  assert (S1 : j_got j = (w1 ++ d1) ++ d3) by (apply (app_inv_head K0); rewrite T3, Tb2, Te1, <- E2, <- !app_assoc; reflexivity).
  pose proof Ew as Ew0. rewrite S1, <- !app_assoc in Ew. rewrite (app_assoc w1) in Ew.
  assert (Fr1 : Q.Fresh q1) by (apply init_fresh; rewrite <- (IRm i1 Ii); exact Iq).
  pose proof (carried on V Call Disp PCall KR CS ok_in (fun y H => proj1 H) (fun y H => proj2 H) _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eb) Fr1 O1 Ha1 Iq2 U1 Sh G1 Ew) as X1. fold r in X1. rewrite app_assoc in X1.
  assert (Sh2 : NgxHF.Short (u2 ++ rest)) by (clear - Sh; unfold NgxHF.Short in *; rewrite !length_app in *; set (T := (SpecChunked.MAXOFF - 9)%Z) in *; clearbody T; lia).
  assert (Fq : Q.Fresh q2) by (apply init_fresh; rewrite <- (proj2 (proj2 (proj1 (ha_call _ _ _ Ha1)))); exact Iq2).
  rewrite <- Eb' in Ro. destruct (entry_refines _ _ _ _ _ _ _ _ _ _ Fq Ro) as (t & Stt & Rl). rewrite Er' in *. destruct (Go o Eo Lo) as (_ & Ct).
  pose proof (srel_got _ _ _ Rl) as Gt. rewrite G3 in Gt. apply app_inv_head in Gt. pose proof (srel_scan _ _ _ Rl) as Sc.
  assert (Rn : CallerRun Q.conf_default V Call Disp PCall KR (enc (u2 ++ rest)) t) by (exists r, q2; split; [exact Fq|]; split; [exact Stt|]; exists z; rewrite <- Gt; exact X1).
  assert (Y : exists a, scan t = Some a /\ (a + to_come (o_req o) = Z.of_nat (length u2))%Z /\ stands (o_req o) = (PL.blen K + a)%Z /\ (0 <= a)%Z).
  { pose proof (sr_ph _ _ _ Rl) as Pr. unfold by_length, stands, to_come, Counted in *. unfold scan in Sc |- *. destruct (c_ph (o_req o)) as [| | | | |c| |e]; try contradiction.
    - destruct (c_ph t) as [| | | | |c'| |e'] eqn:Et; cbn [prel] in Pr; try contradiction Pr. cbn [option_map] in Sc. injection Sc as Sc. destruct Pr as (j0 & (Ew1 & D1 & D2 & Jj & Ej) & P1 & P2 & P3 & _). eexists. split; [reflexivity|].
      destruct (len_there _ _ _ _ Fq Stt Et) as (Li & R0). cbn [got] in Gt. pose proof Li as (La & Lb).
      set (n := Z.to_nat (BSC.l_d c' + BSC.l_p c' + BSC.l_rest c' - Z.of_nat (length (u2 ++ rest)))). destruct t as [pt rt lt tt]. cbn [c_ph] in Et. subst pt.
      assert (Lz : (Z.of_nat (length (u2 ++ rest)) = PL.blen (BSC.l_w c' ++ z))%Z) by (rewrite <- Gt, <- X1; unfold PL.blen, ReqLineStep.zs; rewrite length_map; reflexivity).
      destruct (body_out V Call Disp PCall KR c' rt lt tt (z ++ enc (repeat x00 n)) Li R0) as (o1 & Sx).
      { rewrite app_assoc, blen_app, <- Lz. unfold PL.blen, ReqLineStep.zs. rewrite length_map, repeat_length. lia. }
      assert (Rx : CallerRun Q.conf_default V Call Disp PCall KR (enc (u2 ++ (rest ++ repeat x00 n))) (St (PEnd (EAcc (BSC.l_w c' ++ z ++ enc (repeat x00 n)) (BSC.l_d c' + BSC.l_p c' + BSC.l_rest c') o1)) rt lt tt)).
      { exists r, q2. split; [exact Fq|]. split; [exact (cstar_trans _ _ _ _ _ _ _ _ _ Stt Sx)|]. exists []. cbn [c_ph got]. rewrite app_nil_r, app_assoc, <- Gt, (app_assoc _ z), <- X1. unfold ReqLineStep.zs. rewrite <- map_app. reflexivity. }
      assert (Sh' : NgxHF.Short (u2 ++ (rest ++ repeat x00 n))).
      { clear - Sh2 Ct P1 P3 Ej D1 D2 Jj R0. unfold NgxHF.Short in *. rewrite app_assoc, length_app, repeat_length. subst n. pose proof (blen_pos K). set (T := (SpecChunked.MAXOFF - 9)%Z) in *. clearbody T. lia. }
      pose proof (whole_in on V Call Disp PCall KR CS u2 a2 c2 _ _ _ _ _ U2 Sh' Rx eq_refl) as (Eu & _). split; [rewrite <- P3; lia|]. split; [lia|]. unfold LI in *. lia.
    - destruct e as [| | | | | | |W pos o1|]; try contradiction. destruct (c_ph t) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr. destruct et as [| | | | | | |W' pos' o1'|]; try discriminate Pr. injection Pr as -> -> ->. eexists. split; [reflexivity|].
      pose proof (whole_in on V Call Disp PCall KR CS u2 a2 c2 _ _ _ _ _ U2 Sh2 Rn Et) as (Eu & _). lia. }
  destruct Y as (a & Ea1 & Sm1 & Ss & A0). rewrite Ea1 in Sc. cbn [option_map] in Sc.
  assert (Tk : taken o = Z.to_nat a) by (unfold taken; rewrite <- Ebg, <- Eb', start_scan, Sc; f_equal; lia).
  assert (Gn : given o = length (r ++ d3)) by (unfold given; rewrite <- Ebg, <- Eb', start_scan, G3, length_app; unfold PL.blen; lia).
  assert (Lg : length (j_got j) = length u1 + given o).
  { apply (f_equal (@length _)) in Ew0. apply (f_equal (@length _)) in X1. unfold ReqLineStep.zs in Ew0, X1. rewrite length_map in Ew0, X1. rewrite !length_app in Ew0, X1. rewrite Gn, length_app. lia. }
  assert (Pos : taken o <> 0%nat).
  { rewrite Tk. assert (T : In CaPrh (c_tr t)).
    { assert (Tb : forall lh (tr : list call), tr = before lh ++ [CaPrh; CaClose] -> In CaPrh tr) by (intros lh tr ->; apply in_or_app; right; left; reflexivity).
      pose proof (at_star Q.conf_default V Call Disp PCall KR _ _ Stt (at_start _ _ _ _ _ _ r q2 Fq)) as I0.
      assert (Rt : CallerRun Q.conf_default V Call Disp PCall KR (got (c_ph t)) t) by (exists r, q2; split; [exact Fq|]; split; [exact Stt|]; exists []; symmetry; apply app_nil_r).
      pose proof (proj2 (caller_order _ _ _ _ _ _ _ t Rt)) as Od. destruct Rl as [P _ _ _]. unfold scan in Ea1. unfold by_length in By. destruct t as [pt q0 lh tr]. unfold IVNgxCallerRun.At in I0. cbn [c_ph c_rq c_ls c_tr] in *.
      destruct (c_ph (o_req o)) as [| | | | | | |e], pt as [| | | | | | |e']; cbn [prel] in P; try contradiction.
      - destruct I0 as (h & kh & _ & _ & _ & _ & Et). exact (Tb _ _ Et).
      - destruct e'; try discriminate Ea1. exact (Tb _ _ Od). }
    assert (0 < a)%Z by (refine (head_pos _ _ _ _ _ _ _ _ Stt (at_start _ _ _ _ _ _ r q2 Fq) _ T a Ea1); intros []). lia. }
  exists (Z.to_nat a). split; [|split; [lia|split; [lia|]]].
  - unfold ngx_ip. rewrite Eo, Lo. destruct (Nat.eqb_spec (taken o) 0) as [Q0|_]; [contradiction|]. rewrite <- Gj, Tk. replace (length (j_got j) - given o) with (length u1) by lia. reflexivity.
  - rewrite Lg, Gn, G3, Ss, !length_app. unfold PL.blen. lia.
Qed.
End OF.
