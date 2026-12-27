(** * IV781 to IV790, IV792: where the next request begins

    For the runs of [NgxLateRun.klog], in which a body may come later than
    the header section.  With [R0] in the buffer when a request begins,
    [D] read for it, and [R1] in the buffer when the next one begins:

      [R0 ++ D = M ++ R1],

    where [M] is the octets up to the place at which the caller ends the
    request ([exchange]), and that is the text of the request ([exchange_text],
    under the premises of [NgxHF]).  So

    - the end of the body is the end of the request, and the next request
      begins there;
    - no octet of the body is in what the next request gets, and none of the
      octets behind it is missing;
    - how the body was cut into reads, and at which of the two places they
      were read, is not seen in [R1] ([same_next]).

    [late_ip], [late_begun]: [NgxPartial.ngx_ip_in] and
    [NgxPartial.handed_begun] for these runs (IV792).  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim NgxPartial NgxLateRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** Request number [n] of the connection begins in [s], when [tb] was all
    that the connection had given. *)
Definition begun (j : jst) (n : nat) (s : cst) (tb : list Z) : Prop :=
  (exists l, nth_error (j_lives j) n = Some l /\ l_beg l = s /\ l_tb l = tb) \/
  (n = length (j_lives j) /\ exists o, j_cur j = Some o /\ o_left o = true /\ o_beg o = s /\ o_tb o = tb).
Lemma same_begun j j' n s tb : Same j j' -> begun j n s tb -> begun j' n s tb.
Proof.
  intros S [(l & E & Eb & Et)|(-> & o & E & X)].
  - left. pose proof (two_at _ _ _ (sm_lives _ _ S) n) as T. rewrite E in T. destruct (nth_error (j_lives j') n) as [l'|]; [|destruct T]. destruct T as (T1 & _ & T3 & _). exists l'. split; [reflexivity|]. split; congruence.
  - right. rewrite (same_len _ _ S). split; [reflexivity|]. exists o. rewrite (sm_cur _ _ S). auto.
Qed.

Lemma skip_past {T : Type} (a l : list T) n : skipn (length a + n) (a ++ l) = skipn n l.
Proof. induction a as [|x a IH]; [reflexivity|exact IH]. Qed.

Section Next.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation Klog := (klog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KR).
Local Abbreviation Chain := (Chain Q.conf_default V Call Disp PCall KR IR ok_in K0).
Local Abbreviation Follows := (Follows IR ok_in K0).
Local Abbreviation LifeOk := (LifeOk Q.conf_default V Call Disp PCall KR).

Lemma run_beside i E : Klog i E -> exists j', jrun Q.conf_default V Call Disp PCall KR IR ok_in K0 j' /\ Same (i_j i) j'.
Proof.
  intros R. destruct (brought _ _ _ _ _ _ IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (j' & L & S). exists j'. split; [exact (projects _ _ _ _ _ _ _ _ _ _ _ _ L)|exact S].
Qed.
Lemma chain_nth ls : Chain ls -> forall n l, nth_error ls n = Some l -> LifeOk l /\ Follows (firstn n ls) (l_beg l) (l_tb l).
Proof.
  induction 1 as [|ls l Ch IH F O]; intros n m E; [destruct n; discriminate E|]. destruct (Nat.lt_ge_cases n (length ls)) as [L|L].
  - rewrite nth_error_app1 in E by exact L. rewrite firstn_app. replace (n - length ls) with 0 by lia. rewrite firstn_O, app_nil_r. exact (IH n m E).
  - rewrite nth_error_app2 in E by exact L. destruct (n - length ls) as [|k] eqn:Ek; [|destruct k; discriminate E]. injection E as <-. assert (n = length ls) as -> by lia. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. auto.
Qed.
Lemma begins_form nx s d : Begins IR K0 nx s d -> match nx with Some x => ok_in x | None => True end -> exists K r q, s = start_in K r q /\ Q.Fresh q.
Proof.
  intros B O. destruct B as [i q w Hi Iq|x q Iq]; do 3 eexists; (split; [reflexivity|]); apply init_fresh; [rewrite <- (IRm i Hi); exact Iq|]. rewrite <- (proj2 (proj2 (proj1 O))). exact Iq.
Qed.

(** IV781, IV784 to IV787 *)
Theorem exchange i E n l s tb : Klog i E -> nth_error (j_lives (i_j i)) n = Some l -> begun (i_j i) (S n) s tb ->
  exists K R0 q D M K' R1 q' out t,
    l_beg l = start_in K R0 q /\ Q.Fresh q /\                                     (* the request begins on R0, behind K *)
    l_te l = l_tb l ++ D /\ tb = l_te l /\                                        (* D is read for it, and no more before the next one *)
    c_ph (l_end l) = PEnd (EAcc (K ++ R0 ++ D) (PL.blen (K ++ M)) out) /\         (* it ends behind M *)
    s = start_in K' R1 q' /\ Q.Fresh q' /\                                        (* the next one begins on R1 *)
    R0 ++ D = M ++ R1 /\
    Star (start R0 q) t /\ c_ph t = PEnd (EAcc (R0 ++ D) (PL.blen M) out).        (* the same on the request's own octets *)
Proof.
  intros R El0 Bn. destruct (run_beside i E R) as (j & Rj & Sm). pose proof (two_at _ _ _ (sm_lives _ _ Sm) n) as T. rewrite El0 in T. destruct (nth_error (j_lives j) n) as [l1|] eqn:El; [|destruct T]. destruct T as (T1 & T2 & T3 & T4).
  rewrite <- T1, <- T2, <- T3, <- T4. clear T1 T2 T3 T4 El0 l. rename l1 into l. apply (same_begun _ _ _ _ _ Sm) in Bn. clear Sm R. pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (Ch & Iv).
  destruct (chain_nth _ Ch n l El) as (O & Fl).
  assert (F : exists x, Handed ok_in l x /\ Begins IR K0 (Some x) s [] /\ tb = l_te l).
  { assert (Fs : Follows (firstn (S n) (j_lives j)) s tb).
    { destruct Bn as [(l' & E' & <- & <-)|(En & o & Eo & Lo & <- & <-)]; [exact (proj2 (chain_nth _ Ch _ _ E'))|]. rewrite Eo in Iv. rewrite En, firstn_all. exact (ob_open _ _ _ _ _ _ _ _ _ _ _ _ Iv Lo). }
    assert (Es : firstn (S n) (j_lives j) = firstn n (j_lives j) ++ [l]).
    { clear - El. revert El. generalize (j_lives j) as m. induction n as [|n IH]; intros [|a m] E; try discriminate E; [injection E as ->; reflexivity|]. cbn [nth_error] in E. cbn [firstn app]. f_equal. exact (IH m E). }
    rewrite Es in Fs. exact (follows_snoc _ _ _ _ _ _ _ Fs). }
  destruct F as (x & [Hb He Hs Hk] & Bs & Etb).
  assert (Fb : exists K R0 q, l_beg l = start_in K R0 q /\ Q.Fresh q).
  { inversion Fl as [s0 d B|ls l0 y s0 d Ha B]; subst; [exact (begins_form _ _ _ B Logic.I)|exact (begins_form _ _ _ B (ha_call _ _ _ Ha))]. }
  destruct Fb as (K & R0 & q & Eb & Fq). destruct O as [O1 (h & k & Ph) O2 (W & pos & out & Oa) (D & G & Te)].
  inversion Bs as [|x0 q' Iq E1 E2 E3]; subst x0. clear Bs. pose proof (init_fresh _ ltac:(rewrite <- (proj2 (proj2 (proj1 Hb))); exact Iq)) as Fq'.
  rewrite Eb in O1. pose proof (cstar_trans _ _ _ _ _ _ _ _ _ O1 O2) as Rn. destruct (entry_refines K _ _ _ _ _ _ _ _ _ Fq Rn) as (t & St & Rl). pose proof (sr_ph _ _ _ Rl) as Pr. rewrite Oa in Pr.
  assert (EW : W = K ++ R0 ++ D) by (rewrite Eb, Oa in G; cbn in G; rewrite <- app_assoc in G; exact G).
  destruct (c_ph t) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr. destruct et as [| | | | | | |W' pos' out'|]; try discriminate Pr. injection Pr as E4 E5 E6. rewrite EW in E4. apply app_inv_head in E4. subst W' out'.
  destruct (accept_parts Q.conf_default V Call Disp PCall KR (R0 ++ D) t _ _ _ ltac:(exists R0, q; split; [exact Fq|]; split; [exact St|]; exists []; rewrite Et, app_nil_r; reflexivity) Et) as (hd & bd & lat & z & E7 & _ & _ & Pp & Lp & _).
  assert (Bp : (0 <= pos' <= PL.blen (R0 ++ D))%Z) by (apply (f_equal (@length Z)) in E7; rewrite !length_app in E7; unfold PL.blen in *; rewrite !length_app in *; lia).
  pose proof He as (h1 & k1 & Ph1 & Xr & Nc & Cl). rewrite Ph in Ph1. injection Ph1 as <- <-.
  assert (Bk : (0 <= k + 1 <= PL.blen (HSC.hbuf h))%Z). { destruct (exit_nums ok_in (fun y H => proj2 H) _ _ _ _ Hb Xr Cl). split; lia. }
  destruct (body_end _ _ _ _ _ _ _ _ h k Ph O2 (ex_intro _ W (ex_intro _ pos (ex_intro _ out Oa))) Nc (SJ.xr_d _ _ _ _ Xr) Bk) as (W2 & r2 & _ & Es & _). rewrite Es in Oa. cbn [c_ph] in Oa. injection Oa as -> Epos _.
  destruct (exit_ends ok_in (fun y H => proj1 H) (fun y H => proj2 H) (l_at l) h k x Hb Xr Cl) as (En & _). rewrite Ph in Hs. rewrite Es in Hs. cbn [c_ph got] in Hs. rewrite <- Hs in En.
  assert (Er : skipn (Z.to_nat pos') (R0 ++ D) = SH.hd_next (SE.kp_hand x)).
  { rewrite <- En. replace (HSC.h_d h + (k + 1) + Z.max 0 (Q.rq_cl (c_rq (l_at l))))%Z with (PL.blen K + pos')%Z by lia. rewrite EW. unfold PL.blen. replace (Z.to_nat (Z.of_nat (length K) + pos')) with (length K + Z.to_nat pos') by lia. symmetry. apply skip_past. }
  assert (Lm : PL.blen (firstn (Z.to_nat pos') (R0 ++ D)) = pos') by (unfold PL.blen in *; rewrite length_firstn; lia).
  exists K, R0, q, D, (firstn (Z.to_nat pos') (R0 ++ D)). do 3 eexists. exists out, t. split; [exact Eb|]. split; [exact Fq|]. split; [exact Te|]. split; [exact Etb|]. split; [rewrite Es; cbn [c_ph]; rewrite EW; f_equal; f_equal; [rewrite blen_app, Lm; lia|]|].
  2: { split; [reflexivity|]. split; [exact Fq'|]. split; [rewrite <- Er; symmetry; apply firstn_skipn|]. split; [exact St|]. rewrite Lm. exact Et. }
  rewrite Es in Rl. pose proof (sr_ph _ _ _ Rl) as Pr. cbn [c_ph] in Pr. rewrite Et in Pr. cbn [prel] in Pr. injection Pr as _ _ Eo. rewrite EW in Eo. exact Eo.
Qed.

(** The octets up to the end of a request are its text (IV784). *)
Theorem exchange_text i E n l s tb K R0 q u a cl y z : Klog i E -> nth_error (j_lives (i_j i)) n = Some l -> begun (i_j i) (S n) s tb -> l_beg l = start_in K R0 q ->
  ReqOctets strict u a cl -> NgxHF.Short (u ++ y) ->
  (forall D, l_te l = l_tb l ++ D -> enc (u ++ y) = (R0 ++ D) ++ z) ->            (* the connection has u from here on *)
  exists D K' R1 q', l_te l = l_tb l ++ D /\ tb = l_te l /\ s = start_in K' R1 q' /\ Q.Fresh q' /\ R0 ++ D = enc u ++ R1 /\ enc y = R1 ++ z.
Proof.
  intros R El Bn Eb U Sh Ew. destruct (exchange i E n l s tb R El Bn) as (K1 & R0' & q1 & D & M & K' & R1 & q' & out & t & E1 & Fq & Te & Etb & _ & Es & Fq' & X & St & Et).
  rewrite Eb in E1. unfold start_in in E1. injection E1 as E1 E2 _ E3. assert (K1 = K /\ R0' = R0) as (-> & ->).
  { assert (Ln : length K1 = length K) by (unfold PL.blen in *; lia). pose proof (f_equal (firstn (length K)) E1) as Y. pose proof (f_equal (skipn (length K)) E1) as Y'. rewrite <- Ln in Y at 2. rewrite <- Ln in Y' at 2.
    rewrite !firstn_app, !firstn_all, !Nat.sub_diag, !firstn_O, !app_nil_r in Y. rewrite !skipn_app, !skipn_all, !Nat.sub_diag in Y'. cbn [app skipn] in Y'. auto. }
  specialize (Ew D Te). assert (Rn : CallerRun Q.conf_default V Call Disp PCall KR (enc (u ++ y)) t) by (exists R0, q1; split; [exact Fq|]; split; [exact St|]; exists z; rewrite Et; exact Ew).
  destruct (whole_in on V Call Disp PCall KR CS u a cl y t _ _ _ U Sh Rn Et) as (Lu & _).
  assert (Mu : M = enc u /\ enc y = R1 ++ z).
  { rewrite X, <- app_assoc in Ew. unfold ReqLineStep.zs in Ew |- *. rewrite map_app in Ew.
    match type of Ew with ?p ++ ?q0 = ?m ++ ?w => assert (Ln : length p = length m) by (rewrite length_map; unfold PL.blen in Lu; lia); pose proof (f_equal (firstn (length p)) Ew) as Y; pose proof (f_equal (skipn (length p)) Ew) as Y'; rewrite Ln in Y at 2; rewrite Ln in Y' at 2 end.
    rewrite !firstn_app, !firstn_all, !Nat.sub_diag, !firstn_O, !app_nil_r in Y. rewrite !skipn_app, !skipn_all, !Nat.sub_diag in Y'. cbn [app skipn] in Y'. auto. }
  destruct Mu as (-> & Ey). exists D, K', R1, q'. auto 10.
Qed.

(** IV788: two connections, with any cuts: a request that begins on the same
    octets, and for which as much had been read when it ended, leaves the
    same to the next one. *)
Theorem same_next i1 E1 n1 l1 s1 tb1 i2 E2 n2 l2 s2 tb2 K K2 R0 S0 q q2 D D2 u a cl y y2 z z2 :
  Klog i1 E1 -> nth_error (j_lives (i_j i1)) n1 = Some l1 -> begun (i_j i1) (S n1) s1 tb1 -> l_beg l1 = start_in K R0 q -> l_te l1 = l_tb l1 ++ D ->
  Klog i2 E2 -> nth_error (j_lives (i_j i2)) n2 = Some l2 -> begun (i_j i2) (S n2) s2 tb2 -> l_beg l2 = start_in K2 S0 q2 -> l_te l2 = l_tb l2 ++ D2 ->
  ReqOctets strict u a cl -> NgxHF.Short (u ++ y) -> NgxHF.Short (u ++ y2) -> enc (u ++ y) = (R0 ++ D) ++ z -> enc (u ++ y2) = (S0 ++ D2) ++ z2 -> R0 ++ D = S0 ++ D2 ->
  exists K1' K2' R1 q1' q2', s1 = start_in K1' R1 q1' /\ s2 = start_in K2' R1 q2' /\ Q.Fresh q1' /\ Q.Fresh q2'.
Proof.
  intros A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 U Sh1 Sh2 W1 W2 Eq.
  destruct (exchange_text i1 E1 n1 l1 s1 tb1 K R0 q u a cl y z A1 A2 A3 A4 U Sh1) as (D' & K1' & R1 & q1' & G1 & _ & -> & F1 & X1 & _). { intros D0 G. rewrite A5 in G. apply app_inv_head in G. subst D0. exact W1. }
  destruct (exchange_text i2 E2 n2 l2 s2 tb2 K2 S0 q2 u a cl y2 z2 B1 B2 B3 B4 U Sh2) as (D2' & K2' & R2 & q2' & G2 & _ & -> & F2 & X2 & _). { intros D0 G. rewrite B5 in G. apply app_inv_head in G. subst D0. exact W2. }
  rewrite A5 in G1. apply app_inv_head in G1. subst D'. rewrite B5 in G2. apply app_inv_head in G2. subst D2'. rewrite X1, X2 in Eq. apply app_inv_head in Eq. subst R2. exists K1', K2', R1, q1', q2'. auto.
Qed.

(** ** IV792: the third request, read in part *)
Lemma same_ip j j' : Same j j' -> ngx_ip j' = ngx_ip j /\ (Going j -> Going j').
Proof. intros S. unfold ngx_ip, Going. rewrite (sm_cur _ _ S), (sm_got _ _ S). auto. Qed.
Lemma two_lives j j' l1 l2 : Same j j' -> j_lives j = [l1; l2] -> exists l1' l2', j_lives j' = [l1'; l2'].
Proof. intros S E. pose proof (same_len _ _ S) as L. rewrite E in L. destruct (j_lives j') as [|a [|b [|c m]]]; try discriminate L. eauto. Qed.
Theorem late_ip i E l1 l2 u1 a1 c1 u2 a2 c2 us z : Klog i E -> j_lives (i_j i) = [l1; l2] -> Going (i_j i) ->
  ReqOctets strict u1 a1 c1 -> ReqOctets strict u2 a2 c2 -> Forall (fun u => exists a c, ReqOctets strict u a c) us -> NgxHF.Short (u1 ++ u2 ++ concat us) -> enc (u1 ++ u2 ++ concat us) = j_got (i_j i) ++ z ->
  forall sp, ngx_ip (i_j i) = Some sp -> exists u, nth_error us 0 = Some u /\
    fst sp = length u1 + length u2 /\ fst sp < snd sp /\ snd sp <= fst sp + length u /\ snd sp <= length (j_got (i_j i)).
Proof.
  intros R L2 Go U1 U2 Us Sh Ew sp Ip. destruct (run_beside i E R) as (j & Rj & Sm). destruct (same_ip _ _ Sm) as (Ei & Gi). destruct (two_lives _ _ _ _ Sm L2) as (l1' & l2' & L2'). rewrite <- (sm_got _ _ Sm) in *. rewrite <- Ei in Ip.
  destruct (ngx_ip_in on V Call Disp PCall KR CS IR ok_in K0 IRm (fun y H => proj1 H) (fun y H => proj2 H) j l1' l2' _ _ _ _ _ _ us z Rj L2' (Gi Go) U1 U2 Us Sh Ew sp Ip) as (u & P1 & P2 & P3 & P4 & P5 & _). exists u. auto 6.
Qed.
Theorem late_begun i E l1 l2 o u1 a1 c1 u2 a2 c2 rest z : Klog i E -> j_lives (i_j i) = [l1; l2] -> Going (i_j i) ->
  ReqOctets strict u1 a1 c1 -> ReqOctets strict u2 a2 c2 -> NgxHF.Short (u1 ++ u2 ++ rest) -> enc (u1 ++ u2 ++ rest) = j_got (i_j i) ++ z ->
  j_cur (i_j i) = Some o -> o_left o = true -> o_hand o = true -> ngx_ip (i_j i) <> None.
Proof.
  intros R L2 Go U1 U2 Sh Ew Eo Lo Ho. destruct (run_beside i E R) as (j & Rj & Sm). destruct (same_ip _ _ Sm) as (Ei & Gi). destruct (two_lives _ _ _ _ Sm L2) as (l1' & l2' & L2'). rewrite <- (sm_got _ _ Sm) in Ew. rewrite <- (sm_cur _ _ Sm) in Eo. rewrite <- Ei.
  exact (handed_begun on V Call Disp PCall KR CS IR ok_in K0 IRm (fun y H => proj1 H) (fun y H => proj2 H) j l1' l2' o _ _ _ _ _ _ rest z Rj L2' (Gi Go) U1 U2 Sh Ew Eo Lo Ho).
Qed.
End Next.
