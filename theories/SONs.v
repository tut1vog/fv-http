(** * SD-II-O, round 3 (file SONs): the client's consumed octets without [Steady]

    [HFMulti.steady_xinv] (the octets the client consumed are the texts of
    the groups it has finished, then the interim responses it has read of
    the next) is proved on [Steady] runs.  Its client step uses [Steady]
    only through a bound it then does not use, and both steps use the
    reading invariant [HFMulti.MInv] only through its read part, [Ahead].
    HS's invariant [HSIdle.MInvC] (on runs without drift, [HSIdle
    .jrund_minvc]) has the same parts with [Ahead] widened to
    [AheadC chain_laterX] or [Crossing0].  The steps below are those of
    [HFMulti] on [MInvC]: a read step cannot be in [Crossing0] (no request
    is waiting there), and the one step that can, the client dropping
    octets no request owns, drops nothing under [HSIdle.Keeps]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole H1Ser RSer Server HFContext HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex
  HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HSIdle SORead SOResp.
Import ListNotations.

Lemma aheadc_le Ch k s T : AheadC Ch k s T -> c_owner k <= vdone s.
Proof. intros [(J & _)|(J & _)]; lia. Qed.

(** [HFMulti.XInv] and one more clause: with no request registered at the
    owner's place (the client sent nothing more: [Crossing0] can hold), the
    client has consumed nothing of that place's group. *)
Definition XInvN (k : cconn) (s : sconn) : Prop :=
  reads k -> exists V0 pre, c_all k = V0 ++ pre ++ c_in k /\ GTexts (firstn (c_owner k) (c_sent k)) (firstn (c_owner k) (vgroups s)) V0 /\
    (nth_error (vgroups s) (c_owner k) = None -> pre = []) /\ (nth_error (c_sent k) (c_owner k) = None -> pre = []) /\
    (forall ws q, nth_error (vgroups s) (c_owner k) = Some ws -> nth_error (c_sent k) (c_owner k) = Some q ->
       IText (req_method q) (firstn (length (got_of (c_owner k) (c_got k))) ws) pre).

Lemma xinvn_xinv k s : XInvN k s -> XInv k s.
Proof. intros X Rd. destruct (X Rd) as (V0 & pre & E & Gt & Z & _ & I). exists V0, pre. auto. Qed.

Lemma xinvn_fresh : XInvN cfresh sfresh.
Proof. intros _. exists [], []. split; [reflexivity|]. split; [constructor|]. split; [auto|]. split; [auto|]. intros ws q W. discriminate W. Qed.

Lemma sstep_vextC c d k s s' : JRun c d jfresh (k, s) -> SStep d s s' -> MInvC k s -> VExt s s' (c_owner k).
Proof.
  intros R H (_ & _ & Ob & _). destruct (conn_ends _ _ _ _ R) as (_ & R2 & _). pose proof (said_done _ _ R2) as Ls.
  destruct H as [y E G0|e E Ne|a m z b O R0 En|m z O R0|a ws w kk cl O L N Rp T0 Cc Cd To Sa Pf|a ws w O L N Ls' Rp Sa Sw Pf|q r t k0 cl O L Mq Dq Pf Ro T0 Ir Cc Cl|v u L O|G0|G0];
    try (left; reflexivity).
  - destruct (pre_final (s_pre s)) eqn:Pr.
    + left. destruct (Pf eq_refl) as [-> _]. unfold vgroups. cbn [s_said s_pre]. destruct (s_pre s) as [|e l]; [discriminate Pr|]. rewrite !app_nil_r. reflexivity.
    + rewrite (vdone_open _ Pr) in Ob. right. unfold vgroups. cbn [s_said s_pre]. destruct (s_pre s) as [|e l].
      * left. exists ws. rewrite !app_nil_r. split; [reflexivity|lia].
      * right. exists (s_said s), (map fst (e :: l)), ws. rewrite app_nil_r. split; [reflexivity|split; [reflexivity|lia]].
  - rewrite (vdone_open _ Pf) in Ob. right. unfold vgroups. cbn [s_said s_pre]. destruct (s_pre s) as [|e l].
    + left. exists ws. rewrite !app_nil_r. split; [reflexivity|lia].
    + right. exists (s_said s), (map fst (e :: l)), ws. rewrite app_nil_r. split; [reflexivity|split; [reflexivity|lia]].
  - rewrite (vdone_open _ Pf) in Ob. right. unfold vgroups. cbn [s_said s_pre]. destruct (s_pre s) as [|e l].
    + left. exists [r]. rewrite !app_nil_r. split; [reflexivity|lia].
    + right. exists (s_said s), (map fst (e :: l)), [r]. cbn [app map]. rewrite map_app. split; [reflexivity|split; [reflexivity|lia]].
Qed.

Lemma read_caseC (Ch : ChainP) c k s T bb q r' x' ck : nth_error (c_sent k) (c_owner k) = Some q -> c_owner k < vdone s ->
  ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r' x' ck) -> T = c_in k ++ bb -> AheadC Ch k s T ->
  exists ws r t, nth_error (vgroups s) (c_owner k) = Some ws /\ ws = firstn (length (got_of (c_owner k) (c_got k))) ws ++ r :: t /\ SentAs r r' /\
    (is_final q r' = true -> t = []) /\ (is_final q r' = false -> says_close (rsp_fields r') = false) /\
    (is_final q r' = false -> exists u w' gs dd kk, c_in k = u ++ x' /\ T = u ++ w' ++ concat gs ++ pre_text (vopen s) /\ t <> [] /\ Wrote (req_method q) (offers_upgrade q) t w' dd kk /\
       (dd = true -> gs = [] /\ wleft s <> WOpen) /\ Ch (c_sent k) (vgroups s) (s_log s) (wleft s) (S (c_owner k)) (vdone s) gs /\
       exists k0, RspOctets rstrict (req_method q) u r k0 /\ interim (rsp_status r) = true /\ says_close (rsp_fields r) = false) /\
    (is_final q r' = true -> ck = CKeep -> exists u gs, c_in k = u ++ x' /\ T = u ++ concat gs ++ pre_text (vopen s) /\ Ch (c_sent k) (vgroups s) (s_log s) (wleft s) (S (c_owner k)) (vdone s) gs /\
       exists k0, RspOctets rstrict (req_method q) u r k0 /\ interim (rsp_status r) = false /\ (rsp_status r = 101 -> offers_upgrade q = true)).
Proof.
  intros Q Lo Hr ET A. destruct A as [(J & _)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & W & Eq & Nr & Wr & D & L & ET0)]; [lia|].
  rewrite Q in Q1. injection Q1 as <-. rewrite ET0 in ET.
  inversion Wr as [r u k0 U I0 J0|r u C|r u k0 ws' w' dd' kk' U I0 NC W']; subst.
  - destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U ET Hr) as (V & Z & u' & Ec).
    assert (Eu : u' = w) by (rewrite Ec, Z, <- (app_assoc u') in ET; symmetry; exact (app_inv_tail _ _ _ ET)). subst u'.
    assert (F : is_final q r' = true) by (rewrite <- (is_final_sim q _ _ V); exact (final_interim q r I0 J0)).
    exists ws, r, []. split; [exact W|]. split; [exact Eq|]. split; [exact (sim_sent _ _ V)|]. split; [auto|]. split; [congruence|]. split; [congruence|].
    intros _ _. exists w, gs. split; [exact Ec|]. split; [reflexivity|]. split; [exact L|]. exists kk. auto.
  - destruct (D eq_refl) as [-> Wl]. destruct (wleft_closed _ Wl) as [Eo _]. rewrite Eo in ET. cbn in ET. rewrite app_nil_r in ET. rewrite ET in C.
    destruct (cut_read _ _ _ _ _ _ _ _ _ C Hr) as (V & _ & ->).
    exists ws, r, []. split; [exact W|]. split; [exact Eq|]. split; [exact V|]. destruct (byclose_final _ _ _ C) as [I1 N1].
    assert (F : is_final q r' = true) by (rewrite <- (is_final_sent q _ _ V); exact (final_interim q r I1 (fun X => False_ind _ (N1 X)))).
    split; [auto|]. split; [congruence|]. split; [congruence|]. discriminate.
  - rewrite <- app_assoc in ET. destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U ET Hr) as (V & Z & u' & Ec).
    assert (Eu : u' = u) by (rewrite Ec, Z, <- (app_assoc u') in ET; symmetry; exact (app_inv_tail _ _ _ ET)). subst u'.
    assert (F : is_final q r' = false) by (rewrite <- (is_final_sim q _ _ V); exact (interim_not_final q r I0)).
    exists ws, r, ws'. split; [exact W|]. split; [exact Eq|]. split; [exact (sim_sent _ _ V)|]. split; [congruence|].
    split; [intros _; rewrite <- (says_close_sim _ _ (proj1 (proj2 (proj2 (proj2 V))))); exact NC|]. split; [|congruence].
    intros _. exists u, w', gs, dd, kk. rewrite <- !app_assoc. split; [exact Ec|]. split; [reflexivity|]. split; [exact (wrote_some _ _ _ _ _ _ W')|].
    split; [exact W'|]. split; [exact D|]. split; [exact L|]. exists k0. auto.
Qed.

Lemma server_xstepC c d k s s' : JRun c d jfresh (k, s) -> SStep d s s' -> MInvC k s -> XInvN k s -> XInvN k s'.
Proof.
  intros R H M X Rd. pose proof (sstep_vextC _ _ _ _ _ R H M) as Vx. destruct M as (G & _). unfold GotInv in G. destruct (X Rd) as (V0 & pre & E & Gt & Z & Nn & I).
  exists V0, pre. split; [exact E|].
  destruct Vx as [Eg|[(ws & Eg & Lo)|(l & ws & ws' & Eg1 & Eg2 & Lo)]].
  - rewrite Eg. auto.
  - rewrite Eg. split; [rewrite firstn_app_le by exact Lo; exact Gt|]. split.
    + intros N. apply Z. apply nth_error_None. apply nth_error_None in N. rewrite length_app in N. lia.
    + split; [exact Nn|]. intros ws0 q W Q. destruct (Nat.lt_ge_cases (c_owner k) (length (vgroups s))) as [Lt|Ge].
      * rewrite nth_error_app1 in W by exact Lt. exact (I _ _ W Q).
      * assert (N0 : nth_error (vgroups s) (c_owner k) = None) by (apply nth_error_None; exact Ge). rewrite (Z N0).
        destruct (got_of (c_owner k) (c_got k)) as [|g gl] eqn:Gg; [constructor|exfalso].
        assert (Ng : got_of (c_owner k) (c_got k) <> []) by (rewrite Gg; discriminate). destruct (G _ (or_introl Ng)) as (v & Nv & _). congruence.
  - rewrite Eg2. rewrite Eg1 in Gt, Z, I, G. rewrite firstn_app_le in Gt |- * by exact Lo. split; [exact Gt|]. split.
    + intros N. apply Z. apply nth_error_None. apply nth_error_None in N. rewrite length_app in N |- *. cbn in N |- *. lia.
    + split; [exact Nn|]. intros ws0 q W Q. destruct (Nat.lt_ge_cases (c_owner k) (length l)) as [Lt|Ge].
      * rewrite nth_error_app1 in W by exact Lt. apply (I ws0 q); [rewrite nth_error_app1 by exact Lt; exact W|exact Q].
      * assert (Eo : c_owner k = length l) by lia. assert (Nw : nth_error (l ++ [ws]) (c_owner k) = Some ws) by (rewrite nth_error_app2, Eo, Nat.sub_diag by lia; reflexivity).
        rewrite nth_error_app2, Eo, Nat.sub_diag in W by lia. cbn in W. injection W as <-.
        pose proof (Forall2_length (gi_prefix _ _ _ _ G Nw)) as L0. rewrite length_firstn in L0.
        rewrite firstn_app_le by lia. exact (I ws q Nw Q).
Qed.

Lemma client_xstepC c d k k' s : JRun c d jfresh (k, s) -> KStep c k k' -> Keeps k k' -> MInvC k s -> XInvN k s -> XInvN k' s.
Proof.
  intros R H Kp [G [Po [Ob P]]] X. destruct (conn_ends _ _ _ _ R) as (R1 & R2 & _ & (b0 & Eb)). pose proof (krun_inv _ _ _ (cfresh_inv c) R1) as KI.
  destruct (ki_waits _ _ KI) as (done & Wd). pose proof (owner_at _ _ Wd) as Eo. pose proof (said_done _ _ R2) as Ls.
  assert (Sh : reads k -> exists cons T, c_all k = cons ++ c_in k /\ s_out s ++ s_left s = cons ++ T /\ (AheadC chain_laterX k s T \/ Crossing0 k s T) /\ T = c_in k ++ (b0 ++ s_left s)).
  { intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. do 3 (split; [assumption|]). rewrite Eb, E1, <- !app_assoc in E2. symmetry. exact (app_inv_head _ _ _ E2). }
  assert (Hq : forall q os, c_wait k = q :: os -> nth_error (c_sent k) (c_owner k) = Some q) by (intros q os Wq; rewrite Eo, Wd, Wq, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct H as [y E0 M0|e E0 Ne|q u cl M0 L0 Rq Sa Wc|v u Rd L0|q os r x' ck Rd Wq Hr Fi|q os r x' ck Rd Wq Hr Fi|q os st x' Rd Wq Hr Sk|n Rd Wq Un Nn|M0|].
  - intros Rd. destruct (X Rd) as (V0 & pre & E & Gt & Z & Nn & I). exists V0, pre. cbn [c_all c_in]. rewrite E, !app_assoc. split; [reflexivity|]. auto.
  - exact X.
  - intros _. destruct (X (or_introl M0)) as (V0 & pre & E & Gt & Z & Nn & I).
    assert (Eo' : c_owner (mkCconn (c_all k) (c_in k) (c_end k) (c_sent k ++ [q]) (c_wait k ++ [q]) (c_got k) (c_out k) u (if says_close (req_fields q) then MQuiet else MSend)) = c_owner k)
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite !length_app; cbn; lia).
    assert (Lo : c_owner k <= length (c_sent k)) by (unfold c_owner; lia).
    rewrite Eo'. exists V0, pre. cbn [c_all c_in c_sent c_got]. split; [exact E|]. rewrite firstn_app_le by exact Lo. split; [exact Gt|]. split; [exact Z|].
    split; [intros N0; exfalso; apply nth_error_None in N0; rewrite length_app in N0; cbn in N0; lia|].
    intros ws q' W Q. destruct (Nat.lt_ge_cases (c_owner k) (length (c_sent k))) as [Lt|Ge].
    + apply (I ws q' W). rewrite nth_error_app1 in Q; [exact Q|exact Lt].
    + assert (N0 : nth_error (c_sent k) (c_owner k) = None) by (apply nth_error_None; exact Ge). rewrite (Nn N0).
      assert (Zg : got_of (c_owner k) (c_got k) = []).
      { destruct (got_of (c_owner k) (c_got k)) as [|g gl] eqn:Gg; [reflexivity|exfalso].
        assert (Ig : In g (got_of (c_owner k) (c_got k))) by (rewrite Gg; left; reflexivity). apply in_got_of in Ig.
        destruct (proj1 (ki_owns _ _ KI _ _ Ig)) as (q0 & _ & _ & _ & _ & Q0 & _). congruence. }
      rewrite Zg. constructor.
  - intros _. exact (X Rd).
  - (* a 1xx *)
    intros _. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq. destruct A as [A|A]; [|exfalso; destruct A as (N0 & _); congruence]. destruct (X Rd) as (V0 & pre & E & Gt & Z & Nn & I).
    assert (Eg : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) (c_wait k) (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k) (if says_close (rsp_fields r) then MClosed else c_mode k)) = c_owner k) by reflexivity.
    rewrite Eg. cbn [c_all c_in c_sent c_got]. rewrite got_of_snoc, Nat.eqb_refl, length_app. cbn [length].
    replace (length (got_of (c_owner k) (c_got k)) + 1) with (S (length (got_of (c_owner k) (c_got k)))) by lia.
    destruct (Nat.eq_dec (c_owner k) (vdone s)) as [J|J].
    + (* of the group begun early *)
      assert (A1 : length (got_of (c_owner k) (c_got k)) <= length (vopen s) /\ T = pre_text (skipn (length (got_of (c_owner k) (c_got k))) (vopen s))).
      { destruct A as [(_ & L & Et)|(J' & _)]; [auto|lia]. }
      destruct A1 as [Lg ET0]. destruct (read_open _ _ _ _ _ _ _ _ _ Nq Po J Hr ET ET0) as (r0 & t & rest & Sk & Eop & Ed & V & _ & Nc & Ec & ET1).
      assert (Np : s_pre s <> []) by (intros Y; rewrite Eop, Y, skipn_nil in Sk; discriminate Sk).
      assert (Nv : nth_error (vgroups s) (c_owner k) = Some (map fst (vopen s))).
      { unfold vgroups. rewrite Eop. destruct (s_pre s) as [|e l] eqn:Ep; [contradiction|]. rewrite J, Ed, nth_error_app2, Ls, Nat.sub_diag by lia. reflexivity. }
      assert (Ew : map fst (vopen s) = firstn (length (got_of (c_owner k) (c_got k))) (map fst (vopen s)) ++ r0 :: map fst rest).
      { rewrite <- (firstn_skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) at 1. rewrite map_app, Sk, map_firstn. reflexivity. }
      destruct (Po Np) as (q0 & Q0 & W0). rewrite J, Ed, Q0 in Nq. injection Nq as <-. rewrite <- Ed, <- J in Q0.
      assert (Pf : pre_final (s_pre s) = false) by (unfold vopen in Eop; destruct (pre_final (s_pre s)); [symmetry in Eop; contradiction|reflexivity]).
      pose proof (forall_skipn _ (length (got_of (c_owner k) (c_got k))) _ (prewell_open _ _ W0 Pf)) as Fo. rewrite <- Eop, Sk in Fo.
      apply Forall_cons_iff in Fo as [((k0 & U) & I0 & N0) _]. cbn [fst snd] in U, I0, N0.
      exists V0, (pre ++ t). split; [rewrite E, Ec, !app_assoc; reflexivity|]. split; [exact Gt|]. split; [intros Y; congruence|]. split; [intros Y; congruence|].
      intros ws' q' W' Q'. rewrite Nv in W'. injection W' as <-. rewrite Q0 in Q'. injection Q' as <-.
      assert (L1 : length (firstn (length (got_of (c_owner k) (c_got k))) (map fst (vopen s))) = length (got_of (c_owner k) (c_got k)))
        by (rewrite length_firstn, length_map; lia).
      rewrite (firstn_next _ _ _ _ L1 Ew). exact (IT_snoc _ _ _ r0 t k0 (I _ _ Nv Q0) U I0 N0).
    + assert (Lo : c_owner k < vdone s) by (pose proof (aheadc_le _ _ _ _ A); lia).
      destruct (read_caseC chain_laterX c k s T _ q r x' ck Nq Lo Hr ET A) as (ws & r0 & t & W & Eq & V & _ & Nc & Ti & _).
      destruct (Ti Fi) as (u & w' & gs & dd & kk & Ec & ET' & Nt & Wr & D & L & k0 & U & I0 & N0).
      exists V0, (pre ++ u). split; [rewrite E, Ec, !app_assoc; reflexivity|]. split; [exact Gt|]. split; [intros Y; congruence|]. split; [intros Y; congruence|].
      intros ws' q' W' Q'. rewrite W in W'. injection W' as <-. rewrite Nq in Q'. injection Q' as <-.
      pose proof (Forall2_length (gi_prefix _ _ _ _ G W)) as L1. rewrite (firstn_next _ _ _ _ L1 Eq). exact (IT_snoc _ _ _ r0 u k0 (I ws q W Nq) U I0 N0).
  - (* the final response *)
    intros Rd'. destruct ck; [|destruct Rd' as [Y|Y]; discriminate Y|destruct Rd' as [Y|Y]; discriminate Y].
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq. destruct A as [A|A]; [|exfalso; destruct A as (N0 & _); congruence]. destruct (X Rd) as (V0 & pre & E & Gt & Z & Nn & I).
    destruct (Nat.eq_dec (c_owner k) (vdone s)) as [J|J].
    { exfalso. assert (A1 : T = pre_text (skipn (length (got_of (c_owner k) (c_got k))) (vopen s))) by (destruct A as [(_ & _ & Et)|(J' & _)]; [exact Et|lia]).
      destruct (read_open _ _ _ _ _ _ _ _ _ Nq Po J Hr ET A1) as (_ & _ & _ & _ & _ & _ & _ & Y & _). congruence. }
    assert (Lo : c_owner k < vdone s) by (pose proof (aheadc_le _ _ _ _ A); lia).
    destruct (read_caseC chain_laterX c k s T _ q r x' CKeep Nq Lo Hr ET A) as (ws & r0 & t & W & Eq & V & Tf & _ & _ & Tk).
    destruct (Tk Fi eq_refl) as (u & gs & Ec & ET' & L & k0 & U & I0 & Up).
    assert (Eo' : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) os (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k) (after_final q (c_mode k))) = S (c_owner k))
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wd, Wq, length_app; cbn; lia).
    rewrite Eo'. cbn [c_all c_in c_sent c_got].
    assert (Zg : got_of (S (c_owner k)) (c_got k ++ [(c_owner k, r)]) = []).
    { apply got_of_none. intros i x I1. pose proof (ki_owns _ _ KI) as Ow. apply in_app_or in I1 as [I1|[I1|[]]]; [pose proof (proj2 (Ow _ _ I1)); lia|injection I1 as <- _; lia]. }
    exists (V0 ++ pre ++ u), []. split; [rewrite E, Ec, !app_assoc, app_nil_r; reflexivity|].
    split.
    + rewrite (firstn_S_nth _ _ _ Nq), (firstn_S_nth _ _ _ W). refine (GT_snoc _ _ _ _ _ _ k0 Gt _). rewrite (Tf Fi) in Eq. rewrite Eq at 1.
      exact (itext_wrote _ _ _ _ _ _ _ _ (I ws q W Nq) (W_final _ _ r0 u k0 U I0 Up)).
    + split; [reflexivity|]. split; [reflexivity|]. intros ws' q' _ _. rewrite Zg. constructor.
  - (* a refusal: what the server wrote is never refused *)
    exfalso. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq. destruct A as [A|A]; [|exfalso; destruct A as (N0 & _); congruence]. pose proof (refuse_allowed _ _ _ _ Hr) as Ha.
    destruct A as [(J & Lg & ET0)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & W & Eq & Nr & Wr & D & L & ET0)].
    + rewrite ET0 in ET. destruct (skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) as [|[r0 t] rest] eqn:Sk0.
      * cbn in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. rewrite Ec in Ha. exact (empty_not_refused _ _ Ha).
      * assert (Ne : vopen s <> []) by (intros Y; rewrite Y, skipn_nil in Sk0; discriminate Sk0).
        destruct (pre_final (s_pre s)) eqn:Pr; [unfold vopen in Ne; rewrite Pr in Ne; contradiction|]. rewrite (vopen_open _ Pr) in Sk0, Ne.
        destruct (Po Ne) as (q0 & Q0 & W0). rewrite J, (vdone_open _ Pr), Q0 in Nq. injection Nq as <-.
        pose proof (forall_skipn _ (length (got_of (c_owner k) (c_got k))) _ (prewell_open _ _ W0 Pr)) as Fo. rewrite Sk0 in Fo.
        apply Forall_cons_iff in Fo as [((k0 & U) & _ & _) _]. cbn [fst snd] in U. cbn [pre_text map concat] in ET.
        exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
    + rewrite Nq in Q1. injection Q1 as <-. rewrite ET0 in ET.
      inversion Wr as [r u k0 U I0 J0|r u C|r u k0 ws' w' dd' kk' U I0 NC W']; subst.
      * exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
      * destruct (D eq_refl) as [-> Wl]. destruct (wleft_closed _ Wl) as [Eo0 _]. rewrite Eo0 in ET. cbn in ET. rewrite app_nil_r in ET. rewrite ET in C. exact (no_refuse_close _ _ _ _ _ _ C Hr).
      * rewrite <- !app_assoc in ET. exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
  - (* bytes no request owns *)
    intros _. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). destruct (X Rd) as (V0 & pre & E & Gt & Z & Np & I).
    assert (Eo' : c_owner (mkCconn (c_all k) [] (c_end k) (c_sent k) [] (c_got k) (c_out k) (c_left k) (c_mode k)) = c_owner k) by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wq; reflexivity).
    assert (Lw : c_owner k = length (c_sent k)) by (unfold c_owner; rewrite Wq; cbn; lia).
    destruct A as [A|A].
    2:{ assert (Bl : blank (c_in k) = true).
        { destruct (blank (c_in k)) eqn:Bl; [reflexivity|]. exfalso. apply Kp. cbn [c_in c_got c_wait]. auto. }
        destruct A as (_ & _ & _ & _ & _ & m & ws & r & dd & kk & _ & _ & _ & _ & Wr). rewrite ET in Wr.
        pose proof (blank_wrote_nil _ _ _ _ _ _ _ Bl Wr) as Ec.
        rewrite Eo'. exists V0, pre. cbn [c_all c_in c_sent c_got]. rewrite E, Ec, app_nil_r. split; [reflexivity|]. auto. }
    destruct A as [(J & Lg & ET0)|(J & q1 & _ & _ & _ & _ & _ & _ & Q1 & _)].
    2:{ exfalso. rewrite (proj2 (nth_error_None _ _) (Nat.eq_le_incl _ _ (eq_sym Lw))) in Q1. discriminate Q1. }
    assert (Eo0 : vopen s = []).
    { destruct (vopen s) as [|e l] eqn:Ev; [reflexivity|exfalso]. unfold vopen in Ev. destruct (pre_final (s_pre s)) eqn:Pr; [discriminate Ev|].
      destruct (Po ltac:(rewrite Ev; discriminate)) as (q0 & Q0 & _). assert (Y : nth_error (c_sent k) (s_done s) <> None) by congruence. apply nth_error_Some in Y.
      rewrite (vdone_open _ Pr) in J. lia. }
    rewrite Eo0, skipn_nil in ET0. cbn in ET0. rewrite ET0 in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _].
    rewrite Eo'. exists V0, pre. cbn [c_all c_in c_sent c_got]. rewrite E, Ec, app_nil_r. split; [reflexivity|]. auto.
  - intros _. exact (X (or_introl M0)).
  - intros [Y|Y]; discriminate Y.
Qed.

(** HF-F71-R1 without [Steady]: on a run without drift that keeps every
    refusal framed as the server read it. *)
Theorem jrunk_xinvn c d b : JRunK c d jfresh b -> Framings (fst b) (snd b) -> XInvN (fst b) (snd b).
Proof.
  induction 1 as [|b b' R IH S1 Kp]; intros F; [exact xinvn_fresh|].
  pose proof (framings_back _ _ _ _ S1 F) as F0. pose proof (IH F0) as X.
  pose proof (jrund_minvc _ _ _ (jrunk_jrund _ _ _ _ R) F0) as M. pose proof (jrunk_jrun _ _ _ _ R) as R0.
  destruct b as [k s]. destruct S1 as [k0 k' s0 S2 _ _|k0 s0 s' S2 _ _]; cbn [fst snd] in *.
  - exact (client_xstepC _ _ _ _ _ R0 S2 Kp M X).
  - exact (server_xstepC _ _ _ _ _ R0 S2 M X).
Qed.

Corollary jrunk_xinv c d b : JRunK c d jfresh b -> Framings (fst b) (snd b) -> XInv (fst b) (snd b).
Proof. intros R F. exact (xinvn_xinv _ _ (jrunk_xinvn _ _ _ R F)). Qed.

Corollary body_agrees_xinv c d k s : JRunK c d jfresh (k, s) -> BodyAgrees k s -> XInv k s.
Proof. intros R B. exact (jrunk_xinv _ _ _ R (proj2 (framings_body_rule k s) B)). Qed.

(** ** Records on runs without drift

    [SORead.STRun] labels the steps of a [Steady] run.  [KTRun] labels the
    steps of a run in which every client step keeps ([HSIdle.Keeps]): the
    labelled form of [HSIdle.JRunK], with no bound on the server. *)
Inductive KTRun (c : ccfg) (d : scfg) : list jev -> cconn * sconn -> Prop :=
| KT_here : KTRun c d [] jfresh
| KT_step l b b' : KTRun c d l b -> JStep c d b b' -> Keeps (fst b) (fst b') -> KTRun c d (l ++ [jlab b b']) b'.

Lemma kt_jrunk c d l b : KTRun c d l b -> JRunK c d jfresh b.
Proof. induction 1 as [|l b b' _ IH H K]; [apply JK_here|exact (JK_step _ _ _ _ _ IH H K)]. Qed.

Lemma jrunk_kt c d b : JRunK c d jfresh b -> exists l, KTRun c d l b.
Proof. induction 1 as [|b b' _ [l IH] H K]; [exists []; apply KT_here|exists (l ++ [jlab b b']); exact (KT_step _ _ _ _ _ IH H K)]. Qed.

Theorem recs_gotK c d l b : KTRun c d l b -> map (fun x => fst (fst x)) (recs l) = map fst (c_got (fst b)).
Proof.
  induction 1 as [|l b b' T IH H Dn]; [reflexivity|].
  rewrite recs_snoc, map_app, IH.
  pose proof (jrunk_jrun _ _ _ _ (kt_jrunk _ _ _ _ T)) as R.
  destruct b as [k s], b' as [k' s']. cbn [fst snd] in *.
  destruct (conn_ends _ _ _ _ R) as (Rk0 & _ & _). pose proof (krun_inv _ _ _ (cfresh_inv c) Rk0) as KI.
  inversion H as [k0 k1 s0 S1 B1 F1|k0 s0 s1 S1 B1 F1]; subst.
  - destruct (kstep_got _ _ _ KI S1) as [(Eg & _)|(r & q & os & x' & ck & _ & _ & _ & _ & _ & _ & Eg & _)].
    + rewrite jlab_same by exact Eg. cbn. rewrite app_nil_r, Eg. reflexivity.
    + unfold jlab. cbn [fst]. rewrite Eg, nth_error_app2, Nat.sub_diag by lia. cbn. rewrite map_app. reflexivity.
  - rewrite jlab_same by reflexivity. cbn. rewrite app_nil_r. reflexivity.
Qed.

Corollary recs_at_countK c d l k s i : KTRun c d l (k, s) -> length (recs_at i l) = length (got_of i (c_got k)).
Proof.
  intros T. pose proof (recs_gotK _ _ _ _ T) as E. cbn [fst] in E.
  unfold recs_at, got_of. rewrite !length_map, (count_map (fun x => fst (fst x))), (count_map fst), E. reflexivity.
Qed.

Theorem recs_pK c d l b : KTRun c d l b -> Framings (fst b) (snd b) -> reads (fst b) ->
  forall i n a e, nth_error (recs_at i l) n = Some (a, e) -> RecP (fst b) (snd b) i n a e.
Proof.
  induction 1 as [|l b b' T IH H Dn]; intros F Rk i n a e I; [destruct n; discriminate I|].
  pose proof (kt_jrunk _ _ _ _ T) as Sy. pose proof (JK_step _ _ _ _ _ Sy H Dn) as Sy'.
  pose proof (framings_back _ _ _ _ H F) as F0.
  destruct (jstep_kept _ _ _ _ H) as (_ & _ & Gs & Ow & _). destruct (jstep_streams _ _ _ _ H) as (Ga & _ & _).
  destruct b as [k s], b' as [k' s']. cbn [fst snd] in *.
  pose proof (jrunk_jrun _ _ _ _ Sy) as R. destruct (conn_ends _ _ _ _ R) as (Rk0 & Rs0 & _). pose proof (krun_inv _ _ _ (cfresh_inv c) Rk0) as KI.
  rewrite recs_at_snoc in I.
  inversion H as [k0 k1 s0 S1 B1 F1|k0 s0 s1 S1 B1 F1]; subst.
  - (* a client step *)
    pose proof (reads_back _ _ _ S1 Rk) as Rk'. pose proof (kstep_got _ _ _ KI S1) as Kg.
    assert (Gg : forall j, length (got_of j (c_got k)) <= length (got_of j (c_got k'))).
    { intros j. destruct Kg as [(Eg & _)|(r & q & os & x' & ck & _ & _ & _ & _ & _ & _ & Eg & _)]; rewrite Eg; [lia|rewrite got_of_app', length_app; lia]. }
    assert (Keep : forall i n a e, RecP k s' i n a e -> RecP k' s' i n a e).
    { intros i0 n0 a0 e0 (Lo & q & V0 & l0 & pn & ro & e1 & xs & r' & x' & ck & u & Nq & G & It & Ln & Lg & Wz & Cs & Ex & B & Ea & Ee).
      split; [lia|]. exists q, V0, l0, pn, ro, e1, xs, r', x', ck, u.
      assert (Li : i0 < length (c_sent k)) by (apply nth_error_Some; rewrite Nq; discriminate).
      split; [destruct Gs as (t & Et); rewrite Et, nth_error_app1 by exact Li; exact Nq|].
      split; [rewrite (firstn_grows i0 (c_sent k) (c_sent k') ltac:(lia) Gs); exact G|]. split; [exact It|]. split; [exact Ln|].
      split; [specialize (Gg i0); lia|]. split; [exact Wz|]. split; [exact Cs|]. split; [exact Ex|].
      split; [exact (begins_grows _ _ _ B Ga)|]. split; [exact Ea|exact Ee]. }
    destruct (Nat.lt_ge_cases n (length (recs_at i l))) as [Lt|Ge].
    { rewrite nth_error_app1 in I by exact Lt. exact (Keep _ _ _ _ (IH F0 Rk' _ _ _ _ I)). }
    rewrite nth_error_app2 in I by exact Ge.
    destruct Kg as [(Eg & _)|(r & q & os & x' & ck & _ & Ew & Cs & Ei & Ea & Es & Eg & Ow1)].
    + rewrite (jlab_same (k, s') (k', s') Eg) in I. destruct (n - length (recs_at i l)); discriminate I.
    + unfold jlab in I. cbn [fst] in I. rewrite Eg, nth_error_app2, Nat.sub_diag in I by lia. cbn in I.
      destruct (Nat.eqb (c_owner k) i) eqn:Ei0; [|destruct (n - length (recs_at i l)); discriminate I].
      apply Nat.eqb_eq in Ei0. subst i.
      destruct (n - length (recs_at (c_owner k) l)) as [|n1] eqn:En; [|destruct n1; discriminate I].
      cbn in I. injection I as <- <-.
      assert (Enl : n = length (recs_at (c_owner k) l)) by lia.
      rewrite (recs_at_countK _ _ _ _ _ _ T) in Enl.
      destruct (jrunk_xinv _ _ _ Sy F0 Rk') as (V0 & pre & E0 & G0 & _ & It). cbn [fst snd] in *.
      destruct (says_cut _ _ _ _ _ _ _ Cs) as (u & Eu & _).
      destruct (jrund_minvc _ _ _ (jrunk_jrund _ _ _ _ Sy') F) as [GI0 _]. unfold GotInv, GI in GI0. cbn [fst snd] in GI0.
      assert (Eo : got_of (c_owner k) (c_got k') = got_of (c_owner k) (c_got k) ++ [r]) by (rewrite Eg, got_of_snoc, Nat.eqb_refl; reflexivity).
      assert (Ng : got_of (c_owner k) (c_got k') <> []) by (rewrite Eo; intros Z; apply app_eq_nil in Z as [_ Z]; discriminate Z).
      destruct (GI0 (c_owner k) (or_introl Ng)) as (ws & Nw & Fa & _).
      destruct (ki_waits _ _ KI) as (done & Wd). pose proof (owner_at _ _ Wd) as Eow.
      assert (Nq : nth_error (c_sent k) (c_owner k) = Some q) by (rewrite Wd, Ew, Eow, nth_error_app2, Nat.sub_diag by lia; reflexivity).
      assert (Ln : S n <= length ws).
      { apply Forall2_length in Fa. rewrite length_firstn, Eo, length_app in Fa. cbn [length] in Fa. lia. }
      split; [lia|]. exists q, V0, (firstn n ws), pre, (c_role c), (c_end k), (c_in k), r, x', ck, u.
      split; [rewrite Es; exact Nq|]. split; [rewrite Es; exact G0|]. split; [rewrite Enl; exact (It ws q Nw Nq)|].
      split; [rewrite length_firstn; lia|].
      split; [rewrite Eo, length_app; cbn [length]; lia|].
      split; [exists ws, (skipn n ws); split; [exact Nw|symmetry; apply firstn_skipn]|].
      split; [exact Cs|]. split; [exact Eu|]. split; [rewrite Ea, E0; exists []; rewrite !app_nil_r; reflexivity|].
      assert (Ek : c_all k = (V0 ++ pre) ++ c_in k) by (rewrite <- app_assoc; exact E0).
      split; [rewrite (cpos_app _ _ Ek), length_app; reflexivity|].
      unfold cpos. rewrite Ea, Ei, E0, Eu, !length_app. lia.
  - (* a server step *)
    rewrite jlab_same in I by reflexivity. rewrite app_nil_r in I.
    destruct (IH F0 Rk _ _ _ _ I) as (Lo & q & V0 & l0 & pn & ro & e1 & xs & r' & x' & ck & u & Nq & G & It & Ln & Lg & (ws & z & Nw & Ez) & Cs & Ex & B & Ea & Ee).
    pose proof (sstep_vextC _ _ _ _ _ R S1 (jrund_minvc _ _ _ (jrunk_jrund _ _ _ _ Sy) F0)) as Vx.
    destruct (vext_grows _ _ _ _ _ Vx Nw) as (z' & Nw').
    split; [exact Lo|]. exists q, V0, l0, pn, ro, e1, xs, r', x', ck, u.
    split; [exact Nq|]. split; [rewrite (vext_firstn _ _ _ _ Vx Lo); exact G|]. split; [exact It|]. split; [exact Ln|]. split; [exact Lg|].
    split; [exists (ws ++ z'), (z ++ z'); split; [exact Nw'|rewrite Ez, app_assoc; reflexivity]|].
    auto.
Qed.

(** A complete group's text, from the consumed octets ([jrunk_xinv]). *)
Lemma xinv_group c d k s i : JRunK c d jfresh (k, s) -> Framings k s -> reads k -> i < c_owner k ->
  exists v0 w q ws h, GTexts (firstn i (c_sent k)) (firstn i (vgroups s)) v0 /\ nth_error (c_sent k) i = Some q /\
    nth_error (vgroups s) i = Some ws /\ Wrote (req_method q) (offers_upgrade q) ws w false h /\
    Begins (v0 ++ w) (c_all k) /\ Begins (v0 ++ w) (s_out s).
Proof.
  intros R F Rk L. destruct (jrunk_xinv _ _ _ R F Rk) as (V0 & pre & E & Gt & _ & _). cbn [fst snd] in *.
  destruct (conn_ends _ _ _ _ (jrunk_jrun _ _ _ _ R)) as (_ & _ & _ & (b0 & Eb)).
  assert (Li : i < length (firstn (c_owner k) (c_sent k))) by (rewrite length_firstn; unfold c_owner in *; lia).
  destruct (gtexts_split _ _ _ i Gt Li) as (v0 & w & v1 & q & ws & h & E0 & G0 & Nq & Nw & W).
  rewrite !firstn_firstn, !Nat.min_l in G0 by lia. apply nth_firstn in Nq, Nw.
  exists v0, w, q, ws, h. split; [exact G0|]. split; [exact Nq|]. split; [exact Nw|]. split; [exact W|].
  assert (Bc : Begins (v0 ++ w) (c_all k)) by (exists (v1 ++ pre ++ c_in k); rewrite E, E0, <- !app_assoc; reflexivity).
  split; [exact Bc|]. destruct Bc as (y & Ey). exists (y ++ b0). rewrite Eb, Ey, <- app_assoc. reflexivity.
Qed.

(** A decided group's source, from the server's own record of what it
    wrote ([HFServerConn.si_said]), with no bound between server and client. *)
Lemma group_src d s i : SRun d sfresh s -> i < s_done s ->
  exists v0 w t a ws h, s_out s ++ s_left s = v0 ++ w ++ t /\ Replies (firstn i (s_log s)) (firstn i (s_said s)) v0 CKeep /\
    nth_error (s_log s) i = Some a /\ nth_error (s_said s) i = Some ws /\ Replied a ws w h.
Proof.
  intros R Li. pose proof (said_done _ _ R) as Ls. destruct (si_said _ _ (run_inv _ _ _ (fresh_inv d) R)) as (k & u & U & P & _).
  assert (L : i < length (s_said s)) by lia. destruct (replies_split _ _ _ _ _ P L) as (v0 & w & v1 & a & ws & h & E & R0 & Na & Nw & Rp).
  rewrite firstn_firstn, Nat.min_l in R0 by lia. rewrite nth_error_firstn in Na. destruct (Nat.ltb_spec i (s_done s)); [|lia].
  exists v0, w, (v1 ++ pre_text (s_pre s)), a, ws, h. split; [rewrite U, E, <- !app_assoc; reflexivity|auto].
Qed.

(** [HFMulti.replies_gtexts], bounded by the client's requests instead of
    [s_done <= |c_sent|]. *)
Lemma replies_gtexts_le c d k s n v : JRun c d jfresh (k, s) -> Framings k s -> n <= s_done s -> n <= length (c_sent k) ->
  Replies (firstn n (s_log s)) (firstn n (s_said s)) v CKeep -> GTexts (firstn n (c_sent k)) (firstn n (s_said s)) v.
Proof.
  intros R F. destruct (conn_ends _ _ _ _ R) as (_ & R2 & _). pose proof (said_done _ _ R2) as Ls.
  revert v. induction n as [|n IH]; intros v Ln Dn P.
  - cbn in P |- *. inversion P as [|l rs v' a ws w kk _ _ El]; [constructor|destruct l; discriminate El].
  - destruct (nth_error (s_log s) n) as [a|] eqn:Na; [|apply nth_error_None in Na; pose proof (run_inv _ _ _ (fresh_inv d) R2) as [_ Dl _ _ _]; lia].
    destruct (nth_error (s_said s) n) as [ws|] eqn:Nw; [|apply nth_error_None in Nw; lia].
    destruct (nth_error (c_sent k) n) as [q|] eqn:Nq; [|apply nth_error_None in Nq; lia].
    rewrite (firstn_S_nth _ _ _ Na), (firstn_S_nth _ _ _ Nw) in P. rewrite (firstn_S_nth _ _ _ Nq), (firstn_S_nth _ _ _ Nw).
    destruct (replies_snoc_inv _ _ _ _ _ _ P) as (v' & w & -> & P' & Rp). destruct (group_client _ _ _ _ _ _ _ _ _ _ R F Na Nq Rp) as (dd & W).
    destruct dd; [discriminate (wrote_close _ _ _ _ _ W)|]. exact (GT_snoc _ _ _ _ _ _ _ (IH _ ltac:(lia) ltac:(lia) P') W).
Qed.

Theorem inst_pieceK c d l k s : KTRun c d l (k, s) -> Framings k s -> reads k -> forall i n a e, nth_error (recs_at i l) n = Some (a, e) -> i < c_owner k ->
  exists q v0 w ws h r p t, nth_error (c_sent k) i = Some q /\ GTexts (firstn i (c_sent k)) (firstn i (vgroups s)) v0 /\
    nth_error (vgroups s) i = Some ws /\ Wrote (req_method q) (offers_upgrade q) ws w false h /\
    Begins (v0 ++ w) (c_all k) /\ Begins (v0 ++ w) (s_out s) /\ Piece (req_method q) (offers_upgrade q) ws w n r p t /\
    a = length v0 + length p /\ e = length v0 + length p + length t /\
    length (recs_at i l) = length ws.
Proof.
  intros T F Rk i n a e In0 L.
  destruct (recs_pK _ _ _ _ T F Rk _ _ _ _ In0) as (_ & q & V0 & l0 & pn & ro & e1 & xs & r' & x' & ck & u & Nq & G & It & Ln & Lg & (ws & z & Nw & Ez) & Cs & Ex & B & Ea & Ee).
  cbn [fst snd] in *.
  assert (I : In (i, a, e) (recs l)).
  { apply nth_error_In in In0. unfold recs_at in In0. apply in_map_iff in In0 as ([[i' a'] e'] & E & Ix).
    apply filter_In in Ix as [Ix Q]. cbn in E, Q. injection E as -> ->. apply Nat.eqb_eq in Q. subst i'. exact Ix. }
  destruct (xinv_group _ _ _ _ _ (kt_jrunk _ _ _ _ T) F Rk L) as (v0 & w & q' & ws' & h & G0 & Nq' & Nw' & W & B1 & B2).
  rewrite Nq in Nq'. injection Nq' as <-. rewrite Nw in Nw'. injection Nw' as <-.
  assert (BV : Begins V0 (c_all k)) by (destruct B as (y & Ey); exists (pn ++ xs ++ y); rewrite Ey, <- !app_assoc; reflexivity).
  assert (Bv : Begins v0 (c_all k)) by (destruct B1 as (y & Ey); exists (w ++ y); rewrite Ey, <- app_assoc; reflexivity).
  pose proof (begins_unique_gtexts _ _ _ _ _ G G0 BV Bv) as <-.
  destruct (jrund_minvc _ _ _ (jrunk_jrund _ _ _ _ (kt_jrunk _ _ _ _ T)) F) as [GI0 _]. unfold GotInv, GI in GI0. cbn [fst snd] in GI0.
  destruct (GI0 i (or_intror L)) as (ws1 & Nw1 & _ & Le). rewrite Nw in Nw1. injection Nw1 as <-. specialize (Le L).
  destruct z as [|r rest]; [rewrite Ez, app_nil_r in Le; lia|].
  destruct B as (y & Ey). destruct B1 as (y' & Ey').
  assert (Es : pn ++ (xs ++ y) = w ++ y') by (rewrite Ey in Ey'; rewrite <- !app_assoc in Ey'; apply app_inv_head in Ey'; exact Ey').
  rewrite Ez in W.
  destruct (wrote_piece _ _ _ _ _ _ _ _ _ _ _ It W Es) as (t & P & (zz & Ew) & _ & _ & Oc).
  destruct (Oc eq_refl) as (k0 & U).
  assert (Et : t ++ (zz ++ y') = xs ++ y).
  { rewrite Ew in Es. rewrite <- !app_assoc in Es. apply app_inv_head in Es. symmetry. exact Es. }
  destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U Et Cs) as (_ & Ev & _).
  assert (Etu : t = u).
  { rewrite Ev, Ex, <- app_assoc in Et. exact (app_inv_tail _ _ _ Et). }
  subst t. rewrite <- Ez in W, P. rewrite Ln in P.
  exists q, V0, w, ws, h, r, pn, u.
  split; [exact Nq|]. split; [exact G0|]. split; [exact Nw|]. split; [exact W|]. split; [exists y'; exact Ey'|]. split; [exact B2|]. split; [exact P|].
  split; [exact Ea|]. split; [exact Ee|]. rewrite (recs_at_countK _ _ _ _ _ _ T). exact Le.
Qed.

Theorem inst_attrib_rvK c d l k s : KTRun c d l (k, s) -> Framings k s -> reads k -> InstAttribRV k s l.
Proof.
  intros T F Rk i L.
  pose proof (kt_jrunk _ _ _ _ T) as Sy. pose proof (jrund_minvc _ _ _ (jrunk_jrund _ _ _ _ Sy) F) as Mc.
  destruct Mc as [GI0 [Po [Ob _]]]. cbn [fst snd] in Po, Ob. unfold GotInv, GI in GI0. cbn [fst snd] in GI0.
  destruct (GI0 i (or_intror L)) as (ws0 & Nw0 & _ & Le). specialize (Le L).
  destruct (jrunk_xinv _ _ _ Sy F Rk) as (V & pre & _ & GV & _ & _). cbn [fst snd] in GV.
  assert (Ne : ws0 <> []).
  { apply (gtexts_in_nonempty _ _ _ GV).
    assert (Lg : i < length (vgroups s)) by (apply nth_error_Some; rewrite Nw0; discriminate).
    rewrite <- (firstn_skipn (c_owner k) (vgroups s)) in Nw0.
    rewrite nth_error_app1 in Nw0 by (rewrite length_firstn; lia).
    apply nth_error_In in Nw0. exact Nw0. }
  assert (C : length (recs_at i l) = length ws0) by (rewrite (recs_at_countK _ _ _ _ _ _ T); exact Le).
  destruct (nth_error (recs_at i l) 0) as [[a0 e0]|] eqn:N0; [|apply nth_error_None in N0; destruct ws0; [contradiction|cbn in C; lia]].
  destruct (inst_pieceK _ _ _ _ _ T F Rk _ _ _ _ N0 L) as (q & v0 & w & ws & h & r0 & p0 & t0 & Nq & G & Nw & W & B1 & B2 & _ & _ & _ & Cn).
  exists q, v0, w, ws, h. split; [exact Nq|]. split; [exact G|]. split; [exact Nw|]. split; [exact W|]. split; [exact B1|]. split; [exact B2|].
  split; [exact Cn|]. split.
  - intros n a e N. destruct (inst_pieceK _ _ _ _ _ T F Rk _ _ _ _ N L) as (q' & v0' & w' & ws' & h1 & r & p & t & Nq' & G' & Nw' & W' & B1' & _ & P & Ea & Ee & _).
    rewrite Nq in Nq'. injection Nq' as <-. rewrite Nw in Nw'. injection Nw' as <-.
    assert (Bv : Begins v0 (c_all k)) by (destruct B1 as (y & Ey); exists (w ++ y); rewrite Ey, <- app_assoc; reflexivity).
    assert (Bv' : Begins v0' (c_all k)) by (destruct B1' as (y & Ey); exists (w' ++ y); rewrite Ey, <- app_assoc; reflexivity).
    pose proof (begins_unique_gtexts _ _ _ _ _ G' G Bv' Bv) as ->.
    assert (Ew : w' = w).
    { destruct B1 as (y & Ey). destruct B1' as (y' & Ey'). rewrite Ey in Ey'. rewrite <- !app_assoc in Ey'. apply app_inv_head in Ey'.
      symmetry. exact (wrote_unique _ _ _ _ _ _ _ _ _ _ W W' Ey'). }
    subst w'. exists r, p, t. auto.
  - pose proof (jrunk_jrun _ _ _ _ Sy) as R. destruct (conn_ends _ _ _ _ R) as (_ & Rs & _ & (b0 & Eb)). pose proof (said_done _ _ Rs) as Ls.
    assert (Lc : i < length (c_sent k)) by (apply nth_error_Some; rewrite Nq; discriminate).
    destruct (Nat.lt_ge_cases i (s_done s)) as [Ld|Ge].
    + left. split; [exact Ld|].
      destruct (group_src _ _ _ Rs Ld) as (v0' & w' & t & x & ws' & h' & So & P' & Nx & Nw' & Rp).
      rewrite <- (vgroups_below _ _ Ls Ld), Nw in Nw'. injection Nw' as <-.
      pose proof (replies_gtexts_le _ _ _ _ i _ R F ltac:(lia) ltac:(lia) P') as G'.
      rewrite <- (firstn_vgroups s i Ls ltac:(lia)) in G'.
      destruct B1 as (y & Ey).
      assert (Es : v0 ++ (w ++ y ++ b0 ++ s_left s) = v0' ++ (w' ++ t)) by (rewrite <- So, Eb, Ey, <- !app_assoc; reflexivity).
      pose proof (gtexts_unique _ _ _ _ _ _ G G' Es) as <-. apply app_inv_head in Es.
      destruct (group_client _ _ _ _ _ _ _ _ _ _ R F Nx Nq Rp) as (dd & W').
      pose proof (wrote_unique _ _ _ _ _ _ _ _ _ _ W W' Es) as <-.
      exists x, h'. split; [exact Nx|]. split; [rewrite <- (vgroups_below _ _ Ls Ld); exact Nw|exact Rp].
    + assert (Ei : i = s_done s).
      { assert (i < vdone s) by lia. unfold vdone in *. destruct (pre_final (s_pre s)); lia. }
      assert (Pf : pre_final (s_pre s) = true).
      { destruct (pre_final (s_pre s)) eqn:Pf; [reflexivity|]. unfold vdone in Ob. rewrite Pf in Ob. lia. }
      assert (Np : s_pre s <> []) by (intros Y; rewrite Y in Pf; discriminate Pf).
      destruct (Po Np) as (q0 & Q0 & Pw). rewrite <- Ei, Nq in Q0. injection Q0 as <-.
      assert (Ew : ws = map fst (s_pre s)).
      { unfold vgroups in Nw. destruct (s_pre s) as [|pe pl]; [contradiction|]. rewrite nth_error_app2, Ls, Ei, Nat.sub_diag in Nw by lia.
        cbn in Nw. injection Nw as <-. reflexivity. }
      right. split; [exact Ei|]. split; [exact Pf|]. split; [exact Ew|exact Pw].
Qed.


(** O-O2-3: the main candidate on runs without drift, with no [Steady].
    The two obligations of HS #711 and the client still reading. *)
Corollary local_obligations_rv c d l k s : KTRun c d l (k, s) -> BodyAgrees k s -> reads k -> InstAttribRV k s l.
Proof. intros T B Rk. exact (inst_attrib_rvK _ _ _ _ _ T (proj2 (framings_body_rule k s) B) Rk). Qed.

Corollary jrunk_rv c d k s : JRunK c d jfresh (k, s) -> BodyAgrees k s -> reads k -> exists l, KTRun c d l (k, s) /\ InstAttribRV k s l.
Proof. intros R B Rk. destruct (jrunk_kt _ _ _ R) as (l & T). exists l. split; [exact T|exact (local_obligations_rv _ _ _ _ _ T B Rk)]. Qed.
