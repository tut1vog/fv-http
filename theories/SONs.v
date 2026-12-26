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
  HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HSIdle.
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
