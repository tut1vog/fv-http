(** * HS-IV-Q, third batch: where the induction uses framing agreement

    HS-F156 left HS337 to HS340 as a direction, not a verdict: exempting
    one index from [HFMulti.Framings] is a real relaxation
    ([HSFixed.but_not_enough]), but the attribution theorems take the
    whole of [Framings] as a premise, so they cannot be applied to it.
    What has to change first is the induction behind them, and before
    that one has to know where it actually uses the premise.

    This file answers that for the client's side: the client step of
    [HSIdle.MInvC] uses framing agreement only at the connection's own
    records -- the [HFSeq.Idled] entries, where the server answered
    nothing the client sent.  Every other index may disagree without the
    step noticing.  The server's side still uses it at the index being
    answered ([HFMulti.group_client], through [HFMulti.server_step_q]),
    and that is not weakened here.

    The client step is reproved rather than restated, so
    [theories/HSIdle.v] is untouched and its statements stand as they
    are; the script below is HSIdle's, with the premise weakened and its
    two uses of the premise redirected.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HSFixed HSRHead HSAlign HFDuplexEx HFMultiEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** Framing agreement, index by index *)
Definition FramingsAt (i : nat) (k : cconn) (s : sconn) : Prop :=
  forall a m q, nth_error (s_log s) i = Some a -> framed a = Some m ->
    nth_error (c_sent k) i = Some q -> bytes_eqb m s_HEAD = bytes_eqb (req_method q) s_HEAD.

Theorem framings_at k s : Framings k s <-> forall i, FramingsAt i k s.
Proof.
  split; [intros F i a m q N Fa Q; exact (F i a m q N Fa Q)|].
  intros F i a m q N Fa Q. exact (F i a m q N Fa Q).
Qed.

(** What the client's side of the induction needs: agreement at the
    connection's own records only. *)
Definition IdleFramings (k : cconn) (s : sconn) : Prop :=
  forall i m q, nth_error (s_log s) i = Some (Idled m) -> nth_error (c_sent k) i = Some q ->
    bytes_eqb m s_HEAD = bytes_eqb (req_method q) s_HEAD.

Theorem framings_idle k s : Framings k s -> IdleFramings k s.
Proof. intros F i m q N Q. exact (F i (Idled m) m q N eq_refl Q). Qed.

(** An exemption at one index is an exemption for the client's side so
    long as that index carries no [Idled] record. *)
Theorem idle_framings_but i k s : (forall j, j <> i -> FramingsAt j k s) ->
  (forall m, nth_error (s_log s) i <> Some (Idled m)) -> IdleFramings k s.
Proof.
  intros F Ni j m q N Q. destruct (Nat.eq_dec j i) as [->|Ne]; [destruct (Ni m N)|].
  exact (F j Ne (Idled m) m q N eq_refl Q).
Qed.

(** ** The three places the client's side uses it

    [HSIdle.idle_group_client] applies the premise once, at an index
    whose entry is [Idled]; so do the two lemmas above it. *)
Lemma idle_group_client_idle k s i m q ws w dd kk r : IdleFramings k s ->
  nth_error (s_log s) i = Some (Idled m) -> nth_error (c_sent k) i = Some q ->
  ws = [r] -> rsp_status r = 408 -> Wrote m false ws w dd kk ->
  Wrote (req_method q) (offers_upgrade q) ws w dd kk.
Proof.
  intros F Na Q -> St W.
  destruct (refused_framing m 408 ltac:(cbn; tauto)) as [T1 N1].
  destruct (refused_framing (req_method q) 408 ltac:(cbn; tauto)) as [T2 N2].
  rewrite <- St in *.
  apply (wrote_method m _ false _ r w dd kk); [congruence|rewrite N1, N2; exact (F _ _ _ Na Q)| |exact W].
  intros E. rewrite St in E. discriminate E.
Qed.

Lemma crossing0_ahead_idle k k' s T q : IdleFramings k' s -> Crossing0 k s T ->
  c_owner k' = c_owner k -> c_got k' = c_got k -> nth_error (c_sent k') (c_owner k) = Some q -> Ahead k' s T.
Proof.
  intros F (_ & Ed & Z & Op & Pn & m & ws & r & dd & kk & Na & Nw & Ews & St & Wr) Eo Eg Q.
  pose proof (idle_group_client_idle k' s (c_owner k) m q ws T dd kk r F Na Q Ews St Wr) as Wr'.
  apply (ahead_last _ _ q ws T dd kk Pn);
    [rewrite Eo; exact Ed|rewrite Eo; exact Q|rewrite Eo; exact Nw|rewrite Eo, Eg; exact Z
    |rewrite Ews; discriminate|exact Wr'|intros _; exact Op].
Qed.

Lemma fill_framings_idle k' s : IdleFramings k' s ->
  forall j m ws r w dd kk, nth_error (s_log s) j = Some (Idled m) -> nth_error (vgroups s) j = Some ws -> ws = [r] -> rsp_status r = 408 ->
    Wrote m false ws w dd kk -> nth_error (c_sent k') j = None \/ exists q, nth_error (c_sent k') j = Some q /\ Wrote (req_method q) (offers_upgrade q) ws w dd kk.
Proof.
  intros F j m ws r w dd kk Lg W Es St Wr. destruct (nth_error (c_sent k') j) as [q0|] eqn:X; [|left; reflexivity].
  right. exists q0. split; [reflexivity|]. exact (idle_group_client_idle k' s j m q0 ws w dd kk r F Lg X Es St Wr).
Qed.

Lemma aheadc_client_fill_idle k k' s T : c_owner k' = c_owner k -> c_got k' = c_got k -> Grows (c_sent k) (c_sent k') ->
  IdleFramings k' s -> AheadC chain_laterX k s T -> AheadC chain_laterX k' s T.
Proof.
  intros Eo Eg G F [(J & Lg & ->)|(J & q & ws & rest & w & dd & kk & gs & Q & W & E & N & Wr & D & L & ->)].
  - left. rewrite Eo, Eg. auto.
  - apply (aheadc_some _ _ _ (c_owner k) q ws rest w dd kk); auto;
      [exact (grows_nth _ _ _ _ G Q)|rewrite Eg; exact E|exact (laterX_fill _ _ _ _ _ _ _ _ L G (fill_framings_idle k' s F))].
Qed.

(** HS356: the client step of the invariant, with the weaker premise.
    The script is [HSIdle.client_step_x1]'s; only the premise and its two
    uses differ. *)
Lemma client_step_idle c d k k' s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> KStep c k k' -> IdleFramings k' s ->
  MInvC k s -> MInvC k' s.
Proof.
  intros Sw R H Fr [G [Po [Ob P]]]. destruct (conn_ends _ _ _ _ R) as (R1 & _ & _ & (b0 & Eb)). pose proof (krun_inv _ _ _ (cfresh_inv c) R1) as KI.
  destruct (ki_waits _ _ KI) as (done & Wd). pose proof (owner_at _ _ Wd) as Eo. pose proof (ki_owns _ _ KI) as Ow.
  assert (Sh : reads k -> exists cons T, c_all k = cons ++ c_in k /\ s_out s ++ s_left s = cons ++ T /\ (AheadC chain_laterX k s T \/ Crossing0 k s T) /\ T = c_in k ++ (b0 ++ s_left s)).
  { intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. do 3 (split; [assumption|]). rewrite Eb, E1, <- !app_assoc in E2. symmetry. exact (app_inv_head _ _ _ E2). }
  assert (Hq : forall q os, c_wait k = q :: os -> nth_error (c_sent k) (c_owner k) = Some q) by (intros q os Wq; rewrite Eo, Wd, Wq, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct H as [y E0 M0|e E0 Ne|q u cl M0 L0 Rq Sa Wc|v u Rd L0|q os r x' ck Rd Wq Hr Fi|q os r x' ck Rd Wq Hr Fi|q os st x' Rd Wq Hr Sk|n Rd Wq Un Nn|M0|].
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. cbn [c_all c_in]. rewrite E1, <- app_assoc. auto.
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. exact (P Rd).
  - assert (Eo' : c_owner (mkCconn (c_all k) (c_in k) (c_end k) (c_sent k ++ [q]) (c_wait k ++ [q]) (c_got k) (c_out k) u (if says_close (req_fields q) then MQuiet else MSend)) = c_owner k)
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite !length_app; cbn; lia).
    split; [unfold GotInv; rewrite Eo'; exact G|]. split; [intros Np; destruct (Po Np) as (q0 & Q0 & W0); exists q0; cbn [c_sent]; split; [exact (grows_nth _ _ _ _ (grows_snoc _ _) Q0)|exact W0]|].
    split; [rewrite Eo'; exact Ob|]. intros _. destruct (P (or_introl M0)) as (cons & T & E1 & E2 & A). exists cons, T. split; [exact E1|]. split; [exact E2|].
    destruct A as [A|C]; [left; exact (aheadc_client_fill_idle _ _ _ _ Eo' eq_refl (grows_snoc _ _) Fr A)|].
    (* the crossing closes: the request just registered sits at that index *)
    left. pose proof (proj1 C) as N0.
    assert (Eq0 : c_owner k = length (c_sent k)).
    { pose proof (proj1 (nth_error_None _ _) N0) as L1. rewrite Wd, length_app in L1. rewrite Eo in L1.
      rewrite Eo, Wd, length_app. lia. }
    apply ahead_aheadcX. refine (crossing0_ahead_idle k _ s T q Fr C Eo' eq_refl _).
    cbn [c_sent]. rewrite Eq0, nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros _. exact (P Rd).
  - (* a 1xx *)
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    destruct A as [A|C]; [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ C) Nq)].
    assert (Eg : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) (c_wait k) (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k) (if says_close (rsp_fields r) then MClosed else c_mode k)) = c_owner k) by reflexivity.
    destruct (Nat.eq_dec (c_owner k) (vdone s)) as [J|J].
    + (* of the group begun early *)
      assert (A1 : length (got_of (c_owner k) (c_got k)) <= length (vopen s) /\ T = pre_text (skipn (length (got_of (c_owner k) (c_got k))) (vopen s))).
      { destruct A as [(_ & L & Et)|(J' & _)]; [auto|lia]. }
      destruct A1 as [Lg ET0]. destruct (read_open _ _ _ _ _ _ _ _ _ Nq Po J Hr ET ET0) as (r0 & t & rest & Sk & Eop & Ed & V & _ & Nc & Ec & ET1).
      assert (Nv : nth_error (vgroups s) (c_owner k) = Some (map fst (vopen s))).
      { pose proof (run_inv _ _ _ (fresh_inv d) (proj1 (proj2 (conn_ends _ _ _ _ R)))) as [_ Dl (kx & ux & _ & Rs & _) _ _]. pose proof (replies_length _ _ _ _ Rs) as Ls.
        rewrite length_firstn, Nat.min_l in Ls by exact Dl. unfold vgroups. rewrite Eop. destruct (s_pre s) as [|e l] eqn:Ep; [rewrite Eop, skipn_nil in Sk; discriminate Sk|].
        rewrite J, Ed, nth_error_app2, Ls, Nat.sub_diag by lia. reflexivity. }
      assert (Ew : map fst (vopen s) = firstn (length (got_of (c_owner k) (c_got k))) (map fst (vopen s)) ++ r0 :: map fst rest).
      { rewrite <- (firstn_skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) at 1. rewrite map_app, Sk, map_firstn. reflexivity. }
      split; [unfold GotInv; rewrite Eg; exact (got_add _ _ _ _ r0 (map fst rest) r false G (fun i x I0 => proj2 (Ow i x I0)) Nv Ew V (fun X => ltac:(discriminate X)))|].
      split; [exact Po|]. split; [rewrite Eg; exact Ob|].
      intros _. exists (cons ++ t), (pre_text rest). cbn [c_all c_in]. split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET1, app_assoc; reflexivity|].
      left. left. rewrite Eg. split; [exact J|]. cbn [c_got]. rewrite got_of_snoc, Nat.eqb_refl, length_app. cbn [length].
      assert (Ls' : skipn (length (got_of (c_owner k) (c_got k)) + 1) (vopen s) = rest).
      { rewrite Nat.add_1_r. rewrite <- (firstn_skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) at 1. rewrite Sk, skipn_app, length_firstn, Nat.min_l by exact Lg.
        replace (S (length (got_of (c_owner k) (c_got k))) - length (got_of (c_owner k) (c_got k))) with 1 by lia. rewrite skipn_all2 by (rewrite length_firstn; lia). reflexivity. }
      rewrite Ls'. split; [|reflexivity]. assert (X : length (skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) = length ((r0, t) :: rest)) by (rewrite Sk; reflexivity).
      rewrite length_skipn in X. cbn in X. lia.
    + assert (Lo : c_owner k < vdone s) by lia.
      destruct (read_case_c chain_laterX c k s T _ q r x' ck Nq Lo Hr ET A) as (ws & r0 & t & W & Eq & V & _ & Nc & Ti & _).
      pose proof (Forall2_length (gi_prefix _ _ _ _ G W)) as L0. rewrite length_firstn in L0.
      split.
      * unfold GotInv. rewrite Eg. exact (got_add _ _ _ ws r0 t r false G (fun i x I0 => proj2 (Ow i x I0)) W Eq V (fun X => ltac:(discriminate X))).
      * split; [exact Po|]. split; [rewrite Eg; exact Ob|]. intros _. destruct (Ti Fi) as (u & w' & gs & dd & kk & Ec & ET' & Nt & Wr & D & L & _). exists (cons ++ u), (w' ++ concat gs ++ pre_text (vopen s)). cbn [c_all c_in].
        split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET', app_assoc; reflexivity|].
        left. right. rewrite Eg. split; [exact Lo|]. exists q, ws, t, w', dd, kk, gs. split; [exact Nq|]. split; [exact W|].
        split; [|split; [exact Nt|split; [exact Wr|split; [exact D|split; [exact L|reflexivity]]]]].
        cbn [c_got]. rewrite got_of_snoc, Nat.eqb_refl, length_app. cbn [length]. replace (length (got_of (c_owner k) (c_got k)) + 1) with (S (length (got_of (c_owner k) (c_got k)))) by lia.
        assert (L1 : length (firstn (length (got_of (c_owner k) (c_got k))) ws) = length (got_of (c_owner k) (c_got k))).
        { rewrite length_firstn. apply Nat.min_l. pose proof (f_equal (@length _) Eq) as X. rewrite length_app in X. cbn in X. lia. }
        rewrite (firstn_next _ _ _ _ L1 Eq), <- app_assoc. exact Eq.
  - (* the final response *)
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    destruct A as [A|C]; [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ C) Nq)].
    destruct (Nat.eq_dec (c_owner k) (vdone s)) as [J|J].
    { exfalso. assert (A1 : T = pre_text (skipn (length (got_of (c_owner k) (c_got k))) (vopen s))) by (destruct A as [(_ & _ & Et)|(J' & _)]; [exact Et|lia]).
      destruct (read_open _ _ _ _ _ _ _ _ _ Nq Po J Hr ET A1) as (_ & _ & _ & _ & _ & _ & _ & X & _). congruence. }
    assert (Lo : c_owner k < vdone s) by (pose proof (owner_aheadc _ _ _ _ A); lia).
    destruct (read_case_c chain_laterX c k s T _ q r x' ck Nq Lo Hr ET A) as (ws & r0 & t & W & Eq & V & Tf & _ & _ & Tk).
    assert (Eo' : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) os (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k)
      (match ck with CKeep => after_final q (c_mode k) | CClose => MClosed | CTunnel => MSwitched end)) = S (c_owner k))
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wd, Wq, length_app; cbn; lia).
    split; [unfold GotInv; rewrite Eo'; exact (got_add _ _ _ ws r0 t r true G (fun i x I0 => proj2 (Ow i x I0)) W Eq V (fun _ => Tf Fi))|].
    split; [exact Po|]. split; [rewrite Eo'; lia|].
    intros Rd'. destruct ck; [|destruct Rd' as [X|X]; discriminate X|destruct Rd' as [X|X]; discriminate X].
    destruct (Tk Fi eq_refl) as (u & gs & Ec & ET' & L & _). cbn [c_all c_in].
    assert (Z : got_of (S (c_owner k)) (c_got k ++ [(c_owner k, r)]) = []).
    { apply got_of_none. intros i x I0. apply in_app_or in I0 as [I0|[I0|[]]]; [pose proof (proj2 (Ow _ _ I0)); lia|injection I0 as <- _; lia]. }
    inversion L as [i n Ei|i n q1 ws1 w1 dd1 kk1 gs1 Q1 W1 Wr1 D1 L1|i n m1 ws1 r1 w1 dd1 kk1 Q1 W1 Lg1 Es1 St1 Wr1 Op1 En1]; subst.
    + exists (cons ++ u), (pre_text (vopen s)). split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET'; cbn; rewrite app_assoc; reflexivity|].
      left. left. rewrite Eo'. cbn [c_got]. rewrite Z. cbn. split; [exact Ei|]. split; [lia|reflexivity].
    + exists (cons ++ u), (w1 ++ concat gs1 ++ pre_text (vopen s)). split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET'; cbn; rewrite !app_assoc; reflexivity|].
      pose proof (laterX_len _ _ _ _ _ _ _ L1) as Ln. left. right. rewrite Eo'. split; [lia|].
      exists q1, ws1, ws1, w1, dd1, kk1, gs1. cbn [c_got]. rewrite Z. cbn [length firstn app]. split; [exact Q1|]. split; [exact W1|]. split; [reflexivity|].
      split; [exact (wrote_some _ _ _ _ _ _ Wr1)|]. split; [exact Wr1|]. split; [exact D1|]. split; [exact L1|reflexivity].
    + (* the next group in the chain is the connection's own 408: the crossing state *)
      destruct (wleft_closed _ Op1) as [Ev Ow0].
      assert (Pn : s_pre s = []).
      { destruct (s_pre s) as [|e l] eqn:X; [reflexivity|exfalso]. destruct (Po ltac:(rewrite X; discriminate)) as (q0 & Q0 & _).
        unfold vopen in Ev. rewrite X in Ev. destruct (pre_final (e :: l)) eqn:Pf; [|discriminate Ev].
        unfold vdone in En1. rewrite X, Pf in En1. assert (Ei : S (c_owner k) = s_done s) by lia. rewrite Ei, Q0 in Q1. discriminate Q1. }
      rewrite (vgroups_nopre _ Pn) in W1. rewrite (vdone_nopre _ Pn) in En1. rewrite Ev in ET'.
      exists (cons ++ u), w1. split; [rewrite E1, Ec, app_assoc; reflexivity|].
      split; [rewrite E2, ET'; cbn; rewrite !app_nil_r, <- !app_assoc; reflexivity|].
      right. unfold Crossing0. cbn [c_sent c_got]. rewrite Eo'.
      split; [exact Q1|]. split; [exact En1|]. split; [exact Z|]. split; [exact Ow0|]. split; [exact Pn|].
      exists m1, [r1], r1, dd1, kk1. split; [exact Lg1|]. split; [exact W1|].
      split; [reflexivity|]. split; [exact St1|exact Wr1].
  - (* a refusal: what the server wrote is never refused *)
    exfalso. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq. pose proof (refuse_allowed _ _ _ _ Hr) as Ha.
    destruct A as [A|C]; [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ C) Nq)].
    destruct A as [(J & Lg & ET0)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & W & Eq & Nr & Wr & D & L & ET0)].
    + rewrite ET0 in ET. destruct (skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) as [|[r0 t] rest] eqn:Sk0.
      * cbn in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. rewrite Ec in Ha. exact (empty_not_refused _ _ Ha).
      * assert (Ne : vopen s <> []) by (intros X; rewrite X, skipn_nil in Sk0; discriminate Sk0).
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
    assert (Eo' : c_owner (mkCconn (c_all k) [] (c_end k) (c_sent k) [] (c_got k) (c_out k) (c_left k) (c_mode k)) = c_owner k) by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wq; reflexivity).
    split; [unfold GotInv; rewrite Eo'; exact G|]. split; [exact Po|]. split; [rewrite Eo'; exact Ob|]. intros _. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET).
    destruct A as [A|C].
    2: { (* the client obeying [Should] takes nothing of that group *)
      destruct C as (N0 & Ed & Z & Op & Pn & m & ws & r & dd & kk & Na & Nw & Ews & St & Wr).
      assert (Ec : c_in k = []) by exact (unowned_blank_nil c k n m false ws T dd kk (b0 ++ s_left s) Sw Un Nn Wr ET).
      exists cons, T. cbn [c_all c_in].
      split; [rewrite app_nil_r, E1, Ec, app_nil_r; reflexivity|]. split; [exact E2|].
      right. unfold Crossing0. cbn [c_sent c_got]. rewrite Eo'.
      split; [exact N0|]. split; [exact Ed|]. split; [exact Z|]. split; [exact Op|]. split; [exact Pn|].
      exists m, ws, r, dd, kk. repeat (split; [assumption|]). exact Wr. }
    assert (Lw : c_owner k = length (c_sent k)) by (unfold c_owner; rewrite Wq; cbn; lia).
    (* this is the branch that used the bound: the owner holds no request *)
    destruct A as [(J & Lg & ET0)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & _)];
      [|exfalso; pose proof (nth_some_lt _ _ _ Q1) as LQ; lia].
    assert (Eo0 : vopen s = []).
    { destruct (vopen s) as [|e l] eqn:Ev; [reflexivity|exfalso]. unfold vopen in Ev. destruct (pre_final (s_pre s)) eqn:Pr; [discriminate Ev|].
      destruct (Po ltac:(rewrite Ev; discriminate)) as (q0 & Q0 & _). assert (X : nth_error (c_sent k) (s_done s) <> None) by congruence. apply nth_error_Some in X.
      rewrite (vdone_open _ Pr) in J. lia. }
    rewrite Eo0, skipn_nil in ET0. cbn in ET0. rewrite ET0 in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. exists cons, []. cbn [c_all c_in]. rewrite ET0 in E2. rewrite Ec, app_nil_r in E1.
    split; [rewrite app_nil_r; exact E1|]. split; [exact E2|]. left. left. rewrite Eo'. split; [exact J|]. split; [exact Lg|]. rewrite Eo0, skipn_nil. reflexivity.
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros _. exact (P (or_introl M0)).
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros [X|X]; discriminate X.
Qed.

(** ** HS357: the invariant carried along a run on the weaker premise

    A run whose client steps are asked only for agreement at the
    connection's own records, and whose server steps are asked for the
    whole of it, still carries [HSIdle.MInvC] -- and so still gives
    strict attribution.  [HSIdle.jrun_minvc] is the case where every step
    is asked for the whole of it ([framings_idle]). *)
Inductive MixRun (c : ccfg) (d : scfg) : cconn * sconn -> Prop :=
| MX_here : MixRun c d jfresh
| MX_client k k' s : MixRun c d (k, s) -> KStep c k k' -> Begins (c_all k') (s_out s) ->
    FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s) -> IdleFramings k' s ->
    MixRun c d (k', s)
| MX_server k s s' : MixRun c d (k, s) -> SStep d s s' -> Begins (s_all s') (c_out k) ->
    FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) -> Framings k s' ->
    MixRun c d (k, s').

Lemma mixrun_jrun c d b : MixRun c d b -> JRun c d jfresh b.
Proof.
  induction 1 as [|k k' s _ IH H Bg Fn _|k s s' _ IH H Bg Fn _];
    [apply JR_here
    |exact (JR_step c d jfresh (k, s) (k', s) IH (J_client c d k k' s H Bg Fn))
    |exact (JR_step c d jfresh (k, s) (k, s') IH (J_server c d k s s' H Bg Fn))].
Qed.

Theorem mixrun_minvc c d b : obeys (c_lv c) Should -> MixRun c d b -> MInvC (fst b) (snd b).
Proof.
  intros Ob. induction 1 as [|k k' s M IH H Bg Fn Fr|k s s' M IH H Bg Fn Fr]; cbn [fst snd] in *.
  - exact (minvx0_minvc _ _ minvx0_fresh).
  - exact (client_step_idle c d k k' s Ob (mixrun_jrun c d (k, s) M) H Fr IH).
  - exact (server_step_free c d k s s' (mixrun_jrun c d (k, s) M) H Bg Fn Fr IH).
Qed.

Theorem mixrun_strict c d k s : obeys (c_lv c) Should -> MixRun c d (k, s) -> StrictAttrib k s.
Proof.
  intros Ob M.
  exact (gotinv_strict c d k s (mixrun_jrun c d (k, s) M) (proj1 (mixrun_minvc c d (k, s) Ob M))).
Qed.

(** ** HS358: what is left of the adjustment

    The server step is the only remaining user of the whole predicate,
    and it uses it at one index: the one it answers
    ([HFMulti.group_client], through [HFMulti.server_step_q]).  So the
    obligation an exemption has to clear is this one, step by step. *)
Definition ServerNeeds (k : cconn) (s : sconn) : Prop := FramingsAt (s_done s) k s.

Theorem server_needs_of_framings k s : Framings k s -> ServerNeeds k s.
Proof. intros F a m q N Fa Q. exact (F (s_done s) a m q N Fa Q). Qed.

(** And where the exempted index carries no record of the connection's
    own, the client steps of such a run ask nothing of it at all. *)
Theorem mix_client_but i k' s : (forall j, j <> i -> FramingsAt j k' s) ->
  (forall m, nth_error (s_log s) i <> Some (Idled m)) -> IdleFramings k' s.
Proof. exact (idle_framings_but i k' s). Qed.
