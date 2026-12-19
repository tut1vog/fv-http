(** * ngx_http_request_body_chunked_filter: the inner loop *)
Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import RbLib SpecChunked VerifLib RbModel RbModelChunked ngx_http_request_body_filters
  RbDefs RbSpecDiscard RbSpecChunked Verif_rb_ck_defs Verif_rb_ck_ok Verif_rb_ck_done.
Local Open Scope logic.

Section P.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.
Context {Espec : OracleKind}.

Lemma ibody_part a i vout :
  aok a i -> ini_ok a i -> a_hasin a = true ->
  semax (Delta_ck ST PASSED) (IINV ST PASSED a i vout) ibody (IRET ST PASSED a i vout).
Proof.
  intros HA Hini Hh. unfold IINV, ibody, IRET, Delta_ck, RETck, POSTck.
  Intros st f ps ll bv.
  abbreviate_semax.
  pose proof HA as HA0.
  destruct HA as (Hrq & Hcf & Hrbp & Hch & Hshl & Hbase & Hin & Hpos & Hs0 & Hen & Hlast & Hend & Hen2 & Hr0 & Hr1 & Hc0 & Hc1 & Hw0).
  match goal with H : kfacts _ _ _ _ _ |- _ => destruct H as (KI & Kok & Kb & Ks & Kps & Kb0 & Kb1 & Kouts & Kp & Kcln & Kd) end.
  unfold rb_val; cbn [rb_rest rb_recv rb_free rb_busy rb_ch].
  forward. forward. forward.
  assert (Hpk : 0 <= k_pos st <= Zlength (k_s st)) by apply Kok.
  assert (Hwk : cwf (k_q st) (k_sz st)) by apply Kok.
  assert (Hszk : 0 <= k_sz st <= MAXOFF) by apply Hwk.
  forward_call (Tsh, Tsh, Tsh, a_r a, a_bufp a, i_ch i, a_base a, k_s st, k_pos st, 0,
                k_q st, k_sz st, k_len st, set_pos (a_cb a) (offset_val (k_pos st) (a_base a))).
  { rewrite Ks. unfold ctx_val. entailer!. }
  { cbn [b_last set_pos]. rewrite Ks. exact Hlast. }
  rewrite res_of_pc, set_pos_set_pos, opt_pos_eq, opt_l_len.
  set (R := pc (k_s st) (k_pos st) (k_q st) (k_sz st)).
  pose proof (pc_facts (k_s st) (k_pos st) (k_q st) (k_sz st) Hpk Hwk) as (F1 & F2 & F3 & FOK & FAG & FDN).
  fold R in F1, F2, F3, FOK, FAG, FDN.
  forward.
  rewrite Ks.
  assert (HMX : MAXOFF = 9223372036854775807) by reflexivity.
  assert (KIp : forall o, kfinal (a_cmbs a) (i_start a i (k_ev st ++ o)) =
     if r_rc R =? NGX_OK then kfinal_ok (a_cmbs a) (with_or (k_parsed st R) o)
     else if r_rc R =? NGX_DONE then
       (let (al, o') := alloc o in
        if al then KDone (k_end (with_or (k_parsed st R) o) o')
        else K500 (k_setdone (k_fail (with_or (k_parsed st R) o) o')))
     else if r_rc R =? NGX_AGAIN then KAgain (with_or (k_parsed st R) o)
     else K400 (with_or (k_parsed st R) o)).
  { intro o. rewrite KI. apply (kfinal_pc (a_cmbs a) (with_or st o)); assumption. }
  forward_if.
  { (* NGX_OK *)
    assert (Eok : r_rc R = NGX_OK).
    { match goal with H : Int64.repr (r_rc R) = Int64.zero |- _ => rename H into Hz end.
      destruct F3 as [E|[E|[E|E]]]; rewrite E in Hz |- *; auto; exfalso; int64_neq. }
    destruct (FOK Eok) as (O1 & O2 & O3 & O4 & l & Ol & Hl).
    apply semax_seq with (Q := FF); [|apply semax_ff].
    unfold POSTCONDITION, abbreviate in *. subst Delta Delta_specs.
    match goal with |- semax ?D ?P ?c ?R =>
      change c with okstmt; change R with (overridePost FF (IRET ST PASSED a i vout));
      change D with (Delta_ck ST PASSED) end.
    eapply semax_pre; [|apply (ok_part ST PASSED a i vout (k_parsed st R) f ps ll bv); auto].
    2:{ unfold okfacts, k_parsed. cbn [k_s k_pos k_q k_sz k_len k_cln k_b k_outs k_or k_ev k_done].
        split; [intro o; rewrite KIp, Eok; reflexivity|].
        rewrite O2. unfold olen; rewrite Ol.
        split; [lia|]. split; [auto|]. split; [lia|]. split; [exists l; auto|].
        split; [intros bl Eb; cbn [k_b k_pos] in Eb |- *; specialize (Kb bl Eb); lia|].
        repeat split; auto; lia. }
    unfold OKPRE, k_parsed. cbn [k_s k_pos k_q k_sz k_len k_cln k_b k_outs k_or k_ev k_done].
    unfold ctx_val. rewrite O2, O3. entailer!. }
  match goal with H : Int64.repr (r_rc R) <> _ |- _ => rename H into Hnz end.
  destruct F3 as [E|[E|[E|E]]].
  { exfalso. rewrite E in Hnz. apply Hnz. reflexivity. }
  - (* NGX_AGAIN *)
    destruct (FAG E) as (A1 & A2 & (cq & Ac) & l & Al & Hl).
    forward_if.
    { exfalso. rewrite E in *. int64_neq. }
    forward_if.
    2:{ exfalso. rewrite E in *. int64_neq. }
    rewrite opt_l_state, (ost_code_ost R (k_q st) cq Ac). unfold olen. rewrite Al.
    pose proof Hcf as (Ci & Ci2 & Cs & Cl & Clchb & Ccmbs).
    unfold CFG, rq_val, set_cln. cbn [q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc]. Intros.
    forward. unfold vl. forward. forward.
    { entailer!. change (@Znth val Vundef) with (@Znth val Inhabitant_val). rewrite Cs. auto. }
    change (@Znth val Vundef) with (@Znth val Inhabitant_val). rewrite Cs.
    forward. forward. forward.
    forward_if (temp _t'10 (Vlong (Int64.repr (Z.max l (c_lchb (a_c a)))))).
    { forward. forward.
      match goal with H : Int64.lt _ _ = true |- _ => rename H into Hlt end.
      rewrite int64_lt_repr in Hlt by (unfold MAXOFF in *; rep_lia). apply Z.ltb_lt in Hlt.
      rewrite Z.max_r by lia. entailer!. }
    { forward. forward. forward.
      match goal with H : Int64.lt _ _ = false |- _ => rename H into Hlt end.
      rewrite int64_lt_repr in Hlt by (unfold MAXOFF in *; rep_lia). apply Z.ltb_ge in Hlt.
      rewrite Z.max_l by lia. entailer!. }
    forward. forward.
    set (st' := with_or (k_parsed st R) []).
    assert (Ek : kfinal (a_cmbs a) (i_start a i (k_ev st')) = KAgain st').
    { pose proof (KIp []) as Ek. rewrite app_nil_r, E in Ek. exact Ek. }
    unfold IBRK. Exists st' f ps ll (@None (val * val)) (Z.max l (a_lchb a)) (cst_code (ost R (k_q st))).
    subst st'. unfold with_or, k_parsed in Ek |- *.
    cbn [k_s k_pos k_q k_sz k_len k_cln k_b k_outs k_or k_ev k_done] in Ek |- *.
    unfold olen in Ek |- *. rewrite Al in Ek |- *.
    unfold CFG, rq_val, set_cln, rb_val, ctx_val.
    cbn [q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc rb_rest rb_recv rb_free rb_busy rb_ch].
    rewrite app_nil_r. unfold a_lchb, vl.
    entailer!.
    exists l. auto.
  - (* NGX_DONE *)
    forward_if.
    2:{ exfalso. rewrite E in *. int64_neq. }
    apply semax_seq with (Q := FF); [|apply semax_ff].
    unfold POSTCONDITION, abbreviate in *. subst Delta Delta_specs.
    match goal with |- semax ?D ?P ?c ?R =>
      change c with donestmt; change R with (overridePost FF (IRET ST PASSED a i vout));
      change D with (Delta_ck ST PASSED) end.
    eapply semax_pre; [|apply (done_part ST PASSED a i vout (k_parsed st R) f ps ll); auto].
    2:{ unfold donefacts, k_parsed. cbn [k_s k_pos k_q k_sz k_len k_cln k_b k_outs k_or k_ev k_done].
        split; [intro o; rewrite KIp, E; reflexivity|].
        repeat split; auto; lia. }
    unfold DONEPRE, k_parsed. cbn [k_s k_pos k_q k_sz k_len k_cln k_b k_outs k_or k_ev k_done].
    unfold ctx_val. rewrite (FDN E). entailer!.
  - (* invalid *)
    forward_if.
    { exfalso. rewrite E in *. int64_neq. }
    forward_if.
    { exfalso. rewrite E in *. int64_neq. }
    forward.
    set (st' := with_or (k_parsed st R) []).
    assert (Ek : kfinal (a_cmbs a) (i_start a i (k_ev st')) = K400 st').
    { pose proof (KIp []) as Ek. rewrite app_nil_r, E in Ek. exact Ek. }
    Exists NGX_HTTP_BAD_REQUEST (k_cln st') (q_lc (a_rv a)) (i_rest0 i) (rb_recv (a_x a)) (i_ch i)
      (@None ctx3) (k_pos st') (Some (k_s st')) (a_h a ++ i_ev0 i ++ map EAlloc (k_ev st')) f (rb_busy (a_x a)).
    unfold inrep, ctxrep, rq_val, set_lc, set_cln, rb_val, ctx_val. rewrite Hh.
    cbn [q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc rb_rest rb_recv rb_free rb_busy rb_ch].
    Exists (ost_code R (k_q st)) (r_size R) (olen R (k_len st)).
    rewrite if_false by (intro E0; rewrite E0 in Hch; destruct Hch).
    rewrite opt_l_state.
    entailer!.
    { rewrite <- Hh.
      apply (cpost_ini a i _ _ _ _ _ _ _ _ (k_ev st) None); auto.
      apply (kpost_early a i st'); auto. right. left. auto. }
    subst st'. cbn [with_or k_parsed k_ev].
    sep_apply (oseg_cell (olinks a ps (k_outs st)) vout ll nullval). cancel.
Qed.
End P.

