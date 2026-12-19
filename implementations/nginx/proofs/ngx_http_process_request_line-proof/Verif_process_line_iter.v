(** * ngx_http_process_request_line: one iteration of the loop (lines
    1141-1272) *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_lemmas Verif_process_line_parts Verif_process_line_parts2
  Verif_process_line_parts3 Verif_process_line_okdefs Verif_process_line_oklemmas
  Verif_process_line_focus Verif_process_line_focus2 Verif_process_line_uri
  Verif_process_line_line Verif_process_line_err Verif_process_line_alloc.

Ltac if_abs2 :=
  first [ exfalso; match goal with Hx : Int.repr _ = Int.zero |- _ =>
            apply (f_equal Int.unsigned) in Hx; vm_compute in Hx; discriminate Hx end
        | if_abs ].

Ltac res_abs :=
  exfalso; match goal with Hx : Int64.eq (Int64.repr _) _ = true |- _ =>
    apply Int64.same_if_eq in Hx; apply (f_equal Int64.signed) in Hx;
    try change (Int.signed (Int.neg (Int.repr 1))) with (-1) in Hx;
    try change (Int.signed (Int.neg (Int.repr 2))) with (-2) in Hx;
    rewrite !Int64.signed_repr in Hx by rep_lia; lia end.

Set Printing Depth 300.
Section Iter.
Context {Espec : OracleKind}.
Variable rec : list ev -> mpred.
Variable CONF : val -> globals -> mpred.
Variables (t : Z) (rd_msg rd_act : val) (F : fx) (S0 : xs) (mi : st) (o : pf) (gv : globals)
          (tr : list ev) (hp pp : val).
Local Notation Delta :=
  (func_tycontext f_ngx_http_process_request_line Vprog (Gprog rec CONF t rd_msg rd_act) nil).
Local Notation BRKA := (BRK rec CONF t rd_msg rd_act F S0 mi gv tr hp pp).
Local Notation INVA := (INV rec CONF t rd_msg rd_act F S0 mi o gv tr hp pp).
Local Notation RUNA := (RUN t rd_msg rd_act F S0 mi gv).

Lemma iter_block :
  0 <= f_lvl F <= Int64.max_unsigned -> isptr (f_pool F) ->
  semax Delta INVA s_iter (BR INVA BRKA).
Proof.
  intros Hlvl Hpool.
  unfold INV. Intros S E1 s p0 x m.
  match goal with Hx : line_inv _ _ _ _ _ _ |- _ => rename Hx into LI end.
  match goal with Hx : Cont _ _ _ _ _ _ _ _ _ _ |- _ => rename Hx into HC end.
  pose proof LI as (PB & Hc0 & Hsl & Hsub & HR & HPf & _ & _ & _ & _ & Fe & Fr & Ft & Hsrv).
  unfold s_iter, LOCS, FR, BR, GLOB. simpl app. abbreviate_semax.
  (* if (rc == NGX_AGAIN) n = ngx_http_read_request_header(r) *)
  forward.
  apply semax_if_seq. forward_if; [|if_abs].
  forward_call (F, S, tr ++ E1, gv).
  Intros vret. destruct vret as [[res E1r] S1]. cbn [fst snd] in *.
  match goal with Hx : RD _ _ _ _ _ _ _ _ |- _ => rename Hx into HRD end.
  assert (Hres : res = NGX_AGAIN \/ res = NGX_ERROR \/ 0 < res).
  { destruct HRD as (q' & _ & _ & _ & _ & _ & Hpr & _).
    destruct Hpr as [? | [? | [? _]]]; auto. }
  pose proof HRD as (q1 & ES1 & _).
  assert (Hc1 : 0 <= x_cap S1) by (rewrite ES1; cbn [x_cap with_q]; lia).
  apply -> seq_assoc. apply semax_if_seq.
  destruct Hres as [Ea | [Ee | Hpos]].
  - (* NGX_AGAIN: the handler returns and is called again *)
    subst res. change (NGX_AGAIN =? NGX_ERROR) with false. cbv iota.
    assert_PROP (Zlength (q_cts (x_q S1)) = x_cap S1) as Hz1.
    { sep_apply (req_facts F S1 Hc1). entailer!. }
    pose proof (read_again_inv _ _ _ _ _ _ _ _ _ _ _ _ _ HRD eq_refl LI Hz1) as LI1.
    assert (KR : RUNA (E1 ++ E1r) (Some S1)).
    { apply (HC E1r (Some S1)).
      apply (run_stop t rd_msg rd_act F gv S m NGX_AGAIN E1r S1 HRD (or_introl eq_refl)).
      intros _. exists s, p0, x, o. exact LI1. }
    assert (KF : fin_ok (Some S1)) by (exists s, p0, x, m, o; exact LI1).
    forward_if; [|if_abs].
    forward.
    forward_if; [|if_abs2].
    forward. unfold BRK.
    Exists (E1 ++ E1r) (Some S1) (default_val t_str) (default_val tushort).
    unfold LOCS, FR, GLOB, fin_at; simpl app. rewrite <- !app_assoc.
    entailer!!.
  - (* NGX_ERROR: the request is gone *)
    subst res. change (NGX_ERROR =? NGX_ERROR) with true. cbv iota.
    assert (KR : RUNA (E1 ++ E1r) None).
    { apply (HC E1r None).
      apply (run_stop t rd_msg rd_act F gv S m NGX_ERROR E1r S1 HRD (or_intror eq_refl)).
      intro D. unfold NGX_ERROR, NGX_AGAIN in D. lia. }
    forward_if; [if_abs2|].
    forward.
    forward_if; [|if_abs2].
    forward. unfold BRK.
    Exists (E1 ++ E1r) (@None xs) (default_val t_str) (default_val tushort).
    unfold LOCS, FR, GLOB, fin_at; simpl app. rewrite <- !app_assoc. entailer!!.
  - (* bytes to parse *)
    assert (Hne : res <> NGX_ERROR) by (unfold NGX_ERROR; lia).
    rewrite (proj2 (Z.eqb_neq _ _) Hne).
    assert_PROP (Zlength (q_cts (x_q S1)) = x_cap S1 /\ isptr (x_st S1)) as Hz1.
    { sep_apply (req_facts F S1 Hc1). entailer!. }
    destruct Hz1 as [Hz1 Hb1].
    destruct (read_inv _ _ _ _ _ _ _ _ _ _ _ _ _ HRD Hpos LI Hz1) as (s1 & LI1 & Hlt & _).
    assert (Hrb : res <= Int64.max_signed).
    { destruct HRD as (q' & Eq & _ & _ & _ & _ & Hpr & _).
      destruct Hpr as [? | [? | [_ Hr]]];
        [unfold NGX_AGAIN in *; lia | unfold NGX_ERROR in *; lia |].
      pose proof LI1 as ((Hp & Hl & Hc & _) & _). rewrite Eq in Hp, Hl, Hc.
      cbn [x_q x_cap with_q] in Hp, Hl, Hc. lia. }
    forward_if; [res_abs|].
    forward.
    assert (Hcmp : Int64.cmp Ceq (Int64.repr res)
                     (Int64.repr (Int.signed (Int.neg (Int.repr 1)))) = false).
    { simpl. apply Int64.eq_false. intro Hx. apply (f_equal Int64.signed) in Hx.
      change (Int.signed (Int.neg (Int.repr 1))) with (-1) in Hx.
      rewrite !Int64.signed_repr in Hx by rep_lia. lia. }
    rewrite Hcmp.
    forward_if; [if_abs|].
    (* rc = ngx_http_parse_request_line(r, r->header_in) *)
    pose proof (line_parse_pre S1 s1 p0 x m o LI1) as PP.
    rewrite (req_focus_buf F S1). unfold buf_at. Intros. forward.
    fold_focus req_focus_buf F S1 ltac:(fun H => unfold buf_at in H).
    forward_call (F, S1, s1, m, o, (tr ++ E1) ++ E1r, gv).
    forward.
    assert (HCr : forall E2 fin, Run t rd_msg rd_act F gv S m (E1r ++ E2) fin ->
                                 RUNA ((E1 ++ E1r) ++ E2) fin).
    { intros E2 fin HRn. rewrite <- app_assoc. apply HC. exact HRn. }
    destruct (Z.eq_dec (r_rc (res_of s1 (q_pos (x_q S1)) m)) NGX_OK) as [Eok | Nok].
    + (* NGX_OK *)
      destruct (ok_pre S1 s1 p0 x m o LI1 Hlt Eok)
        as (ver & Hv & Hvr & Pver & Pst0 & LIN & UIN & SIN & HIN & HB & Hcap2 & Hst2 & Hsrv2).
      apply (seq_BR _ _ _ _ FF BRKA INVA); [|apply semax_ff].
      unfold BR. abbreviate_semax. rewrite Eok.
      forward_if; [|if_abs2].
      eapply semax_pre; [|apply (line_block rec CONF t rd_msg rd_act F S0 mi gv tr hp pp
                                   (parse_upd S1 s1 m o) (r_st (res_of s1 (q_pos (x_q S1)) m))
                                   ver (E1 ++ E1r) s1)]; try assumption.
      * unfold ok_at, LOCS, FR, GLOB; simpl app. rewrite <- app_assoc. entailer!!.
      * intros E fin HO. apply HCr.
        eapply run_ok; [exact HRD | exact Hpos | exact PP | exact Eok |]. rewrite Hv. exact HO.
      * rep_lia.
    + (* an error, or NGX_AGAIN *)
      assert (Hrr : Int64.min_signed <= r_rc (res_of s1 (q_pos (x_q S1)) m) <= Int64.max_signed).
      { destruct (Z.eq_dec (r_rc (res_of s1 (q_pos (x_q S1)) m)) NGX_AGAIN) as [Ea | Na];
          [rewrite Ea; unfold NGX_AGAIN; rep_lia|].
        pose proof (parse_err_rc s1 (q_pos (x_q S1)) m Nok Na). rep_lia. }
      apply semax_if_seq.
      forward_if;
        [exfalso; apply Nok;
         match goal with Hx : Int64.repr _ = Int64.zero |- _ =>
           apply (f_equal Int64.signed) in Hx; rewrite Int64.signed_repr in Hx by rep_lia;
           change (Int64.signed Int64.zero) with 0 in Hx; exact Hx end|].
      apply (seq_BR _ _ _ _
               (err_pre rec CONF F gv tr hp pp [r_rc (res_of s1 (q_pos (x_q S1)) m) = NGX_AGAIN]
                  (parse_upd S1 s1 m o) (r_rc (res_of s1 (q_pos (x_q S1)) m)) (E1 ++ E1r))
               BRKA INVA).
      * (* post-parse-errors *)
        eapply semax_pre; [|apply (err_block rec CONF t rd_msg rd_act F S0 mi gv tr hp pp
                                     (parse_upd S1 s1 m o) (r_rc (res_of s1 (q_pos (x_q S1)) m))
                                     (E1 ++ E1r))]; try assumption.
        -- unfold err_pre, LOCS, FR, GLOB; simpl app. rewrite <- app_assoc. entailer!!.
        -- intros Na. apply HCr.
           exact (run_err t rd_msg rd_act F gv S m res E1r S1 s1 o _ HRD Hpos PP eq_refl Nok Na).
        -- intros Na. exact (parse_err_rc s1 (q_pos (x_q S1)) m Nok Na).
      * (* NGX_AGAIN: the buffer may be full *)
        unfold err_pre, LOCS, FR, GLOB; simpl app. Intros.
        match goal with Hx : r_rc _ = NGX_AGAIN |- _ => rename Hx into Ea end.
        eapply semax_pre; [|apply (alloc_block rec CONF t rd_msg rd_act F S0 mi o gv tr hp pp
                                     S1 s1 p0 x m (E1 ++ E1r) LI1 Hlt Ea Hb1 Hlvl)].
        -- unfold LOCS, FR, GLOB; simpl app. rewrite Ea. entailer!!.
        -- intros Hnf E2 fin HRn. apply HCr.
           exact (run_more t rd_msg rd_act F gv S m res E1r S1 s1 o E2 fin HRD Hpos PP Ea Hnf HRn).
        -- intros Hf S3 HA. apply HCr.
           exact (run_alloc_error t rd_msg rd_act F gv S m res E1r S1 s1 o S3 HRD Hpos PP Ea Hf HA).
        -- intros Hf HA. apply HCr.
           exact (run_too_long t rd_msg rd_act F gv S m res E1r S1 s1 o HRD Hpos PP Ea Hf HA).
        -- intros Hf S3 HA E2 fin HRn. apply HCr.
           exact (run_alloc_ok t rd_msg rd_act F gv S m res E1r S1 s1 o S3 E2 fin HRD Hpos PP Ea Hf
                    HA (al_ok_of S1 s1 p0 x m o LI1 Hlt Ea Hb1) HRn).
Qed.

End Iter.
