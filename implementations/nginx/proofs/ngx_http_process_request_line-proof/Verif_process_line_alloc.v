(** * ngx_http_process_request_line, part: the full buffer (lines
    1254-1272) *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_lemmas Verif_process_line_parts Verif_process_line_parts2
  Verif_process_line_parts3 Verif_process_line_focus Verif_process_line_focus2
  Verif_process_line_long.

Set Printing Depth 300.
Section Alloc.
Context {Espec : OracleKind}.
Variable rec : list ev -> mpred.
Variable CONF : val -> globals -> mpred.
Variables (t : Z) (rd_msg rd_act : val) (F : fx) (S0 : xs) (mi : st) (o : pf) (gv : globals)
          (tr : list ev) (hp pp : val).
Local Notation Delta :=
  (func_tycontext f_ngx_http_process_request_line Vprog (Gprog rec CONF t rd_msg rd_act) nil).
Local Notation BRKA := (BRK rec CONF t rd_msg rd_act F S0 mi gv tr hp pp).
Local Notation INVA := (INV rec CONF t rd_msg rd_act F S0 mi o gv tr hp pp).
Local Notation ContA := (Cont t rd_msg rd_act F S0 mi gv).
Local Notation RUNA := (RUN t rd_msg rd_act F S0 mi gv).

Lemma alloc_block S1 s1 p0 x m Eacc :
  let S2 := parse_upd S1 s1 m o in
  line_inv S1 s1 p0 x m o -> q_pos (x_q S1) < q_last (x_q S1) ->
  r_rc (res_of s1 (q_pos (x_q S1)) m) = NGX_AGAIN -> isptr (x_st S1) ->
  0 <= f_lvl F <= Int64.max_unsigned ->
  (q_pos (x_q S2) <> x_cap S1 -> ContA S2 (r_st (res_of s1 (q_pos (x_q S1)) m)) Eacc) ->
  (q_pos (x_q S2) = x_cap S1 -> forall S3, AL S2 NGX_ERROR S3 ->
   RUNA (Eacc ++ [EvClose 500 S3]) None) ->
  (q_pos (x_q S2) = x_cap S1 -> AL S2 NGX_DECLINED S2 ->
   RUNA (Eacc ++ logif (f_lvl F) (EvLog 7 0 (gv ___stringlit_8)) ++ [EvFinalize 414 (too_long S2)])
        None) ->
  (q_pos (x_q S2) = x_cap S1 -> forall S3, AL S2 NGX_OK S3 -> ContA S3 (al_st (r_st (res_of s1 (q_pos (x_q S1)) m))) Eacc) ->
  semax Delta
    (PROPx [] (LOCALx (temp _rc (vl NGX_AGAIN) :: LOCS F gv hp pp)
      (SEPx (rec (tr ++ Eacc) :: REQ F S2 :: data_at_ Tsh t_str hp :: data_at_ Tsh tushort pp ::
             FR rec CONF F gv))))
    s_allocif (BR INVA BRKA).
Proof.
  intros S2 LI Hlt A Hb Hlvl Kmore Kerr Kdec Kok.
  destruct (parse_again_inv S1 s1 p0 x m o LI A) as (m' & LI' & Hpos & R' & HP' & Em').
  subst m'.
  pose proof LI' as ((Hp2 & Hl2 & Hc2 & Hz2) & Hcap2 & _).
  unfold s_allocif, LOCS, FR, BR, GLOB. simpl app. abbreviate_semax.
  rewrite (req_focus_buf F S2). unfold buf_at. Intros.
  forward. forward. forward. forward.
  forward_if.
  { apply derives_trans with (cts_at S2 * TT)%logic; [cancel|].
    exact (tc_test_ptrs S2 (q_pos (x_q S2)) (x_cap S2) ltac:(subst S2; lia) ltac:(subst S2; lia) ltac:(subst S2; lia) Hb). }
  - (* the buffer is full *)
    assert (Hfull : q_pos (x_q S2) = x_cap S1).
    { eapply offset_inj; [exact Hb| |exact H]. subst S2. rewrite Hpos.
      pose proof LI as ((_ & Hl1 & Hc1 & _) & _ & Hs1 & _). rep_lia. }
    pose proof (alloc_pre_of S1 s1 p0 x m o LI Hlt A Hb) as AP.
    fold_focus req_focus_buf F S2 ltac:(fun H => unfold buf_at in H).
    forward_call (F, S2, tr ++ Eacc, gv).
    Intros vret. destruct vret as [rv S3]. simpl fst in *; simpl snd in *.
    rename H0 into HAL.
    assert (Jn : emp |-- junk []) by (unfold junk; simpl; auto).
    destruct (AL_rv _ _ _ HAL) as [Rok | [Rer | Rde]]; subst rv.
    + (* NGX_OK *)
      specialize (Kok Hfull S3 HAL).
      unfold NGX_OK. forward_if; [if_absurd|]. forward_if; [if_absurd|].
      assert (LI3 : exists s3 x3, line_inv S3 s3 0 x3 (al_st (r_st (res_of s1 (q_pos (x_q S1)) m))) o).
      { destruct HAL as (A0 & A1).
        destruct (eq_dec (p_state (x_P S2)) (vl 0)) as [E0 | E0].
        - destruct (A0 E0) as [_ ->].
          destruct (alloc_crlf_inv S1 s1 p0 x m o LI A E0) as (x' & L3).
          exists [], x'. exact L3.
        - destruct (A1 E0) as [[D _] | [[D _] | [_ (a & hb' & st' & cap' & cts' & P' & Ha & Ha2 & Hcap3 & Hz & Hsub & Hrel & ->)]]];
            try discriminate.
          destruct (alloc_move_inv S1 s1 p0 x m o a hb' st' cap' cts' P' LI Hlt A Hfull Hb Hcap3 E0
                      Ha Ha2 Hz Hsub Hrel) as (s3 & x3 & L3).
          eauto. }
      destruct LI3 as (s3 & x3 & LI3).
      forward. unfold INV.
      Exists S3 Eacc s3 0 x3 (al_st (r_st (res_of s1 (q_pos (x_q S1)) m))).
      unfold LOCS, FR, GLOB; simpl app. entailer!!.
    + (* NGX_ERROR *)
      specialize (Kerr Hfull S3 HAL).
      unfold NGX_ERROR. forward_if; [|if_absurd].
      sep_apply Jn.
      forward_call (F, S3, @nil (val * Z), 500, tr ++ Eacc).
      forward. unfold BRK.
      Exists (Eacc ++ [EvClose 500 S3]) (@None xs) (default_val t_str) (default_val tushort).
      unfold LOCS, FR, GLOB, fin_at; simpl app. rewrite <- !app_assoc. entailer!!.
    + (* NGX_DECLINED *)
      assert (E0 : p_state (x_P S2) <> vl 0).
      { intro E0. destruct HAL as (A0 & _). destruct (A0 E0) as [D _]. discriminate. }
      assert (E3 : S3 = S2).
      { destruct HAL as (_ & A1). destruct (A1 E0) as [[_ ->] | [[D _] | [D _]]]; auto; discriminate. }
      subst S3. specialize (Kdec Hfull HAL).
      destruct AP as (_ & _ & _ & _ & Pins & Prs & _).
      unfold ptr_fields in Pins. apply Forall_inv in Pins.
      destruct Pins as [Rn | (k & Hk & Hrs)]; [exfalso; exact (Prs E0 Rn)|].
      unfold NGX_DECLINED. forward_if; [if_absurd|].
      assert (Hk2 : 0 <= k <= x_cap S2).
      { change (x_cap S2) with (x_cap S1). rewrite <- Hfull. exact Hk. }
      assert (Hc3 : 0 < x_cap S2 <= Int64.max_signed) by (split; assumption).
      eapply semax_pre; [|apply (long_block rec CONF t rd_msg rd_act F S0 mi gv tr hp pp S2 k Eacc INVA
                                   Hrs Hk2 Hc3 Hb Hlvl Kdec)].
      unfold LOCS, FR, GLOB; simpl app. entailer!!.
  - (* not full: the next read *)
    fold_focus req_focus_buf F S2 ltac:(fun H => unfold buf_at in H).
    forward. unfold INV.
    Exists S2 Eacc s1 p0 x (r_st (res_of s1 (q_pos (x_q S1)) m)).
    unfold LOCS, FR, GLOB; simpl app. entailer!!.
    apply Kmore. intro E. apply H. f_equal. exact E.
Qed.

End Alloc.
