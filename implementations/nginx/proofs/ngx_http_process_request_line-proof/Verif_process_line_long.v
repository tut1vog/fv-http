(** * ngx_http_process_request_line, part: post-too-long (lines
    1263-1271) *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_lemmas Verif_process_line_parts Verif_process_line_parts2
  Verif_process_line_parts3 Verif_process_line_focus Verif_process_line_focus2.

(** [if (rv == NGX_DECLINED) { ... }]. *)
Definition s_aldec := Eval cbv beta iota delta [sub s_allocif] in
  sub [Rgt; Rgt; Rgt; Rgt; Thn; Rgt; Rgt] s_allocif.

Set Printing Depth 300.
Section Long.
Context {Espec : OracleKind}.
Variable rec : list ev -> mpred.
Variable CONF : val -> globals -> mpred.
Variables (t : Z) (rd_msg rd_act : val) (F : fx) (S0 : xs) (mi : st) (gv : globals)
          (tr : list ev) (hp pp : val).
Local Notation Delta :=
  (func_tycontext f_ngx_http_process_request_line Vprog (Gprog rec CONF t rd_msg rd_act) nil).
Local Notation BRKA := (BRK rec CONF t rd_msg rd_act F S0 mi gv tr hp pp).

Lemma long_block S2 k Eacc Q :
  p_rs (x_P S2) = offset_val k (x_st S2) -> 0 <= k <= x_cap S2 ->
  0 < x_cap S2 <= Int64.max_signed -> isptr (x_st S2) ->
  0 <= f_lvl F <= Int64.max_unsigned ->
  RUN t rd_msg rd_act F S0 mi gv
    (Eacc ++ logif (f_lvl F) (EvLog 7 0 (gv ___stringlit_8)) ++ [EvFinalize 414 (too_long S2)])
    None ->
  semax Delta
    (PROPx [] (LOCALx (temp _rv (vl NGX_DECLINED) :: LOCS F gv hp pp)
      (SEPx (rec (tr ++ Eacc) :: REQ F S2 :: data_at_ Tsh t_str hp :: data_at_ Tsh tushort pp ::
             FR rec CONF F gv))))
    s_aldec (BR Q BRKA).
Proof.
  intros Hrs Hk Hcap Hb Hlvl K.
  unfold s_aldec, LOCS, FR, BR, GLOB. simpl app. abbreviate_semax.
  unfold NGX_DECLINED. forward_if; [|if_absurd].
  rewrite (req_focus_long F S2). unfold buf_at, conn_at, log_at, cts_at. Intros.
  assert_PROP (field_compatible (tarray tuchar (x_cap S2)) [] (x_st S2)) as FC by entailer!.
  rewrite Hrs. destruct (l_line (x_L S2)) as [ll ld] eqn:El.
  forward. forward. forward. forward.
  { entailer!. apply prop_right. apply sameblock_off; auto. }
  rewrite sub_pp_off by (auto; try lia; rep_lia).
  forward. forward.
  forward. forward. log_if_post (f_lvl F) (EvLog 7 0 (gv ___stringlit_8)).
  - forward. forward_call (Ers, 7, f_lg F, f_lvl F, q_act (x_q S2), 0, gv ___stringlit_8, msg8,
                          tr ++ Eacc).
    lvl_facts. rewrite logif_yes by lia. entailer!!.
  - forward. lvl_facts. rewrite logif_no by lia. rewrite app_nil_r. entailer!!.
  - assert (Hoff : off_of (x_st S2) (offset_val k (x_st S2)) = k).
    { destruct (x_st S2) eqn:Est; try contradiction. apply (off_of_offset _ k (x_cap S2)); auto.
      destruct FC as (_ & _ & SC & _). unfold size_compatible in SC. simpl sizeof in SC.
      rep_lia. }
    assert (RF := derives_refl (REQ F (too_long S2))).
    set (RHS := REQ F (too_long S2)) in RF at 2.
    rewrite (req_focus_long F (too_long S2)), REQrest_too_long in RF.
    unfold too_long, with_L, buf_at, conn_at, log_at, cts_at in RF.
    cbn [x_q x_hb x_st x_cap x_ctmo x_hdl x_L x_P l_line q_act q_err q_pos q_last q_cts] in RF.
    rewrite Hrs, Hoff in RF. subst RHS.
    sep_apply RF. clear RF.
    forward_call (F, too_long S2, @nil (val * Z), 414,
                  (tr ++ Eacc) ++ logif (f_lvl F) (EvLog 7 0 (gv ___stringlit_8))).
    { unfold junk. simpl. cancel. }
    forward. unfold BRK.
    Exists (Eacc ++ logif (f_lvl F) (EvLog 7 0 (gv ___stringlit_8)) ++ [EvFinalize 414 (too_long S2)])
           (@None xs) (default_val t_str) (default_val tushort).
    unfold LOCS, FR, GLOB, fin_at; simpl app. rewrite <- !app_assoc. entailer!!.
Qed.

End Long.
