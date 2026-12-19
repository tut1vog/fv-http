(** * ngx_http_process_request_line, part: post-parse-errors (lines
    1235-1250) *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_lemmas Verif_process_line_parts Verif_process_line_parts2.

Section Err.
Context {Espec : OracleKind}.
Variable rec : list ev -> mpred.
Variable CONF : val -> globals -> mpred.
Variables (t : Z) (rd_msg rd_act : val) (F : fx) (S0 : xs) (mi : st) (gv : globals)
          (tr : list ev) (hp pp : val).
Local Notation Delta :=
  (func_tycontext f_ngx_http_process_request_line Vprog (Gprog rec CONF t rd_msg rd_act) nil).
Local Notation BRKA := (BRK rec CONF t rd_msg rd_act F S0 mi gv tr hp pp).

Definition err_pre (P : list Prop) (S : xs) (rc : Z) (Eacc : list ev) : environ -> mpred :=
  PROPx P (LOCALx (temp _rc (vl rc) :: LOCS F gv hp pp)
    (SEPx (rec (tr ++ Eacc) :: REQ F S :: data_at_ Tsh t_str hp :: data_at_ Tsh tushort pp ::
           FR rec CONF F gv))).

Lemma err_block S rc Eacc :
  (rc <> NGX_AGAIN ->
   RUN t rd_msg rd_act F S0 mi gv
     (Eacc ++ logif (f_lvl F) (EvLog 7 0 (client_msg gv rc)) ++ [EvFinalize (code_of rc) S]) None) ->
  (rc <> NGX_AGAIN -> 10 <= rc <= 13) -> Int64.min_signed <= rc <= Int64.max_signed ->
  0 <= f_lvl F <= Int64.max_unsigned ->
  semax Delta (err_pre [] S rc Eacc) s_errif
    (BR (err_pre [rc = NGX_AGAIN] S rc Eacc) BRKA).
Proof.
  intros K Hr Hrr Hlvl.
  unfold s_errif, err_pre, LOCS, FR, BR, GLOB. simpl app. abbreviate_semax.
  forward_if.
  2: { forward. entailer!!. apply Int64.same_if_eq in H. apply (f_equal Int64.signed) in H.
       change (Int.signed (Int.neg (Int.repr 2))) with (-2) in H.
       rewrite !Int64.signed_repr in H by rep_lia. exact H. }
  assert (Na : rc <> NGX_AGAIN).
  { intro E. subst rc. apply H. reflexivity. }
  specialize (Hr Na). specialize (K Na).
  unfold REQ at 1, REQL at 1, conn_at, log_at. simpl fold_right_sepcon. Intros.
  forward. forward.
  log_if_post (f_lvl F) (EvLog 7 0 (client_msg gv rc)).
  - forward. assert (0 <= rc - 10 < 4) by lia. forward.
    { entailer!. rewrite client_msg_znth by lia. unfold client_msg.
      repeat match goal with |- context [if ?b then _ else _] => destruct b end; auto. }
    rewrite client_msg_znth by lia. lvl_facts.
    assert (rc = 10 \/ rc = 11 \/ rc = 12 \/ rc = 13) as [-> | [-> | [-> | ->]]] by lia;
      cbn [client_msg Z.eqb Pos.eqb].
    + forward_call (Ers, 7, f_lg F, f_lvl F, q_act (x_q S), 0, gv ___stringlit_4, msg4, tr ++ Eacc).
      rewrite logif_yes by lia. entailer!!.
    + forward_call (Ers, 7, f_lg F, f_lvl F, q_act (x_q S), 0, gv ___stringlit_3, msg3, tr ++ Eacc).
      rewrite logif_yes by lia. entailer!!.
    + forward_call (Ers, 7, f_lg F, f_lvl F, q_act (x_q S), 0, gv ___stringlit_2, msg2, tr ++ Eacc).
      rewrite logif_yes by lia. entailer!!.
    + forward_call (Ers, 7, f_lg F, f_lvl F, q_act (x_q S), 0, gv ___stringlit_1, msg1, tr ++ Eacc).
      rewrite logif_yes by lia. entailer!!.
  - forward. lvl_facts. rewrite logif_no by lia. rewrite app_nil_r. entailer!!.
  - fold_req F S ltac:(fun H => unfold conn_at, log_at in H).
    assert (Jn : emp |-- junk []) by (unfold junk; simpl; auto).
    sep_apply Jn.
    forward_if (PROP () LOCAL (temp _r (f_r F); temp _c (f_c F); temp _rev (f_rev F);
                               lvar _port tushort pp; lvar _host t_str hp; gvars gv)
      SEP (rec ((tr ++ Eacc) ++ logif (f_lvl F) (EvLog 7 0 (client_msg gv rc)) ++
                [EvFinalize (code_of rc) S]);
           data_at_ Tsh t_str hp; data_at_ Tsh tushort pp; func_ptr' (recv_spec rec) (f_fp F); CONF (f_sc F) gv;
           fold_right_sepcon (GLOB gv))).
    + forward_call (F, S, @nil (val * Z), 505, (tr ++ Eacc) ++ logif (f_lvl F) (EvLog 7 0 (client_msg gv rc))).
      assert (rc = 12) by (apply Int64.same_if_eq in H0; apply (f_equal Int64.signed) in H0;
                           rewrite !Int64.signed_repr in H0 by rep_lia; exact H0).
      subst rc. unfold GLOB; simpl fold_right_sepcon. rewrite <- app_assoc. entailer!!.
    + forward_call (F, S, @nil (val * Z), 400, (tr ++ Eacc) ++ logif (f_lvl F) (EvLog 7 0 (client_msg gv rc))).
      assert (rc <> 12) by (intro E; subst rc; apply H0; reflexivity).
      unfold code_of. rewrite (proj2 (Z.eqb_neq _ _) H1).
      unfold GLOB; simpl fold_right_sepcon. rewrite <- app_assoc. entailer!!.
    + forward. unfold BRK.
      Exists (Eacc ++ logif (f_lvl F) (EvLog 7 0 (client_msg gv rc)) ++ [EvFinalize (code_of rc) S])
             (@None xs) (default_val t_str) (default_val tushort).
      unfold LOCS, FR, GLOB, fin_at; simpl app. simpl fold_right_sepcon. Intros.
      rewrite <- !app_assoc. entailer!!.
Qed.

End Err.
