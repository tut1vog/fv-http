(** * ngx_http_process_request_line (nginx-1.31.10): the contract proved

    The body, over the parts proved in the other files: the timeout
    (post-timeout), the loop ([Verif_process_line_iter.iter_block]) and
    ngx_http_run_posted_requests. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_lemmas Verif_process_line_parts Verif_process_line_parts2
  Verif_process_line_focus Verif_process_line_focus2 Verif_process_line_uri
  Verif_process_line_iter.

(** [r->connection], [*c], [*rev] and [*c->log] (lines 1124-1133). *)
Definition ixM : list nat := [0; 31; 32; 33]%nat.

Lemma req_focus_main F S :
  REQ F S = (fat Tsh t_req (DOT _connection) (f_c F) (f_r F) * conn_at F S * ev_at F S *
             log_at F (q_act (x_q S)) * REQrest ixM F S)%logic.
Proof. prove_focus ixM. Qed.

Lemma REQrest_ctmo_main F S z : REQrest ixM F (with_ctmo S z) = REQrest ixM F S.
Proof. unfold with_ctmo. rest_eq ixM. Qed.

Ltac ra_triv := intros; apply andp_left2; first [apply derives_refl | apply FF_left].

Set Printing Depth 300.
Section Main.
Variable rec : list ev -> mpred.
Variable CONF : val -> globals -> mpred.
Variables (t : Z) (rd_msg rd_act : val).

Theorem body_ngx_http_process_request_line :
  semax_body Vprog (Gprog rec CONF t rd_msg rd_act) f_ngx_http_process_request_line
    (process_line_spec rec CONF t rd_msg rd_act).
Proof.
  start_function.
  match goal with Hx : line_inv _ _ _ _ _ _ |- _ => rename Hx into LI end.
  match goal with Hx : 0 <= f_lvl F <= _ |- _ => rename Hx into Hlvl end.
  match goal with Hx : 0 <= f_etmo F <= _ |- _ => rename Hx into Hetmo end.
  match goal with Hx : isptr (f_pool F) |- _ => rename Hx into Hpool end.
  rewrite (req_focus_main F S0). unfold conn_at, ev_at, log_at. unfold GLOB.
  simpl fold_right_sepcon. Intros.
  forward. forward. forward.
  forward_if.
  - (* rev->timedout: post-timeout *)
    assert (Et : (f_etmo F =? 0) = false) by (apply Z.eqb_neq; exact H').
    forward. forward.
    log_if_post (f_lvl F) (EvLog 7 110 (gv ___stringlit_5)).
    + forward.
      forward_call (Ers, 7, f_lg F, f_lvl F, q_act (x_q S0), 110, gv ___stringlit_5, msg5, tr).
      lvl_facts. rewrite logif_yes by lia. entailer!!.
    + forward. lvl_facts. rewrite logif_no by lia. rewrite app_nil_r. entailer!!.
    + forward.
      assert (RF := derives_refl (REQ F (with_ctmo S0 1))).
      set (RHS := REQ F (with_ctmo S0 1)) in RF at 2.
      rewrite (req_focus_main F (with_ctmo S0 1)), REQrest_ctmo_main in RF.
      unfold conn_at, ev_at, log_at, with_ctmo in RF.
      cbn [x_q x_hb x_st x_cap x_ctmo x_hdl x_L x_P] in RF. subst RHS.
      change (Vint (Int.repr 1)) with (vi 1).
      sep_apply RF. clear RF.
      forward_call (F, with_ctmo S0 1, @nil (val * Z), 408,
                    tr ++ logif (f_lvl F) (EvLog 7 110 (gv ___stringlit_5))).
      { unfold junk. simpl. cancel. }
      forward.
      Exists (logif (f_lvl F) (EvLog 7 110 (gv ___stringlit_5)) ++ [EvClose 408 (with_ctmo S0 1)])
             (@None xs).
      unfold fin_at, GLOB. simpl fold_right_sepcon. rewrite <- app_assoc. entailer!!.
      unfold Main. rewrite Et. auto.
  - (* the loop *)
    assert (Et : (f_etmo F =? 0) = true).
    { apply Z.eqb_eq. apply (f_equal Int.unsigned) in H.
      rewrite Int.unsigned_repr in H by rep_lia. exact H. }
    forward.
    change (Vlong (Int64.repr (Int.signed (Int.neg (Int.repr 2))))) with (vl NGX_AGAIN).
    fold_focus req_focus_main F S0 ltac:(fun H => unfold conn_at, ev_at, log_at in H).
    apply semax_seq with (Q := BRK rec CONF t rd_msg rd_act F S0 m gv tr v_host v_port).
    + apply semax_pre with (P' := INV rec CONF t rd_msg rd_act F S0 m o gv tr v_host v_port);
        [|apply semax_loop with (Q' := INV rec CONF t rd_msg rd_act F S0 m o gv tr v_host v_port)].
      * unfold INV. Exists S0 (@nil ev) s p0 x m.
        unfold LOCS, FR, GLOB; simpl app. rewrite app_nil_r. entailer!!.
        intros E2 fin HRn. exact HRn.
      * eapply semax_post;
          [| | | |apply (iter_block rec CONF t rd_msg rd_act F S0 m o gv tr v_host v_port Hlvl Hpool)].
        -- ra_triv.
        -- ra_triv.
        -- ra_triv.
        -- ra_triv.
      * eapply semax_post; [| | | |apply semax_skip]; ra_triv.
    + subst MORE_COMMANDS. unfold abbreviate.
      unfold BRK, LOCS, FR, GLOB; simpl app. Intros E fin hv pw.
      match goal with Hx : RUN _ _ _ _ _ _ _ _ _ |- _ => rename Hx into HRn end.
      forward_call (f_c F, tr ++ E).
      assert (KM : Main t rd_msg rd_act F gv S0 m (E ++ [EvPosted]) fin).
      { unfold Main. rewrite Et. exists E. split; [exact HRn | reflexivity]. }
      Exists (E ++ [EvPosted]) fin.
      unfold GLOB. simpl fold_right_sepcon. rewrite <- app_assoc. entailer!!.
Qed.

End Main.
