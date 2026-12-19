(** * ngx_http_process_request_line, part: post-absolute-host, an invalid
    host (lines 1185-1195: 400, or 500 when the allocation failed) *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_lemmas Verif_process_line_parts Verif_process_line_parts2
  Verif_process_line_hostdefs.

Set Printing Depth 300.
Section HostErr.
Context {Espec : OracleKind}.
Variable rec : list ev -> mpred.
Variable CONF : val -> globals -> mpred.
Variables (t : Z) (rd_msg rd_act : val) (F : fx) (S0 : xs) (mi : st) (gv : globals)
          (tr : list ev) (hp pp : val).
Local Notation Delta :=
  (func_tycontext f_ngx_http_process_request_line Vprog (Gprog rec CONF t rd_msg rd_act) nil).
Local Notation BRKA := (BRK rec CONF t rd_msg rd_act F S0 mi gv tr hp pp).

Lemma host_tail_err S m ver hs he sh q Eacc X :
  (forall E fin, Host F gv S m ver E fin -> RUN t rd_msg rd_act F S0 mi gv (Eacc ++ E) fin) ->
  s_hs m = PAt hs -> s_he m = PAt he -> sublist hs he (q_cts (x_q S)) = map Vubyte sh ->
  vh_ret (host_model (bytes sh)) 0 q = NGX_ERROR ->
  semax Delta (htail_pre rec CONF F gv tr hp pp S hs he sh q Eacc X) s_htail
    (BR (host_post rec CONF F gv tr hp pp S hs he sh Eacc X) BRKA).
Proof.
  intros K Hms Hme Hsub Rer.
  unfold s_htail, htail_pre, LOCS, FR, BR, GLOB. simpl app. abbreviate_semax.
  rewrite Rer. unfold NGX_ERROR.
  forward_if; [if_absurd|].
  forward_if; [|if_absurd].
  forward_call (F, S, X ++ vh_junk (host_model (bytes sh)) q, 500, tr ++ Eacc).
  forward. unfold BRK.
  Exists (Eacc ++ [EvClose 500 S]) (@None xs)
         (vh_host (host_model (bytes sh)) (he - hs) (offset_val hs (x_st S)) 0 q)
         (vh_port (host_model (bytes sh)) 0 q Vundef).
  unfold LOCS, FR, GLOB, fin_at; simpl app. rewrite <- !app_assoc. entailer!!.
  apply K. eapply host_error; eauto.
Qed.

Lemma host_tail_dec S m ver hs he sh q Eacc X :
  (forall E fin, Host F gv S m ver E fin -> RUN t rd_msg rd_act F S0 mi gv (Eacc ++ E) fin) ->
  s_hs m = PAt hs -> s_he m = PAt he -> sublist hs he (q_cts (x_q S)) = map Vubyte sh ->
  vh_ret (host_model (bytes sh)) 0 q = NGX_DECLINED ->
  0 <= f_lvl F <= Int64.max_unsigned ->
  semax Delta (htail_pre rec CONF F gv tr hp pp S hs he sh q Eacc X) s_htail
    (BR (host_post rec CONF F gv tr hp pp S hs he sh Eacc X) BRKA).
Proof.
  intros K Hms Hme Hsub Rde Hlvl.
  unfold s_htail, htail_pre, LOCS, FR, BR, GLOB. simpl app. abbreviate_semax.
  rewrite Rde. unfold NGX_DECLINED.
  forward_if; [|if_absurd].
  unfold REQ at 1, REQL at 1, conn_at, log_at. simpl fold_right_sepcon. Intros.
  forward. forward.
  log_if_post (f_lvl F) (EvLog 7 0 (gv ___stringlit_6)).
  - forward. forward_call (Ers, 7, f_lg F, f_lvl F, q_act (x_q S), 0, gv ___stringlit_6, msg6,
                          tr ++ Eacc).
    lvl_facts. rewrite logif_yes by lia. entailer!!.
  - forward. lvl_facts. rewrite logif_no by lia. rewrite app_nil_r. entailer!!.
  - fold_req F S ltac:(fun H => unfold conn_at, log_at in H).
    forward_call (F, S, X ++ vh_junk (host_model (bytes sh)) q, 400,
                  (tr ++ Eacc) ++ logif (f_lvl F) (EvLog 7 0 (gv ___stringlit_6))).
    forward. unfold BRK.
    Exists (Eacc ++ logif (f_lvl F) (EvLog 7 0 (gv ___stringlit_6)) ++ [EvFinalize 400 S])
           (@None xs)
           (vh_host (host_model (bytes sh)) (he - hs) (offset_val hs (x_st S)) 0 q)
           (vh_port (host_model (bytes sh)) 0 q Vundef).
    unfold LOCS, FR, GLOB, fin_at; simpl app. rewrite <- !app_assoc. entailer!!.
    apply K. eapply host_declined; eauto.
Qed.

End HostErr.
