(** * ngx_http_process_request_line, part: ngx_http_process_request_uri and
    the scheme (lines 1169-1176), then post-absolute-host *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_lemmas Verif_process_line_parts Verif_process_line_parts2
  Verif_process_line_okdefs Verif_process_line_focus Verif_process_line_host.

(** What the line fields, the fields ngx_http_process_request_uri may
    change and the scheme leave as they were. *)
Lemma keep_facts S m qu pl ux ars :
  let S' := schema_set (with_uri (line_set S m) qu pl ux ars) m in
  x_st S' = x_st S /\ x_cap S' = x_cap S /\ p_ver (x_P S') = p_ver (x_P S) /\
  l_srv (x_L S') = l_srv (x_L S) /\ p_state (x_P S') = p_state (x_P S).
Proof.
  unfold schema_set, with_uri, line_set, with_L, with_P.
  destruct (s_se m); repeat split; reflexivity.
Qed.

Lemma seq_BR {Espec : OracleKind} {CS : compspecs} Delta P c1 c2 Q B R :
  semax Delta P c1 (BR Q B) -> semax Delta Q c2 (BR R B) ->
  semax Delta P (Ssequence c1 c2) (BR R B).
Proof. intros H1 H2. eapply semax_seq; [|exact H2]. exact H1. Qed.

Ltac if_abs :=
  first [ exfalso; match goal with
                   | Hx : true = false |- _ => discriminate Hx
                   | Hx : false = true |- _ => discriminate Hx
                   end
        | if_absurd ].

Set Printing Depth 300.
Section Uri.
Context {Espec : OracleKind}.
Variable rec : list ev -> mpred.
Variable CONF : val -> globals -> mpred.
Variables (t : Z) (rd_msg rd_act : val) (F : fx) (S0 : xs) (mi : st) (gv : globals)
          (tr : list ev) (hp pp : val).
Local Notation Delta :=
  (func_tycontext f_ngx_http_process_request_line Vprog (Gprog rec CONF t rd_msg rd_act) nil).
Local Notation BRKA := (BRK rec CONF t rd_msg rd_act F S0 mi gv tr hp pp).

(** Inside the body of [if (rc == NGX_OK)]: the request is [S], the
    callees have recorded [Eacc], the locals [host] and [port] are not
    written yet. *)
Definition ok_at (S : xs) (Eacc : list ev) : environ -> mpred :=
  PROPx [] (LOCALx (LOCS F gv hp pp)
    (SEPx (rec (tr ++ Eacc) :: REQ F S :: data_at_ Tsh t_str hp :: data_at_ Tsh tushort pp ::
           FR rec CONF F gv))).

Lemma schema_step S m Eacc :
  schema_in S m -> isptr (x_st S) -> 0 < x_cap S <= Int64.max_signed ->
  semax Delta (ok_at S Eacc) s_schema (BR (ok_at (schema_set S m) Eacc) BRKA).
Proof.
  intros SI Hst Hcap.
  unfold s_schema, ok_at, LOCS, FR, BR, GLOB. simpl app. abbreviate_semax.
  rewrite (req_focus_schema F S). Intros.
  destruct SI as [(Hm & Hse) | (ss & se & Hms & Hme & Hss & Hse & Hle & Hcs)].
  - rewrite Hse. forward.
    forward_if.
    + exfalso. exact H.
    + forward. unfold ok_at, LOCS, FR, GLOB; simpl app.
      unfold schema_set. rewrite Hm. rewrite (req_focus_schema F S), Hse. entailer!!.
  - rewrite Hse. forward.
    forward_if.
    { cts_test S se. }
    + rewrite Hss. destruct (l_schema (x_L S)) as [l0 d0] eqn:El.
      forward. forward. forward. { entailer!. apply prop_right. apply sameblock_off; auto. }
      forward. forward.
      rewrite sub_pp_off by (auto; try lia; rep_lia).
      unfold ok_at, LOCS, FR, GLOB; simpl app.
      rewrite (req_focus_schema F (schema_set S m)), REQrest_schema_set.
      unfold schema_set. rewrite Hme, Hms. unfold with_L, cts_at.
      cbn [x_L x_P x_q x_st x_cap l_schema off]. rewrite Hss, Hse.
      entailer!!.
    + exfalso. match goal with Hx : _ = nullval |- _ => destruct (x_st S); try contradiction; discriminate Hx end.
Qed.

Lemma uri_block S m ver Eacc sb :
  (forall E fin, Ok F gv S m ver E fin -> RUN t rd_msg rd_act F S0 mi gv (Eacc ++ E) fin) ->
  uri_in S m -> schema_in S m -> host_in S m -> hdr_buf S sb -> len_ok (line_set S m) ->
  isptr (x_st S) -> 0 < x_cap S <= Int64.max_signed ->
  p_ver (x_P S) = vl ver -> 0 <= ver <= Int64.max_unsigned ->
  (exists sl sd, l_srv (x_L S) = (vl sl, sd)) ->
  isptr (f_pool F) -> p_state (x_P S) = vl 0 -> 0 <= f_lvl F <= Int64.max_unsigned ->
  semax Delta (ok_at (line_set S m) Eacc)
    (Ssequence s_uri (Ssequence s_schema s_hn)) (BR FF BRKA).
Proof.
  intros K (u & s & xb & ast & ext & Hs & Hu & Hcu & Hus & Hue & Hsub & Hcx & Hqu & Hem & Hux &
            Has & Hargs & Hz0 & Hnorm) SI HI Hbuf Hlen Hst Hcap Hver Hvr Hsrv Hpool Hst0 Hlvl.
  unfold s_uri, ok_at, LOCS, FR, BR, GLOB. simpl app. abbreviate_semax.
  forward_call (F, line_set S m, u, s, xb, s_cx m, s_qu m, s_em m, ast, ext, tr ++ Eacc, gv).
  Intros vret. destruct vret as [[[[rc qu'] pl'] ux'] ars']. cbn [fst snd] in *.
  destruct H as [-> | ->].
  2: { simpl (NGX_ERROR =? NGX_OK). unfold NGX_ERROR. forward_if; [|if_abs].
       forward. unfold BRK.
       Exists (Eacc ++ [EvUri (line_set S m) (-1)]) (@None xs) (default_val t_str)
              (default_val tushort).
       unfold LOCS, FR, GLOB, fin_at; simpl app. rewrite <- !app_assoc. entailer!!.
       apply K. apply ok_uri_error. unfold NGX_OK. lia. }
  simpl (NGX_OK =? NGX_OK). unfold NGX_OK. forward_if; [if_abs|].
  set (S1 := with_uri (line_set S m) qu' pl' ux' ars').
  set (Eacc' := Eacc ++ [EvUri (line_set S m) 0]).
  pose proof (keep_facts S m qu' pl' ux' ars') as KF. cbv zeta in KF. fold S1 in KF.
  destruct KF as (Kst & Kcap & Kver & Ksrv & Kstate).
  apply (seq_BR _ _ _ _ (ok_at (schema_set S1 m) Eacc') BRKA FF).
  - eapply semax_pre; [|apply (schema_step S1 m Eacc' SI Hst Hcap)].
    unfold ok_at, LOCS, FR, GLOB; simpl app. subst Eacc'. rewrite app_assoc. entailer!!.
  - eapply semax_pre; [|apply (host_block rec CONF t rd_msg rd_act F S0 mi gv tr hp pp
                                 (schema_set S1 m) m ver Eacc' [] (default_val t_str) sb)].
    + unfold ok_at, LOCS, FR, GLOB, junk; simpl app. simpl map. simpl fold_right_sepcon.
      rewrite !data_at__eq. entailer!!.
    + intros E fin Hh. subst Eacc'. rewrite <- app_assoc. apply K. apply (ok_uri _ _ _ _ _ qu' pl' ux' ars'). exact Hh.
    + apply host_in_keep. exact HI.
    + rewrite Kst. exact Hst.
    + rewrite Kcap. exact Hcap.
    + rewrite Kver. exact Hver.
    + exact Hvr.
    + rewrite Ksrv. exact Hsrv.
    + exact Hpool.
    + rewrite Kstate. exact Hst0.
    + exact Hlvl.
    + apply hdr_buf_keep. exact Hbuf.
    + apply len_ok_keep. exact Hlen.
Qed.

End Uri.
