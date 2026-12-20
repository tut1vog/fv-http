(** * VST proof: ngx_http_process_request_headers (nginx-1.31.10) *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require Import VST.msl.iter_sepcon.
From NginxFV Require LogFmt.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs PrhInv PrhFmt
  Verif_prh_a Verif_prh_b.
Local Open Scope logic.

Ltac tcs := solve [entailer!; first [apply isptr_is_pointer_or_null; auto | auto]].
Ltac fw := forward; try tcs.

Lemma add_vp_null' R : R |-- R * valid_pointer nullval.
Proof. rewrite <- (sepcon_emp R) at 1. apply sepcon_derives; [auto | apply valid_pointer_null]. Qed.

Lemma body_ngx_http_process_request_headers P :
  semax_body Vprog (Gprog P) f_ngx_http_process_request_headers
    (ngx_http_process_request_headers_spec P).
Proof.
  start_function.
  match goal with H : g_ok G |- _ => pose proof H as Gok;
    destruct H as (Rsh & Tne & WF & Tent & Hhh & Ci & Ci2 & Ci3 & FCm & Pr & Pc & Plg & Pmc & Ppool) end.
  rename H into Hgv.
  unfold conn_rep, conn_val, ev_rep. Intros rd rv pl er.
  match goal with Hc : conn_ok _ _ _ _ |- _ => rename Hc into Hco end.
  forward.
  forward.
  forward.
  forward_if.
  { (* rev->timedout: 408 *)
    forward.
    sep_apply (frame_open_gv P G gv _ngx_fmt_timed_out fmt_timed_out Hgv ltac:(fmt_in)).
    forward_call (LOG_INFO, g_lg G, 60, gv _ngx_fmt_timed_out, Ers, fmt_timed_out, l, g); try (match goal with |- semax _ _ _ _ => fail 1 | _ => first [solve [cancel] | solve [repeat split; auto; try rep_lia; try apply readable_Ers; first [apply fmt_timed_out_convs | apply fmt_too_large_convs | apply fmt_too_many_convs]]] end).
    sep_apply (frame_close_gv P G gv _ngx_fmt_timed_out fmt_timed_out Hgv ltac:(fmt_in)).
    forward.
    forward_call (G, S0, k, (g_r G, (rd, (rv, (g_lg G, (pl, (Vint (Int.repr 1), er)))))), 408, l ++ [EvLog LOG_INFO (gv _ngx_fmt_timed_out) LA0], g,
                  @nil val).
    { unfold pend_rep, cv_recv; simpl iter_sepcon; cbn [fst snd]. cancel. }
    Intros cv.
    forward.
    unfold prh_post. destruct H3 as [-> | ->]; [contradiction H; reflexivity|].
    simpl. Exists cv (s_cf S0). rewrite <- app_assoc. try rewrite Hgv. simpl. unfold ev_rep. entailer!. }
  assert (tmo = 0) by (destruct H3 as [-> | ->]; [auto | discriminate]). subst tmo.
  sep_apply (conn_fold P G rd rv pl er Hco). sep_apply (ev_fold G (vi 0)).
  unfold frame_rep, req_mem, req_fields, pfx_fields. rewrite Hgv. Intros.
  fw. fw. forward.
  { entailer!. match goal with |- context [Znth ?i ?l] =>
      replace (Znth i l) with (g_cmcf G) by (symmetry; exact Ci3) end.
    destruct FCm as (Pcm & _); apply isptr_is_pointer_or_null; auto. }
  match goal with |- context [Znth ?i ?l] =>
      replace (Znth i l) with (g_cmcf G) by (symmetry; exact Ci3) end.
  fw.
  forward_loop (INV P G S0 l g 0) break: (BRK P G S0 l g 0).
  { (* entry *)
    unfold INV. Exists (@nil itr) S0 true k. unfold loc, FRAME, req_mem, req_fields, pfx_fields, frame_rep.
    cbn [app]. rewrite app_nil_r. entailer!. }
  2: { (* after the loop *)
    unfold BRK, FRAME. Intros its fin. simpl app.
    destruct fin as [a S | S | ].
    - match goal with H : forall a Sx, _ <> _ |- _ => exfalso; eapply H; reflexivity end.
    - unfold fin_rep. Intros k'.
      assert (HA : sinv S /\ cf_ok G (s_cf S) /\ stale_ok G S)
        by first [assumption | split; [assumption | split; assumption]].
      unfold conn_rep, conn_val. Intros rd0 rv0 pl0 er0.
      forward_call (G, Some (S, k'), (g_r G, (rd0, (rv0, (g_lg G, (pl0, (g_ct G, er0)))))), l ++ evs_of its, g).
      Intros cv'. forward.
      unfold prh_post. simpl. Exists its (RAlive S). rewrite <- app_assoc.
      try rewrite Hgv. cbv iota.
      rewrite (prop_true_andp (sinv S /\ cf_ok G (s_cf S) /\ stale_ok G S)) by exact HA.
      entailer!.
      Exists k'. unfold conn_rep, conn_val. Exists rd0 rv0 pl0 er0.
      match goal with H : Some _ <> None -> _ |- _ => rewrite H by discriminate end. entailer!.
    - unfold fin_rep, gone_rep. Intros cv C.
      forward_call (G, @None (rs * Z), cv, l ++ evs_of its, g).
      { cancel. } Intros cv'. forward.
      unfold prh_post. simpl. Exists its RGone. rewrite <- app_assoc.
      try rewrite Hgv. Exists cv' C. entailer!. }
  (* the body *)
  unfold INV. Intros its S a k'.
  forward.
  unfold POSTCONDITION, MORE_COMMANDS, abbreviate in *. subst Delta.
  change (Ssequence partA partB) with (Ssequence partA partB).
  eapply semax_seq.
  { eapply semax_pre; [| exact (part_a P G S0 l g Gok its S a k' _ ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
                                    ltac:(assumption) ltac:(assumption) ltac:(assumption))].
    unfold FRAME, loc. cbn [app]. entailer!. }
  exact (part_b P G S0 l g Gok _).
Qed.
