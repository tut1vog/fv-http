(** * VST proof: ngx_http_process_unique_header_line (nginx-1.31.10 src/http/ngx_http_request.c:1842) *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
From NginxFV Require Import HdrDefs HdrLemmas ngx_http_header_handlers.
Local Open Scope logic.

Lemma body_ngx_http_process_unique_header_line {XR : Type} (Rq : XR -> mpred) :
  semax_body Vprog (Gprog Rq) f_ngx_http_process_unique_header_line
    (ngx_http_process_unique_header_line_spec Rq).
Proof.
  start_function.
  rewrite (lit_cstring gv _ _ s_dup_fmt_nz).
  rename H into FCr, H0 into FCh, H1 into Hoff, H2 into PNlg, H3 into Hq. destruct shh as [shk shv], shqq as [shq shqv]; simpl fst in *; simpl snd in *.
  forward.
  assert (E : force_val (sem_binary_operation' Oadd (tptr tschar) tulong
                    (eval_cast (tptr (Tstruct _ngx_http_headers_in_s noattr))
                       (tptr tschar) (eval_field treq _headers_in r)) (vl off)) = slot r off).
  { unfold slot, field_address. rewrite if_true by auto with field_compatible.
    assert (Pr : isptr r) by auto with field_compatible.
    destruct r; try contradiction. unfold eval_field, eval_cast. simpl.
    unfold sem_add_ptr_long. simpl.
    rewrite Ptrofs.mul_commut, Ptrofs.mul_one. unfold Ptrofs.of_int64.
    rewrite Int64.unsigned_repr by rep_lia. reflexivity. }
  rewrite E. clear E.
  forward.
  { assert (is_pointer_or_null q) by (destruct Hq as [-> | F]; [simpl; auto |];
      apply isptr_is_pointer_or_null; auto with field_compatible).
    entailer!. }
  forward_if.
  - (* the tc of q == NULL *)
    destruct (eq_dec q nullval) as [-> | Nq].
    + entailer!.
    + destruct Hq as [Hq | FCq]; [contradiction|].
      apply denote_tc_test_eq_split; [| apply valid_pointer_zero64; auto].
      pose proof (hash_valid shq qh q SH2).
      auto 50 with valid_pointer.
  - (* first *)
    subst q. rewrite if_true by auto.
    forward.
    rewrite nx_field_.
    forward.
    forward.
    rewrite if_true by auto. rewrite <- nx_field, <- (lit_cstring gv _ _ s_dup_fmt_nz). entailer!.
  - (* duplicate *)
    rewrite if_false by auto. Intros.
    destruct Hq as [Hq | FCq]; [contradiction|].
    forward.
    forward.
    forward.
    forward.
    forward_call (7, lg, 0, gv ___stringlit_1, Ers, s_dup_fmt, key_vs shk h hkd hkb, val_vs shv h hvd hvb,
                  key_vs shq q qkd qkb, val_vs shqv q qvd qvb).
    forward_call (r, 400, FmUnique r h off q shc c lg shk shv hkd hkb hvd hvb shq shqv qh qkd qkb qvd qvb, x, l, g).
    { simpl fm_rep. unfold unique_mem. rewrite if_false by auto. unfold vrep, key_vs, val_vs; simpl.
      cancel. }
    Intros cv.
    forward.
    rewrite !if_false by auto. rewrite <- (lit_cstring gv _ _ s_dup_fmt_nz). Exists cv. entailer!.
Qed.
