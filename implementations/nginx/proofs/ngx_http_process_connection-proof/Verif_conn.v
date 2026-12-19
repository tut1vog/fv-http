(** * VST proof: ngx_http_process_connection (nginx-1.31.10 src/http/ngx_http_request.c:1919) *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import LibcGeneral SpecStrn StrnLemmas HdrModel HdrDefs HdrLemmas
  ngx_http_header_handlers.
Local Open Scope logic.

Lemma body_ngx_http_process_connection {XR : Type} (Rq : XR -> mpred) :
  semax_body Vprog (Gprog Rq) f_ngx_http_process_connection ngx_http_process_connection_spec.
Proof.
  start_function.
  rename H into FCh, H0 into FCes, H1 into Hoff, H2 into Hz.
  assert_PROP (field_compatible treq (DOT _headers_in DOT _connection_type) r) as FCr' by entailer!.
  pose proof (fc_root _ _ _ FCr') as FCr.
  forward_call (r, h, off, es).
  forward_if; [discriminate |].
  forward.
  unfold lit.
  forward_call (shv, vd, vb, Ers, gv ___stringlit_2, s_close ++ [Byte.zero], 4).
  { split; [cbv; discriminate |]. unfold s_close, str. simpl.
    repeat constructor; unfold needle_ok; simpl; rewrite Byte.signed_repr; rep_lia. }
  change (sublist 0 (4 + 1) (s_close ++ [Byte.zero])) with s_close.
  assert_PROP (isptr vd) as Pvd by entailer!.
  forward_if (PROP () LOCAL (temp _r r; temp _h h; gvars gv)
    SEP (data_at shv (tarray tuchar (Zlength vb)) (map Vubyte vb) vd;
         data_at Ers (tarray tschar (Zlength (s_close ++ [Byte.zero])))
           (map Vbyte (s_close ++ [Byte.zero])) (gv ___stringlit_2);
         cells (slot r off) (map fst es ++ [h]); hashes es;
         field_at shv telt (DOT _value DOT _data) vd h;
         field_at Tsh treq (DOT _headers_in DOT _connection_type) (conn_type vb ct) r;
         data_at Ers (tarray tschar (Zlength (s_keep_alive ++ [Byte.zero])))
           (map Vbyte (s_keep_alive ++ [Byte.zero])) (gv ___stringlit_3))).
  { try apply andp_left2. rewrite !sepcon_assoc. apply found_tc_frame; auto. }
  - apply found_isptr_has in H0.
    forward. unfold conn_type. rewrite H0. entailer!.
  - apply found_null_has in H0; auto.
    forward.
    forward_call (shv, vd, vb, Ers, gv ___stringlit_3, s_keep_alive ++ [Byte.zero], 9).
    { split; [cbv; discriminate |]. unfold s_keep_alive, str. simpl.
      repeat constructor; unfold needle_ok; simpl; rewrite Byte.signed_repr; rep_lia. }
    change (sublist 0 (9 + 1) (s_keep_alive ++ [Byte.zero])) with s_keep_alive.
    forward_if.
    { try apply andp_left2. rewrite !sepcon_assoc. apply found_tc_frame; auto. }
    + apply found_isptr_has in H1.
      forward. unfold conn_type. rewrite H0, H1. entailer!.
    + apply found_null_has in H1; auto.
      forward. unfold conn_type. rewrite H0, H1. entailer!.
  - forward. unfold lit. entailer!.
Qed.
