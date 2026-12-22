(** * VST proof: ngx_http_process_proxy_connection (nginx-1.31.10 src/http/ngx_http_request.c:1938) (IV56) *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
From NginxFV Require Import HdrDefs HdrLemmas ngx_http_header_handlers.
Local Open Scope logic.

Lemma body_ngx_http_process_proxy_connection {XR : Type} (Rq : XR -> mpred) :
  semax_body Vprog (Gprog Rq) f_ngx_http_process_proxy_connection
    (ngx_http_process_proxy_connection_spec Rq).
Proof.
  start_function.
  rewrite (lit_cstring gv _ _ s_px_fmt_nz).
  rename H into PNlg, H0 into Hhv, H1 into Hoff.
  forward.
  forward_if (hv < 2000).
  - (* HTTP/2.0 or later *)
    rewrite !Int64.unsigned_repr in H by rep_lia.
    forward. forward.
    forward_call (7, lg, 0, gv ___stringlit_4, Ers, s_px_fmt).
    forward_call (r, 400, FmProxy r hv shc c lg, x, l, g).
    { simpl fm_rep. unfold proxy_mem. cancel. }
    Intros cv.
    forward.
    replace (2000 <=? hv) with true by (symmetry; apply Z.leb_le; lia).
    rewrite <- (lit_cstring gv _ _ s_px_fmt_nz). Exists cv. entailer!.
  - forward. entailer!. rewrite !Int64.unsigned_repr in H by rep_lia. exact H.
  - forward.
    replace (2000 <=? hv) with false by (symmetry; apply Z.leb_gt; lia).
    rewrite <- (lit_cstring gv _ _ s_px_fmt_nz). entailer!.
Qed.
