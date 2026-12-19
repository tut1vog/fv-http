(** * ngx_http_request_body_chunked_filter: the inner loop *)
Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import RbLib SpecChunked VerifLib RbModel RbModelChunked ngx_http_request_body_filters
  RbDefs RbSpecDiscard RbSpecChunked Verif_rb_ck_defs Verif_rb_ck_inner.
Local Open Scope logic.

Section P.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.
Context {Espec : OracleKind}.

Lemma iloop_part a i vout :
  aok a i -> ini_ok a i -> a_hasin a = true ->
  semax (Delta_ck ST PASSED) (IINV ST PASSED a i vout) iloop
    (overridePost (IBRK ST PASSED a i vout) (RETck ST a)).
Proof.
  intros HA Hini Hh. rewrite iloop_eq.
  apply semax_loop with (Q' := IINV ST PASSED a i vout).
  - apply ibody_part; auto.
  - eapply semax_post; [| | | | apply semax_skip]; intros; simpl_ret_assert;
      first [apply andp_left2, derives_refl | apply andp_left2, FF_left].
Qed.
End P.
