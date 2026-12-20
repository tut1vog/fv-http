(** * ngx_http_close_request, ngx_http_finalize_request: the contracts without pool memory

    [ngx_http_close_request_spec] and [ngx_http_finalize_request_spec]
    (PrhDefs.v) take, with the request, a list [ps] of elements that
    ngx_list_push returned and the caller has not stored: both end in
    ngx_http_free_request, which destroys the request's pool.  A caller
    that holds no such element calls them with [ps = []].  The contracts
    below have no list; they are the form the callers without pool memory
    assume, and they follow from the contracts with the list
    ([funspec_sub], the list instantiated as empty). *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs.
Local Open Scope logic.

Definition ngx_http_finalize_request_nolist_spec (P : rp) :=
 DECLARE _ngx_http_finalize_request
  WITH G : gl, S : rs, k : Z, cv : reptype tconn, rc : Z, l : list ev, g : gname
  PRE [ tptr treq, tlong ]
    PROP (Int64.min_signed <= rc <= Int64.max_signed)
    PARAMS (g_r G; vl rc)
    SEP (req_mem P G S k; data_at Tsh tconn cv (g_c G); RF P (cv_recv cv); ghost_var gsh1 l g)
  POST [ tvoid ]
    EX cv' : reptype tconn,
    PROP () RETURN ()
    SEP (data_at Tsh tconn cv' (g_c G); ghost_var gsh1 (l ++ [EvFinalize rc]) g).

Definition ngx_http_close_request_nolist_spec (P : rp) :=
 DECLARE _ngx_http_close_request
  WITH G : gl, S : rs, k : Z, cv : reptype tconn, rc : Z, l : list ev, g : gname
  PRE [ tptr treq, tlong ]
    PROP (Int64.min_signed <= rc <= Int64.max_signed)
    PARAMS (g_r G; vl rc)
    SEP (req_mem P G S k; data_at Tsh tconn cv (g_c G); RF P (cv_recv cv); ghost_var gsh1 l g)
  POST [ tvoid ]
    EX cv' : reptype tconn,
    PROP () RETURN ()
    SEP (data_at Tsh tconn cv' (g_c G); ghost_var gsh1 (l ++ [EvClose rc]) g).

Lemma pend_rep_nil : pend_rep [] = emp.
Proof. reflexivity. Qed.

Theorem finalize_nolist_sub P :
  funspec_sub (snd (ngx_http_finalize_request_spec P)) (snd (ngx_http_finalize_request_nolist_spec P)).
Proof.
  do_funspec_sub.
  destruct w as [[[[[[G0 S1] k1] cv1] rc1] l1] g1].
  Intros.
  Exists (G0, S1, k1, cv1, rc1, l1, g1, @nil val) (emp : mpred).
  rewrite pend_rep_nil.
  apply andp_right.
  - entailer!.
  - apply prop_right. intro rho'. Intros cv'. Exists cv'. entailer!!.
Qed.

Theorem close_nolist_sub P :
  funspec_sub (snd (ngx_http_close_request_spec P)) (snd (ngx_http_close_request_nolist_spec P)).
Proof.
  do_funspec_sub.
  destruct w as [[[[[[G0 S1] k1] cv1] rc1] l1] g1].
  Intros.
  Exists (G0, S1, k1, cv1, rc1, l1, g1, @nil val) (emp : mpred).
  rewrite pend_rep_nil.
  apply andp_right.
  - entailer!.
  - apply prop_right. intro rho'. Intros cv'. Exists cv'. entailer!!.
Qed.
