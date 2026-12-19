(** * ngx_http_process_request_line: the properties of the ideal, read off
    the contract

    No C here.  [Verif_process_line.body_ngx_http_process_request_line]
    proves that the events the callees record and the state left are as
    [Main] says ([Run], [Ok], [Host], [Next]).  Each theorem below is one
    property of nginx/ngx_http_process_request_line-ideal, stated on those
    relations and on the parser's model. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require SpecRequestLineProps.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_lemmas Verif_process_line_okdefs Verif_process_line_oklemmas.

Section Props.
Variables (t : Z) (rd_msg rd_act : val) (F : fx) (gv : globals).

(** post-timeout: with rev->timedout set, the log line (when the level
    admits it), c->timedout = 1 and ngx_http_close_request(r, 408); no
    other callee runs, so nothing is read. *)
Theorem P_timeout S0 m E fin :
  f_etmo F <> 0 -> Main t rd_msg rd_act F gv S0 m E fin ->
  E = logif (f_lvl F) (EvLog 7 110 (gv ___stringlit_5)) ++ [EvClose 408 (with_ctmo S0 1)] /\
  fin = None.
Proof.
  unfold Main. intros H. destruct (f_etmo F =? 0) eqn:E0.
  - apply Z.eqb_eq in E0. contradiction.
  - auto.
Qed.

(** Otherwise: the loop, then ngx_http_run_posted_requests. *)
Theorem P_loop S0 m E fin :
  f_etmo F = 0 -> Main t rd_msg rd_act F gv S0 m E fin ->
  exists E', Run t rd_msg rd_act F gv S0 m E' fin /\ E = E' ++ [EvPosted].
Proof. unfold Main. intros ->. auto. Qed.

(** After NGX_OK the first callee is ngx_http_process_request_uri, and
    the request it is handed has the line fields set ([line_set]). *)
Theorem P_ok_first S m ver E fin :
  Ok F gv S m ver E fin -> exists rc E', E = EvUri (line_set S m) rc :: E'.
Proof. intro H. inversion H; subst; eauto. Qed.

(** post-request-line: when the parser returns NGX_OK on a state that
    meets the invariant, [request_start <= method_end < request_end <
    b->pos] lie in the buffer, and the fields set are
    r->request_line = [[request_start, request_end)],
    r->method_name = [[request_start, method_end]],
    r->request_length = b->pos - request_start. *)
Theorem P_request_line S1 s1 p0 x m o :
  line_inv S1 s1 p0 x m o -> q_pos (x_q S1) < q_last (x_q S1) ->
  r_rc (res_of s1 (q_pos (x_q S1)) m) = NGX_OK ->
  let S2 := parse_upd S1 s1 m o in
  let L := x_L (line_set S2 (r_st (res_of s1 (q_pos (x_q S1)) m))) in
  exists a e re,
    p_rs (x_P S2) = offset_val a (x_st S2) /\ p_me (x_P S2) = offset_val e (x_st S2) /\
    p_re (x_P S2) = offset_val re (x_st S2) /\
    0 <= a <= e /\ e < re /\ re < q_pos (x_q S2) /\ q_pos (x_q S2) <= x_cap S2 /\
    l_line L = (vl (re - a), offset_val a (x_st S2)) /\
    l_mname L = (vl (e - a + 1), offset_val a (x_st S2)) /\
    l_len L = vl (q_pos (x_q S2) - a).
Proof.
  intros LI Hlt Hok S2 L.
  destruct (ok_pre S1 s1 p0 x m o LI Hlt Hok) as (ver & _ & _ & _ & _ & LIN & _).
  destruct LIN as (a & e & re & Hrs & Hme & Hre & Prs & Pme & Pre & Hae & Her & Hrp & Hpc & _).
  exists a, e, re. subst L. unfold line_set, with_L. cbn [x_L l_line l_mname l_len].
  rewrite Hrs, Hme, Hre. cbn [off]. repeat split; auto; lia.
Qed.

(** post-protocol: with a version token, [http_protocol.data] points at
    or before [request_end] and r->http_protocol.len is their distance;
    without one (HTTP/0.9) the length is not written. *)
Theorem P_protocol S1 s1 p0 x m o :
  line_inv S1 s1 p0 x m o -> q_pos (x_q S1) < q_last (x_q S1) ->
  r_rc (res_of s1 (q_pos (x_q S1)) m) = NGX_OK ->
  let S2 := parse_upd S1 s1 m o in
  let m2 := r_st (res_of s1 (q_pos (x_q S1)) m) in
  let L := x_L (line_set S2 m2) in
  (s_hp m2 = PNull /\ p_hp (x_P S2) = nullval /\ l_hplen L = l_hplen (x_L S2)) \/
  (exists h re, s_hp m2 = PAt h /\ p_hp (x_P S2) = offset_val h (x_st S2) /\
     p_re (x_P S2) = offset_val re (x_st S2) /\ 0 <= h <= re /\ l_hplen L = vl (re - h)).
Proof.
  intros LI Hlt Hok S2 m2 L.
  destruct (ok_pre S1 s1 p0 x m o LI Hlt Hok) as (ver & _ & _ & _ & _ & LIN & _).
  destruct LIN as (a & e & re & Hrs & Hme & Hre & Prs & Pme & Pre & Hae & Her & Hrp & Hpc & HP).
  subst L. unfold line_set, with_L. cbn [x_L l_hplen]. fold m2 in Hrs, Hme, Hre, HP.
  destruct HP as [(H1 & H2) | (h & H1 & H2 & H3)].
  - left. rewrite H1. auto.
  - right. exists h, re. rewrite H1, Hre. cbn [off]. auto.
Qed.

(** post-absolute-host: with host_end set, the bytes [[host_start,
    host_end)] go through ngx_http_validate_host ([host_model]).  An
    invalid host: the log line and 400.  A failed allocation: 500.  A
    valid host: ngx_http_set_virtual_server on it, then (unless that
    closed the request) r->headers_in.server and r->port are set
    ([srv_set]) and the function goes on ([Next]). *)
Theorem P_absolute_host S m ver E fin :
  Host F gv S m ver E fin -> s_he m <> PNull ->
  exists hs he sh q,
    s_hs m = PAt hs /\ s_he m = PAt he /\ sublist hs he (q_cts (x_q S)) = map Vubyte sh /\
    let hm := host_model (bytes sh) in
    let hv := vh_host hm (he - hs) (offset_val hs (x_st S)) 0 q in
    (vh_ret hm 0 q = NGX_DECLINED /\
     E = logif (f_lvl F) (EvLog 7 0 (gv ___stringlit_6)) ++ [EvFinalize 400 S] /\ fin = None) \/
    (vh_ret hm 0 q = NGX_ERROR /\ E = [EvClose 500 S] /\ fin = None) \/
    (vh_ret hm 0 q = NGX_OK /\ E = [EvVS hv NGX_ERROR] /\ fin = None) \/
    (vh_ret hm 0 q = NGX_OK /\ exists rcv E', rcv <> NGX_ERROR /\ E = EvVS hv rcv :: E' /\
       Next F gv (srv_set S hv (vh_port hm 0 q Vundef)) ver E' fin).
Proof.
  intros H Hne. inversion H; subst; [contradiction | ..];
    (do 4 eexists; split; [eassumption | split; [eassumption | split; [eassumption | ]]]);
    cbv zeta.
  - left. split; [eassumption|]. auto.
  - right. left. split; [eassumption|]. auto.
  - right. right. left. split; [eassumption|]. auto.
  - right. right. right. split; [eassumption|]. eauto.
Qed.

(** NGX_DECLINED is exactly an invalid host. *)
Lemma vh_declined mo q : vh_ret mo 0 q = NGX_DECLINED <-> mo = None.
Proof.
  unfold vh_ret, does_alloc. destruct mo as [[[h p] up]|].
  - cbn [Z.eqb negb orb]. destruct up; cbn [orb]; try destruct (eq_dec q nullval);
      unfold NGX_OK, NGX_ERROR, NGX_DECLINED; split; intro H; discriminate H.
  - split; reflexivity.
Qed.

(** Without host_end the host is not touched. *)
Theorem P_no_host S m ver E fin :
  Host F gv S m ver E fin -> s_he m = PNull -> Next F gv S ver E fin.
Proof.
  intros H Hn. inversion H; subst; try assumption;
    match goal with Hx : s_he m = PAt _ |- _ => rewrite Hn in Hx; discriminate Hx end.
Qed.

(** post-parse-errors: a result other than NGX_OK and NGX_AGAIN is one of
    the four parse errors, so the message is an entry of
    ngx_http_client_errors; the code is 505 for
    NGX_HTTP_PARSE_INVALID_VERSION (12) and 400 for the others. *)
Theorem P_parse_errors s pos m rc :
  rc = r_rc (res_of s pos m) -> rc <> NGX_OK -> rc <> NGX_AGAIN ->
  10 <= rc <= 13 /\
  client_msg gv rc =
    Znth (rc - 10) [gv ___stringlit_4; gv ___stringlit_3; gv ___stringlit_2; gv ___stringlit_1] /\
  code_of rc = (if rc =? 12 then 505 else 400).
Proof.
  intros -> H1 H2. pose proof (parse_err_rc s pos m H1 H2) as H.
  split; [exact H|]. split; [symmetry; apply client_msg_znth; exact H | reflexivity].
Qed.

(** post-too-long: r->request_line = [[request_start, b->end)]. *)
Theorem P_too_long S :
  l_line (x_L (too_long S)) =
    (vl (x_cap S - off_of (x_st S) (p_rs (x_P S))), p_rs (x_P S)).
Proof. reflexivity. Qed.

(** post-next: an HTTP/0.9 request (version below 1000) goes to
    ngx_http_process_request, after ngx_http_set_virtual_server when no
    host was given, and no header is read; any other gets
    r->headers_in.headers initialised and empty (20 elements of 56 bytes),
    c->log->action and rev->handler set, and goes to
    ngx_http_process_request_headers, or is closed with 500 when the list
    cannot be allocated.  The request is not left to this handler. *)
Theorem P_next S ver E fin :
  Next F gv S ver E fin ->
  fin = None /\
  (ver < 1000 ->
     (hlen S <> vl 0 /\ E = [EvProcess S]) \/
     (hlen S = vl 0 /\ exists rcv,
        E = EvVS (l_srv (x_L S)) rcv :: (if rcv =? NGX_ERROR then [] else [EvProcess S]))) /\
  (1000 <= ver ->
     (exists v, E = [EvClose 500 (list_set S v)]) \/
     (exists e, isptr e /\
        E = [EvHeaders (act_set (list_set S (list_ok_val
               (field_address t_req (DOT _headers_in DOT _headers) (f_r F))
               (f_pool F) e 20 56)) (gv ___stringlit_7) (gv _ngx_http_process_request_headers))])).
Proof.
  intro H. inversion H; subst; (split; [reflexivity|]); (split; intro Hv; try lia).
  - left. auto.
  - right. split; [assumption|]. exists rcv.
    destruct (rcv =? NGX_ERROR) eqn:E0; [apply Z.eqb_eq in E0; contradiction | reflexivity].
  - right. split; [assumption|]. exists NGX_ERROR. reflexivity.
  - left. eauto.
  - right. eauto.
Qed.

End Props.
