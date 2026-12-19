(** * IR2-T4: the target nginx forwards, from the C code

    [ImplDecide.c_req] took the request's target from fv-http's model
    ([t_target], trusted item T4), and [ImplConn.cwrite] wrote that target
    upstream.  [ngx_http_proxy_create_request] does not write the target
    it received: for [proxy_pass] without a URI part it copies
    [r->unparsed_uri], which [ngx_http_process_request_uri] sets to
    [r->uri_start .. r->uri_end), and only when [r->valid_unparsed_uri]
    ([empty_path_in_uri] not set).

    - [c_uri], [c_em]: those pointers and that flag, read off the C model
      of [ngx_http_parse_request_line] ([SpecRequestLine.parse], VST-proven
      in fv-nginx).
    - [c_uri_bridge]: on every request nginx commits, [c_uri] is
      [ReqLineUri.uri_of] of the target and [c_em] is [ReqLineUri.em_of]
      of it ([ReqLineUri.reqline_uri]).
    - [fwq]: the request with the target nginx forwards; [fwq_origin]: an
      origin-form target is forwarded as received.
    - [c_req_abs_target]: nginx commits ["GET http://a/p HTTP/1.1"] and
      forwards ["/p"], not the target it received: [Pair.ngx_fwd], which
      forwards the target verbatim, is not what nginx does on
      absolute-form requests.

    The method facts used above ([ngx_req_method]: a [token], not
    CONNECT) moved here from [ImplScope]. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec ClosePolicy.
From FvHttp Require NgxReqLine NgxReq NgxPolicy.
From NginxFV Require SpecRequestLine.
From FvNgxBridge Require ReqLineStep BridgeReqLine ReqLineUri ImplDecide.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

Module D := FvNgxBridge.ImplDecide.
Module RL := NginxFV.SpecRequestLine.
Module N := FvHttp.NgxReqLine.
Module R := FvHttp.NgxReq.
Module U := FvNgxBridge.ReqLineUri.

Abbreviation zs := ReqLineStep.zs.

(** ** The method *)

Lemma tchar_mc b : N.method_char b = true -> matchb tchar [b] = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma s_connect_eq : s_CONNECT = R.s2b "CONNECT".
Proof. vm_compute. reflexivity. Qed.

Theorem ngx_req_method lim x m t v fs b r c :
  R.ngx_req lim x = R.NAccept m t v fs b r c -> matchb method_r m = true /\ bytes_eqb m s_CONNECT = false.
Proof.
  intros H. destruct (D.ngx_req_line _ _ _ _ _ _ _ _ _ H) as [x1 E1].
  pose proof E1 as E1'. apply N.ngx_reqline_refines in E1' as (lead & cc & eol & _ & _ & HL & _).
  inversion HL as [m0 w1 t0 ue w2 mi w3 Hne Hmc | w1 t0 ue w3]; subst.
  - (* HTTP/1.x *)
    split.
    + apply matchb_spec. apply plus_of; [exact Hne|].
      eapply Forall_impl; [|exact Hmc]. intros a Ha. exact (tchar_mc a Ha).
    + revert H. unfold R.ngx_req. rewrite E1. cbn [fst Nat.eqb].
      rewrite s_connect_eq.
      repeat (match goal with
              | |- context [match ?e with _ => _ end] => let E := fresh "E" in destruct e eqn:E
              | |- context [if ?e then _ else _] => let E := fresh "E" in destruct e eqn:E
              end); intros Hq; try discriminate; injection Hq; intros; subst.
      all: match goal with Ho : (bytes_eqb ?m0 _ || _) = false |- _ =>
             apply orb_false_iff in Ho; exact (proj1 Ho) end.
  - (* HTTP/0.9: GET *)
    split; vm_compute; reflexivity.
Qed.

(** ** The C pointers *)

Definition c_uri (s : list Z) : list Z :=
  let st := RL.r_st (RL.parse s 0 RL.fresh) in
  match RL.s_us st, RL.s_ue st with RL.PAt u, RL.PAt e => D.zsl s u e | _, _ => [] end.

Definition c_em (s : list Z) : bool := RL.s_em (RL.r_st (RL.parse s 0 RL.fresh)).

Theorem c_uri_bridge early x q r c : D.c_req early (zs x) = D.CAcc q r c ->
  c_uri (zs x) = zs (U.uri_of (D.bs (D.c_t q))) /\ c_em (zs x) = U.em_of (D.bs (D.c_t q)).
Proof.
  rewrite D.c_req_enc. unfold NgxPolicy.ngx_full_mr_close.
  destruct (R.ngx_req D.lim x) as [m t v fs b r0 c0| |] eqn:E; try discriminate.
  cbn [D.cenc]. intros H. injection H as <- _ _. cbn [D.c_t]. rewrite D.bs_zs.
  destruct (D.ngx_req_line _ _ _ _ _ _ _ _ _ E) as [x1 E1].
  destruct (ngx_req_method _ _ _ _ _ _ _ _ _ E) as [_ Hc].
  assert (Hc' : N.is_connect (rev m) = false).
  { rewrite BridgeReqLine.is_connect_s2b, rev_involutive, <- s_connect_eq. exact Hc. }
  destruct (U.reqline_uri x m t v x1 E1 Hc') as (u & e & H1 & H2 & H3 & H4 & H5 & H6).
  unfold c_uri, c_em. rewrite H1, H2, D.zsl_zs, !Nat2Z.id, H5, H6. split; reflexivity.
Qed.

(** ** The request nginx forwards *)

Definition set_t (q : D.creq) (t : list Z) : D.creq := D.CReq (D.c_m q) t (D.c_v q) (D.c_fs q) (D.c_body q).

Definition fwq (q : D.creq) : D.creq := set_t q (zs (U.uri_of (D.bs (D.c_t q)))).

(** The target's own form: what [ReqLineUri.uri_of] keeps whole. *)
Definition is_origin (q : D.creq) : bool :=
  match D.bs (D.c_t q) with b :: _ => byte_eqb b x2f | [] => false end.

Lemma fwq_origin q t : D.c_t q = zs t -> is_origin q = true -> fwq q = q.
Proof.
  intros Et Ho. unfold is_origin in Ho. rewrite Et, D.bs_zs in Ho.
  destruct t as [|b t]; [discriminate|]. apply byte_eqb_eq in Ho. subst b.
  destruct q as [m t0 v fs bd]. cbn [D.c_t] in Et. subst t0.
  unfold fwq, set_t. cbn [D.c_m D.c_t D.c_v D.c_fs D.c_body]. rewrite D.bs_zs, U.uri_of_origin. reflexivity.
Qed.


(** ** Absolute-form: nginx forwards the path *)

Definition ex_abs : bytes :=
  R.s2b "GET http://a/p HTTP/1.1" ++ [CR; LF] ++ R.s2b "Host: a" ++ [CR; LF; CR; LF].

Definition acc_q (o : D.cout) : option D.creq := match o with D.CAcc q _ _ => Some q | _ => None end.

Theorem c_req_abs_target :
  exists q r c, D.c_req never (zs ex_abs) = D.CAcc q r c /\
    D.bs (D.c_t q) = R.s2b "http://a/p" /\ c_uri (zs ex_abs) = zs (R.s2b "/p") /\ c_em (zs ex_abs) = false.
Proof.
  destruct (D.c_req never (zs ex_abs)) as [q r c| |] eqn:E;
    [|vm_compute in E; discriminate|vm_compute in E; discriminate].
  exists q, r, c. split; [reflexivity|].
  assert (Eq : acc_q (D.c_req never (zs ex_abs)) = Some q) by (rewrite E; reflexivity).
  vm_compute in Eq. injection Eq as <-. split; [vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.
