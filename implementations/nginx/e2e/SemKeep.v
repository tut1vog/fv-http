(** * IV72: the header processing and the keep-alive decision, program side

    What the implementation layer (docs/iv-v8.md) reads off the Clight
    executions of [ngx_http_handler] and the contract of
    [ngx_http_process_request_header].  No reference parser and no
    candidate is loaded; [KeepLink] adds them.

    - [keepalive_of]: the executions satisfy [IVNgxSemCall.KeepaliveOf];
    - [prh_keeps] (IV15): what [ngx_http_process_request_header] leaves of
      the fields that the handler reads. *)

Require Import VST.floyd.proofauto.
From Stdlib Require Import List.
From NginxFV Require SpecKeepalive SpecPrhHeader.
From NginxFV.Prh Require VsDefs VsSetDefs PrhVsLayout PrhDefs.
From NginxFV.Hnd Require KaDefs KaRun.
From FvNgxBridge Require IVNgxSemCall.
Import ListNotations.

Module Ka := NginxFV.Hnd.KaDefs.
Module KR := NginxFV.Hnd.KaRun.
Module VP := NginxFV.Prh.PrhDefs.

(** ** The contract of the decision *)

Theorem keepalive_of ge : FvNgxBridge.IVNgxSemCall.KeepaliveOf (Ka.KaRun ge).
Proof. intros i k H. exact (KR.ka_run_model ge i k H). Qed.

(** ** IV15: the fields between the callees and the handler *)

(** The SEP lists of the contract, read off the funspec that
    [Verif_prh_header.body_ngx_http_process_request_header] is about. *)
Ltac pre_sep sp args :=
  let sp := eval hnf in sp in
  lazymatch sp with
  | (_, NDmk_funspec _ _ _ ?Pre _) =>
      let p := eval cbv beta iota in (Pre args) in
      lazymatch p with context [SEPx ?S] => exact S end
  end.
Ltac post_sep_ex2 sp args q1 q2 :=
  let sp := eval hnf in sp in
  lazymatch sp with
  | (_, NDmk_funspec _ _ _ _ ?Post) =>
      let p := eval cbv beta iota in (Post args) in
      lazymatch p with
      | exp ?F => let b := eval cbv beta in (F q1) in
                  lazymatch b with
                  | exp ?G => let c := eval cbv beta in (G q2) in
                              lazymatch c with context [SEPx ?S] => exact S end
                  end
      end
  end.

Definition prh_pre_sep RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h : list mpred :=
  ltac:(pre_sep (VP.ngx_http_process_request_header_spec RQ REG LG)
          (gv, sh, shw, shq, sh_ro, r, V, ds, vn, VNo, srvs, lgs, si, ci, acs, p_host, p_cl, p_te, p_ka, p_srv, x, h)).
Definition prh_post_sep RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs : list mpred :=
  ltac:(post_sep_ex2 (VP.ngx_http_process_request_header_spec RQ REG LG)
          (gv, sh, shw, shq, sh_ro, r, V, ds, vn, VNo, srvs, lgs, si, ci, acs, p_host, p_cl, p_te, p_ka, p_srv, x, h) xs evs).

Section Keeps.
  Import NginxFV.SpecPrhHeader.
  Import NginxFV.Prh.PrhDefs.
  Import NginxFV.Prh.ngx_http_process_request_header.
  Import NginxFV.Prh.PrhVsLayout.

  (** What the caller must hand over and what it gets back: the same
      values in [method], [http_version] and [connection_type], whatever
      the function decides. *)
  Theorem prh_keeps RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs :
    let pre := prh_pre_sep RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h in
    let post := prh_post_sep RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs in
    let o := spec_process_request_header (prh_x x V xs acs) in
    (In (field_at shw treq (DOT _method) (Vlong (Int64.repr (in_method x))) r) pre /\
     In (field_at shw treq (DOT _method) (Vlong (Int64.repr (in_method x))) r) post) /\
    (In (field_at shw treq (DOT _http_version) (Vlong (Int64.repr (in_http_version x))) r) pre /\
     In (field_at shw treq (DOT _http_version) (Vlong (Int64.repr (in_http_version x))) r) post) /\
    (In (field_at shw treq (DOT _headers_in)
           (headers_in_val p_host p_cl p_te p_ka (in_server_len x) p_srv (in_content_length_n x) (in_keep_alive_n x)
              (in_connection_type x) (in_chunked x)) r) pre /\
     In (field_at shw treq (DOT _headers_in)
           (headers_in_val p_host p_cl p_te p_ka (in_server_len x) p_srv (out_content_length_n o) (out_keep_alive_n o)
              (in_connection_type x) (out_chunked o)) r) post).
  Proof. cbv zeta. unfold prh_pre_sep, prh_post_sep. cbn [In]. tauto. Qed.
End Keeps.
