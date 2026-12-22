(** * IV16–IV18: nginx's keep-alive decision, C execution and connection model in one kernel

    [KaRun] (unit [Hnd], proofs/ngx_http_handler-proof) is about the
    Clight executions of [ngx_http_handler]; [IVNgxClose] and
    [IVNgxCloseConn] (bridge/) are about a parameter [KR].  This file is
    compiled where both exist (tools/build-e2e.sh) and puts [KR := KaRun ge]:

    - [keepalive_close]: ProgramDecision and StateRepresentation give the
      model's close decision: an execution of [ngx_http_handler] from a
      memory whose fields [i] represent [(v, st)] leaves
      [r->keepalive = 0] exactly when [ImplDecide.t_close v st];
    - [close_contract]: hence [CloseK (KaRun ge)] is inside the graph of
      [t_close], the contract [lc_close] of [PCNgxDecide.LocalContracts]
      (row N8k), with no premise on the program;
    - [accepted_closes]: on every accepted request the relation has an
      answer: a memory with the callees' fields exists and the function
      runs from it;
    - [prh_keeps]: the contract of [ngx_http_process_request_header]
      (VST, unit [Prh]) gives back the three fields as it got them:
      [headers_in.connection_type], [method], [http_version];
    - [conn_evidence], [conn_profile]: the connection-level evidence and
      profile of [PCNgxConn] with that contract discharged.

    Not here: [ngx_http_process_request] and [ngx_http_read_early_body]
    run between the two functions and are read by hand (docs/iv-v2.md);
    later clears of [r->keepalive] are [early], an environment
    parameter. *)

Require Import VST.floyd.proofauto.
From Stdlib Require Import List.
From NginxFV Require SpecKeepalive SpecPrhHeader SpecRequestLine.
From NginxFV.Prh Require VsDefs VsSetDefs PrhVsLayout PrhDefs.
From NginxFV.Hnd Require KaDefs KaRun KaWit.
From FvHttp Require Bytes Spec CompTrace ReqFwd INVCore PCCore PCComp PCEvid.
From FvNgxBridge Require ImplDecide PCNgxDecide PCNgxConn IVNgxClose IVNgxCloseConn.
Import ListNotations.

Module Ka := NginxFV.Hnd.KaDefs.
Module KR := NginxFV.Hnd.KaRun.
Module KW := NginxFV.Hnd.KaWit.
Module KM := NginxFV.SpecKeepalive.
Module IC := FvNgxBridge.IVNgxClose.
Module VP := NginxFV.Prh.PrhDefs.
Module D := FvNgxBridge.ImplDecide.

(** ** IV17: the contract *)

Theorem keepalive_of ge : IC.KeepaliveOf (Ka.KaRun ge).
Proof. intros i k H. exact (KR.ka_run_model ge i k H). Qed.

Theorem keepalive_close ge v st i k : IC.StateRep v st i -> Ka.KaRun ge i k -> (k =? 0) = D.t_close v st.
Proof. intros S H. rewrite (keepalive_of ge i k H). exact (IC.keepalive_close v st i S). Qed.

Theorem close_contract ge v st b : IC.CloseK (Ka.KaRun ge) v st b -> b = D.t_close v st.
Proof. exact (IC.closek_contract (Ka.KaRun ge) (keepalive_of ge) v st b). Qed.

(** Non-vacuity, on every accepted request (premises: those of
    [IVNgxClose.accepted_rep], and a method code that fits [r->method]). *)
Theorem accepted_closes s ver mcode fs st :
  NginxFV.SpecRequestLine.r_version (NginxFV.SpecRequestLine.parse s 0 NginxFV.SpecRequestLine.fresh) = Some ver ->
  D.t_handle fs = Some st ->
  NginxFV.SpecPrhHeader.out_ret (NginxFV.SpecPrhHeader.spec_process_request_header (D.c_prh_in mcode ver st)) =
    NginxFV.SpecPrhHeader.NGX_OK ->
  (0 <= mcode <= Int64.max_unsigned)%Z ->
  IC.CloseK (Ka.KaRun KW.wge) (D.vdec ver) st (D.t_close (D.vdec ver) st).
Proof.
  intros V H O M.
  pose proof (IC.accepted_rep s ver mcode fs st V H O) as S.
  assert (Kr : Ka.KaRun KW.wge (IC.entry_fields mcode ver st) (KM.handler_keepalive (IC.entry_fields mcode ver st))).
  { destruct (IC.handled_ctype fs st H) as [_ L]. pose proof (IC.version_range s ver V) as R.
    apply KW.ka_run_exact; unfold IC.entry_fields; cbn [KM.ka_method KM.ka_version KM.ka_ctype KM.ka_old]; try lia; try reflexivity.
    change Int64.max_unsigned with 18446744073709551615%Z. lia. }
  rewrite <- (IC.keepalive_close _ _ _ S). exists (IC.entry_fields mcode ver st). eexists. split; [exact S|]. split; [exact Kr|reflexivity].
Qed.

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

(** ** IV18: the connection *)

(** [PCNgxConn]'s evidence and profile (their statements are those of
    [IVNgxCloseConn.ngx_conn_evidence_k] and [ngx_conn_profile_k]) at
    [CloseR := CloseK (KaRun ge)]: what is left to assume of nginx's local
    code is the Host check, the header handlers' composition, the header
    processing result and the target (rows N8h, N8i, N8j). *)
Definition conn_evidence ge := FvNgxBridge.IVNgxCloseConn.ngx_conn_evidence_k (Ka.KaRun ge) (keepalive_of ge).
Definition conn_profile ge := FvNgxBridge.IVNgxCloseConn.ngx_conn_profile_k (Ka.KaRun ge) (keepalive_of ge).
