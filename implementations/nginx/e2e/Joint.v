(** * VL05: the premises of every layer hold together on one run

    [ImplSecure.impl_sat] shows the composed theorem's premises are met by
    one run (a client POST, read in one [recv()], forwarded, read by the
    back end), so [impl_no_smuggle] is not vacuous.  It said nothing about
    the code layer: a contract whose precondition no call of that run
    meets would make the code-level claim vacuous on it (EV-IV, IA-S01).

    [nginx_c_sat] takes the same run, [ImplSecure.final], and shows in one
    statement:
    - the premises of [impl_no_smuggle] and its conclusion (as in
      [impl_sat]);
    - the buffer nginx's decision reads is the C buffer [cbytes xw];
    - every call to a verified C function the decision and the writer make
      on it is an instance of that function's contract with the PROP part
      of the precondition met (read off the funspec, [Link.v]), and the
      contract's result is what the decision used:
      [ngx_http_parse_request_line] on the buffer, [ngx_http_parse_header_line]
      at every position of the header loop, [ngx_http_process_request_header]
      on the decision's input, and [ngx_http_proxy_create_request]'s output
      bytes (at nginx's [proxy_pass] defaults) for what nginx forwarded.
    - the run's request has no Host in its request line, a Content-Length
      body and no Connection header, so [ngx_http_validate_host],
      [ngx_http_parse_chunked] and [ngx_http_process_connection] are not
      called on it ([rl_hs_null], [prh_not_chunked]); their coverage is the
      general [host_call], [chk_call], [conn_call].

    The spatial part of the preconditions (that memory holding these
    values exists) is not shown; see docs/vst-link.md. *)

Require Import VST.floyd.proofauto.
From Stdlib Require Import List.
From NginxFV Require SpecRequestLine SpecHeader SpecPrhHeader SpecProxyRequest.
From NginxFV.Prh Require VsDefs VsSetDefs PrhDefs.
From NginxFV.Pcr Require Verif_pcr_defs Verif_pcr_spec.
From FvHttp Require Bytes Spec ChainSecure ChainRun ClosePolicy InstH1 NgxReq.
From FvNgxBridge Require ReqLineStep ImplDecide ImplConn ImplSecure ImplTarget HeaderLowcase BridgeHeaders.
From FvNgxE2E Require Link.
Import ListNotations.

Module L := FvNgxE2E.Link.
Module S := FvNgxBridge.ImplSecure.
Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.
Module RLm := NginxFV.SpecRequestLine.
Module Pm := NginxFV.SpecPrhHeader.
Module BH := FvNgxBridge.BridgeHeaders.

Notation hv := FvHttp.ChainRun.hostv_ex (only parsing).
Notation pt := FvHttp.ChainRun.part_ex (only parsing).
Notation never := FvHttp.ClosePolicy.never (only parsing).

(** ** The run's values *)

(** The bytes in nginx's buffer when it decides ([S.n3]). *)
Definition xw : list Init.Byte.byte := firstn S.dl (I.cwire S.k2).

Lemma cbuf_xw : I.cbuf S.n3 = ReqLineStep.zs xw.
Proof. vm_compute. reflexivity. Qed.

Definition rw : RLm.result := RLm.parse (ReqLineStep.zs xw) 0 RLm.fresh.

(** The request line: accepted, 18 bytes, HTTP/1.1, method code 8 (POST),
    no host in the line. *)
Lemma rw_vals :
  RLm.r_rc rw = RLm.NGX_OK /\ RLm.r_pos rw = Some 18%Z /\ RLm.r_version rw = Some 1001%Z /\
  RLm.s_method (RLm.r_st rw) = 8%Z.
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma rl_hs_null : RLm.s_hs (RLm.r_st rw) = RLm.PNull.
Proof. vm_compute. reflexivity. Qed.

(** The header buffer after the request line, and the loop over it. *)
Definition x1 : list Init.Byte.byte := skipn 18 xw.

Lemma x1_zs : skipn (Z.to_nat 18) (ReqLineStep.zs xw) = ReqLineStep.zs x1.
Proof. unfold x1, ReqLineStep.zs. rewrite skipn_map. reflexivity. Qed.

Lemma x1_len : (0 < length x1)%nat.
Proof. vm_compute. lia. Qed.

Definition hw : BH.hcres := BH.hcaller (S (S (length (ReqLineStep.zs x1)))) (ReqLineStep.zs x1) 0.
Definition hdrs_w : list (list Z * list Z) := match hw with BH.HCDone fs _ => fs | _ => [] end.
Definition body_w : list Z := match hw with BH.HCDone _ r => r | _ => [] end.

Lemma hw_done : hw = BH.HCDone hdrs_w body_w.
Proof. vm_compute. reflexivity. Qed.

(** What the header handlers stored, and the input of
    [ngx_http_process_request_header]. *)
Definition st_w : FvHttp.NgxReq.nix :=
  match D.t_handle (map D.bpair hdrs_w) with Some st => st | None => FvHttp.NgxReq.nix0 end.

Lemma st_w_eq : D.t_handle (map D.bpair hdrs_w) = Some st_w.
Proof. vm_compute. reflexivity. Qed.

Definition prh_w : Pm.prh_in := D.c_prh_in 8 1001 st_w.

Lemma prh_ok : Pm.out_ret (Pm.spec_process_request_header prh_w) = Pm.NGX_OK.
Proof. vm_compute. reflexivity. Qed.

Lemma prh_not_chunked : Pm.out_chunked (Pm.spec_process_request_header prh_w) = 0%Z.
Proof. vm_compute. reflexivity. Qed.

(** The request nginx committed and the write it made for it ([S.n4]). *)
Definition qw : D.creq := ImplTarget.set_t S.q4 (ImplTarget.c_uri (I.cbuf S.n3)).
Definition ksw : list (list Z) := HeaderLowcase.c_keys (I.cbuf S.n3).

Lemma write_w : I.n_out (I.cn S.final) = I.cwrite_k hv qw ksw.
Proof.
  unfold S.final, S.n4, qw, ksw. cbn [I.cn I.n_out]. unfold S.n3. cbn [I.n_out app]. reflexivity.
Qed.

(** C header records with the writer's headers ([hash], pointers: any). *)
Definition csw : list NginxFV.Pcr.Verif_pcr_defs.hc :=
  map (fun h => NginxFV.Pcr.Verif_pcr_defs.HC h 0 nullval nullval nullval nullval)
      (map I.c_hdrk (combine (D.c_fs qw) ksw)).

(** ** The joint statement *)

Theorem nginx_c_sat :
  (* the composed theorem's premises and conclusion, on [final] *)
  I.CReach never hv (FvHttp.InstH1.spec_full_mr FvHttp.Spec.strict) S.final /\
  S.AllFwdable hv S.final /\
  I.n_fq (I.cn S.final) <> [] /\ I.u_got (I.cu S.final) <> [] /\
  FvHttp.ChainSecure.ChainSecure1 D.lim never hv true pt FvHttp.Spec.strict nat id id (I.alpha hv pt S.final) /\
  (* the decision read the C buffer [cbytes xw] *)
  I.cbuf S.n3 = ReqLineStep.zs xw /\
  (* ngx_http_parse_request_line: covered, the decision's result *)
  (forall r b buf fx gv,
     L.rl_pre Tsh Tsh Tsh Tsh r b buf (L.cbytes xw) (Zlength (L.cbytes xw) + 1) 0 RLm.fresh fx gv) /\
  NginxFV.RL.Verif_request_line_defs.res_of (L.cbytes xw) 0 RLm.fresh = rw /\
  RLm.r_pos rw = Some 18%Z /\
  (* ngx_http_parse_header_line: every call of the header loop covered *)
  skipn (Z.to_nat 18) (ReqLineStep.zs xw) = ReqLineStep.zs x1 /\
  L.hcov (S (S (length x1))) x1 0 /\
  hw = BH.HCDone hdrs_w body_w /\
  (* ngx_http_process_request_header: the input valid, the result the decision's *)
  D.t_handle (map D.bpair hdrs_w) = Some st_w /\
  NginxFV.Prh.PrhDefs.prh_in_valid prh_w /\
  (forall V xs acs, NginxFV.Prh.VsSetDefs.scode xs = NginxFV.Prh.VsDefs.NGX_OK ->
     acs (NginxFV.Prh.VsSetDefs.rv_sc (NginxFV.Prh.PrhDefs.final_view V xs)) = 0%Z ->
     NginxFV.Prh.PrhDefs.prh_x prh_w V xs acs = prh_w) /\
  Pm.out_ret (Pm.spec_process_request_header prh_w) = Pm.NGX_OK /\
  (* ngx_http_proxy_create_request: the contract's bytes are nginx's write *)
  NginxFV.Pcr.Verif_pcr_spec.out_bytes (NginxFV.SpecProxyRequest.proxy_vf 0 1)
    NginxFV.SpecProxyRequest.default_hidden (Z.of_nat (length (D.c_body qw))) false
    (D.c_m qw) (D.c_t qw) (ReqLineStep.zs hv) (NginxFV.SpecProxyRequest.default_entries 0 1) csw
  ++ D.c_body qw = I.n_out (I.cn S.final).
Proof.
  pose proof (S.impl_chain_secure never hv pt FvHttp.Spec.strict nat id id ltac:(discriminate)
                (fun b => app_nil_r _) S.final S.final_reach S.final_fwdable) as [CS _].
  destruct S.final_nontrivial as (N1 & N2 & _).
  destruct (L.rl_call xw nullval nullval nullval (NginxFV.RL.Verif_request_line_defs.Fx
              Vundef Vundef Vundef Vundef Vundef Vundef Vundef Vundef Vundef Vundef Vundef Vundef Vundef
              Vundef Vundef Vundef Vundef Vundef) (fun _ => nullval)) as (_ & R & _).
  assert (Ver : (0 <= 1001 <= Int64.max_unsigned)%Z) by rep_lia.
  assert (Mc : (0 <= 8 <= Int64.max_unsigned)%Z) by rep_lia.
  assert (Ct : (0 <= Z.of_nat (FvHttp.NgxReq.n_ctype st_w) <= Int.max_unsigned)%Z)
    by (vm_compute; split; congruence).
  destruct (L.prh_call 8 1001 st_w Mc Ver Ct) as [PV PX].
  split; [exact S.final_reach|]. split; [exact S.final_fwdable|].
  split; [exact N1|]. split; [exact N2|]. split; [exact CS|].
  split; [exact cbuf_xw|].
  split.
  { intros r b buf fx gv. exact (proj1 (L.rl_call xw r b buf fx gv)). }
  split; [exact R|]. split; [exact (proj1 (proj2 rw_vals))|].
  split; [exact x1_zs|].
  split; [apply L.hdr_calls; [exact x1_len|cbn; lia]|].
  split; [exact hw_done|]. split; [exact st_w_eq|]. split; [exact PV|].
  split; [intros V xs acs E A; exact (proj1 (PX V xs acs E A))|].
  split; [exact prh_ok|].
  rewrite write_w. apply L.pcr_call. unfold csw. rewrite map_map. apply map_id.
Qed.
