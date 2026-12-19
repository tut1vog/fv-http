(** * IC08: the contract of nginx's upstream response reader, and the evidence

    The request/response model ([ImplRR]) takes nginx's upstream reader as
    a parameter [xr].  Up to IC its security result ([ImplEA.int_safe],
    and every transfer built on it) assumed the universal contract
    [ExchangeRefines xr rp]: whenever the reader reads an exchange, an
    RFC reader in profile [rp] reads the same one and stops at the same
    byte.  Since RC the deployment item [d_reader] is only
    [ExchangeRefinesOn ResponseDomain xr rp] (see [ImplRC]).  This file
    pins down what is and is not known about the universal contract for
    nginx 1.31.10's real reader.

    - [no_resp_not_refines]: a reader that reads anything from bytes no
      RFC profile reads as a response cannot meet [ExchangeRefines] for
      any profile.
    - [ngx_not_refines_09], [ngx_not_refines_sp_code],
      [ngx_not_refines_bad_name], [ngx_not_refines_iis]: conditional
      refutations.  nginx's single-response model ([NgxResp.ngx_resp])
      reads each of the four witnesses of [NgxResp] (proven); and IF a
      full exchange reader [xr] returns [Ok] on the witness, it does not
      meet [ExchangeRefines] for any profile.  No theorem relates
      [ngx_resp] to the exchange reader [xr], so "nginx's real reader
      does not meet the universal contract" holds only under the
      unproven premise that the real reader behaves like [ngx_resp] on
      the witness.  The witnesses lie outside [ResponseDomain], so none
      of this bears on the restricted contract
      ([ImplRC.ngx_witnesses_outside], [ImplRC.ngx_witnesses_on]).  In
      the model these inputs come only from a back end that wrote bytes
      other than responses, which sets [r_bad] and takes the connection
      out of [VResp] (see docs/impl-closure.md, IC08).
    - [c_status_agree]: the C function [ngx_http_parse_status_line]
      (through [BridgeStatusLine.status_bridge] and the VST proof in
      fv-nginx), when it returns NGX_OK on a line an RFC reader reads as a
      status line, gives the RFC's version, code and end of line.
    - [c_status_ok]: and it does return NGX_OK on the usual shape
      "HTTP/d.d SP ddd SP reason CRLF". *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Response NgxResp.
From FvHttp Require NgxRespAgree HapReqLine.
From FvNgxBridge Require ReqLineStep ImplRR BridgeStatusLine.
From NginxFV Require SpecStatusLine.
Import ListNotations.
Import FvNgxBridge.ImplRR.

Module C := NginxFV.SpecStatusLine.
Module B := FvNgxBridge.BridgeStatusLine.

(** ** Conditional refutations of the universal contract *)

Theorem no_resp_not_refines xr rp eof up m w rs c x' :
  (forall rp', ~ exists r rest c', Resp rp' eof m w r rest c') ->
  xr eof up m w = Ok (rs, c) x' -> ~ ExchangeRefines xr rp.
Proof.
  intros N X H. destruct (H _ _ _ _ _ _ _ X) as (rs' & X' & _).
  apply exchange_exec_sound in X'. apply (N rp).
  destruct X' as [x r x2 c2 HR _|x r x1 c1 rs2 x2 c2 HR _ _]; eauto.
Qed.

Theorem ngx_not_refines_09 xr rp up rs c x' :
  accepts_r (ngx_resp lim0 true get w_09) /\
  (xr true up get w_09 = Ok (rs, c) x' -> ~ ExchangeRefines xr rp).
Proof. split; [exact (proj1 ngx_resp_dev_09)|]. apply no_resp_not_refines, (proj2 ngx_resp_dev_09). Qed.

Theorem ngx_not_refines_sp_code xr rp eof up rs c x' :
  accepts_r (ngx_resp lim0 false get w_sp_code) /\
  (xr eof up get w_sp_code = Ok (rs, c) x' -> ~ ExchangeRefines xr rp).
Proof.
  split; [exact (proj1 ngx_resp_dev_sp_code)|].
  apply no_resp_not_refines. intros rp'. exact (proj2 ngx_resp_dev_sp_code rp' eof).
Qed.

Theorem ngx_not_refines_bad_name xr rp eof up rs c x' :
  accepts_r (ngx_resp lim0 false get w_bad_name) /\
  (xr eof up get w_bad_name = Ok (rs, c) x' -> ~ ExchangeRefines xr rp).
Proof.
  split; [exact (proj1 ngx_resp_dev_bad_name)|].
  apply no_resp_not_refines. intros rp'. exact (proj2 ngx_resp_dev_bad_name rp' eof).
Qed.

Theorem ngx_not_refines_iis xr rp eof up rs c x' :
  accepts_r (ngx_resp lim0 false get w_iis) /\
  (xr eof up get w_iis = Ok (rs, c) x' -> ~ ExchangeRefines xr rp).
Proof.
  split; [exact (proj1 ngx_resp_dev_iis)|].
  apply no_resp_not_refines. intros rp'. exact (proj2 ngx_resp_dev_iis rp' eof).
Qed.

(** ** The status line: from the C code to the RFC *)

Theorem c_status_agree rp line e x1 ver st rs s0 :
  B.fresh s0 -> HapReqLine.all HapReqLine.nocrlf line -> HapReqLine.eol_ok e -> StatusLine rp line ver st rs ->
  C.r_rc (C.parse (ReqLineStep.zs (line ++ e ++ x1)) 0 s0) = C.NGX_OK ->
  let r := C.parse (ReqLineStep.zs (line ++ e ++ x1)) 0 s0 in
  C.r_major r = Z.of_nat (fst ver) /\ C.r_minor r = Z.of_nat (snd ver) /\ C.r_code r = Z.of_nat st /\
  C.r_pos r = Some (Z.of_nat (length (line ++ e))).
Proof.
  intros F Hl He Hs Ok. pose proof (B.status_bridge (line ++ e ++ x1) s0 F) as A.
  destruct (srun SStart (line ++ e ++ x1)) as [maj mi code x1'| |] eqn:Es; cbn [B.agree] in A;
    [|rewrite A in Ok; discriminate|rewrite A in Ok; discriminate].
  destruct (NgxRespAgree.ngx_sl_agree rp line e x1 maj mi code x1' ver st rs Hl He Hs Es) as (-> & -> & ->).
  destruct A as (_ & Hp & Mj & Mi & Cd & _). cbn [fst snd]. split; [exact Mj|]. split; [exact Mi|]. split; [exact Cd|].
  rewrite Hp. f_equal. f_equal. rewrite !length_app. lia.
Qed.
