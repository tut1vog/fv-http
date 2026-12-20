(** * VL01–VL04: nginx's VST contracts and the composed security theorem in one kernel

    Until this file the VST proofs of nginx's C functions (Rocq 9.1.1,
    one Rocq project per unit) and fv-http's composed theorem
    [ImplSecure.impl_no_smuggle] (Rocq 9.3, dune) met only in a shared
    source file: both compiled [model/Spec*.v], and nothing checked that
    the two compilations were the same terms (EV-IV, IA-E05
    [shared_source]).  [tools/build-e2e.sh] compiles the model once, the
    seven units on top of it (each under its own prefix [NginxFV.<Tag>]),
    and the whole closure of [impl_no_smuggle] in the same Rocq 9.1.1, so
    [NginxFV.SpecHost.host_model] in [Verif_host]'s contract is the
    constant [ImplDecide.c_req] calls, and this file can state theorems
    over both sides.

    - VL01 [code_contracts]: the seven [semax_body] theorems, as proved
      in the units (no copy of any contract: [CodeContracts] is their
      statements, read off with [type of]).
    - VL02 the contract read off the funspec object: [pre_prop] takes the
      PROP list of a contract's precondition and [post_ret] the value its
      postcondition returns, by evaluating the funspec that [semax_body]
      is about ([Verif_request_line_defs.rl_post] does the same for the
      whole postcondition).  Nothing below restates a contract by hand.
    - VL03 call coverage: for every call the decision [ImplDecide.c_req]
      makes to a model function, a contract instance whose precondition
      PROP holds and whose result is the value the decision uses:
      [rl_call], [host_call], [hdr_call] with [hdr_calls] (every call of
      the header loop), [chk_call], [prh_call], [pcr_call] (the writer), [conn_call].  The C bytes
      are [cbytes x] for the decision's [zs x].
    - VL04 [nginx_c_no_smuggle]: in one statement, the code contracts,
      the call coverage, and [impl_no_smuggle]; [nginx_c_sat] (Joint.v)
      shows the premises of all of it hold together on one run.

    What the kernel now checks and what it does not: see
    docs/vst-link.md.  In short, the steps of the connection state
    machine are still the model functions; that a C call returns what
    its contract says rests on VST's soundness theorem for [semax_body],
    which is not instantiated here (no Clight execution is related to a
    state machine step), and the order of the calls is still nginx's
    caller code read by hand (IA-E08). *)

Require Import VST.floyd.proofauto.
From Stdlib Require Import List.
From NginxFV Require SpecRequestLine SpecHost SpecHeader SpecChunked SpecPrhHeader SpecConnType SpecProxyRequest.
From NginxFV.RL Require Verif_request_line_defs Verif_request_line.
From NginxFV.Host Require Verif_host.
From NginxFV.Hdr Require Verif_header Props_header.
From NginxFV.Chk Require Verif_chunked.
From NginxFV.Prh Require VsDefs VsSetDefs PrhDefs Verif_prh_header.
From NginxFV.Pcr Require Verif_pcr_defs Verif_pcr_spec Verif_pcr_main.
From NginxFV.Conn Require HdrModel ConnTypePure Verif_conn.
From FvHttp Require Bytes Spec NgxReq InstH1 ScopeCompose SpRun ReqFwd.
From FvNgxBridge Require ReqLineStep ImplDecide ImplConn ImplSecure BridgeHost BridgeHeaders
  BridgeChunked BridgeConn BridgePrh.
Import ListNotations.

Module RLm := NginxFV.SpecRequestLine.
Module HCm := NginxFV.SpecHost.
Module HDm := NginxFV.SpecHeader.
Module CKm := NginxFV.SpecChunked.
Module Pm := NginxFV.SpecPrhHeader.
Module VRL := NginxFV.RL.Verif_request_line_defs.
Module VH := NginxFV.Host.Verif_host.
Module VHD := NginxFV.Hdr.Verif_header.
Module VCK := NginxFV.Chk.Verif_chunked.
Module VP := NginxFV.Prh.PrhDefs.
Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.

(** ** VL01: the code contracts, as the units prove them *)

Definition CodeContracts : Prop :=
  ltac:(let a := type of NginxFV.RL.Verif_request_line.body_ngx_http_parse_request_line in
        let b := type of NginxFV.Host.Verif_host.body_ngx_http_validate_host in
        let c := type of NginxFV.Hdr.Verif_header.body_ngx_http_parse_header_line in
        let d := type of NginxFV.Prh.Verif_prh_header.body_ngx_http_process_request_header in
        let e := type of NginxFV.Chk.Verif_chunked.body_ngx_http_parse_chunked in
        let f := type of NginxFV.Pcr.Verif_pcr_main.body_pcr in
        let g := type of @NginxFV.Conn.Verif_conn.body_ngx_http_process_connection in
        exact (a /\ b /\ c /\ d /\ e /\ f /\ g)).

Theorem code_contracts : CodeContracts.
Proof.
  exact (conj NginxFV.RL.Verif_request_line.body_ngx_http_parse_request_line
        (conj NginxFV.Host.Verif_host.body_ngx_http_validate_host
        (conj NginxFV.Hdr.Verif_header.body_ngx_http_parse_header_line
        (conj NginxFV.Prh.Verif_prh_header.body_ngx_http_process_request_header
        (conj NginxFV.Chk.Verif_chunked.body_ngx_http_parse_chunked
        (conj NginxFV.Pcr.Verif_pcr_main.body_pcr
              (@NginxFV.Conn.Verif_conn.body_ngx_http_process_connection))))))).
Qed.

(** ** VL02: reading a contract off its funspec *)

(** The PROP list of the precondition at given WITH values, as one [Prop]. *)
Ltac pre_prop sp args :=
  let sp := eval hnf in sp in
  lazymatch sp with
  | (_, NDmk_funspec _ _ _ ?Pre _) =>
      let p := eval cbv beta iota in (Pre args) in
      lazymatch p with PROPx ?P _ => exact (fold_right and True P) end
  end.

(** The value the postcondition returns at given WITH values; [post_ret_ex]
    when the postcondition starts with [EX q], at that [q]; [post_ret_ex2]
    with two. *)
Ltac post_ret sp args :=
  let sp := eval hnf in sp in
  lazymatch sp with
  | (_, NDmk_funspec _ _ _ _ ?Post) =>
      let p := eval cbv beta iota in (Post args) in
      lazymatch p with context [temp ret_temp ?v] => exact v end
  end.
Ltac post_ret_ex sp args q :=
  let sp := eval hnf in sp in
  lazymatch sp with
  | (_, NDmk_funspec _ _ _ _ ?Post) =>
      let p := eval cbv beta iota in (Post args) in
      lazymatch p with
      | exp ?F => let b := eval cbv beta in (F q) in
                  lazymatch b with context [temp ret_temp ?v] => exact v end
      end
  end.
Ltac post_ret_ex2 sp args q1 q2 :=
  let sp := eval hnf in sp in
  lazymatch sp with
  | (_, NDmk_funspec _ _ _ _ ?Post) =>
      let p := eval cbv beta iota in (Post args) in
      lazymatch p with
      | exp ?F => let b := eval cbv beta in (F q1) in
                  lazymatch b with
                  | exp ?G => let c := eval cbv beta in (G q2) in
                              lazymatch c with context [temp ret_temp ?v] => exact v end
                  end
      end
  end.

(** Splits a PROP list read by [pre_prop] into its members (not into the
    conjunctions inside [writable_share] and the like) and discharges the
    usual ones. *)
Ltac psplit := cbn [fold_right]; repeat lazymatch goal with |- _ /\ _ => split | |- True => exact I end.
Ltac pdone := first [ reflexivity | apply writable_share_top | apply readable_share_top | exact I
                    | (intros E; discriminate E) | lia | rep_lia ].

(** ** C bytes *)

(** The C [u_char] buffer holding the bytes [x]: [zs x] is what the
    decision reads, [cbytes x] what the contracts are about. *)
Definition cb (b : Init.Byte.byte) : Integers.byte := Byte.repr (ReqLineStep.bz b).
Definition cbytes (x : list Init.Byte.byte) : list Integers.byte := map cb x.

Lemma bz_range b : 0 <= ReqLineStep.bz b <= Byte.max_unsigned.
Proof. destruct b; vm_compute; split; congruence. Qed.

Lemma unsigned_cbytes x : map Byte.unsigned (cbytes x) = ReqLineStep.zs x.
Proof.
  unfold cbytes, ReqLineStep.zs. rewrite map_map. apply map_ext. intro b.
  unfold cb. apply Byte.unsigned_repr. apply bz_range.
Qed.

Lemma zlength_cbytes x : Zlength (cbytes x) = Z.of_nat (length x).
Proof. unfold cbytes. rewrite Zlength_map, Zlength_correct. reflexivity. Qed.

Lemma skipn_cbytes k x : skipn k (cbytes x) = cbytes (skipn k x).
Proof. unfold cbytes. rewrite skipn_map. reflexivity. Qed.

(** ** VL03: call coverage *)

(** *** [ngx_http_parse_request_line] *)

Definition rl_pre shr shb shs shu r b buf s cap pos m0 fx gv : Prop :=
  ltac:(pre_prop VRL.ngx_http_parse_request_line_spec (shr, shb, shs, shu, r, b, buf, s, cap, pos, m0, fx, gv)).
Definition rl_ret shr shb shs shu r b buf s cap pos m0 fx gv : val :=
  ltac:(post_ret VRL.ngx_http_parse_request_line_spec (shr, shb, shs, shu, r, b, buf, s, cap, pos, m0, fx, gv)).

(** The call [c_req] starts with: a new request, [b->pos] at the start of
    the buffer.  The contract covers it on every buffer, with any
    allocation larger than the data. *)
Theorem rl_call x r b buf fx gv :
  let s := cbytes x in
  let cap := Zlength s + 1 in
  rl_pre Tsh Tsh Tsh Tsh r b buf s cap 0 RLm.fresh fx gv /\
  VRL.res_of s 0 RLm.fresh = RLm.parse (ReqLineStep.zs x) 0 RLm.fresh /\
  rl_ret Tsh Tsh Tsh Tsh r b buf s cap 0 RLm.fresh fx gv =
    Vlong (Int64.repr (RLm.r_rc (RLm.parse (ReqLineStep.zs x) 0 RLm.fresh))).
Proof.
  intros s cap.
  assert (R : VRL.res_of s 0 RLm.fresh = RLm.parse (ReqLineStep.zs x) 0 RLm.fresh)
    by (unfold VRL.res_of, NginxFV.RL.VerifLib.bytes, s; rewrite unsigned_cbytes; reflexivity).
  split; [|split; [exact R|]].
  - unfold rl_pre, cap. pose proof (Zlength_nonneg s).
    psplit; first [ lazymatch goal with |- RLm.safe _ _ _ => apply RLm.safe_fresh end | pdone ].
  - unfold rl_ret, VRL.vl. rewrite R. reflexivity.
Qed.

(** *** [ngx_http_validate_host] *)

Definition host_pre shh shs shp host d s portp pv pool alloc : Prop :=
  ltac:(pre_prop VH.ngx_http_validate_host_spec (shh, shs, shp, host, d, s, portp, pv, pool, alloc)).
Definition host_ret shh shs shp host d s portp pv pool alloc (q : val) : val :=
  ltac:(post_ret_ex VH.ngx_http_validate_host_spec (shh, shs, shp, host, d, s, portp, pv, pool, alloc) q).

(** [c_host_ok] asks [host_model] about the host bytes of the request
    line.  On any host shorter than [SIZE_MAX] (the one precondition that
    is not about shares) the contract covers the call, and the C function
    returns [NGX_DECLINED] exactly when fv-http's [validate_host]
    rejects the host; otherwise [NGX_OK], or [NGX_ERR] when the pool
    allocation for a lowercased copy fails. *)
Theorem host_call u host d portp pv pool q :
  (Z.of_nat (length u) < Int64.max_unsigned)%Z ->
  let s := cbytes u in
  host_pre Tsh Tsh Tsh host d s portp pv pool 0 /\
  HCm.host_model (NginxFV.Host.VerifLib.bytes s) = HCm.host_model (ReqLineStep.zs u) /\
  (host_ret Tsh Tsh Tsh host d s portp pv pool 0 q = Vlong (Int64.repr HCm.NGX_DECLINED) <->
   FvHttp.NgxReq.validate_host u = false).
Proof.
  intros L s.
  assert (M : HCm.host_model (NginxFV.Host.VerifLib.bytes s) = HCm.host_model (ReqLineStep.zs u))
    by (unfold NginxFV.Host.VerifLib.bytes, s; rewrite unsigned_cbytes; reflexivity).
  split; [|split; [exact M|]].
  - unfold host_pre, s. rewrite zlength_cbytes.
    psplit; pdone.
  - unfold host_ret. rewrite M, BridgeHost.validate_host_bridge.
    unfold VH.vh_ret. destruct (HCm.host_model (ReqLineStep.zs u)) as [[[h p] up]|].
    + split; [|discriminate]. intros E.
      destruct (VH.does_alloc 0 up); [destruct (eq_dec q nullval)|];
        apply (f_equal (fun v => match v with Vlong i => Int64.signed i | _ => 0 end)) in E;
        vm_compute in E; discriminate.
    + split; reflexivity.
Qed.

(** *** [ngx_http_parse_header_line] *)

Definition hdr_pre shr shb shs shl r b buf s pos au fx st0 h0 i0 lc0 hs0 gv : Prop :=
  ltac:(pre_prop VHD.ngx_http_parse_header_line_spec
          (shr, shb, shs, shl, r, b, buf, s, pos, au, fx, st0, h0, i0, lc0, hs0, gv)).
Definition hdr_ret shr shb shs shl r b buf s pos au fx st0 h0 i0 lc0 hs0 gv : val :=
  ltac:(post_ret VHD.ngx_http_parse_header_line_spec
          (shr, shb, shs, shl, r, b, buf, s, pos, au, fx, st0, h0, i0, lc0, hs0, gv)).

(** The WITH values of a call from the header loop: no underscores in
    names allowed ([au = 0]), no upstream ([r->upstream = NULL]), a fresh
    line (state [sw_start], hash and index 0, empty lowcase buffer). *)
Definition hfx : VHD.fixed := VHD.Fx nullval nullval nullval nullval nullval nullval.
Definition lc0b : list Integers.byte := repeat Byte.zero 32.

Lemma hdr_phl x pos :
  VHD.phl (cbytes x) pos 0 hfx HDm.SStart 0 0 lc0b 0 = HDm.parse false false (ReqLineStep.zs x) pos HDm.fresh.
Proof.
  unfold VHD.phl, NginxFV.Hdr.VerifLib.bytes. rewrite unsigned_cbytes. reflexivity.
Qed.

Theorem hdr_call x pos r b buf gv :
  (0 < length x)%nat -> (0 <= pos <= Z.of_nat (length x))%Z ->
  let s := cbytes x in
  hdr_pre Tsh Tsh Tsh Tsh r b buf s pos 0 hfx HDm.SStart 0 0 lc0b 0 gv /\
  VHD.phl s pos 0 hfx HDm.SStart 0 0 lc0b 0 = HDm.parse false false (ReqLineStep.zs x) pos HDm.fresh /\
  hdr_ret Tsh Tsh Tsh Tsh r b buf s pos 0 hfx HDm.SStart 0 0 lc0b 0 gv =
    Vlong (Int64.repr (HDm.ret_code (HDm.parse false false (ReqLineStep.zs x) pos HDm.fresh))).
Proof.
  intros L P s. split; [|split; [apply hdr_phl|]].
  - unfold hdr_pre, s. rewrite zlength_cbytes.
    psplit; try pdone; cbn; auto.
  - unfold hdr_ret, s. rewrite hdr_phl. reflexivity.
Qed.

(** Every call the header loop [BridgeHeaders.hcaller] makes (and more:
    after any [ODone]) is covered by the contract, as long as the buffer
    after the request line is not empty: [hcov] lists the conditions at
    every position the loop can reach, and [hdr_calls] proves them.
    [Props_header.phl_ok_fresh] keeps each next position inside the
    buffer. *)
Fixpoint hcov (g : nat) (x : list Init.Byte.byte) (pos : Z) : Prop :=
  match g with
  | O => True
  | S g' =>
      (forall r b buf gv, hdr_pre Tsh Tsh Tsh Tsh r b buf (cbytes x) pos 0 hfx HDm.SStart 0 0 lc0b 0 gv) /\
      match HDm.parse false false (ReqLineStep.zs x) pos HDm.fresh with
      | HDm.ODone k _ => hcov g' x (k + 1)
      | _ => True
      end
  end.

Theorem hdr_calls g x pos :
  (0 < length x)%nat -> (0 <= pos <= Z.of_nat (length x))%Z -> hcov g x pos.
Proof.
  revert pos. induction g as [|g IH]; intros pos L P; [exact I|]. cbn [hcov]. split.
  - intros r b buf gv. exact (proj1 (hdr_call x pos r b buf gv L P)).
  - destruct (HDm.parse false false (ReqLineStep.zs x) pos HDm.fresh) as [m|k m|k m|m] eqn:E; try exact I.
    apply IH; [exact L|].
    rewrite <- hdr_phl in E.
    assert (Z : Zlength lc0b = 32) by reflexivity.
    assert (Pz : (0 <= pos <= Zlength (cbytes x))%Z) by (rewrite zlength_cbytes; exact P).
    destruct (NginxFV.Hdr.Props_header.phl_ok_fresh _ _ _ _ _ _ _ _ _ _ Pz Z E) as [[K1 K2] _].
    rewrite zlength_cbytes in K2. lia.
Qed.

(** *** [ngx_http_parse_chunked] *)

Definition chk_pre shb shc shs r b ctx buf s pos kt q0 sz0 len0 : Prop :=
  ltac:(pre_prop VCK.ngx_http_parse_chunked_spec (shb, shc, shs, r, b, ctx, buf, s, pos, kt, q0, sz0, len0)).
Definition chk_ret shb shc shs r b ctx buf s pos kt q0 sz0 len0 : val :=
  ltac:(post_ret VCK.ngx_http_parse_chunked_spec (shb, shc, shs, r, b, ctx, buf, s, pos, kt, q0, sz0, len0)).

(** The body loop [BridgeChunked.caller] calls the parser with no
    trailers allowed ([kt = 0]) and size 0 at a chunk boundary. *)
Theorem chk_call x pos q r b ctx buf len0 :
  (0 < length x)%nat -> (0 <= pos <= Z.of_nat (length x))%Z ->
  let s := cbytes x in
  chk_pre Tsh Tsh Tsh r b ctx buf s pos 0 q 0 len0 /\
  VCK.res_of s pos 0 q 0 = CKm.chunked false (ReqLineStep.zs x) pos q 0 /\
  chk_ret Tsh Tsh Tsh r b ctx buf s pos 0 q 0 len0 =
    Vlong (Int64.repr (CKm.r_rc (CKm.chunked false (ReqLineStep.zs x) pos q 0))).
Proof.
  intros L P s.
  assert (R : VCK.res_of s pos 0 q 0 = CKm.chunked false (ReqLineStep.zs x) pos q 0)
    by (unfold VCK.res_of, NginxFV.Chk.VerifLib.bytes, s; rewrite unsigned_cbytes; reflexivity).
  split; [|split; [exact R|]].
  - unfold chk_pre, s. rewrite zlength_cbytes.
    psplit; first [pdone | unfold CKm.MAXOFF; lia].
  - unfold chk_ret, VCK.vl. rewrite R. reflexivity.
Qed.

(** *** [ngx_http_process_request_header] *)

(** [c_prh_in] is the input the decision gives the model: the default
    server found, [allow_connect] off.  The contract covers it on the
    values the request line can produce (every field in its C range,
    [prh_in_valid]); the configuration that the contract also requires
    (server and log records, [vn_ok], [cands_ok], ...) is about the
    deployment and stays a premise (R3d).  With the virtual server found
    ([scode xs = NGX_OK]) and [allow_connect] 0 in the configuration
    found, the input the contract's result is computed on is the
    decision's. *)
Definition prh_ret RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h
    (xs : NginxFV.Prh.VsSetDefs.sres) (evs : list NginxFV.Prh.VsDefs.ev) : val :=
  ltac:(post_ret_ex2 (VP.ngx_http_process_request_header_spec RQ REG LG)
          (gv, sh, shw, shq, sh_ro, r, V, ds, vn, VNo, srvs, lgs, si, ci, acs, p_host, p_cl, p_te, p_ka, p_srv, x, h) xs evs).

Theorem prh_call mcode ver st :
  (0 <= mcode <= Int64.max_unsigned)%Z -> (0 <= ver <= Int64.max_unsigned)%Z ->
  (0 <= Z.of_nat (FvHttp.NgxReq.n_ctype st) <= Int.max_unsigned)%Z ->
  let x := D.c_prh_in mcode ver st in
  VP.prh_in_valid x /\
  forall V xs acs, NginxFV.Prh.VsSetDefs.scode xs = NginxFV.Prh.VsDefs.NGX_OK -> acs (NginxFV.Prh.VsSetDefs.rv_sc (VP.final_view V xs)) = 0%Z ->
    VP.prh_x x V xs acs = x /\
    forall RQ REG LG gv sh shw shq sh_ro r ds vn VNo srvs lgs si ci p_host p_cl p_te p_ka p_srv h evs,
      prh_ret RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs =
      Vlong (Int64.repr (Pm.out_ret (Pm.spec_process_request_header x))).
Proof.
  intros Hm Hv Hc x.
  assert (X : forall V xs acs, NginxFV.Prh.VsSetDefs.scode xs = NginxFV.Prh.VsDefs.NGX_OK ->
              acs (NginxFV.Prh.VsSetDefs.rv_sc (VP.final_view V xs)) = 0%Z -> VP.prh_x x V xs acs = x).
  { intros V xs acs E A. unfold VP.prh_x, VP.with_vs. rewrite E, A. reflexivity. }
  split.
  - unfold VP.prh_in_valid, x, D.c_prh_in. cbn. repeat split; try lia; rep_lia.
  - intros V xs acs E A. split; [exact (X V xs acs E A)|].
    intros. unfold prh_ret. rewrite (X V xs acs E A). reflexivity.
Qed.

(** *** [ngx_http_proxy_create_request] *)

(** The contract is parametric in the configured variables [gv] and the
    hidden-header hash [hidden]; at nginx's defaults for [proxy_pass]
    (Content-Length and Transfer-Encoding from the request, the
    [ngx_http_proxy_headers] names hidden) the bytes its postcondition
    says the function writes, followed by the body buffers it links after
    them, are the implementation's [cwrite_k]. *)
Theorem pcr_call hostv (q : D.creq) ks (cs : list NginxFV.Pcr.Verif_pcr_defs.hc) :
  map NginxFV.Pcr.Verif_pcr_defs.hc_h cs = map (I.c_hdrk) (combine (D.c_fs q) ks) ->
  NginxFV.Pcr.Verif_pcr_spec.out_bytes (NginxFV.SpecProxyRequest.proxy_vf 0 1)
    NginxFV.SpecProxyRequest.default_hidden (Z.of_nat (length (D.c_body q))) false
    (D.c_m q) (D.c_t q) (ReqLineStep.zs hostv) (NginxFV.SpecProxyRequest.default_entries 0 1) cs
  ++ D.c_body q = I.cwrite_k hostv q ks.
Proof.
  intros H. unfold NginxFV.Pcr.Verif_pcr_spec.out_bytes, I.cwrite_k. rewrite H. reflexivity.
Qed.

(** *** [ngx_http_process_connection] *)

(** The connection type the C function leaves in
    [r->headers_in.connection_type] ([HdrModel.conn_type], by its
    contract and [ConnTypePure.conn_type_pure]) on the NUL-terminated
    value is the one [BridgeConn.c_handle] stores, and fv-http's. *)
Theorem conn_call v ct :
  ~ In Init.Byte.x00 v ->
  NginxFV.Conn.HdrModel.conn_type (cbytes v ++ [Byte.zero]) ct =
  match NginxFV.SpecConnType.conn_type (ReqLineStep.zs v ++ [0%Z]) with
  | Some k => Vint (Int.repr k) | None => ct end.
Proof.
  intros _. rewrite NginxFV.Conn.ConnTypePure.conn_type_pure.
  unfold NginxFV.Conn.LibcGeneral.ub. rewrite map_app, unsigned_cbytes. reflexivity.
Qed.

(** ** VL04: the end-to-end statement *)

(** One statement for nginx 1.31.10: the C functions meet their
    contracts (VST), the decision's calls are instances of those
    contracts with their preconditions met (on buffers shorter than
    [SIZE_MAX], a non-empty header buffer), and the implementation that
    makes these calls in nginx's order forwards no smuggled request
    ([impl_no_smuggle]). *)
Theorem nginx_c_no_smuggle :
  CodeContracts /\
  (forall x r b buf fx gv,
     rl_pre Tsh Tsh Tsh Tsh r b buf (cbytes x) (Zlength (cbytes x) + 1) 0 RLm.fresh fx gv /\
     VRL.res_of (cbytes x) 0 RLm.fresh = RLm.parse (ReqLineStep.zs x) 0 RLm.fresh) /\
  (forall u host d portp pv pool, (Z.of_nat (length u) < Int64.max_unsigned)%Z ->
     host_pre Tsh Tsh Tsh host d (cbytes u) portp pv pool 0 /\
     HCm.host_model (NginxFV.Host.VerifLib.bytes (cbytes u)) = HCm.host_model (ReqLineStep.zs u)) /\
  (forall g x pos, (0 < length x)%nat -> (0 <= pos <= Z.of_nat (length x))%Z -> hcov g x pos) /\
  (forall x pos q r b ctx buf len0, (0 < length x)%nat -> (0 <= pos <= Z.of_nat (length x))%Z ->
     chk_pre Tsh Tsh Tsh r b ctx buf (cbytes x) pos 0 q 0 len0 /\
     VCK.res_of (cbytes x) pos 0 q 0 = CKm.chunked false (ReqLineStep.zs x) pos q 0) /\
  (forall (early : FvHttp.Bytes.bytes -> FvHttp.Bytes.bytes -> bool) (hostv : FvHttp.Bytes.bytes)
     (part : FvHttp.Bytes.bytes -> list FvHttp.Bytes.bytes) (q : FvHttp.Spec.Profile) (O : Type) (orgsB orgsF : nat -> O),
     hostv <> [] -> (forall b, concat (part b) = b) ->
     forall c, I.CReach early hostv (FvHttp.InstH1.spec_full_mr q) c -> ImplSecure.AllFwdable hostv c ->
     forall i a, nth_error (I.u_got (I.cu c)) i = Some a ->
       exists w, nth_error (I.k_fwd (I.ck c)) i = Some w /\
                 FvHttp.ScopeCompose.R_chain FvHttp.SpRun.req_sim hostv a (FvHttp.InstH1.qw_full w)).
Proof.
  split; [exact code_contracts|]. split.
  { intros x r b buf fx gv. destruct (rl_call x r b buf fx gv) as (P & R & _). split; assumption. }
  split.
  { intros u host d portp pv pool L. destruct (host_call u host d portp pv pool nullval L) as (P & M & _). split; assumption. }
  split; [exact hdr_calls|]. split.
  { intros x pos q r b ctx buf len0 L P. destruct (chk_call x pos q r b ctx buf len0 L P) as (Q & R & _). split; assumption. }
  intros early hostv part q O orgsB orgsF Hh Hp c R F.
  exact (ImplSecure.impl_no_smuggle early hostv part q O orgsB orgsF Hh Hp c R F).
Qed.
