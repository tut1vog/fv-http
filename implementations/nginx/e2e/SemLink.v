(** * IV72, IV77: nginx's functions make one implementation semantics

    The implementation layer (docs/iv-v8.md) at the relations read off the
    VST contracts and Clight executions ([SemHost], [SemHand], [SemPrh],
    [SemTarget], [SemKeep]).  No reference parser, no profile, no
    connection model is loaded: tools/build-semantics.sh builds this file
    with none of them present.

    What the stages leave unchanged, and what a stage finds, is read off
    the contracts:

    - IV63 [StateLine.line_to_state]: a run of [ngx_http_process_request_line]'s
      contract that reaches the header reader hands it a request that
      holds the parser's fields and version, the Host check's answer on
      the same line, and the line's bytes: the states [q1], [q2] of the
      stages [LineStep] and [HostStep];
    - IV64 [new_state]: the zeroed fields of a new request are the shared
      memory [StateMem.St] of [hst0];
    - IV65 [call_state], [lines_state]: the answer of a call in [CallR_c]
      is the new state in the contract on [St]; so the states between the
      calls of the loop are the successive contents of one memory;
    - IV66 [first_value]: what [St h] holds in a field: NULL,
      or the first line of the model's state, at its address;
    - IV68 [prh_to_close]: after [ngx_http_process_request_header] the
      request holds the three fields that [ngx_http_handler] reads as they
      were, and [content_length_n] and [chunked] as answered.

    Then, for any configuration [C] and any rule [Srv] for the server
    name:

    - [JRun_c], [WRun_c]: one request through these functions, from its
      lines and from bytes; [calls_c]: they meet all the contracts;
    - [run_is_fun_c], [obs_state_c], [accepted_request_c], [result_det_c]:
      the theorems of [IVNgxSemRun] and [IVNgxSemObs] at them;
    - [run_exists_c]: there is a run.

    What is still by reading is listed in docs/iv-v8.md: that nginx's
    caller makes these calls in this order on one [r], and writes nothing
    else to these fields between them; that the units' copies of the
    struct with other layouts name the same fields; that a contract is
    read as a relation on calls (row N8h). *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From Stdlib Require Import List String.
From NginxFV Require SpecHeadersIn SpecHostCheck SpecTarget SpecKeepalive SpecPrhHeader SpecPrhCall SpecProcessLine SpecRequestLine.
From NginxFV.Conn Require HdrDefs ngx_http_header_handlers.
From NginxFV.Prh Require VsDefs VsSetDefs PrhVsLayout PrhDefs.
From NginxFV.Hnd Require KaDefs KaWit.
From FvNgxBridge Require IVNgxReqState IVNgxSemCall IVNgxSemRun IVNgxSemObs.
From FvNgxE2E Require SemKeep SemHand SemTarget SemHost SemPrh StateMem StateMem2 StateLine.
Import ListNotations.

Module Q := FvNgxBridge.IVNgxReqState.
Module SC := FvNgxBridge.IVNgxSemCall.
Module G := FvNgxBridge.IVNgxSemRun.
Module OB := FvNgxBridge.IVNgxSemObs.
Module HK := NginxFV.SpecHostCheck.
Module RL := NginxFV.SpecRequestLine.
Module S := NginxFV.SpecHeadersIn.
Module P := NginxFV.SpecPrhHeader.
Module K := NginxFV.SpecKeepalive.
Module HL := FvNgxE2E.SemHand.
Module HO := FvNgxE2E.SemHost.
Module PH := FvNgxE2E.SemPrh.
Module TG := FvNgxE2E.SemTarget.
Module SM := FvNgxE2E.StateMem.
Module SM2 := FvNgxE2E.StateMem2.
Module Ka := NginxFV.Hnd.KaDefs.
Module KW := NginxFV.Hnd.KaWit.

Local Notation ub := (map Byte.unsigned).

(** ** IV64: a new request *)

Section New.
  Import NginxFV.Conn.HdrDefs.
  Import NginxFV.Conn.ngx_http_header_handlers.

  (** [ngx_http_alloc_request] zeroes the request: the 31 fields are NULL
      and [connection_type] is 0.  With the fields that the handlers only
      read, that is the shared memory of [hst0]. *)
  Theorem new_state r c lg ver F sl sd pv : field_compatible treq [] r -> 0 <= sl <= Int64.max_unsigned ->
    iter_sepcon (fun n => data_at Tsh (tptr telt) nullval (slot r (SM.slot_at n))) (seq 0 31) *
    field_at Tsh treq (DOT _headers_in DOT _connection_type) (vi 0) r * SM.rest r c lg ver F sl sd pv
    |-- SM.St r c lg ver S.hst0.
  Proof.
    intros Fr Sl. unfold SM.St. Exists (fun _ : nat => @nil SM.elt) F sl sd pv.
    rewrite prop_true_andp.
    - change (S.ctype S.hst0) with 0. apply sepcon_derives; [apply sepcon_derives|]; [|apply derives_refl|apply derives_refl].
      unfold SM.all_fields. apply iter_sepcon_derives. intros n _. unfold SM.field_mem, SM.hpairs, SM.bodies, hashes.
      cbn [map cells fold_right iter_sepcon]. rewrite !sepcon_emp. apply derives_refl.
    - split; [|split; [exact Fr|exact Sl]]. split; [intros n f _; reflexivity|]. split; [intros n; constructor|]. cbn. lia.
  Qed.
End New.

(** ** IV65: the calls of the loop on one state *)

(** The answer of a call is the new state that the contract on the shared
    memory ([StateMem.state_spec]) names, at any version that a request
    line can have. *)
Theorem call_state ver h f l s o : ver < 2000 -> PH.CallR_c h f l s o -> o = S.call_fun ver h f l s.
Proof.
  intros W H. destruct h; cbn [PH.CallR_c HL.CCall HO.HCall PH.Last2] in H; cbn [S.call_fun].
  - exact (HO.host_call _ _ _ H).
  - exact (HL.conn_call _ _ _ _ H).
  - destruct (PH.proxy_call _ _ H) as (v & V & ->). unfold S.call_proxy_connection.
    destruct (Z.leb_spec 2000 v); [lia|]. destruct (Z.leb_spec 2000 ver); [lia|reflexivity].
  - exact (HL.unique_call _ _ _ _ H).
  - exact (PH.ua_call _ _ _ _ H).
  - exact (HL.line_call _ _ _ _ H).
Qed.

(** So a run of the loop at the program's relation goes through the
    states that the contracts on [St] name: each call finds in memory
    what the one before left. *)
Theorem lines_state ver Disp ls s o : ver < 2000 ->
  S.Lines PH.CallR_c Disp ls s o -> S.Lines (SC.gCall ver) Disp ls s o.
Proof.
  intros W H.
  assert (One : forall l h x, S.Handle1 PH.CallR_c Disp l h x -> S.Handle1 (SC.gCall ver) Disp l h x).
  { intros l h x ([[k f]|] & D & E); [exists (Some (k, f))|exists None]; (split; [exact D|]); [exact (call_state ver k f l h x W E)|exact E]. }
  induction H as [h|l ls h E|l ls h h' o E _ IH]; [constructor|constructor; exact (One _ _ _ E)|econstructor; [exact (One _ _ _ E)|exact IH]].
Qed.

(** ** IV66: what the state holds in a field *)

Section First.
  Import NginxFV.Conn.HdrDefs.
  Import NginxFV.Conn.ngx_http_header_handlers.

  (** NULL if no line was stored; else the address of the first one, whose
      value bytes in memory are those of the model's state: what
      [IVNgxReqState.Rec] says of [host], [content_length],
      [transfer_encoding] and [keep_alive]. *)
  Theorem first_value m h n f : SM.Holds m h -> nth_error SM.slots31 n = Some f ->
    (forall r, SM.field_mem r n (m n) = (data_at Tsh (tptr telt) (SM2.first_p (m n)) (slot r (SM.slot_at n)) *
      SM2.first_mem (m n) * SM2.others_of (m n))%logic) /\
    (SM2.first_p (m n) = nullval <-> S.slots h f = []) /\
    option_map ub (option_map SM.vb (hd_error (m n))) = Q.first h f.
  Proof.
    intros (A & B & _) N. split; [intros r; exact (SM2.field_first r n (m n) (B n))|]. rewrite (A n f N). split.
    - rewrite (SM2.first_null (m n) (B n)). destruct (m n); split; intros E; try discriminate E; reflexivity.
    - unfold Q.first. rewrite (A n f N). pose proof (B n) as E. destruct (m n) as [|e es]; [reflexivity|]. cbn [map hd_error option_map].
      exact (f_equal Some (SM.vb_ub e (Forall_inv E))).
  Qed.
End First.

(** ** IV68: from the header processing to the close decision *)

Section Prh.
  Import NginxFV.Prh.VsDefs.
  Import NginxFV.Prh.VsSetDefs.
  Import NginxFV.SpecPrhHeader.
  Import NginxFV.Prh.PrhDefs.
  Import NginxFV.Prh.ngx_http_process_request_header.
  Import NginxFV.Prh.PrhVsLayout.

  (** The call is made on the request [q] ([Rec]) and answers [o]; after
      it, [*r] holds the fields of [with_prh q o]: [method],
      [http_version] and [connection_type] as they were, which is what
      [ngx_http_handler] reads ([IVNgxReqState.ka_of]), and
      [content_length_n], [keep_alive_n] and [chunked] as answered. *)
  Theorem prh_to_close q RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs :
    let x' := prh_x x V xs acs in
    let q' := Q.with_prh q (spec_process_request_header x') in
    let post := FvNgxE2E.SemKeep.prh_post_sep RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs in
    Q.Rec q x' ->
    In (field_at shw treq (DOT _method) (Vlong (Int64.repr (K.ka_method (Q.ka_of q')))) r) post /\
    In (field_at shw treq (DOT _http_version) (Vlong (Int64.repr (K.ka_version (Q.ka_of q')))) r) post /\
    In (field_at shw treq (DOT _headers_in)
          (headers_in_val p_host p_cl p_te p_ka (in_server_len x) p_srv (Q.rq_cl q') (Q.rq_ka q') (K.ka_ctype (Q.ka_of q')) (Q.rq_ch q')) r) post.
  Proof.
    cbv zeta. intros R.
    destruct (FvNgxE2E.SemKeep.prh_keeps RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs)
      as ((_ & A) & (_ & B) & (_ & C)).
    pose proof (Q.rc_method _ _ R) as E1. pose proof (Q.rc_ver _ _ R) as E2. pose proof (Q.rc_ctype _ _ R) as E3.
    change (in_method x = Q.rq_method q) in E1. change (in_http_version x = Q.rq_ver q) in E2. change (in_connection_type x = S.ctype (Q.rq_hin q)) in E3.
    unfold Q.ka_of, Q.with_prh, Q.rq_method in *. cbn [K.ka_method K.ka_version K.ka_ctype Q.rq_p Q.rq_ver Q.rq_hin Q.rq_cl Q.rq_ka Q.rq_ch].
    rewrite <- E1, <- E2, <- E3. split; [exact A|]. split; [exact B|exact C].
  Qed.
End Prh.

(** ** IV72: one request, at the relations read off the contracts *)

Section Joint.
  Variable on : S.guard -> bool.
  Variable T : NginxFV.SpecHash.table S.target.
  Hypothesis HT : S.RunTable on T.
  Variable ge : genv.
  Variable C : Q.conf.
  Variable Srv : Q.srvR.

  (** One request through nginx's functions: the Host check, the six
      handlers and the lookup, the header processing, the target and the
      keep-alive decision. *)
  Definition JRun_c := Q.JRun C Srv HO.CheckC PH.CallR_c (SC.gDisp T) PH.PrhCall TG.CTarget (Ka.KaRun ge).

  Definition handlers_c : SC.HandlerContracts on PH.CallR_c (SC.gDisp T) :=
    HL.c_contracts on (HO.HCall PH.Last2) T (HO.hcall_rest PH.Last2 PH.last_two) HT.

  Theorem calls_c : SC.Calls on HO.CheckC PH.CallR_c (SC.gDisp T) PH.PrhCall TG.CTarget (Ka.KaRun ge).
  Proof.
    exact (SC.mkCalls on HO.CheckC PH.CallR_c (SC.gDisp T) PH.PrhCall TG.CTarget (Ka.KaRun ge)
      HO.check_contract handlers_c PH.prh_call TG.c_target (FvNgxE2E.SemKeep.keepalive_of ge)).
  Qed.

  (** Every run of nginx's functions is a value of [IVNgxSemRun.sem_fun],
      at answers that the configuration [C] allows. *)
  Theorem run_is_fun_c s ls out : JRun_c s ls out ->
    exists vs a n, G.sem_fun on vs a n s ls = Some out /\ G.Asked C out (RL.r_st (RL.parse s 0 RL.fresh)) vs a n.
  Proof. exact (G.run_is_fun on C Srv _ _ _ _ _ _ calls_c s ls out). Qed.

  (** IV77: what is observed of an accepted request. *)
  Theorem obs_state_c s ls q t o c : JRun_c s ls (Q.Acc q t o c) ->
    let r := OB.obs_of ls q t c in let m := RL.r_st (RL.parse s 0 RL.fresh) in
    exists ver h, RL.r_rc (RL.parse s 0 RL.fresh) = RL.NGX_OK /\ RL.r_version (RL.parse s 0 RL.fresh) = Some ver /\ 1000 <= ver < 2000 /\ G.host_okb s m = true /\
      G.lines_fun on ls S.hst0 = Some h /\ Q.rq_hin q = h /\
      OB.ob_line r = OB.mkLobs (RL.s_method m) (OB.method_bytes s m) ver (NginxFV.SpecTarget.target_history s) (NginxFV.SpecTarget.uri_bytes s m) /\
      NginxFV.SpecTarget.TargetP s (OB.lo_target (OB.ob_line r)) /\
      OB.ob_fields r = ls /\ OB.ob_host r = Q.first h "host"%string /\ OB.ob_cl r = Q.first h "content_length"%string /\
      OB.ob_te r = Q.first h "transfer_encoding"%string /\ OB.ob_ctype r = S.ctype h /\
      OB.ob_cl_n r = match OB.ob_cl r with Some v => OB.num v | None => -1 end /\
      OB.ob_chunked r = match OB.ob_te r with Some _ => 1 | None => 0 end /\
      OB.ob_closes r = (K.handler_keepalive (K.mkKaIn (RL.s_method m) (S.ctype h) ver 0) =? 0).
  Proof. exact (OB.obs_state on C Srv _ _ _ _ _ _ calls_c s ls q t o c). Qed.

  Theorem accepted_request_c s ls q t o c : JRun_c s ls (Q.Acc q t o c) ->
    let r := OB.obs_of ls q t c in let ver := OB.lo_version (OB.ob_line r) in
    (OB.ob_host r <> None \/ ver <= 1000) /\
    match OB.ob_te r with
    | Some v => 1001 <= ver /\ OB.is_ck v = true /\ OB.ob_cl r = None /\ OB.ob_body r = OB.BdChunked
    | None => OB.ob_body r = match OB.ob_cl r with Some v => OB.bdec_of (OB.num v) 0 | None => OB.BdNone end
    end /\
    (forall v, OB.ob_cl r = Some v -> OB.num v <> -1) /\
    (OB.lo_code (OB.ob_line r) = P.NGX_HTTP_CONNECT -> ver = 1001 /\ OB.ob_te r = None /\ OB.ob_cl_n r <= 0 /\ exists a, Q.cf_connect C a /\ a <> 0) /\
    OB.lo_code (OB.ob_line r) <> P.NGX_HTTP_TRACE.
  Proof. exact (OB.accepted_request on C Srv _ _ _ _ _ _ calls_c s ls q t o c). Qed.

  Theorem result_det_c s ls j j' body rest :
    (forall b, Q.cf_lookup C b -> b = true) -> (forall a a', Q.cf_connect C a -> Q.cf_connect C a' -> a = a') ->
    JRun_c s ls j -> JRun_c s ls j' -> OB.view s ls j body rest = OB.view s ls j' body rest.
  Proof. exact (OB.result_det on C Srv _ _ _ _ _ _ calls_c s ls j j' body rest). Qed.

  (** IV75: from bytes, with the runs of the three callers. *)
  Definition WRun_c := OB.WRun C Srv HO.CheckC PH.CallR_c (SC.gDisp T) PH.PrhCall TG.CTarget (Ka.KaRun ge).
End Joint.

(** ** There is a run *)

Lemma ub_repr s : Forall NginxFV.SpecTarget.isb s -> ub (map Byte.repr s) = s.
Proof.
  intros B. rewrite map_map. induction B as [|z v Hz _ IH]; [reflexivity|]. cbn [map]. rewrite IH. f_equal. apply Byte.unsigned_repr.
  unfold NginxFV.SpecTarget.isb in Hz. change Byte.max_unsigned with 255. lia.
Qed.

(** Bytes, and a length that fits in a [size_t]. *)
Definition StreamOk (s : list Z) : Prop := Forall NginxFV.SpecTarget.isb s /\ Zlength s < Int64.max_unsigned.

Lemma seg_ok s i j : StreamOk s -> StreamOk (NginxFV.SpecProcessLine.seg s i j).
Proof.
  unfold NginxFV.SpecProcessLine.seg. intros [B L]. split.
  - apply Forall_forall. intros z Hz. apply (proj1 (Forall_forall _ _) B). rewrite <- (firstn_skipn (Z.to_nat i) s). apply in_or_app. right.
    rewrite <- (firstn_skipn (Z.to_nat (j - i)) (skipn (Z.to_nat i) s)). apply in_or_app. left. exact Hz.
  - rewrite Zlength_correct in *. rewrite length_firstn, length_skipn. lia.
Qed.

Lemma check_all s : StreamOk s -> HK.HostTotal HO.CheckC s.
Proof.
  intros B i j. destruct (seg_ok s i j B) as [B' L']. eexists. rewrite <- (ub_repr _ B'). apply HO.check_total. rewrite Zlength_map. exact L'.
Qed.

Lemma target_all s : StreamOk s -> RL.r_rc (RL.parse s 0 RL.fresh) = RL.NGX_OK -> exists t, TG.CTarget s t.
Proof.
  intros [B L] Ok.
  set (k := TG.Call Tsh Tsh Tsh Tsh nullval nullval (Vptr 1%positive Ptrofs.zero) (map Byte.repr s) (Zlength s)
    (NginxFV.RL.Verif_request_line_defs.Fx nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval)
    (fun _ => nullval)).
  destruct (TG.c_target_total k) as [t H].
  - change (Ptrofs.unsigned Ptrofs.zero + Zlength (map Byte.repr s) < Ptrofs.modulus). rewrite Zlength_map, Ptrofs.unsigned_zero.
    change Ptrofs.modulus with 18446744073709551616. change Int64.max_unsigned with 18446744073709551615 in L. lia.
  - change (Vlong (Int64.repr (RL.r_rc (RL.parse (ub (map Byte.repr s)) 0 RL.fresh))) = Vlong (Int64.repr 0)). rewrite (ub_repr s B), Ok. reflexivity.
  - exists t. rewrite <- (ub_repr s B). exact H.
Qed.

Lemma prh_all x : G.Small x -> P.in_vs_ok x = true -> exists o, PH.PrhCall x o.
Proof.
  intros (A & B & C & D & E & F & G) V. eexists. apply PH.prh_call_total; [|exact V]. unfold RL.M64 in A, G. unfold NginxFV.Prh.PrhDefs.prh_in_valid.
  change Int64.max_unsigned with 18446744073709551615. change Int64.min_signed with (-9223372036854775808).
  change Int64.max_signed with 9223372036854775807. change Int.max_unsigned with 4294967295. lia.
Qed.

Lemma small0 : 0 <= 0 < RL.M64.
Proof. unfold RL.M64. lia. Qed.

Section Exists.
  Variable on : S.guard -> bool.
  Variable T : NginxFV.SpecHash.table S.target.
  Hypothesis HT : S.RunTable on T.

  Local Notation LineOk := PH.Trim.

  Lemma calls_all h f l s : G.Good s -> G.bytes_line l -> LineOk l -> exists o, PH.CallR_c h f l s o.
  Proof.
    intros G B K. eexists. apply PH.call_total_c; [|exact K|exact (proj2 G)].
    refine (Forall_impl _ _ B). intros z Hz. unfold HL.is_byte. change Byte.max_unsigned with 255. cbv beta in Hz. lia.
  Qed.

  Lemma keep_all i : 0 <= K.ka_method i < RL.M64 -> 0 <= K.ka_ctype i <= 2 -> 0 <= K.ka_version i < 2000 -> K.ka_old i = 0 ->
    exists k, Ka.KaRun KW.wge i k.
  Proof.
    unfold RL.M64. intros A B C D. exists (K.handler_keepalive i). apply KW.ka_run_exact; try lia;
      change Int64.max_unsigned with 18446744073709551615; lia.
  Qed.

  (** In every configuration whose lookup can succeed and that has a value
      of [allow_connect], every line that the parser accepts, with header
      lines that the header caller can store ([IVNgxAgent.value_clean]),
      has a run of nginx's functions through one state. *)
  Theorem run_exists_c C s ls : Q.cf_lookup C true -> (exists a, Q.cf_connect C a) ->
    StreamOk s -> Forall G.bytes_line ls -> Forall LineOk ls ->
    RL.r_rc (RL.parse s 0 RL.fresh) = RL.NGX_OK -> exists out, JRun_c T KW.wge C Q.any_srv s ls out.
  Proof.
    intros CL CC.
    exact (G.run_exists on C Q.any_srv HO.CheckC PH.CallR_c (SC.gDisp T) PH.PrhCall TG.CTarget (Ka.KaRun KW.wge) (calls_c on T HT KW.wge)
             StreamOk LineOk check_all calls_all (fun k => ex_intro _ _ eq_refl) prh_all target_all keep_all CL CC
             (fun q => ex_intro _ 0 I) (fun q => ex_intro _ 0 (conj small0 I)) s ls).
  Qed.
End Exists.
