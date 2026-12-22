(** * IV63-IV70: one request through nginx's functions, from their contracts

    [IVNgxReqState.JRun] (bridge/) takes one request through the five
    stages, and [IVNgxState] proves what follows for any relations of
    single calls.  This file is compiled where the VST contracts are.

    What the stages leave unchanged, and what a stage finds, is here read
    off the contracts:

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
      were, and [content_length_n] and [chunked] as answered;
    - IV69 [joint_refines_c], [joint_idec_c]: every run of the stages at
      the relations read off the contracts ends as the reference decision;
    - IV70 [joint_exists_c], [joint_accepts_c]: and there is one, for every
      line of bytes and header lines that the header caller can store.

    What is still by reading: that nginx's caller makes these calls in
    this order on one [r], and writes nothing else to these fields between
    them (the loop of [ngx_http_process_request_headers] around the
    handlers, [ngx_http_alloc_request],
    [ngx_http_process_request] and [ngx_http_read_early_body]); that the
    units' copies of the struct with other layouts ([Prh], [Hnd], [RL])
    name the same fields (layout-matrix.tsv); and that a contract is read
    as a relation on calls (row N8h).  docs/iv-v7.md lists them. *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From Stdlib Require Import List String.
From NginxFV Require SpecHeadersIn SpecHostCheck SpecTarget SpecKeepalive SpecPrhHeader SpecPrhCall SpecProcessLine SpecRequestLine.
From NginxFV.Conn Require HdrDefs ngx_http_header_handlers.
From NginxFV.Prh Require VsDefs VsSetDefs PrhVsLayout PrhDefs.
From NginxFV.Hnd Require KaDefs KaWit.
From FvNgxBridge Require ImplDecide IVNgxClose IVNgxHand IVNgxPrh IVNgxReqState IVNgxState.
From FvNgxE2E Require KeepLink HandLink TargetLink HostLink PrhLink StateMem StateMem2 StateLine.
Import ListNotations.

Module Q := FvNgxBridge.IVNgxReqState.
Module IS := FvNgxBridge.IVNgxState.
Module HA := FvNgxBridge.IVNgxHand.
Module HK := NginxFV.SpecHostCheck.
Module RL := NginxFV.SpecRequestLine.
Module S := NginxFV.SpecHeadersIn.
Module P := NginxFV.SpecPrhHeader.
Module K := NginxFV.SpecKeepalive.
Module HL := FvNgxE2E.HandLink.
Module HO := FvNgxE2E.HostLink.
Module PH := FvNgxE2E.PrhLink.
Module TG := FvNgxE2E.TargetLink.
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
  S.Lines PH.CallR_c Disp ls s o -> S.Lines (HA.gCall ver) Disp ls s o.
Proof.
  intros W H.
  assert (One : forall l h x, S.Handle1 PH.CallR_c Disp l h x -> S.Handle1 (HA.gCall ver) Disp l h x).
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
    let post := FvNgxE2E.KeepLink.prh_post_sep RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs in
    Q.Rec q x' ->
    In (field_at shw treq (DOT _method) (Vlong (Int64.repr (K.ka_method (Q.ka_of q')))) r) post /\
    In (field_at shw treq (DOT _http_version) (Vlong (Int64.repr (K.ka_version (Q.ka_of q')))) r) post /\
    In (field_at shw treq (DOT _headers_in)
          (headers_in_val p_host p_cl p_te p_ka (in_server_len x) p_srv (Q.rq_cl q') (Q.rq_ka q') (K.ka_ctype (Q.ka_of q')) (Q.rq_ch q')) r) post.
  Proof.
    cbv zeta. intros R.
    destruct (FvNgxE2E.KeepLink.prh_keeps RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs)
      as ((_ & A) & (_ & B) & (_ & C)).
    pose proof (Q.rc_method _ _ R) as E1. pose proof (Q.rc_ver _ _ R) as E2. pose proof (Q.rc_ctype _ _ R) as E3.
    change (in_method x = Q.rq_method q) in E1. change (in_http_version x = Q.rq_ver q) in E2. change (in_connection_type x = S.ctype (Q.rq_hin q)) in E3.
    unfold Q.ka_of, Q.with_prh, Q.rq_method in *. cbn [K.ka_method K.ka_version K.ka_ctype Q.rq_p Q.rq_ver Q.rq_hin Q.rq_cl Q.rq_ka Q.rq_ch].
    rewrite <- E1, <- E2, <- E3. split; [exact A|]. split; [exact B|exact C].
  Qed.
End Prh.

(** ** IV69: the joint refinement, at the relations read off the contracts *)

Section Joint.
  Variable on : S.guard -> bool.
  Variable T : NginxFV.SpecHash.table S.target.
  Hypothesis HT : S.RunTable on T.
  Variable ge : genv.

  (** One request through nginx's functions: the Host check, the six
      handlers and the lookup, the header processing, the target and the
      keep-alive decision. *)
  Definition JRun_c := Q.JRun HO.CheckC PH.CallR_c (HA.gDisp T) PH.PrhCall TG.CTarget (Ka.KaRun ge).

  Definition handlers_c : HA.HandlerContracts on PH.CallR_c (HA.gDisp T) :=
    HL.c_contracts on (HO.HCall PH.Last2) T (HO.hcall_rest PH.Last2 PH.last_two) HT.

  Theorem joint_refines_c s fs out : JRun_c s (map HA.zline fs) out -> IS.Ends s fs out.
  Proof.
    exact (IS.joint_refines on HO.CheckC PH.CallR_c (HA.gDisp T) PH.PrhCall TG.CTarget (Ka.KaRun ge)
             handlers_c PH.prh_call HO.check_contract TG.c_target_of (FvNgxE2E.KeepLink.keepalive_of ge) s fs out).
  Qed.

  Definition joint_local_c := IS.joint_local on HO.CheckC PH.CallR_c (HA.gDisp T) PH.PrhCall TG.CTarget (Ka.KaRun ge) handlers_c PH.prh_call.
  Definition joint_idec_c := IS.joint_idec on HO.CheckC PH.CallR_c (HA.gDisp T) PH.PrhCall TG.CTarget (Ka.KaRun ge)
    handlers_c PH.prh_call HO.check_contract TG.c_target_of (FvNgxE2E.KeepLink.keepalive_of ge).
End Joint.

(** ** IV70: joint existence *)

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

Lemma prh_all x : IS.Small x -> P.in_vs_ok x = true -> exists o, PH.PrhCall x o.
Proof.
  intros (A & B & C & D & E & F & G) V. eexists. apply PH.prh_call_total; [|exact V]. unfold RL.M64 in G. unfold NginxFV.Prh.PrhDefs.prh_in_valid.
  change Int64.max_unsigned with 18446744073709551615. change Int64.min_signed with (-9223372036854775808).
  change Int64.max_signed with 9223372036854775807. change Int.max_unsigned with 4294967295. lia.
Qed.

Section Exists.
  Variable on : S.guard -> bool.
  Variable T : NginxFV.SpecHash.table S.target.
  Hypothesis HT : S.RunTable on T.

  Local Notation LineOk := PH.Trim.

  Lemma calls_all h f l s : IS.Good s -> FvNgxBridge.IVNgxPrh.bytes_line l -> LineOk l -> exists o, PH.CallR_c h f l s o.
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

  (** Every line that the parser accepts, with header lines that the
      header caller can store ([IVNgxState.caller_lines]), has a run of
      the program's relations through one state. *)
  Theorem joint_exists_c s fs : StreamOk s -> Forall (fun f => LineOk (HA.zline f)) fs ->
    RL.r_rc (RL.parse s 0 RL.fresh) = RL.NGX_OK -> exists out, JRun_c T KW.wge s (map HA.zline fs) out.
  Proof.
    exact (IS.joint_exists on HO.CheckC PH.CallR_c (HA.gDisp T) PH.PrhCall TG.CTarget (Ka.KaRun KW.wge) (handlers_c on T HT)
             StreamOk check_all LineOk calls_all (fun k => ex_intro _ _ eq_refl) prh_all target_all keep_all s fs).
  Qed.

  (** Where the reference accepts: there is an accepting run, and every
      run accepts. *)
  Definition joint_accepts_c :=
    IS.joint_accepts on HO.CheckC PH.CallR_c (HA.gDisp T) PH.PrhCall TG.CTarget (Ka.KaRun KW.wge) (handlers_c on T HT)
      PH.prh_call HO.check_contract TG.c_target_of (FvNgxE2E.KeepLink.keepalive_of KW.wge)
      StreamOk check_all LineOk calls_all (fun k => ex_intro _ _ eq_refl) prh_all target_all keep_all.
End Exists.
