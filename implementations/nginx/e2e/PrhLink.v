(** * IV52-IV59: the header processing result and the last two handlers, from their VST contracts

    Compiled where the VST proofs are (tools/build-e2e.sh, units [Prh],
    [Conn], [Uniq]).  [HostLink] left two premises about nginx's local
    code: the contract of the relation [PrhR], and the contracts of the
    User-Agent and Proxy-Connection handlers ([RestC2]).  Here:

    - [PrhCall] (IV53): the record of a call of
      [ngx_http_process_request_header] and its answer, read off the
      postcondition of [body_ngx_http_process_request_header]: the
      returned value, [content_length_n], [chunked] and [keep_alive_n] in
      [headers_in], and the calls of [ngx_http_finalize_request] in the
      trace.  [prh_call]: the answer is the function model's;
    - [PrhC] (IV52, IV54): [SpecPrhCall.PrhP PrhCall]; [prh_contract_c]:
      it satisfies the contract [lc_prh];
    - [UaCall] and [ProxyCall] (IV55-IV57): the two handlers;
      [last_two]: [RestC2] holds of them.  The value that the User-Agent
      contract speaks of is the line's own, with the NUL that the caller
      writes (IV-F11): so its relation answers on lines whose value does
      not end in a space ([Trim]), which is every line that nginx's header
      caller stores ([IVNgxAgent.value_clean]);
    - [CallR_c]: all six handlers, with no parameter left;
    - [local_contracts_all] (IV58): the five relations of
      [LocalContracts], each read off a VST contract or a Clight
      execution.  Its only premise is about the contents of nginx's hash
      table of headers ([RunTable]).  The premises about single calls are
      in the relations: the environment's part ([SpecPrhCall.Env],
      [HostCall], [CheckC]) and the representation of the memory
      ([SpecPrhCall.Rep], [L] in the handlers' relations);
    - [conn_evidence_all], [conn_profile_all] (IV59): the connection
      model with these five relations;
    - [env_failure] (IV-F10): where the environment fails, the Host
      handler returns NGX_ERROR on a value the model accepts.  So the
      condition is needed, and nothing is concluded there.

    As in HandLink.v, a contract read as a relation on calls is a reading
    of partial correctness (row N8h), not a run of the Clight code. *)

Require Import VST.floyd.proofauto.
From Stdlib Require Import List.
From NginxFV Require SpecPrhHeader SpecPrhCall SpecHeadersIn SpecHash SpecRequestLine.
From NginxFV.Prh Require VsDefs VsSetDefs PrhVsLayout PrhVsConf PrhDefs Verif_prh_header.
From NginxFV.Conn Require HdrModel HdrDefs Verif_ua ngx_http_header_handlers.
From NginxFV.Uniq Require HdrDefs Verif_proxy ngx_http_header_handlers.
From NginxFV.PHost Require HostDefs.
From FvHttp Require Bytes Spec NgxReq.
From FvNgxBridge Require ImplDecide PCNgxDecide IVNgxClose IVNgxHand IVNgxPrh.
From FvNgxE2E Require KeepLink HandLink TargetLink HostLink.
Import ListNotations.

Module P := NginxFV.SpecPrhHeader.
Module PC := NginxFV.SpecPrhCall.
Module BP := FvNgxBridge.IVNgxPrh.
Module HL := FvNgxE2E.HandLink.
Module HO := FvNgxE2E.HostLink.
Module S := NginxFV.SpecHeadersIn.

(** The proofs the relations below are read from. *)
Definition prh_body := @NginxFV.Prh.Verif_prh_header.body_ngx_http_process_request_header.
Definition ua_body := @NginxFV.Conn.Verif_ua.body_ngx_http_process_user_agent.
Definition proxy_body := @NginxFV.Uniq.Verif_proxy.body_ngx_http_process_proxy_connection.

(** ** ngx_http_process_request_header (IV53) *)

Section Prh.
  Import NginxFV.Prh.VsDefs.
  Import NginxFV.Prh.VsSetDefs.
  Import NginxFV.SpecPrhHeader.
  Import NginxFV.Prh.PrhDefs.
  Import NginxFV.Prh.ngx_http_process_request_header.
  Import NginxFV.Prh.PrhVsLayout.

  Ltac prh_post args q1 q2 k :=
    let sp := constr:(ngx_http_process_request_header_spec) in
    lazymatch args with (?RQ, ?REG, ?LG, ?a) =>
      let sp := eval hnf in (sp RQ REG LG) in
      lazymatch sp with
      | (_, NDmk_funspec _ _ _ _ ?Post) =>
          let p := eval cbv beta iota in (Post a) in
          let p := HO.open1 p q1 in let p := HO.open1 p q2 in k p
      end
    end.

  Definition prh_ret RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs : val :=
    ltac:(prh_post (RQ, REG, LG, (gv, sh, shw, shq, sh_ro, r, V, ds, vn, VNo, srvs, lgs, si, ci, acs, p_host, p_cl, p_te, p_ka, p_srv, x, h)) xs evs
      ltac:(fun p => lazymatch p with context [temp ret_temp ?v] => exact v end)).
  (** [r->headers_in] after the call. *)
  Definition prh_hdrs RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs :
    reptype (nested_field_type treq (DOT _headers_in)) :=
    ltac:(prh_post (RQ, REG, LG, (gv, sh, shw, shq, sh_ro, r, V, ds, vn, VNo, srvs, lgs, si, ci, acs, p_host, p_cl, p_te, p_ka, p_srv, x, h)) xs evs
      ltac:(fun p => lazymatch p with context [field_at shw treq (DOT _headers_in) ?v r] => exact v end)).
  (** What the call adds to the trace. *)
  Definition prh_trace RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs : list ev :=
    ltac:(prh_post (RQ, REG, LG, (gv, sh, shw, shq, sh_ro, r, V, ds, vn, VNo, srvs, lgs, si, ci, acs, p_host, p_cl, p_te, p_ka, p_srv, x, h)) xs evs
      ltac:(fun p => lazymatch p with context [RQ r (h ++ ?E)] => exact E end)).

  (** [headers_in] before the call holds the fields of [x]; after it, the
      values of [prh_hdrs]; the trace grows by [prh_trace]. *)
  Theorem prh_fields RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs :
    let post := FvNgxE2E.KeepLink.prh_post_sep RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs in
    In (field_at shw treq (DOT _headers_in)
          (prh_hdrs RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs) r) post /\
    In (RQ r (h ++ prh_trace RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs)) post.
  Proof. cbv zeta. unfold FvNgxE2E.KeepLink.prh_post_sep, prh_hdrs, prh_trace. cbn [In]. tauto. Qed.

  (** A call with the record [x'] and its answer.  [x] is the memory at
      entry; what [ngx_http_set_virtual_server] answers ([xs]) and the
      [allow_connect] of the server in force ([acs]) complete it.  In the
      trace, the events of that callee come first ([evs]), then the
      finalizations [fs] of the function itself. *)
  Definition PrhCall (x' : prh_in) (o : prh_out) : Prop :=
    exists RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs rc cl ka ch fs,
      x' = prh_x x V xs acs /\ prh_in_valid x /\
      -1 <= rc <= 0 /\ Int64.min_signed <= cl <= Int64.max_signed /\ Int64.min_signed <= ka <= Int64.max_signed /\ 0 <= ch <= Int.max_unsigned /\
      prh_ret RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs = Vlong (Int64.repr rc) /\
      prh_hdrs RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs =
        headers_in_val p_host p_cl p_te p_ka (in_server_len x) p_srv cl ka (in_connection_type x) ch /\
      prh_trace RQ REG LG gv sh shw shq sh_ro r V ds vn VNo srvs lgs si ci acs p_host p_cl p_te p_ka p_srv x h xs evs =
        (if in_server_len x =? 0 then evs else []) ++ map VsDefs.EvFinalize fs /\
      o = mkPrhOut rc cl ch ka
            ((if in_server_len x =? 0 then [EvSetVirtualServer (scode xs =? VsDefs.NGX_OK)] else []) ++ map EvFinalize fs).

  Lemma vl_signed a b : Int64.min_signed <= a <= Int64.max_signed -> Int64.min_signed <= b <= Int64.max_signed ->
    Vlong (Int64.repr a) = Vlong (Int64.repr b) -> a = b.
  Proof.
    intros A B E. assert (Q : Int64.signed (Int64.repr a) = Int64.signed (Int64.repr b)) by congruence.
    rewrite !Int64.signed_repr in Q by assumption. exact Q.
  Qed.
  Lemma vi_unsigned a b : 0 <= a <= Int.max_unsigned -> 0 <= b <= Int.max_unsigned -> Vint (Int.repr a) = Vint (Int.repr b) -> a = b.
  Proof.
    intros A B E. assert (Q : Int.unsigned (Int.repr a) = Int.unsigned (Int.repr b)) by congruence.
    rewrite !Int.unsigned_repr in Q by assumption. exact Q.
  Qed.

  Lemma fin_inj a b : map VsDefs.EvFinalize a = map VsDefs.EvFinalize b -> a = b.
  Proof.
    revert b. induction a as [|x a IH]; intros [|y b] H; try discriminate; [reflexivity|]. cbn [map] in H.
    injection H as E H. rewrite E, (IH b H). reflexivity.
  Qed.

  Lemma trace_split evs (b : bool) v fs :
    prh_events evs ((if b then [EvSetVirtualServer v] else []) ++ map EvFinalize fs) = (if b then evs else []) ++ map VsDefs.EvFinalize fs.
  Proof.
    assert (F : forall fs, prh_events evs (map EvFinalize fs) = map VsDefs.EvFinalize fs).
    { intros l. induction l as [|s l IH]; [reflexivity|]. unfold prh_events in *. cbn [map flat_map app]. rewrite IH. reflexivity. }
    destruct b; [|exact (F fs)]. unfold prh_events at 1. cbn [app flat_map]. f_equal. exact (F fs).
  Qed.

  (** IV53, IV54: the answer is the function model's. *)
  Theorem prh_call : PC.PrhCallC PrhCall.
  Proof.
    intros x' o (RQ & REG & LG & gv & sh & shw & shq & sh_ro & r & V & ds & vn & VNo & srvs & lgs & si & ci & acs & p_host & p_cl & p_te & p_ka &
      p_srv & x & h & xs & evs & rc & cl & ka & ch & fs & Ex & Va & R1 & R2 & R3 & R4 & E1 & E2 & E3 & ->).
    unfold prh_ret in E1. unfold prh_hdrs in E2. unfold prh_trace in E3. rewrite <- Ex in E1, E2, E3.
    destruct Va as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
    assert (X1 : in_server_len x' = in_server_len x) by (subst x'; reflexivity).
    assert (X2 : in_vs_ok x' = (scode xs =? VsDefs.NGX_OK)) by (subst x'; reflexivity).
    assert (X3 : in_content_length_n x' = in_content_length_n x) by (subst x'; reflexivity).
    assert (X4 : in_chunked x' = in_chunked x) by (subst x'; reflexivity).
    assert (X5 : in_keep_alive_n x' = in_keep_alive_n x) by (subst x'; reflexivity).
    rewrite <- X3 in V3. rewrite <- X4 in V4. rewrite <- X5 in V6.
    pose proof (PC.spec_ret x') as Q1. pose proof (PC.spec_cl_range x' V3) as Q2. pose proof (PC.spec_ka_range x' V6) as Q3.
    pose proof (PC.spec_chunked_range x' V4) as Q4. destruct (PC.spec_events x') as [fs' Q5].
    set (o := spec_process_request_header x') in *. rewrite Q5, trace_split, X1 in E3. apply app_inv_head in E3. apply fin_inj in E3. subst fs'.
    rewrite X1, X2 in Q5. rewrite <- Q5.
    change (@eq (val * (val * (val * (val * ((val * val) * (val * (val * (val * val)))))))) 
      (headers_in_val p_host p_cl p_te p_ka (in_server_len x) p_srv (out_content_length_n o) (out_keep_alive_n o) (in_connection_type x) (out_chunked o))
      (headers_in_val p_host p_cl p_te p_ka (in_server_len x) p_srv cl ka (in_connection_type x) ch)) in E2.
    pose proof (f_equal (fun p => fst (snd (snd (snd (snd (snd p)))))) E2) as F1.
    pose proof (f_equal (fun p => fst (snd (snd (snd (snd (snd (snd p))))))) E2) as F2.
    pose proof (f_equal (fun p => snd (snd (snd (snd (snd (snd (snd (snd p)))))))) E2) as F3. cbn [fst snd] in F1, F2, F3.
    apply (vl_signed _ _ Q2 R2) in F1. apply (vl_signed _ _ Q3 R3) in F2. apply (vi_unsigned _ _ Q4 R4) in F3.
    assert (F0 : rc = out_ret o).
    { apply HL.vl_code in E1; [congruence| |lia]. destruct Q1 as [-> | ->]; unfold P.NGX_OK, P.NGX_ERROR; lia. }
    subst rc cl ka ch. destruct o; reflexivity.
  Qed.

  Definition no_log : logr := LogR 0 nullval nullval nullval nullval.
  Definition no_view : rview := RV nullval nullval nullval nullval nullval nullval no_log nullval nullval nullval None.

  Theorem prh_call_total x : prh_in_valid x -> in_vs_ok x = true -> PrhCall x (spec_process_request_header x).
  Proof.
    intros Va Vs. set (o := spec_process_request_header x). destruct (PC.spec_events x) as [fs Q5]. fold o in Q5.
    assert (Ex : prh_x x no_view RSame (fun _ => in_allow_connect x) = x) by (unfold prh_x, with_vs; cbn; rewrite <- Vs; destruct x; reflexivity).
    exists (fun _ _ => emp), (fun _ => emp), (fun _ => emp), (fun _ => nullval), Tsh, Tsh, Tsh, Tsh, nullval, no_view, nullval, nullval, None,
      [], [], 0, 0, (fun _ => in_allow_connect x), nullval, nullval, nullval, nullval, nullval, x, [], RSame, [],
      (out_ret o), (out_content_length_n o), (out_keep_alive_n o), (out_chunked o), fs.
    destruct Va as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
    split; [symmetry; exact Ex|]. split; [repeat split; assumption || (apply V1 || apply V2 || apply V3 || apply V4 || apply V5 || apply V6 || apply V7)|].
    split; [unfold o; destruct (PC.spec_ret x) as [-> | ->]; unfold P.NGX_OK, P.NGX_ERROR; lia|].
    split; [exact (PC.spec_cl_range x V3)|]. split; [exact (PC.spec_ka_range x V6)|]. split; [exact (PC.spec_chunked_range x V4)|].
    split; [unfold prh_ret; rewrite Ex; reflexivity|]. split; [unfold prh_hdrs; rewrite Ex; reflexivity|].
    split; [unfold prh_trace; rewrite Ex; fold o; rewrite Q5; apply trace_split|].
    rewrite Vs in Q5. change (scode RSame =? VsDefs.NGX_OK) with true. rewrite <- Q5. destruct o; reflexivity.
  Qed.

  (** IV52, IV54. *)
  Definition PrhC : prh_in -> prh_out -> Prop := PC.PrhP PrhCall.
  Theorem prh_contract_c : BP.PrhOf PrhC.
  Proof. exact (BP.prh_contract_m PrhCall prh_call). Qed.
  Theorem prh_total_c i : PC.Asked i -> prh_in_valid i -> PrhC i (spec_process_request_header i).
  Proof. intros A Va. exact (PC.prh_total PrhCall i A (prh_call_total i Va (PC.as_vs i A))). Qed.

  (** On the records of the connection model. *)
  Theorem prh_total_m m ver st : 0 <= m <= Int64.max_unsigned -> 0 <= ver <= Int64.max_unsigned ->
    Z.of_nat (FvHttp.NgxReq.n_ctype st) <= 2 ->
    PrhC (FvNgxBridge.ImplDecide.c_prh_in m ver st) (spec_process_request_header (FvNgxBridge.ImplDecide.c_prh_in m ver st)).
  Proof.
    intros M W C. apply prh_total_c; [split; reflexivity|]. unfold prh_in_valid, FvNgxBridge.ImplDecide.c_prh_in.
    cbn [in_server_len in_http_version in_content_length_n in_chunked in_connection_type in_keep_alive_n in_method].
    change Int64.max_unsigned with 18446744073709551615 in *. change Int64.min_signed with (-9223372036854775808).
    change Int64.max_signed with 9223372036854775807. change Int.max_unsigned with 4294967295. lia.
  Qed.
End Prh.

(** ** ngx_http_process_user_agent (IV55, IV57) *)

Section Agent.
  Import NginxFV.Conn.HdrModel.
  Import NginxFV.Conn.HdrDefs.
  Import NginxFV.Conn.ngx_http_header_handlers.

  Definition ua_ret r h off es shv vd vn vb F gv : val :=
    ltac:(HL.post_ret ngx_http_process_user_agent_spec (r, h, off, es, shv, vd, vn, vb, F, gv)).
  Definition ua_pre r h off es shv vd vn vb F gv : list mpred :=
    ltac:(HL.pre_sep ngx_http_process_user_agent_spec (r, h, off, es, shv, vd, vn, vb, F, gv)).
  Definition ua_post r h off es shv vd vn vb F gv : list mpred :=
    ltac:(HL.post_sep ngx_http_process_user_agent_spec (r, h, off, es, shv, vd, vn, vb, F, gv)).
  Definition ua_ptrs (r h : val) (off : Z) (es : list (val * val)) : list val :=
    ltac:(let sp := constr:(ngx_http_process_user_agent_spec) in
          let sp := eval hnf in sp in
          lazymatch sp with
          | (_, NDmk_funspec _ _ _ _ ?Post) =>
              let p := eval cbv beta iota in (fun shv vd vn vb F gv => Post (r, h, off, es, shv, vd, vn, vb, F, gv)) in
              lazymatch p with context [cells (slot r off) ?ps] => exact ps end
          end).

  Theorem ua_cells r h off es shv vd vn vb F gv :
    In (cells (slot r off) (HL.ptrs_of es)) (ua_pre r h off es shv vd vn vb F gv) /\
    In (cells (slot r off) (ua_ptrs r h off es)) (ua_post r h off es shv vd vn vb F gv).
  Proof. split; left; reflexivity. Qed.

  (** What the contract asks of the line's value: it does not end in a
      space.  [IVNgxAgent.value_clean] (bridge/) proves it of every line
      that the header caller stores. *)
  Definition Trim (l : S.line) : Prop := last (snd l) 0 <> 32.

  (** As [LineCall]: the lines of the field are those of the list after
      the call.  The value that the contract speaks of is the line's
      (IV-F11): its bytes [vb] are those of the line and the NUL that the
      caller writes, [vn] is its length, and the contract's premises on it
      hold.  The browser flags ([F], and [ua_flags] of the value after the
      call) are not fields of [hst]: no answer depends on them
      ([ua_call_flags]). *)
  Definition UaCall (f : String.string) (l : S.line) (s : S.hst) (o : option S.hst) : Prop :=
    exists (L : val -> S.line) r h off es rc, -1 <= rc <= 0 /\
      S.slots s f = map L (HL.ptrs_of es) /\ L h = l /\
      (exists shv vd vn vb F gv, map Byte.unsigned vb = snd l ++ [0] /\ Zlength vb = vn + 1 /\ Znth vn vb = Byte.zero /\
         (0 < vn -> Znth (vn - 1) vb <> Byte.repr 32) /\
         ua_ret r h off es shv vd vn vb F gv = Vlong (Int64.repr rc)) /\
      o = if rc =? 0 then Some (S.mkHst (S.set_slot s f (map L (ua_ptrs r h off es))) (S.ctype s) (S.hist s)) else None.

  Theorem ua_call f l s o : UaCall f l s o -> o = S.call_user_agent f l s.
  Proof.
    intros (L & r & h & off & es & rc & R & Es & HL & (shv & vd & vn & vb & F & gv & _ & _ & _ & _ & E) & ->).
    unfold ua_ret in E. apply HL.vl_code in E; [|lia|lia]. subst rc.
    cbn [Z.eqb]. change (ua_ptrs r h off es) with (HL.conn_ptrs r h off es). rewrite (HL.grown L r h off es l (S.slots s f) Es HL). reflexivity.
  Qed.

  (** Such calls are on trimmed lines only: the premise is the line's. *)
  Theorem ua_call_trim f l s o : UaCall f l s o -> Trim l.
  Proof.
    intros (L & r & h & off & es & rc & _ & _ & _ & (shv & vd & vn & vb & F & gv & B & N & _ & T & _) & _) E. unfold Trim in *.
    destruct (snd l) as [|z v _] using rev_ind; [discriminate E|]. rewrite last_last in E. subst z.
    assert (Ln : vn = Zlength v + 1).
    { apply (f_equal (@Zlength _)) in B. rewrite Zlength_map, !Zlength_app, !Zlength_cons, Zlength_nil in B. lia. }
    pose proof (Zlength_nonneg v). apply T; [lia|]. apply (f_equal (fun x => Znth (vn - 1) x)) in B.
    rewrite Znth_map in B by lia. rewrite <- app_assoc, app_Znth2 in B by lia.
    replace (vn - 1 - Zlength v) with 0 in B by lia. cbn [app] in B. rewrite Znth_0_cons in B.
    rewrite <- (Byte.repr_unsigned (Znth (vn - 1) vb)), B. reflexivity.
  Qed.

  Theorem ua_call_total f l s : Forall HL.is_byte (snd l) -> Trim l -> UaCall f l s (S.call_user_agent f l s).
  Proof.
    intros B T. destruct (HL.elements (S.slots s f) l) as (L & es & h & Es & HL). exists L, nullval, h, 0, es, 0.
    split; [lia|]. split; [exact Es|]. split; [exact HL|].
    assert (U : map Byte.unsigned (map Byte.repr (snd l)) = snd l).
    { rewrite map_map. clear -B. induction B as [|z v Hz _ IH]; [reflexivity|]. cbn [map]. rewrite IH. f_equal. apply Byte.unsigned_repr. exact Hz. }
    assert (Ln : Zlength (map Byte.repr (snd l)) = Zlength (snd l)) by apply Zlength_map. pose proof (Zlength_nonneg (snd l)) as Pn.
    split; [exists Tsh, nullval, (Zlength (snd l)), (map Byte.repr (snd l) ++ [Byte.zero]), (FL Int.zero Int.zero Int.zero Int.zero Int.zero Int.zero Int.zero), (fun _ => nullval)|].
    - split; [rewrite map_app, U; reflexivity|]. split; [rewrite Zlength_app, Zlength_cons, Zlength_nil; lia|].
      split; [rewrite app_Znth2 by lia; replace (_ - _) with 0 by lia; reflexivity|]. split; [|reflexivity].
      intros P E. rewrite app_Znth1 in E by lia. apply T. unfold Trim in *. clear T.
      destruct (snd l) as [|z v _] using rev_ind; [rewrite Zlength_nil in P; lia|]. rewrite last_last.
      rewrite Znth_map in E by lia. rewrite Zlength_app, Zlength_cons, Zlength_nil in E.
      rewrite app_Znth2 in E by lia. replace (_ - _) with 0 in E by lia. rewrite Znth_0_cons in E.
      apply Forall_app in B as [_ B]. inversion B as [|? ? Bz _]; subst. unfold HL.is_byte in Bz.
      apply (f_equal Byte.unsigned) in E. rewrite !Byte.unsigned_repr in E by (change Byte.max_unsigned with 255 in *; lia). exact E.
    - cbn [Z.eqb]. change (ua_ptrs nullval h 0 es) with (HL.conn_ptrs nullval h 0 es).
      rewrite (HL.grown L nullval h 0 es l (S.slots s f) Es HL). reflexivity.
  Qed.

  (** The answer does not depend on the browser flags, before or after
      the call: two calls that differ in them only have the same returned
      value and the same list.  They are no part of what the profile
      observes, and stay out of [hst]. *)
  Theorem ua_call_flags r h off es shv vd vn vb F F' gv :
    ua_ret r h off es shv vd vn vb F gv = ua_ret r h off es shv vd vn vb F' gv /\
    In (cells (slot r off) (ua_ptrs r h off es)) (ua_post r h off es shv vd vn vb F gv) /\
    In (cells (slot r off) (ua_ptrs r h off es)) (ua_post r h off es shv vd vn vb F' gv).
  Proof. split; [reflexivity|]. split; apply ua_cells. Qed.
End Agent.

(** ** ngx_http_process_proxy_connection (IV56, IV57) *)

Section Proxy.
  Import NginxFV.Uniq.HdrDefs.
  Import NginxFV.Uniq.ngx_http_header_handlers.

  Definition proxy_ret r h off hv shc c lg x l g gv : val :=
    ltac:(HL.post_ret (ngx_http_process_proxy_connection_spec HL.no_rest) (r, h, off, hv, shc, c, lg, x, l, g, gv)).

  (** The version of the request ([r->http_version]) is one of HTTP/1:
      what the request line's parser accepts ([IVNgxClose.version_range]).
      No field of [hst] is in the contract; that they are unchanged is put
      in by the relation, as in [HandLink] (row N8i6). *)
  Definition ProxyCall (s : S.hst) (o : option S.hst) : Prop :=
    exists hv rc, 0 <= hv < 2000 /\ -1 <= rc <= 0 /\
      (exists r h off shc c lg x l g gv, proxy_ret r h off hv shc c lg x l g gv = Vlong (Int64.repr rc)) /\
      o = if rc =? 0 then Some s else None.

  Theorem proxy_call s o : ProxyCall s o -> exists ver, ver < 2000 /\ o = S.call_proxy_connection ver s.
  Proof.
    intros (hv & rc & V & R & (r & h & off & shc & c & lg & x & l & g & gv & E) & ->). exists hv. split; [lia|].
    unfold proxy_ret in E. unfold S.call_proxy_connection. destruct (Z.leb_spec 2000 hv) as [B|B]; [lia|].
    apply HL.vl_code in E; [|lia|lia]. subst rc. reflexivity.
  Qed.

  Theorem proxy_call_total s : ProxyCall s (Some s).
  Proof.
    exists 1001, 0. split; [lia|]. split; [lia|]. split; [|reflexivity].
    exists nullval, nullval, 0, Tsh, nullval, nullval, tt, [], 0%nat, (fun _ => nullval). reflexivity.
  Qed.
End Proxy.

(** The version of an accepted request line is below 2000, and for the
    header lines to be read it is 1000 or more. *)
Definition version_http1 := FvNgxBridge.IVNgxClose.version_range.

(** ** All six handlers (IV57) *)

Definition Last2 : S.CallR := fun h f l s o =>
  match h with
  | S.PUserAgent => UaCall f l s o
  | S.PProxyConnection => ProxyCall s o
  | _ => False
  end.
Definition CallR_c : S.CallR := HL.CCall (HO.HCall Last2).

Theorem last_two : HO.RestC2 Last2.
Proof. split; [intros f l s o; exact (ua_call f l s o)|intros f l s o; exact (proxy_call s o)]. Qed.

(** On a line whose value does not end in a space (what the User-Agent
    handler's contract asks). *)
Theorem call_total_c h f l s : Forall HL.is_byte (snd l) -> Trim l -> HL.ct_ok s -> CallR_c h f l s (S.call_fun 1001 h f l s).
Proof.
  intros B Tl J. destruct h; cbn [CallR_c HL.CCall HO.HCall Last2 S.call_fun].
  - exact (HO.host_call_total l s B).
  - exact (HL.conn_call_total f l s B J).
  - exact (proxy_call_total s).
  - exact (HL.unique_call_total f l s).
  - exact (ua_call_total f l s B Tl).
  - exact (HL.line_call_total f l s).
Qed.

(** ** The five local relations (IV58, IV59) *)

Section Whole.
  Variable ge : genv.
  Variable on : S.guard -> bool.
  Variable T : NginxFV.SpecHash.table S.target.
  Hypothesis HT : S.RunTable on T.

  Definition HandR_c := HL.HandC (HO.HCall Last2) T.

  Theorem hand_contract_all fs o : HandR_c fs o -> o = FvNgxBridge.ImplDecide.t_handle fs.
  Proof. exact (HO.hand_contract_ch on Last2 T last_two HT fs o). Qed.

  Theorem local_contracts_all :
    FvNgxBridge.PCNgxDecide.LocalContracts HO.HostLine HandR_c PrhC FvNgxE2E.TargetLink.CTarget
      (FvNgxBridge.IVNgxClose.CloseK (NginxFV.Hnd.KaDefs.KaRun ge)).
  Proof. exact (HO.local_contracts_ch ge on Last2 T last_two HT PrhC prh_contract_c). Qed.

  Definition conn_evidence_all early full hostv := HO.conn_evidence_ch ge on Last2 T last_two HT PrhC prh_contract_c early full hostv.
  Definition conn_profile_all early full hostv := HO.conn_profile_ch ge on Last2 T last_two HT PrhC prh_contract_c early full hostv.
End Whole.

(** The handlers' relation answers on every list of lines whose values do
    not end in a space.  The header caller stores no others
    ([IVNgxAgent.value_clean]). *)
Theorem hand_total_all T fs : Forall (fun f => Trim (HL.H.zline f)) fs -> exists o, HandR_c T fs o.
Proof.
  intros Tr. destruct (S.lines_total CallR_c (HL.H.gDisp T) (fun l => exists f, l = HL.H.zline f /\ Trim l) HL.ct_ok) with
    (ls := map HL.H.zline fs) (s := S.hst0) as [o H].
  - intros h f l s [l' [-> Tl]] J.
    assert (B : Forall HL.is_byte (snd (HL.H.zline l'))).
    { apply Forall_forall. intros z Hz. cbn [HL.H.zline snd] in Hz. apply in_map_iff in Hz as (b & <- & _).
      destruct b; vm_compute; split; congruence. }
    exists (S.call_fun 1001 h f (HL.H.zline l') s). split; [exact (call_total_c h f _ s B Tl J)|].
    destruct h; cbn [S.call_fun].
    + unfold S.call_host. destruct (S.slots s _); [|exact I]. destruct (NginxFV.SpecHost.host_model _); [exact J|exact I].
    + unfold S.call_connection, HL.ct_ok. cbn [S.ctype].
      destruct (NginxFV.SpecConnType.conn_type _) eqn:E; [exact (HL.conn_type_range _ _ E)|exact J].
    + exact J.
    + unfold S.call_unique. destruct (S.slots s f); [exact J|exact I].
    + exact J.
    + exact J.
  - intros k. eexists. reflexivity.
  - apply Forall_forall. intros l Hl. apply in_map_iff in Hl as (f & <- & Hf). exists f. split; [reflexivity|]. exact (proj1 (Forall_forall _ _) Tr f Hf).
  - cbv; split; discriminate.
  - exists (option_map HL.H.nix_of o), o. split; [exact H|reflexivity].
Qed.

(** ** Where the environment fails (IV-F10) *)

Section Fail.
  Import NginxFV.PHost.HostDefs.
  (** The first Host line, with a value the check accepts, and no memory
      for the copy or no virtual server: the handler returns NGX_ERROR,
      while the model accepts the line.  [HostCall] has no answer read
      off such a call. *)
  Theorem env_failure y off nv x l0 g gv q rv x' code : a_q y = nullval -> HO.PM.ho_env (outcome y q rv) = true ->
    HO.host_ret y off nv x l0 g gv q rv x' code = Vlong (Int64.repr (-1)) /\
    forall l s, map Byte.unsigned (a_hvb y) = snd l -> S.slots s "host"%string = [] -> exists s', S.call_host l s = Some s'.
  Proof.
    intros Q O. split.
    - unfold HO.host_ret, HO.PM.ho_ret. destruct (outcome y q rv); try discriminate O; reflexivity.
    - intros l s B N. unfold S.call_host. rewrite N, <- B.
      destruct (HO.HS.host_model (map Byte.unsigned (a_hvb y))) as [m|] eqn:Hm; [eexists; reflexivity|exfalso].
      unfold outcome, HO.PM.process_host in O. change (bytes (a_hvb y)) with (map Byte.unsigned (a_hvb y)) in O.
      rewrite Hm in O. destruct (negb _); discriminate O.
  Qed.
End Fail.
