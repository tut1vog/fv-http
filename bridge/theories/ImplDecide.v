(** * IR01, IR03 (one request): nginx's request decision, computed on the C side

    [NgxPolicy.ngx_full_mr_close lim early] is the reader nginx relays
    with in the joint model ([ChainTrace.mr1]): on the bytes it has in
    hand it accepts a request (and says where it stops and whether it
    closes), refuses, or waits.  It is built from fv-http's hand-written
    function models.

    [c_req] is the same decision assembled the way nginx 1.31.10 makes
    it, out of the functions the VST proofs of fv-nginx say the compiled
    C code computes, on the C representation of the buffer (a [list Z] of
    byte values):

    - [ngx_http_parse_request_line]: [SpecRequestLine.parse] from a new
      request at offset 0 (return code, position, [r->http_version],
      [r->method], [request_start .. method_end],
      [host_start .. host_end]);
    - [ngx_http_validate_host]: [SpecHost.host_model];
    - the [ngx_http_process_request_headers] loop over
      [ngx_http_parse_header_line]: [BridgeHeaders.hcaller] (names and
      values as the C slices, lines with [invalid_header] dropped);
    - [ngx_http_process_request_header]: [SpecPrhHeader.spec_process_request_header]
      ([NGX_OK] or not, [r->headers_in.chunked], [content_length_n]);
    - the request body: [BridgeChunked.caller] over [ngx_http_parse_chunked]
      when [chunked], otherwise [content_length_n] bytes.

    Three pieces have no code-level proof and are taken from fv-http's
    model, named [t_*] so the trusted part is visible (IR08,
    [docs/impl-refinement.md]): the target bytes as read ([t_target];
    since IR2 the part nginx forwards, [uri_start .. uri_end], is read
    off the C model and shown equal to [ReqLineUri.uri_of] of it,
    [ImplTarget.c_uri_bridge]), the header handlers
    ([ngx_http_process_host], [_connection], [_unique_header_line]:
    [NgxReq.handle_all]) and the keep-alive decision derived from them.

    [c_req_refines]: on every buffer, [c_req] mapped through the
    abstraction [aout] (bytes back from their values, the version split
    as [major * 1000 + minor]) is [ngx_full_mr_close lim early] for
    [lim = NGX_MAX_OFF_T_VALUE / 16].  It is the composition of the six
    bridge theorems ([reqline_bridge], [validate_host_bridge],
    [headers_bridge], [ngx_req_prh] with [prh_bridge], [chunked_bridge]). *)

From Stdlib Require Import List Bool Arith Lia ZArith NArith.
From FvHttp Require Import Bytes.
From FvHttp Require Spec NgxReqLine NgxHeaders NgxChunked NgxReq NgxPolicy CompStream NgxNgx.
From NginxFV Require SpecRequestLine SpecHost SpecPrhHeader SpecChunked.
From FvNgxBridge Require ReqLineStep BridgeReqLine BridgeHost BridgeHeaders BridgeChunked BridgePrh BridgeConn.
Import ListNotations.
Local Open Scope list_scope.

Module RL := NginxFV.SpecRequestLine.
Module HC := NginxFV.SpecHost.
Module P := NginxFV.SpecPrhHeader.
Module CC := NginxFV.SpecChunked.
Module N := FvHttp.NgxReqLine.
Module R := FvHttp.NgxReq.
Module BH := FvNgxBridge.BridgeHeaders.
Module BC := FvNgxBridge.BridgeChunked.
Module BP := FvNgxBridge.BridgePrh.

Abbreviation bz := ReqLineStep.bz.
Abbreviation zs := ReqLineStep.zs.
Abbreviation sl := ReqLineStep.sl.

(** ** Byte values and back *)

Definition zb (z : Z) : byte :=
  match Byte.of_nat (Z.to_nat z) with Some b => b | None => x00 end.

Definition bs (l : list Z) : bytes := map zb l.

Lemma zb_bz b : zb (bz b) = b.
Proof. unfold zb, bz. rewrite Nat2Z.id, Byte.of_to_nat. reflexivity. Qed.

Lemma bs_zs x : bs (zs x) = x.
Proof.
  unfold bs, zs. rewrite map_map. rewrite <- (map_id x) at 2. apply map_ext. exact zb_bz.
Qed.

(** [p .. q) of a C buffer, positions as C stores them. *)
Definition zsl (s : list Z) (i j : Z) : list Z := firstn (Z.to_nat j - Z.to_nat i) (skipn (Z.to_nat i) s).

Lemma zsl_zs x i j : zsl (zs x) i j = zs (sl x (Z.to_nat i) (Z.to_nat j)).
Proof. unfold zsl, sl, zs. rewrite skipn_map, firstn_map. reflexivity. Qed.

Definition bpair (f : list Z * list Z) : Spec.field := (bs (fst f), bs (snd f)).

Lemma bpair_zs (fs : list Spec.field) : map bpair (map (fun f => (zs (fst f), zs (snd f))) fs) = fs.
Proof.
  induction fs as [|[n v] fs IH]; [reflexivity|]. cbn [map]. rewrite IH. unfold bpair. cbn.
  rewrite !bs_zs. reflexivity.
Qed.

(** ** What the implementation commits *)

(** A request as nginx holds it: method and target bytes, [r->http_version],
    the header lines it keeps, the body bytes. *)
Record creq := CReq { c_m : list Z; c_t : list Z; c_v : Z; c_fs : list (list Z * list Z); c_body : list Z }.

Inductive cout := CAcc (q : creq) (rest : list Z) (close : bool) | CRej | CMore.

(** [r->http_version] is [major * 1000 + minor]. *)
Definition vdec (v : Z) : nat * nat := (Z.to_nat v / 1000, Z.to_nat v mod 1000).

Definition areq (q : creq) : Spec.request :=
  Spec.mkRequest (bs (c_m q)) (bs (c_t q)) (vdec (c_v q)) (map bpair (c_fs q)) (bs (c_body q)) [].

Definition aout (o : cout) : CompStream.mres Spec.request byte :=
  match o with
  | CAcc q r c => CompStream.MAcc (areq q) (bs r) c
  | CRej => CompStream.MRej
  | CMore => CompStream.MMore
  end.

(** ** The decision *)

(** [ngx_http_parse_chunked]'s overflow guard, 64-bit [off_t]. *)
Definition lim : nat := Z.to_nat (CC.MAXOFF / 16).

Lemma lim_eq : Z.of_nat lim = (CC.MAXOFF / 16)%Z.
Proof. unfold lim. rewrite Z2Nat.id; [reflexivity|]. vm_compute. discriminate. Qed.

Section Decide.
  (** nginx's early-close policy (lingering close after an error page,
      [keepalive_requests] reached, ...): a parameter of the model too. *)
  Variable early : bytes -> bytes -> bool.

  (** *** The trusted pieces (no code-level proof; IR08) *)
  Definition t_target (s : list Z) : list Z :=
    match N.ngx_reqline (bs s) with N.LDone (_, t, _) _ => zs t | _ => [] end.

  (** IC04: the handler chain, with the Connection handler's connection
      type computed by the C model ([BridgeConn.c_handle]); the dispatch
      by name and the other handlers are still read from the source. *)
  Definition t_handle (fs : list Spec.field) : option R.nix := FvNgxBridge.BridgeConn.c_handle_all R.nix0 fs.

  Definition t_close (v : nat * nat) (st : R.nix) : bool := negb (BP.keep_of v st).

  (** *** The C pieces *)
  Definition c_hostz (s : list Z) (st : RL.st) : option (list Z) :=
    match RL.s_hs st, RL.s_he st with RL.PAt i, RL.PAt j => Some (zsl s i j) | _, _ => None end.

  Definition c_host_ok (s : list Z) (st : RL.st) : bool :=
    match c_hostz s st with
    | Some h => match HC.host_model h with Some _ => true | None => false end
    | None => true
    end.

  (** The input of [ngx_http_process_request_header]: the default server
      ([ngx_http_set_virtual_server] succeeds), what the handlers stored,
      no [Keep-Alive] value, [allow_connect] off. *)
  Definition c_prh_in (mcode ver : Z) (st : R.nix) : P.prh_in :=
    P.mkPrhIn 0 true (match R.n_host st with Some _ => true | None => false end) ver
      (option_map BP.cbs (R.n_cl st)) (-1) (option_map BP.cbs (R.n_te st)) 0
      (Z.of_nat (R.n_ctype st)) None 0 mcode 0.

  Inductive bout := BDone (b r : list Z) | BErr | BMore.

  Definition c_read_body (s2 : list Z) (o : P.prh_out) : bout :=
    if (P.out_chunked o =? 1)%Z then
      match BC.caller (S (length s2)) s2 0 CC.CStart 0 [] with
      | BC.CDone b r => BDone b r
      | BC.CErr => BErr
      | BC.CAgain => BMore
      end
    else
      let n := P.out_content_length_n o in
      if (n <? 0)%Z then BDone [] s2
      else if (Z.of_nat (length s2) <? n)%Z then BMore
      else BDone (firstn (Z.to_nat n) s2) (skipn (Z.to_nat n) s2).

  Definition c_req (s : list Z) : cout :=
    let r := RL.parse s 0 RL.fresh in
    if (RL.r_rc r =? RL.NGX_AGAIN)%Z then CMore
    else if negb (RL.r_rc r =? RL.NGX_OK)%Z then CRej
    else
    match RL.r_pos r, RL.r_version r, RL.s_rs (RL.r_st r), RL.s_me (RL.r_st r) with
    | Some k, Some ver, RL.PAt a, RL.PAt e =>
        let m := zsl s a (e + 1) in
        let t := t_target s in
        let s1 := skipn (Z.to_nat k) s in
        if negb (c_host_ok s (RL.r_st r)) then CRej
        else if (ver <? 1000)%Z then CAcc (CReq m t ver [] []) s1 true      (* HTTP/0.9 *)
        else
        match BH.hcaller (S (S (length s1))) s1 0 with
        | BH.HCErr => CRej
        | BH.HCMore => CMore
        | BH.HCDone zfs s2 =>
            match t_handle (map bpair zfs) with
            | None => CRej
            | Some st =>
                let o := P.spec_process_request_header (c_prh_in (RL.s_method (RL.r_st r)) ver st) in
                if negb (P.out_ret o =? P.NGX_OK)%Z then CRej
                else
                match c_read_body s2 o with
                | BErr => CRej
                | BMore => CMore
                | BDone b r2 => CAcc (CReq m t ver zfs b) r2 (t_close (vdec ver) st || early (bs m) (bs t))
                end
            end
        end
    | _, _, _, _ => CRej
    end.

  (** ** The refinement *)

  Lemma rl_done_shape x m t maj mi x' :
    N.ngx_reqline x = N.LDone (m, t, (maj, mi)) x' ->
    (exists p, x = p ++ x') /\ mi < 1000 /\ (maj = 1 \/ (maj = 0 /\ mi = 9)).
  Proof.
    intros H. pose proof (BP.reqline_major _ _ _ _ _ _ H) as Hmaj.
    apply N.ngx_reqline_refines in H as (lead & c & eol & -> & _ & HL & _).
    split; [exists (lead ++ c ++ eol); rewrite <- !app_assoc; reflexivity|].
    split; [|exact Hmaj].
    inversion HL; subst; lia.
  Qed.

  Lemma skipn_zs_suffix x p x' : x = p ++ x' -> skipn (length x - length x') (zs x) = zs x'.
  Proof.
    intros ->. rewrite length_app. replace (length p + length x' - length x') with (length p) by lia.
    induction p as [|c p IH]; [reflexivity|]. exact IH.
  Qed.

  Lemma vdec_enc maj mi : mi < 1000 -> vdec (Z.of_nat (maj * 1000 + mi)) = (maj, mi).
  Proof.
    intros H. unfold vdec. rewrite Nat2Z.id. f_equal.
    - rewrite Nat.div_add_l, Nat.div_small by lia. lia.
    - rewrite Nat.add_comm, Nat.Div0.mod_add, Nat.mod_small by lia. reflexivity.
  Qed.

  Lemma host_ok_corr x st m t :
    BridgeReqLine.c_host x st = R.rl_host m t ->
    c_host_ok (zs x) st = negb (match R.rl_host m t with Some h => negb (R.validate_host h) | None => false end).
  Proof.
    intros E. rewrite <- E. unfold c_host_ok, c_hostz, BridgeReqLine.c_host.
    destruct (RL.s_hs st) as [| |i]; destruct (RL.s_he st) as [| |j]; try reflexivity.
    rewrite zsl_zs, BridgeHost.validate_host_bridge.
    destruct (HC.host_model _); reflexivity.
  Qed.

  Definition venc (v : nat * nat) : Z := Z.of_nat (fst v * 1000 + snd v).
  Definition zpair (f : Spec.field) : list Z * list Z := (zs (fst f), zs (snd f)).

  (** The model's answer in the C representation. *)
  Definition cenc (o : CompStream.mres Spec.request byte) : cout :=
    match o with
    | CompStream.MAcc q r c =>
        CAcc (CReq (zs (Spec.req_method q)) (zs (Spec.req_target q)) (venc (Spec.req_version q))
                   (map zpair (Spec.req_fields q)) (zs (Spec.req_body q))) (zs r) c
    | CompStream.MRej => CRej
    | CompStream.MMore => CMore
    end.

  Lemma vdec_venc v : snd v < 1000 -> vdec (venc v) = v.
  Proof. destruct v as [a b]. apply vdec_enc. Qed.

  Ltac fin := rewrite ?Z.eqb_refl;
    cbn [negb cenc Spec.req_method Spec.req_target Spec.req_version Spec.req_fields Spec.req_body fst snd];
    unfold t_close, venc; cbn [fst snd]; rewrite ?bs_zs;
    repeat match goal with |- context [Z.of_nat (1 * 1000 + ?k)] =>
      replace (Z.of_nat (1 * 1000 + k)) with (1000 + Z.of_nat k)%Z by lia end;
    reflexivity.

  Theorem c_req_enc x : c_req (zs x) = cenc (NgxPolicy.ngx_full_mr_close lim early x).
  Proof.
    pose proof (BridgeReqLine.reqline_bridge x) as B. cbv zeta in B.
    unfold NgxPolicy.ngx_full_mr_close, c_req.
    destruct (N.ngx_reqline x) as [[[m t] [maj mi]] x'| |] eqn:Erl.
    - (* the line is through *)
      destruct B as (Hrc & Hpos & Hver & Hmth & (a & Hrs & Hme & Hsl) & Hhost).
      destruct (rl_done_shape _ _ _ _ _ _ Erl) as ([p Ep] & Hmi & Hmaj).
      rewrite Hrc, Hpos, Hver, Hrs, Hme.
      cbn -[zsl c_host_ok t_target R.ngx_req BH.hcaller P.spec_process_request_header c_read_body BC.caller Z.of_nat Z.ltb].
      unfold R.ngx_req. rewrite Erl.
      rewrite Nat2Z.id, (skipn_zs_suffix _ _ _ Ep).
      assert (Em : zsl (zs x) (Z.of_nat a) (Z.of_nat (a + length m) - 1 + 1) = zs m).
      { replace (Z.of_nat (a + length m) - 1 + 1)%Z with (Z.of_nat (a + length m)) by lia.
        rewrite zsl_zs, !Nat2Z.id, Hsl. reflexivity. }
      rewrite Em.
      assert (Et : t_target (zs x) = zs t) by (unfold t_target; rewrite bs_zs, Erl; reflexivity).
      rewrite Et.
      rewrite (host_ok_corr _ _ _ _ Hhost).
      destruct (match R.rl_host m t with Some h => negb (R.validate_host h) | None => false end) eqn:Eh;
        [reflexivity|]. cbn [negb].
      destruct Hmaj as [-> | [-> ->]].
      + (* HTTP/1.x *)
        replace (Z.of_nat (1 * 1000 + mi) <? 1000)%Z with false by (symmetry; apply Z.ltb_ge; lia).
        cbn [fst Nat.eqb].
        replace (length (zs x')) with (length x') by (unfold ReqLineStep.zs; rewrite length_map; reflexivity).
        rewrite BH.headers_bridge.
        destruct (NgxHeaders.ngx_headers x') as [fs x2| |] eqn:Ehd; cbn [BH.lift]; try reflexivity.
        rewrite bpair_zs. unfold t_handle.
        rewrite (FvNgxBridge.BridgeConn.c_handle_all_eq fs (FvNgxBridge.BridgeConn.ngx_headers_nonul _ _ _ Ehd)).
        destruct (R.handle_all R.nix0 fs) as [s|] eqn:Ehs; [|reflexivity].
        pose proof (BP.ngx_req_prh lim x m t (1, mi) x' fs x2 s Erl Eh eq_refl Ehd Ehs) as Q.
        unfold R.ngx_req in Q. rewrite Erl, Eh, Ehd, Ehs in Q. cbn [fst Nat.eqb] in Q. rewrite Q. clear Q.
        unfold c_prh_in. rewrite Hmth.
        rewrite (vdec_enc 1 mi Hmi).
        replace (Z.of_nat (1 * 1000 + mi)) with (1000 + Z.of_nat mi)%Z by lia.
        pose proof (BP.prh_bridge m mi s 0 true None 0 (or_intror eq_refl)) as Pr. cbv zeta in Pr.
        destruct (BP.fv_prh m (1, mi) s) as [f|].
        * destruct Pr as (Ok & Ch & Cl). rewrite Ok. cbn [Z.eqb negb Pos.eqb].
          unfold c_read_body. rewrite Ch, Cl.
          destruct f as [|n|]; cbn [Z.eqb Pos.eqb].
          -- replace (length (zs x2)) with (length x2) by (unfold ReqLineStep.zs; rewrite length_map; reflexivity).
             rewrite (BC.chunked_bridge lim lim_eq x2).
             destruct (NgxChunked.ngx_chunked lim x2) as [b r| |]; cbn [BC.lift app]; fin.
          -- 
             replace (Z.of_N n <? 0)%Z with false by (symmetry; apply Z.ltb_ge; lia).
             replace (length (zs x2)) with (length x2) by (unfold ReqLineStep.zs; rewrite length_map; reflexivity).
             replace (Z.of_nat (length x2) <? Z.of_N n)%Z with (length x2 <? N.to_nat n)
               by (apply eq_true_iff_eq; rewrite Z.ltb_lt, Nat.ltb_lt; lia).
             destruct (length x2 <? N.to_nat n); [reflexivity|].
             replace (Z.to_nat (Z.of_N n)) with (N.to_nat n) by lia.
             unfold ReqLineStep.zs. rewrite firstn_map, skipn_map. fin.
          -- fin.
        * rewrite Pr. reflexivity.
      + (* HTTP/0.9 *)
        cbn -[zsl]. fin.
    - (* refused *)
      unfold R.ngx_req. rewrite Erl. destruct B as [E|[E|[E|E]]]; rewrite E; reflexivity.
    - unfold R.ngx_req. rewrite Erl, B. reflexivity.
  Qed.

  (** *** Back to the model *)

  Lemma ngx_req_line lim0 x m t v fs b r c :
    R.ngx_req lim0 x = R.NAccept m t v fs b r c -> exists x1, N.ngx_reqline x = N.LDone (m, t, v) x1.
  Proof.
    unfold R.ngx_req. destruct (N.ngx_reqline x) as [[[m0 t0] v0] x1| |]; try discriminate.
    intros H. exists x1. enough (m0 = m /\ t0 = t /\ v0 = v) as (-> & -> & ->) by reflexivity.
    revert H.
    repeat (match goal with
            | |- context [match ?e with _ => _ end] => destruct e
            | |- context [if ?e then _ else _] => destruct e
            end); intros H; try discriminate; injection H; intros; subst; auto.
  Qed.

  Lemma aout_cenc x : aout (cenc (NgxPolicy.ngx_full_mr_close lim early x)) = NgxPolicy.ngx_full_mr_close lim early x.
  Proof.
    unfold NgxPolicy.ngx_full_mr_close.
    destruct (R.ngx_req lim x) as [m t [maj mi] fs b r c| |] eqn:E; try reflexivity.
    destruct (ngx_req_line _ _ _ _ _ _ _ _ _ E) as [x1 E1].
    destruct (rl_done_shape _ _ _ _ _ _ E1) as (_ & Hmi & _).
    cbn [cenc aout areq c_m c_t c_v c_fs c_body Spec.req_method Spec.req_target Spec.req_version Spec.req_fields Spec.req_body].
    unfold areq; cbn [c_m c_t c_v c_fs c_body]. rewrite vdec_venc by exact Hmi. rewrite !bs_zs.
    unfold zpair. rewrite bpair_zs. reflexivity.
  Qed.

  (** [c_req_refines]: what the C side decides, abstracted, is the model's reader. *)
  Theorem c_req_refines x : aout (c_req (zs x)) = NgxPolicy.ngx_full_mr_close lim early x.
  Proof. rewrite c_req_enc. apply aout_cenc. Qed.

  (** IR04: a decision on the bytes in hand is the decision on any longer
      buffer; the bytes after the request are left in place. *)
  Theorem c_req_stable x z q r c :
    c_req (zs x) = CAcc q r c -> c_req (zs (x ++ z)) = CAcc q (r ++ zs z) c.
  Proof.
    rewrite !c_req_enc. unfold NgxPolicy.ngx_full_mr_close.
    destruct (R.ngx_req lim x) as [m t v fs b r0 c0| |] eqn:E; try discriminate.
    rewrite (NgxNgx.ngx_req_ext _ _ _ _ _ _ _ _ _ z E).
    cbn [cenc]. intros H. injection H as <- <- <-. unfold ReqLineStep.zs. rewrite map_app. reflexivity.
  Qed.
End Decide.
