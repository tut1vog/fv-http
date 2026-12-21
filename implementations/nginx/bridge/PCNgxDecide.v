(** * PC43–PC49: nginx's request decision, from caller runs to the profile

    [PCEvidNginx.ngx_contract_profile] needs a relation [g] between a
    buffer and a decision that is contained in [graph (ImplDecide.c_req
    early)].  Here [g] is [IDec]: the decisions nginx's callers reach,
    read off their runs, not off [c_req].

    - The request line, the header lines and the body are the caller
      runs of CC and CH ([SpecLineCaller.LStar], [SpecHeaderCaller.HStar],
      [CallerHandoff.BodyAt]): the state machines fv-nginx proves the C
      functions' contract relations are simulated by (PC41, docs/pc.md).
    - The other pieces are relations with local contracts
      ([LocalContracts]): the Host check [HostR], the header handlers
      [HandR], [ngx_http_process_request_header] [PrhR], the target bytes
      [TgtR], the keep-alive decision [CloseR].  Each contract says that
      every answer is the corresponding function model's.  [HostR] and
      [PrhR] have VST proofs (partial correctness, [SpecHost.host_model],
      [SpecPrhHeader.spec_process_request_header]); [HandR], [TgtR],
      [CloseR] are IR08's trusted pieces and stay assumptions, now one
      contract each.
    - [IDec] has four cases: HTTP/1.x accepted ([DAcc], the handed-over
      callers of CH09), HTTP/0.9 accepted ([DAcc09]), the request line
      refused ([DRejLine]), the Host refused ([DRejHost]).  A refusal by
      the header loop, the handlers, [process_request_header] or the
      body is not a case: a C run that refuses there has no [IDec]
      decision (PC50: open).

    [idec_graph] (PC48): under [LocalContracts], every [IDec] decision is
    [c_req]'s.  [ngx_idec_profile] (PC49): with [ngx_contract_profile],
    the connection model that decides with [IDec] conforms to nginx's
    profile on [AllFwdableN].

    In [DAcc] and [DAcc09] the request start, method end and method are
    read from [RL.parse] on the whole stream; [CallerCompose.line_c_req]
    shows that state is the caller's own final state moved by the bytes
    already dropped, so no new assumption enters.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From NginxFV Require SpecRequestLine SpecProcessLine SpecProcessLineMove SpecLineCaller SpecHeader SpecHeaderCaller SpecChunked SpecBodyCaller SpecPrhHeader.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace INVCore INVEvent PCCore PCChain PCComp PCEvid.
From FvHttp Require NgxReq.
From FvNgxBridge Require BridgeHeaders CallerCompose CallerHandoff ImplDecide ImplConn PCNginxComp PCEvidNginx.
Import ListNotations.

Module RL := NginxFV.SpecRequestLine.
Module C := NginxFV.SpecHeader.
Module P := NginxFV.SpecPrhHeader.
Module CL := NginxFV.SpecLineCaller.
Module HSC := NginxFV.SpecHeaderCaller.
Module CC := FvNgxBridge.CallerCompose.
Module CHo := FvNgxBridge.CallerHandoff.
Module D := FvNgxBridge.ImplDecide.
Module R := FvHttp.NgxReq.
Module NC := FvNgxBridge.PCNginxComp.
Module EN := FvNgxBridge.PCEvidNginx.

Local Open Scope Z_scope.

Section Decide.
  Variable early : bytes -> bytes -> bool.

  (** ** PC43: the local contracts *)
  Variable HostR : list Z -> RL.st -> bool -> Prop.
  Variable HandR : list field -> option R.nix -> Prop.
  Variable PrhR : P.prh_in -> P.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Variable CloseR : nat * nat -> R.nix -> bool -> Prop.

  Record LocalContracts : Prop := {
    lc_host : forall s st b, HostR s st b -> b = D.c_host_ok s st;
    lc_hand : forall fs o, HandR fs o -> o = D.t_handle fs;
    lc_prh : forall i o, PrhR i o -> o = P.spec_process_request_header i;
    lc_tgt : forall s t, TgtR s t -> t = D.t_target s;
    lc_close : forall v st b, CloseR v st b -> b = D.t_close v st }.

  (** ** PC43: the decisions the callers reach *)
  Inductive IDec (s : list Z) : D.cout -> Prop :=
  | DAcc w1 c1 k1 ver a e c2 kh m1 st r3 out e3 z t cl0 o :
      CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
      RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_OK ->
      RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
      RL.r_version (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some ver -> 1000 <= ver ->
      HSC.HStar (CHo.head_start c1 k1) c2 ->
      C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OHDone kh m1 ->
      s = CHo.stream c1 c2 r3 z ->
      RL.s_rs (RL.r_st (RL.parse s 0 RL.fresh)) = RL.PAt a -> RL.s_me (RL.r_st (RL.parse s 0 RL.fresh)) = RL.PAt e ->
      HostR s (RL.r_st (RL.parse s 0 RL.fresh)) true ->
      HandR (map D.bpair (HSC.h_fs c2)) (Some st) ->
      PrhR (D.c_prh_in (RL.s_method (RL.r_st (RL.parse s 0 RL.fresh))) ver st) o ->
      P.out_ret o = P.NGX_OK ->
      CHo.BodyAt o (HSC.hbuf c2) (kh + 1) r3 out e3 -> CC.BodyLater o r3 z ->
      TgtR s t -> CloseR (D.vdec ver) st cl0 ->
      IDec s (D.CAcc (D.CReq (D.zsl s a (e + 1)) t ver (HSC.h_fs c2) out) (skipn (Z.to_nat e3) (r3 ++ z))
        (cl0 || early (D.bs (D.zsl s a (e + 1))) (D.bs t)))
  | DAcc09 w1 c1 z k1 ver a e t :
      CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
      RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_OK ->
      RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
      RL.r_version (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some ver -> ver < 1000 ->
      s = CL.c_w c1 ++ z ->
      RL.s_rs (RL.r_st (RL.parse s 0 RL.fresh)) = RL.PAt a -> RL.s_me (RL.r_st (RL.parse s 0 RL.fresh)) = RL.PAt e ->
      HostR s (RL.r_st (RL.parse s 0 RL.fresh)) true -> TgtR s t ->
      IDec s (D.CAcc (D.CReq (D.zsl s a (e + 1)) t ver [] []) (skipn (Z.to_nat (k1 + CL.c_d c1)) s) true)
  | DRejLine w1 c1 z :
      CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
      RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) <> RL.NGX_AGAIN ->
      RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) <> RL.NGX_OK ->
      s = CL.c_w c1 ++ z ->
      IDec s D.CRej
  | DRejHost w1 c1 z k1 ver a e :
      CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
      RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_OK ->
      RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
      RL.r_version (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some ver ->
      s = CL.c_w c1 ++ z ->
      RL.s_rs (RL.r_st (RL.parse s 0 RL.fresh)) = RL.PAt a -> RL.s_me (RL.r_st (RL.parse s 0 RL.fresh)) = RL.PAt e ->
      HostR s (RL.r_st (RL.parse s 0 RL.fresh)) false ->
      IDec s D.CRej.

  (** ** PC48 *)
  Theorem idec_graph : LocalContracts -> forall s y, IDec s y -> y = D.c_req early s.
  Proof.
    intros [Lh Ld Lp Lt Lc] s y H. destruct H as
      [w1 c1 k1 ver a e c2 kh m1 st r3 out e3 z t cl0 o S1 Ok Pk Vr Hv S2 Dn Es Ra Me Ho Th Po Ro B Lz Tg Cz
      |w1 c1 z k1 ver a e t S1 Ok Pk Vr Hv Es Ra Me Ho Tg
      |w1 c1 z S1 Na No Es
      |w1 c1 z k1 ver a e S1 Ok Pk Vr Es Ra Me Ho].
    - apply Lh in Ho. apply Ld in Th. apply Lp in Po. apply Lt in Tg. apply Lc in Cz. subst o t cl0.
      symmetry. subst s.
      exact (CHo.unified_c_req early w1 c1 k1 ver a e c2 kh m1 st r3 out e3 z S1 Ok Pk Vr Hv S2 Dn Ra Me
        (eq_sym Ho) (eq_sym Th) Ro B Lz).
    - apply Lh in Ho. apply Lt in Tg. subst t.
      assert (Na : RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) <> RL.NGX_AGAIN) by (rewrite Ok; discriminate).
      destruct (CC.line_c_req w1 c1 z S1 Na) as (E1 & E2 & E3 & _). cbv zeta in E1, E2, E3.
      rewrite <- Es in E1, E2, E3. rewrite Ok in E1. rewrite Vr in E2. rewrite Pk in E3. cbn [option_map] in E3.
      unfold D.c_req. cbv zeta. rewrite E1, E3, E2, Ra, Me, <- Ho.
      change (RL.NGX_OK =? RL.NGX_AGAIN) with false. change (negb (RL.NGX_OK =? RL.NGX_OK)) with false.
      cbn [negb]. rewrite (proj2 (Z.ltb_lt ver 1000) Hv). reflexivity.
    - destruct (CC.line_c_req w1 c1 z S1 Na) as (E1 & _). cbv zeta in E1. rewrite <- Es in E1.
      unfold D.c_req. cbv zeta. rewrite E1.
      rewrite (proj2 (Z.eqb_neq _ _) Na), (proj2 (Z.eqb_neq _ _) No). reflexivity.
    - apply Lh in Ho.
      assert (Na : RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) <> RL.NGX_AGAIN) by (rewrite Ok; discriminate).
      destruct (CC.line_c_req w1 c1 z S1 Na) as (E1 & E2 & E3 & _). cbv zeta in E1, E2, E3.
      rewrite <- Es in E1, E2, E3. rewrite Ok in E1. rewrite Vr in E2. rewrite Pk in E3. cbn [option_map] in E3.
      unfold D.c_req. cbv zeta. rewrite E1, E3, E2, Ra, Me, <- Ho.
      change (RL.NGX_OK =? RL.NGX_AGAIN) with false. change (negb (RL.NGX_OK =? RL.NGX_OK)) with false.
      reflexivity.
  Qed.

  (** ** PC49 *)
  Variable hostv : bytes.
  Variable part : bytes -> list bytes.
  Hypothesis Hh : hostv <> [].
  Hypothesis Hp : forall b, concat (part b) = b.

  Theorem ngx_idec_profile : LocalContracts ->
    ConformsOn (ImplConn.kst * ImplConn.nst) (option nev) st nev nev NC.CNInit (EN.CNStepG hostv IDec)
      (obind (option nev) (option nev) nev (@Some (option nev)) (fun l => l))
      SInit (NStep D.lim early hostv) (@Some nev) (fun _ x => NC.AllFwdableN hostv x).
  Proof. intros L. exact (EN.ngx_contract_profile early hostv part Hh Hp IDec (idec_graph L)). Qed.
End Decide.

(** ** The relations at their function models, and two decisions *)
Section Witness.
  Variable early : bytes -> bytes -> bool.

  Definition gHost (s : list Z) (st : RL.st) (b : bool) : Prop := b = D.c_host_ok s st.
  Definition gHand (fs : list field) (o : option R.nix) : Prop := o = D.t_handle fs.
  Definition gPrh (i : P.prh_in) (o : P.prh_out) : Prop := o = P.spec_process_request_header i.
  Definition gTgt (s t : list Z) : Prop := t = D.t_target s.
  Definition gClose (v : nat * nat) (st : R.nix) (b : bool) : Prop := b = D.t_close v st.

  Lemma lc_graph : LocalContracts gHost gHand gPrh gTgt gClose.
  Proof. split; intros; assumption. Qed.

  (** [GET /] (HTTP/0.9) and a request line that starts with byte 1. *)
  Definition w09 : list Z := [71; 69; 84; 32; 47; 13; 10].
  Definition wbad : list Z := [1; 10].

  Theorem idec_acc09 : IDec early gHost gHand gPrh gTgt gClose w09
    (D.CAcc (D.CReq [71; 69; 84] [47] 9 [] []) [] true).
  Proof.
    change (D.CAcc (D.CReq [71; 69; 84] [47] 9 [] []) [] true) with
      (D.CAcc (D.CReq (D.zsl w09 0 (2 + 1)) (D.t_target w09) 9 [] []) (skipn (Z.to_nat (7 + CL.c_d (CL.Cfg w09 0 0 RL.PNull 0 RL.fresh))) w09) true).
    apply (DAcc09 early gHost gHand gPrh gTgt gClose w09 w09 (CL.Cfg w09 0 0 RL.PNull 0 RL.fresh) []);
      try (vm_compute; reflexivity).
    apply CL.LS0.
  Qed.

  Theorem idec_rej : IDec early gHost gHand gPrh gTgt gClose wbad D.CRej.
  Proof.
    apply (DRejLine early gHost gHand gPrh gTgt gClose wbad wbad (CL.Cfg wbad 0 0 RL.PNull 0 RL.fresh) []);
      [apply CL.LS0|vm_compute; discriminate|vm_compute; discriminate|reflexivity].
  Qed.
End Witness.

