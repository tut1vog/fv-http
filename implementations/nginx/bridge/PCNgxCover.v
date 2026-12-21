(** * PC51–PC59, PC-F09: which of nginx's request decisions reach [c_req]

    [PCNgxDecide.idec_graph] proves [IDec ⊆ graph c_req].  That says
    nothing unless the decisions the C callers make are in [IDec].  Here:

    - [CallerDec] (PC51, PC52): the decisions of nginx's request callers,
      by control flow.  Its source is the caller state machines of CC and
      CH ([SpecLineCaller.LStar], [SpecHeaderCaller.HStar],
      [CallerHandoff.BodyAt], [SpecBodyCaller.KStar]) and the returns of
      the C calls at their end, which fv-nginx's VST units tie to the C
      functions; the five relations of [LocalContracts] stand for the
      other calls.  Outcomes: forward ([CDAcc]), refuse with a reason
      ([CDRej]), wait for more bytes ([CDWait]), hit the header buffer
      limit ([CDLimit], [large_client_header_buffers]: the parameter
      [full]).
    - [IDecX] (PC53–PC55, PC59): [IDec] with three more refusals: an
      invalid header line ([XRejHdr]), a handler that refuses
      ([XRejHand]), [ngx_http_process_request_header] not [NGX_OK]
      ([XRejPrh]).  [idecx_graph]: under [LocalContracts], [IDecX ⊆
      graph c_req]; the new cases rest on [header_caller_err] (an invalid
      line ends [hcaller] with [HCErr], whatever the buffer moves) and on
      [lh_split] (the line and header callers on one stream).
    - [caller_cover] (PC58): every covered [CallerDec] decision is an
      [IDecX] decision.  Not covered, by name ([Covered]): a chunked body
      that [ngx_http_parse_chunked] refuses ([RBody]; PC56: no caller
      theorem for the error return yet), and the buffer limit
      ([CDLimit]; PC57: [c_req] has no limit and waits, nginx answers
      414/494 and closes).  [CDWait] makes no decision: the connection
      model takes no step.
    - [caller_graph]: [CallerDec ⊆ graph c_req] on covered decisions;
      [ngx_caller_profile]: the connection model that decides with the
      covered caller decisions conforms to nginx's profile.
    - [limit_close] (PC57): at the limit the connection model can still
      close ([NLClose], observed as [NClose]); it cannot refuse
      ([NMid true]), because [c_req] does not.
    - [idec_acc11] (PC-F09): [GET / HTTP/1.1] with [Host: a] goes through
      the request line, one header line, the end of the header, the
      handlers, [process_request_header], no body and the keep-alive
      decision, and is forwarded ([DAcc]), with every relation at its
      function model ([lc_graph]).

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From NginxFV Require SpecRequestLine SpecProcessLine SpecLineCaller SpecHeader SpecHeaderCaller SpecChunked SpecBodyCaller SpecPrhHeader.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace INVCore INVEvent PCCore PCChain PCComp PCEvid.
From FvHttp Require NgxReq.
From FvNgxBridge Require BridgeHeaders HeaderReads ParseResume CallerHeader CallerCompose CallerHandoff ImplDecide ImplConn
  PCNginxComp PCEvidNginx PCNgxDecide.
Import ListNotations.

Module RL := NginxFV.SpecRequestLine.
Module PL := NginxFV.SpecProcessLine.
Module C := NginxFV.SpecHeader.
Module K := NginxFV.SpecChunked.
Module P := NginxFV.SpecPrhHeader.
Module CL := NginxFV.SpecLineCaller.
Module HSC := NginxFV.SpecHeaderCaller.
Module BSC := NginxFV.SpecBodyCaller.
Module BH := FvNgxBridge.BridgeHeaders.
Module HR := FvNgxBridge.HeaderReads.
Module PR := FvNgxBridge.ParseResume.
Module CH := FvNgxBridge.CallerHeader.
Module CC := FvNgxBridge.CallerCompose.
Module CHo := FvNgxBridge.CallerHandoff.
Module D := FvNgxBridge.ImplDecide.
Module R := FvHttp.NgxReq.
Module NC := FvNgxBridge.PCNginxComp.
Module EN := FvNgxBridge.PCEvidNginx.
Module ND := FvNgxBridge.PCNgxDecide.

Local Open Scope Z_scope.

(** ** PC53: an invalid header line, through the caller *)

Lemma hcaller_err_fuel s : forall f p, 0 <= p -> BH.hcaller f s p = BH.HCErr ->
  forall g, (Z.to_nat (Z.of_nat (length s) - p) < g)%nat -> BH.hcaller g s p = BH.HCErr.
Proof.
  induction f as [|f IH]; intros p Hp H g Hg; [discriminate H|].
  destruct g as [|g]; [lia|]. cbn [BH.hcaller] in H |- *.
  destruct (C.parse false false s p C.fresh) as [m|k m|k m|m] eqn:Pa; try exact H.
  assert (K1 : p <= k) by (unfold C.parse in Pa; exact (HR.run_done_ge _ _ _ _ _ _ Pa)).
  assert (K2 : k < Z.of_nat (length s)) by exact (HR.parse_done_lt _ _ _ _ _ Hp Pa).
  destruct (C.hns m) as [a|], (C.hne m) as [b|], (C.hvs m) as [v|], (C.hve m) as [t|], (C.inv m) as [z|]; try exact H.
  destruct (z =? 0).
  - destruct (BH.hcaller f s (k + 1)) as [fs' r'| |] eqn:Hf; try discriminate H.
    rewrite (IH (k + 1) ltac:(lia) Hf g ltac:(lia)). reflexivity.
  - exact (IH (k + 1) ltac:(lia) H g ltac:(lia)).
Qed.

Theorem header_caller_err o w c m1 : 0 <= o <= PL.blen w -> HSC.HStar (HSC.HC w 0 o o C.fresh 0 []) c ->
  C.parse false false (HSC.hbuf c) (HSC.h_pos c) (HSC.h_m c) = C.OInval m1 ->
  forall more, BH.hcaller (S (HSC.h_n c)) (HSC.h_w c ++ more) o = BH.HCErr.
Proof.
  intros H St Dn more. pose proof (CH.hinv_star o _ c (CH.hinv_init o w H) St) as I.
  pose proof (CH.hline_eq o c I) as Eq. rewrite Dn in Eq. pose proof I as (Hd & Hp & Hpb & _ & _ & _ & Lp). unfold CH.Loop in Lp.
  assert (Lb : PL.blen (HSC.hbuf c) = PL.blen (HSC.h_w c) - HSC.h_d c) by (apply CL.blen_skipn; lia).
  destruct (C.parse false false (HSC.h_w c) (HSC.h_d c + HSC.h_p0 c) C.fresh) as [mG|kG mG|kG mG|mG] eqn:G;
    cbn in Eq; try discriminate Eq.
  replace (S (HSC.h_n c)) with (HSC.h_n c + 1)%nat by lia. rewrite (Lp more 1%nat).
  assert (Gx : C.parse false false (HSC.h_w c ++ more) (HSC.h_d c + HSC.h_p0 c) C.fresh = C.OInval mG).
  { apply (PR.parse_prefix (HSC.h_w c) more (HSC.h_d c + HSC.h_p0 c) _ _ ltac:(unfold PL.blen in *; lia) G). discriminate. }
  cbn [BH.hcaller]. rewrite Gx. reflexivity.
Qed.

(** ** The line and header callers on one stream *)

Definition stream2 (c1 : CL.cfg) (c2 : HSC.hcfg) (z : list Z) : list Z :=
  firstn (Z.to_nat (CL.c_d c1)) (CL.c_w c1) ++ HSC.h_w c2 ++ z.

Lemma lh_split w1 c1 k1 c2 M :
  CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
  RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_OK ->
  RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
  HSC.HStar (CHo.head_start c1 k1) c2 ->
  RL.r_rc (RL.parse (stream2 c1 c2 M) 0 RL.fresh) = RL.NGX_OK /\
  RL.r_version (RL.parse (stream2 c1 c2 M) 0 RL.fresh) = RL.r_version (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) /\
  RL.r_pos (RL.parse (stream2 c1 c2 M) 0 RL.fresh) = Some (k1 + CL.c_d c1) /\
  skipn (Z.to_nat (k1 + CL.c_d c1)) (stream2 c1 c2 M) = skipn (Z.to_nat k1) (HSC.h_w c2 ++ M) /\
  0 <= k1 <= PL.blen (CL.cbuf c1).
Proof.
  intros S1 Ok Pk S2.
  assert (H0 : 0 <= 0 <= PL.blen w1) by (unfold PL.blen; lia).
  pose proof (CL.inv_star 0 _ c1 (CL.inv_init 0 w1 H0) S1) as (Hd1 & (Rp1 & Rp2 & _) & _).
  assert (Hk1 : 0 <= k1 <= PL.blen (CL.cbuf c1)).
  { assert (Hp : 0 <= CL.c_pos c1 <= Z.of_nat (length (CL.cbuf c1))) by (unfold PL.blen in Rp2; lia).
    destruct (RL.parse_pos (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1) Hp) as (P1 & _).
    unfold RL.pos_after in P1. rewrite Pk in P1. unfold PL.blen. lia. }
  destruct (CHo.hstar_grow _ _ S2) as (rh & Eh). cbn [CHo.head_start HSC.h_w] in Eh.
  assert (EW : stream2 c1 c2 M = CL.c_w c1 ++ rh ++ M).
  { unfold stream2. rewrite Eh, <- app_assoc, (app_assoc (firstn _ _) (CL.cbuf c1)). unfold CL.cbuf.
    rewrite firstn_skipn. reflexivity. }
  assert (Es : skipn (Z.to_nat (CL.c_d c1)) (stream2 c1 c2 M) = HSC.h_w c2 ++ M).
  { rewrite EW, Eh. unfold CL.cbuf. rewrite skipn_app. unfold PL.blen in Hd1.
    replace (Z.to_nat (CL.c_d c1) - length (CL.c_w c1))%nat with 0%nat by lia.
    rewrite skipn_O, !app_assoc. reflexivity. }
  assert (Na : RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) <> RL.NGX_AGAIN) by (rewrite Ok; discriminate).
  destruct (CC.line_c_req w1 c1 (rh ++ M) S1 Na) as (E1 & E2 & E3 & _). cbv zeta in E1, E2, E3.
  rewrite <- EW in E1, E2, E3. rewrite Pk in E3. cbn [option_map] in E3.
  split; [rewrite E1; exact Ok|]. split; [exact E2|]. split; [exact E3|]. split; [|exact Hk1].
  rewrite <- Es, CL.skipn_skipn_z by lia. f_equal. f_equal. lia.
Qed.

(** The header loop's answer on the bytes after the request line, with
    [c_req]'s fuel. *)
Lemma hdr_err w1 c1 k1 c2 m1 z :
  CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
  RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_OK ->
  RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
  HSC.HStar (CHo.head_start c1 k1) c2 ->
  C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OInval m1 ->
  let s1 := skipn (Z.to_nat (k1 + CL.c_d c1)) (stream2 c1 c2 z) in
  BH.hcaller (S (S (length s1))) s1 0 = BH.HCErr.
Proof.
  intros S1 Ok Pk S2 Iv s1.
  destruct (lh_split w1 c1 k1 c2 z S1 Ok Pk S2) as (_ & _ & _ & Es & Hk1).
  pose proof (header_caller_err k1 (CL.cbuf c1) c2 m1 Hk1 S2 Iv z) as Hc.
  rewrite <- (CHo.hcaller_skipn (HSC.h_w c2 ++ z) k1 _ k1 ltac:(lia)), Z.sub_diag, <- Es in Hc. fold s1 in Hc.
  apply (hcaller_err_fuel s1 _ 0 (Z.le_refl 0) Hc). lia.
Qed.

Lemma hdr_done w1 c1 k1 c2 kh m1 z :
  CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
  RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_OK ->
  RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
  HSC.HStar (CHo.head_start c1 k1) c2 ->
  C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OHDone kh m1 ->
  let s1 := skipn (Z.to_nat (k1 + CL.c_d c1)) (stream2 c1 c2 z) in
  exists rest, BH.hcaller (S (S (length s1))) s1 0 = BH.HCDone (HSC.h_fs c2) rest.
Proof.
  intros S1 Ok Pk S2 Dn s1.
  destruct (lh_split w1 c1 k1 c2 z S1 Ok Pk S2) as (_ & _ & _ & Es & Hk1).
  pose proof (CH.header_caller k1 (CL.cbuf c1) c2 kh m1 Hk1 S2 Dn z) as Hc.
  rewrite <- (CHo.hcaller_skipn (HSC.h_w c2 ++ z) k1 _ k1 ltac:(lia)), Z.sub_diag, <- Es in Hc. fold s1 in Hc.
  eexists. apply (CC.hcaller_fuel s1 _ 0 _ _ (Z.le_refl 0) Hc). lia.
Qed.

Section Cover.
  Variable early : bytes -> bytes -> bool.
  Variable HostR : list Z -> RL.st -> bool -> Prop.
  Variable HandR : list field -> option R.nix -> Prop.
  Variable PrhR : P.prh_in -> P.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Variable CloseR : nat * nat -> R.nix -> bool -> Prop.

  Abbreviation IDec := (ND.IDec early HostR HandR PrhR TgtR CloseR).
  Abbreviation LC := (ND.LocalContracts HostR HandR PrhR TgtR CloseR).

  (** The line, the Host and the start of the header section: every new
      refusal starts with these. *)
  Definition LineHost (s : list Z) (c1 : CL.cfg) (k1 ver : Z) (c2 : HSC.hcfg) (z : list Z) : Prop :=
    (exists w1, CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1) /\
    RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_OK /\
    RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 /\
    RL.r_version (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some ver /\ 1000 <= ver /\
    HSC.HStar (CHo.head_start c1 k1) c2 /\ s = stream2 c1 c2 z /\
    (exists a e, RL.s_rs (RL.r_st (RL.parse s 0 RL.fresh)) = RL.PAt a /\ RL.s_me (RL.r_st (RL.parse s 0 RL.fresh)) = RL.PAt e) /\
    HostR s (RL.r_st (RL.parse s 0 RL.fresh)) true.

  (** ** PC53–PC55, PC59: more refusals *)
  Inductive IDecX (s : list Z) : D.cout -> Prop :=
  | XOld y : IDec s y -> IDecX s y
  | XRejHdr c1 k1 ver c2 z m1 : LineHost s c1 k1 ver c2 z ->
      C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OInval m1 ->
      IDecX s D.CRej
  | XRejHand c1 k1 ver c2 z kh m1 : LineHost s c1 k1 ver c2 z ->
      C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OHDone kh m1 ->
      HandR (map D.bpair (HSC.h_fs c2)) None ->
      IDecX s D.CRej
  | XRejPrh c1 k1 ver c2 z kh m1 st o : LineHost s c1 k1 ver c2 z ->
      C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OHDone kh m1 ->
      HandR (map D.bpair (HSC.h_fs c2)) (Some st) ->
      PrhR (D.c_prh_in (RL.s_method (RL.r_st (RL.parse s 0 RL.fresh))) ver st) o -> P.out_ret o <> P.NGX_OK ->
      IDecX s D.CRej.

  (** [c_req] up to the header loop, when the line and the Host passed. *)
  Lemma c_req_hdr s c1 k1 ver c2 z : LC -> LineHost s c1 k1 ver c2 z ->
    let s1 := skipn (Z.to_nat (k1 + CL.c_d c1)) s in
    D.c_req early s =
      match BH.hcaller (S (S (length s1))) s1 0 with
      | BH.HCErr => D.CRej
      | BH.HCMore => D.CMore
      | BH.HCDone zfs s2 =>
          match D.t_handle (map D.bpair zfs) with
          | None => D.CRej
          | Some st =>
              let o := P.spec_process_request_header (D.c_prh_in (RL.s_method (RL.r_st (RL.parse s 0 RL.fresh))) ver st) in
              if negb (P.out_ret o =? P.NGX_OK) then D.CRej
              else
              match D.c_read_body s2 o with
              | D.BErr => D.CRej
              | D.BMore => D.CMore
              | D.BDone b r2 =>
                  D.CAcc (D.CReq (D.zsl s (match RL.s_rs (RL.r_st (RL.parse s 0 RL.fresh)) with RL.PAt a => a | _ => 0 end)
                                    (match RL.s_me (RL.r_st (RL.parse s 0 RL.fresh)) with RL.PAt e => e | _ => 0 end + 1))
                           (D.t_target s) ver zfs b) r2
                    (D.t_close (D.vdec ver) st ||
                     early (D.bs (D.zsl s (match RL.s_rs (RL.r_st (RL.parse s 0 RL.fresh)) with RL.PAt a => a | _ => 0 end)
                                    (match RL.s_me (RL.r_st (RL.parse s 0 RL.fresh)) with RL.PAt e => e | _ => 0 end + 1)))
                           (D.bs (D.t_target s)))
              end
          end
      end.
  Proof.
    intros [Lh _ _ _ _] ((w1 & S1) & Ok & Pk & Vr & Hv & S2 & Es & (a & e & Ra & Me) & Ho) s1.
    apply Lh in Ho.
    destruct (lh_split w1 c1 k1 c2 z S1 Ok Pk S2) as (E1 & E2 & E3 & _ & _).
    rewrite <- Es in E1, E2, E3. rewrite Vr in E2.
    unfold D.c_req. cbv zeta. rewrite E1, E3, E2, Ra, Me, <- Ho.
    change (RL.NGX_OK =? RL.NGX_AGAIN) with false. change (negb (RL.NGX_OK =? RL.NGX_OK)) with false.
    cbn [negb]. rewrite (proj2 (Z.ltb_ge ver 1000) Hv). reflexivity.
  Qed.

  Theorem idecx_graph : LC -> forall s y, IDecX s y -> y = D.c_req early s.
  Proof.
    intros L s y H. destruct H as [y Hy|c1 k1 ver c2 z m1 Lh Iv|c1 k1 ver c2 z kh m1 Lh Dn Hd|c1 k1 ver c2 z kh m1 st o Lh Dn Hd Po No].
    - exact (ND.idec_graph early HostR HandR PrhR TgtR CloseR L s y Hy).
    - rewrite (c_req_hdr s c1 k1 ver c2 z L Lh). cbv zeta.
      destruct Lh as ((w1 & S1) & Ok & Pk & _ & _ & S2 & Es & _). subst s.
      rewrite (hdr_err w1 c1 k1 c2 m1 z S1 Ok Pk S2 Iv). reflexivity.
    - rewrite (c_req_hdr s c1 k1 ver c2 z L Lh). cbv zeta. pose proof L as [_ Ld _ _ _]. apply Ld in Hd.
      destruct Lh as ((w1 & S1) & Ok & Pk & _ & _ & S2 & Es & _). subst s.
      destruct (hdr_done w1 c1 k1 c2 kh m1 z S1 Ok Pk S2 Dn) as (rest & Eh). rewrite Eh, <- Hd. reflexivity.
    - rewrite (c_req_hdr s c1 k1 ver c2 z L Lh). cbv zeta. pose proof L as [_ Ld Lp _ _]. apply Ld in Hd. apply Lp in Po.
      destruct Lh as ((w1 & S1) & Ok & Pk & _ & _ & S2 & Es & _).
      destruct (hdr_done w1 c1 k1 c2 kh m1 z S1 Ok Pk S2 Dn) as (rest & Eh). rewrite <- Es in Eh. rewrite Eh, <- Hd.
      rewrite <- Po, (proj2 (Z.eqb_neq _ _) No). reflexivity.
  Qed.

  (** ** PC51, PC52: the callers' decisions *)
  Inductive reason := RLine | RHost | RHdr | RHand | RPrh | RBody.
  Inductive cdec := CDAcc (q : D.creq) (r : list Z) (c : bool) | CDRej (why : reason) | CDWait | CDLimit.

  (** [large_client_header_buffers]: no larger buffer for the line or the
      header read so far. *)
  Variable full : list Z -> bool.

  Inductive CallerDec (s : list Z) : cdec -> Prop :=
  (* forwarded: the callers handed over on one stream (CH09) *)
  | CAcc11 q r c : IDec s (D.CAcc q r c) -> D.c_v q >= 1000 -> CallerDec s (CDAcc q r c)
  | CAcc09 q r c : IDec s (D.CAcc q r c) -> D.c_v q < 1000 -> CallerDec s (CDAcc q r c)
  (* the request line: an error code *)
  | CRejLine w1 c1 z : CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
      RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) <> RL.NGX_AGAIN ->
      RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) <> RL.NGX_OK ->
      s = CL.c_w c1 ++ z -> CallerDec s (CDRej RLine)
  (* ngx_http_validate_host refuses *)
  | CRejHost w1 c1 z k1 ver a e : CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
      RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_OK ->
      RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
      RL.r_version (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some ver ->
      s = CL.c_w c1 ++ z ->
      RL.s_rs (RL.r_st (RL.parse s 0 RL.fresh)) = RL.PAt a -> RL.s_me (RL.r_st (RL.parse s 0 RL.fresh)) = RL.PAt e ->
      HostR s (RL.r_st (RL.parse s 0 RL.fresh)) false -> CallerDec s (CDRej RHost)
  (* ngx_http_parse_header_line: NGX_HTTP_PARSE_INVALID_HEADER *)
  | CRejHdr c1 k1 ver c2 z m1 : LineHost s c1 k1 ver c2 z ->
      C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OInval m1 -> CallerDec s (CDRej RHdr)
  (* a header handler refuses *)
  | CRejHand c1 k1 ver c2 z kh m1 : LineHost s c1 k1 ver c2 z ->
      C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OHDone kh m1 ->
      HandR (map D.bpair (HSC.h_fs c2)) None -> CallerDec s (CDRej RHand)
  (* ngx_http_process_request_header: not NGX_OK *)
  | CRejPrh c1 k1 ver c2 z kh m1 st o : LineHost s c1 k1 ver c2 z ->
      C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OHDone kh m1 ->
      HandR (map D.bpair (HSC.h_fs c2)) (Some st) ->
      PrhR (D.c_prh_in (RL.s_method (RL.r_st (RL.parse s 0 RL.fresh))) ver st) o -> P.out_ret o <> P.NGX_OK ->
      CallerDec s (CDRej RPrh)
  (* ngx_http_parse_chunked: an error code *)
  | CRejBody c1 k1 ver c2 z kh m1 st o c3 rc k q1 sz1 : LineHost s c1 k1 ver c2 z ->
      C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OHDone kh m1 ->
      HandR (map D.bpair (HSC.h_fs c2)) (Some st) ->
      PrhR (D.c_prh_in (RL.s_method (RL.r_st (RL.parse s 0 RL.fresh))) ver st) o -> P.out_ret o = P.NGX_OK ->
      P.out_chunked o = 1 -> BSC.KStar (BSC.KC (HSC.hbuf c2) 0 (kh + 1) K.CStart 0 []) c3 ->
      BSC.kcall c3 = K.OEnd rc k q1 sz1 -> rc <> K.NGX_OK -> rc <> K.NGX_AGAIN ->
      CallerDec s (CDRej RBody)
  (* NGX_AGAIN with room left: wait *)
  | CWaitLine w1 c1 : CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
      RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_AGAIN -> full (CL.cbuf c1) = false ->
      CallerDec s CDWait
  | CWaitHdr c1 k1 ver c2 z m1 : LineHost s c1 k1 ver c2 z ->
      C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OAgain m1 -> full (HSC.hbuf c2) = false ->
      CallerDec s CDWait
  | CWaitBody c3 k q1 sz1 : BSC.kcall c3 = K.OEnd K.NGX_AGAIN k q1 sz1 -> CallerDec s CDWait
  (* NGX_AGAIN on a full buffer that cannot grow: 414 or 494, close *)
  | CLimitLine w1 c1 : CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
      RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_AGAIN -> full (CL.cbuf c1) = true ->
      CallerDec s CDLimit
  | CLimitHdr c1 k1 ver c2 z m1 : LineHost s c1 k1 ver c2 z ->
      C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2) = C.OAgain m1 -> full (HSC.hbuf c2) = true ->
      CallerDec s CDLimit.

  (** What a decision says to the connection model, if anything. *)
  Definition dec_out (d : cdec) : option D.cout :=
    match d with CDAcc q r c => Some (D.CAcc q r c) | CDRej _ => Some D.CRej | CDWait | CDLimit => None end.

  (** ** PC58 *)
  Definition Covered (d : cdec) : Prop :=
    match d with CDRej RBody | CDLimit => False | _ => True end.

  Theorem caller_cover s d y : LC -> CallerDec s d -> Covered d -> dec_out d = Some y -> IDecX s y.
  Proof.
    intros L H Cv Eo. destruct H as
      [q r c Hi _|q r c Hi _|w1 c1 z S1 Na No Es|w1 c1 z k1 ver a e S1 Ok Pk Vr Es Ra Me Ho
      |c1 k1 ver c2 z m1 Lh Iv|c1 k1 ver c2 z kh m1 Lh Dn Hd|c1 k1 ver c2 z kh m1 st o Lh Dn Hd Po No
      | | | | | |]; cbn in Cv, Eo; try contradiction; try discriminate Eo; injection Eo as <-.
    - exact (XOld s _ Hi).
    - exact (XOld s _ Hi).
    - exact (XOld s _ (ND.DRejLine early HostR HandR PrhR TgtR CloseR s w1 c1 z S1 Na No Es)).
    - exact (XOld s _ (ND.DRejHost early HostR HandR PrhR TgtR CloseR s w1 c1 z k1 ver a e S1 Ok Pk Vr Es Ra Me Ho)).
    - exact (XRejHdr s c1 k1 ver c2 z m1 Lh Iv).
    - exact (XRejHand s c1 k1 ver c2 z kh m1 Lh Dn Hd).
    - exact (XRejPrh s c1 k1 ver c2 z kh m1 st o Lh Dn Hd Po No).
  Qed.

  (** What is left out, by name. *)
  Theorem caller_uncovered d : ~ Covered d -> d = CDRej RBody \/ d = CDLimit.
  Proof. destruct d as [q r c|[| | | | | ]| |]; cbn; intros H; try (exfalso; exact (H I)); auto. Qed.

  Theorem caller_graph s d y : LC -> CallerDec s d -> Covered d -> dec_out d = Some y -> y = D.c_req early s.
  Proof. intros L H Cv Eo. exact (idecx_graph L s y (caller_cover s d y L H Cv Eo)). Qed.

  (** The connection model that decides with the covered caller decisions. *)
  Definition CallerG (s : list Z) (y : D.cout) : Prop := exists d, CallerDec s d /\ Covered d /\ dec_out d = Some y.

  Variable hostv : bytes.
  Variable part : bytes -> list bytes.
  Hypothesis Hh : hostv <> [].
  Hypothesis Hp : forall b, concat (part b) = b.

  Theorem ngx_caller_profile : LC ->
    ConformsOn (ImplConn.kst * ImplConn.nst) (option nev) st nev nev NC.CNInit (EN.CNStepG hostv CallerG)
      (obind (option nev) (option nev) nev (@Some (option nev)) (fun l => l))
      SInit (NStep D.lim early hostv) (@Some nev) (fun _ x => NC.AllFwdableN hostv x).
  Proof.
    intros L. apply (EN.ngx_contract_profile early hostv part Hh Hp CallerG).
    intros s y (d & H & Cv & Eo). exact (caller_graph s d y L H Cv Eo).
  Qed.

  (** ** PC57: at the limit the model closes, it does not refuse *)
  Theorem limit_close k n : NC.CNStep early hostv (k, n) (Some NClose)
    (k, ImplConn.Nn (ImplConn.n_in n) (ImplConn.n_pos n) (ImplConn.n_reqs n) true (ImplConn.n_fq n) (ImplConn.n_out n)).
  Proof. apply NC.NLClose. Qed.
End Cover.

(** ** PC-F09: an HTTP/1.1 request forwarded *)
Section Witness11.
  Variable early : bytes -> bytes -> bool.

  (** [GET / HTTP/1.1], [Host: a], an empty line. *)
  Definition w11 : list Z :=
    [71; 69; 84; 32; 47; 32; 72; 84; 84; 80; 47; 49; 46; 49; 13; 10; 72; 111; 115; 116; 58; 32; 97; 13; 10; 13; 10].

  Definition c1_11 : CL.cfg := CL.Cfg w11 0 0 RL.PNull 0 RL.fresh.
  Definition m_line : C.pm := match C.parse false false w11 16 C.fresh with C.ODone _ m => m | _ => C.fresh end.
  Definition c2_11 : HSC.hcfg :=
    HSC.HC (HSC.h_w (CHo.head_start c1_11 16)) (HSC.h_d (CHo.head_start c1_11 16)) (24 + 1) (24 + 1) C.fresh
      (S (HSC.h_n (CHo.head_start c1_11 16)))
      (HSC.h_fs (CHo.head_start c1_11 16) ++ HSC.field (HSC.hbuf (CHo.head_start c1_11 16)) m_line).
  Definition m_end : C.pm := match C.parse false false w11 25 C.fresh with C.OHDone _ m => m | _ => C.fresh end.
  Definition st11 : R.nix := match D.t_handle (map D.bpair (HSC.h_fs c2_11)) with Some st => st | None => R.nix0 end.
  Definition o11 : P.prh_out := P.spec_process_request_header (D.c_prh_in 2 1001 st11).

  Theorem idec_acc11 :
    exists q r c, ND.IDec early ND.gHost ND.gHand ND.gPrh ND.gTgt ND.gClose w11 (D.CAcc q r c) /\
      D.c_m q = [71; 69; 84] /\ D.c_t q = [47] /\ D.c_v q = 1001 /\
      D.c_fs q = [([72; 111; 115; 116], [97])] /\ D.c_body q = [] /\ r = [].
  Proof.
    do 3 eexists. split.
    - apply (ND.DAcc early ND.gHost ND.gHand ND.gPrh ND.gTgt ND.gClose w11 w11 c1_11 16 1001 0 2 c2_11 26 m_end st11
        w11 [] 27 [] [47] false o11).
      + apply CL.LS0.
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + lia.
      + apply (HSC.HS1 _ _ _ (HSC.HLine (CHo.head_start c1_11 16) 24 m_line ltac:(vm_compute; reflexivity)
          ltac:(exists 16, 20, 22, 23, 0; vm_compute; repeat split))). apply HSC.HS0.
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + apply CHo.BANone; [vm_compute; discriminate|vm_compute; reflexivity].
      + intros Ch. vm_compute in Ch. discriminate Ch.
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
    - vm_compute. repeat split.
  Qed.
End Witness11.
