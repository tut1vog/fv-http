(** * ES349 (file ESE2EWitness): one instance, every contract, five scenarios

    Model witnesses only.  One set of parameters for both paths: ES240
    with one connection, the toy request codec [mdec], the stateful
    response codec [henc]/[hdec] of [ESXSyncWitness] with its contract
    [hsy], profile [pS]; the full-buffering back end of [ESXRouteWitness]
    (ES180 with the RFC writer and reader, the nginx-style forwarder);
    the streaming front end of [ESXStreamWitness].

    - [contracts]: [E2EContracts] holds for these parameters: one
      record, every contract of both paths together.
    - [es349]: under that record, by [es350], five executions of the
      instance end in [EndToEndSafe] states with the following
      deliveries or refusals:
      1. full buffering, normal: the GET's 200 on stream 3 (the POST on
         stream 1 is reset and its answer dropped);
      2. streaming, normal: the GET's 200 on stream 3, whose request was
         validated and committed;
      3. streaming, early: the POST's 413 on stream 1 while the request
         body is incomplete; the request has no back-end commit and was
         not validated;
      4. reset: the client resets stream 1, the front end aborts the
         request, the forwarded answer is dropped and nothing is ever
         sent to stream 1 again;
      5. reopen: after the GET on [(0, 1, 3)] was answered, the HTTP/2
         connection is dropped and reopened; a GET on stream 1 of the new
         generation [(0, 2, 1)] is answered and delivered, encoded from
         the new generation's initial encoder state while the old
         generation's encoder state is not the initial one. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Response RSer Ambiguity ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst SDMsg
  ESRetry ESPool ESRes INVCore INVOblig ESUnify ESResp ESGen ESBytes ESBytesRFC ESTerm ESLife ESTermRFC ESJoint.
From FvHttp Require H2Frame H2Msg.
From FvHttp Require Import INVJoint ESMux INVMux ESMuxWitness ESMuxTerm INVMuxTerm ESMuxTermWitness ESFlow INVFlow ESFrame INVFrame ESFrameMain ESFrameWitness
  ESMsg ESMsgFrame INVMsg ESMsgMain ESMsgWitness ESReq ESBi INVBi ESBiMain ESBiWitness.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree ESXJoint INVX ESXMain ESXHttp Pair ChainTrace ESXWitness ESXRoute
  ESRespConv ESXResp ESXRouteWitness ESXRespWitness ESXSync ESXSyncWitness.
From FvHttp Require ESStream ESStreamH2 ESStreamLife ESStreamLifeH2 ESStreamResp ESStreamRespH2 ESStreamRoute.
From FvHttp Require Import ESXStream ESXStreamWitness ESE2E ESE2EBody ESE2EOnce.
Import ListNotations.

Local Abbreviation Q3 := (bytes * bytes * bytes)%type.
Local Abbreviation pS := ESStreamLifeH2.pS.
Local Abbreviation h2req := H2Msg.h2req.
Local Abbreviation P2 := ESStreamRespH2.P2.

(** ** Scenario 1 at profile [pS]: the full-buffering run of [ESXSyncWitness] *)
Local Abbreviation HB := (ESBytes.bstate byte qwrite Q3 request response byte bytes).
Local Abbreviation HE := (ESBytes.bev qwrite request response).
Local Abbreviation BSt := (BStep byte qwrite Q3 request qw_bytes qw_ok (spec_view_mr strict) fw response rfin byte bytes
                             ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt)).
Local Abbreviation YRp := (YR 3 None hdec minfo_st 0 mdec pS bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
                            response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) (fun r => r) hst henc None).
Local Abbreviation YSw := (@YRS nat hst nat byte qwrite Q3 response byte bytes hst).
Local Abbreviation XSw := (ESXJoint.XS byte qwrite Q3 response byte bytes).
Local Abbreviation brp := (brun 3 None hdec minfo_st 0 mdec pS bW).
Local Abbreviation stp := (bstep 3 None hdec minfo_st 0 mdec pS bW).
Local Abbreviation vdlx := (fun J : @ESXJoint.xst nat hst nat byte qwrite Q3 response byte bytes =>
  v_dl _ _ _ _ _ (f_v _ _ _ _ _ (b_f _ _ _ _ _ _ _ (ESXJoint.xh1 _ _ _ _ _ _ J)))).
Local Abbreviation M2 := [(ESXWitness.k3, qg); (k1, qp)].

Lemma brp_app (s : bstate nat hst nat) e1 e2 : brp s (e1 ++ e2) =
  match brp s e1 with
  | Some (s1, l1) => match brp s1 e2 with Some (s2, l2) => Some (s2, l1 ++ l2) | None => None end
  | None => None end.
Proof.
  revert s. induction e1 as [|e e1 IH]; intros s; cbn -[bstep].
  - destruct (brp s e2) as [(?, ?)|]; reflexivity.
  - destruct (stp s e) as [(s1, l)|]; [|reflexivity]. rewrite IH.
    destruct (brp s1 e1) as [(s2, l2)|]; [|reflexivity]. destruct (brp s2 e2) as [(?, ?)|]; reflexivity.
Qed.

Lemma pcvx_200 : pframes pS hst henc 3 None (H2Msg.q_method qg) true r200 = Some (fst C3, G200).
Proof. vm_compute; reflexivity. Qed.

Lemma pevx3_info : option_map (fun x => (ESXJoint.dels (snd x), elig (fst x) ESXWitness.k3, gen_ok (fst x) ESXWitness.k3)) (brp hb0 evx3) =
  Some (M2, true, true) /\ forallb (fun e => negb (is_send2 e)) evx3 = true.
Proof. split; vm_compute; reflexivity. Qed.

Lemma psend_info : option_map (fun x => elig (fst x) k1) (brp hb0 (evx3 ++ hsF)) = Some false /\
  option_map (fun x => option_map (fun y => bresp (snd y)) (stp (fst x) (BX (XRecv 0)))) (brp hb0 ((evx3 ++ hsF) ++ rcv2))
    = Some (Some (Some (ESXWitness.k3, mget, m200))) /\ forallb (fun e => negb (is_send2 e)) rcv2 = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma pyr_h1 (s3 : bstate nat hst nat) : YRp (YSw (XSw s3 bstart M2) [] (fun _ _ => None) []) ->
  exists b, YRp (YSw (XSw s3 b M2) [] (fun _ _ => None) []) /\
    map (fun d => (d_cl _ d, d_fin _ d, d_rsp _ d)) (vdlx (XSw s3 b M2)) = [(0, true, r200); (1, true, r200)].
Proof.
  intros H1.
  assert (H : Reach HB HE (fun b1 => b1 = bstart) (fun b1 e b2 => BSt b1 e b2 /\ NoSub qwrite response e) bstart)
    by (apply RInit; reflexivity).
  unfold bstart in H, H1. cbn in H.
  fnx H ltac:(openk 0).
  fnx H ltac:(openk 1).
  fnx H ltac:(dispk 0 1).
  fnx H ltac:(dispk 1 0).
  fnx H ltac:(ureq ltac:(eapply UBack with (k := 0) (e := EDeliver _ (length (qw_bytes (fw (tq qp))))); solve [qsolve])).
  fnx H ltac:(commitk 0 (qw_view (fw (tq qp)))).
  fnx H ltac:(ureq ltac:(eapply UBack with (k := 1) (e := EDeliver _ (length (qw_bytes (fw (tq qg))))); solve [qsolve])).
  fnx H ltac:(commitk 1 (qw_view (fw (tq qg)))).
  fnx H ltac:(genk 1 1 r200 ok_g).
  fnx H ltac:(genk 0 0 r200 ok_p).
  fnx H ltac:(eapply BSFlush with (k := 1) (n := 1000)).
  fnx H ltac:(eapply BSFlush with (k := 0) (n := 1000)).
  fnx H ltac:(readk 1).
  fnx H ltac:(readk 0).
  eexists. split; [exact (y_lift1 3 None hdec minfo_st 0 mdec pS bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
                response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) (fun r => r) hst henc None
                _ _ _ _ _ _ _ H1 H)|].
  vm_compute; reflexivity.
  all: intros g' r' Hg Hn; destruct g'; [cbn in Hn; discriminate Hn|lia].
Qed.

(** ES318 steps: the GET's 200 converted and sent on stream 3; the POST's
    dropped (stream 1 reset). *)
Lemma pyr_fwd (s3 s4 : bstate nat hst nat) l4 b : YRp (YSw (XSw s3 b M2) [] (fun _ _ => None) []) ->
  map (fun d => (d_cl _ d, d_fin _ d, d_rsp _ d)) (vdlx (XSw s3 b M2)) = [(0, true, r200); (1, true, r200)] ->
  elig s3 ESXWitness.k3 = true -> gen_ok s3 ESXWitness.k3 = true -> brp s3 hsF = Some (s4, l4) -> elig s4 k1 = false ->
  YRp (YSw (XSw s4 b M2) [(ESXWitness.k3, Some G200); (k1, None)] (updf hst (fun _ _ => None) 0 1 (fst C3)) (map (fun f => (ESXWitness.k3, f)) G200)).
Proof.
  intros H2 Vd E3 G3 R4 E1.
  destruct (vdlx (XSw s3 b M2)) as [|d1 [|d2 [|? ?]]] eqn:Vl; try discriminate Vd.
  cbn in Vd. injection Vd as V1 V1f V1r V2 V2f V2r.
  assert (H3 : YRp (YSw (XSw s4 b M2) ([] ++ [(ESXWitness.k3, Some G200)])
                     (updf hst (fun _ _ => None) 0 1 (fst C3)) ([] ++ map (fun f => (ESXWitness.k3, f)) G200))).
  { eapply RNext; [exact H2|]. eapply YSSend with (d := d1) (q := qg) (s' := s4) (ls := l4).
    - cbn [length]. transitivity (nth_error [d1; d2] 0); [f_equal; exact Vl|reflexivity].
    - rewrite V1. reflexivity.
    - exact E3.
    - exact G3.
    - rewrite V1f, V1r. exact pcvx_200.
    - cbn [ESXJoint.xh2]. unfold sends. change (kslot ESXWitness.k3) with 0. fold hsF. exact R4. }
  cbn [app] in H3.
  change [(ESXWitness.k3, Some G200); (k1, None)] with ([(ESXWitness.k3, Some G200)] ++ [(k1, @None (list xframe))]).
  eapply RNext; [exact H3|]. eapply YSDrop with (d := d2).
  - cbn [length]. transitivity (nth_error [d1; d2] 1); [f_equal; exact Vl|reflexivity].
  - unfold route. cbn [ESXJoint.xmap]. rewrite V2. reflexivity.
  - exact E1.
Qed.


Lemma pyr_states : exists s3 l3 s4 l4 s5 l5 s6 l6, brp hb0 evx3 = Some (s3, l3) /\ ESXJoint.dels l3 = M2 /\
  elig s3 ESXWitness.k3 = true /\ gen_ok s3 ESXWitness.k3 = true /\ brp s3 hsF = Some (s4, l4) /\ elig s4 k1 = false /\
  brp s4 rcv2 = Some (s5, l5) /\ stp s5 (BX (XRecv 0)) = Some (s6, l6) /\ bresp l6 = Some (ESXWitness.k3, mget, m200).
Proof.
  destruct pevx3_info as (Ei & _). destruct psend_info as (Si & Di & _).
  rewrite (brp_app _ evx3 hsF) in Si. rewrite (brp_app _ (evx3 ++ hsF) rcv2), (brp_app _ evx3 hsF) in Di.
  destruct (brp hb0 evx3) as [(s3, l3)|] eqn:R3; [|discriminate Ei]. cbn [option_map fst snd] in Ei. injection Ei as Ed E3 G3.
  destruct (brp s3 hsF) as [(s4, l4)|] eqn:R4; [|discriminate Si]. cbn [option_map fst] in Si. injection Si as E1.
  destruct (brp s4 rcv2) as [(s5, l5)|] eqn:R5; [|discriminate Di]. cbn [option_map fst] in Di.
  destruct (stp s5 (BX (XRecv 0))) as [(s6, l6)|] eqn:R6; [|discriminate Di]. cbn [option_map snd] in Di. injection Di as Br.
  exists s3, l3, s4, l4, s5, l5, s6, l6. exact (conj eq_refl (conj Ed (conj E3 (conj G3 (conj R4 (conj E1 (conj R5 (conj R6 Br)))))))).
Qed.

Theorem pyr_run : exists Y, YRp Y /\ map fst (yrt _ _ _ _ _ _ _ Y) = [ESXWitness.k3; k1] /\
  map snd (yrt _ _ _ _ _ _ _ Y) = [Some G200; None] /\
  exists e2 s' (l : blbl nat), stp (ESXJoint.xh2 _ _ _ _ _ _ (yj _ _ _ _ _ _ _ Y)) e2 = Some (s', l) /\ bresp l = Some (ESXWitness.k3, mget, m200).
Proof.
  destruct pyr_states as (s3 & l3 & s4 & l4 & s5 & l5 & s6 & l6 & R3 & Ed & E3 & G3 & R4 & E1 & R5 & R6 & Br).
  assert (H0 : YRp (YSw (XSw hb0 (binit byte qwrite Q3 request 2 response byte bytes) []) [] (fun _ _ => None) [])).
  { apply RInit. split; [split; [exact hb0_init|split; reflexivity]|split; [reflexivity|split; reflexivity]]. }
  pose proof (y_lift2 3 None hdec minfo_st 0 mdec pS bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
                response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) (fun r => r) hst henc None
                _ _ _ _ _ _ evx3 s3 l3 H0 R3 (proj2 pevx3_info)) as H1.
  rewrite Ed in H1. cbn [app length] in H1. fold bstart in H1.
  destruct (pyr_h1 s3 H1) as (b & H2 & Vd).
  pose proof (pyr_fwd s3 s4 l4 b H2 Vd E3 G3 R4 E1) as H4.
  pose proof (y_lift2 3 None hdec minfo_st 0 mdec pS bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
                response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) (fun r => r) hst henc None
                _ _ _ _ _ _ rcv2 s5 l5 H4 R5 (proj2 (proj2 psend_info))) as H5.
  eexists. split; [exact H5|]. split; [reflexivity|]. split; [reflexivity|].
  exists (BX (XRecv 0)), s6, l6. split; [exact R6|exact Br].
Qed.


(** ** Scenario 5: the HTTP/2 connection reopened *)
Import String.StringSyntax.
Local Open Scope string_scope.
Local Abbreviation ZST := (@zst nat hst nat hst h2req h2req request P2).
Local Abbreviation ZEV := (@zev nat).
Definition rqG1 := mkXF 1 (XHead (ser ESStreamLifeH2.fb) true true None).
Definition reopenZ : list ZEV :=
  map ZB [xl (FT (TDrop 0)); xl (FT (TCore (MSubmit 9 90))); xl (FT (TCore (MOpen 0))); xl (FT (TCore (MStart 2 0)))].
(** Front-end request 4 from stream [(0, 2, 1)], a GET, to back-end connection 0, answered normally. *)
Definition getR : list ZEV :=
  [ZB (BQSend 0 rqG1); ZB (BQRecv 0); zs 4 k2; zl (ESStreamLife.LHead _ _ 4 ESStreamLifeH2.fb); zl (ESStreamLife.LAssign _ _ 4 0);
   zl (ESStreamLife.LEnd _ _ 4 []); zl (ESStreamLife.LConv _ _ 4); zl (ESStreamLife.LWrite _ _ 4 (length (ESStreamLifeH2.hb2 ESStreamLifeH2.hbb)));
   zl (ESStreamLife.LFCommit _ _ 4); zl (ESStreamLife.LRead _ _ 0 0); zr (ESStreamResp.RGen _ _ 0 0); zr (ESStreamResp.RDel _ _ 0 0);
   ZW (ESStreamRoute.SFwd _ _ _ 0 0)].
Definition evZR : list ZEV :=
  pre5 ++ getB3 ++ [ZB (xl (FT (TCore (MEnd 0 3)))); ZSend; xr0] ++ reopenZ ++ getR ++ [ZB (xl (FT (TCore (MEnd 0 1)))); ZSend].

Definition zframes (Z : ZST) : list (key * option (list xframe)) :=
  map (fun a => (fst a, option_map (fun t => let '(_, _, F) := t in F) (snd a))) (zrt _ _ _ _ _ Z).

Theorem zw_reopen : exists Z s' l, zrn2 Z0 evZR = Some Z /\ st2 (zb _ _ _ _ _ Z) (BX (XRecv 0)) = Some (s', l) /\
  bresp l = Some (k2, mget, M200) /\
  zrtv Z = [(k3, Some (mget, (ESStreamRespH2.s200, []))); (k2, Some (mget, (ESStreamRespH2.s200, [])))] /\
  zframes Z = [(k3, Some (snd (canon henc 3 None M200))); (k2, Some (snd (canon henc 1 None M200)))] /\
  zen _ _ _ _ _ Z 0 1 = fst (canon henc 3 None M200) /\ zen _ _ _ _ _ Z 0 2 = fst (canon henc 1 None M200) /\
  fst (canon henc 3 None M200) <> None.
Proof. apply zwit. vm_compute. repeat apply conj; first [reflexivity|discriminate]. Qed.

(** ** Every contract of both paths, for this one instance *)
Definition C349 : Prop :=
  E2EContracts None hdec minfo_st pS hst henc None hsy byte qwrite Q3 Q3 qw_bytes qw_view eq qw_ok (spec_view_mr strict) fw
    response byte bytes ser_rfc rwok rcls rd_rfc rsp_sim ht_qctx (lctxx hv true prt)
    h2req h2req request P2 (ESStreamH2.hv pS) ESStreamH2.hd H2Msg.q_body (ESStreamLifeH2.fin2 pS) ESStreamLifeH2.Tf2 ESStreamLifeH2.Tp2
    (ESStreamLifeH2.iv2 pS) ESStreamLifeH2.lim2 ESStreamLifeH2.bp2 ESStreamLifeH2.Obs2 ESStreamRespH2.ef2 H2Msg.q_method.

Theorem contracts : C349.
Proof.
  destruct ESStreamLifeH2.contract2 as (Mo & Pc & _). econstructor.
  - exact hsy_init.
  - exact hsy_step.
  - intros fs. reflexivity.
  - exact (spec_view_faithful strict).
  - exact (spec_view_stable strict).
  - exact rfc_online.
  - exact (hx_hcx hv true prt).
  - exact Mo.
  - exact Pc.
  - exact (ESStreamLifeH2.fin2_ok pS).
  - exact (ESStreamLifeH2.iv2_sound pS).
  - exact (ESStreamLifeH2.lim2_ok pS).
  - exact (ESStreamLifeH2.faith2 pS).
  - exact ESStreamLifeH2.stab2.
  - exact ESStreamRespH2.efc2.
  - exact hvc2.
Qed.

Local Abbreviation SafeBw := (@SafeB nat hst nat 3 None hdec minfo_st 0 mdec pS bW hst None hsy t_base byte qwrite Q3 Q3 qw_view eq fw response byte bytes (fun r => r)).
Local Abbreviation SafeSw := (@SafeS nat hst nat 3 None hdec minfo_st 0 mdec pS bW hst None hsy h2req h2req request P2 H2Msg.q_method rof2).
Local Abbreviation commitw := (@commit_s nat hst nat hst h2req h2req request P2).

Lemma es350w : (forall Y, YRp Y -> SafeBw Y) /\
  (forall Z, ZR 3 None hdec minfo_st 0 mdec pS bW hst henc None h2req h2req request P2
    (ESStreamH2.hv pS) (ESStreamLifeH2.fin2 pS) ESStreamLifeH2.Tf2 ESStreamLifeH2.Tp2 (ESStreamLifeH2.iv2 pS) ESStreamLifeH2.lim2
    ESStreamLifeH2.bp2 ESStreamRespH2.rf2 ESStreamRespH2.ef2 rof2 Z -> SafeSw Z).
Proof.
  exact (es350 3 None hdec minfo_st 0 mdec pS bW hst henc None hsy t_base byte qwrite Q3 Q3 qw_bytes qw_view eq qw_ok (spec_view_mr strict) fw 2
           response rfin byte bytes ser_rfc rwok rcls rd_rfc rsp_sim ht_qctx (lctxx hv true prt) (fun r => r)
           h2req h2req request P2 (ESStreamH2.hv pS) ESStreamH2.hd H2Msg.q_body (ESStreamLifeH2.fin2 pS) ESStreamLifeH2.Tf2 ESStreamLifeH2.Tp2
           (ESStreamLifeH2.iv2 pS) ESStreamLifeH2.lim2 ESStreamLifeH2.bp2 ESStreamLifeH2.Obs2 ESStreamRespH2.rf2 ESStreamRespH2.ef2
           H2Msg.q_method rof2 contracts).
Qed.

(** The kind of the answer a delivery is safe for, read off the forwarding record. *)
Lemma kind_of (Z : ZST) x o mt ins r k r1 k1' :
  @ans_s nat hst nat hst h2req h2req request P2 rof2 Z x o mt ins r k ->
  (forall n r0 k0, nth_error (ESStreamRoute.sfw _ _ _ _ _ (zw _ _ _ _ _ Z)) n = Some (x, r0, k0, true) -> r0 = r1 /\ k0 = k1') ->
  k = k1'.
Proof. intros (n & r0 & F & _ & Ef & _) U. exact (proj2 (U n r0 k Ef)). Qed.

(** ES349: under the one record of contracts, the five scenarios. *)
Theorem es349 : C349 /\
  (** 1. full buffering, normal answer *)
  (exists Y e2 s' l, YRp Y /\ stp (ESXJoint.xh2 _ _ _ _ _ _ (yj _ _ _ _ _ _ _ Y)) e2 = Some (s', l) /\
     bresp l = Some (ESXWitness.k3, mget, m200) /\ SafeBw Y) /\
  (** 2. streaming, normal answer: its request has a back-end commit *)
  (exists Z s' l, zrn2 Z0 evZM = Some Z /\ st2 (zb _ _ _ _ _ Z) (BX (XRecv 0)) = Some (s', l) /\
     bresp l = Some (k3, mget, M200) /\ SafeSw Z /\ commitw Z 3) /\
  (** 3. streaming, early answer: its request has none *)
  (exists Z s' l, zrn2 Z0 evZE = Some Z /\ st2 (zb _ _ _ _ _ Z) (BX (XRecv 0)) = Some (s', l) /\
     bresp l = Some (k1, post, M413) /\ SafeSw Z /\ ~ commitw Z 1 /\ qph2 Z k1 = Some RBody) /\
  (** 4. reset: nothing is ever sent to the reset stream again *)
  (exists Z, zrn2 Z0 evZA = Some Z /\ SafeSw Z /\ zrtv Z = [(k1, None)] /\
     forall es Z', zrn2 Z es = Some Z' -> exists l, zrt _ _ _ _ _ Z' = zrt _ _ _ _ _ Z ++ l /\ forall o, In (k1, o) l -> o = None) /\
  (** 5. reopen: the new generation's stream is answered from the initial encoder state *)
  (exists Z s' l, zrn2 Z0 evZR = Some Z /\ st2 (zb _ _ _ _ _ Z) (BX (XRecv 0)) = Some (s', l) /\
     bresp l = Some (k2, mget, M200) /\ SafeSw Z /\
     zframes Z = [(k3, Some (snd (canon henc 3 None M200))); (k2, Some (snd (canon henc 1 None M200)))] /\
     zen _ _ _ _ _ Z 0 2 = fst (canon henc 1 None M200) /\ zen _ _ _ _ _ Z 0 1 <> None).
Proof.
  destruct es350w as (Hb & Hs). split; [exact contracts|]. split.
  { destruct pyr_run as (Y & Hy & _ & _ & e2 & s' & l & S2 & Br). exists Y, e2, s', l. auto. }
  split.
  { destruct zw_multi as ((Z & s' & l & Rn & S2 & Br & Sf & _ & _ & _ & _ & _ & L3) & _).
    pose proof (Hs Z (zrn2_reach _ _ Rn)) as Sz. exists Z, s', l. split; [exact Rn|]. split; [exact S2|]. split; [exact Br|].
    split; [exact Sz|].
    destruct (e2e_deliv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sz _ _ _ _ _ _ S2 Br) as (o & ins & r & k & [[Or Ou] _ _ As _ [_ Fc]]).
    pose proof (Ou 3 L3) as <-. replace k with false in Fc; [exact (Fc eq_refl)|].
    symmetry. apply (kind_of Z k3 3 mget ins r k (ESStreamRespH2.s200, []) false As).
    intros n r0 k0 E. unfold zsfw in Sf. rewrite Sf in E. destruct n as [|[|n]]; cbn in E; unfold k1, k3 in E; try discriminate E; try (destruct n; discriminate E).
    inversion E; subst; split; reflexivity. }
  split.
  { destruct zw_early as (Z & s' & l & Rn & S2 & Br & Sf & _ & Qp & _ & _ & _ & L1).
    pose proof (Hs Z (zrn2_reach _ _ Rn)) as Sz. exists Z, s', l. split; [exact Rn|]. split; [exact S2|]. split; [exact Br|].
    split; [exact Sz|]. split; [|exact Qp].
    destruct (e2e_deliv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sz _ _ _ _ _ _ S2 Br) as (o & ins & r & k & [[Or Ou] _ _ As _ [Ec _]]).
    pose proof (Ou 1 L1) as <-. replace k with true in Ec; [exact (Ec eq_refl)|].
    symmetry. apply (kind_of Z k1 1 post ins r k (ESStreamRespH2.s413, []) true As).
    intros n r0 k0 E. unfold zsfw in Sf. rewrite Sf in E. destruct n as [|[|n]]; cbn in E; try discriminate E; try (destruct n; discriminate E).
    inversion E; subst; split; reflexivity. }
  split.
  { destruct zw_abort as (Z & Rn & _ & Rt & _ & _ & Fr). exists Z. split; [exact Rn|]. split; [exact (Hs Z (zrn2_reach _ _ Rn))|].
    split; [exact Rt|exact Fr]. }
  { destruct zw_reopen as (Z & s' & l & Rn & S2 & Br & _ & Fz & E1 & E2 & Nn).
    exists Z, s', l. split; [exact Rn|]. split; [exact S2|]. split; [exact Br|]. split; [exact (Hs Z (zrn2_reach _ _ Rn))|].
    split; [exact Fz|]. split; [exact E2|]. rewrite E1. exact Nn. }
Qed.

(** INV235 on scenario 2: the normal answer on stream 3 answers a
    request whose whole body (validated, taken by the front end, and
    reassembled by the HTTP/2 server) is the DATA stream 3 received; the
    stream's request is complete, so the bad branch of [es345_body] does
    not apply. *)
Theorem es349_body :
  exists Z s' l j rq q y, zrn2 Z0 evZM = Some Z /\ st2 (zb _ _ _ _ _ Z) (BX (XRecv 0)) = Some (s', l) /\
    bresp l = Some (k3, mget, M200) /\
    ESStreamRoute.look key (ESStreamRoute.sm _ _ _ _ _ (zw _ _ _ _ _ Z)) j = Some k3 /\
    ESXStream.sR h2req h2req request P2 (zw _ _ _ _ _ Z) j = Some rq /\ ESStreamLife.l_q h2req h2req rq = Some q /\
    qfind (bqs (zb _ _ _ _ _ Z)) k3 = Some y /\ qph y = RDone /\
    ESStreamLife.l_in h2req h2req rq = dbody y /\ H2Msg.q_body q = dbody y /\ mbody (qacc y) = dbody y.
Proof.
  destruct contracts as [Si Ss Hi _ _ _ _ Mo Pc Fc Iv Lc Fa St Ef Hv].
  destruct zw_multi as ((Z & s' & l & Rn & S2 & Br & Sf & _ & _ & Q3d & _) & _).
  destruct (es345_body 3 None hdec minfo_st 0 mdec pS bW hst henc None hsy Si Ss h2req h2req request P2
              (ESStreamH2.hv pS) ESStreamH2.hd H2Msg.q_body (ESStreamLifeH2.fin2 pS) ESStreamLifeH2.Tf2 ESStreamLifeH2.Tp2
              (ESStreamLifeH2.iv2 pS) ESStreamLifeH2.lim2 ESStreamLifeH2.bp2 ESStreamLifeH2.Obs2 ESStreamRespH2.rf2 ESStreamRespH2.ef2
              Mo Pc Fc Iv Lc Fa St Ef H2Msg.q_method Hv rof2 Hi Z _ s' l k3 mget M200 (zrn2_reach _ _ Rn) S2 Br)
    as (n & r & f & F & j & rq & h & y & _ & Ef' & Lj & Ej & _ & _ & Y & _ & _ & _ & Fin).
  assert (Hf : f = false).
  { assert (Ef2 : nth_error (zsfw Z) n = Some (k3, r, f, true)) by exact Ef'. rewrite Sf in Ef2.
    destruct n as [|[|n]]; cbn in Ef2; unfold k1, k3 in Ef2; try discriminate Ef2; try (destruct n; discriminate Ef2).
    inversion Ef2; subst; reflexivity. }
  destruct (Fin Hf) as (q & Eq & _ & [Done|Bad]).
  - exists Z, s', l, j, rq, q, y. destruct Done as (Pd & Eb & Bq & Mb). auto 12.
  - exfalso. assert (Q3e : option_map qph (qfind (bqs (zb _ _ _ _ _ Z)) k3) = Some RDone) by exact Q3d.
    rewrite Y in Q3e. cbn in Q3e. injection Q3e as Q3e. rewrite Bad in Q3e. discriminate Q3e.
Qed.

(** ES-F01 on scenario 2: the delivery step is taken; the execution's
    history has exactly one validated final delivery on stream 3, and
    by [es_f01_streaming] no continuation adds another. *)
Theorem es_f01_witness :
  exists Z Z', zrn2 Z0 evZM = Some Z /\
    Tr ZST ZEV (ZSt 3 None hdec minfo_st 0 mdec pS bW hst henc h2req h2req request P2
                  (ESStreamH2.hv pS) (ESStreamLifeH2.fin2 pS) ESStreamLifeH2.Tf2 ESStreamLifeH2.Tp2 (ESStreamLifeH2.iv2 pS) ESStreamLifeH2.lim2
                  ESStreamLifeH2.bp2 ESStreamRespH2.rf2 ESStreamRespH2.ef2 rof2)
       (zlab 3 None hdec minfo_st 0 mdec pS bW hst h2req h2req request P2) Z [(k3, mget, M200)] Z' /\
    dcount k3 [(k3, mget, M200)] = 1.
Proof.
  destruct zw_multi as ((Z & s' & l & Rn & S2 & Br & _) & _).
  exists Z, (ESXStream.ZS hst h2req h2req request P2 (zw _ _ _ _ _ Z) s' (zrt _ _ _ _ _ Z) (zen _ _ _ _ _ Z)).
  split; [exact Rn|]. split; [|reflexivity].
  assert (Lb : zlab 3 None hdec minfo_st 0 mdec pS bW hst h2req h2req request P2 Z (ZB (BX (XRecv 0))) = Some (k3, mget, M200)).
  { cbn [zlab]. match goal with |- context [match ?t with _ => _ end] => replace t with (Some (s', l)) by (symmetry; exact S2) end. exact Br. }
  match goal with |- Tr _ _ ?St ?lab _ _ ?Z' =>
    assert (Hs : St Z (ZB (BX (XRecv 0))) Z');
    [|pose proof (TrS _ _ St lab Z [] Z _ Z' (Tr0 _ _ St lab Z) Hs) as T; rewrite Lb in T; exact T] end.
  unfold ZSt. cbn [zstep ESXStream.is_xsend]. match goal with |- context [match ?t with _ => _ end] => replace t with (Some (s', l)) by (symmetry; exact S2) end. reflexivity.
Qed.

