(** * ES339 (file ESXStreamWitness): the streaming front end on ES240's frames

    Model witnesses only.  The joint model of [ESXStream] on: ES240 with
    one connection, the toy request codec [mdec] and the stateful response
    codec of [ESXSyncWitness] ([henc]/[hdec], ES321's contract proved
    there), profile [pS]; the streaming front end of [ESStreamRespH2]
    (HTTP/2 heads, verbatim content-length, the RFC reference reader as
    back end, a back end that echoes the body with 200 and answers 413
    early when the unread bytes start a POST request line).  Front-end
    request 1 starts from HTTP/2 stream [k1], request 3 from [k3].

    - [zw_early] (key requirement 1): the HTTP/2 request head is
      verified; one DATA byte of a two-byte body has arrived; the back end
      answers 413 early; the front end forwards it; the proxy converts it
      for POST, encodes and sends it with ES240's send step; the client
      receives it and delivers it, validated for POST.  At that point the
      HTTP/2 request is still in its body ([RBody]), the back end has no
      commit and the front end has not validated the request.
      [zw_early_es336]: the same through ES336: a unique source request
      without any back-end commit; no validation is claimed.
    - [zw_multi]: a POST on stream 1 (early 413 from back-end connection
      0) and a GET on stream 3 (normal 200 from back-end connection 1),
      interleaved; both are sent on the one HTTP/2 connection, sharing
      its decoder, and both are delivered with their own methods;
      [zw_multi_es335]: the GET's answer through ES335.
    - [zw_abort]: the client resets stream 1 after the early response
      was forwarded; the front end aborts request 1; the forwarded entry
      is dropped: no frame is sent.
    - [zw_guards]: the front end cannot take a head the HTTP/2 stream
      has not verified, body bytes the stream has not received, validate
      a request whose stream is not complete, or abort a request whose
      stream can still take a response. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec.
From FvHttp Require H2Frame H2Msg Response.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxWitness ESMuxTerm INVMuxTerm ESMuxTermWitness ESFlow INVFlow ESFrame INVFrame
  ESFrameMain ESFrameWitness ESMsg ESMsgFrame INVMsg ESMsgMain ESMsgWitness ESReq ESBi INVBi ESBiMain ESBiWitness.
From FvHttp Require Import ESXRoute ESRespConv ESXResp ESXSync ESXSyncWitness.
From FvHttp Require ESStream ESStreamH2 ESStreamLife ESStreamLifeH2 ESStreamResp ESStreamRespH2 ESStreamRoute.
From FvHttp Require Import ESXStream.
Import ListNotations.
Import String.StringSyntax.
Open Scope string_scope.

Local Abbreviation h2req := H2Msg.h2req.
Local Abbreviation P2 := ESStreamRespH2.P2.
Local Abbreviation pS := ESStreamLifeH2.pS.
Local Abbreviation fa := ESStreamLifeH2.fa.
Local Abbreviation fb := ESStreamLifeH2.fb.
Local Abbreviation ha := ESStreamLifeH2.ha.
Local Abbreviation hbb := ESStreamLifeH2.hbb.
Local Abbreviation hb2 := ESStreamLifeH2.hb2.
Local Abbreviation bs := ESStreamH2.bs.

(** The back end's answer as an HTTP/1.1 response. *)
Definition rof2 (r : P2) : Response.response :=
  Response.mkResponse (1, 1) (if bytes_eqb (fst r) ESStreamRespH2.s413 then 413 else 200) [] [] (snd r) [].

Local Abbreviation ZST := (@zst nat hst nat hst h2req h2req request P2).
Local Abbreviation ZEV := (@zev nat).
Definition zrn2 (Z : ZST) (es : list ZEV) := zrun 3 None hdec minfo_st 0 mdec pS bW hst henc h2req h2req request P2
  (ESStreamH2.hv pS) (ESStreamLifeH2.fin2 pS) ESStreamLifeH2.Tf2 ESStreamLifeH2.Tp2 (ESStreamLifeH2.iv2 pS) ESStreamLifeH2.lim2
  ESStreamLifeH2.bp2 ESStreamRespH2.rf2 ESStreamRespH2.ef2 rof2 Z es.
Definition st2 := @bstep nat hst nat 3 None hdec minfo_st 0 mdec pS bW.
Local Abbreviation ZRw := (ZR 3 None hdec minfo_st 0 mdec pS bW hst henc None h2req h2req request P2
  (ESStreamH2.hv pS) (ESStreamLifeH2.fin2 pS) ESStreamLifeH2.Tf2 ESStreamLifeH2.Tp2 (ESStreamLifeH2.iv2 pS) ESStreamLifeH2.lim2
  ESStreamLifeH2.bp2 ESStreamRespH2.rf2 ESStreamRespH2.ef2 rof2).

Definition Z0 : ZST := {| zw := ESStreamRoute.sr0 h2req h2req request P2 key; zb := hb0; zrt := []; zen := fun _ _ => None |}.

Lemma z0_reach : ZRw Z0.
Proof. apply ZR0. split; [reflexivity|]. split; [exact hb0_init|]. split; reflexivity. Qed.

Lemma zrn2_reach es Z : zrn2 Z0 es = Some Z -> ZRw Z.
Proof. intros H. exact (zrun_reach _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z0_reach H). Qed.

(** ** Events *)
Local Abbreviation LE := (ESStreamLife.lev (list field) (list field)).
Definition zl (e : LE) : ZEV := ZW (ESStreamRoute.SR _ _ _ (ESStreamResp.RL _ _ e)).
Definition zr (e : ESStreamResp.rev (list field) (list field)) : ZEV := ZW (ESStreamRoute.SR _ _ _ e).
Definition zs i (x : key) : ZEV := ZW (ESStreamRoute.SStart _ _ _ i x).
Definition xr0 : ZEV := ZB (BX (XRecv 0)).

(** The client's request frames: stream 1's POST head (content-length 2)
    and one body byte; stream 3's GET, complete in one HEADERS frame. *)
Definition rqA := mkXF 1 (XHead (ser fa) true false None).
Definition rqD := mkXF 1 (XData (bs "h") false None).
Definition rqB := mkXF 3 (XHead (ser fb) true true None).

Definition headA : list ZEV :=
  [ZB (BQSend 0 rqA); ZB (BQRecv 0); zs 1 k1; zl (ESStreamLife.LHead _ _ 1 fa); zl (ESStreamLife.LAssign _ _ 1 0);
   zl (ESStreamLife.LConv _ _ 1); zl (ESStreamLife.LWrite _ _ 1 (length (hb2 ha)))].
Definition dataA : list ZEV :=
  [ZB (BQSend 0 rqD); ZB (BQRecv 0); zl (ESStreamLife.LData _ _ 1 (bs "h")); zl (ESStreamLife.LConv _ _ 1); zl (ESStreamLife.LWrite _ _ 1 1)].
Definition earlyA : list ZEV := [zr (ESStreamResp.REarly _ _ 0 0); zr (ESStreamResp.RDelE _ _ 0 0); ZW (ESStreamRoute.SFwdE _ _ _ 0 0)].

Definition evZE : list ZEV := map ZB bpre ++ headA ++ dataA ++ earlyA ++ [ZB (xl (FT (TCore (MEnd 0 1)))); ZSend].

(** ** Observations *)
Definition zsfw (Z : ZST) := ESStreamRoute.sfw _ _ _ _ _ (zw _ _ _ _ _ Z).
Definition zrtv (Z : ZST) : list (key * option (bytes * P2)) :=
  map (fun a => (fst a, option_map (fun t => let '(m, r, _) := t in (m, r)) (snd a))) (zrt _ _ _ _ _ Z).
Definition zsr (Z : ZST) := ESStreamRoute.sr _ _ _ _ _ (zw _ _ _ _ _ Z).
Definition qph2 (Z : ZST) (x : key) : option rph := option_map qph (qfind (bqs (zb _ _ _ _ _ Z)) x).
Definition dbody2 (Z : ZST) (x : key) : option bytes := option_map dbody (qfind (bqs (zb _ _ _ _ _ Z)) x).
Definition bcv2 (Z : ZST) b g := ESStreamLifeH2.bcv (ESStreamResp.r_l _ _ _ _ (zsr Z)) b g.
Definition qv2 (Z : ZST) i := ESStreamRespH2.qv (zsr Z) i.
Definition M413 : xmsg := mkXM [] [(H2Resp.status_name, ESStreamRespH2.s413)] [] [].
Definition M200 : xmsg := mkXM [] [(H2Resp.status_name, ESStreamRespH2.s200)] [] [].

Lemma zwit (o : option ZST) (e : bev nat) (Qp : ZST -> bstate nat hst nat -> blbl nat -> Prop) :
  match o with Some Z => match st2 (zb _ _ _ _ _ Z) e with Some (s', l) => Qp Z s' l | None => False end | None => False end ->
  exists Z s' l, o = Some Z /\ st2 (zb _ _ _ _ _ Z) e = Some (s', l) /\ Qp Z s' l.
Proof.
  destruct o as [Z|]; [|intros []]. destruct (st2 (zb _ _ _ _ _ Z) e) as [(s', l)|] eqn:Es; [|intros []].
  intros K. exists Z, s', l. split; [reflexivity|split; [exact Es|exact K]].
Qed.

(** ** Key requirement 1: an early response on real frames *)
Theorem zw_early : exists Z s' l, zrn2 Z0 evZE = Some Z /\ st2 (zb _ _ _ _ _ Z) (BX (XRecv 0)) = Some (s', l) /\
  bresp l = Some (k1, post, M413) /\
  zsfw Z = [(k1, (ESStreamRespH2.s413, []), true, true)] /\ zrtv Z = [(k1, Some (post, (ESStreamRespH2.s413, [])))] /\
  qph2 Z k1 = Some RBody /\ dbody2 Z k1 = Some (bs "h") /\ bcv2 Z 0 0 = [] /\
  qv2 Z 1 = Some (false, S (length (hb2 ha)), false, false, Some (0, 0)) /\
  ESStreamRoute.look key (ESStreamRoute.sm _ _ _ _ _ (zw _ _ _ _ _ Z)) 1 = Some k1.
Proof. apply zwit. vm_compute. repeat apply conj; reflexivity. Qed.

(** ** The instance's contracts *)
Lemma hvc2 fs h : ESStreamH2.hv pS fs = Some h -> hmeth pS fs = Some (H2Msg.q_method h).
Proof. intros E. unfold hmeth. change (req_head pS fs) with (ESStreamH2.hv pS fs). rewrite E. reflexivity. Qed.

Local Abbreviation srw := (ESStreamRoute.sr h2req h2req request P2 key).
Local Abbreviation smw := (ESStreamRoute.sm h2req h2req request P2 key).
Local Abbreviation sRw := (sR h2req h2req request P2).
Local Abbreviation EarlyW := (EarlySrc h2req h2req request P2).
Local Abbreviation FinalW := (FinalSrc h2req h2req request P2 (ESStreamLifeH2.fin2 pS) ESStreamLifeH2.Tf2 ESStreamLifeH2.Obs2 ESStreamRespH2.rf2).

(** ES336 on the run: the 413 delivered on stream 1 is the conversion,
    for POST, of the early response of front-end request 1, the only
    request of stream 1, whose head carries POST; that request has no
    back-end commit anywhere and was not validated. *)
Corollary zw_early_es336 : exists Z s' l j rq h, zrn2 Z0 evZE = Some Z /\ st2 (zb _ _ _ _ _ Z) (BX (XRecv 0)) = Some (s', l) /\
  bresp l = Some (k1, post, M413) /\
  ESStreamRoute.look key (smw (zw _ _ _ _ _ Z)) j = Some k1 /\ (forall j', ESStreamRoute.look key (smw (zw _ _ _ _ _ Z)) j' = Some k1 -> j' = j) /\
  sRw (zw _ _ _ _ _ Z) j = Some rq /\ ESStreamLife.l_h _ _ rq = Some h /\ H2Msg.q_method h = post /\ ESStreamLife.l_q _ _ rq = None /\
  cv_seq pS post [] (rof2 (ESStreamRespH2.s413, [])) = Some M413 /\ RespPreserved post [] (rof2 (ESStreamRespH2.s413, [])) M413 /\
  EarlyW (zw _ _ _ _ _ Z) j rq (ESStreamRespH2.s413, []).
Proof.
  destruct zw_early as (Z & s' & l & Rn & S2 & Br & Sf & Rt & _ & _ & _ & Qv & L1).
  destruct ESStreamLifeH2.contract2 as (Mo & Pc & _).
  destruct (@es336 nat hst nat 3 None hdec minfo_st 0 mdec pS bW hst henc None hsy hsy_init hsy_step h2req h2req request P2
              (ESStreamH2.hv pS) ESStreamH2.hd H2Msg.q_body (ESStreamLifeH2.fin2 pS) ESStreamLifeH2.Tf2 ESStreamLifeH2.Tp2
              (ESStreamLifeH2.iv2 pS) ESStreamLifeH2.lim2 ESStreamLifeH2.bp2 ESStreamLifeH2.Obs2 ESStreamRespH2.rf2 ESStreamRespH2.ef2
              Mo Pc (ESStreamLifeH2.fin2_ok pS) (ESStreamLifeH2.iv2_sound pS) (ESStreamLifeH2.lim2_ok pS) (ESStreamLifeH2.faith2 pS)
              ESStreamLifeH2.stab2 ESStreamRespH2.efc2 H2Msg.q_method hvc2 rof2 (fun _ => eq_refl)
              Z _ s' l k1 post M413 (zrn2_reach _ _ Rn) S2 Br) as (n & r & F & j & rq & h & En & _ & Lj & Uj & Ej & Eh & Hm & Sq & Pr & Es).
  (* the entry is the first and only one *)
  assert (n = 0 /\ r = (ESStreamRespH2.s413, [])) as (-> & ->).
  { assert (Hn : nth_error (zrtv Z) n = Some (k1, Some (post, r))) by (unfold zrtv; rewrite nth_error_map, En; reflexivity).
    rewrite Rt in Hn. destruct n as [|[|n]]; cbn [nth_error] in Hn; try discriminate Hn.
    injection Hn as <-. split; reflexivity. }
  pose proof (Uj 1 L1) as <-.
  exists Z, s', l, 1, rq, h. do 8 (split; [assumption|]).
  split.
  { unfold qv2, ESStreamRespH2.qv in Qv. unfold sRw, sR in Ej. unfold zsr in Qv. rewrite Ej in Qv. cbn in Qv.
    destruct (ESStreamLife.l_q _ _ rq); [discriminate Qv|reflexivity]. }
  split; [exact Sq|]. split; [exact Pr|]. apply Es. unfold zsfw in Sf. rewrite Sf. reflexivity.
Qed.

(** ** Two streams interleaved: an early answer and a normal answer *)
Definition k3 : key := (0, 1, 3).
Definition pre5 : list ZEV :=
  map ZB [xl (FT (TCore (MSubmit 7 70))); xl (FT (TCore (MOpen 0))); xl (FT (TCore (MStart 0 0)));
          xl (FT (TCore (MSubmit 8 80))); xl (FT (TCore (MStart 1 0)))].
(** Request 3 (GET, complete) goes to back-end connection 1 and is
    answered normally; request 1 (POST, one body byte) to connection 0,
    answered early.  The GET's answer is forwarded first. *)
Definition getB3 : list ZEV :=
  [ZB (BQSend 0 rqB); ZB (BQRecv 0); zs 3 k3; zl (ESStreamLife.LHead _ _ 3 fb); zl (ESStreamLife.LAssign _ _ 3 1);
   zl (ESStreamLife.LEnd _ _ 3 []); zl (ESStreamLife.LConv _ _ 3); zl (ESStreamLife.LWrite _ _ 3 (length (hb2 hbb)));
   zl (ESStreamLife.LFCommit _ _ 3); zl (ESStreamLife.LRead _ _ 1 0); zr (ESStreamResp.RGen _ _ 1 0); zr (ESStreamResp.RDel _ _ 1 0);
   ZW (ESStreamRoute.SFwd _ _ _ 1 0)].
Definition evZM : list ZEV :=
  pre5 ++ headA ++ getB3 ++ dataA ++ earlyA ++ [ZB (xl (FT (TCore (MEnd 0 3)))); ZB (xl (FT (TCore (MEnd 0 1)))); ZSend; ZSend].

Theorem zw_multi :
  (exists Z s' l, zrn2 Z0 evZM = Some Z /\ st2 (zb _ _ _ _ _ Z) (BX (XRecv 0)) = Some (s', l) /\
     bresp l = Some (k3, mget, M200) /\
     zsfw Z = [(k3, (ESStreamRespH2.s200, []), false, true); (k1, (ESStreamRespH2.s413, []), true, true)] /\
     zrtv Z = [(k3, Some (mget, (ESStreamRespH2.s200, []))); (k1, Some (post, (ESStreamRespH2.s413, [])))] /\
     qph2 Z k1 = Some RBody /\ qph2 Z k3 = Some RDone /\ bcv2 Z 0 0 = [] /\ length (bcv2 Z 1 0) = 1 /\
     ESStreamRoute.look key (ESStreamRoute.sm _ _ _ _ _ (zw _ _ _ _ _ Z)) 3 = Some k3) /\
  (exists Z s' l, zrn2 Z0 (evZM ++ [xr0]) = Some Z /\ st2 (zb _ _ _ _ _ Z) (BX (XRecv 0)) = Some (s', l) /\
     bresp l = Some (k1, post, M413)).
Proof. split; apply zwit; vm_compute; repeat apply conj; reflexivity. Qed.

(** ES335 on the run: the 200 delivered on stream 3 is the conversion,
    for GET, of the final response to front-end request 3, which the
    front end validated and the back end committed. *)
Corollary zw_multi_es335 : exists Z s' l rq h, zrn2 Z0 evZM = Some Z /\ st2 (zb _ _ _ _ _ Z) (BX (XRecv 0)) = Some (s', l) /\
  bresp l = Some (k3, mget, M200) /\ sRw (zw _ _ _ _ _ Z) 3 = Some rq /\ ESStreamLife.l_h _ _ rq = Some h /\ H2Msg.q_method h = mget /\
  cv_seq pS mget [] (rof2 (ESStreamRespH2.s200, [])) = Some M200 /\ RespPreserved mget [] (rof2 (ESStreamRespH2.s200, [])) M200 /\
  FinalW (zw _ _ _ _ _ Z) 3 rq h (ESStreamRespH2.s200, []).
Proof.
  destruct zw_multi as ((Z & s' & l & Rn & S2 & Br & Sf & Rt & _ & _ & _ & _ & L3) & _).
  destruct ESStreamLifeH2.contract2 as (Mo & Pc & _).
  destruct (@es335 nat hst nat 3 None hdec minfo_st 0 mdec pS bW hst henc None hsy hsy_init hsy_step h2req h2req request P2
              (ESStreamH2.hv pS) ESStreamH2.hd H2Msg.q_body (ESStreamLifeH2.fin2 pS) ESStreamLifeH2.Tf2 ESStreamLifeH2.Tp2
              (ESStreamLifeH2.iv2 pS) ESStreamLifeH2.lim2 ESStreamLifeH2.bp2 ESStreamLifeH2.Obs2 ESStreamRespH2.rf2 ESStreamRespH2.ef2
              Mo Pc (ESStreamLifeH2.fin2_ok pS) (ESStreamLifeH2.iv2_sound pS) (ESStreamLifeH2.lim2_ok pS) (ESStreamLifeH2.faith2 pS)
              ESStreamLifeH2.stab2 ESStreamRespH2.efc2 H2Msg.q_method hvc2 rof2 (fun _ => eq_refl)
              Z _ s' l k3 mget M200 (zrn2_reach _ _ Rn) S2 Br) as (n & r & F & j & rq & h & En & _ & Lj & Ej & Eh & Hm & Sq & Pr & Fs).
  assert (n = 0 /\ r = (ESStreamRespH2.s200, [])) as (-> & ->).
  { assert (Hn : nth_error (zrtv Z) n = Some (k3, Some (mget, r))) by (unfold zrtv; rewrite nth_error_map, En; reflexivity).
    rewrite Rt in Hn. destruct n as [|[|n]]; cbn [nth_error] in Hn; try discriminate Hn.
    - injection Hn as <-. split; reflexivity.
    - destruct n; discriminate Hn. }
  assert (j = 3) as ->.
  { destruct (@zinv_reach nat hst nat 3 None hdec minfo_st 0 mdec pS bW hst henc None hsy hsy_init hsy_step h2req h2req request P2
                (ESStreamH2.hv pS) ESStreamH2.hd H2Msg.q_body (ESStreamLifeH2.fin2 pS) ESStreamLifeH2.Tf2 ESStreamLifeH2.Tp2
                (ESStreamLifeH2.iv2 pS) ESStreamLifeH2.lim2 ESStreamLifeH2.bp2 ESStreamLifeH2.Obs2 ESStreamRespH2.rf2 ESStreamRespH2.ef2
                Mo Pc (ESStreamLifeH2.fin2_ok pS) (ESStreamLifeH2.iv2_sound pS) (ESStreamLifeH2.lim2_ok pS) (ESStreamLifeH2.faith2 pS)
                ESStreamLifeH2.stab2 ESStreamRespH2.efc2 H2Msg.q_method hvc2 rof2 Z (zrn2_reach _ _ Rn)) as ((_ & Nf & Ns & _) & _).
    exact (ESStreamRoute.nodup_snd_inj key _ j 3 k3 Nf Ns (ESStreamRoute.look_in _ _ _ _ Lj) (ESStreamRoute.look_in _ _ _ _ L3)). }
  exists Z, s', l, rq, h. do 8 (split; [assumption|]). apply Fs. unfold zsfw in Sf. rewrite Sf. reflexivity.
Qed.

(** ** Stream reset after the early response was forwarded *)
Definition evZA : list ZEV :=
  map ZB bpre ++ headA ++ dataA ++ earlyA ++ [ZB (xl (FT (TRstRemote 0 1 false))); zl (ESStreamLife.LAbort _ _ 1); ZSend].

(** The client resets stream 1; the front end aborts request 1; the early
    response forwarded to stream 1 is dropped, and by ES338 nothing is
    ever sent to stream 1 again, whatever the execution does next. *)
Theorem zw_abort : exists Z, zrn2 Z0 evZA = Some Z /\
  zsfw Z = [(k1, (ESStreamRespH2.s413, []), true, true)] /\ zrtv Z = [(k1, None)] /\
  ESXRoute.elig (zb _ _ _ _ _ Z) k1 = false /\ qv2 Z 1 = Some (false, S (length (hb2 ha)), false, true, Some (0, 0)) /\
  forall es Z', zrn2 Z es = Some Z' -> exists l, zrt _ _ _ _ _ Z' = zrt _ _ _ _ _ Z ++ l /\ forall o, In (k1, o) l -> o = None.
Proof.
  assert (W : exists Z, zrn2 Z0 evZA = Some Z /\
    zsfw Z = [(k1, (ESStreamRespH2.s413, []), true, true)] /\ zrtv Z = [(k1, None)] /\
    ESXRoute.elig (zb _ _ _ _ _ Z) k1 = false /\ qv2 Z 1 = Some (false, S (length (hb2 ha)), false, true, Some (0, 0)) /\
    option_map (ESStreamLife.l_ab _ _) (sRw (zw _ _ _ _ _ Z) 1) = Some true /\
    ESStreamRoute.look key (ESStreamRoute.sm _ _ _ _ _ (zw _ _ _ _ _ Z)) 1 = Some k1).
  { destruct (zrn2 Z0 evZA) as [Z|] eqn:R; [|vm_compute in R; discriminate R].
    exists Z. split; [reflexivity|]. vm_compute in R. injection R as <-. vm_compute. repeat apply conj; reflexivity. }
  destruct W as (Z & Rn & Sf & Rt & El & Qv & Ab & L1). exists Z. do 5 (split; [assumption|]).
  intros es Z' Rn'. destruct (sRw (zw _ _ _ _ _ Z) 1) as [r|] eqn:Er; [|discriminate Ab]. injection Ab as Ab.
  destruct ESStreamLifeH2.contract2 as (Mo & Pc & _).
  exact (@es338_abort nat hst nat 3 None hdec minfo_st 0 mdec pS bW hst henc None hsy hsy_init hsy_step h2req h2req request P2
           (ESStreamH2.hv pS) ESStreamH2.hd H2Msg.q_body (ESStreamLifeH2.fin2 pS) ESStreamLifeH2.Tf2 ESStreamLifeH2.Tp2
           (ESStreamLifeH2.iv2 pS) ESStreamLifeH2.lim2 ESStreamLifeH2.bp2 ESStreamLifeH2.Obs2 ESStreamRespH2.rf2 ESStreamRespH2.ef2
           Mo Pc (ESStreamLifeH2.fin2_ok pS) (ESStreamLifeH2.iv2_sound pS) (ESStreamLifeH2.lim2_ok pS) (ESStreamLifeH2.faith2 pS)
           ESStreamLifeH2.stab2 ESStreamRespH2.efc2 H2Msg.q_method hvc2 rof2
           Z es Z' 1 r k1 (@zinv_reach nat hst nat 3 None hdec minfo_st 0 mdec pS bW hst henc None hsy hsy_init hsy_step h2req h2req request P2
                (ESStreamH2.hv pS) ESStreamH2.hd H2Msg.q_body (ESStreamLifeH2.fin2 pS) ESStreamLifeH2.Tf2 ESStreamLifeH2.Tp2
                (ESStreamLifeH2.iv2 pS) ESStreamLifeH2.lim2 ESStreamLifeH2.bp2 ESStreamLifeH2.Obs2 ESStreamRespH2.rf2 ESStreamRespH2.ef2
                Mo Pc (ESStreamLifeH2.fin2_ok pS) (ESStreamLifeH2.iv2_sound pS) (ESStreamLifeH2.lim2_ok pS) (ESStreamLifeH2.faith2 pS)
                ESStreamLifeH2.stab2 ESStreamRespH2.efc2 H2Msg.q_method hvc2 rof2 Z (zrn2_reach _ _ Rn)) Rn' Er Ab L1).
Qed.

(** ** The guards are not vacuous *)
Definition rqB' := mkXF 3 (XHead (ser fb) true false None).
Theorem zw_guards :
  (** a head the HTTP/2 stream has not received *)
  zrn2 Z0 (map ZB bpre ++ [zs 1 k1; zl (ESStreamLife.LHead _ _ 1 fa)]) = None /\
  (** more body than the stream received *)
  zrn2 Z0 (map ZB bpre ++ headA ++ [ZB (BQSend 0 rqD); ZB (BQRecv 0); zl (ESStreamLife.LData _ _ 1 (bs "hi"))]) = None /\
  (** validation while the stream's request is still open (GET without END_STREAM) *)
  zrn2 Z0 (pre5 ++ [ZB (BQSend 0 rqB'); ZB (BQRecv 0); zs 3 k3; zl (ESStreamLife.LHead _ _ 3 fb); zl (ESStreamLife.LEnd _ _ 3 [])]) = None /\
  (** abort while the stream can still take a response *)
  zrn2 Z0 (map ZB bpre ++ headA ++ [zl (ESStreamLife.LAbort _ _ 1)]) = None /\
  (** the same prefixes without the refused event run *)
  (exists Z, zrn2 Z0 (pre5 ++ [ZB (BQSend 0 rqB'); ZB (BQRecv 0); zs 3 k3; zl (ESStreamLife.LHead _ _ 3 fb)]) = Some Z) /\
  (exists Z, zrn2 Z0 (map ZB bpre ++ headA ++ [ZB (BQSend 0 rqD); ZB (BQRecv 0)]) = Some Z).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [eexists; vm_compute; reflexivity|eexists; vm_compute; reflexivity].
Qed.
