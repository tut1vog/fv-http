(** * ES319 (file ESXRespWitness): converted responses, sent and delivered

    Model witnesses only.

    - Conversion ([cv_seq]) on [DowngradeAgree.ex_up_resp] (a 200 with a
      stale Content-Length, [Connection: keep-alive, x-hop], [X-Hop] and
      [Server]): only [:status] and [server] remain, the body is intact
      ([cvx_normal]); with an interim 100 before it, the 100 becomes an
      interim field block ([cvx_info]); answering HEAD, the body is not
      sent; a 204 sends none; a 101 and a 2xx to CONNECT have no
      translation ([cvx_nobody], [cvx_none]).
    - [cvx_frames]: the canonical frames of the 100 + 200 answer, decoded
      by the toy codec, reassemble to exactly the converted message.
    - [h2_send]: on the joint run of [ESXRouteWitness] (stream 1 POST,
      stream 3 GET, stream 1 reset), the converted 100 + 200 sent on
      stream 3 with ES240's send step is accepted by the client, validated
      for GET, equal to the converted message; nothing can be sent on the
      reset stream 1.
    - [yr_run]: the whole forwarding model: both back ends answer 200; the
      GET's response is converted, framed, sent on stream 3 and received;
      the POST's is dropped because stream 1 was reset; the client's
      validated delivery satisfies [DelivOK] ([yr_deliv]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RSer Ambiguity ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst SDMsg
  ESRetry ESPool ESRes INVCore INVOblig ESUnify ESResp ESGen ESBytes ESBytesRFC ESTerm ESLife ESTermRFC ESJoint.
From FvHttp Require H2Frame H2Msg.
From FvHttp Require Import INVJoint ESMux INVMux ESMuxTerm INVMuxTerm ESFlow INVFlow ESFrame INVFrame ESFrameMain
  ESMsg ESMsgFrame INVMsg ESMsgMain ESMsgWitness ESReq ESBi INVBi ESBiMain ESBiWitness.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree ESXJoint INVX ESXMain ESXHttp Pair ChainTrace ESXWitness ESXRoute ESRespConv ESXResp ESXRouteWitness.
Import ListNotations.

Local Abbreviation Q3 := (bytes * bytes * bytes)%type.

Definition menc (d : nat) (fs : list field) : nat * bytes := (S d, ser fs).
Definition s204 : response := mkResponse (1, 1) 204 [] [] [] [].
Definition s101 : response := mkResponse (1, 1) 101 [] [] [] [].
Definition c100 : response := mkResponse (1, 1) 100 [] [] [] [].
Definition stv (c : bytes) : list field := [(status_name, c)].
Definition b200 : bytes := [Byte.x32; Byte.x30; Byte.x30].
Definition server_f : field := ([Byte.x73; Byte.x65; Byte.x72; Byte.x76; Byte.x65; Byte.x72], [Byte.x61]).
Definition body5 : bytes := [Byte.x41; Byte.x42; Byte.x43; Byte.x44; Byte.x45].
Definition connect_m : bytes := H2Resp.connect_m.

(** ** Conversion *)
Theorem cvx_normal : cv_seq mprof mget [] ex_up_resp = Some (mkXM [] [(status_name, b200); server_f] body5 []).
Proof. vm_compute. reflexivity. Qed.

Theorem cvx_info : cv_seq mprof mget [c100] ex_up_resp =
  Some (mkXM [stv [Byte.x31; Byte.x30; Byte.x30]] [(status_name, b200); server_f] body5 []).
Proof. vm_compute. reflexivity. Qed.

Theorem cvx_nobody :
  option_map mbody (cv_seq mprof H2Resp.head_method [] ex_up_resp) = Some [] /\
  cv_seq mprof mget [] s204 = Some (mkXM [] (stv [Byte.x32; Byte.x30; Byte.x34]) [] []).
Proof. split; vm_compute; reflexivity. Qed.

Theorem cvx_none : cv_seq mprof mget [] s101 = None /\ cv_seq mprof connect_m [] ex_up_resp = None /\
  cv_info mprof s101 = None.
Proof. repeat split; vm_compute; reflexivity. Qed.

Definition xinfo : xmsg := mkXM [stv [Byte.x31; Byte.x30; Byte.x30]] [(status_name, b200); server_f] body5 [].
Definition Finfo (sid : nat) : list xframe := snd (canon menc sid 0 xinfo).

Theorem cvx_frames : reasm mdec minfo_st 0 (Finfo 3) = Some (2, (RDone, xinfo)) /\ sfold SP0 (Finfo 3) = Some SPEnd /\
  RespPreserved mget [c100] ex_up_resp xinfo /\ RespValid mprof mget xinfo.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [exact (cv_preserved mprof mget [c100] ex_up_resp xinfo cvx_info)|exact (cv_valid mprof mget [c100] ex_up_resp xinfo cvx_info)].
Qed.

(** ** On ES240: send the converted answer, the client accepts it *)
Definition mend3 : bev nat := xl (FT (TCore (MEnd 0 3))).
Definition evx3 : list (bev nat) := evx2 ++ [mend3].

Theorem h2_send :
  option_map (fun x => bresps (snd x)) (brn (evx3 ++ map (fun f => BX (XSend 0 f)) (Finfo 3) ++ [BX (XRecv 0); BX (XRecv 0); BX (XRecv 0)]))
    = Some [(k3, mget, xinfo)] /\
  brn (evx2 ++ [xl (FT (TCore (MEnd 0 1)))] ++ map (fun f => BX (XSend 0 f)) (Finfo 1)) = None /\
  brn (evx2 ++ map (fun f => BX (XSend 0 f)) (Finfo 3)) = None.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ** In the whole model: forward, convert, send, drop, deliver *)
Local Abbreviation HB := (ESBytes.bstate byte qwrite Q3 request response byte bytes).
Local Abbreviation HE := (ESBytes.bev qwrite request response).
Local Abbreviation BSt := (BStep byte qwrite Q3 request qw_bytes qw_ok (spec_view_mr strict) fw response rfin byte bytes
                             ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt)).
Local Abbreviation YRw := (YR 3 0 mdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
                            response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) (fun r => r) nat menc 0).
Local Abbreviation DOK := (DelivOK mprof byte qwrite Q3 response byte bytes (fun r => r) nat menc).
Local Abbreviation YSw := (@YRS nat nat nat byte qwrite Q3 response byte bytes nat).
Local Abbreviation brw := (brun 3 0 mdec minfo_st 0 mdec mprof bW).
Local Abbreviation stw := (bstep 3 0 mdec minfo_st 0 mdec mprof bW).
Local Abbreviation vdlx := (fun J : @ESXJoint.xst nat nat nat byte qwrite Q3 response byte bytes =>
  v_dl _ _ _ _ _ (f_v _ _ _ _ _ (b_f _ _ _ _ _ _ _ (ESXJoint.xh1 _ _ _ _ _ _ J)))).

Lemma brun_app (s : bstate nat nat nat) e1 e2 : brw s (e1 ++ e2) =
  match brw s e1 with
  | Some (s1, l1) => match brw s1 e2 with Some (s2, l2) => Some (s2, l1 ++ l2) | None => None end
  | None => None end.
Proof.
  revert s. induction e1 as [|e e1 IH]; intros s; cbn -[bstep].
  - destruct (brw s e2) as [(?, ?)|]; reflexivity.
  - destruct (stw s e) as [(s1, l)|]; [|reflexivity]. rewrite IH.
    destruct (brw s1 e1) as [(s2, l2)|]; [|reflexivity]. destruct (brw s2 e2) as [(?, ?)|]; reflexivity.
Qed.

(** The 200 of [ESXRouteWitness], converted for the GET: [:status] and the body. *)
Definition m200 : xmsg := mkXM [] [(status_name, b200)] (bytes_of_nats [104; 105]) [].
Definition F200 : list xframe := snd (canon menc 3 0 m200).
Definition sF : list (bev nat) := map (fun f => BX (XSend 0 f)) F200.
Definition rcv2 : list (bev nat) := [BX (XRecv 0)].

Lemma cvx_200 : cv_final mprof mget r200 = Some m200 /\
  pframes mprof nat menc 3 0 (H2Msg.q_method qg) true r200 = Some (fst (canon menc 3 0 m200), F200).
Proof. split; vm_compute; reflexivity. Qed.

Lemma evx3_info : option_map (fun x => (ESXJoint.dels (snd x), elig (fst x) k3, gen_ok (fst x) k3)) (brn evx3) =
  Some ([(k3, qg); (k1, qp)], true, true) /\ forallb (fun e => negb (is_send2 e)) evx3 = true.
Proof. split; vm_compute; reflexivity. Qed.

Lemma send_info : option_map (fun x => elig (fst x) k1) (brn (evx3 ++ sF)) = Some false /\
  option_map (fun x => option_map (fun y => bresp (snd y)) (stw (fst x) (BX (XRecv 0)))) (brn ((evx3 ++ sF) ++ rcv2))
    = Some (Some (Some (k3, mget, m200))) /\ forallb (fun e => negb (is_send2 e)) rcv2 = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Local Abbreviation M2 := [(k3, qg); (k1, qp)].
Local Abbreviation XSw := (ESXJoint.XS byte qwrite Q3 response byte bytes).

(** The HTTP/1.1 side of [ESXRouteWitness]: both back ends answer 200,
    read back slot 1 first. *)
Lemma yr_h1 (s3 : bstate nat nat nat) : YRw (YSw (XSw s3 bstart M2) [] (fun _ _ => 0) []) ->
  exists b, YRw (YSw (XSw s3 b M2) [] (fun _ _ => 0) []) /\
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
  eexists. split; [exact (y_lift1 3 0 mdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
                response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) (fun r => r) nat menc 0
                _ _ _ _ _ _ _ H1 H)|].
  vm_compute; reflexivity.
  all: intros g' r' Hg Hn; destruct g'; [cbn in Hn; discriminate Hn|lia].
Qed.

(** ES318 steps: the GET's 200 converted and sent on stream 3; the POST's
    dropped (stream 1 reset). *)
Lemma yr_fwd (s3 s4 : bstate nat nat nat) l4 b : YRw (YSw (XSw s3 b M2) [] (fun _ _ => 0) []) ->
  map (fun d => (d_cl _ d, d_fin _ d, d_rsp _ d)) (vdlx (XSw s3 b M2)) = [(0, true, r200); (1, true, r200)] ->
  elig s3 k3 = true -> gen_ok s3 k3 = true -> brw s3 sF = Some (s4, l4) -> elig s4 k1 = false ->
  YRw (YSw (XSw s4 b M2) [(k3, Some F200); (k1, None)] (updf nat (fun _ _ => 0) 0 1 (fst (canon menc 3 0 m200))) (map (fun f => (k3, f)) F200)).
Proof.
  intros H2 Vd E3 G3 R4 E1.
  destruct (vdlx (XSw s3 b M2)) as [|d1 [|d2 [|? ?]]] eqn:Vl; try discriminate Vd.
  cbn in Vd. injection Vd as V1 V1f V1r V2 V2f V2r.
  assert (H3 : YRw (YSw (XSw s4 b M2) ([] ++ [(k3, Some F200)])
                     (updf nat (fun _ _ => 0) 0 1 (fst (canon menc 3 0 m200))) ([] ++ map (fun f => (k3, f)) F200))).
  { eapply RNext; [exact H2|]. eapply YSSend with (d := d1) (q := qg) (s' := s4) (ls := l4).
    - cbn [length]. transitivity (nth_error [d1; d2] 0); [f_equal; exact Vl|reflexivity].
    - rewrite V1. reflexivity.
    - exact E3.
    - exact G3.
    - rewrite V1f, V1r. exact (proj2 cvx_200).
    - cbn [ESXJoint.xh2]. unfold sends. change (kslot k3) with 0. fold sF. exact R4. }
  cbn [app] in H3.
  change [(k3, Some F200); (k1, None)] with ([(k3, Some F200)] ++ [(k1, @None (list xframe))]).
  eapply RNext; [exact H3|]. eapply YSDrop with (d := d2).
  - cbn [length]. transitivity (nth_error [d1; d2] 1); [f_equal; exact Vl|reflexivity].
  - unfold route. cbn [ESXJoint.xmap]. rewrite V2. reflexivity.
  - exact E1.
Qed.

Lemma brn_eq es : brn es = brw b0 es. Proof. reflexivity. Qed.

Lemma yr_states : exists s3 l3 s4 l4 s5 l5 s6 l6, brw b0 evx3 = Some (s3, l3) /\ ESXJoint.dels l3 = M2 /\
  elig s3 k3 = true /\ gen_ok s3 k3 = true /\ brw s3 sF = Some (s4, l4) /\ elig s4 k1 = false /\
  brw s4 rcv2 = Some (s5, l5) /\ stw s5 (BX (XRecv 0)) = Some (s6, l6) /\ bresp l6 = Some (k3, mget, m200).
Proof.
  destruct evx3_info as (Ei & _). destruct send_info as (Si & Di & _).
  rewrite brn_eq in Ei, Si, Di. rewrite (brun_app _ evx3 sF) in Si. rewrite (brun_app _ (evx3 ++ sF) rcv2), (brun_app _ evx3 sF) in Di.
  destruct (brw b0 evx3) as [(s3, l3)|] eqn:R3; [|discriminate Ei]. cbn [option_map fst snd] in Ei. injection Ei as Ed E3 G3.
  destruct (brw s3 sF) as [(s4, l4)|] eqn:R4; [|discriminate Si]. cbn [option_map fst] in Si. injection Si as E1.
  destruct (brw s4 rcv2) as [(s5, l5)|] eqn:R5; [|discriminate Di]. cbn [option_map fst] in Di.
  destruct (stw s5 (BX (XRecv 0))) as [(s6, l6)|] eqn:R6; [|discriminate Di]. cbn [option_map snd] in Di. injection Di as Br.
  exists s3, l3, s4, l4, s5, l5, s6, l6. exact (conj eq_refl (conj Ed (conj E3 (conj G3 (conj R4 (conj E1 (conj R5 (conj R6 Br)))))))).
Qed.

Theorem yr_run : exists Y, YRw Y /\ map fst (yrt _ _ _ _ _ _ _ Y) = [k3; k1] /\
  map snd (yrt _ _ _ _ _ _ _ Y) = [Some F200; None] /\
  exists e2 s' (l : blbl nat), stw (ESXJoint.xh2 _ _ _ _ _ _ (yj _ _ _ _ _ _ _ Y)) e2 = Some (s', l) /\ bresp l = Some (k3, mget, m200).
Proof.
  destruct yr_states as (s3 & l3 & s4 & l4 & s5 & l5 & s6 & l6 & R3 & Ed & E3 & G3 & R4 & E1 & R5 & R6 & Br).
  assert (H0 : YRw (YSw (XSw b0 (binit byte qwrite Q3 request 2 response byte bytes) []) [] (fun _ _ => 0) [])).
  { apply RInit. split; [split; [exact b0_init|split; reflexivity]|split; [reflexivity|split; reflexivity]]. }
  pose proof (y_lift2 3 0 mdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
                response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) (fun r => r) nat menc 0
                _ _ _ _ _ _ evx3 s3 l3 H0 R3 (proj2 evx3_info)) as H1.
  rewrite Ed in H1. cbn [app length] in H1. fold bstart in H1.
  destruct (yr_h1 s3 H1) as (b & H2 & Vd).
  pose proof (yr_fwd s3 s4 l4 b H2 Vd E3 G3 R4 E1) as H4.
  pose proof (y_lift2 3 0 mdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
                response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) (fun r => r) nat menc 0
                _ _ _ _ _ _ rcv2 s5 l5 H4 R5 (proj2 (proj2 send_info))) as H5.
  eexists. split; [exact H5|]. split; [reflexivity|]. split; [reflexivity|].
  exists (BX (XRecv 0)), s6, l6. split; [exact R6|exact Br].
Qed.

(** ES319: the client's validated delivery in [yr_run] satisfies [DelivOK]
    by [deliv_source]; with ES320 for the whole state. *)
Theorem yr_deliv : exists Y, YRw Y /\ map fst (yrt _ _ _ _ _ _ _ Y) = [k3; k1] /\
  map snd (yrt _ _ _ _ _ _ _ Y) = [Some F200; None] /\ DOK Y k3 mget m200 /\
  @Concl320 nat nat nat 3 0 mdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
    response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) (fun r => r) nat menc Y.
Proof.
  destruct yr_run as (Y & Hy & Ef & Es & e2 & s' & l & S2 & Br).
  exists Y. split; [exact Hy|]. split; [exact Ef|]. split; [exact Es|]. split.
  - exact (deliv_source 3 0 mdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
             response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) (fun r => r) nat menc 0 Y e2 s' l k3 mget m200 Hy S2 Br).
  - exact (es320 3 0 mdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
             response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) (fun r => r) nat menc 0 Y Hy).
Qed.
