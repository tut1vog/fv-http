(** * ES309 (file ESXRouteWitness): routing back-end responses to HTTP/2 streams

    [ESXWitness]'s joint run (stream 1 POST and stream 3 GET on one HTTP/2
    connection; the GET completes first and becomes submission 0; the
    POST is dispatched first, to back-end slot 0, the GET to slot 1),
    with the client resetting stream 1 after its request was delivered.
    Both back ends answer; the front end of the back-end side reads slot 1
    first.

    [xr_run]: the responses are handed out in the order slot 1, slot 0
    (not dispatch order); the proxy routes the first to stream (0, 1, 3)
    and delivers it, routes the second to stream (0, 1, 1) and drops it,
    because that stream was reset: ownership and delivery differ.
    Model witness only. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RSer Ambiguity ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst SDMsg
  ESRetry ESPool ESRes INVCore INVOblig ESUnify ESResp ESGen ESBytes ESBytesRFC ESTerm ESLife ESTermRFC ESJoint.
From FvHttp Require H2Frame H2Msg.
From FvHttp Require Import INVJoint ESMux INVMux ESMuxTerm INVMuxTerm ESFlow INVFlow ESFrame INVFrame ESFrameMain
  ESMsg ESMsgFrame INVMsg ESMsgMain ESMsgWitness ESReq ESBi INVBi ESBiMain ESBiWitness.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree ESXJoint INVX ESXMain ESXHttp Pair ChainTrace ESXWitness ESXRoute.
Import ListNotations.

Local Abbreviation Q3 := (bytes * bytes * bytes)%type.
Local Abbreviation HB := (ESBytes.bstate byte qwrite Q3 request response byte bytes).
Local Abbreviation HE := (ESBytes.bev qwrite request response).
Local Abbreviation BSt := (BStep byte qwrite Q3 request qw_bytes qw_ok (spec_view_mr strict) fw response rfin byte bytes
                             ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt)).
Local Abbreviation XR := (XReach 3 0 mdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
                            response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt)).
Local Abbreviation XRRw := (XRR 3 0 mdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
                            response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt)).

(** The client resets stream 1 after both requests were delivered. *)
Definition evx2 : list (bev nat) := evx ++ [xl (FT (TRstRemote 0 1 false))].

Lemma evx2_info : option_map (fun x => (dels (snd x), elig (fst x) k1, elig (fst x) k3, sstat2 (fst x) k1)) (brn evx2) =
  Some ([(k3, qg); (k1, qp)], false, true, Some SRst).
Proof. vm_compute. reflexivity. Qed.

Definition r200 : response :=
  mkResponse (1, 1) 200 (bytes_of_nats [79; 75])
    [(bytes_of_nats [67;111;110;116;101;110;116;45;76;101;110;103;116;104], bytes_of_nats [50])] (bytes_of_nats [104; 105]) [].
Lemma ok_g : rwok (lctxx hv true prt (tq qg)) r200. Proof. split; vm_compute; reflexivity. Qed.
Lemma ok_p : rwok (lctxx hv true prt (tq qp)) r200. Proof. split; vm_compute; reflexivity. Qed.

Ltac genk kk mm xx ok := eapply BSGen with (m := mm); [eapply FGen with (k := kk) (x := xx) (m := mm); try reflexivity; eapply VResp; reflexivity
                      |reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact ok].
Ltac readk kk := eapply BSRead with (k := kk); [reflexivity|reflexivity|cbn; first [left; reflexivity|right; left; reflexivity|right; right; left; reflexivity]|reflexivity|reflexivity|rdc
                |eapply FRead; eapply VRead with (k := kk); reflexivity].

Local Abbreviation vdlx := (fun J : @ESXJoint.xst nat nat nat byte qwrite Q3 response byte bytes =>
  v_dl _ _ _ _ _ (f_v _ _ _ _ _ (b_f _ _ _ _ _ _ _ (ESXJoint.xh1 _ _ _ _ _ _ J)))).

Theorem xr_run_h1 : exists J : @ESXJoint.xst nat nat nat byte qwrite Q3 response byte bytes, XR J /\
  ESXJoint.xmap _ _ _ _ _ _ J = [(k3, qg); (k1, qp)] /\
  elig (ESXJoint.xh2 _ _ _ _ _ _ J) k1 = false /\ elig (ESXJoint.xh2 _ _ _ _ _ _ J) k3 = true /\
  sstat2 (ESXJoint.xh2 _ _ _ _ _ _ J) k1 = Some SRst /\
  jdisp _ _ _ _ _ _ _ (ESXJoint.xh1 _ _ _ _ _ _ J) = [(1, tq qp); (0, tq qg)] /\
  map (fun d => (d_cl _ d, d_k _ d, d_fin _ d)) (vdlx J) = [(0, 1, true); (1, 0, true)].
Proof.
  assert (H0 : XR (XS _ _ _ _ _ _ b0 (binit byte qwrite Q3 request 2 response byte bytes) [])) by (apply RInit; split; [exact b0_init|split; reflexivity]).
  pose proof evx2_info as Ei. destruct (brn evx2) as [(s', ls)|] eqn:Rn; [|discriminate Ei].
  unfold option_map in Ei. injection Ei as Ed E1 E3 Ss.
  pose proof (x_lift2 3 0 mdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
                response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) _ _ _ evx2 s' ls H0 Rn) as H1.
  cbn [fst snd] in Ed, E1, E3, Ss. rewrite Ed in H1. cbn [app length] in H1. fold bstart in H1.
  assert (H : Reach HB HE (fun b1 => b1 = bstart) (fun b1 e b2 => BSt b1 e b2 /\ NoSub qwrite response e) bstart)
    by (apply RInit; reflexivity).
  unfold bstart in H. cbn in H.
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
  eexists. split; [exact (x_lift1 3 0 mdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
                response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) _ _ _ _ H1 H)|].
  cbn [ESXJoint.xh2 ESXJoint.xmap]. split; [reflexivity|]. split; [exact E1|]. split; [exact E3|]. split; [exact Ss|].
  split; vm_compute; reflexivity.
  all: intros g' r' Hg Hn; destruct g'; [cbn in Hn; discriminate Hn|lia].
Qed.

Local Abbreviation XSw := (@XRS nat nat nat byte qwrite Q3 response byte bytes).
Local Abbreviation xrtw := (@xrt nat nat nat byte qwrite Q3 response byte bytes).

(** ES309: two forwarding steps after [xr_run_h1].  The first response
    handed out (submission 0, the GET) is routed to stream (0,1,3), which
    is still open: eligible.  The second (submission 1, the POST) is routed
    to stream (0,1,1), which the client reset: owned, but not eligible, so
    not delivered.  The joint state is the same in both steps. *)
Theorem xr_run : exists J, XRRw (XSw J [(k3, true); (k1, false)]) /\
  ESXJoint.xmap _ _ _ _ _ _ J = [(k3, qg); (k1, qp)] /\
  sstat2 (ESXJoint.xh2 _ _ _ _ _ _ J) k1 = Some SRst /\
  map (fun d => (d_cl _ d, d_k _ d, d_fin _ d)) (vdlx J) = [(0, 1, true); (1, 0, true)].
Proof.
  destruct xr_run_h1 as (J & XJ & Mp & El1 & El3 & Ss & _ & Vd).
  exists J. split; [|split; [exact Mp|split; [exact Ss|exact Vd]]].
  destruct (vdlx J) as [|d1 [|d2 [|? ?]]] eqn:Vl; try discriminate Vd.
  cbn in Vd. injection Vd as V1 V1k V1f V2 V2k V2f.
  pose proof (xr_lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ XJ) as R0.
  assert (R1 : XRRw (XSw J ([] ++ [(k3, elig (ESXJoint.xh2 _ _ _ _ _ _ J) k3)]))).
  { eapply RNext; [exact R0|]. eapply XRSF with (d := d1).
    - cbn [length]. transitivity (nth_error [d1; d2] 0); [f_equal; exact Vl|reflexivity].
    - unfold route. rewrite V1, Mp. reflexivity. }
  rewrite El3 in R1. cbn [app] in R1.
  assert (R2 : XRRw (XSw J ([(k3, true)] ++ [(k1, elig (ESXJoint.xh2 _ _ _ _ _ _ J) k1)]))).
  { eapply RNext; [exact R1|]. eapply XRSF with (d := d2).
    - cbn [length]. transitivity (nth_error [d1; d2] 1); [f_equal; exact Vl|reflexivity].
    - unfold route. rewrite V2, Mp. reflexivity. }
  rewrite El1 in R2. exact R2.
Qed.
