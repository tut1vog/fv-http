(** * ES249 (file ESXWitness): a joint run across HTTP/2 and HTTP/1.1

    The HTTP/2 side is [ESBiWitness]'s setup (one connection, the toy
    codec [mdec], profile [mprof]); the HTTP/1.1 side is ES180's full
    HTTP instance with two back-end slots; the proxy translates with
    [H2Trans.t_base] and forwards with nginx's [fwd_of] (host [a]).

    [xw_run]: stream 1 (POST, submission 0) is opened before stream 3
    (GET, submission 1), but stream 3's request completes first: the
    proxy's record lists stream 3 first (HTTP/1.1 submission 0), then
    stream 1 (submission 1).  The proxy dispatches submission 1 first, to
    back-end slot 0, and submission 0 second, to slot 1: HTTP/2 open
    order, HTTP/2 completion order and dispatch order all differ, and the
    two requests go to different back-end connections.  Each back end
    commits the request written to it: slot 0 commits POST with body
    "hi", slot 1 commits GET.
    [xw_chain]: through [ESXHttp.hx_es250], dispatch 0 (slot 0) comes
    from stream (0, 1, 1) and its method is that stream's
    [RequestMethod]; dispatch 1 (slot 1) from stream (0, 1, 3).
    Model witness only. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RSer Ambiguity ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst SDMsg
  ESRetry ESPool ESRes INVCore INVOblig ESUnify ESResp ESGen ESBytes ESBytesRFC ESTerm ESLife ESTermRFC ESJoint.
From FvHttp Require H2Frame H2Msg.
From FvHttp Require Import INVJoint ESMux INVMux ESMuxTerm INVMuxTerm ESFlow INVFlow ESFrame INVFrame ESFrameMain
  ESMsg ESMsgFrame INVMsg ESMsgMain ESMsgWitness ESReq ESBi INVBi ESBiMain ESBiWitness.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree ESXJoint INVX ESXMain ESXHttp Pair ChainTrace.
Import ListNotations.

Local Abbreviation Q3 := (bytes * bytes * bytes)%type.

Definition hv : bytes := [Byte.x61].
Definition prt (b : bytes) : list bytes := [b].
Definition fw : request -> qwrite := fwdx hv true prt.
Definition tq (q : H2Msg.h2req) : request := h1_req t_base q.

Local Abbreviation HB := (ESBytes.bstate byte qwrite Q3 request response byte bytes).
Local Abbreviation HE := (ESBytes.bev qwrite request response).
Local Abbreviation BSt := (BStep byte qwrite Q3 request qw_bytes qw_ok (spec_view_mr strict) fw response rfin byte bytes
                             ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt)).
Local Abbreviation XR := (XReach 3 0 mdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
                            response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt)).

(** ** The HTTP/2 side *)
Definition rq_g3 := mkXF 3 (XHead (ser (reqh mget)) true true None).
Definition rq_dend := mkXF 1 (XData [Byte.x69] true None).

Definition evx : list (bev nat) :=
  [xl (FT (TCore (MSubmit 7 70))); xl (FT (TCore (MOpen 0))); xl (FT (TCore (MStart 0 0)));
   xl (FT (TCore (MSubmit 8 80))); xl (FT (TCore (MStart 1 0)));
   BQSend 0 rq_h; BQRecv 0; BQSend 0 rq_g3; BQRecv 0; BQSend 0 rq_d1; BQRecv 0; BQSend 0 rq_dend; BQRecv 0].

Definition k3 : key := (0, 1, 3).

Definition qg : H2Msg.h2req := H2Msg.mkH2Req mget https None slash [] [] [].
Definition qp : H2Msg.h2req := H2Msg.mkH2Req post https None slash [] [Byte.x68; Byte.x69] [].

(** Stream 3's request is delivered first. *)
Lemma evx_dels : option_map (fun x => dels (snd x)) (brn evx) = Some [(k3, qg); (k1, qp)].
Proof. vm_compute. reflexivity. Qed.

(** ** The HTTP/1.1 side *)
Lemma fw_ok q : ok_of hv (tq q) = true -> qw_ok (fw (tq q)).
Proof. intros H. apply (fwd_of_ok hv true prt (tq q)); [intros b; apply app_nil_r|exact H]. Qed.

Ltac nosub := let e0 := fresh in let Ee := fresh in let Hs := fresh in intros e0 Ee Hs; unfold IsSub in Hs; destruct Hs as (? & ? & Hs); subst e0; discriminate Ee.
Ltac fnx H t :=
  match type of H with Reach ?S ?E ?I ?St _ => eapply (RNext S E I St) in H end; [|split; [t|nosub]]; cbn in H.
Ltac not_open := intros ? ?; discriminate.
Ltac not_disp := intros ? ? ?; discriminate.
Ltac not_in := cbn; intros Hn; repeat (destruct Hn as [Hn|Hn]; [discriminate Hn|]); exact Hn.
Ltac ureq c := eapply BSReq; [eapply FReq; [eapply VOther; [c|not_open|not_disp]|not_open]|not_open].
Ltac openk kk := eapply BSOpen; eapply FOpen; eapply VOpen with (k := kk); reflexivity.
Ltac qsolve := repeat first [reflexivity | (apply fw_ok; vm_compute; reflexivity) | eapply SWrite | eapply SDeliver | eapply SReadAcc
                             | (vm_compute; reflexivity) | (cbn; lia)].
Ltac rdc := match goal with |- ?l = _ => let v := eval vm_compute in l in change l with v; reflexivity end.
Ltac commitk kk qq := ureq ltac:(eapply UCommit with (k := kk) (q := qq); [reflexivity|eapply SReadAcc; [reflexivity|rdc]|reflexivity]).
Ltac fifo := intros g0 r0 Lt E0; first [lia | destruct g0 as [|g0]; cbn in E0; injection E0 as E0 _; lia].
Ltac dispk kk gg := eapply BSReq; [eapply FReq; [eapply VDispatch with (k := kk) (g := gg); first [reflexivity | not_in | fifo | qsolve]
                  |not_open]|not_open].

Definition bstart : HB := bsubs t_base byte qwrite Q3 response byte bytes (binit byte qwrite Q3 request 2 response byte bytes) 0 [(k3, qg); (k1, qp)].

Theorem xw_run : exists J : @ESXJoint.xst nat nat nat byte qwrite Q3 response byte bytes, XR J /\
  ESXJoint.xmap _ _ _ _ _ _ J = [(k3, qg); (k1, qp)] /\
  jdisp _ _ _ _ _ _ _ (ESXJoint.xh1 _ _ _ _ _ _ J) = [(1, tq qp); (0, tq qg)] /\
  v_sent _ _ _ _ _ (f_v _ _ _ _ _ (b_f _ _ _ _ _ _ _ (ESXJoint.xh1 _ _ _ _ _ _ J))) = [(0, 0, 0, 0); (1, 0, 0, 1)] /\
  map (fun le => (l_slot Q3 le, l_src Q3 le, l_q Q3 le)) (u_log _ _ _ _ (v_u _ _ _ _ _ (f_v _ _ _ _ _ (b_f _ _ _ _ _ _ _ (ESXJoint.xh1 _ _ _ _ _ _ J))))) =
    [(0, Some 0, (post, slash, [Byte.x68; Byte.x69])); (1, Some 1, (mget, slash, []))].
Proof.
  assert (H0 : XR (XS _ _ _ _ _ _ b0 (binit byte qwrite Q3 request 2 response byte bytes) [])) by (apply RInit; split; [exact b0_init|split; reflexivity]).
  pose proof evx_dels as Ed. destruct (brn evx) as [(s', ls)|] eqn:Rn; [|discriminate Ed].
  unfold option_map in Ed. injection Ed as Ed.
  pose proof (x_lift2 3 0 mdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
                response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) _ _ _ evx s' ls H0 Rn) as H1.
  rewrite Ed in H1. cbn [app length] in H1. fold bstart in H1.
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
  eexists. split; [exact (x_lift1 3 0 mdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
                response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) _ _ _ _ H1 H)|].
  repeat split; vm_compute; reflexivity.
  all: intros g' r' Hg Hn; destruct g'; [cbn in Hn; discriminate Hn|lia].
Qed.


(** [xw_chain]: the chain of [ESXHttp.hx_es250] in [xw_run]'s joint
    state.  Dispatch 0 (back-end slot 0) is sourced from stream (0, 1, 1)
    with method POST, dispatch 1 (slot 1) from stream (0, 1, 3) with
    method GET, each read off the HTTP/2 side's [RequestMethod]. *)
Corollary xw_chain : exists J : @ESXJoint.xst nat nat nat byte qwrite Q3 response byte bytes, XR J /\
  (exists g2, RequestMethod mprof (ESXJoint.xh2 _ _ _ _ _ _ J) k1 g2 post) /\
  (exists g2, RequestMethod mprof (ESXJoint.xh2 _ _ _ _ _ _ J) k3 g2 mget).
Proof.
  destruct xw_run as (J & H & Em & Ed & _).
  destruct (hx_es250 3 0 mdec minfo_st 0 mdec mprof bW t_base 2 hv true prt J H) as (_ & Ch).
  exists J. split; [exact H|split].
  - assert (E0 : nth_error (jdisp _ _ _ _ _ _ _ (ESXJoint.xh1 _ _ _ _ _ _ J)) 0 = Some (1, tq qp)) by (rewrite Ed; reflexivity).
    destruct (Ch 0 1 (tq qp) E0) as (x & q & m & g2 & k & gn & j & Ex & _ & _ & Rm & _).
    rewrite Em in Ex. cbn in Ex. injection Ex as <- <-. exists g2. exact Rm.
  - assert (E1 : nth_error (jdisp _ _ _ _ _ _ _ (ESXJoint.xh1 _ _ _ _ _ _ J)) 1 = Some (0, tq qg)) by (rewrite Ed; reflexivity).
    destruct (Ch 1 0 (tq qg) E1) as (x & q & m & g2 & k & gn & j & Ex & _ & _ & Rm & _).
    rewrite Em in Ex. cbn in Ex. injection Ex as <- <-. exists g2. exact Rm.
Qed.
