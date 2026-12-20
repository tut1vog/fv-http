(** * ES-VI-E1, part 3: the full HTTP instance and the IP bridge
      (ES244, ES245, ES248)

    [ESXMain.es250] with every ES180 contract discharged: the HTTP/1.1
    side writes with nginx's forwarder [ChainTrace.fwd_of] (the same
    function as IP's [IPXUnify.ipu_h2] / [IPXJoint.xj_h2_chain] chains),
    serialised by [qw_bytes], committed by the RFC parser
    ([CompInst.spec_view_mr strict]), answered by [RSer.rser] and read by
    [Response.spec_resp] (ES180's [ESJointMain.ht_joint_main]).

    - ES244 [hx_accept]: every dispatched request is [h1_req t q] for a
      request [q] that [H2Msg.accept] accepted on the HTTP/2 side
      ([ESReq.ReqValid]); [hx_down]: when the translation is clean and
      framed from the data, every HTTP/1.1 profile reads the downgrade's
      own serialisation of it as exactly that request
      ([DowngradeAgree.from_data_reads_one]).
    - ES245 [hx_write]: the write of a dispatch is [fwd_of (h1_req t q)];
      it carries the method, the target and the body of the translation
      ([fwd_view]) and satisfies nginx's forwarding policy
      ([ChainTrace.fwd_of_policy]); every back-end commit of it is that
      view.
    - ES248 [hx_ip]: the back end's commit and the dispatched request
      agree on IP's observers [obs_method], [obs_target], [obs_body]
      ([IPFieldObs]); the response-context premise [Hcx] of ES180 is
      discharged through IP's intent equivalence ([ESTermRFC.ht_hcx_ip],
      [ESTermRFC.hcx_of_ieq]).  IP v1.0 is not changed.  Its chain
      theorems are stated on [H2Joint]'s byte-level front end ([HStep],
      concrete HPACK) with byte-position source witnesses; the bridging
      obligations to state them on this execution are listed in
      [docs/execution-semantics-v25.md] section 6.
    - [hx_es250]: ES250 for this instance. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RSer Ambiguity ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst SDH1 SDMsg SDSpec
  ESRetry ESPool ESRes ESUnify ESResp INVCore INVEvent INVChain INVInterval INVOblig INVJoint ESGen ESBytes ESBytesRFC ESTerm ESLife
  ESTermRFC ESJoint INVJLife ESJointMain.
From FvHttp Require H2Frame H2Msg.
From FvHttp Require Import ESMux INVMux ESMuxTerm INVMuxTerm ESMuxMain ESFlow INVFlow
  ESFrame INVFrame ESFrameMain ESMsg ESMsgFrame INVMsg ESMsgMain ESReq ESBi INVBi ESBiMain.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree ESXJoint INVX ESXMain.
From FvHttp Require Import Pair ChainTrace NgxPolicy IPIntent IPFieldObs.
From FvHttp Require SpRun Exec.
From FvHttp Require InstH1.
Import ListNotations.

Local Abbreviation Q3 := (bytes * bytes * bytes)%type.

(** ES245: the forwarder writes the method, target and body it is given. *)
Lemma fwd_view hostv buffering part r : qw_view (fwd_of hostv buffering part r) = (req_method r, req_target r, req_body r).
Proof. destruct r as [m t0 v fs b tr]. unfold fwd_of, ngx_fwd. cbn. destruct (_ && _); reflexivity. Qed.

(** ES248: a commit view is the IP observers of a request. *)
Lemma view_obs (a c : request) :
  (req_method a, req_target a, req_body a) = (req_method c, req_target c, req_body c) <->
  oeq obs_method a c /\ oeq obs_target a c /\ oeq obs_body a c.
Proof.
  cbn. split; [intros E; injection E as E1 E2 E3; auto|intros (E1 & E2 & E3); rewrite E1, E2, E3; reflexivity].
Qed.

Section HTTP.
Context {Q D E : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list field).
Variable p : H2Msg.mprofile.
Variable W2 : nat.
Variable t : tprofile.
Variable N : nat.
Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).

Definition fwdx : request -> qwrite := fwd_of hostv buffering part.
Definition lctxx (r : request) : bytes := ht_lctx (fwdx r).

(** ES180's response-context premise, through IP. *)
Lemma hx_hcx (q : Q3) l : q = qw_view (fwdx l) -> ht_qctx q = lctxx l.
Proof. intros H. exact (ht_hcx_ip q (fwdx l) H). Qed.

Local Abbreviation HXR := (XReach lim d0 dec info qd0 qdec p W2 t byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fwdx N
                             response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx lctxx).
Local Abbreviation xh1 := (@ESXJoint.xh1 Q D E byte qwrite Q3 response byte bytes).
Local Abbreviation xh2 := (@ESXJoint.xh2 Q D E byte qwrite Q3 response byte bytes).
Local Abbreviation xmap := (@ESXJoint.xmap Q D E byte qwrite Q3 response byte bytes).
Local Abbreviation hdisp := (fun J => jdisp byte qwrite Q3 request response byte bytes (xh1 J)).
Local Abbreviation hlog := (fun J => u_log byte qwrite Q3 request (v_u byte qwrite Q3 request response
                             (f_v byte qwrite Q3 request response (b_f byte qwrite Q3 request response byte bytes (xh1 J))))).

(** ES250 with every contract discharged. *)
Theorem hx_es250 J : HXR J ->
  XInv lim p W2 t byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fwdx N response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx lctxx J /\
  (forall pp g1 r, nth_error (hdisp J) pp = Some (g1, r) ->
     exists x q m g2 k gn j, nth_error (xmap J) g1 = Some (x, q) /\ r = h1_req t q /\
       ReqValid p m q /\ RequestMethod p (xh2 J) x g2 (H2Msg.q_method q) /\
       JId byte qwrite Q3 request response byte bytes (xh1 J) g1 pp k gn j /\
       req_method r = H2Msg.q_method q /\ req_body r = mbody m /\
       (forall g2' m', RequestMethod p (xh2 J) x g2' m' -> g2' = g2 /\ m' = H2Msg.q_method q) /\
       (forall mm le, nth_error (hlog J) mm = Some le -> l_src Q3 le = Some pp ->
          l_q Q3 le = qw_view (fwdx r) /\ (l_slot Q3 le, l_gen Q3 le, l_idx Q3 le) = (k, gn, j))).
Proof.
  intros H. destruct (es250 lim d0 dec info qd0 qdec p W2 t byte qwrite Q3 Q3 qw_bytes qw_view eq qw_ok (spec_view_mr strict) fwdx N
                        response rfin byte bytes ser_rfc rwok rcls rd_rfc rsp_sim ht_qctx lctxx
                        (spec_view_faithful strict) (spec_view_stable strict) rfc_online hx_hcx J H) as (I & _ & _ & Ch & _).
  split; [exact I|]. exact Ch.
Qed.

(** ES244: the dispatched request is the downgrade of an accepted HTTP/2
    request, and the downgrade's own serialisation reads back as it. *)
Theorem hx_accept J pp g1 r : HXR J -> nth_error (hdisp J) pp = Some (g1, r) ->
  exists x q m, nth_error (xmap J) g1 = Some (x, q) /\ r = h1_req t q /\
    minfo m = [] /\ H2Msg.accept p (mhead m) [mbody m] (mtrail m) = Some q.
Proof.
  intros H Ed. destruct (hx_es250 J H) as (_ & Ch). destruct (Ch pp g1 r Ed) as (x & q & m & _ & _ & _ & _ & Em & Er & (Mi & Rq) & _).
  exists x, q, m. auto.
Qed.

Theorem hx_down (b : Profile) (q : H2Msg.h2req) y :
  tp_body t = BfClFromData -> h1_ok t q = true ->
  exists r, Exec.spec b (serialize t q ++ y) = Spec.OAccept r y (negb (persistent 1 (h1_fields t q))) /\ SpRun.req_sim (h1_req t q) r.
Proof. exact (from_data_reads_one b t q y). Qed.

(** ES245: the write, its view and nginx's policy; every commit is that view. *)
Theorem hx_write J pp g1 r : HXR J -> nth_error (hdisp J) pp = Some (g1, r) ->
  exists x q, nth_error (xmap J) g1 = Some (x, q) /\
    qw_view (fwdx r) = (H2Msg.q_method q, target t q, H2Msg.q_body q) /\
    NgxPolicy hostv r (InstH1.qw_full (fwdx r)) /\
    forall mm le, nth_error (hlog J) mm = Some le -> l_src Q3 le = Some pp ->
      l_q Q3 le = (H2Msg.q_method q, target t q, H2Msg.q_body q).
Proof.
  intros H Ed. destruct (hx_es250 J H) as (_ & Ch). destruct (Ch pp g1 r Ed) as (x & q & m & g2 & k & gn & j & Em & -> & _ & _ & _ & _ & _ & _ & Cm).
  assert (Vw : qw_view (fwdx (h1_req t q)) = (H2Msg.q_method q, target t q, H2Msg.q_body q)) by (unfold fwdx; rewrite fwd_view; reflexivity).
  exists x, q. split; [exact Em|]. split; [exact Vw|]. split; [exact (fwd_of_policy hostv buffering part (h1_req t q))|].
  intros mm le Eg Ep. rewrite (proj1 (Cm mm le Eg Ep)). exact Vw.
Qed.

(** ES248: every request the back end could have committed with that view
    agrees with the dispatched request on IP's method, target and body
    observers. *)
Theorem hx_ip J pp g1 r mm le (c : request) : HXR J -> nth_error (hdisp J) pp = Some (g1, r) ->
  nth_error (hlog J) mm = Some le -> l_src Q3 le = Some pp -> l_q Q3 le = (req_method c, req_target c, req_body c) ->
  oeq obs_method r c /\ oeq obs_target r c /\ oeq obs_body r c.
Proof.
  intros H Ed Eg Ep Ec. destruct (hx_es250 J H) as (_ & Ch).
  destruct (Ch pp g1 r Ed) as (x & q & m & g2 & k & gn & j & _ & _ & _ & _ & _ & _ & _ & _ & Cm).
  destruct (Cm mm le Eg Ep) as (Vq & _). apply view_obs. rewrite <- Ec, Vq. unfold fwdx. rewrite fwd_view. reflexivity.
Qed.

End HTTP.
