(** * ES348 (file ESE2EBridge): IP, SD and ES on the same witness

    ES270 gives, for a concrete byte-level HTTP/2 execution inside
    [BridgeScope] that IP's [ipu_h2] covers, one ES250 joint state
    [jst s ls] whose delivery log [xmap] is exactly the accepted complete
    messages of the concrete streams, and against which every commit IP
    records is attributed.  [es348] starts the response path of ES330 at
    that very state ([y0]: the concrete run lifts to a full-buffering
    joint execution, because the client's frames contain no response
    frame), and shows that every continuation is [EndToEndSafe] and keeps
    the delivery log as a prefix: a delivered response whose original
    request is one of these entries is traced, on one execution, back to
    a concrete stream, its IP attribution and its IP commit.

    The scope is ES270's: [BridgeScope] (every frame accepted, field
    blocks contiguous, no RST_STREAM, DATA within the ES window,
    concurrency within the ES slots), one front-end connection, the
    request direction of the concrete execution; the response direction
    is ES330's model (abstract codec contract), not a concrete one. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Response RSer Ambiguity ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst SDH1 SDMsg SDSpec
  ESRetry ESPool ESRes INVCore INVOblig ESUnify ESResp ESGen ESBytes ESBytesRFC ESTerm ESLife ESTermRFC ESJoint.
From FvHttp Require H2Frame H2Msg H2Wire H2State Hpack H2Glue H2Run.
From FvHttp Require Import ESMux INVMux ESMuxTerm INVMuxTerm ESMuxMain ESFlow INVFlow
  ESFrame INVFrame ESFrameMain ESMsg ESMsgFrame INVMsg ESMsgMain ESReq ESBi INVBi ESBiMain.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree ESXJoint INVX ESXMain ESXHttp.
From FvHttp Require Import H2Chain ESBridgeRun ESBridgeSim.
From FvHttp Require ESBridgeIP ESMsgWitness RelayClose SDObsH23.
From FvHttp Require Import ChainTrace SpFull InstH1 SDObsJoint SDTransJoint SDTransH23 SDTransRun IPXUnify IPSDBridge ESBridgeJoint.
From FvHttp Require Import ESXRoute ESRespConv ESXResp ESXSync ESE2E.
Import ListNotations.

Local Abbreviation Q3 := (bytes * bytes * bytes)%type.

Section Pre.
Context {Q : Type}.
Variable cf : nat -> nat.
Variable qf : nat -> Q.

(** The client's frames carry no response frame. *)
Lemma bevs_nosend fs : forallb (fun e => negb (@is_send2 Q e)) (bevs cf qf fs) = true.
Proof.
  unfold bevs. cbn [forallb]. change (negb (is_send2 (xl0 (MOpen 0)))) with true. cbn [andb].
  generalize (@nil nat). induction fs as [|f fs IH]; intros ol; [reflexivity|]. cbn [trs]. rewrite forallb_app, IH, andb_true_r.
  unfold tr1. rewrite forallb_app. destruct (bnew ol f); [|cbn [forallb andb]]; [cbn [forallb andb]|];
    destruct (carries f); [|reflexivity|destruct (absf f); reflexivity|reflexivity].
  destruct (absf f); reflexivity.
Qed.
End Pre.

Section Bridge.
Context {Q D : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable W : nat.
Variable cf : nat -> nat.
Variable qf : nat -> Q.
Variables (t : tprofile) (N : nat) (hv1 : bytes) (buf1 : bool) (part1 : bytes -> list bytes).
Variable pm : H2Msg.mprofile.
Variable Ex : Type.
Variable enc : Ex -> list field -> Ex * bytes.
Variable en0 : Ex.
Variable Sy : Ex -> D -> Prop.
Hypothesis sy_init : Sy en0 d0.
Hypothesis sy_step : forall e d fs, Sy e d -> exists d', dec d (snd (enc e fs)) = Some (d', fs) /\ Sy (fst (enc e fs)) d'.
Hypothesis Hinfo : forall fs, info fs = info_st fs.

Local Abbreviation xmapj := (@ESXJoint.xmap Q D Hpack.hstate byte qwrite Q3 response byte bytes).
Local Abbreviation runj := (ESBi.brun lim d0 dec info (Hpack.hstate0 Hpack.p_std) (hq Hpack.p_std) pm W (bi0 d0 Hpack.p_std W)).
Local Abbreviation YRj := (YR lim d0 dec info (Hpack.hstate0 Hpack.p_std) (hq Hpack.p_std) pm W t byte qwrite Q3 qw_bytes qw_ok
                             (spec_view_mr strict) (fwdx hv1 buf1 part1) N response rfin byte bytes ser_rfc rwok rcls rd_rfc
                             ht_qctx (lctxx hv1 buf1 part1) (fun r => r) Ex enc en0).
Local Abbreviation YPathj := (YPath lim d0 dec info (Hpack.hstate0 Hpack.p_std) (hq Hpack.p_std) pm W t byte qwrite Q3 qw_bytes qw_ok
                             (spec_view_mr strict) (fwdx hv1 buf1 part1) response rfin byte bytes ser_rfc rwok rcls rd_rfc
                             ht_qctx (lctxx hv1 buf1 part1) (fun r => r) Ex enc).
Local Abbreviation yjj := (@yj Q D Hpack.hstate byte qwrite Q3 response byte bytes Ex).
Local Abbreviation yrtj := (@yrt Q D Hpack.hstate byte qwrite Q3 response byte bytes Ex).
Local Abbreviation yenj := (@yen Q D Hpack.hstate byte qwrite Q3 response byte bytes Ex).
Local Abbreviation xh2j := (@ESXJoint.xh2 Q D Hpack.hstate byte qwrite Q3 response byte bytes).

(** The response path starts at ES270's joint state. *)
Definition y0 (s : bstate Q D Hpack.hstate) (ls : list (blbl Q)) := @YRS Q D Hpack.hstate byte qwrite Q3 response byte bytes Ex (jst t N s ls) [] (fun _ _ => en0) [].

(** The buffered end-to-end conclusion at the HTTP instance. *)
Definition SafeJ Y : Prop :=
  EndToEndSafe lim d0 dec info (Hpack.hstate0 Hpack.p_std) (hq Hpack.p_std) pm W en0 Sy (xh2j (yjj Y))
    (planx pm byte qwrite Q3 response byte bytes (fun r => r) (yjj Y) (yrtj Y)) (yenj Y)
    (@orig_b Q D Hpack.hstate byte qwrite Q3 response byte bytes (yjj Y))
    (@reqi_b Q D Hpack.hstate pm t byte qwrite Q3 Q3 qw_view eq (fwdx hv1 buf1 part1) response byte bytes (yjj Y))
    (@ans_b Q D Hpack.hstate byte qwrite Q3 response byte bytes (fun r => r) Ex Y)
    (@commit_b Q D Hpack.hstate byte qwrite Q3 response byte bytes (yjj Y)).

(** ES348: on the same concrete execution, IP's conclusion (ES259), the
    attribution of ES250's delivery log to the concrete streams (ES267)
    and of IP's commits to it (ES268), and the response path started at
    that joint state, every continuation of which is [EndToEndSafe] and
    keeps the delivery log as a prefix. *)
Theorem es348 K h :
  let fw := fwd_of H2Run.hostv_h2 true H2Run.part_h2 in
  let Stp := HStep H2State.p_lenient H2State.RServer 100 false H2Run.hostv_h2 true H2Run.part_h2 Hpack.p_std H2Run.ch_ex
               ReqFwdSp.qw_bytes_sp (spec_full_mr strict) in
  ReachH _ (k0 hj (hinit Hpack.p_std)) (KStep hj Stp h_s2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)) K h ->
  rt_ok (h_ws (fst K)) -> BridgeScope 100 lim W (fst K) ->
  let S := fst K in let ol := olf [] (map fst (h_fr S)) in
  ESBridgeIP.Concl H2State.p_lenient H2State.RServer 100 false H2Run.hostv_h2 true H2Run.part_h2 Hpack.p_std H2Run.ch_ex
    ReqFwdSp.qw_bytes_sp (spec_full_mr strict) me_sp ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) me_sp H2Run.hostv_h2 pm K h /\
  exists st s ls, rrun Hpack.p_std (rinit Hpack.p_std) (map fst (h_fr S)) = Some st /\
    runj (bevs cf qf (map fst (h_fr S))) = Some (s, ls) /\
    (forall g1 x q, nth_error (xmapj (jst t N s ls)) g1 = Some (x, q) ->
       exists i m, i < length ol /\ x = ekey i /\ emsg st (nth i ol 0) = (RDone, m) /\ req_of pm m = Some q /\
         i_fs (h_in S (nth i ol 0)) = Some (mhead m) /\ concat (i_data (h_in S (nth i ol 0))) = mbody m) /\
    (forall i sc x, nth_error (h_log S) i = Some (sc, x) ->
      exists k stk, k <= length (h_fr S) /\ rrun Hpack.p_std (rinit Hpack.p_std) (firstn k (map fst (h_fr S))) = Some stk /\
        fe x (sfold (r_ev stk sc)) /\
        forall m q, emsg stk sc = (RDone, m) -> req_of pm m = Some q ->
          In sc ol /\ i_fs x = Some (mhead m) /\ concat (i_data x) = mbody m /\
          exists g1, nth_error (xmapj (jst t N s ls)) g1 = Some (ekey (idx ol sc), q)) /\
    YRj (y0 s ls) /\
    forall Y, YPathj (y0 s ls) Y -> SafeJ Y /\ exists l, xmapj (yjj Y) = xmapj (jst t N s ls) ++ l.
Proof.
  intros fw Stp HK Rt Bs S ol.
  destruct (es270 lim d0 dec info W cf qf t N hv1 buf1 part1 pm K h HK Rt Bs)
    as (C & st & s & ls & Rr & Rn & _ & _ & _ & _ & _ & _ & Ea & Lg & _).
  split; [exact C|]. exists st, s, ls. split; [exact Rr|]. split; [exact Rn|]. split; [exact Ea|]. split; [exact Lg|].
  assert (H0 : YRj (@YRS Q D Hpack.hstate byte qwrite Q3 response byte bytes Ex
                     (XS byte qwrite Q3 response byte bytes (bi0 d0 Hpack.p_std W) (binit byte qwrite Q3 request N response byte bytes) [])
                     [] (fun _ _ => en0) [])).
  { apply RInit. split; [split; [exact (bi0_init d0 Hpack.p_std W)|split; reflexivity]|split; [reflexivity|split; reflexivity]]. }
  pose proof (y_lift2 lim d0 dec info (Hpack.hstate0 Hpack.p_std) (hq Hpack.p_std) pm W t byte qwrite Q3 qw_bytes qw_ok
                (spec_view_mr strict) (fwdx hv1 buf1 part1) N response rfin byte bytes ser_rfc rwok rcls rd_rfc
                ht_qctx (lctxx hv1 buf1 part1) (fun r => r) Ex enc en0 _ _ [] [] _ [] _ s ls H0 Rn (bevs_nosend cf qf _)) as Y0.
  assert (Hy0 : YRj (y0 s ls)) by exact Y0.
  split; [exact Hy0|]. intros Y Hp.
  pose proof (ypath_reach lim d0 dec info (Hpack.hstate0 Hpack.p_std) (hq Hpack.p_std) pm W t byte qwrite Q3 qw_bytes qw_ok
                (spec_view_mr strict) (fwdx hv1 buf1 part1) N response rfin byte bytes ser_rfc rwok rcls rd_rfc
                ht_qctx (lctxx hv1 buf1 part1) (fun r => r) Ex enc en0 _ Y Hy0 Hp) as Hy.
  split.
  - exact (es350_buffered lim d0 dec info (Hpack.hstate0 Hpack.p_std) (hq Hpack.p_std) pm W t byte qwrite Q3 Q3 qw_bytes qw_view eq qw_ok
             (spec_view_mr strict) (fwdx hv1 buf1 part1) N response rfin byte bytes ser_rfc rwok rcls rd_rfc rsp_sim ht_qctx (lctxx hv1 buf1 part1)
             (spec_view_faithful strict) (spec_view_stable strict) rfc_online (hx_hcx hv1 buf1 part1) (fun r => r) Ex enc en0 Sy
             sy_init sy_step Hinfo Y Hy).
  - destruct (ypath_prefix lim d0 dec info (Hpack.hstate0 Hpack.p_std) (hq Hpack.p_std) pm W t byte qwrite Q3 qw_bytes qw_ok
                (spec_view_mr strict) (fwdx hv1 buf1 part1) response rfin byte bytes ser_rfc rwok rcls rd_rfc
                ht_qctx (lctxx hv1 buf1 part1) (fun r => r) Ex enc _ Y Hp) as (_ & _ & Xm). exact Xm.
Qed.

End Bridge.
