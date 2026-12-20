(** * IP118-IP119 (file IPXUnify): the relations between the guarantees, and one statement tying IP to SD

    Intent Preservation (IP), phase VI-A.  A bridge (it reuses
    IPXJoint, IPXComp, IPFieldChain, IPH23Bridge, IPH23Instance and the
    mainline SDChainInt); no SD or mainline definition is changed.

    IP118, the relations, on the HTTP types.
    - [ipu_pol_chain]: exact end-to-end policy [XEConf] ⊆ abstract
      [EConf (chain_spec ...)] ⊆ the field observation of IP-V-B
      ([obs_O ngx_kept] and [NgxFinal] on one decoding); [XEConf] adds
      [FrameOK]; [ipu_pol_strict]: [EConf] ⊄ [XEConf] (the gap pair).
    - [ipu_lsound_chain]: [LinearSound] (source injectivity) of the
      exact policy gives that of the abstract one and the count bound.
    - [ipu_local_e2e]: end-to-end and per-hop integrity are independent
      in both directions (SDChainInt.e2e_not_local, local_not_e2e), and
      [ChainIntegrity3] is both together with the trace properties
      (IPH23Bridge.cilin_iff, under its hypotheses).

    IP119.  [ipu_h2], [ipu_h3]: on every reachable H2 (resp. H3) joint
    run, with every hypothesis of SDChainInt.h2_joint_chain_integrity
    (resp. h3_) and the concrete specs (nginx as intermediary with
    [hostv'], [sim_spec] at the back end), on one triple [hx t1 t3]:
    per-hop boundary integrity of the three hops; [RequestIntegrity]
    and [ChainIntegrity3] for the exact policy and for the mainline's
    [EConf (chain_spec ...)]; the composite attribution; [LinearSound]
    of both policies; and for every final commit one shared [i e x]
    with the exact composite, [Conforms (chain_spec ...)], the field
    observation, [NgxFinal], [FrameOK] and the three uniqueness
    clauses.  [ipu_h2_nonempty], [ipu_h3_nonempty]: on the SD140 runs
    two final commits, two distinct sources, every conjunct. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SpFull
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDMsg SDH1 SDGeneric SDGenericH1 SDGenericH2 SDGenericH2T
  SDGenericH3 SDObsJoint SDObsInst SDObsH23 SDTrans SDTransChain SDTransH23 SDTransRun SDTransMulti SDTransStrong
  SDTransJoint SDTransJointH SDSemPolicy SDSemJoint SDAudit SDConsolidate H2Run H3Run SDChainInt.
From FvHttp Require ReqFwdSp H2State Hpack H3Msg Qpack QpackH3 H2Msg.
From FvHttp Require Import IPIntent IPSeq IPOrigin3 IPAttrComp IPPathN IPSDBridge IPMultiBridge IPLinear IPLinearBridge
  IPH23Bridge IPH23Instance IPFieldObs IPFieldAudit IPFieldChain IPXComp IPXJoint.
Import ListNotations.

(** ** IP118 *)
Theorem ipu_pol_chain {E} (Dec : E -> request -> Prop) h h' e c :
  (XEConf Dec h (ngx_spec h') sim_spec e c -> EConf Dec (chain_spec h (ngx_spec h') sim_spec) e c) /\
  (XEConf Dec h (ngx_spec h') sim_spec e c ->
     exists r, Dec e r /\ xc_chain h (ngx_spec h') sim_spec r c /\ oeq (obs_O ngx_kept) r c /\ NgxFinal h' c /\ FrameOK c) /\
  (EConf Dec (chain_spec h (ngx_spec h') sim_spec) e c ->
     exists r, Dec e r /\ oeq (obs_O ngx_kept) r c /\ auth (chain_spec h (ngx_spec h') sim_spec) r c /\ NgxFinal h' c) /\
  (EConf Dec (chain_spec h (ngx_spec h') sim_spec) e c -> EPol Dec ngx_kept e c).
Proof.
  split; [apply xeconf_econf|]. split.
  - intros (r & D & X). exists r. split; [exact D|]. split; [exact X|].
    destruct (ngxa_conf_final _ _ _ _ (xc_chain_sound _ _ _ _ _ X)) as (O & N).
    split; [exact O|]. split; [exact N|exact (frm_xc_ngx _ _ _ _ X)].
  - split; [apply ngxa_final|]. intros Ec. apply (epol_mono Dec (keep (chain_spec h (ngx_spec h') sim_spec))).
    + intros nm K. rewrite ngxa_chain_keep. exact K.
    + exact (econf_epol _ _ _ _ Ec).
Qed.

Theorem ipu_pol_strict :
  EConf (fun (_ : unit) r => r = rE) (chain_spec hv (ngx_spec hv') sim_spec) tt cE /\
  ~ XEConf (fun (_ : unit) r => r = rE) hv (ngx_spec hv') sim_spec tt cE.
Proof.
  destruct xc_strict as (C & N & _). split; [exists rE; split; [reflexivity|exact C]|].
  intros (r & -> & X). exact (N X).
Qed.

Theorem ipu_lsound_chain {E} (Dec : E -> request -> Prop) h P2 P3 (X : list E) (Y : list request) R :
  LinearSound (XEConf Dec h P2 P3) X Y R ->
  LinearSound (EConf Dec (chain_spec h P2 P3)) X Y R /\ LinearSound (EPol Dec (keep (chain_spec h P2 P3))) X Y R /\
  length Y <= length X.
Proof.
  intros L. pose proof (linear_qmono _ _ _ _ _ (xeconf_econf Dec h P2 P3) L) as L'.
  split; [exact L'|]. split; [exact (linear_qmono _ _ _ _ _ (econf_epol Dec _) L')|exact (linear_le _ _ _ _ L)].
Qed.

Theorem ipu_local_e2e :
  (RequestIntegrity Hna Hna s2 c0r cf_good (Preserve Kreq) /\ BoundaryViolation Hbad /\
   forall tr, ~ ChainIntegrity3 Hna Hbad Hna s2 c0r cf_good (Preserve Kreq) tr) /\
  ((forall k, k <= 2 -> ~ BoundaryViolation (H3f Hna Hna Hna k)) /\
   ~ RequestIntegrity Hna Hna s2 c0r cf_bad (Preserve Kreq)) /\
  (forall (A CA CF : Type) (H0 : hop A) (H1 H2 : hop nat) s (Pol : CA -> CF -> Prop) (X : list CA) (Y : list CF) tr,
     WellAnchored _ (hw H2) -> length X = length (hr H0) -> length Y = length (hr H2) ->
     (ChainIntegrity3 H0 H1 H2 s (nth_error X) (nth_error Y) Pol tr <->
      (forall k, k <= 2 -> HopSI (H3f H0 H1 H2 k) /\ Exclusive (hr (H3f H0 H1 H2 k))) /\
      LinearSound Pol X Y (OriginP H2 s) /\ CommitOnce tr /\ CommitCover (H3f H0 H1 H2) tr 1)).
Proof.
  split; [exact e2e_not_local|]. split.
  - destruct local_not_e2e as (NB & _ & _ & NR & _). exact (conj NB NR).
  - intros A CA CF H0 H1 H2 s Pol X Y tr. exact (cilin_iff H0 H1 H2 s Pol X Y tr).
Qed.

(** ** IP119: HTTP/2 -> HTTP/1.1 *)
Section H2U.
  Variables (p : H2State.sprofile) (rl : H2State.role) (limit : nat) (early : bool).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes) (hp : Hpack.hprofile) (ch : nat -> bool).
  Hypothesis Hhost : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.
  Hypothesis Hpart : forall b, concat (part b) = b.
  Variables (wb : qwrite -> bytes) (mr2 : mreader request byte).
  Hypotheses (Hf2 : faithful_tr wb qw_full_ws req_sim qw_ok_ws_rt mr2) (Hs2 : accept_stable mr2).
  Variable me : list byte -> nat.
  Hypothesis Hmf : MsgFaithful byte qwrite request wb qw_ok_ws_rt mr2 me.
  Hypothesis Hne : forall w, qw_ok_ws_rt w -> wb w <> [].
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Variable me3 : list byte -> nat.
  Hypothesis Hmf3 : MsgFaithful byte qwrite request wb3 P3 mr3 me3.
  Hypothesis Hne3 : forall w, P3 w -> wb3 w <> [].
  Variable cv3 : qwrite -> request.

  Local Abbreviation Stp := (HStep p rl limit early hostv buffering part hp ch wb mr2).
  Local Abbreviation KS := (KStep hj Stp h_s2 fwd wb3 P3 mr3).

  Variable hostv' : bytes.
  Hypothesis HF : forall q, Conforms (ngx_spec hostv') q (cv3 (fwd q)).
  Hypothesis HR3 : forall c w, P3 w -> R3 c (view3 w) -> Conforms sim_spec (cv3 w) c.

  Theorem ipu_h2 K h : ReachH _ (k0 hj (hinit hp)) KS K h -> rt_ok (h_ws (fst K)) ->
    exists hx t1 t3, ReachH _ (hinit hp) Stp (fst K) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 (fst K) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let S := fst K in
      let A := h2A hp S (ghost _ (hinit hp) hl _ hk hx S) in let B1 := h2B wb me S t1 in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s0 := srcw (h_ws S) in let s1 := srcw (s_fwd _ _ _ (snd K)) in
      let s := srcN (src3 s0 s1) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1 in
      let tr := ktrace hj h_s2 ncm2 (fun c => nth c (h_cm S) 0) h K in
      let Y := s_got _ _ _ (snd K) in
      let XP := XEConf Dec2 hostv (ngx_spec hostv') sim_spec in
      let AP := EConf Dec2 (chain_spec hostv (ngx_spec hostv') sim_spec) in
      (forall k, k <= 2 -> HopSI (H3f A B1 B2 k) /\ Exclusive (hr (H3f A B1 B2 k))) /\
      RequestIntegrity A B2 s (ca2 S) (nth_error Y) XP /\
      ChainIntegrity3 A B1 B2 s (ca2 S) (nth_error Y) XP tr /\ ChainIntegrity3 A B1 B2 s (ca2 S) (nth_error Y) AP tr /\
      (forall i j, OriginP B2 s i j <-> acomp (OriginP B1 s0) (OriginP B2 s1) i j) /\
      LinearSound XP (h_log S) Y (OriginP B2 s) /\ LinearSound AP (h_log S) Y (OriginP B2 s) /\
      forall j c, nth_error Y j = Some c ->
        exists i e x, OriginP B2 s i j /\ ca2 S i = Some e /\ Dec2 e x /\
          xc_chain hostv (ngx_spec hostv') sim_spec x c /\ Conforms (chain_spec hostv (ngx_spec hostv') sim_spec) x c /\
          oeq (obs_O ngx_kept) x c /\ NgxFinal hostv' c /\ FrameOK c /\
          (forall i', OriginP B2 s i' j -> i' = i) /\
          (forall j' c', nth_error Y j' = Some c' -> OriginP B2 s i j' -> j' = j) /\
          (forall x', Dec2 e x' -> x' = x).
  Proof.
    intros H Rt.
    destruct (xj_h2_sound p rl limit early hostv buffering part hp ch Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne fwd
                wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 cv3 (ngx_spec hostv') sim_spec HF HR3 K h H Rt)
      as (hx & t1 & t3 & Hx & X1 & X3 & HS).
    exists hx, t1, t3. split; [exact Hx|]. split; [exact X1|]. split; [exact X3|].
    intros S A B1 B2 s0 s1 s tr Y XP AP. cbv zeta in HS. destruct HS as (CI & CE & OA & LX & LE & W).
    split; [exact (chain_local _ _ _ _ _ _ _ _ CI)|]. split; [exact (chain_e2e _ _ _ _ _ _ _ _ CI)|].
    split; [exact CI|]. split; [exact CE|]. split; [exact OA|]. split; [exact LX|]. split; [exact LE|].
    intros j c Ec. destruct (W j c Ec) as (i & e & x & O & Ee & D & Xc & Cf & U & XO & DU).
    destruct (ngxa_conf_final _ _ _ _ Cf) as (Ob & N).
    exists i, e, x. split; [exact O|]. split; [exact Ee|]. split; [exact D|]. split; [exact Xc|]. split; [exact Cf|].
    split; [exact Ob|]. split; [exact N|]. split; [exact (frm_xc_ngx _ _ _ _ Xc)|]. split; [exact U|]. split; [exact XO|exact DU].
  Qed.
End H2U.

(** ** IP119: HTTP/3 -> HTTP/1.1 *)
Section H3U.
  Variables (lim : nat) (early : bool) (reject : nat -> bool) (mp : H2Msg.mprofile).
  Variables (qpf : Qpack.qprofile) (sget : nat -> option field) (promised : nat).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Hypothesis Hhost : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.
  Hypothesis Hpart : forall b, concat (part b) = b.
  Variables (wb : qwrite -> bytes) (mr2 : mreader request byte) (t0 : Qpack.dqtable).
  Hypotheses (Hf2 : faithful_tr wb qw_full_ws req_sim qw_ok_ws_rt mr2) (Hs2 : accept_stable mr2).
  Variable me : list byte -> nat.
  Hypothesis Hmf : MsgFaithful byte qwrite request wb qw_ok_ws_rt mr2 me.
  Hypothesis Hne : forall w, qw_ok_ws_rt w -> wb w <> [].
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Variable me3 : list byte -> nat.
  Hypothesis Hmf3 : MsgFaithful byte qwrite request wb3 P3 mr3 me3.
  Hypothesis Hne3 : forall w, P3 w -> wb3 w <> [].
  Variable cv3 : qwrite -> request.

  Local Abbreviation Stp3 := (J3TS lim early reject mp qpf sget promised hostv buffering part wb mr2).
  Local Abbreviation KS := (KStep g3 Stp3 gs2 fwd wb3 P3 mr3).

  Variable hostv' : bytes.
  Hypothesis HF : forall q, Conforms (ngx_spec hostv') q (cv3 (fwd q)).
  Hypothesis HR3 : forall c w, P3 w -> R3 c (view3 w) -> Conforms sim_spec (cv3 w) c.

  Theorem ipu_h3 K h : ReachH _ (k0 g3 (g3init t0)) KS K h -> rt_ok (gw (fst K)) ->
    exists hx t1 t3, ReachH _ (g3init t0) Stp3 (fst K) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 (fst K) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let X := fst K in
      let A := h3A X in let B1 := h3B wb me X t1 in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s0 := srcw (gw X) in let s1 := srcw (s_fwd _ _ _ (snd K)) in
      let s := srcN (src3 s0 s1) (fun _ => idown (length (s_got _ _ _ (gs2 X)))) 1 in
      let tr := ktrace g3 gs2 ncm3 (fun c => nth c (t_cm (j_h3 (g_s X))) 0) h K in
      let Y := s_got _ _ _ (snd K) in
      let XP := XEConf (Dec3 reject) hostv (ngx_spec hostv') sim_spec in
      let AP := EConf (Dec3 reject) (chain_spec hostv (ngx_spec hostv') sim_spec) in
      (forall k, k <= 2 -> HopSI (H3f A B1 B2 k) /\ Exclusive (hr (H3f A B1 B2 k))) /\
      RequestIntegrity A B2 s (ca3 X) (nth_error Y) XP /\
      ChainIntegrity3 A B1 B2 s (ca3 X) (nth_error Y) XP tr /\ ChainIntegrity3 A B1 B2 s (ca3 X) (nth_error Y) AP tr /\
      (forall i j, OriginP B2 s i j <-> acomp (OriginP B1 s0) (OriginP B2 s1) i j) /\
      LinearSound XP (glog X) Y (OriginP B2 s) /\ LinearSound AP (glog X) Y (OriginP B2 s) /\
      forall j c, nth_error Y j = Some c ->
        exists i e x, OriginP B2 s i j /\ ca3 X i = Some e /\ Dec3 reject e x /\
          xc_chain hostv (ngx_spec hostv') sim_spec x c /\ Conforms (chain_spec hostv (ngx_spec hostv') sim_spec) x c /\
          oeq (obs_O ngx_kept) x c /\ NgxFinal hostv' c /\ FrameOK c /\
          (forall i', OriginP B2 s i' j -> i' = i) /\
          (forall j' c', nth_error Y j' = Some c' -> OriginP B2 s i j' -> j' = j) /\
          (forall x', Dec3 reject e x' -> x' = x).
  Proof.
    intros H Rt.
    destruct (xj_h3_sound lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2
                me Hmf Hne fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 cv3 (ngx_spec hostv') sim_spec HF HR3 K h H Rt)
      as (hx & t1 & t3 & Hx & X1 & X3 & HS).
    exists hx, t1, t3. split; [exact Hx|]. split; [exact X1|]. split; [exact X3|].
    intros X A B1 B2 s0 s1 s tr Y XP AP. cbv zeta in HS. destruct HS as (CI & CE & OA & LX & LE & W).
    split; [exact (chain_local _ _ _ _ _ _ _ _ CI)|]. split; [exact (chain_e2e _ _ _ _ _ _ _ _ CI)|].
    split; [exact CI|]. split; [exact CE|]. split; [exact OA|]. split; [exact LX|]. split; [exact LE|].
    intros j c Ec. destruct (W j c Ec) as (i & e & x & O & Ee & D & Xc & Cf & U & XO & DU).
    destruct (ngxa_conf_final _ _ _ _ Cf) as (Ob & N).
    exists i, e, x. split; [exact O|]. split; [exact Ee|]. split; [exact D|]. split; [exact Xc|]. split; [exact Cf|].
    split; [exact Ob|]. split; [exact N|]. split; [exact (frm_xc_ngx _ _ _ _ Xc)|]. split; [exact U|]. split; [exact XO|exact DU].
  Qed.
End H3U.

(** ** IP119: non-empty instances (the SD140 runs) *)
Theorem ipu_h2_nonempty :
  let fw := fwd_of hostv_h2 true part_h2 in
  let Stp := HStep H2State.p_lenient H2State.RServer 100 false hostv_h2 true part_h2 Hpack.p_std ch_ex
               ReqFwdSp.qw_bytes_sp (spec_full_mr strict) in
  exists K h, ReachH _ (k0 hj (hinit Hpack.p_std)) (KStep hj Stp h_s2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)) K h /\
    rt_ok (h_ws (fst K)) /\ length (s_got _ _ _ (snd K)) = 2 /\
    exists t3, Exec byte qwrite request ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) (snd K :: t3) /\
      let S := fst K in let B2 := hop2 ReqFwdSp.qw_bytes_sp me_sp (snd K) t3 in
      let s := srcN (src3 (srcw (h_ws S)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1 in
      let Y := s_got _ _ _ (snd K) in
      exists i0 i1, i0 <> i1 /\
      forall j, j < 2 -> exists c i e x, nth_error Y j = Some c /\ (j = 0 -> i = i0) /\ (j = 1 -> i = i1) /\
        OriginP B2 s i j /\ ca2 S i = Some e /\ Dec2 e x /\
        xc_chain hostv_h2 (ngx_spec hostv_h2) sim_spec x c /\ oeq (obs_O ngx_kept) x c /\
        NgxFinal hostv_h2 c /\ FrameOK c.
Proof.
  intros fw Stp. pose proof h2lin_nonempty as N. cbv zeta in N. destruct N as (K & h & HK & Rt & LY & _).
  pose proof (part_ok part_h2 (fun _ => eq_refl)) as Hp.
  destruct (fsx_h2 _ _ _ _ _ _ _ _ _ hostv_h2_ok Hp _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp
              me_sp_faithful qw_bytes_sp_ne fw _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok
              qw_bytes_sp_ne_ok qw_full hostv_h2 (hf_ngx_spec _ _ _) hr3_sim_spec K h HK Rt) as (t3 & X3 & W).
  exists K, h. split; [exact HK|]. split; [exact Rt|]. split; [exact LY|]. exists t3. split; [exact X3|].
  intros S B2 s Y. cbv zeta in W.
  destruct (lt_nth Y 0 ltac:(unfold Y; lia)) as (c0 & E0). destruct (lt_nth Y 1 ltac:(unfold Y; lia)) as (c1 & E1).
  destruct (W 0 c0 E0) as (i0 & e0 & x0 & O0 & Ee0 & D0 & M0 & T0 & B0 & F0 & _ & N0 & Xc0 & Fr0 & _ & XO0 & _).
  destruct (W 1 c1 E1) as (i1 & e1 & x1 & O1 & Ee1 & D1 & M1 & T1 & B1 & F1 & _ & N1 & Xc1 & Fr1 & _).
  exists i0, i1. split.
  - intros <-. pose proof (XO0 1 c1 E1 O1). discriminate.
  - intros j Lj. destruct j as [|[|j]]; [| |lia].
    + exists c0, i0, e0, x0. split; [exact E0|]. split; [auto|]. split; [discriminate|].
      split; [exact O0|]. split; [exact Ee0|]. split; [exact D0|]. split; [exact Xc0|].
      split; [apply obs_O_oeq; tauto|]. split; [exact N0|exact Fr0].
    + exists c1, i1, e1, x1. split; [exact E1|]. split; [discriminate|]. split; [auto|].
      split; [exact O1|]. split; [exact Ee1|]. split; [exact D1|]. split; [exact Xc1|].
      split; [apply obs_O_oeq; tauto|]. split; [exact N1|exact Fr1].
Qed.

Theorem ipu_h3_nonempty :
  let fw := fwd_of hostv3 true part3 in
  let Stp3 := J3TS 100 false reject3 H3Msg.p_h3 Qpack.q_impatient sget3 1 hostv3 true part3 ReqFwdSp.qw_bytes_sp
                (spec_full_mr strict) in
  exists K h, ReachH _ (k0 g3 (g3init QpackH3.ex_t0)) (KStep g3 Stp3 gs2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)) K h /\
    rt_ok (gw (fst K)) /\ length (s_got _ _ _ (snd K)) = 2 /\
    exists t3, Exec byte qwrite request ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) (snd K :: t3) /\
      let X := fst K in let B2 := hop2 ReqFwdSp.qw_bytes_sp me_sp (snd K) t3 in
      let s := srcN (src3 (srcw (gw X)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (gs2 X)))) 1 in
      let Y := s_got _ _ _ (snd K) in
      exists i0 i1, i0 <> i1 /\
      forall j, j < 2 -> exists c i e x, nth_error Y j = Some c /\ (j = 0 -> i = i0) /\ (j = 1 -> i = i1) /\
        OriginP B2 s i j /\ ca3 X i = Some e /\ Dec3 reject3 e x /\
        xc_chain hostv3 (ngx_spec hostv3) sim_spec x c /\ oeq (obs_O ngx_kept) x c /\
        NgxFinal hostv3 c /\ FrameOK c.
Proof.
  intros fw Stp3. pose proof h3lin_nonempty as N. cbv zeta in N. destruct N as (K & h & HK & Rt & LY & _).
  pose proof (part_ok part3 (fun _ => eq_refl)) as Hp.
  destruct (fsx_h3 _ _ _ _ _ _ _ _ _ _ hostv3_ok Hp _ _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp
              me_sp_faithful qw_bytes_sp_ne fw _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok
              qw_bytes_sp_ne_ok qw_full hostv3 (hf_ngx_spec _ _ _) hr3_sim_spec K h HK Rt) as (t3 & X3 & W).
  exists K, h. split; [exact HK|]. split; [exact Rt|]. split; [exact LY|]. exists t3. split; [exact X3|].
  intros X B2 s Y. cbv zeta in W.
  destruct (lt_nth Y 0 ltac:(unfold Y; lia)) as (c0 & E0). destruct (lt_nth Y 1 ltac:(unfold Y; lia)) as (c1 & E1).
  destruct (W 0 c0 E0) as (i0 & e0 & x0 & O0 & Ee0 & D0 & M0 & T0 & B0 & F0 & _ & N0 & Xc0 & Fr0 & _ & XO0 & _).
  destruct (W 1 c1 E1) as (i1 & e1 & x1 & O1 & Ee1 & D1 & M1 & T1 & B1 & F1 & _ & N1 & Xc1 & Fr1 & _).
  exists i0, i1. split.
  - intros <-. pose proof (XO0 1 c1 E1 O1). discriminate.
  - intros j Lj. destruct j as [|[|j]]; [| |lia].
    + exists c0, i0, e0, x0. split; [exact E0|]. split; [auto|]. split; [discriminate|].
      split; [exact O0|]. split; [exact Ee0|]. split; [exact D0|]. split; [exact Xc0|].
      split; [apply obs_O_oeq; tauto|]. split; [exact N0|exact Fr0].
    + exists c1, i1, e1, x1. split; [exact E1|]. split; [discriminate|]. split; [auto|].
      split; [exact O1|]. split; [exact Ee1|]. split; [exact D1|]. split; [exact Xc1|].
      split; [apply obs_O_oeq; tauto|]. split; [exact N1|exact Fr1].
Qed.
