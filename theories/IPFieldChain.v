(** * IP108, IP110 (file IPFieldChain): field guarantees on one shared witness, H2/H3 -> H1

    Intent Preservation (IP), phase V-B.  A bridge (it reuses
    IPH23Bridge.h2lin_witness / h3lin_witness, IPH23Instance's runs and
    IPFieldAudit's [ngxa_conf_final]); no SD or mainline definition is
    changed.

    IP108, Goal B.  With every hypothesis of
    SDChainInt.h2_joint_chain_integrity (resp. h3_...), the intermediary's
    spec fixed to [ngx_spec hostv'] and the back end's to [sim_spec] (the
    concrete nginx composite policy of SDChainInt.chain_final_auth):
    [fsem_h2] / [fsem_h3]: for every final commit [c] at position [j] of
    the back end there are [i e r] with
    - [OriginP B2 s i j] (the model's own attribution, as in IPH23Bridge),
    - [ca2 S i = Some e] / [ca3 X i = Some e] and [Dec2 e r] /
      [Dec3 reject e r] (the decoded request of that same entry),
    - [r] and [c] agree on [obs_method], [obs_target], [obs_body] and on
      [obs_fname nm] for every [ngx_kept nm],
    - [auth (chain_spec hostv (ngx_spec hostv') sim_spec) r c] and
      [NgxFinal hostv' c] (version (1,1), Host [hostv'] up to [fnorm],
      framing shape, removed names absent, no trailers),
    - [i] the only source of [j], [j] the only commit from [i], [r] the
      only decoding of [e].
    All conjuncts are about the same [i], [e] and [r].

    Non-empty: [fsem_h2_nonempty], [fsem_h3_nonempty]: on the SD140 runs
    (nginx front with [hostv_h2] / [hostv3], nginx as intermediary with
    the same host value, the RFC back end) both final commits have the
    full conclusion and come from two distinct source positions.

    [fsem_h2_gen], [fsem_h3_gen]: for arbitrary [P2], [P3s] (no concrete
    policy) only the field part on [ngx_kept && keep P2 && keep P3s]
    remains; IPFieldAudit.ngxa_needs_p2 / ngxa_needs_p3 show [NgxFinal]
    is then not available. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SpFull
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDMsg SDH1 SDGeneric SDGenericH1 SDGenericH2 SDGenericH2T
  SDGenericH3 SDObsJoint SDObsInst SDObsH23 SDTrans SDTransChain SDTransH23 SDTransRun SDTransMulti SDTransStrong
  SDTransJoint SDTransJointH SDSemPolicy SDSemJoint SDAudit SDConsolidate H2Run H3Run SDChainInt.
From FvHttp Require ReqFwdSp H2State Hpack H3Msg Qpack QpackH3 H2Msg.
From FvHttp Require Import IPIntent IPSDBridge IPLinear IPH23Bridge IPH23Instance IPFieldObs IPFieldAudit.
Import ListNotations.

(** The conclusion for one final commit, given the witness of IPH23Bridge. *)
Lemma fsem_one hostv hostv' rin c :
  Conforms (chain_spec hostv (ngx_spec hostv') sim_spec) rin c ->
  oeq obs_method rin c /\ oeq obs_target rin c /\ oeq obs_body rin c /\
  (forall nm, ngx_kept nm = true -> oeq (obs_fname nm) rin c) /\
  auth (chain_spec hostv (ngx_spec hostv') sim_spec) rin c /\ NgxFinal hostv' c.
Proof.
  intros Cf. destruct (ngxa_conf_final _ _ _ _ Cf) as (O & N). apply obs_O_oeq in O as (M & T & B & F).
  split; [exact M|]. split; [exact T|]. split; [exact B|]. split; [exact F|]. split; [exact (proj2 Cf)|exact N].
Qed.

(** ** IP108: HTTP/2 -> HTTP/1.1 *)
Section H2F.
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

  Theorem fsem_h2_gen (P2 P3s : HopSpec) :
    (forall q, Conforms P2 q (cv3 (fwd q))) -> (forall c w, P3 w -> R3 c (view3 w) -> Conforms P3s (cv3 w) c) ->
    forall K h, ReachH _ (k0 hj (hinit hp)) KS K h -> rt_ok (h_ws (fst K)) ->
    exists t3, Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let S := fst K in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s := srcN (src3 (srcw (h_ws S)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1 in
      let Y := s_got _ _ _ (snd K) in
      forall j c, nth_error Y j = Some c ->
        exists i e x, OriginP B2 s i j /\ ca2 S i = Some e /\ Dec2 e x /\
          oeq obs_method x c /\ oeq obs_target x c /\ oeq obs_body x c /\
          (forall nm, ngx_kept nm = true -> keep P2 nm = true -> keep P3s nm = true -> oeq (obs_fname nm) x c) /\
          auth (chain_spec hostv P2 P3s) x c.
  Proof.
    intros HF HR3 K h H Rt.
    destruct (h2lin_witness p rl limit early hostv buffering part hp ch Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne fwd
                wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 cv3 P2 P3s HF HR3 K h H Rt) as (t3 & X3 & W).
    exists t3. split; [exact X3|]. intros S B2 s Y j c Ec. destruct (W j c Ec) as (i & e & x & O & Ee & D & Cf & _).
    exists i, e, x. destruct (ngxa_final_gen _ _ _ _ _ Cf) as (M & T & B & F).
    split; [exact O|]. split; [exact Ee|]. split; [exact D|]. split; [exact M|]. split; [exact T|]. split; [exact B|].
    split; [exact F|exact (proj2 Cf)].
  Qed.

  Variable hostv' : bytes.
  Hypothesis HF : forall q, Conforms (ngx_spec hostv') q (cv3 (fwd q)).
  Hypothesis HR3 : forall c w, P3 w -> R3 c (view3 w) -> Conforms sim_spec (cv3 w) c.

  Theorem fsem_h2 K h : ReachH _ (k0 hj (hinit hp)) KS K h -> rt_ok (h_ws (fst K)) ->
    exists t3, Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let S := fst K in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s := srcN (src3 (srcw (h_ws S)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1 in
      let Y := s_got _ _ _ (snd K) in
      forall j c, nth_error Y j = Some c ->
        exists i e x, OriginP B2 s i j /\ ca2 S i = Some e /\ Dec2 e x /\
          oeq obs_method x c /\ oeq obs_target x c /\ oeq obs_body x c /\
          (forall nm, ngx_kept nm = true -> oeq (obs_fname nm) x c) /\
          auth (chain_spec hostv (ngx_spec hostv') sim_spec) x c /\ NgxFinal hostv' c /\
          (forall i', OriginP B2 s i' j -> i' = i) /\
          (forall j' c', nth_error Y j' = Some c' -> OriginP B2 s i j' -> j' = j) /\
          (forall x', Dec2 e x' -> x' = x).
  Proof.
    intros H Rt.
    destruct (h2lin_witness p rl limit early hostv buffering part hp ch Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne fwd
                wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 cv3 (ngx_spec hostv') sim_spec HF HR3 K h H Rt) as (t3 & X3 & W).
    exists t3. split; [exact X3|]. intros S B2 s Y j c Ec. destruct (W j c Ec) as (i & e & x & O & Ee & D & Cf & U & XO & DU & _).
    exists i, e, x. destruct (fsem_one _ _ _ _ Cf) as (M & T & B & F & A & N).
    split; [exact O|]. split; [exact Ee|]. split; [exact D|]. split; [exact M|]. split; [exact T|]. split; [exact B|].
    split; [exact F|]. split; [exact A|]. split; [exact N|]. split; [exact U|]. split; [exact XO|exact DU].
  Qed.
End H2F.

(** ** IP108: HTTP/3 -> HTTP/1.1 *)
Section H3F.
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

  Theorem fsem_h3_gen (P2 P3s : HopSpec) :
    (forall q, Conforms P2 q (cv3 (fwd q))) -> (forall c w, P3 w -> R3 c (view3 w) -> Conforms P3s (cv3 w) c) ->
    forall K h, ReachH _ (k0 g3 (g3init t0)) KS K h -> rt_ok (gw (fst K)) ->
    exists t3, Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let X := fst K in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s := srcN (src3 (srcw (gw X)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (gs2 X)))) 1 in
      let Y := s_got _ _ _ (snd K) in
      forall j c, nth_error Y j = Some c ->
        exists i e x, OriginP B2 s i j /\ ca3 X i = Some e /\ Dec3 reject e x /\
          oeq obs_method x c /\ oeq obs_target x c /\ oeq obs_body x c /\
          (forall nm, ngx_kept nm = true -> keep P2 nm = true -> keep P3s nm = true -> oeq (obs_fname nm) x c) /\
          auth (chain_spec hostv P2 P3s) x c.
  Proof.
    intros HF HR3 K h H Rt.
    destruct (h3lin_witness lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2
                me Hmf Hne fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 cv3 P2 P3s HF HR3 K h H Rt) as (t3 & X3 & W).
    exists t3. split; [exact X3|]. intros X B2 s Y j c Ec. destruct (W j c Ec) as (i & e & x & O & Ee & D & Cf & _).
    exists i, e, x. destruct (ngxa_final_gen _ _ _ _ _ Cf) as (M & T & B & F).
    split; [exact O|]. split; [exact Ee|]. split; [exact D|]. split; [exact M|]. split; [exact T|]. split; [exact B|].
    split; [exact F|exact (proj2 Cf)].
  Qed.

  Variable hostv' : bytes.
  Hypothesis HF : forall q, Conforms (ngx_spec hostv') q (cv3 (fwd q)).
  Hypothesis HR3 : forall c w, P3 w -> R3 c (view3 w) -> Conforms sim_spec (cv3 w) c.

  Theorem fsem_h3 K h : ReachH _ (k0 g3 (g3init t0)) KS K h -> rt_ok (gw (fst K)) ->
    exists t3, Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let X := fst K in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s := srcN (src3 (srcw (gw X)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (gs2 X)))) 1 in
      let Y := s_got _ _ _ (snd K) in
      forall j c, nth_error Y j = Some c ->
        exists i e x, OriginP B2 s i j /\ ca3 X i = Some e /\ Dec3 reject e x /\
          oeq obs_method x c /\ oeq obs_target x c /\ oeq obs_body x c /\
          (forall nm, ngx_kept nm = true -> oeq (obs_fname nm) x c) /\
          auth (chain_spec hostv (ngx_spec hostv') sim_spec) x c /\ NgxFinal hostv' c /\
          (forall i', OriginP B2 s i' j -> i' = i) /\
          (forall j' c', nth_error Y j' = Some c' -> OriginP B2 s i j' -> j' = j) /\
          (forall x', Dec3 reject e x' -> x' = x).
  Proof.
    intros H Rt.
    destruct (h3lin_witness lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2
                me Hmf Hne fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 cv3 (ngx_spec hostv') sim_spec HF HR3 K h H Rt)
      as (t3 & X3 & W).
    exists t3. split; [exact X3|]. intros X B2 s Y j c Ec. destruct (W j c Ec) as (i & e & x & O & Ee & D & Cf & U & XO & DU & _).
    exists i, e, x. destruct (fsem_one _ _ _ _ Cf) as (M & T & B & F & A & N).
    split; [exact O|]. split; [exact Ee|]. split; [exact D|]. split; [exact M|]. split; [exact T|]. split; [exact B|].
    split; [exact F|]. split; [exact A|]. split; [exact N|]. split; [exact U|]. split; [exact XO|exact DU].
  Qed.
End H3F.

(** ** IP108: non-empty instances *)
Theorem fsem_h2_nonempty :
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
        oeq obs_method x c /\ oeq obs_target x c /\ oeq obs_body x c /\
        (forall nm, ngx_kept nm = true -> oeq (obs_fname nm) x c) /\
        auth (chain_spec hostv_h2 (ngx_spec hostv_h2) sim_spec) x c /\ NgxFinal hostv_h2 c.
Proof.
  intros fw Stp. pose proof h2lin_nonempty as N. cbv zeta in N. destruct N as (K & h & HK & Rt & LY & _).
  pose proof (part_ok part_h2 (fun _ => eq_refl)) as Hp.
  destruct (fsem_h2 _ _ _ _ _ _ _ _ _ hostv_h2_ok Hp _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp
              me_sp_faithful qw_bytes_sp_ne fw _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok
              qw_bytes_sp_ne_ok qw_full hostv_h2 (hf_ngx_spec _ _ _) hr3_sim_spec K h HK Rt) as (t3 & X3 & W).
  exists K, h. split; [exact HK|]. split; [exact Rt|]. split; [exact LY|]. exists t3. split; [exact X3|].
  intros S B2 s Y. cbv zeta in W.
  destruct (lt_nth Y 0 ltac:(unfold Y; lia)) as (c0 & E0). destruct (lt_nth Y 1 ltac:(unfold Y; lia)) as (c1 & E1).
  destruct (W 0 c0 E0) as (i0 & e0 & x0 & O0 & Ee0 & D0 & M0 & T0 & B0 & F0 & A0 & N0 & _ & XO0 & _).
  destruct (W 1 c1 E1) as (i1 & e1 & x1 & O1 & Ee1 & D1 & M1 & T1 & B1 & F1 & A1 & N1 & _).
  exists i0, i1. split.
  - intros <-. pose proof (XO0 1 c1 E1 O1). discriminate.
  - intros j Lj. destruct j as [|[|j]]; [| |lia].
    + exists c0, i0, e0, x0. split; [exact E0|]. split; [auto|]. split; [discriminate|]. tauto.
    + exists c1, i1, e1, x1. split; [exact E1|]. split; [discriminate|]. split; [auto|]. tauto.
Qed.

Theorem fsem_h3_nonempty :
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
        oeq obs_method x c /\ oeq obs_target x c /\ oeq obs_body x c /\
        (forall nm, ngx_kept nm = true -> oeq (obs_fname nm) x c) /\
        auth (chain_spec hostv3 (ngx_spec hostv3) sim_spec) x c /\ NgxFinal hostv3 c.
Proof.
  intros fw Stp3. pose proof h3lin_nonempty as N. cbv zeta in N. destruct N as (K & h & HK & Rt & LY & _).
  pose proof (part_ok part3 (fun _ => eq_refl)) as Hp.
  destruct (fsem_h3 _ _ _ _ _ _ _ _ _ _ hostv3_ok Hp _ _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp
              me_sp_faithful qw_bytes_sp_ne fw _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok
              qw_bytes_sp_ne_ok qw_full hostv3 (hf_ngx_spec _ _ _) hr3_sim_spec K h HK Rt) as (t3 & X3 & W).
  exists K, h. split; [exact HK|]. split; [exact Rt|]. split; [exact LY|]. exists t3. split; [exact X3|].
  intros X B2 s Y. cbv zeta in W.
  destruct (lt_nth Y 0 ltac:(unfold Y; lia)) as (c0 & E0). destruct (lt_nth Y 1 ltac:(unfold Y; lia)) as (c1 & E1).
  destruct (W 0 c0 E0) as (i0 & e0 & x0 & O0 & Ee0 & D0 & M0 & T0 & B0 & F0 & A0 & N0 & _ & XO0 & _).
  destruct (W 1 c1 E1) as (i1 & e1 & x1 & O1 & Ee1 & D1 & M1 & T1 & B1 & F1 & A1 & N1 & _).
  exists i0, i1. split.
  - intros <-. pose proof (XO0 1 c1 E1 O1). discriminate.
  - intros j Lj. destruct j as [|[|j]]; [| |lia].
    + exists c0, i0, e0, x0. split; [exact E0|]. split; [auto|]. split; [discriminate|]. tauto.
    + exists c1, i1, e1, x1. split; [exact E1|]. split; [discriminate|]. split; [auto|]. tauto.
Qed.
