(** * IP115-IP117 (file IPXJoint): the exact composite on the H2/H3 -> H1 joint runs

    Intent Preservation (IP), phase VI-A.  A bridge: it imports the
    frozen mainline (SDChainInt's [ChainIntegrity3], [chain_spec],
    [EConf]; the proof ingredients of [h2_joint_chain_integrity] /
    [h3_joint_chain_integrity]: SDTransH23.h2_joint_e2e / h3_joint_e2e,
    SDTransJoint.h1_bridge / h1_read_bridge, SDSemPolicy.commit_integrity)
    and changes nothing.  No new hypothesis: every section hypothesis is
    one of SDChainInt.h2_joint_chain_integrity (resp. h3_...).

    IP115.
    - [xj_h2_chain], [xj_h3_chain]: the mainline statement with the
      exact end-to-end policy [XEConf Dec (hostv) P2 P3s] in place of
      [EConf Dec (chain_spec hostv P2 P3s)].  The proof is the mainline
      proof with IPXComp.xc_model_conforms in place of
      SDChainInt.chain_conforms; the per-hop [Conforms] facts come from
      the mainline hypotheses [HF] (the intermediary's forward function)
      and [HR3] (the back end's reading), and from nginx's
      [NgxPolicy] (SDChainInt's own premise of [chain_conforms]).
    - [ci_pol_mono]: [ChainIntegrity3] is monotone in the policy; so
      [xj_h2_chain] gives back the mainline statement.
    - [xj_h2_sound], [xj_h3_sound]: on one triple [hx t1 t3]: both
      [ChainIntegrity3] (exact and abstract policy), [LinearSound] of
      both policies on [OriginP B2 s], the composite attribution, and for
      every final commit [c] at [j]: one source [i], entry [e], decoding
      [x] with [xc_chain hostv P2 P3s x c] and [Conforms (chain_spec
      hostv P2 P3s) x c], [i] unique, not reused, [x] unique.

    IP116, IP117.
    - [fsx_h2], [fsx_h3]: [IPFieldChain.fsem_h2] / [fsem_h3] (nginx as
      intermediary, [sim_spec] at the back end) with two more conjuncts
      on the same [i e x]: [xc_chain hostv (ngx_spec hostv') sim_spec x
      c] and [FrameOK c] ([content-length] is the final content's length,
      or [chunked] and no [content-length]).  No hypothesis beyond
      [fsem_h2]'s.
    - [fsx_h2_gen], [fsx_h3_gen]: for any [P2], [P3s]: [FrameOK c] when
      [P2] establishes [FrameOK] on its outputs or keeps both framing
      names, and [P3s] keeps both (IPXComp.frm_needs_p2 / frm_needs_p3:
      not removable). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SpFull
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDMsg SDH1 SDGeneric SDGenericH1 SDGenericH2 SDGenericH2T
  SDGenericH3 SDObsJoint SDObsInst SDObsH23 SDTrans SDTransChain SDTransH23 SDTransRun SDTransMulti SDTransStrong
  SDTransJoint SDTransJointH SDSemPolicy SDSemJoint SDAudit SDConsolidate H2Run H3Run SDChainInt.
From FvHttp Require H2State Hpack H3Msg Qpack QpackH3 H2Msg.
From FvHttp Require Import IPIntent IPSeq IPOrigin3 IPAttrComp IPPathN IPSDBridge IPMultiBridge IPLinear IPLinearBridge
  IPH23Bridge IPFieldObs IPFieldAudit IPFieldChain IPXComp.
Import ListNotations.

(** ** Generic *)
Theorem ci_pol_mono {A CA CF} (H0 : hop A) (H1 H2 : hop nat) s (c0 : nat -> option CA) (cf : nat -> option CF)
  (Pol Pol' : CA -> CF -> Prop) tr :
  (forall a c, Pol a c -> Pol' a c) -> ChainIntegrity3 H0 H1 H2 s c0 cf Pol tr -> ChainIntegrity3 H0 H1 H2 s c0 cf Pol' tr.
Proof.
  intros M (B & (SI & XB & EX & CSI) & O & CC). split; [exact B|]. split; [|exact (conj O CC)].
  split; [exact SI|]. split; [exact XB|]. split; [exact EX|]. exact (integrity_mono _ _ _ _ _ _ _ _ Pol Pol' M CSI).
Qed.

Theorem uni_witness {UA CA CF} (H0 : hop UA) (Hn : hop nat) s (Pol : CA -> CF -> Prop) (X : list CA) (Y : list CF) :
  length Y <= length (hr Hn) -> RequestIntegrity H0 Hn s (nth_error X) (nth_error Y) Pol ->
  forall j c, nth_error Y j = Some c ->
    exists i a, OriginP Hn s i j /\ nth_error X i = Some a /\ Pol a c /\
      (forall i', OriginP Hn s i' j -> i' = i) /\
      (forall j' c', nth_error Y j' = Some c' -> OriginP Hn s i j' -> j' = j).
Proof.
  intros LY RI j c Ec.
  pose proof (ri_ounique H0 Hn s _ _ _ RI) as U. pose proof (ri_oexcl H0 Hn s _ _ _ RI) as XO.
  destruct (ri_lsound H0 Hn s (nth_error X) Pol X Y (fun _ _ E => E) LY RI) as (f & _ & Hf).
  destruct (Hf j c Ec) as (a & Ea & O & P). exists (f j), a. split; [exact O|]. split; [exact Ea|]. split; [exact P|].
  split; [intros i' O'; exact (U _ _ _ O' O)|]. intros j' c' _ O'. exact (XO _ _ _ O' O).
Qed.

(** The per-commit conclusion from [XEConf]. *)
Lemma xj_one {E} (Dec : E -> request -> Prop) hostv P2 P3s e c :
  XEConf Dec hostv P2 P3s e c -> exists x, Dec e x /\ xc_chain hostv P2 P3s x c /\ Conforms (chain_spec hostv P2 P3s) x c.
Proof. intros (x & D & X). exists x. split; [exact D|]. split; [exact X|exact (xc_chain_sound _ _ _ _ _ X)]. Qed.

(** ** IP115, IP116: HTTP/2 -> HTTP/1.1 *)
Section H2X.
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

  Section Spec.
  Variables (P2 P3s : HopSpec).
  Hypothesis HF : forall q, Conforms P2 q (cv3 (fwd q)).
  Hypothesis HR3 : forall c w, P3 w -> R3 c (view3 w) -> Conforms P3s (cv3 w) c.

  Theorem xj_h2_chain K h : ReachH _ (k0 hj (hinit hp)) KS K h -> rt_ok (h_ws (fst K)) ->
    exists hx t1 t3, ReachH _ (hinit hp) Stp (fst K) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 (fst K) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let S := fst K in
      let A := h2A hp S (ghost _ (hinit hp) hl _ hk hx S) in let B1 := h2B wb me S t1 in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s := srcN (src3 (srcw (h_ws S)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1 in
      let tr := ktrace hj h_s2 ncm2 (fun c => nth c (h_cm S) 0) h K in
      ChainIntegrity3 A B1 B2 s (ca2 S) (nth_error (s_got _ _ _ (snd K))) (XEConf Dec2 hostv P2 P3s) tr.
  Proof.
    intros H Rt.
    destruct (h2_joint_e2e p rl limit early hostv buffering part hp ch Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne fwd wb3 view3 R3 P3 mr3
                Hf3 Hs3 me3 Hmf3 Hne3 cv3 K h H Rt) as (hx & t1 & t3 & Hx & X1 & X3 & BS & _ & _ & _ & O & CC & _ & _ & E).
    exists hx, t1, t3. split; [exact Hx|]. split; [exact X1|]. split; [exact X3|].
    intros S A B1 B2 s tr. unfold E2E3 in E. cbv zeta in E. destruct E as (EO & EX & SF & _).
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as ((SI2 & XB2 & WA) & _).
    destruct (h2_h1_translation p rl limit early hostv buffering part hp ch Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne S hx t1 Hx Rt X1)
      as (SA & _).
    destruct (h2_writer_exclusive p rl limit early hostv buffering part hp ch Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne S hx t1 Hx Rt X1)
      as (XA & _).
    destruct BS as (SI1 & XB1 & _).
    split; [|split; [|split; [exact O|exact CC]]].
    - intros k Lk. destruct k as [|[|[|k]]]; [| | |lia]; cbn [H3f]; split; assumption.
    - split; [exact SI2|]. split; [exact XB2|]. split; [exact EX|].
      apply (commit_integrity _ _ _ _ A B2 s (ca2 S) (cw2 cv3 (snd K)) _ _ (fun c b => exists w, b = cv3 w /\ P3 w /\ R3 c (view3 w))
               _ EO WA SF).
      + intros p0 j b Ow Eb. unfold cw2 in Eb. destruct (nth_error (s_fwd _ _ _ (snd K)) j) as [w|] eqn:Ew; [|discriminate Eb].
        injection Eb as <-. destruct (h1_read_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3 p0 j w Ow Ew) as (c & Ec & Rc & Pw).
        exists c. split; [exact Ec|]. exists w. auto.
      + exact (xc_model_conforms Dec2 hostv fwd cv3 view3 R3 P3 P2 P3s HF HR3).
  Qed.

  Theorem xj_h2_sound K h : ReachH _ (k0 hj (hinit hp)) KS K h -> rt_ok (h_ws (fst K)) ->
    exists hx t1 t3, ReachH _ (hinit hp) Stp (fst K) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 (fst K) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let S := fst K in
      let A := h2A hp S (ghost _ (hinit hp) hl _ hk hx S) in let B1 := h2B wb me S t1 in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s0 := srcw (h_ws S) in let s1 := srcw (s_fwd _ _ _ (snd K)) in
      let s := srcN (src3 s0 s1) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1 in
      let tr := ktrace hj h_s2 ncm2 (fun c => nth c (h_cm S) 0) h K in
      let Y := s_got _ _ _ (snd K) in
      ChainIntegrity3 A B1 B2 s (ca2 S) (nth_error Y) (XEConf Dec2 hostv P2 P3s) tr /\
      ChainIntegrity3 A B1 B2 s (ca2 S) (nth_error Y) (EConf Dec2 (chain_spec hostv P2 P3s)) tr /\
      (forall i j, OriginP B2 s i j <-> acomp (OriginP B1 s0) (OriginP B2 s1) i j) /\
      LinearSound (XEConf Dec2 hostv P2 P3s) (h_log S) Y (OriginP B2 s) /\
      LinearSound (EConf Dec2 (chain_spec hostv P2 P3s)) (h_log S) Y (OriginP B2 s) /\
      forall j c, nth_error Y j = Some c ->
        exists i e x, OriginP B2 s i j /\ ca2 S i = Some e /\ Dec2 e x /\
          xc_chain hostv P2 P3s x c /\ Conforms (chain_spec hostv P2 P3s) x c /\
          (forall i', OriginP B2 s i' j -> i' = i) /\
          (forall j' c', nth_error Y j' = Some c' -> OriginP B2 s i j' -> j' = j) /\
          (forall x', Dec2 e x' -> x' = x).
  Proof.
    intros H Rt. destruct (xj_h2_chain K h H Rt) as (hx & t1 & t3 & Hx & X1 & X3 & CI).
    exists hx, t1, t3. split; [exact Hx|]. split; [exact X1|]. split; [exact X3|].
    intros S A B1 B2 s0 s1 s tr Y. cbv zeta in CI.
    assert (LB : length Y = length (hr B2)) by (symmetry; exact (hop2_len wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3)).
    assert (OF : OwnerFaithful (H3f A B1 B2) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1).
    { intros k Lk p0 j. replace k with 1 by lia. exact (h1_owner wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ t1 X1 p0 j). }
    pose proof (ci_pol_mono _ _ _ _ _ _ _ _ tr (xeconf_econf Dec2 hostv P2 P3s) CI) as CE.
    pose proof (chain_e2e _ _ _ _ _ _ _ _ CI) as RI.
    pose proof (cilin_sound _ _ _ _ _ _ (h_log S) Y tr (fun _ _ E => E) (Nat.eq_le_incl _ _ LB) CI) as LX.
    split; [exact CI|]. split; [exact CE|]. split; [exact (originp_chain2 A B1 B2 s0 s1 _ OF)|]. split; [exact LX|].
    split; [exact (linear_qmono _ _ _ _ _ (xeconf_econf Dec2 hostv P2 P3s) LX)|].
    intros j c Ec. destruct (uni_witness _ _ _ _ (h_log S) Y (Nat.eq_le_incl _ _ LB) RI j c Ec) as (i & e & O & Ee & Xe & U & XO).
    destruct (xj_one _ _ _ _ _ _ Xe) as (x & D & Xc & Cf).
    exists i, e, x. split; [exact O|]. split; [exact Ee|]. split; [exact D|]. split; [exact Xc|]. split; [exact Cf|].
    split; [exact U|]. split; [exact XO|]. intros x' D'. exact (dec2_fun e x' x D' D).
  Qed.

  Theorem fsx_h2_gen :
    ((forall a b, Conforms P2 a b -> FrameOK b) \/ (keep P2 s_transfer_encoding = true /\ keep P2 s_content_length = true)) ->
    keep P3s s_transfer_encoding = true -> keep P3s s_content_length = true ->
    forall K h, ReachH _ (k0 hj (hinit hp)) KS K h -> rt_ok (h_ws (fst K)) ->
    exists t3, Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let S := fst K in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s := srcN (src3 (srcw (h_ws S)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1 in
      let Y := s_got _ _ _ (snd K) in
      forall j c, nth_error Y j = Some c ->
        exists i e x, OriginP B2 s i j /\ ca2 S i = Some e /\ Dec2 e x /\
          oeq obs_method x c /\ oeq obs_target x c /\ oeq obs_body x c /\
          (forall nm, ngx_kept nm = true -> keep P2 nm = true -> keep P3s nm = true -> oeq (obs_fname nm) x c) /\
          xc_chain hostv P2 P3s x c /\ FrameOK c.
  Proof.
    intros F2 K3t K3c K h H Rt. destruct (xj_h2_sound K h H Rt) as (hx & t1 & t3 & _ & _ & X3 & HS).
    exists t3. split; [exact X3|]. cbv zeta in HS. destruct HS as (_ & _ & _ & _ & _ & W).
    intros S B2 s Y j c Ec. destruct (W j c Ec) as (i & e & x & O & Ee & D & Xc & Cf & _).
    exists i, e, x. destruct (ngxa_final_gen _ _ _ _ _ Cf) as (M & T & B & Fd).
    split; [exact O|]. split; [exact Ee|]. split; [exact D|]. split; [exact M|]. split; [exact T|]. split; [exact B|].
    split; [exact Fd|]. split; [exact Xc|exact (frm_xc _ _ _ _ _ Xc F2 K3t K3c)].
  Qed.
  End Spec.

  Variable hostv' : bytes.
  Hypothesis HF : forall q, Conforms (ngx_spec hostv') q (cv3 (fwd q)).
  Hypothesis HR3 : forall c w, P3 w -> R3 c (view3 w) -> Conforms sim_spec (cv3 w) c.

  Theorem fsx_h2 K h : ReachH _ (k0 hj (hinit hp)) KS K h -> rt_ok (h_ws (fst K)) ->
    exists t3, Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let S := fst K in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s := srcN (src3 (srcw (h_ws S)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1 in
      let Y := s_got _ _ _ (snd K) in
      forall j c, nth_error Y j = Some c ->
        exists i e x, OriginP B2 s i j /\ ca2 S i = Some e /\ Dec2 e x /\
          oeq obs_method x c /\ oeq obs_target x c /\ oeq obs_body x c /\
          (forall nm, ngx_kept nm = true -> oeq (obs_fname nm) x c) /\
          auth (chain_spec hostv (ngx_spec hostv') sim_spec) x c /\ NgxFinal hostv' c /\
          xc_chain hostv (ngx_spec hostv') sim_spec x c /\ FrameOK c /\
          (forall i', OriginP B2 s i' j -> i' = i) /\
          (forall j' c', nth_error Y j' = Some c' -> OriginP B2 s i j' -> j' = j) /\
          (forall x', Dec2 e x' -> x' = x).
  Proof.
    intros H Rt. destruct (xj_h2_sound (ngx_spec hostv') sim_spec HF HR3 K h H Rt) as (hx & t1 & t3 & _ & _ & X3 & HS).
    exists t3. split; [exact X3|]. cbv zeta in HS. destruct HS as (_ & _ & _ & _ & _ & W).
    intros S B2 s Y j c Ec. destruct (W j c Ec) as (i & e & x & O & Ee & D & Xc & Cf & U & XO & DU).
    exists i, e, x. destruct (fsem_one _ _ _ _ Cf) as (M & T & B & F & A & N).
    split; [exact O|]. split; [exact Ee|]. split; [exact D|]. split; [exact M|]. split; [exact T|]. split; [exact B|].
    split; [exact F|]. split; [exact A|]. split; [exact N|]. split; [exact Xc|]. split; [exact (frm_xc_ngx _ _ _ _ Xc)|].
    split; [exact U|]. split; [exact XO|exact DU].
  Qed.
End H2X.

(** ** IP115, IP117: HTTP/3 -> HTTP/1.1 *)
Section H3X.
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

  Section Spec.
  Variables (P2 P3s : HopSpec).
  Hypothesis HF : forall q, Conforms P2 q (cv3 (fwd q)).
  Hypothesis HR3 : forall c w, P3 w -> R3 c (view3 w) -> Conforms P3s (cv3 w) c.

  Theorem xj_h3_chain K h : ReachH _ (k0 g3 (g3init t0)) KS K h -> rt_ok (gw (fst K)) ->
    exists hx t1 t3, ReachH _ (g3init t0) Stp3 (fst K) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 (fst K) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let X := fst K in
      let A := h3A X in let B1 := h3B wb me X t1 in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s := srcN (src3 (srcw (gw X)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (gs2 X)))) 1 in
      let tr := ktrace g3 gs2 ncm3 (fun c => nth c (t_cm (j_h3 (g_s X))) 0) h K in
      ChainIntegrity3 A B1 B2 s (ca3 X) (nth_error (s_got _ _ _ (snd K))) (XEConf (Dec3 reject) hostv P2 P3s) tr.
  Proof.
    intros H Rt.
    destruct (h3_joint_e2e lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne fwd
                wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 cv3 K h H Rt)
      as (hx & t1 & t3 & Hx & X1 & X3 & BS & _ & _ & _ & O & CC & _ & _ & E).
    exists hx, t1, t3. split; [exact Hx|]. split; [exact X1|]. split; [exact X3|].
    intros X A B1 B2 s tr. unfold E2E3 in E. cbv zeta in E. destruct E as (EO & EX & SF & _).
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as ((SI2 & XB2 & WA) & _).
    destruct (h3_h1_translation lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne
                X hx t1 Hx Rt X1) as (SA & _).
    destruct (h3_writer_exclusive lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne
                X hx t1 Hx Rt X1) as (XA & _).
    destruct BS as (SI1 & XB1 & _).
    split; [|split; [|split; [exact O|exact CC]]].
    - intros k Lk. destruct k as [|[|[|k]]]; [| | |lia]; cbn [H3f]; split; assumption.
    - split; [exact SI2|]. split; [exact XB2|]. split; [exact EX|].
      apply (commit_integrity _ _ _ _ A B2 s (ca3 X) (cw2 cv3 (snd K)) _ _ (fun c b => exists w, b = cv3 w /\ P3 w /\ R3 c (view3 w))
               _ EO WA SF).
      + intros p0 j b Ow Eb. unfold cw2 in Eb. destruct (nth_error (s_fwd _ _ _ (snd K)) j) as [w|] eqn:Ew; [|discriminate Eb].
        injection Eb as <-. destruct (h1_read_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3 p0 j w Ow Ew) as (c & Ec & Rc & Pw).
        exists c. split; [exact Ec|]. exists w. auto.
      + exact (xc_model_conforms (Dec3 reject) hostv fwd cv3 view3 R3 P3 P2 P3s HF HR3).
  Qed.

  Theorem xj_h3_sound K h : ReachH _ (k0 g3 (g3init t0)) KS K h -> rt_ok (gw (fst K)) ->
    exists hx t1 t3, ReachH _ (g3init t0) Stp3 (fst K) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 (fst K) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let X := fst K in
      let A := h3A X in let B1 := h3B wb me X t1 in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s0 := srcw (gw X) in let s1 := srcw (s_fwd _ _ _ (snd K)) in
      let s := srcN (src3 s0 s1) (fun _ => idown (length (s_got _ _ _ (gs2 X)))) 1 in
      let tr := ktrace g3 gs2 ncm3 (fun c => nth c (t_cm (j_h3 (g_s X))) 0) h K in
      let Y := s_got _ _ _ (snd K) in
      ChainIntegrity3 A B1 B2 s (ca3 X) (nth_error Y) (XEConf (Dec3 reject) hostv P2 P3s) tr /\
      ChainIntegrity3 A B1 B2 s (ca3 X) (nth_error Y) (EConf (Dec3 reject) (chain_spec hostv P2 P3s)) tr /\
      (forall i j, OriginP B2 s i j <-> acomp (OriginP B1 s0) (OriginP B2 s1) i j) /\
      LinearSound (XEConf (Dec3 reject) hostv P2 P3s) (glog X) Y (OriginP B2 s) /\
      LinearSound (EConf (Dec3 reject) (chain_spec hostv P2 P3s)) (glog X) Y (OriginP B2 s) /\
      forall j c, nth_error Y j = Some c ->
        exists i e x, OriginP B2 s i j /\ ca3 X i = Some e /\ Dec3 reject e x /\
          xc_chain hostv P2 P3s x c /\ Conforms (chain_spec hostv P2 P3s) x c /\
          (forall i', OriginP B2 s i' j -> i' = i) /\
          (forall j' c', nth_error Y j' = Some c' -> OriginP B2 s i j' -> j' = j) /\
          (forall x', Dec3 reject e x' -> x' = x).
  Proof.
    intros H Rt. destruct (xj_h3_chain K h H Rt) as (hx & t1 & t3 & Hx & X1 & X3 & CI).
    exists hx, t1, t3. split; [exact Hx|]. split; [exact X1|]. split; [exact X3|].
    intros X A B1 B2 s0 s1 s tr Y. cbv zeta in CI.
    assert (LB : length Y = length (hr B2)) by (symmetry; exact (hop2_len wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3)).
    assert (OF : OwnerFaithful (H3f A B1 B2) (fun _ => idown (length (s_got _ _ _ (gs2 X)))) 1).
    { intros k Lk p0 j. replace k with 1 by lia. exact (h1_owner wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ t1 X1 p0 j). }
    pose proof (ci_pol_mono _ _ _ _ _ _ _ _ tr (xeconf_econf (Dec3 reject) hostv P2 P3s) CI) as CE.
    pose proof (chain_e2e _ _ _ _ _ _ _ _ CI) as RI.
    pose proof (cilin_sound _ _ _ _ _ _ (glog X) Y tr (fun _ _ E => E) (Nat.eq_le_incl _ _ LB) CI) as LX.
    split; [exact CI|]. split; [exact CE|]. split; [exact (originp_chain2 A B1 B2 s0 s1 _ OF)|]. split; [exact LX|].
    split; [exact (linear_qmono _ _ _ _ _ (xeconf_econf (Dec3 reject) hostv P2 P3s) LX)|].
    intros j c Ec. destruct (uni_witness _ _ _ _ (glog X) Y (Nat.eq_le_incl _ _ LB) RI j c Ec) as (i & e & O & Ee & Xe & U & XO).
    destruct (xj_one _ _ _ _ _ _ Xe) as (x & D & Xc & Cf).
    exists i, e, x. split; [exact O|]. split; [exact Ee|]. split; [exact D|]. split; [exact Xc|]. split; [exact Cf|].
    split; [exact U|]. split; [exact XO|]. intros x' D'. exact (dec3_fun reject e x' x D' D).
  Qed.

  Theorem fsx_h3_gen :
    ((forall a b, Conforms P2 a b -> FrameOK b) \/ (keep P2 s_transfer_encoding = true /\ keep P2 s_content_length = true)) ->
    keep P3s s_transfer_encoding = true -> keep P3s s_content_length = true ->
    forall K h, ReachH _ (k0 g3 (g3init t0)) KS K h -> rt_ok (gw (fst K)) ->
    exists t3, Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let X := fst K in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s := srcN (src3 (srcw (gw X)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (gs2 X)))) 1 in
      let Y := s_got _ _ _ (snd K) in
      forall j c, nth_error Y j = Some c ->
        exists i e x, OriginP B2 s i j /\ ca3 X i = Some e /\ Dec3 reject e x /\
          oeq obs_method x c /\ oeq obs_target x c /\ oeq obs_body x c /\
          (forall nm, ngx_kept nm = true -> keep P2 nm = true -> keep P3s nm = true -> oeq (obs_fname nm) x c) /\
          xc_chain hostv P2 P3s x c /\ FrameOK c.
  Proof.
    intros F2 K3t K3c K h H Rt. destruct (xj_h3_sound K h H Rt) as (hx & t1 & t3 & _ & _ & X3 & HS).
    exists t3. split; [exact X3|]. cbv zeta in HS. destruct HS as (_ & _ & _ & _ & _ & W).
    intros X B2 s Y j c Ec. destruct (W j c Ec) as (i & e & x & O & Ee & D & Xc & Cf & _).
    exists i, e, x. destruct (ngxa_final_gen _ _ _ _ _ Cf) as (M & T & B & Fd).
    split; [exact O|]. split; [exact Ee|]. split; [exact D|]. split; [exact M|]. split; [exact T|]. split; [exact B|].
    split; [exact Fd|]. split; [exact Xc|exact (frm_xc _ _ _ _ _ Xc F2 K3t K3c)].
  Qed.
  End Spec.

  Variable hostv' : bytes.
  Hypothesis HF : forall q, Conforms (ngx_spec hostv') q (cv3 (fwd q)).
  Hypothesis HR3 : forall c w, P3 w -> R3 c (view3 w) -> Conforms sim_spec (cv3 w) c.

  Theorem fsx_h3 K h : ReachH _ (k0 g3 (g3init t0)) KS K h -> rt_ok (gw (fst K)) ->
    exists t3, Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let X := fst K in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s := srcN (src3 (srcw (gw X)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (gs2 X)))) 1 in
      let Y := s_got _ _ _ (snd K) in
      forall j c, nth_error Y j = Some c ->
        exists i e x, OriginP B2 s i j /\ ca3 X i = Some e /\ Dec3 reject e x /\
          oeq obs_method x c /\ oeq obs_target x c /\ oeq obs_body x c /\
          (forall nm, ngx_kept nm = true -> oeq (obs_fname nm) x c) /\
          auth (chain_spec hostv (ngx_spec hostv') sim_spec) x c /\ NgxFinal hostv' c /\
          xc_chain hostv (ngx_spec hostv') sim_spec x c /\ FrameOK c /\
          (forall i', OriginP B2 s i' j -> i' = i) /\
          (forall j' c', nth_error Y j' = Some c' -> OriginP B2 s i j' -> j' = j) /\
          (forall x', Dec3 reject e x' -> x' = x).
  Proof.
    intros H Rt. destruct (xj_h3_sound (ngx_spec hostv') sim_spec HF HR3 K h H Rt) as (hx & t1 & t3 & _ & _ & X3 & HS).
    exists t3. split; [exact X3|]. cbv zeta in HS. destruct HS as (_ & _ & _ & _ & _ & W).
    intros X B2 s Y j c Ec. destruct (W j c Ec) as (i & e & x & O & Ee & D & Xc & Cf & U & XO & DU).
    exists i, e, x. destruct (fsem_one _ _ _ _ Cf) as (M & T & B & F & A & N).
    split; [exact O|]. split; [exact Ee|]. split; [exact D|]. split; [exact M|]. split; [exact T|]. split; [exact B|].
    split; [exact F|]. split; [exact A|]. split; [exact N|]. split; [exact Xc|]. split; [exact (frm_xc_ngx _ _ _ _ Xc)|].
    split; [exact U|]. split; [exact XO|exact DU].
  Qed.
End H3X.
